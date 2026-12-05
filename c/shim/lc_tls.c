/*
 * lean-chat: C side of the TLS bindings (BearSSL's SSL engine).
 *
 * Every function here is declared in LeanChat/Trust/FFI.lean and documented there.
 *
 * TLS is the one stateful binding. A BearSSL engine is a state machine over buffers ("sans I/O"): it
 * never touches a socket. Lean moves bytes between the engine and the network (LeanChat/Net/Tls.lean):
 * records from the socket in, records to the socket out, plaintext in and out. Each function below is
 * one engine call, or one buffer call plus its acknowledgement; none parses anything. The engine
 * itself parses the TLS records, handshake messages and certificates it receives: that code is BearSSL's.
 *
 * TLS is defence in depth (docs/PLAN.md §4): lean-chat's security theorems do not depend on it, so no
 * contract is stated for these functions.
 *
 * Clients check the server in one of two ways (Stage 21):
 *  - trust anchors: BearSSL's x509_minimal engine validates the chain against CA certificates, with
 *    the date given by Lean, and the server name;
 *  - capture: the engine accepts the server's key, which must then be checked by Lean before any data
 *    is sent (`lc_tls_server_key`: Lean hashes the key against the pin). The capture class decodes the
 *    first certificate with BearSSL's br_x509_decoder; it parses nothing itself.
 *
 * Memory. An engine and everything it points to (buffers, the certificate chain, the private key, the
 * trust anchors) live in one `lc_tls` structure, inside a Lean ByteArray that only this file
 * sees, held by a Lean external object. Lean objects never move, so the engine's internal pointers stay
 * valid. When the external object is freed, the structure is wiped (keys, buffers) and released.
 *
 * Threads. An engine is used by one Lean task at a time (the connection's pump); nothing here locks.
 *
 * Rules otherwise as in lc_crypto.c: inputs are borrowed and only read; sizes are checked here, and a
 * wrong size is an IO error, never an out-of-bounds access.
 */
#include <lean/lean.h>
#include <string.h>
#include "bearssl_ssl.h"
#include "bearssl_x509.h"

#define LC_TLS_MAX_CHAIN 8
#define LC_TLS_MAX_CERT_BYTES 32768
#define LC_TLS_MAX_SCALAR 66  /* P-521 */
#define LC_TLS_MAX_NAME 255
#define LC_TLS_MIN_SEED 32
#define LC_TLS_MAX_ANCHORS 8
#define LC_TLS_MAX_DN 1024

/* The capture X.509 class: decodes the server's (first) certificate, accepts its key. */
typedef struct {
	const br_x509_class *vtable;
	br_x509_decoder_context dec;
	uint32_t count; /* certificates started */
	int in_first;   /* inside the first certificate */
	int done;       /* the first certificate is decoded */
} lc_x509_capture;

/* A DN being collected by br_x509_decoder. */
typedef struct {
	unsigned char *buf;
	size_t len;
	int overflow;
} lc_dn_acc;

typedef struct {
	br_ssl_engine_context *eng;
	union {
		br_ssl_server_context server;
		struct {
			br_ssl_client_context cc;
			br_x509_minimal_context minimal;
			lc_x509_capture capture;
		} client;
	} u;
	br_x509_certificate chain[LC_TLS_MAX_CHAIN];
	br_ec_private_key sk;
	unsigned char key[LC_TLS_MAX_SCALAR]; /* the server's private scalar */
	char name[LC_TLS_MAX_NAME + 1];
	br_x509_trust_anchor anchors[LC_TLS_MAX_ANCHORS];
	unsigned char anchor_dn[LC_TLS_MAX_ANCHORS][LC_TLS_MAX_DN];
	unsigned char anchor_key[LC_TLS_MAX_ANCHORS][BR_X509_BUFSIZE_KEY];
	unsigned char iobuf[BR_SSL_BUFSIZE_BIDI];
	unsigned char certs[LC_TLS_MAX_CERT_BYTES];
} lc_tls;

static lean_obj_res lc_io_error(const char *msg)
{
	return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

static void lc_tls_finalize(void *p)
{
	lean_object *mem = (lean_object *)p;
	memset(lean_sarray_cptr(mem), 0, sizeof(lc_tls));
	lean_dec(mem);
}

static void lc_tls_foreach(void *p, b_lean_obj_arg f)
{
	(void)p;
	(void)f;
}

/* Registered on first use. Two threads racing here register two classes; both work. */
static lean_external_class *lc_tls_class = NULL;

static lean_external_class *lc_tls_get_class(void)
{
	if (lc_tls_class == NULL) {
		lc_tls_class = lean_register_external_class(lc_tls_finalize, lc_tls_foreach);
	}
	return lc_tls_class;
}

static lc_tls *lc_tls_of(b_lean_obj_arg o)
{
	return (lc_tls *)lean_sarray_cptr((lean_object *)lean_get_external_data(o));
}

/* A zeroed lc_tls inside a fresh ByteArray. */
static lean_object *lc_tls_alloc(void)
{
	lean_object *mem = lean_alloc_sarray(1, sizeof(lc_tls), sizeof(lc_tls));
	memset(lean_sarray_cptr(mem), 0, sizeof(lc_tls));
	return mem;
}

static void lc_tls_discard(lean_object *mem)
{
	memset(lean_sarray_cptr(mem), 0, sizeof(lc_tls));
	lean_dec(mem);
}

static int lc_curve_ok(uint32_t curve)
{
	return curve == BR_EC_secp256r1 || curve == BR_EC_secp384r1 || curve == BR_EC_secp521r1;
}

/* Common engine settings: TLS 1.2 only, no renegotiation, full-duplex buffer, entropy. */
static void lc_tls_setup(lc_tls *t, b_lean_obj_arg seed)
{
	br_ssl_engine_set_versions(t->eng, BR_TLS12, BR_TLS12);
	br_ssl_engine_add_flags(t->eng, BR_OPT_NO_RENEGOTIATION);
	br_ssl_engine_set_buffer(t->eng, t->iobuf, sizeof t->iobuf, 1);
	br_ssl_engine_inject_entropy(t->eng, lean_sarray_cptr(seed), lean_sarray_size(seed));
}

LEAN_EXPORT lean_obj_res lc_tls_server_new(b_lean_obj_arg chain, uint8_t issuer_rsa, uint32_t curve,
	b_lean_obj_arg key, b_lean_obj_arg seed)
{
	size_t n = lean_array_size(chain);
	size_t klen = lean_sarray_size(key);
	if (n == 0 || n > LC_TLS_MAX_CHAIN) {
		return lc_io_error("TLS: the certificate chain must have 1 to 8 certificates");
	}
	if (!lc_curve_ok(curve) || klen == 0 || klen > LC_TLS_MAX_SCALAR) {
		return lc_io_error("TLS: unsupported private key");
	}
	if (lean_sarray_size(seed) < LC_TLS_MIN_SEED) {
		return lc_io_error("TLS: the seed must have at least 32 bytes");
	}
	lean_object *mem = lc_tls_alloc();
	lc_tls *t = (lc_tls *)lean_sarray_cptr(mem);
	size_t off = 0;
	for (size_t i = 0; i < n; i++) {
		b_lean_obj_arg c = lean_array_get_core(chain, i);
		size_t len = lean_sarray_size(c);
		if (len == 0 || len > LC_TLS_MAX_CERT_BYTES - off) {
			lc_tls_discard(mem);
			return lc_io_error("TLS: the certificate chain is empty or larger than 32 KiB");
		}
		memcpy(t->certs + off, lean_sarray_cptr(c), len);
		t->chain[i].data = t->certs + off;
		t->chain[i].data_len = len;
		off += len;
	}
	memcpy(t->key, lean_sarray_cptr(key), klen);
	t->sk.curve = (int)curve;
	t->sk.x = t->key;
	t->sk.xlen = klen;
	br_ssl_server_init_full_ec(&t->u.server, t->chain, n,
		issuer_rsa ? BR_KEYTYPE_RSA : BR_KEYTYPE_EC, &t->sk);
	t->eng = &t->u.server.eng;
	lc_tls_setup(t, seed);
	if (!br_ssl_server_reset(&t->u.server)) {
		lc_tls_discard(mem);
		return lc_io_error("TLS: the server engine could not start");
	}
	return lean_io_result_mk_ok(lean_alloc_external(lc_tls_get_class(), mem));
}

/* The capture class. */

static lc_x509_capture *lc_capture_of(const br_x509_class **ctx)
{
	return (lc_x509_capture *)(void *)ctx;
}

static void lc_capture_start_chain(const br_x509_class **ctx, const char *server_name)
{
	lc_x509_capture *c = lc_capture_of(ctx);
	(void)server_name;
	c->count = 0;
	c->in_first = 0;
	c->done = 0;
}

static void lc_capture_start_cert(const br_x509_class **ctx, uint32_t length)
{
	lc_x509_capture *c = lc_capture_of(ctx);
	(void)length;
	c->in_first = c->count == 0;
	if (c->in_first) {
		br_x509_decoder_init(&c->dec, 0, 0);
	}
	c->count++;
}

static void lc_capture_append(const br_x509_class **ctx, const unsigned char *buf, size_t len)
{
	lc_x509_capture *c = lc_capture_of(ctx);
	if (c->in_first) {
		br_x509_decoder_push(&c->dec, buf, len);
	}
}

static void lc_capture_end_cert(const br_x509_class **ctx)
{
	lc_x509_capture *c = lc_capture_of(ctx);
	if (c->in_first) {
		c->in_first = 0;
		c->done = br_x509_decoder_last_error(&c->dec) == 0 && br_x509_decoder_get_pkey(&c->dec) != NULL;
	}
}

static unsigned lc_capture_end_chain(const br_x509_class **ctx)
{
	lc_x509_capture *c = lc_capture_of(ctx);
	if (c->count == 0) {
		return BR_ERR_X509_EMPTY_CHAIN;
	}
	return c->done ? 0 : BR_ERR_X509_INVALID_VALUE;
}

static const br_x509_pkey *lc_capture_get_pkey(const br_x509_class *const *ctx, unsigned *usages)
{
	lc_x509_capture *c = (lc_x509_capture *)(void *)ctx;
	if (usages != NULL) {
		*usages = BR_KEYTYPE_KEYX | BR_KEYTYPE_SIGN;
	}
	return c->done ? br_x509_decoder_get_pkey(&c->dec) : NULL;
}

static const br_x509_class lc_capture_vtable = {
	sizeof(lc_x509_capture),
	lc_capture_start_chain,
	lc_capture_start_cert,
	lc_capture_append,
	lc_capture_end_cert,
	lc_capture_end_chain,
	lc_capture_get_pkey
};

static void lc_dn_append(void *ctx, const void *buf, size_t len)
{
	lc_dn_acc *a = (lc_dn_acc *)ctx;
	if (len > LC_TLS_MAX_DN - a->len) {
		a->overflow = 1;
		return;
	}
	memcpy(a->buf + a->len, buf, len);
	a->len += len;
}

/* Copy a decoded public key into `buf` (BR_X509_BUFSIZE_KEY bytes), pointing `out` into it. */
static int lc_copy_pkey(br_x509_pkey *out, const br_x509_pkey *in, unsigned char *buf)
{
	*out = *in;
	if (in->key_type == BR_KEYTYPE_RSA) {
		if (in->key.rsa.nlen + in->key.rsa.elen > BR_X509_BUFSIZE_KEY) {
			return 0;
		}
		memcpy(buf, in->key.rsa.n, in->key.rsa.nlen);
		memcpy(buf + in->key.rsa.nlen, in->key.rsa.e, in->key.rsa.elen);
		out->key.rsa.n = buf;
		out->key.rsa.e = buf + in->key.rsa.nlen;
		return 1;
	}
	if (in->key_type == BR_KEYTYPE_EC) {
		if (in->key.ec.qlen > BR_X509_BUFSIZE_KEY) {
			return 0;
		}
		memcpy(buf, in->key.ec.q, in->key.ec.qlen);
		out->key.ec.q = buf;
		return 1;
	}
	return 0;
}

LEAN_EXPORT lean_obj_res lc_tls_client_new(b_lean_obj_arg name, b_lean_obj_arg anchors, uint32_t days,
	uint32_t seconds, b_lean_obj_arg seed)
{
	size_t nlen = lean_string_size(name) - 1;
	size_t na = lean_array_size(anchors);
	if (nlen > LC_TLS_MAX_NAME) {
		return lc_io_error("TLS: the server name is longer than 255 bytes");
	}
	if (na > LC_TLS_MAX_ANCHORS) {
		return lc_io_error("TLS: at most 8 trust anchors");
	}
	if (lean_sarray_size(seed) < LC_TLS_MIN_SEED) {
		return lc_io_error("TLS: the seed must have at least 32 bytes");
	}
	lean_object *mem = lc_tls_alloc();
	lc_tls *t = (lc_tls *)lean_sarray_cptr(mem);
	memcpy(t->name, lean_string_cstr(name), nlen);
	t->name[nlen] = 0;
	for (size_t i = 0; i < na; i++) {
		b_lean_obj_arg c = lean_array_get_core(anchors, i);
		br_x509_decoder_context *dec = &t->u.client.capture.dec;
		lc_dn_acc acc = { t->anchor_dn[i], 0, 0 };
		br_x509_decoder_init(dec, lc_dn_append, &acc);
		br_x509_decoder_push(dec, lean_sarray_cptr(c), lean_sarray_size(c));
		const br_x509_pkey *pk = br_x509_decoder_get_pkey(dec);
		if (br_x509_decoder_last_error(dec) != 0 || pk == NULL || acc.overflow ||
			!lc_copy_pkey(&t->anchors[i].pkey, pk, t->anchor_key[i])) {
			lc_tls_discard(mem);
			return lc_io_error("TLS: a trust anchor certificate cannot be used");
		}
		t->anchors[i].dn.data = t->anchor_dn[i];
		t->anchors[i].dn.len = acc.len;
		t->anchors[i].flags = br_x509_decoder_isCA(dec) ? BR_X509_TA_CA : 0;
	}
	memset(&t->u.client.capture, 0, sizeof t->u.client.capture);
	br_ssl_client_init_full(&t->u.client.cc, &t->u.client.minimal, t->anchors, na);
	t->eng = &t->u.client.cc.eng;
	if (na > 0) {
		br_x509_minimal_set_time(&t->u.client.minimal, days, seconds);
	} else {
		t->u.client.capture.vtable = &lc_capture_vtable;
		br_ssl_engine_set_x509(t->eng, &t->u.client.capture.vtable);
	}
	lc_tls_setup(t, seed);
	if (!br_ssl_client_reset(&t->u.client.cc, nlen == 0 ? NULL : t->name, 0)) {
		lc_tls_discard(mem);
		return lc_io_error("TLS: the client engine could not start");
	}
	return lean_io_result_mk_ok(lean_alloc_external(lc_tls_get_class(), mem));
}

LEAN_EXPORT lean_obj_res lc_tls_state(b_lean_obj_arg e)
{
	return lean_io_result_mk_ok(lean_box_uint32(br_ssl_engine_current_state(lc_tls_of(e)->eng)));
}

/*
 * The server's public key as the client's certificate check reported it to the engine, encoded as
 *   EC:  [2, curve, point...]
 *   RSA: [1, len(n) >> 8, len(n) & 255, n..., e...]
 * Empty for a server engine, or before the server's certificate has been checked.
 */
LEAN_EXPORT lean_obj_res lc_tls_server_key(b_lean_obj_arg e)
{
	const br_x509_class **x = lc_tls_of(e)->eng->x509ctx;
	const br_x509_pkey *pk = x == NULL ? NULL : (*x)->get_pkey(x, NULL);
	lean_object *out;
	if (pk != NULL && pk->key_type == BR_KEYTYPE_EC && pk->key.ec.qlen <= 255) {
		size_t len = 2 + pk->key.ec.qlen;
		out = lean_alloc_sarray(1, len, len);
		unsigned char *p = lean_sarray_cptr(out);
		p[0] = 2;
		p[1] = (unsigned char)pk->key.ec.curve;
		memcpy(p + 2, pk->key.ec.q, pk->key.ec.qlen);
	} else if (pk != NULL && pk->key_type == BR_KEYTYPE_RSA && pk->key.rsa.nlen <= 65535) {
		size_t len = 3 + pk->key.rsa.nlen + pk->key.rsa.elen;
		out = lean_alloc_sarray(1, len, len);
		unsigned char *p = lean_sarray_cptr(out);
		p[0] = 1;
		p[1] = (unsigned char)(pk->key.rsa.nlen >> 8);
		p[2] = (unsigned char)(pk->key.rsa.nlen & 255);
		memcpy(p + 3, pk->key.rsa.n, pk->key.rsa.nlen);
		memcpy(p + 3 + pk->key.rsa.nlen, pk->key.rsa.e, pk->key.rsa.elen);
	} else {
		out = lean_alloc_sarray(1, 0, 0);
	}
	return lean_io_result_mk_ok(out);
}

LEAN_EXPORT lean_obj_res lc_tls_last_error(b_lean_obj_arg e)
{
	return lean_io_result_mk_ok(lean_box_uint32((uint32_t)br_ssl_engine_last_error(lc_tls_of(e)->eng)));
}

/* Copy out a buffer the engine offers, and acknowledge all of it. */
static lean_obj_res lc_take(br_ssl_engine_context *eng,
	unsigned char *(*buf)(const br_ssl_engine_context *, size_t *),
	void (*ack)(br_ssl_engine_context *, size_t))
{
	size_t len = 0;
	unsigned char *p = buf(eng, &len);
	if (p == NULL || len == 0) {
		return lean_io_result_mk_ok(lean_alloc_sarray(1, 0, 0));
	}
	lean_object *out = lean_alloc_sarray(1, len, len);
	memcpy(lean_sarray_cptr(out), p, len);
	ack(eng, len);
	return lean_io_result_mk_ok(out);
}

/* Copy `data[off..]` into a buffer the engine offers, as much as fits; return how much. */
static lean_obj_res lc_put(br_ssl_engine_context *eng,
	unsigned char *(*buf)(const br_ssl_engine_context *, size_t *),
	void (*ack)(br_ssl_engine_context *, size_t),
	b_lean_obj_arg data, size_t off)
{
	size_t size = lean_sarray_size(data);
	size_t len = 0;
	if (off >= size) {
		return lean_io_result_mk_ok(lean_box_usize(0));
	}
	unsigned char *p = buf(eng, &len);
	if (p == NULL || len == 0) {
		return lean_io_result_mk_ok(lean_box_usize(0));
	}
	size_t n = size - off < len ? size - off : len;
	memcpy(p, lean_sarray_cptr(data) + off, n);
	ack(eng, n);
	return lean_io_result_mk_ok(lean_box_usize(n));
}

LEAN_EXPORT lean_obj_res lc_tls_take_records(b_lean_obj_arg e)
{
	return lc_take(lc_tls_of(e)->eng, br_ssl_engine_sendrec_buf, br_ssl_engine_sendrec_ack);
}

LEAN_EXPORT lean_obj_res lc_tls_put_records(b_lean_obj_arg e, b_lean_obj_arg data, size_t off)
{
	return lc_put(lc_tls_of(e)->eng, br_ssl_engine_recvrec_buf, br_ssl_engine_recvrec_ack, data, off);
}

LEAN_EXPORT lean_obj_res lc_tls_take_app(b_lean_obj_arg e)
{
	return lc_take(lc_tls_of(e)->eng, br_ssl_engine_recvapp_buf, br_ssl_engine_recvapp_ack);
}

LEAN_EXPORT lean_obj_res lc_tls_put_app(b_lean_obj_arg e, b_lean_obj_arg data, size_t off)
{
	return lc_put(lc_tls_of(e)->eng, br_ssl_engine_sendapp_buf, br_ssl_engine_sendapp_ack, data, off);
}

LEAN_EXPORT lean_obj_res lc_tls_flush(b_lean_obj_arg e)
{
	br_ssl_engine_flush(lc_tls_of(e)->eng, 0);
	return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lc_tls_close(b_lean_obj_arg e)
{
	br_ssl_engine_close(lc_tls_of(e)->eng);
	return lean_io_result_mk_ok(lean_box(0));
}
