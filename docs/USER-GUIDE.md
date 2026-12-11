# lean-chat user guide

lean-chat sends signed, encrypted messages between people who have checked each other's keys. This
guide covers using the client (`lean-chat`) and running the relay server (`lean-chat-server`). To
build them, see [BUILD.md](BUILD.md). The examples write `lean-chat`; from a source checkout, run
`lake exe lean-chat` instead, or put `.lake/build/bin` on your `PATH`.

## What lean-chat protects, and what it does not

Each message is signed with your key and encrypted to your contact's key (OpenPGP, compatible with
GnuPG). The relay server only stores and forwards messages, and is **not trusted**: a server that
lies, alters messages or replays old ones cannot make your client show a message your contact did not
write to you, or show one twice, or show your contact's messages in another order than they wrote
them. This is proved for the protocol's model (`docs/PLAN.md` §5), under
the assumptions listed in [ASSUMPTIONS.md](ASSUMPTIONS.md); [SECURITY_PROOF.md](SECURITY_PROOF.md)
says in plain words what is proved and what is not.

That holds only if:
* **You compare fingerprints with each contact over a channel you trust**: in person, or by a phone
  call where you recognise the voice. A key taken on the server's word could be anyone's.
* **Your secret key stays secret.** It is stored unencrypted (`secret.asc` in your profile, readable
  only by you); anyone who can read it can read your messages and write as you.
* **Each key is used from one profile, on one device**, and the profile is never restored from an
  old backup. The record of messages already received lives in the profile; a second copy, or an
  older one, does not know what the other has seen, so a replayed message could be shown again.
  Change your contacts only with lean-chat: an old `contacts.json`, or one edited by hand, could
  bring back a key you removed or that was revoked.

What lean-chat does not hide or prevent:
* **Metadata.** The server sees who sends to whom, when, and how long the messages are. HTTPS hides
  this from others on the network, not from the server.
* **Dropped messages, entirely.** The server can delete or withhold messages. lean-chat notices a
  missing message as soon as a later one from the same contact arrives (see "Held messages" below),
  but it cannot notice that the most recent messages were dropped.
* **Past messages after a key is stolen.** There is no forward secrecy: whoever gets your secret key
  can decrypt every message ever sent to it that they recorded.
* There is no revocation: if a key is lost or stolen, tell your contacts by other means, make a new
  one and have them pin it again.

## Setting up

**Create a key** (or use your gpg key, see below):

```bash
lean-chat keygen 'Alice <alice@example.org>'
```

This prints your *lean-chat fingerprint*, 64 hex digits in groups of four. It is what your contacts
compare; `lean-chat whoami` shows it again.

**Using a key you already have in GnuPG** (an Ed25519 key with a Curve25519 encryption subkey, without
passphrase protection, which lean-chat does not support yet):

```bash
gpg --export-secret-keys --armor alice@example.org > alice.sec.asc   # gpg asks for the passphrase
lean-chat keygen --import alice.sec.asc
```

Remove the exported file afterwards. gpg users can still read your messages to them and check your
signatures with gpg; lean-chat shows both fingerprints (`whoami`), and uses its own (SHA-256) one.

**Profiles.** Everything lives in a profile directory: `~/.lean-chat/default/` unless you give
`--profile NAME` (or `-p NAME`), under `--home DIR` or `$LEAN_CHAT_HOME` instead of `~/.lean-chat`.
Use one profile per identity. Its files:

| file | what it holds |
|---|---|
| `secret.asc` | your secret key (keep it private; never share it) |
| `revocation.asc` | a revocation certificate for your key, made by `keygen`: to revoke the key if you lose it. Keep a copy somewhere safe, apart from the key, and guard it like the key: whoever publishes it locks your name on the server (until its operator rebinds it), and your contacts stop using the keys they reached from this one by rotation |
| `former/` | the secret keys you rotated away from (`lean-chat rotate`), to read messages still on their way to them; each is deleted 30 days after its rotation |
| `rotation-pending.json` | a rotation notice the server has not acknowledged yet (`rotate --republish` publishes it) |
| `contacts.json` | your contacts: name, pinned fingerprint and key |
| `inbox.jsonl` | every message received, in order (it is also the replay protection) |
| `held.jsonl` | messages that arrived before an earlier one from the same contact |
| `sent.json` | how many messages you have written to each contact (each message is numbered), and the outbox: messages not yet accepted by the server |
| `archive.jsonl` | older messages moved out of the inbox (`lean-chat archive`); lean-chat never reads it back |
| `server.json` | the server, your name there, how its TLS key is checked, how far you have read |
| `lock` | locked while a lean-chat command uses the profile |

## Joining a server

Someone runs a server (see "Running a server" below) and gives you its address, and for an
`https://` address the pin of its TLS key. Register a name:

```bash
lean-chat register alice --server https://chat.example.org:8443 --server-pin 'sha256//…'
lean-chat register alice --server http://127.0.0.1:8080      # a server on this machine, without TLS
```

Plain `http://` works only for a server on your own machine (`localhost` or `127.x.x.x`): any other
server must be `https://`. Over plain HTTP, anyone on the way could pass the signatures that open your
mailbox on to the server, and read or empty it.

The server, the name, and the pin (or `--server-ca FILE`, a file of CA certificates, if the server
has a certificate from a CA) are saved; later commands use them. One name per key, one key per name.

Names are first come, first served: anyone can register any name nobody has taken, with any key. A
name on the server says nothing about who holds it; that is why you pin a contact by the fingerprint
they give you, not by their name (see below).

## Adding contacts

You need your contact's key, and their fingerprint **from them, over a channel you trust**.

From the server:

```bash
lean-chat contact fetch bob --fingerprint '7942 2CC6 05DE B256 …'
```

The key is pinned only if its fingerprint is the one you typed. Without `--fingerprint`, lean-chat
shows the key's user IDs (in quotes: whoever made the key chose them) and then its fingerprint, and
asks you to type the fingerprint's last group of four if it is exactly what Bob gave you; only do
that while comparing with Bob.

Without a server, from a file Bob gave you (`lean-chat export-key -o bob.asc` on his side):

```bash
lean-chat contact add bob bob.asc --fingerprint '7942 2CC6 05DE B256 …'
```

`lean-chat contact list` shows your contacts and their fingerprints; `contact remove NAME` removes one.

## Changing or revoking your key

**Moving to a new key** (`rotate`): lean-chat makes a new key, and your old key signs a *rotation
notice* naming it. Your contacts move to the new key without comparing fingerprints again, because
the key they trust vouches for it.

```bash
lean-chat rotate                 # a new key; the notice is published to your server
lean-chat rotate -o notice.asc   # also written to a file, for contacts without the server
```

The old secret key is kept in `former/`, so messages already on their way to it can still be read:
`inbox` and `chat` read its mailbox too. A contact's messages to your old key and to your new one
are numbered apart (each from 1), and each set is shown in the order it was written; how the two
interleave is up to the server.
Send what is in your outbox first (`lean-chat inbox`): `rotate` refuses while it holds messages.

**30 days after a rotation, `inbox` deletes the old secret key**, and says so. Your old key can
still move contacts who have not moved yet, so a stolen copy of it (an old laptop, a backup) is a
risk for as long as it exists; after 30 days, messages sealed to it before the rotation would be
refused as stale anyway. `lean-chat rotate --keep-former` keeps the key you rotate away from.

**If the notice is not published** (the server cannot be reached), `rotate` keeps it and tells you.
Run `lean-chat rotate --republish` when the server is back: until then, contacts who use the server
have not moved, and `rotate` refuses to rotate again. `--republish` asks the server which key it
holds for your name and publishes what brings it to your current key, signing the notices again with
your former keys if they were lost (for example, after rotating twice while the server was down).

**Revoking your key** (`revoke`): from then on, nothing is sent with it, and contacts who learn of
it accept nothing from it, whatever date a message carries.

```bash
lean-chat revoke                          # reason: compromised (the default)
lean-chat revoke --reason superseded      # or retired, or none; --text adds a description
lean-chat revoke --certificate revocation.asc   # publish the certificate keygen made, for a lost key
```

The revocation is published to your server and printed (or written with `-o FILE`): it is an
ordinary OpenPGP revocation certificate, which gpg imports too. Running `revoke` again publishes it
again.

**Your contacts' changes** reach you by themselves: `send` checks the contact with the server first,
`inbox` checks every contact you fetched from the server, and `contact fetch NAME` checks a contact
you already have. Without a server, import the file they give you:

```bash
lean-chat contact import notice.asc   # a rotation notice, a revocation certificate, or a revoked key
```

What this gives you, proved: you compare a contact's fingerprint once; after that, every key your
client moves them to by rotation is theirs, as long as the keys they rotated from were never
compromised, and nothing is accepted from a key they gave up.

A key names one successor. **If a key a contact rotated away from names a second, different key**,
someone else has that key: lean-chat stops using the contact's current key, whichever notice it saw
first, and says so. Compare fingerprints with that contact again and pin their key anew.

`contact list` shows how each key was pinned, and which are no longer used. A message from a key that
was revoked or rotated away is refused with the reason. **If a key a contact rotated from is later
revoked as compromised** (or without a reason), lean-chat stops using the key it rotated to as well:
whoever had the old key could have made the rotation. Compare fingerprints with that contact again
and pin their key anew (`contact remove`, then `contact fetch` or `contact add`).

## Chatting

**Interactive** (both people run it, each naming the other):

```bash
lean-chat chat bob
```

```
Chat with bob (7942 2CC6 … 871D) through https://chat.example.org:8443/.
Type a line and press Enter to send it; /help for commands, /quit to leave.
hello Bob
[14:02 UTC] you: hello Bob
[14:02 UTC] bob: hi Alice
```

Each line you type is sent as one message. New messages are fetched every 2 seconds (`--interval
SECONDS` to change it). The times are when the sender signed the message, in UTC. In a session:

| command | does |
|---|---|
| `/who` | show the fingerprints of you and your contact |
| `/skip` | show the contact's held messages, accepting that the missing ones are lost |
| `/help` | list the commands |
| `/quit` | leave (also `/exit`, or end of input: Ctrl-D; on Windows Ctrl-Z then Enter) |
| `//TEXT` | send a line beginning with `/` |

A message from another contact arriving during the session is shown too, marked `(not in this
chat)`. Messages that arrive while you type are printed straight away, so they can split the line
you are typing; what you typed is still sent as you typed it.

**One message at a time** (for scripts, or occasional use):

```bash
lean-chat send bob 'hello Bob'          # or: echo 'hello Bob' | lean-chat send bob
lean-chat inbox                         # new messages, once each; "no new messages" otherwise
```

**Without a server**, by exchanging files (by mail, USB stick, …):

```bash
lean-chat seal bob 'hello Bob' -o to-bob.asc
lean-chat open from-bob.asc
```

Only one command can use a profile at a time: while `chat` runs, `inbox` on the same profile is
refused with "the profile is in use by another lean-chat process". Leave the chat first.

## Reading what lean-chat shows

**A message is shown only after every check passed**: it decrypts with your key, it is signed by the
key you pinned for the sender, it was signed for lean-chat, it is addressed to you, it was signed
within the last 30 days (and not more than 5 minutes ahead of your clock), and it is the next
message you expect from that contact. Each message carries its number in the sender's conversation
with you, so each contact's messages are shown in the order they were written, never twice. A
message is recorded on disk before it is shown, so a crash cannot make it appear twice.

**Held messages.** A message that arrives before an earlier one from the same contact (the server
lost or delayed the earlier one, or delivered them out of order) is checked and kept, not shown:

```
message 5 from bob held: message 4 has not arrived yet
```

It is shown as soon as message 4 arrives, right after it. `inbox` ends with a summary of what is
still held. If the missing message never arrives (a misbehaving server can drop messages), accept
the gap:

```bash
lean-chat skip bob          # in a chat: /skip
#   skipped message 4 from bob: it never arrived
#   (then message 5, and any later ones held)
```

The skip is recorded in your inbox. If message 4 turns up later, it is refused as a replay; ask Bob
what it said. You can only skip a gap that a later message has shown to exist.

A held message is checked again when its turn comes. If it fails then (most often because it was
held so long that it is now more than 30 days old), it is not shown, and lean-chat says so:

```
held message 5 from bob rejected when its turn came (not shown): signed more than 30 days ago: …
```

Messages after it wait for it, as for any missing message: `skip` accepts the gap.

**Archiving.** The inbox keeps every message, so it grows. `lean-chat archive` moves the older
entries to `archive.jsonl` (keeping the newest 100, or with `--days D` those of the last D days); it
also happens by itself when the inbox passes 2000 entries. The inbox remembers how far each contact's
archived messages went, so an archived message is still refused as a replay.

**The outbox.** A message you send is saved, with its number, before it goes to the server, and
stays in the outbox until the server has it. If the server cannot be reached, `send` says the
message is kept; the next `send`, `inbox` or `chat` sends it first. If your contact's mailbox on the
server is full (they have not read it for a long time), the message is kept too, and lean-chat says
so: it is sent once they have read their mailbox. A message the server refuses outright is dropped
from the outbox, with the reason.

Message text is shown as received, except that control characters (which could move the cursor or
recolour the terminal) are shown as escapes like `\x1b`, and a message's lines are indented, so a
message cannot imitate a line of lean-chat's own.

Only messages that passed every check start with `From ` (in `inbox` and `open`), with `[` (in
`chat`), or with spaces. Text that comes from the server, from a key or from a revocation (an error,
a user ID, a reason) is shown on one line, in double quotes, and any other line that would start like
a message is shown after `! `. So the server cannot make its words look like a message from one of
your contacts.

**A rejected message** is not shown; lean-chat says why. `inbox` exits with code 1 when it rejected
something; in `chat` the line begins with `!`.

| reason | what it means |
|---|---|
| `cannot decrypt: …` | not encrypted to your key, or changed on the way |
| `not a lean-chat message: …` | decrypted, but not in lean-chat's format, or not text |
| `the sender is not one of your contacts` | someone you have not pinned wrote to you |
| `the signature is not the sender's: …` | the signature does not match the contact's pinned key: a forgery, or an altered message |
| `not signed for lean-chat: …` | a signature made for something else (for example a gpg-signed file) re-sent as a chat message |
| `the key pinned for the sender does not have the fingerprint the message names` | the message claims a sender whose pinned key does not match |
| `the message is addressed to someone else; it may have been forwarded` | a contact passed on a message someone wrote to them |
| `signed more than 30 days ago: too old to accept …` | the server held the message back, or delivered it very late; if later messages are held, `skip` |
| `signed at a time ahead of this computer's clock …` | your clock or your contact's is wrong; set them to the right time |
| `this message was already received (replay)` | a copy of a message already shown (or a message with a number already used) |
| `out of order: this is message …, but message … has not arrived` | an early message that could not be held: 1000 messages from that contact are held already |

One rejected message is usually the server, or someone using it, misbehaving, and needs no action.
Repeated rejections from a contact you expect messages from: compare fingerprints with them again.

## Running a server

```bash
lean-chat-server serve --port 8080 --data ./server-data
```

* `--data DIR` keeps users and mailboxes in `DIR/log.jsonl` across restarts (without it, everything
  is lost when the server stops). Every change is written there before it is applied.
* `--max-mailbox N`: a mailbox holds at most N messages (default 10000). A full mailbox refuses new
  messages (the sender's lean-chat keeps them and says so) until its owner reads it; nothing is
  dropped. Only a mailbox's owner can read it: each read, and each deletion of what was read, is
  signed by the owner's key over a one-time challenge from the server.
* `--max-mailbox-bytes BYTES`: a mailbox also holds at most this many bytes (default 64 MiB), the
  same way.
* `--max-registrations N`: at most N registrations from one address an hour (default 10; an IPv6
  address counts by its /64 prefix). Behind a reverse proxy every client has the proxy's address,
  so the limit is then for everyone together.
* `--max-challenges N`: at most N open read challenges per mailbox (default 8).
* `--host 0.0.0.0` listens on every network interface; the default, `127.0.0.1`, only on this
  machine. Without `--tls-cert`, the server listens only on this machine (`127.x.x.x`).
* `--public-url URL`: the address users give for this server (repeatable). The signatures that open a
  mailbox name the server they were made for, and the server accepts only its own addresses. By
  default these are its listen address (and `localhost` on this machine); give `--public-url` when
  users reach it under another name, such as behind a TLS proxy (`--public-url https://chat.example.org`,
  with the server on `127.0.0.1`), and with `--host 0.0.0.0`. The server prints the addresses it
  accepts when it starts.
* The server logs one JSON line per request (`--quiet` turns this off).

**A name locked by a revocation.** Once a user's key is revoked, the name cannot rotate (a revoked key
names no successor) and cannot be registered again. If the user asks for the name back with a new
key, check the new key's fingerprint with them out of band (the server cannot tell them from
whoever published the revocation), then, with the server stopped:

```bash
lean-chat-server rebind alice alice-new-key.asc --data ./server-data
```

The change is written to the log and served from the next start. Contacts see a key that no rotation
names, so they pin it again after checking its fingerprint (`contact remove`, then `contact fetch`).

**HTTPS.** Give the server a certificate and its EC key (P-256 or P-384, PEM, unencrypted):

```bash
bash scripts/gen-dev-cert.sh ./tls                 # a self-signed certificate, for testing
lean-chat-server serve --port 8443 --data ./server-data --tls-cert ./tls/cert.pem --tls-key ./tls/key.pem
#   lean-chat-server listening on https://127.0.0.1:8443
#   TLS key pin (clients use: --server-pin 'sha256//…')
```

Give users the address and the pin. The pin is curl's `--pinnedpubkey` format, so it also works with
curl; `lean-chat dev tls-pin cert.pem` computes it from a certificate. When you change the key, give
users the new pin in advance: they can register both at once, `--server-pin 'sha256//OLD;sha256//NEW'`.
With a certificate from a CA, users can instead give `--server-ca` with the CA's certificate; the
address must then use a host name the certificate names (not an IP address).

The server never sees messages in clear, and users do not rely on it for their security, but it does
learn who talks to whom and when.

## Troubleshooting

| message | what to do |
|---|---|
| `profile 'default' has no key yet` | run `lean-chat keygen` (or `keygen --import`) |
| `… was written by lean-chat before messages were numbered` | a profile from an older lean-chat: move `seen.json` and `inbox.jsonl` out of the profile (keep them to read the old messages). Your key and contacts are kept |
| `not a lean-chat message: … not a lean-chat envelope of version 2 (wrong magic)` | the sender uses an older lean-chat; both sides need the current one |
| `no server: give --server URL` | register first, or give `--server` |
| `… is an https:// server: give the pin of its key …` | ask the operator for the pin; `--server-pin` or `--server-ca` |
| `the server's key is not the pinned one` | the server's TLS key changed, or someone is in between. Ask the operator for the current pin before trusting a new one |
| `the profile '…' is in use by another lean-chat process` | another command (often a `chat` session) uses the profile; wait for it or leave it |
| `the name '…' is already taken` | choose another name |
| `too many registrations from your address …` | the server limits registrations per address; try again later |
| `plain http:// is allowed only to this machine …` | use the server's `https://` address, with `--server-pin` or `--server-ca` |
| `‍`, `​`, `﻿` or similar in a message or a name | an invisible character, shown as an escape so that nothing is hidden (Stage 57); `‍` joins emoji into one (a family, some flags), which lean-chat shows as separate emoji |
| `access: the signature is for another server (this one is …)` | you reached the server under an address it does not list: use one it names, or ask the operator to add yours with `--public-url` |
| `… an access statement from before lean-chat Stage 55 …` | your lean-chat is older than the server's: upgrade |
| `no contact named '…'` | `lean-chat contact list`; add the contact first |
| `… cannot be used: … expired` | the key has expired; the contact needs a new key, which you pin again |
| `… does not have the fingerprint you gave` | the key is not the one your contact described. Do not pin it; check with them |
| `…'s key was revoked on …` | your contact revoked that key. If they have a new one, they will rotate to it or give you its fingerprint |
| `… claims to be from a former key of …` | a message from a key your contact rotated away from or revoked: refused, whatever its date |
| `… was pinned by rotation from a key that was revoked as compromised …` | compare fingerprints with the contact again, then `contact remove` and pin the key anew |
| `the outbox holds … message(s) composed with the current key` | run `lean-chat inbox` (it sends the outbox), then `rotate` |
| `the rotation notice was not published: …` · `the notice of the last rotation is not published yet` | when the server is back, `lean-chat rotate --republish` |
| `…'s former key … named two different keys as its successor …` | someone has your contact's old key. Compare fingerprints with them again, then `contact remove` and pin the key anew |
| `the server holds a key for '…' that this profile does not have` | your former keys are gone (deleted after 30 days, or lost): ask the server's operator to rebind your name to your key (after checking its fingerprint with you) |
| `deleted the former key …` | 30 days after a rotation, the old key goes; nothing to do (`rotate --keep-former` keeps it next time) |

Exit codes: 0 success; 1 failure, or a rejected message; 2 wrong usage (the usage is printed).

## Command reference

| command | does |
|---|---|
| `keygen USERID` · `keygen --import FILE` | create the profile's key · use an existing secret key |
| `whoami` | your key, lean-chat and OpenPGP fingerprints, and whether it can be used |
| `export-key [-o FILE]` | your public key, to give to contacts |
| `contact add NAME FILE --fingerprint FPR` | pin a contact's key from a file |
| `contact fetch NAME [--fingerprint FPR]` | pin a contact's key from the server |
| `contact list` · `contact remove NAME` | list, remove contacts |
| `contact import FILE` | apply a contact's rotation notice, revocation certificate, or revoked key |
| `rotate [USERID] [-o FILE] [--keep-former]` · `rotate --republish` | a new key, named by your current one; published to your server · publish what the server has not acknowledged |
| `revoke [--reason R] [--text T] [-o FILE]` · `revoke --certificate FILE` | revoke your key, and publish the revocation |
| `register NAME [--server URL] [--server-pin PIN \| --server-ca FILE]` | publish your key under NAME |
| `chat NAME [--interval SECONDS]` | an interactive session |
| `send NAME [TEXT…]` | send one message (TEXT, or standard input) |
| `inbox` | fetch, check and show new messages |
| `seal NAME [TEXT…] [-o FILE]` · `open FILE` | a message as a file, without a server |
| `skip NAME` | show NAME's held messages, accepting that the earlier missing ones are lost |
| `archive [--keep N \| --days D]` | move older inbox entries to `archive.jsonl` (default: keep the newest 100) |

Every command takes `--profile NAME` (`-p`) and `--home DIR`; the online commands take `--server URL`,
`--server-pin`, `--server-ca` (otherwise those saved by `register`). `lean-chat dev` has developer
tools (packet dumps, hashes, HTTP requests); see [TESTING.md](TESTING.md).
