/*
 * Minimal <string.h> for compiling lean-chat's C code freestanding.
 *
 * Lean's bundled clang ships compiler headers (stddef.h, stdint.h, limits.h, ...) but no C library
 * headers on Windows. Rather than depend on a system libc installation, the vendored libraries are
 * compiled against this header, which declares only the functions they actually call. The symbols are
 * resolved at link time from the C runtime that every Lean executable already links.
 *
 * This header also documents the *entire* libc surface of the C code: if a vendored file needs
 * anything else, the build fails until it is added here deliberately.
 *
 * It is placed first on the include path, so it is used on every platform (also where a system
 * <string.h> exists) and the build behaves the same everywhere.
 */
#ifndef LEANCHAT_SHIM_STRING_H
#define LEANCHAT_SHIM_STRING_H

#include <stddef.h>

void *memcpy(void *restrict dst, const void *restrict src, size_t n);
void *memmove(void *dst, const void *src, size_t n);
void *memset(void *dst, int c, size_t n);
int memcmp(const void *a, const void *b, size_t n);
size_t strlen(const char *s);

#endif
