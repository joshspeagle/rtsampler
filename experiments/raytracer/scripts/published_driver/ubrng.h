/* Random streams of the driver:
   xoshiro256** driver streams, splitmix64 seeding, polar Box-Muller and the 256-layer ziggurat. */
#ifndef UBRNG_H
#define UBRNG_H
#include <stdint.h>
#include <math.h>
/* ---------------- driver random streams: xoshiro256** ---------------- */
typedef struct { uint64_t s[4]; } rng_t;
static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_next(rng_t *r) {
  uint64_t *s = r->s;
  const uint64_t res = rotl64(s[1] * 5, 7) * 9;
  const uint64_t t = s[1] << 17;
  s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = rotl64(s[3], 45);
  return res;
}
static inline double rng_u01(rng_t *r) { return (rng_next(r) >> 11) * (1.0 / 9007199254740992.0); }
static uint64_t splitmix64(uint64_t *x) {
  uint64_t z = (*x += 0x9E3779B97F4A7C15ull);
  z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
  z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
  return z ^ (z >> 31);
}
static void rng_seed(rng_t *r, uint64_t seed, uint64_t stream) {
  uint64_t x = seed * 0x9E3779B97F4A7C15ull + stream * 0xD1B54A32D192ED03ull + 12345;
  for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
}
/* polar Box-Muller, both values of each pair used (as in the earlier driver) */
static void fill_normal(rng_t *r, double *z, int64_t n) {
  int64_t i = 0;
  while (i < n) {
    double a, b, w;
    do { a = 2 * rng_u01(r) - 1; b = 2 * rng_u01(r) - 1; w = a * a + b * b; } while (w >= 1 || w == 0);
    w = sqrt(-2 * log(w) / w);
    z[i++] = a * w;
    if (i < n) z[i++] = b * w;
  }
}
/* ziggurat normal generator, 256 layers (Marsaglia and Tsang 2000; layer index from the low 8 bits,
   uniform from the top 53 bits of the same 64-bit draw, so the two use disjoint bits) */
#define ZIG_R 3.6541528853610088
#define ZIG_V 0.00492867323399
static double zigX[257], zigF[257];
static int use_zig = 1;
static void zig_setup(void) {
  zigX[0] = ZIG_V / exp(-0.5 * ZIG_R * ZIG_R); zigX[1] = ZIG_R;
  zigF[0] = 0; zigF[1] = exp(-0.5 * ZIG_R * ZIG_R);
  for (int i = 1; i < 255; i++) { zigF[i + 1] = zigF[i] + ZIG_V / zigX[i]; zigX[i + 1] = sqrt(-2 * log(zigF[i + 1])); }
  zigF[256] = 1; zigX[256] = 0;
}
static inline double zig_normal(rng_t *r) {
  for (;;) {
    uint64_t u = rng_next(r);
    int i = (int)(u & 0xff);
    double f = (double)(u >> 11) * (2.0 / 9007199254740992.0) - 1.0;  /* uniform in [-1, 1) */
    double x = f * zigX[i];
    if (fabs(x) < zigX[i + 1]) return x;
    if (i == 0) {  /* tail beyond R */
      double xx, yy;
      do { xx = -log(1.0 - rng_u01(r)) / ZIG_R; yy = -log(1.0 - rng_u01(r)); } while (2 * yy < xx * xx);
      return f < 0 ? -(ZIG_R + xx) : ZIG_R + xx;
    }
    if (zigF[i] + (zigF[i + 1] - zigF[i]) * rng_u01(r) < exp(-0.5 * x * x)) return x;
  }
}
static void fill_noise(rng_t *r, double *z, int64_t n) {
  if (use_zig) { for (int64_t i = 0; i < n; i++) z[i] = zig_normal(r); }
  else fill_normal(r, z, n);
}
#endif
