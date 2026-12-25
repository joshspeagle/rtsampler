/* Core of the driver: callbacks given to Peter Behroozi's unmodified raytrace.c, the randomness shared by all
   lockstep chains of one trajectory, and the exact reference flows on the standard Gaussian.

   Noise model (Eq. 38 of the published paper with the centre redrawn at every evaluation): the gradient of
   ln L = -|x|^2/2 is returned as -x + sigma*zeta, zeta ~ N(0, I_D) fresh at every gradient evaluation.  The
   e-th evaluation of a trajectory uses the same zeta vector in every chain (common random numbers).

   draw_shared() consumes a xoshiro256ss state exactly as Raytrace() (raytrace.c lines 145-214) consumes
   r->random_state in one call: the full refresh (raytrace_rand_gaussian, when refresh_rate <= 0 or |v| = 0),
   then per step the R(KDK,DKD) coin (xoshiro256ss_drand) followed by the ScatterV draws (refresh_rate > 0),
   then the final ScatterV draws.  rate < 0 is the driver's "no refresh" mode (reading S1): v drawn at the
   first call only, no ScatterV draws.  It also lists the evaluation positions (in half steps of dt) implied by
   the KICK/DRIFT sharing flag of the code (flag reset at every call). */
#ifndef UBCORE_H
#define UBCORE_H
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <inttypes.h>
#include <time.h>
#include "raytrace.h"
#include "ubrng.h"

/* defined (non-static) in raytrace.c but not declared in raytrace.h */
void ScatterV(double *v, double refresh_rate, double dt, struct xoshiro256ss_state *state, int64_t DIMS);
void raytrace_rand_gaussian(double *params, double stddev, int64_t DIMS, struct xoshiro256ss_state *state);
double xoshiro256ss_drand(struct xoshiro256ss_state *state);
double xoshiro256ss_normal_random(double mean, double stddev, struct xoshiro256ss_state *state);
double raytrace_norm(double *a, int64_t DIMS);

static double now_s(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec + 1e-9 * ts.tv_nsec; }
static const char *getopt_kv(int argc, char **argv, const char *key, const char *def) {
  size_t L = strlen(key);
  for (int i = 1; i < argc; i++) if (!strncmp(argv[i], key, L) && argv[i][L] == '=') return argv[i] + L + 1;
  return def;
}
static void *xrealloc(void *p, size_t n) { void *q = realloc(p, n); if (!q && n) { fprintf(stderr, "alloc failed\n"); exit(1); } return q; }

/* ---------------- float buffers for pooled records ---------------- */
typedef struct { float *p; int64_t n, cap; } fbuf_t;
static void fbuf_push(fbuf_t *b, float v) {
  if (b->n >= b->cap) { b->cap = b->cap ? 2 * b->cap : (1 << 16); b->p = xrealloc(b->p, sizeof(float) * b->cap); }
  b->p[b->n++] = v;
}

/* ---------------- shared noise vectors of the current trajectory ---------------- */
static int64_t GD = 0;
static rng_t rng_noise;
static double *Zbuf = NULL; static int64_t Zcap = 0, Zcount = 0;
static double t_noise = 0;
static const double *zeta(int64_t j) {
  if (j >= Zcount) {
    if (j >= Zcap) { Zcap = (j + 1) * 2; Zbuf = xrealloc(Zbuf, sizeof(double) * Zcap * GD); }
    double t0 = now_s();
    for (int64_t k = Zcount; k <= j; k++) fill_noise(&rng_noise, Zbuf + k * GD, GD);
    t_noise += now_s() - t0;
    Zcount = j + 1;
  }
  return Zbuf + j * GD;
}
static void zeta_set_dim(int64_t D) { free(Zbuf); Zbuf = NULL; Zcap = 0; Zcount = 0; GD = D; }  /* tests only */

/* ---------------- callbacks and per-chain recording state ---------------- */
static double cur_sigma = 0;      /* noise amplitude of the chain being advanced */
static int64_t callidx = 0;       /* gradient evaluations so far in this trajectory */
static double cyc_sum = 0;        /* sum of ln L over the evaluation positions */
static fbuf_t *cur_pool = NULL;   /* pooled ln L values of the current chain (NULL: not recorded) */
static int64_t n_grad_total = 0;

double lnl(double *x, int64_t D) { double s = 0; for (int64_t i = 0; i < D; i++) s -= 0.5 * x[i] * x[i]; return s; }

void grad(double *x, double *g, int64_t D) {
  double lv = lnl(x, D);
  cyc_sum += lv;
  if (cur_pool) fbuf_push(cur_pool, (float)lv);
  if (cur_sigma != 0) { const double *z = zeta(callidx); for (int64_t i = 0; i < D; i++) g[i] = -x[i] + cur_sigma * z[i]; }
  else for (int64_t i = 0; i < D; i++) g[i] = -x[i];
  callidx++; n_grad_total++;
}

/* ---------------- randomness shared by the chains of one trajectory ---------------- */
typedef struct {
  int64_t N; double dt, rate; int itype;  /* itype: 0 KDK, 1 DKD, 2 R(KDK,DKD) (raytrace.h enum values) */
  int draw_v;                             /* this call draws a full refresh */
  double *vfresh;                         /* D */
  int *types;                             /* N step types, 0 = KDK, 1 = DKD */
  double *xi;                             /* (N+1)*D ScatterV draws (rate > 0 and keep_xi) */
  int64_t nev; int64_t *kev;              /* evaluation positions in half steps of dt */
} tshared_t;

static void tshared_alloc(tshared_t *ts, int64_t N, double dt, double rate, int itype, int keep_xi, int64_t D) {
  memset(ts, 0, sizeof(*ts));
  ts->N = N; ts->dt = dt; ts->rate = rate; ts->itype = itype;
  ts->vfresh = xrealloc(NULL, sizeof(double) * D);
  ts->types = xrealloc(NULL, sizeof(int) * N);
  ts->kev = xrealloc(NULL, sizeof(int64_t) * (2 * N + 2));
  if (rate > 0 && keep_xi) ts->xi = xrealloc(NULL, sizeof(double) * (N + 1) * D);
}

static void draw_shared(tshared_t *ts, struct xoshiro256ss_state *st, int first_call, int64_t D) {
  ts->draw_v = (ts->rate < 0) ? first_call : (!(ts->rate > 0) || first_call);
  if (ts->draw_v) raytrace_rand_gaussian(ts->vfresh, 1, D, st);
  for (int64_t j = 0; j < ts->N; j++) {
    int t = (ts->itype == 2) ? ((xoshiro256ss_drand(st) < 0.5) ? 1 : 0) : (ts->itype == 1 ? 1 : 0);
    ts->types[j] = t;
    if (ts->rate > 0) {
      if (ts->xi) raytrace_rand_gaussian(ts->xi + j * D, 1, D, st);
      else for (int64_t i = 0; i < D; i++) (void)xoshiro256ss_normal_random(0, 1, st);
    }
  }
  if (ts->rate > 0) {
    if (ts->xi) raytrace_rand_gaussian(ts->xi + ts->N * D, 1, D, st);
    else for (int64_t i = 0; i < D; i++) (void)xoshiro256ss_normal_random(0, 1, st);
  }
  /* evaluation positions under the sharing flag (reset at the start of every call) */
  int64_t h = 0, n = 0; int last_kick = 0;
  for (int64_t j = 0; j < ts->N; j++) {
    if (ts->types[j] == 0) { if (!last_kick) ts->kev[n++] = h; last_kick = 1; h += 2; last_kick = 0; ts->kev[n++] = h; last_kick = 1; }
    else { h += 1; last_kick = 0; ts->kev[n++] = h; last_kick = 1; h += 1; last_kick = 0; }
  }
  ts->nev = n;
}

/* ---------------- exact reference flows (standard Gaussian) ----------------
   HMC: x(t) = x0 cos t + v sin t.  Ray tracing: dx/ds = u, du/ds = P_u(-x)/(D-1), arc s = |v| t, in the plane of
   u0 and P_u0 x0 RK4 with m substeps per half step (2N m >= 2000 per trajectory).
   Each returns the endpoint ln L and the average of ln L at the evaluation positions kev*dt/2. */
static void rt_plane_rhs(double c, const double *y, double *dy) {
  dy[0] = cos(y[2]); dy[1] = sin(y[2]); dy[2] = c * (y[0] * sin(y[2]) - y[1] * cos(y[2]));
}
static void rt_plane_integrate(double c, double *y, double S, int nsub) {
  double h = S / nsub, k1[3], k2[3], k3[3], k4[3], t[3];
  for (int n = 0; n < nsub; n++) {
    rt_plane_rhs(c, y, k1);
    for (int j = 0; j < 3; j++) t[j] = y[j] + 0.5 * h * k1[j];
    rt_plane_rhs(c, t, k2);
    for (int j = 0; j < 3; j++) t[j] = y[j] + 0.5 * h * k2[j];
    rt_plane_rhs(c, t, k3);
    for (int j = 0; j < 3; j++) t[j] = y[j] + h * k3[j];
    rt_plane_rhs(c, t, k4);
    for (int j = 0; j < 3; j++) y[j] += h / 6 * (k1[j] + 2 * k2[j] + 2 * k3[j] + k4[j]);
  }
}
static double *Lh_buf = NULL;
static void ref_full(int mt, int64_t D, double *y, const double *v, const tshared_t *ts, double *e2buf,
                     double *Lend, double *Lcyc, fbuf_t *pool) {
  int64_t N = ts->N; double dt = ts->dt, T = N * dt, s = 0;
  if (mt) {
    double A = 0, B = 0, C = 0;
    for (int64_t d = 0; d < D; d++) { A += y[d] * y[d]; B += y[d] * v[d]; C += v[d] * v[d]; }
    for (int64_t e = 0; e < ts->nev; e++) {
      double tau = ts->kev[e] * dt / 2.0, cs = cos(tau), sn = sin(tau);
      double L = -0.5 * (A * cs * cs + 2 * B * sn * cs + C * sn * sn);
      s += L; if (pool) fbuf_push(pool, (float)L);
    }
    double cT = cos(T), sT = sin(T);
    for (int64_t d = 0; d < D; d++) y[d] = y[d] * cT + v[d] * sT;
  } else {
    double vn = 0, q0 = 0, p = 0;
    for (int64_t d = 0; d < D; d++) vn += v[d] * v[d];
    vn = sqrt(vn);
    for (int64_t d = 0; d < D; d++) q0 += y[d] * v[d];
    q0 /= vn;
    for (int64_t d = 0; d < D; d++) { e2buf[d] = y[d] - q0 * v[d] / vn; p += e2buf[d] * e2buf[d]; }
    p = sqrt(p);
    double c = 1.0 / ((double)D - 1.0), st[3] = {q0, p, 0};
    int m = (int)ceil(2000.0 / (2.0 * N)); if (m < 10) m = 10;
    Lh_buf = xrealloc(Lh_buf, sizeof(double) * (2 * N + 1));
    Lh_buf[0] = -0.5 * (q0 * q0 + p * p);
    for (int64_t k = 1; k <= 2 * N; k++) { rt_plane_integrate(c, st, vn * dt / 2.0, m); Lh_buf[k] = -0.5 * (st[0] * st[0] + st[1] * st[1]); }
    for (int64_t e = 0; e < ts->nev; e++) { double L = Lh_buf[ts->kev[e]]; s += L; if (pool) fbuf_push(pool, (float)L); }
    for (int64_t d = 0; d < D; d++) y[d] = st[0] * v[d] / vn + st[1] * e2buf[d] / p;
  }
  *Lcyc = s / (double)ts->nev;
  *Lend = lnl(y, D);
}
#endif
