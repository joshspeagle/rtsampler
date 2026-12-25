/* Mirror of Raytrace() for HMC (raytrace.c lines 145-214) with the SGHMC readings.

   The mirror repeats the operation sequence of one call of Raytrace() with the library's own exported functions
   UpdateX and UpdateV_HMC, the code's KICK/DRIFT sharing flag (reset at every call), the shared step types and
   ScatterV draws of draw_shared(), and the driver's gradient callback grad().  The ScatterV update is written
   out as v[i] = f*v[i] + alpha*xi[i] with f = exp(-fabs(rate*t)), alpha = sqrt(1.0-f*f), t = dt/2 before the first
   step and after the last, dt otherwise, xi[i] drawn by raytrace_rand_gaussian (the same draws ScatterV makes).
   With reading NONE the mirror reproduces Raytrace() bit for bit.

   Readings (sigma = noise amplitude of the chain, C = dt*sigma^2/2 = B of Chen et al. 2014 for the full step dt,
   t = arc of the current kick in code time units, D = dimension):
     NONE : plain HMC (the published code).  With rate > 0 this is reading S3 (ScatterV partial refresh of rate C_ref,
            no subtraction).
     S4K  : friction in every kick, v <- (1 - t*C) v before the kick's velocity increment (Chen's ordering,
            r' = r - eps*grad - eps*C*r), full refresh at every call.
     S5K  : after every kick, |v|^2/2 lowered by the mean kinetic-energy gain of an unshared kick of arc t,
            t^2 sigma^2 D/2, by rescaling v <- v*sqrt(max(0, 1 - t^2 sigma^2 D/|v|^2)).
     S5E  : the same per gradient evaluation, with the shared noise accounted for: a kick of arc t that follows
            kicks of total arc s on the same evaluation (same noise vector) removes ((s+t)^2 - s^2) sigma^2 D/2,
            so the kicks of one evaluation together remove the exact mean gain (n_e dt)^2 sigma^2 D/2.
     S1   : the S4K friction with no refresh after the first call (driver mode rate < 0, no ScatterV draws).
   Operation order inside KICK(t): [new evaluation: grad()] -> [S4K/S1 friction] -> UpdateV_HMC(v, g, t)
   -> [S5K/S5E rescaling]; the sharing flag is set after the kick, cleared by every DRIFT. */
#ifndef UBMIRROR_H
#define UBMIRROR_H
#include "ubcore.h"

enum { RD_NONE = 0, RD_S4K = 1, RD_S5K = 2, RD_S5E = 3, RD_S1 = 4 };
static const char *rdnames[] = {"NONE", "S4K", "S5K", "S5E", "S1"};
static int parse_reading(const char *s) {
  for (int i = 0; i < 5; i++) if (!strcmp(s, rdnames[i])) return i;
  fprintf(stderr, "unknown reading %s\n", s); exit(1);
}

typedef struct {
  int reading; double sigma;
  double *x, *v, *g;
  fbuf_t pool; int pool_on;
  double Lend, Lcyc; int64_t nev;
  double t_s;          /* time spent in this chain */
  int64_t ke_clamped;  /* rescalings clamped at zero kinetic energy */
} chain_t;

static void ke_remove(double *v, double dK, int64_t D, int64_t *clamp) {
  double vv = 0;
  for (int64_t i = 0; i < D; i++) vv += v[i] * v[i];
  double a = 1.0 - 2.0 * dK / vv;
  if (a < 0) { a = 0; (*clamp)++; }
  double fac = sqrt(a);
  for (int64_t i = 0; i < D; i++) v[i] *= fac;
}

static void mirror_traj(chain_t *c, const tshared_t *ts, int64_t D) {
  double t0 = now_s();
  const double dt = ts->dt, sig = c->sigma, C = dt * sig * sig / 2.0, s2D = sig * sig * (double)D;
  if (ts->draw_v) memcpy(c->v, ts->vfresh, sizeof(double) * D);
  cur_sigma = sig; callidx = 0; cyc_sum = 0; cur_pool = c->pool_on ? &c->pool : NULL;
  int last_kick = 0; double sacc = 0;
  double *x = c->x, *v = c->v, *g = c->g;
#define MK(t) { double tk = (t); \
    if (!last_kick) { grad(x, g, D); sacc = 0; } \
    if (c->reading == RD_S4K || c->reading == RD_S1) { double fr = 1.0 - tk * C; for (int64_t i = 0; i < D; i++) v[i] *= fr; } \
    UpdateV_HMC(v, g, tk, D); \
    if (c->reading == RD_S5K) ke_remove(v, 0.5 * tk * tk * s2D, D, &c->ke_clamped); \
    else if (c->reading == RD_S5E) ke_remove(v, 0.5 * ((sacc + tk) * (sacc + tk) - sacc * sacc) * s2D, D, &c->ke_clamped); \
    sacc += tk; last_kick = 1; }
#define MD(t) { UpdateX(x, v, (t), D); last_kick = 0; }
  for (int64_t j = 0; j < ts->N; j++) {
    if (ts->rate > 0) {
      double tt = (j == 0) ? dt / 2.0 : dt;
      double f = exp(-fabs(ts->rate * tt)), alpha = sqrt(1.0 - f * f);
      const double *xi = ts->xi + j * D;
      for (int64_t i = 0; i < D; i++) v[i] = f * v[i] + alpha * xi[i];
    }
    if (ts->types[j] == 0) { MK(dt / 2.0); MD(dt); MK(dt / 2.0); }
    else { MD(dt / 2.0); MK(dt); MD(dt / 2.0); }
  }
  if (ts->rate > 0) {
    double f = exp(-fabs(ts->rate * (dt / 2.0))), alpha = sqrt(1.0 - f * f);
    const double *xi = ts->xi + ts->N * D;
    for (int64_t i = 0; i < D; i++) v[i] = f * v[i] + alpha * xi[i];
  }
#undef MK
#undef MD
  c->Lend = lnl(x, D);
  c->Lcyc = cyc_sum / (double)(callidx > 0 ? callidx : 1);
  c->nev = callidx;
  c->t_s += now_s() - t0;
}

/* exact reference for the ScatterV (OU) chain: the same ScatterV draws applied to the reference velocity w at the
   same points, exact rotation by dt over every step; ln L recorded at the evaluation positions and at the end.
   Each piece preserves N(0, I) x N(0, I), so every recorded position is an exact draw from the target. */
static void ref_hmc_ou(int64_t D, double *y, double *w, const tshared_t *ts, double *Lend, double *Lcyc, fbuf_t *pool) {
  const double dt = ts->dt; double s = 0; int64_t e = 0;
  if (ts->draw_v) memcpy(w, ts->vfresh, sizeof(double) * D);
  for (int64_t j = 0; j < ts->N; j++) {
    double tt = (j == 0) ? dt / 2.0 : dt;
    double f = exp(-fabs(ts->rate * tt)), alpha = sqrt(1.0 - f * f);
    const double *xi = ts->xi + j * D;
    for (int64_t i = 0; i < D; i++) w[i] = f * w[i] + alpha * xi[i];
    double A = 0, B = 0, Cc = 0;
    for (int64_t i = 0; i < D; i++) { A += y[i] * y[i]; B += y[i] * w[i]; Cc += w[i] * w[i]; }
    while (e < ts->nev && ts->kev[e] <= 2 * j + 2) {
      double tau = (ts->kev[e] - 2 * j) * dt / 2.0, cs = cos(tau), sn = sin(tau);
      double L = -0.5 * (A * cs * cs + 2 * B * sn * cs + Cc * sn * sn);
      s += L; if (pool) fbuf_push(pool, (float)L); e++;
    }
    double cs = cos(dt), sn = sin(dt);
    for (int64_t i = 0; i < D; i++) { double yi = y[i], wi = w[i]; y[i] = yi * cs + wi * sn; w[i] = -yi * sn + wi * cs; }
  }
  double f = exp(-fabs(ts->rate * (dt / 2.0))), alpha = sqrt(1.0 - f * f);
  const double *xi = ts->xi + ts->N * D;
  for (int64_t i = 0; i < D; i++) w[i] = f * w[i] + alpha * xi[i];
  *Lcyc = s / (double)ts->nev;
  *Lend = lnl(y, D);
}
#endif
