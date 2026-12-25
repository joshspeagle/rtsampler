/* Driver for Peter Behroozi's raytrace.c, which is compiled unmodified (commit 0184db2). The paper uses mode=code.

   mode=code   : the published Raytrace() for ray tracing (RT) or HMC, full refresh at every call, Metropolis test off;
                 lockstep chains, one per sigma (list sigmas=...), sharing x0, the code's random state (so the
                 refresh velocities and the R(KDK,DKD) coins), and the noise vector of every evaluation index.
   mode=mirror : the HMC mirror of Raytrace() (ubmirror.h) with the SGHMC readings; chains=READING:sigma,...
                 refresh=0 full refresh per call; refresh=C > 0 the code's ScatterV partial refresh of rate C
                 (reading S3 when the reading is NONE); refresh<0 no refresh after the first call (reading S1).
   Both modes carry an exact reference chain driven by the same refresh draws (full refresh, or the same
   ScatterV draws), recorded at the trajectory end and at the evaluation positions.
   Options: D=10000 dphi=0.03 [N= dt=] int=KDK|DKD|RDKD mcmc=RT|HMC sigmas=0,1 chains=NONE:0,S4K:0.1
            refresh=0 burn=200 ntraj=10000 seed=1 pool=1 out=prefix
   N = round(pi/(2 dphi)), dt = pi/(2N) (quarter orbit).
   Records after burn-in (written per trajectory, flushed every 200 trajectories):
     <out>_end.bin, <out>_cyc.bin : ntraj x nchains doubles, ln L at the trajectory end and averaged over the
                                    positions where the gradient is evaluated
     <out>_ref.bin                : ntraj x 2 doubles (reference end, reference evaluation-position average)
     <out>_nev.bin                : ntraj int32, evaluations per trajectory
     <out>_pool<k>.bin, _poolref.bin (pool=1): float32 ln L at every evaluation, in order */
#include "ubcore.h"
#include "ubmirror.h"
#ifndef BUILD_TAG
#define BUILD_TAG "unspecified"
#endif

static FILE *xfopen(const char *pre, const char *suf, const char *m) {
  char fn[2048]; snprintf(fn, sizeof fn, "%s%s", pre, suf);
  FILE *f = fopen(fn, m); if (!f) { fprintf(stderr, "cannot open %s\n", fn); exit(1); } return f;
}

int main(int argc, char **argv) {
  zig_setup();
  int mirror = !strcmp(getopt_kv(argc, argv, "mode", "code"), "mirror");
  int64_t D = atoll(getopt_kv(argc, argv, "D", "10000"));
  double dphi = atof(getopt_kv(argc, argv, "dphi", "0.03"));
  int64_t N = (int64_t)llround(M_PI / (2 * dphi));
  const char *Ns = getopt_kv(argc, argv, "N", NULL); if (Ns) N = atoll(Ns);
  double dt = M_PI / (2.0 * N);
  const char *dts = getopt_kv(argc, argv, "dt", NULL); if (dts) dt = atof(dts);
  const char *is = getopt_kv(argc, argv, "int", "RDKD");
  int it = !strcmp(is, "KDK") ? 0 : !strcmp(is, "DKD") ? 1 : !strcmp(is, "RDKD") ? 2 : -1;
  if (it < 0) { fprintf(stderr, "int must be KDK, DKD or RDKD\n"); return 1; }
  int mt = mirror ? 1 : !strcmp(getopt_kv(argc, argv, "mcmc", "RT"), "HMC");
  double rate = atof(getopt_kv(argc, argv, "refresh", "0"));
  if (!mirror && rate != 0) { fprintf(stderr, "mode=code runs full refresh only (refresh=0)\n"); return 1; }
  int64_t burn = atoll(getopt_kv(argc, argv, "burn", "200"));
  int64_t ntraj = atoll(getopt_kv(argc, argv, "ntraj", "10000"));
  uint64_t seed = strtoull(getopt_kv(argc, argv, "seed", "1"), 0, 10);
  int pool = atoi(getopt_kv(argc, argv, "pool", "1"));
  const char *out = getopt_kv(argc, argv, "out", "ubrun");

  /* chains */
  int nch = 0; int rd[256]; double sg[256];
  { char buf[8192]; strncpy(buf, getopt_kv(argc, argv, mirror ? "chains" : "sigmas", mirror ? "NONE:0" : "0"), 8191); buf[8191] = 0;
    for (char *tok = strtok(buf, ","); tok && nch < 256; tok = strtok(NULL, ",")) {
      if (mirror) { char *c = strchr(tok, ':'); if (!c) { fprintf(stderr, "chain spec READING:sigma\n"); return 1; }
        *c = 0; rd[nch] = parse_reading(tok); sg[nch] = atof(c + 1); }
      else { rd[nch] = RD_NONE; sg[nch] = atof(tok); }
      if (mirror && ((rd[nch] == RD_S1) != (rate < 0))) { fprintf(stderr, "reading S1 needs refresh<0 and vice versa\n"); return 1; }
      nch++; } }

  GD = D;
  rng_t rng_init; rng_seed(&rng_init, seed, 1); rng_seed(&rng_noise, seed, 2);
  uint64_t sm = seed * 7919 + 17, rs[4];
  for (int i = 0; i < 4; i++) rs[i] = splitmix64(&sm);
  double *x0 = xrealloc(NULL, sizeof(double) * D);
  fill_normal(&rng_init, x0, D);
  tshared_t ts; tshared_alloc(&ts, N, dt, rate, it, 1, D);
  int useref = (rate == 0) || (rate > 0 && mt);
  double *yref = xrealloc(NULL, sizeof(double) * D), *wref = xrealloc(NULL, sizeof(double) * D), *e2buf = xrealloc(NULL, sizeof(double) * D);
  memcpy(yref, x0, sizeof(double) * D);

  struct raytracer *r[256] = {0}; chain_t ch[256]; struct xoshiro256ss_state master;
  memset(ch, 0, sizeof ch);
  for (int k = 0; k < nch; k++) {
    ch[k].reading = rd[k]; ch[k].sigma = sg[k]; ch[k].pool_on = pool;
    if (mirror) {
      ch[k].x = xrealloc(NULL, sizeof(double) * D); memcpy(ch[k].x, x0, sizeof(double) * D);
      ch[k].v = calloc(D, sizeof(double)); ch[k].g = xrealloc(NULL, sizeof(double) * D);
    } else {
      r[k] = Init_Raytracer(x0, D, N, dt, 0, &lnl, &grad, 0, (enum raytrace_integration_type)it, mt ? HMC : Raytracing);
      Raytrace_Init_Random_State(r[k], rs, 4);
    }
  }
  { struct raytracer tmp; Raytrace_Init_Random_State(&tmp, rs, 4); master = tmp.random_state; }
  fbuf_t pref = {0};

  FILE *fe = xfopen(out, "_end.bin", "wb"), *fc = xfopen(out, "_cyc.bin", "wb"), *fr = xfopen(out, "_ref.bin", "wb"), *fn = xfopen(out, "_nev.bin", "wb");
  FILE *fp[256] = {0}, *fpr = NULL;
  if (pool) { char suf[64]; for (int k = 0; k < nch; k++) { snprintf(suf, sizeof suf, "_pool%d.bin", k); fp[k] = xfopen(out, suf, "wb"); }
    if (useref) fpr = xfopen(out, "_poolref.bin", "wb"); }
  int64_t n_mismatch = 0, repl_fail = 0, ndone = 0; double repl_maxdev = 0, t_ref = 0, tch[256] = {0};
  double *Le = xrealloc(NULL, sizeof(double) * nch), *Lc = xrealloc(NULL, sizeof(double) * nch);
  double t_start = now_s();

  for (int64_t i = -burn; i < ntraj; i++) {
    int rec = (i >= 0), first = (i == -burn);
    Zcount = 0;
    if (mirror) draw_shared(&ts, &master, first, D);
    else { struct xoshiro256ss_state cp = r[0]->random_state; draw_shared(&ts, &cp, first, D); }
    double Rend = NAN, Rcyc = NAN;
    if (useref) {
      double t0 = now_s(); fbuf_t *pp = (pool && rec) ? &pref : NULL;
      if (rate == 0) ref_full(mt, D, yref, ts.vfresh, &ts, e2buf, &Rend, &Rcyc, pp);
      else ref_hmc_ou(D, yref, wref, &ts, &Rend, &Rcyc, pp);
      t_ref += now_s() - t0;
    }
    for (int k = 0; k < nch; k++) {
      ch[k].pool.n = 0;
      if (mirror) {
        int keep = ch[k].pool_on; ch[k].pool_on = keep && rec;
        mirror_traj(&ch[k], &ts, D);
        ch[k].pool_on = keep;
        Le[k] = ch[k].Lend; Lc[k] = ch[k].Lcyc;
        if (ch[k].nev != ts.nev) n_mismatch++;
      } else {
        double t0 = now_s();
        cur_sigma = sg[k]; callidx = 0; cyc_sum = 0; cur_pool = (pool && rec) ? &ch[k].pool : NULL;
        double l = 0; Raytrace(r[k], &l);
        tch[k] += now_s() - t0;
        Le[k] = l; Lc[k] = cyc_sum / (double)(callidx > 0 ? callidx : 1);
        if (callidx != ts.nev) n_mismatch++;
        if (!mt) { /* ray tracing keeps |v|: check the replicated refresh velocity */
          double a = 0, b = 0; for (int64_t d = 0; d < D; d++) { a += r[k]->v[d] * r[k]->v[d]; b += ts.vfresh[d] * ts.vfresh[d]; }
          double dev = fabs(sqrt(a / b) - 1); if (dev > repl_maxdev) repl_maxdev = dev; if (dev > 1e-10) repl_fail++;
        }
      }
      if (rec && pool) fwrite(ch[k].pool.p, sizeof(float), ch[k].pool.n, fp[k]);
    }
    if (rec) {
      fwrite(Le, sizeof(double), nch, fe); fwrite(Lc, sizeof(double), nch, fc);
      double rr[2] = {Rend, Rcyc}; fwrite(rr, sizeof(double), 2, fr);
      int32_t nv = (int32_t)ts.nev; fwrite(&nv, sizeof(int32_t), 1, fn);
      if (pool && fpr) { fwrite(pref.p, sizeof(float), pref.n, fpr); pref.n = 0; }
      ndone++;
      if (ndone % 200 == 0) { fflush(fe); fflush(fc); fflush(fr); fflush(fn); if (pool) { for (int k = 0; k < nch; k++) fflush(fp[k]); if (fpr) fflush(fpr); } }
      if (ndone % 1000 == 0) fprintf(stderr, "[%s] traj %lld/%lld %.1fs\n", out, (long long)ndone, (long long)ntraj, now_s() - t_start);
    } else pref.n = 0;
  }
  double wall = now_s() - t_start;
  fclose(fe); fclose(fc); fclose(fr); fclose(fn);
  if (pool) { for (int k = 0; k < nch; k++) fclose(fp[k]); if (fpr) fclose(fpr); }

  FILE *f = xfopen(out, ".json", "w");
  fprintf(f, "{\"prefix\": \"%s\", \"mode\": \"%s\", \"D\": %lld, \"dphi\": %.10g, \"N\": %lld, \"dt\": %.17g, \"Ndt\": %.17g, "
             "\"integrator\": \"%s\", \"sampler\": \"%s\", \"refresh\": %.10g, \"burn\": %lld, \"ntraj\": %lld, \"seed\": %llu, "
             "\"pool\": %d, \"ref\": %d, \"build\": \"%s\", \"wall_s\": %.3f, \"cpu_s\": %.3f, \"noise_gen_s\": %.3f, \"ref_time_s\": %.3f, "
             "\"nev_mismatch\": %lld, \"ref_replication_failures\": %lld, \"ref_replication_maxdev\": %.3e, \"chains\": [",
          out, mirror ? "mirror" : "code", (long long)D, dphi, (long long)N, dt, N * dt, is, mt ? "HMC" : "RT", rate,
          (long long)burn, (long long)ntraj, (unsigned long long)seed, pool, useref, BUILD_TAG, wall, (double)clock() / CLOCKS_PER_SEC, t_noise, t_ref,
          (long long)n_mismatch, (long long)repl_fail, repl_maxdev);
  for (int k = 0; k < nch; k++)
    fprintf(f, "%s{\"reading\": \"%s\", \"sigma\": %.10g, \"time_s\": %.3f, \"ke_clamped\": %lld}", k ? ", " : "",
            mirror ? rdnames[rd[k]] : (mt ? "HMC" : "RT"), sg[k], mirror ? ch[k].t_s : tch[k], (long long)ch[k].ke_clamped);
  fprintf(f, "]}\n"); fclose(f);
  fprintf(stderr, "[%s] done %.1fs (noise %.1fs, ref %.1fs) mismatch %lld repl_fail %lld\n", out, wall, t_noise, t_ref,
          (long long)n_mismatch, (long long)repl_fail);
  return 0;
}
