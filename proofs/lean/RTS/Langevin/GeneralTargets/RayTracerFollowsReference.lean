import RTS.Langevin.GeneralTargets.CoupledRun
/-!
# The ray tracer follows Langevin dynamics on every target with a Lipschitz score (paper: `thm:langevin-general`)

The target is `π ∝ e^{-U}` on a Euclidean space of dimension `D ≥ 2`, and `s = -∇U` has the Lipschitz constant `M`. The ray tracer `ray s h σ`
makes DKD steps of arc `h √D` with the noisy score `s(y) + σ ζ`, with `σ² h = 2γ`. The reference chain `ref s γ h` is a splitting method for the
kinetic Langevin equation with the friction `γ`, and it preserves `π ⊗ N(0, I)`. Both use the same normal vectors.

* `both`: the distance of the two chains for all starts whose laws have a density of at most `κ`.
* `main`: the theorem. The ray tracer starts at `(x, u)` with a density of at most `κ` with respect to `π ⊗ Unif`, and the reference chain
  starts at `(x, |ζ₀| u)`. The mean of `(|x_n - x'_n|² + |√D u_n - v'_n|²) / D` is at most `C κ (1/D + h²)` for all steps with `n h ≤ T`. The
  constant `C = cst M γ T` depends only on `M`, `γ` and `T`.
* `ref_law`: if the start of the ray tracer has the law `π ⊗ Unif`, the reference chain has the law `π ⊗ N(0, I)` at all times.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.GelMain
open Sampler GelScore GelNoise GelRay GelRef GelStep GelOne GelRun NearFlow GrowRuns
open CostSequential (draws past next)
open ConstFrictionMoments (HI)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {s : E → E} {U : E → ℝ} {M γ h : ℝ}

local notation "dd" => (Module.finrank ℝ E : ℝ)

theorem _root_.RTS.GelScore.Tar.fld (T : Tar U s M) : Fld s M := ⟨T.C1, T.M0.le, T.lip⟩

/-- One step of the recursion, for fixed starts. -/
theorem rec_gap (H : Fld s M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (h0 : 0 < h) (h1 : h ≤ 1) {T : ℝ} {n : ℕ} (hn : n * h ≤ T)
    (z : Phase E) (w : E × E) :
    ∫⁻ ω, ENNReal.ofReal (gap (run (ray s h √(2 * γ / h)) z ω (n + 1)) (run (ref s γ h) w ω (n + 1))) ∂draws (stdGaussian E) ≤
      (1 + ENNReal.ofReal (c1 (lam M γ) * h)) *
          ∫⁻ ω, ENNReal.ofReal (gap (run (ray s h √(2 * γ / h)) z ω n) (run (ref s γ h) w ω n)) ∂draws (stdGaussian E) +
        ENNReal.ofReal (c1 (lam M γ) * h) * (∫⁻ ω, ENNReal.ofReal (refCost s M h (run (ref s γ h) w ω n)) ∂draws (stdGaussian E) +
          ENNReal.ofReal ((1 / dd + h ^ 2) * (128 * ((‖s z.1‖ ^ 2 / dd) ^ 4 + (M * (T + 1)) ^ 8)))) := by
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have cs := H.C1.continuous
  have M0 := H.M0
  have mR := ray_meas cs h √(2 * γ / h)
  have mV := (ref_cont H γ h).measurable
  obtain ⟨l1, -⟩ := lam_facts M0 g0
  obtain ⟨c, hc⟩ : ∃ c, c = c1 (lam M γ) * h := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc, c1]; positivity
  have one : ENNReal.ofReal (1 + c) = 1 + ENNReal.ofReal c := by rw [ENNReal.ofReal_add zero_le_one c0, ENNReal.ofReal_one]
  have mf : Measurable fun q : (Phase E × (E × E)) × E => ENNReal.ofReal (gap (ray s h √(2 * γ / h) q.1.1 q.2) (ref s γ h q.1.2 q.2)) := by
    have a := mR.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd : Measurable fun q : (Phase E × (E × E)) × E => (q.1.1, q.2))
    have b := mV.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd : Measurable fun q : (Phase E × (E × E)) × E => (q.1.2, q.2))
    exact (gap_meas.comp (a.prodMk b)).ennreal_ofReal
  have N := next (ν := stdGaussian E) ((run_meas mR z n).prodMk (run_meas mV w n)) mf
  refine (le_of_eq N).trans ?_
  have p : ∀ ω, ∫⁻ ζ, ENNReal.ofReal (gap (ray s h √(2 * γ / h) (run (ray s h √(2 * γ / h)) z ω n) ζ) (ref s γ h (run (ref s γ h) w ω n) ζ))
      ∂stdGaussian E ≤ (1 + ENNReal.ofReal c) * ENNReal.ofReal (gap (run (ray s h √(2 * γ / h)) z ω n) (run (ref s γ h) w ω n)) +
        ENNReal.ofReal c * (ENNReal.ofReal (refCost s M h (run (ref s γ h) w ω n)) +
          ENNReal.ofReal ((1 / dd + h ^ 2) * (128 * ((‖s z.1‖ ^ 2 / dd) ^ 4 + (M * (T + 1)) ^ 8)))) := fun ω => by
    have a := step_gap H hD g0 h0 h1 (run (ray s h √(2 * γ / h)) z ω n) (run (ref s γ h) w ω n)
    have b := score_path (σ := √(2 * γ / h)) H D0 h0.le h1 hn z ω
    have g := gap_nonneg (run (ray s h √(2 * γ / h)) z ω n) (run (ref s γ h) w ω n)
    have k := cost_nonneg (s := s) (M := M) (h := h) (run (ref s γ h) w ω n)
    rw [← hc] at a
    refine a.trans ?_
    rw [← one, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add k (by positivity), ← ENNReal.ofReal_mul c0,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
  refine (lintegral_mono p).trans (le_of_eq ?_)
  have j : Measurable fun ω : ℕ → E => ((z, ω), (w, ω)) := by fun_prop
  have mg : Measurable fun ω : ℕ → E => ENNReal.ofReal (gap (run (ray s h √(2 * γ / h)) z ω n) (run (ref s γ h) w ω n)) :=
    (gap_meas.comp (((run_joint mR n).comp (measurable_const.prodMk measurable_id)).prodMk
      ((run_joint mV n).comp (measurable_const.prodMk measurable_id)))).ennreal_ofReal
  have mk : Measurable fun ω : ℕ → E => ENNReal.ofReal (refCost s M h (run (ref s γ h) w ω n)) :=
    ((cost_meas cs).comp ((run_joint mV n).comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
  rw [← hc, lintegral_add_left (mg.const_mul _), lintegral_const_mul _ mg, lintegral_const_mul _ (mk.add_const _), lintegral_add_left mk,
    lintegral_const, measure_univ, mul_one]

/-- The constant of the error terms. -/
noncomputable def cq (M T : ℝ) : ℝ := 2 + 24 * M + 128 * (768 * M ^ 4 + (M * (T + 1)) ^ 8)

/-- **Both chains for general starts.** The starts `z₀` and `w₀` are functions on a common space. The position of `z₀` has a density of at
most `κ` with respect to `π`, and `w₀` has a density of at most `κ` with respect to `π ⊗ N(0, I)`. -/
theorem both (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (h0 : 0 < h) (h1 : h ≤ 1) {T₀ : ℝ} {n : ℕ} (hn : n * h ≤ T₀)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {z₀ : Ω → Phase E} {w₀ : Ω → E × E} (mz : Measurable z₀) (mw : Measurable w₀)
    {κ : ℝ≥0∞} (hz : P.map (fun p => (z₀ p).1) ≤ κ • law U) (hw : P.map w₀ ≤ κ • (law U).prod (stdGaussian E)) :
    ∫⁻ p, ∫⁻ ω, ENNReal.ofReal (gap (run (ray s h √(2 * γ / h)) (z₀ p) ω n) (run (ref s γ h) (w₀ p) ω n)) ∂draws (stdGaussian E) ∂P ≤
      ENNReal.ofReal (exp (c1 (lam M γ) * T₀)) * (∫⁻ p, ENNReal.ofReal (gap (z₀ p) (w₀ p)) ∂P +
        ENNReal.ofReal (c1 (lam M γ) * T₀) * (κ * ENNReal.ofReal (cq M T₀ * (1 / dd + h ^ 2)))) := by
  have H := T.fld
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have cs := T.cont
  have M0 := T.M0
  haveI := T.prob
  have T0 : 0 ≤ T₀ := le_trans (by positivity) hn
  have mR := ray_meas cs h √(2 * γ / h)
  have mV := (ref_cont H γ h).measurable
  obtain ⟨l1, -⟩ := lam_facts M0.le g0
  obtain ⟨c, hc⟩ : ∃ c, c = c1 (lam M γ) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc, c1]; positivity
  obtain ⟨e, he⟩ : ∃ e, e = 1 / dd + h ^ 2 := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by rw [he]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = κ * ENNReal.ofReal (cq M T₀ * e) := ⟨_, rfl⟩
  -- the error terms
  have B1 : ∀ k, ∫⁻ p, ∫⁻ ω, ENNReal.ofReal (refCost s M h (run (ref s γ h) (w₀ p) ω k)) ∂draws (stdGaussian E) ∂P ≤
      κ * ENNReal.ofReal ((2 + 24 * M) * e) := fun k => by
    have mc := (cost_meas (M := M) (h := h) cs).ennreal_ofReal
    have m2 := mc.comp (run_joint mV k)
    have mG : Measurable fun w => ∫⁻ ω, ENNReal.ofReal (refCost s M h (run (ref s γ h) w ω k)) ∂draws (stdGaussian E) := m2.lintegral_prod_right'
    rw [← lintegral_map (f := fun w => ∫⁻ ω, ENNReal.ofReal (refCost s M h (run (ref s γ h) w ω k)) ∂draws (stdGaussian E)) mG mw]
    refine (lintegral_mono' hw le_rfl).trans ?_
    rw [lintegral_smul_measure, smul_eq_mul]
    refine mul_le_mul_right ?_ κ
    rw [← lintegral_prod (fun q : (E × E) × (ℕ → E) => ENNReal.ofReal (refCost s M h (run (ref s γ h) q.1 q.2 k))) m2.aemeasurable,
      (run_pres mV (ref_pres (pr := law U) H T.grad rfl g0 h0.le) k).lintegral_comp mc, he]
    exact cost_mean T hD
  have B2 : ∫⁻ p, ENNReal.ofReal (e * (128 * ((‖s (z₀ p).1‖ ^ 2 / dd) ^ 4 + (M * (T₀ + 1)) ^ 8))) ∂P ≤
      κ * ENNReal.ofReal (128 * (768 * M ^ 4 + (M * (T₀ + 1)) ^ 8) * e) := by
    have mG : Measurable fun x : E => ENNReal.ofReal (e * (128 * ((‖s x‖ ^ 2 / dd) ^ 4 + (M * (T₀ + 1)) ^ 8))) := by fun_prop
    have mz1 : Measurable fun p => (z₀ p).1 := measurable_fst.comp mz
    rw [← lintegral_map (f := fun x : E => ENNReal.ofReal (e * (128 * ((‖s x‖ ^ 2 / dd) ^ 4 + (M * (T₀ + 1)) ^ 8)))) mG mz1]
    refine (lintegral_mono' hz le_rfl).trans ?_
    rw [lintegral_smul_measure, smul_eq_mul]
    refine mul_le_mul_right ?_ κ
    have m4 := mom T hD 4
    have m4' : ∫⁻ x, ENNReal.ofReal ((‖s x‖ ^ 2 / dd) ^ 4) ∂law U ≤ ENNReal.ofReal (768 * M ^ 4) :=
      m4.trans (le_of_eq (by congr 1; norm_num [Nat.factorial]; ring))
    have ma : Measurable fun x : E => ENNReal.ofReal ((‖s x‖ ^ 2 / dd) ^ 4) := by fun_prop
    have ex : ∀ x : E, ENNReal.ofReal (e * (128 * ((‖s x‖ ^ 2 / dd) ^ 4 + (M * (T₀ + 1)) ^ 8))) =
        ENNReal.ofReal (128 * e) * (ENNReal.ofReal ((‖s x‖ ^ 2 / dd) ^ 4) + ENNReal.ofReal ((M * (T₀ + 1)) ^ 8)) := fun x => by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    simp only [ex]
    rw [lintegral_const_mul _ (ma.add_const _), lintegral_add_left ma, lintegral_const, measure_univ, mul_one]
    refine (mul_le_mul_right (add_le_add_left m4' _) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  -- the recursion
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ≥0∞, a = fun k => ∫⁻ p, ∫⁻ ω, ENNReal.ofReal
    (gap (run (ray s h √(2 * γ / h)) (z₀ p) ω k) (run (ref s γ h) (w₀ p) ω k)) ∂draws (stdGaussian E) ∂P := ⟨_, rfl⟩
  have step : ∀ k < n, a (k + 1) ≤ (1 + ENNReal.ofReal (c * h)) * a k + ENNReal.ofReal (c * h) * K := by
    intro k hk
    have hk' : (k : ℝ) * h ≤ T₀ := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hk.le
      exact (mul_le_mul_of_nonneg_right this h0.le).trans hn
    have m1 : Measurable fun p => ∫⁻ ω, ENNReal.ofReal (gap (run (ray s h √(2 * γ / h)) (z₀ p) ω k) (run (ref s γ h) (w₀ p) ω k))
        ∂draws (stdGaussian E) := by
      have j1 : Measurable fun q : Ω × (ℕ → E) => run (ray s h √(2 * γ / h)) (z₀ q.1) q.2 k :=
        (run_joint mR k).comp ((mz.comp measurable_fst).prodMk measurable_snd)
      have j2 : Measurable fun q : Ω × (ℕ → E) => run (ref s γ h) (w₀ q.1) q.2 k :=
        (run_joint mV k).comp ((mw.comp measurable_fst).prodMk measurable_snd)
      exact (gap_meas.comp (j1.prodMk j2)).ennreal_ofReal.lintegral_prod_right'
    have m2 : Measurable fun p => ∫⁻ ω, ENNReal.ofReal (refCost s M h (run (ref s γ h) (w₀ p) ω k)) ∂draws (stdGaussian E) :=
      ((cost_meas cs).ennreal_ofReal.comp ((run_joint mV k).comp ((mw.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
    have m3 : Measurable fun p => ENNReal.ofReal (e * (128 * ((‖s (z₀ p).1‖ ^ 2 / dd) ^ 4 + (M * (T₀ + 1)) ^ 8))) := by
      have : Measurable fun x : E => ENNReal.ofReal (e * (128 * ((‖s x‖ ^ 2 / dd) ^ 4 + (M * (T₀ + 1)) ^ 8))) := by fun_prop
      exact this.comp (measurable_fst.comp mz)
    have r := lintegral_mono (μ := P) fun p => rec_gap H hD g0 h0 h1 hk' (z₀ p) (w₀ p)
    rw [← hc, ← he] at r
    have m4 : Measurable fun p => ∫⁻ ω, ENNReal.ofReal (refCost s M h (run (ref s γ h) (w₀ p) ω k)) ∂draws (stdGaussian E) +
        ENNReal.ofReal (e * (128 * ((‖s (z₀ p).1‖ ^ 2 / dd) ^ 4 + (M * (T₀ + 1)) ^ 8))) := m2.add m3
    rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1, lintegral_const_mul _ m4, lintegral_add_left m2] at r
    simp only [ha]
    refine r.trans (add_le_add_right (mul_le_mul_right ((add_le_add (B1 k) B2).trans (le_of_eq ?_)) _) _)
    rw [hK, ← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity), cq]
    congr 2; ring
  have G := gron step n le_rfl
  have q1 : (1 + ENNReal.ofReal (c * h)) ^ n ≤ ENNReal.ofReal (exp (c * T₀)) :=
    (growth (by positivity) n).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by
      calc (n : ℝ) * (c * h) = c * (n * h) := by ring
        _ ≤ _ := by gcongr)))
  have q2 : (n : ℝ≥0∞) * (ENNReal.ofReal (c * h) * K) ≤ ENNReal.ofReal (c * T₀) * K := by
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ K
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (n : ℝ) * (c * h) = c * (n * h) := by ring
      _ ≤ _ := by gcongr
  have a0 : a 0 = ∫⁻ p, ENNReal.ofReal (gap (z₀ p) (w₀ p)) ∂P := by
    simp only [ha, GrowRuns.run, lintegral_const, measure_univ, mul_one]
  rw [← hc, ← he, ← hK, ← a0]
  calc _ = a n := by rw [ha]
    _ ≤ _ := G.trans (mul_le_mul' q1 (add_le_add_right q2 _))

/-! ### The start -/

/-- **The start of the reference chain** at the start `(x, u)` of the ray tracer: the same position, and the velocity `|ζ₀| u` with a
standard normal vector `ζ₀`. -/
noncomputable def start (q : Phase E × E) : E × E := (q.1.1, ‖q.2‖ • (q.1.2 : E))

theorem start_meas : Measurable (start : Phase E × E → E × E) := by unfold start; fun_prop

/-- A uniform direction times an independent copy of the norm of a normal vector is a normal vector. -/
theorem polar_law [Nontrivial E] : MeasurePreserving (fun p : Dir E × E => ‖p.2‖ • (p.1 : E)) ((unif E).prod (stdGaussian E)) (stdGaussian E) := by
  have e : Dir E := Classical.choice (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  have md := ProductStart.dir_meas e
  have I := (indepFun_iff_map_prod_eq_prod_map_map md.aemeasurable measurable_norm.aemeasurable).mp (MeanStart.indep_dir e)
  rw [ProductStart.dir_law e] at I
  have mf : Measurable fun p : Dir E × ℝ => p.2 • (p.1 : E) := by fun_prop
  have mn : Measurable fun x : E => ‖x‖ := measurable_norm
  have h1 : MeasurePreserving (Prod.map id fun x : E => ‖x‖) ((unif E).prod (stdGaussian E)) ((unif E).prod ((stdGaussian E).map fun x => ‖x‖)) :=
    (MeasurePreserving.id _).prod ⟨mn, rfl⟩
  have h2 : MeasurePreserving (fun p : Dir E × ℝ => p.2 • (p.1 : E)) ((unif E).prod ((stdGaussian E).map fun x => ‖x‖)) (stdGaussian E) := by
    refine ⟨mf, ?_⟩
    rw [← I, map_map mf (md.prodMk mn)]
    have : ((fun p : Dir E × ℝ => p.2 • (p.1 : E)) ∘ fun x : E => (ProductStart.dir e x, ‖x‖)) = id :=
      funext fun x => SphereMoments.norm_smul_dir e x
    rw [this, map_id]
  exact h2.comp h1

theorem start_law [Nontrivial E] (pr : Measure E) [SFinite pr] :
    MeasurePreserving (start : Phase E × E → E × E) ((pr.prod (unif E)).prod (stdGaussian E)) (pr.prod (stdGaussian E)) :=
  ((MeasurePreserving.id pr).prod polar_law).comp (measurePreserving_prodAssoc pr (unif E) (stdGaussian E))

/-- The mean of the squared distance of the two starts. -/
theorem start_gap (hD : 2 ≤ Module.finrank ℝ E) (z : Phase E) :
    ∫⁻ g, ENNReal.ofReal (gap z (start (z, g))) ∂stdGaussian E ≤ ENNReal.ofReal (2 / dd) := by
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have q0 : 0 < √dd := sqrt_pos.mpr D0
  have q2 : √dd ^ 2 = dd := sq_sqrt D0.le
  have i := ((hi_norm4 (E := E)).add ((hi_norm (E := E)).mul (-(2 * dd)))).add (hi_const (E := E) (dd ^ 2))
  have j : HB (fun g : E => 1 / dd ^ 2 * (‖g‖ ^ 2 - dd) ^ 2) (2 / dd) :=
    .of ((i.mul (1 / dd ^ 2)).congr (fun g => by ring) (by field_simp; ring))
  refine j.lint (fun g => gap_nonneg _ _) (fun g => ?_) le_rfl
  have e : √dd • (z.2 : E) - ‖g‖ • (z.2 : E) = (√dd - ‖g‖) • (z.2 : E) := by rw [sub_smul]
  have k : gap z (start (z, g)) = (√dd - ‖g‖) ^ 2 / dd := by
    rw [gap, start]
    dsimp only
    rw [sub_self, norm_zero, e, norm_smul, norm_dir, mul_one, Real.norm_eq_abs, sq_abs]; norm_num
  have a : (√dd - ‖g‖) ^ 2 * dd ≤ (‖g‖ ^ 2 - dd) ^ 2 := by
    have : (‖g‖ ^ 2 - dd) ^ 2 = (√dd - ‖g‖) ^ 2 * (√dd + ‖g‖) ^ 2 := by
      calc _ = (‖g‖ ^ 2 - √dd ^ 2) ^ 2 := by rw [q2]
        _ = _ := by ring
    rw [this]
    have : dd ≤ (√dd + ‖g‖) ^ 2 := by nlinarith [norm_nonneg g, mul_nonneg q0.le (norm_nonneg g)]
    gcongr
  rw [k, div_le_iff₀ D0]
  have : 1 / dd ^ 2 * (‖g‖ ^ 2 - dd) ^ 2 * dd = (‖g‖ ^ 2 - dd) ^ 2 / dd := by field_simp
  rw [this, le_div_iff₀ D0]
  exact a

/-- The constant of the theorem. It depends only on the Lipschitz constant `M`, the friction `γ` and the time `T`. -/
noncomputable def cst (M γ T : ℝ) : ℝ := exp (c1 (lam M γ) * T) * (2 + c1 (lam M γ) * T * cq M T)

/-- **The ray tracer follows Langevin dynamics on every target with a Lipschitz score.** The target `π ∝ e^{-U}` has the score `s = -∇U` with
the Lipschitz constant `M`. The ray tracer makes DKD steps of arc `h √D` with the noisy score `s(y) + σ ζ`, `σ² h = 2γ`, and starts at `(x, u)`
with a law of density at most `κ` with respect to `π ⊗ Unif`. The reference chain for the kinetic Langevin equation with the friction `γ`
starts at `(x, |ζ₀| u)` and uses the same normal vectors `ζ`. Then the mean of `(|x_n - x'_n|² + |√D u_n - v'_n|²) / D` is at most
`C κ (1/D + h²)` for all `n h ≤ T`, and `C` depends only on `M`, `γ` and `T`. -/
theorem main (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (h0 : 0 < h) (h1 : h ≤ 1) {T₀ : ℝ} {n : ℕ} (hn : n * h ≤ T₀)
    {κ : ℝ≥0∞} {μ : Measure (Phase E)} [SFinite μ] (hμ : μ ≤ κ • (law U).prod (unif E)) :
    ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (gap (run (ray s h √(2 * γ / h)) q.1 ω n) (run (ref s γ h) (start q) ω n)) ∂draws (stdGaussian E)
      ∂μ.prod (stdGaussian E) ≤ κ * ENNReal.ofReal (cst M γ T₀ * (1 / dd + h ^ 2)) := by
  haveI := T.prob
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have M0 := T.M0
  have T0 : 0 ≤ T₀ := le_trans (by positivity) hn
  obtain ⟨l1, -⟩ := lam_facts M0.le g0
  obtain ⟨c, hc⟩ : ∃ c, c = c1 (lam M γ) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc, c1]; positivity
  have q0 : 0 ≤ cq M T₀ := by unfold cq; positivity
  have hz : (μ.prod (stdGaussian E)).map (fun p : Phase E × E => p.1.1) ≤ κ • law U := by
    have a : (μ.prod (stdGaussian E)).map (fun p : Phase E × E => p.1.1) = μ.map Prod.fst := by
      have := (measurePreserving_fst (μ := μ) (ν := stdGaussian E)).map_eq
      conv_rhs => rw [← this, map_map measurable_fst measurable_fst]
      rfl
    rw [a]
    refine (map_mono hμ measurable_fst).trans (le_of_eq ?_)
    rw [Measure.map_smul (hf := measurable_fst.aemeasurable), (measurePreserving_fst (μ := law U) (ν := unif E)).map_eq]
  have hw : (μ.prod (stdGaussian E)).map start ≤ κ • (law U).prod (stdGaussian E) := by
    refine (map_mono (Measure.prod_mono hμ le_rfl) start_meas).trans (le_of_eq ?_)
    rw [Measure.prod_smul_left, Measure.map_smul (hf := start_meas.aemeasurable), (start_law (law U)).map_eq]
  have B := both T hD g0 h0 h1 hn (P := μ.prod (stdGaussian E)) (z₀ := Prod.fst) (w₀ := start) measurable_fst start_meas hz hw
  have A : ∫⁻ p, ENNReal.ofReal (gap p.1 (start p)) ∂μ.prod (stdGaussian E) ≤ κ * ENNReal.ofReal (2 / dd) := by
    rw [lintegral_prod (fun p : Phase E × E => ENNReal.ofReal (gap p.1 (start p)))
      ((gap_meas.comp (measurable_fst.prodMk start_meas)).ennreal_ofReal).aemeasurable]
    refine (lintegral_mono fun z => start_gap hD z).trans ?_
    rw [lintegral_const, mul_comm]
    refine mul_le_mul_left ?_ _
    refine (hμ Set.univ).trans (le_of_eq ?_)
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  refine B.trans ((mul_le_mul_right (add_le_add_left A _) _).trans ?_)
  rw [← hc]
  have e : ENNReal.ofReal (exp (c * T₀)) * (κ * ENNReal.ofReal (2 / dd) + ENNReal.ofReal (c * T₀) * (κ * ENNReal.ofReal (cq M T₀ * (1 / dd + h ^ 2)))) =
      κ * ENNReal.ofReal (exp (c * T₀) * (2 / dd + c * T₀ * (cq M T₀ * (1 / dd + h ^ 2)))) := by
    rw [ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ c * T₀)]; ring
  rw [e]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) κ
  have k : 2 / dd ≤ 2 * (1 / dd + h ^ 2) := by
    have : 2 / dd = 2 * (1 / dd) := by ring
    nlinarith [sq_nonneg h]
  calc _ ≤ exp (c * T₀) * (2 * (1 / dd + h ^ 2) + c * T₀ * (cq M T₀ * (1 / dd + h ^ 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add_left k _) (exp_pos _).le
    _ = _ := by rw [cst, ← hc]; ring

/-- **The reference chain in equilibrium.** If the ray tracer starts with the law `π ⊗ Unif`, the reference chain has the law `π ⊗ N(0, I)`
at all times. -/
theorem ref_law (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (h0 : 0 ≤ h) (n : ℕ) :
    MeasurePreserving (fun q : (Phase E × E) × (ℕ → E) => run (ref s γ h) (start q.1) q.2 n)
      ((((law U).prod (unif E)).prod (stdGaussian E)).prod (draws (stdGaussian E))) ((law U).prod (stdGaussian E)) := by
  haveI := T.prob
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact (run_pres (ref_cont T.fld γ h).measurable (ref_pres (pr := law U) T.fld T.grad rfl g0 h0) n).comp
    ((start_law (law U)).prod (MeasurePreserving.id _))

end RTS.GelMain
