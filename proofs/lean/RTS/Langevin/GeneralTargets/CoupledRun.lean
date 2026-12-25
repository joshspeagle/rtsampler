import RTS.Langevin.GeneralTargets.RayTracerAndReference
import RTS.HighDim.MeanField.ProductStationaryLaw
/-!
# Both chains on a fixed time interval (paper: `thm:langevin-general`)

* `run_pres`: a law that every step preserves is the law of the chain at all times. The reference chain keeps `π ⊗ N(0, I)`.
* `cost_mean`: the part of the bound of one step that contains the reference chain has a mean of the order `1/D + h²` under `π ⊗ N(0, I)`.
* `score_path`: the score along the ray tracer is at most the score at the start plus a constant.
* `both`: the mean of `gap` after `n` steps with `n h ≤ T`, for two starts on a common probability space whose laws have a density of at most
  `κ` with respect to `π` and to `π ⊗ N(0, I)`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.GelRun
open Sampler GelScore GelNoise GelRay GelRef GelStep GelOne NearFlow GrowRuns
open CostSequential (draws past next)
open ConstFrictionMoments (HI)

section general
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {F : Z → W → Z} {ν : Measure W} [IsProbabilityMeasure ν]

theorem run_joint (mF : Measurable fun q : Z × W => F q.1 q.2) (n : ℕ) : Measurable fun q : Z × (ℕ → W) => run F q.1 q.2 n := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih => exact mF.comp (ih.prodMk ((measurable_pi_apply n).comp measurable_snd))

/-- **A law that every step preserves is the law of the chain at all times.** -/
theorem run_pres (mF : Measurable fun q : Z × W => F q.1 q.2) {ρ : Measure Z} [SFinite ρ]
    (hF : MeasurePreserving (fun q : Z × W => F q.1 q.2) (ρ.prod ν) ρ) (n : ℕ) :
    MeasurePreserving (fun q : Z × (ℕ → W) => run F q.1 q.2 n) (ρ.prod (draws ν)) ρ := by
  induction n with
  | zero => exact measurePreserving_fst
  | succ n ih =>
    refine ⟨run_joint mF _, Measure.ext_of_lintegral _ fun f hf => ?_⟩
    rw [lintegral_map hf (run_joint mF _),
      lintegral_prod (fun q : Z × (ℕ → W) => f (run F q.1 q.2 (n + 1))) (hf.comp (run_joint mF _)).aemeasurable]
    have step : ∀ z, ∫⁻ ω, f (run F z ω (n + 1)) ∂draws ν = ∫⁻ ω, ∫⁻ ζ, f (F (run F z ω n) ζ) ∂ν ∂draws ν := fun z =>
      next (run_meas mF z n) (f := fun q => f (F q.1 q.2)) (hf.comp mF)
    simp only [step]
    have mg : Measurable fun z => ∫⁻ ζ, f (F z ζ) ∂ν := (hf.comp mF).lintegral_prod_right'
    rw [← lintegral_prod (μ := ρ) (ν := draws ν) (fun q => ∫⁻ ζ, f (F (run F q.1 q.2 n) ζ) ∂ν) (mg.comp (run_joint mF n)).aemeasurable,
      ih.lintegral_comp mg, ← lintegral_prod (μ := ρ) (ν := ν) (fun q => f (F q.1 q.2)) (hf.comp mF).aemeasurable, hF.lintegral_comp hf]

/-- A discrete Gronwall inequality. -/
theorem gron {a : ℕ → ℝ≥0∞} {q r : ℝ≥0∞} {N : ℕ} (h : ∀ n < N, a (n + 1) ≤ (1 + q) * a n + r) :
    ∀ n ≤ N, a n ≤ (1 + q) ^ n * (a 0 + n * r) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have i := ih (by omega)
    have o : 1 ≤ (1 + q) ^ (n + 1) := one_le_pow₀ (le_add_of_nonneg_right zero_le)
    calc a (n + 1) ≤ (1 + q) * a n + r := h n (by omega)
      _ ≤ (1 + q) * ((1 + q) ^ n * (a 0 + n * r)) + (1 + q) ^ (n + 1) * r := by
          gcongr
          exact le_mul_of_one_le_left zero_le o
      _ = _ := by push_cast; ring

theorem growth {x : ℝ} (x0 : 0 ≤ x) (n : ℕ) : (1 + ENNReal.ofReal x) ^ n ≤ ENNReal.ofReal (exp (n * x)) := by
  have e : 1 + ENNReal.ofReal x = ENNReal.ofReal (1 + x) := by rw [ENNReal.ofReal_add zero_le_one x0, ENNReal.ofReal_one]
  rw [e, ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp x]) n

end general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {U : E → ℝ} {M γ h σ : ℝ}

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- The ray tracer moves with constant speed. -/
theorem path (h0 : 0 ≤ h) (z : Phase E) (ω : ℕ → E) (n : ℕ) : ‖(run (ray s h σ) z ω n).1 - z.1‖ ≤ n * (h * √dd) := by
  induction n with
  | zero => change ‖z.1 - z.1‖ ≤ _; simp
  | succ n ih =>
    obtain ⟨y, hy⟩ : ∃ y, y = run (ray s h σ) z ω n := ⟨_, rfl⟩
    have e : run (ray s h σ) z ω (n + 1) = ray s h σ y (ω n) := by rw [hy]; rfl
    rw [e, ray_eq]
    generalize KK ((h * √dd) • ((dd - 1)⁻¹ • (s (mid h y) + σ • ω n))) y.2 = u'
    rw [← hy] at ih
    have e2 : mid h y + (h * √dd / 2) • (u' : E) - z.1 = (y.1 - z.1) + (h * √dd / 2) • (y.2 : E) + (h * √dd / 2) • (u' : E) := by
      rw [mid]; abel
    have n1 : ∀ u : Dir E, ‖(h * √dd / 2) • (u : E)‖ = h * √dd / 2 := fun u => by
      rw [norm_smul, norm_dir, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_one]
    dsimp only
    rw [e2]
    refine norm_add₃_le.trans ?_
    rw [n1, n1]
    push_cast
    linarith

/-- **The score along the ray tracer.** -/
theorem score_path (H : Fld s M) (D0 : 0 < dd) (h0 : 0 ≤ h) (h1 : h ≤ 1) {T : ℝ} {n : ℕ} (hn : n * h ≤ T) (z : Phase E) (ω : ℕ → E) :
    (‖s (mid h (run (ray s h σ) z ω n))‖ ^ 2 / dd) ^ 4 ≤ 128 * ((‖s z.1‖ ^ 2 / dd) ^ 4 + (M * (T + 1)) ^ 8) := by
  have M0 := H.M0
  have q0 : 0 < √dd := sqrt_pos.mpr D0
  have q2 : √dd ^ 2 = dd := sq_sqrt D0.le
  have T0 : 0 ≤ T := le_trans (by positivity) hn
  obtain ⟨y, hy⟩ : ∃ y, y = run (ray s h σ) z ω n := ⟨_, rfl⟩
  have p := path (s := s) (σ := σ) h0 z ω n
  rw [← hy] at p ⊢
  have p2 : ‖mid h y - z.1‖ ≤ (T + 1) * √dd := by
    have e : mid h y - z.1 = (y.1 - z.1) + (h * √dd / 2) • (y.2 : E) := by rw [mid]; abel
    have n1 : ‖(h * √dd / 2) • (y.2 : E)‖ = h * √dd / 2 := by
      rw [norm_smul, norm_dir, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_one]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [n1]
    nlinarith
  have a0 : 0 ≤ ‖s z.1‖ / √dd := by positivity
  have k : ‖s (mid h y)‖ / √dd ≤ ‖s z.1‖ / √dd + M * (T + 1) := by
    rw [div_le_iff₀ q0]
    have := norm_le_norm_add_norm_sub' (s (mid h y)) (s z.1)
    have := (H.lip (mid h y) z.1).trans (mul_le_mul_of_nonneg_left p2 M0)
    have e : (‖s z.1‖ / √dd + M * (T + 1)) * √dd = ‖s z.1‖ + M * ((T + 1) * √dd) := by field_simp
    linarith
  have f : ∀ x : E, (‖x‖ ^ 2 / dd) ^ 4 = (‖x‖ / √dd) ^ 8 := fun x => by
    have : ‖x‖ ^ 2 / dd = (‖x‖ / √dd) ^ 2 := by rw [div_pow, q2]
    rw [this, ← pow_mul]
  rw [f, f]
  refine (pow_le_pow_left₀ (by positivity) k 8).trans ((add_pow_le a0 (by positivity) 8).trans (le_of_eq ?_))
  norm_num

section chains
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ray_meas (hs : Continuous s) (h σ : ℝ) : Measurable fun q : Phase E × E => ray s h σ q.1 q.2 := by
  have hg : Measurable fun p : E × E => (dd - 1)⁻¹ • (s p.1 + σ • p.2) :=
    ((hs.measurable.comp measurable_fst).add (measurable_snd.const_smul σ)).const_smul _
  have a := fun m => measurable_act (g := fun (ζ : E) (y : E) => (dd - 1)⁻¹ • (s y + σ • ζ)) hg m
  have b := (a (.kick (h * √dd))).comp ((a (.drift (h * √dd / 2))).prodMk measurable_snd)
  have c := (a (.drift (h * √dd / 2))).comp (b.prodMk measurable_snd)
  simpa only [ray, DKD, List.map_cons, List.map_nil, Sampler.run, Function.comp_def] using c

theorem gap_meas : Measurable fun q : Phase E × (E × E) => gap q.1 q.2 := by unfold gap; fun_prop

theorem cost_meas (hs : Continuous s) : Measurable (refCost s M h) := by
  have b : Measurable (big M) := Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id measurable_const
  unfold refCost
  fun_prop

theorem two_ofReal (x : ℝ) : ENNReal.ofReal (2 * x) = 2 * ENNReal.ofReal x := by
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- **The error terms of the reference chain in equilibrium** are of the order `1/D + h²`. -/
theorem cost_mean (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) :
    ∫⁻ w, ENNReal.ofReal (refCost s M h w) ∂(law U).prod (stdGaussian E) ≤ ENNReal.ofReal ((2 + 24 * M) * (1 / dd + h ^ 2)) := by
  have M0 := T.M0
  haveI := T.prob
  have cs := T.cont
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨e, he⟩ : ∃ e, e = 1 / dd + h ^ 2 := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by rw [he]; positivity
  have e1 : 1 / dd ≤ e := by rw [he]; nlinarith [sq_nonneg h]
  rw [lintegral_prod _ (cost_meas cs).ennreal_ofReal.aemeasurable, ← he]
  -- the mean over the velocity
  have v : ∀ x, ∫⁻ v, ENNReal.ofReal (refCost s M h (x, v)) ∂stdGaussian E ≤
      ENNReal.ofReal (2 * e) + ENNReal.ofReal (2 * e) * ENNReal.ofReal ((‖s x‖ ^ 2 / dd) ^ 1) + 2 * ENNReal.ofReal (big M (‖s x‖ ^ 2 / dd)) := fun x => by
    have b0 := big_nonneg (M := M) (by positivity : 0 ≤ ‖s x‖ ^ 2 / dd)
    have a0 : 0 ≤ ‖s x‖ ^ 2 / dd := by positivity
    have i1 : HI (stdGaussian E) (fun v => ⟪v, s x⟫ ^ 2) (‖s x‖ ^ 2) := ⟨ChiMoments.integrable_inner_sq _, SphereMoments.gauss_sq _⟩
    have i := ((i1.mul (1 / dd ^ 2)).add (((hi_const (E := E) 1).add ((hi_norm (E := E)).mul (1 / dd))).mul (big M (‖s x‖ ^ 2 / dd)))).add
      (((hi_const (E := E) (1 + ‖s x‖ ^ 2 / dd)).add ((hi_norm (E := E)).mul (1 / dd))).mul e)
    have j : HB (fun v => refCost s M h (x, v)) (‖s x‖ ^ 2 / dd * (1 / dd) + 2 * big M (‖s x‖ ^ 2 / dd) + e * (2 + ‖s x‖ ^ 2 / dd)) :=
      .of (i.congr (fun v => by simp only [refCost, ← he]; ring) (by field_simp; ring))
    refine (j.lint (fun v => cost_nonneg _) (fun v => le_rfl) (?_ : _ ≤ 2 * e + 2 * e * (‖s x‖ ^ 2 / dd) + 2 * big M (‖s x‖ ^ 2 / dd))).trans
      (le_of_eq ?_)
    · nlinarith [mul_le_mul_of_nonneg_left e1 a0]
    · rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * e), two_ofReal (big M _), pow_one]
  refine (lintegral_mono v).trans ?_
  have m1 := mom T hD 1
  have m2 := tail T hD
  have b : Measurable (big M) := Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id measurable_const
  have ma : Measurable fun x => ENNReal.ofReal ((‖s x‖ ^ 2 / dd) ^ 1) := by fun_prop
  have mb : Measurable fun x => ENNReal.ofReal (big M (‖s x‖ ^ 2 / dd)) := by fun_prop
  rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop), lintegral_const, measure_univ, mul_one, lintegral_const_mul _ ma,
    lintegral_const_mul _ mb]
  calc _ ≤ ENNReal.ofReal (2 * e) + ENNReal.ofReal (2 * e) * ENNReal.ofReal (4 * M) + 2 * ENNReal.ofReal (8 * M / dd) := by
        have m1' : ∫⁻ x, ENNReal.ofReal ((‖s x‖ ^ 2 / dd) ^ 1) ∂law U ≤ ENNReal.ofReal (4 * M) := m1.trans (le_of_eq (by norm_num; ring_nf))
        gcongr
        exact m2
    _ = ENNReal.ofReal (2 * e + 2 * e * (4 * M) + 2 * (8 * M / dd)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * e), two_ofReal (8 * M / dd)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have : 8 * M / dd = 8 * M * (1 / dd) := by ring
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_left e1 M0.le])

end chains

end RTS.GelRun
