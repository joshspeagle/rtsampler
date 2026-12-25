import Mathlib

/-!
# Exact laws of noisy ULA, HMC and SGHMC (paper: `thm:ula`, `thm:hmc`, `prop:sghmc`)

`stdGaussian E` is `N(0, I)` on a finite-dimensional inner product space `E`, so that every law
below holds in all dimensions at once.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology Finset

namespace RTS.Reference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `N(0, c² I)`. -/
noncomputable def gauss (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (c : ℝ) : Measure E :=
  (stdGaussian E).map (c • ·)

instance (c : ℝ) : IsProbabilityMeasure (gauss E c) := by
  unfold gauss; infer_instance

theorem charFun_gauss (c : ℝ) (t : E) :
    charFun (gauss E c) t = Complex.exp ((-(c ^ 2 * ‖t‖ ^ 2) / 2 : ℝ)) := by
  rw [gauss, charFun_map_smul, charFun_stdGaussian, norm_smul, Real.norm_eq_abs, ← sq_abs c]
  congr 1; push_cast; ring

theorem gauss_congr {a b : ℝ} (h : a ^ 2 = b ^ 2) : gauss E a = gauss E b := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_gauss, charFun_gauss, h]

/-- Two independent Gaussian terms merge into one. -/
theorem gauss_add {a b c : ℝ} (h : c ^ 2 = a ^ 2 + b ^ 2) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun p => a • p.1 + b • p.2) = gauss E c := by
  have e : (fun p : E × E => a • p.1 + b • p.2) =
      (fun p : E × E => p.1 + p.2) ∘ Prod.map (a • ·) (b • ·) := rfl
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  change ((gauss E a).prod (gauss E b)).map _ = _
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_add_prod_eq_mul, Pi.mul_apply, charFun_gauss, charFun_gauss, charFun_gauss,
    ← Complex.exp_add, h]
  congr 1; push_cast; ring

/-- The same with a deterministic shift. -/
theorem gauss_shift {a b c : ℝ} (h : c ^ 2 = a ^ 2 + b ^ 2) (v : E) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun p => v + (a • p.1 + b • p.2)) =
      (stdGaussian E).map fun ξ => v + c • ξ := by
  have e1 : (fun p : E × E => v + (a • p.1 + b • p.2)) = (v + ·) ∘ fun p => a • p.1 + b • p.2 := rfl
  have e2 : (fun ξ : E => v + c • ξ) = (v + ·) ∘ (c • ·) := rfl
  rw [e1, e2, ← Measure.map_map (by fun_prop) (by fun_prop), gauss_add h,
    ← Measure.map_map (by fun_prop) (by fun_prop), gauss]

/-- A linear combination of independent standard Gaussians. -/
theorem gauss_sum {n : ℕ} (a : Fin n → ℝ) {c : ℝ} (h : c ^ 2 = ∑ i, a i ^ 2) :
    (Measure.pi fun _ : Fin n => stdGaussian E).map (fun ζ => ∑ i, a i • ζ i) = gauss E c := by
  have e : (fun ζ : Fin n → E => ∑ i, a i • ζ i) =
      (fun ζ : Fin n → E => ∑ i, ζ i) ∘ fun ζ i => a i • ζ i := rfl
  have hp : (Measure.pi fun _ : Fin n => stdGaussian E).map (fun ζ i => a i • ζ i) =
      Measure.pi fun i => gauss E (a i) :=
    Measure.pi_map_pi (f := fun i (x : E) => a i • x) fun i => by fun_prop
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), hp]
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_sum_pi_eq_prod, Finset.prod_apply]
  simp_rw [charFun_gauss]
  rw [← Complex.exp_sum, h]
  congr 1
  push_cast
  rw [Finset.sum_mul, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Linear chains `x' = a x + c ξ` -/

/-- One step of the chain on laws. -/
noncomputable def arStep (a c : ℝ) (μ : Measure E) : Measure E :=
  (μ.prod (stdGaussian E)).map fun p => a • p.1 + c • p.2

theorem charFun_arStep (a c : ℝ) (μ : Measure E) [IsProbabilityMeasure μ] (t : E) :
    charFun (arStep a c μ) t = charFun μ (a • t) * charFun (gauss E c) t := by
  have e : (fun p : E × E => a • p.1 + c • p.2) =
      (fun p : E × E => p.1 + p.2) ∘ Prod.map (a • ·) (c • ·) := rfl
  have : IsProbabilityMeasure (μ.map (a • ·)) := by infer_instance
  rw [arStep, e, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  change charFun (((μ.map (a • ·)).prod (gauss E c)).map _) t = _
  rw [charFun_map_add_prod_eq_mul, Pi.mul_apply, charFun_map_smul]

instance (a c : ℝ) (μ : Measure E) [IsProbabilityMeasure μ] : IsProbabilityMeasure (arStep a c μ) := by
  unfold arStep; infer_instance

/-- Variances propagate as `V' = a² V + c²`. -/
theorem arStep_gauss {a c s s' : ℝ} (h : s' ^ 2 = a ^ 2 * s ^ 2 + c ^ 2) :
    arStep a c (gauss E s) = gauss E s' := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_arStep, charFun_gauss, charFun_gauss, charFun_gauss, ← Complex.exp_add, h, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  congr 1; push_cast; ring

/-- For `|a| < 1`, `N(0, s² I)` with `(1 - a²) s² = c²` is the only stationary law. -/
theorem arStep_eq_iff {a c s : ℝ} (ha : |a| < 1) (h : (1 - a ^ 2) * s ^ 2 = c ^ 2) (μ : Measure E)
    [IsProbabilityMeasure μ] : arStep a c μ = μ ↔ μ = gauss E s := by
  constructor
  · intro hμ
    refine Measure.ext_of_charFun (funext fun t => ?_)
    let ψ : E → ℂ := fun t => charFun μ t * Complex.exp ((s ^ 2 * ‖t‖ ^ 2 / 2 : ℝ))
    have hψ : ∀ t, ψ t = ψ (a • t) := fun t => by
      have := charFun_arStep a c μ t
      rw [hμ] at this
      simp only [ψ]
      rw [this, mul_assoc, charFun_gauss, ← Complex.exp_add, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, ← h]
      congr 2; push_cast; ring
    have hn : ∀ n : ℕ, ψ t = ψ (a ^ n • t) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [ih, hψ, smul_smul, pow_succ']
    have hc : Continuous ψ := by
      have : Continuous (charFun μ) := continuous_charFun
      fun_prop
    have hl : Tendsto (fun n : ℕ => ψ (a ^ n • t)) atTop (𝓝 (ψ 0)) := by
      have h1 : Tendsto (fun n : ℕ => a ^ n • t) atTop (𝓝 ((0 : ℝ) • t)) :=
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one ha).smul_const t
      rw [zero_smul] at h1
      exact (hc.tendsto 0).comp h1
    have h1 : ψ t = 1 := by
      have := tendsto_nhds_unique (tendsto_const_nhds.congr hn) hl
      rw [this]; simp [ψ, charFun_zero]
    rw [charFun_gauss]
    have h2 : Complex.exp ((s ^ 2 * ‖t‖ ^ 2 / 2 : ℝ)) * Complex.exp ((-(s ^ 2 * ‖t‖ ^ 2) / 2 : ℝ)) =
        1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
    calc charFun μ t = ψ t * Complex.exp ((-(s ^ 2 * ‖t‖ ^ 2) / 2 : ℝ)) := by
          simp only [ψ]; rw [mul_assoc, h2, mul_one]
      _ = _ := by rw [h1, one_mul]
  · rintro rfl
    exact arStep_gauss (by linarith)

/-! ### Noisy ULA -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- Raising a density to the power `1/θ` divides its score by `θ`. -/
theorem tempered_score {p : E → ℝ} (hp : ∀ x, 0 < p x) {s : E → E} {x : E}
    (h : HasGradientAt (fun x => log (p x)) (s x) x) (θ : ℝ) :
    HasGradientAt (fun x => log (p x ^ θ⁻¹)) (θ⁻¹ • s x) x := by
  have e : (fun x => log (p x ^ θ⁻¹)) = fun x => θ⁻¹ • log (p x) := by
    funext y; rw [log_rpow (hp y), smul_eq_mul]
  rw [e, hasGradientAt_iff_hasFDerivAt] at *
  convert h.const_smul θ⁻¹ using 1
  simp

/-- `thm:ula`: noisy ULA is exact-score ULA on `π^{1/θ}` at step `θ h² / 2`, from every `x`. -/
theorem ula_tempering (h σ : ℝ) {θ : ℝ} (hθ : θ = 1 + σ ^ 2 * h ^ 2 / 4) (x s : E) :
    ((stdGaussian E).prod (stdGaussian E)).map
        (fun p => x + (h ^ 2 / 2) • (s + σ • p.1) + h • p.2) =
      (stdGaussian E).map fun ξ => x + (θ * h ^ 2 / 2) • (θ⁻¹ • s) + √(θ * h ^ 2) • ξ := by
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have key := gauss_shift (E := E) (a := h ^ 2 / 2 * σ) (b := h) (c := √(θ * h ^ 2))
    (by rw [sq_sqrt (by positivity), hθ]; ring) (x + (h ^ 2 / 2) • s)
  convert key using 2
  · funext p; module
  · funext ξ
    rw [smul_smul, show θ * h ^ 2 / 2 * θ⁻¹ = h ^ 2 / 2 by field_simp]

/-- `thm:ula`: on `N(0, I)` with `0 < h < 2` the unique stationary law of noisy ULA has variance
`(4 + σ² h²) / (4 - h²)`. The noise terms are merged as in `ula_tempering`. -/
theorem ula_stationary_iff {h : ℝ} (h0 : 0 < h) (h2 : h < 2) (σ : ℝ) (μ : Measure E)
    [IsProbabilityMeasure μ] :
    arStep (1 - h ^ 2 / 2) √((1 + σ ^ 2 * h ^ 2 / 4) * h ^ 2) μ = μ ↔
      μ = gauss E √((4 + σ ^ 2 * h ^ 2) / (4 - h ^ 2)) := by
  have h4 : 0 < 4 - h ^ 2 := by nlinarith
  refine arStep_eq_iff (abs_lt.mpr ⟨by nlinarith, by nlinarith⟩) ?_ μ
  rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]
  field_simp
  ring

/-! ### Noisy HMC -/

/-- `n` position-leapfrog steps on `N(0, I)` with kick noise `σ ζ_k` in step `k`. -/
noncomputable def leap (h σ : ℝ) (x p : E) (ζ : ℕ → E) : ℕ → E × E
  | 0 => (x, p)
  | n + 1 =>
    let y := (leap h σ x p ζ n).1 + (h / 2) • (leap h σ x p ζ n).2
    let q := (leap h σ x p ζ n).2 + h • (-y + σ • ζ n)
    (y + (h / 2) • q, q)

variable {h φ χ : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The steps rotate `(x, χ p)` by `φ`, where `sin (φ/2) = h/2` and `cos (φ/2) = χ`. -/
theorem leap_eq (hs : sin (φ / 2) = h / 2) (hc : cos (φ / 2) = χ) (σ : ℝ) (x p : E) (ζ : ℕ → E)
    (n : ℕ) :
    (leap h σ x p ζ n).1 = cos (n * φ) • x + (χ * sin (n * φ)) • p +
        ∑ k ∈ range n, (σ * h * sin ((n - k - 1 / 2 : ℝ) * φ)) • ζ k ∧
      χ • (leap h σ x p ζ n).2 = -sin (n * φ) • x + (χ * cos (n * φ)) • p +
        ∑ k ∈ range n, (σ * h * cos ((n - k - 1 / 2 : ℝ) * φ)) • ζ k := by
  have hh : h = 2 * sin (φ / 2) := by linarith
  have hcos : cos φ = 1 - h ^ 2 / 2 := by
    rw [show φ = 2 * (φ / 2) by ring, cos_two_mul, hh]
    nlinarith [sin_sq_add_cos_sq (φ / 2)]
  have hsin : sin φ = h * χ := by
    rw [show φ = 2 * (φ / 2) by ring, sin_two_mul, hh, ← hc]
  have hχ : χ ^ 2 = 1 - h ^ 2 / 4 := by
    rw [← hc, hh]; nlinarith [sin_sq_add_cos_sq (φ / 2)]
  induction n with
  | zero => simp [leap]
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih
    set X := (leap h σ x p ζ n).1
    set Q := (leap h σ x p ζ n).2
    have r1 : (leap h σ x p ζ (n + 1)).1 =
        cos φ • X + h • (χ • (χ • Q)) + (σ * h * sin (φ / 2)) • ζ n := by
      simp only [leap]
      rw [hcos, hs, smul_smul χ χ, ← sq, hχ]
      module
    have r2 : χ • (leap h σ x p ζ (n + 1)).2 =
        -sin φ • X + cos φ • (χ • Q) + (σ * h * cos (φ / 2)) • ζ n := by
      simp only [leap]
      rw [hcos, hsin, hc]
      module
    have r1' : (leap h σ x p ζ (n + 1)).1 =
        cos φ • X + sin φ • (χ • Q) + (σ * h * sin (φ / 2)) • ζ n := by
      rw [r1, hsin, smul_smul h χ]
    have a1 : cos (((n + 1 : ℕ) : ℝ) * φ) = cos φ * cos (n * φ) - sin φ * sin (n * φ) := by
      rw [← cos_add]; congr 1; push_cast; ring
    have a2 : sin (((n + 1 : ℕ) : ℝ) * φ) = cos φ * sin (n * φ) + sin φ * cos (n * φ) := by
      rw [add_comm (cos φ * _), ← sin_add]; congr 1; push_cast; ring
    have b1 : ∀ k : ℕ, sin ((((n + 1 : ℕ) : ℝ) - k - 1 / 2) * φ) =
        cos φ * sin ((n - k - 1 / 2 : ℝ) * φ) + sin φ * cos ((n - k - 1 / 2 : ℝ) * φ) := fun k => by
      rw [add_comm (cos φ * _), ← sin_add]; congr 1; push_cast; ring
    have b2 : ∀ k : ℕ, cos ((((n + 1 : ℕ) : ℝ) - k - 1 / 2) * φ) =
        cos φ * cos ((n - k - 1 / 2 : ℝ) * φ) - sin φ * sin ((n - k - 1 / 2 : ℝ) * φ) := fun k => by
      rw [← cos_add]; congr 1; push_cast; ring
    have l1 : sin ((((n + 1 : ℕ) : ℝ) - n - 1 / 2) * φ) = sin (φ / 2) := by
      congr 1; push_cast; ring
    have l2 : cos ((((n + 1 : ℕ) : ℝ) - n - 1 / 2) * φ) = cos (φ / 2) := by
      congr 1; push_cast; ring
    constructor
    · rw [sum_range_succ, l1, r1', i1, i2, a1, a2]
      have : ∑ k ∈ range n, (σ * h * sin ((((n + 1 : ℕ) : ℝ) - k - 1 / 2) * φ)) • ζ k =
          cos φ • ∑ k ∈ range n, (σ * h * sin ((n - k - 1 / 2 : ℝ) * φ)) • ζ k +
          sin φ • ∑ k ∈ range n, (σ * h * cos ((n - k - 1 / 2 : ℝ) * φ)) • ζ k := by
        rw [smul_sum, smul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun k _ => by rw [b1]; module
      rw [this]; module
    · rw [sum_range_succ, l2, r2, i1, i2, a1, a2]
      have : ∑ k ∈ range n, (σ * h * cos ((((n + 1 : ℕ) : ℝ) - k - 1 / 2) * φ)) • ζ k =
          cos φ • ∑ k ∈ range n, (σ * h * cos ((n - k - 1 / 2 : ℝ) * φ)) • ζ k -
          sin φ • ∑ k ∈ range n, (σ * h * sin ((n - k - 1 / 2 : ℝ) * φ)) • ζ k := by
        rw [smul_sum, smul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun k _ => by rw [b2]; module
      rw [this]; module

/-- `∑ sin² ((n - k - 1/2) φ) = n/2 - sin (2 n φ) / (4 sin φ)`. -/
theorem sum_sin_sq (φ : ℝ) (n : ℕ) :
    4 * sin φ * ∑ k ∈ range n, sin ((n - k - 1 / 2 : ℝ) * φ) ^ 2 =
      2 * n * sin φ - sin (2 * (n * φ)) := by
  have hr : ∑ k ∈ range n, sin ((n - k - 1 / 2 : ℝ) * φ) ^ 2 =
      ∑ j ∈ range n, sin ((j + 1 / 2 : ℝ) * φ) ^ 2 := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have : k + 1 ≤ n := mem_range.mp hk
    congr 2
    rw [show n - 1 - k = n - (k + 1) by omega, Nat.cast_sub this]
    push_cast; ring
  rw [hr]
  clear hr
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    have h1 : 2 * sin ((n + 1 / 2 : ℝ) * φ) ^ 2 = 1 - cos ((2 * n + 1) * φ) := by
      rw [show (2 * n + 1) * φ = 2 * ((n + 1 / 2 : ℝ) * φ) by ring, cos_two_mul]
      nlinarith [sin_sq_add_cos_sq ((n + 1 / 2 : ℝ) * φ)]
    have h2 : sin (2 * (((n + 1 : ℕ) : ℝ) * φ)) =
        sin ((2 * n + 1) * φ) * cos φ + cos ((2 * n + 1) * φ) * sin φ := by
      rw [← sin_add]; congr 1; push_cast; ring
    have h3 : sin (2 * (n * φ)) =
        sin ((2 * n + 1) * φ) * cos φ - cos ((2 * n + 1) * φ) * sin φ := by
      rw [← sin_sub]; congr 1; ring
    rw [h2, h3]; push_cast
    linear_combination 2 * sin φ * h1

/-- The law of the trajectory endpoint after `K` noisy steps from position law `μ`, with a full
momentum refresh. -/
noncomputable def hmcStep (h σ : ℝ) (K : ℕ) (μ : Measure E) : Measure E :=
  (μ.prod ((stdGaussian E).prod (Measure.pi fun _ : Fin K => stdGaussian E))).map fun w =>
    (leap h σ w.1 w.2.1 (fun k => if hk : k < K then w.2.2 ⟨k, hk⟩ else 0) K).1

/-- The endpoint chain is a linear chain with `a = cos Θ`, `Θ = K φ`. -/
theorem hmcStep_eq (hs : sin (φ / 2) = h / 2) (hc : cos (φ / 2) = χ) (σ : ℝ) (K : ℕ) {c : ℝ}
    (hc2 : c ^ 2 = (χ * sin (K * φ)) ^ 2 +
      (σ * h) ^ 2 * ∑ k ∈ range K, sin ((K - k - 1 / 2 : ℝ) * φ) ^ 2)
    (μ : Measure E) [IsProbabilityMeasure μ] : hmcStep h σ K μ = arStep (cos (K * φ)) c μ := by
  let a : Fin K → ℝ := fun i => σ * h * sin ((K - (i : ℕ) - 1 / 2 : ℝ) * φ)
  let d : ℝ := √(∑ i, a i ^ 2)
  have hd : d ^ 2 = ∑ i, a i ^ 2 := sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)
  have hd' : d ^ 2 = (σ * h) ^ 2 * ∑ k ∈ range K, sin ((K - k - 1 / 2 : ℝ) * φ) ^ 2 := by
    rw [hd, mul_sum, Finset.sum_range]
    exact sum_congr rfl fun i _ => by simp only [a]; ring
  have e : (fun w : E × E × (Fin K → E) =>
      (leap h σ w.1 w.2.1 (fun k => if hk : k < K then w.2.2 ⟨k, hk⟩ else 0) K).1) =
      (fun p : E × E => p.1 + p.2) ∘ Prod.map (cos (K * φ) • ·)
        ((fun p : E × E => p.1 + p.2) ∘
          Prod.map ((χ * sin (K * φ)) • ·) (fun ζ : Fin K → E => ∑ i, a i • ζ i)) := by
    funext w
    rw [(leap_eq hs hc σ _ _ _ K).1, Finset.sum_range]
    simp [a, add_assoc]
  have m1 : Measurable fun ζ : Fin K → E => ∑ i, a i • ζ i := by fun_prop
  have : IsProbabilityMeasure (μ.map (cos (K * φ) • ·)) :=
    by infer_instance
  have inner : ((stdGaussian E).prod (Measure.pi fun _ : Fin K => stdGaussian E)).map
      ((fun p : E × E => p.1 + p.2) ∘
        Prod.map ((χ * sin (K * φ)) • ·) (fun ζ : Fin K → E => ∑ i, a i • ζ i)) = gauss E c := by
    rw [← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map _ _ (by fun_prop) m1, gauss_sum a hd]
    change ((gauss E _).prod (gauss E d)).map _ = _
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_map_add_prod_eq_mul, Pi.mul_apply, charFun_gauss, charFun_gauss, charFun_gauss,
      ← Complex.exp_add, hc2, hd']
    congr 1; push_cast; ring
  rw [hmcStep, e, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), inner]
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_add_prod_eq_mul, Pi.mul_apply, charFun_map_smul, charFun_arStep]

/-- `thm:hmc`: for `sin Θ ≠ 0`, the unique stationary endpoint law is `N(0, (1 + b) I)`. -/
theorem hmc_stationary_iff (h0 : 0 < h) (hs : sin (φ / 2) = h / 2) (hc : cos (φ / 2) = χ)
    (hχ : 0 < χ) (σ : ℝ) (K : ℕ) (hΘ : sin (K * φ) ≠ 0) {b : ℝ}
    (hb : b = -h ^ 2 / 4 + σ ^ 2 * ((K * h ^ 2 - h / χ * sin (K * φ) * cos (K * φ)) /
      (2 * sin (K * φ) ^ 2)))
    (μ : Measure E) [IsProbabilityMeasure μ] :
    hmcStep h σ K μ = μ ↔ μ = gauss E √(1 + b) := by
  let S := ∑ k ∈ range K, sin ((K - k - 1 / 2 : ℝ) * φ) ^ 2
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hsin : sin φ = h * χ := by
    rw [show φ = 2 * (φ / 2) by ring, sin_two_mul, hs, hc]; ring
  have hχ2 : χ ^ 2 = 1 - h ^ 2 / 4 := by
    rw [← hc]; nlinarith [sin_sq_add_cos_sq (φ / 2)]
  have hS : 4 * (h * χ) * S = 2 * K * (h * χ) - 2 * sin (K * φ) * cos (K * φ) := by
    have := sum_sin_sq φ K
    rwa [hsin, sin_two_mul] at this
  let c := √((χ * sin (K * φ)) ^ 2 + (σ * h) ^ 2 * S)
  have hc2 : c ^ 2 = (χ * sin (K * φ)) ^ 2 + (σ * h) ^ 2 * S := sq_sqrt (by positivity)
  have hcs := sin_sq_add_cos_sq (K * φ)
  have ha : |cos (K * φ)| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    have : 0 < sin (K * φ) ^ 2 := by positivity
    linarith
  rw [hmcStep_eq hs hc σ K hc2]
  have hS' : S = K / 2 - sin (K * φ) * cos (K * φ) / (2 * (h * χ)) := by
    field_simp
    linarith
  have hvar : sin (K * φ) ^ 2 * (1 + b) = c ^ 2 := by
    rw [hc2, hb, hS', mul_pow, hχ2]
    field_simp
    ring
  have hb0 : 0 ≤ 1 + b := by
    have h1 : 0 < sin (K * φ) ^ 2 := by positivity
    exact nonneg_of_mul_nonneg_right (hvar ▸ sq_nonneg c) h1
  refine arStep_eq_iff ha ?_ μ
  rw [sq_sqrt hb0, show 1 - cos (K * φ) ^ 2 = sin (K * φ) ^ 2 by linarith, hvar]

/-- The angle `φ = 2 arcsin (h/2)` of the paper meets the hypotheses for `0 < h < 2`. -/
theorem hmc_angle {h : ℝ} (h0 : 0 < h) (h2 : h < 2) :
    sin (2 * arcsin (h / 2) / 2) = h / 2 ∧ cos (2 * arcsin (h / 2) / 2) = √(1 - h ^ 2 / 4) ∧
      0 < √(1 - h ^ 2 / 4) := by
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  refine ⟨sin_arcsin (by linarith) (by linarith), ?_, sqrt_pos.mpr (by nlinarith)⟩
  rw [cos_arcsin]; congr 1; ring

/-- `thm:hmc`, resonance: if `sin Θ = 0`, each trajectory adds `σ² h² K / 2` to the variance. -/
theorem hmc_resonance (hs : sin (φ / 2) = h / 2) (hc : cos (φ / 2) = χ) (hφ : sin φ ≠ 0) (σ : ℝ)
    (K : ℕ) (hΘ : sin (K * φ) = 0) (s : ℝ) (n : ℕ) :
    (hmcStep h σ K)^[n] (gauss E s) = gauss E √(s ^ 2 + n * (σ ^ 2 * h ^ 2 * K / 2)) := by
  have hS : ∑ k ∈ range K, sin ((K - k - 1 / 2 : ℝ) * φ) ^ 2 = K / 2 := by
    have := sum_sin_sq φ K
    rw [sin_two_mul, hΘ] at this
    refine mul_left_cancel₀ (mul_ne_zero four_ne_zero hφ) ?_
    linarith
  have hcos : cos (K * φ) ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq (K * φ)]
  induction n with
  | zero => exact gauss_congr (by rw [sq_sqrt (by positivity)]; simp)
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih,
      hmcStep_eq hs hc σ K (c := √((σ * h) ^ 2 * (K / 2))) (by
        rw [sq_sqrt (by positivity), hS, hΘ]; ring)]
    refine arStep_gauss ?_
    rw [sq_sqrt (by positivity), sq_sqrt (by positivity), sq_sqrt (by positivity), hcos]
    push_cast; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `thm:hmc`: at `Θ = π` the noiseless `K`-step map is `-I`. -/
theorem hmc_half_turn (hs : sin (φ / 2) = h / 2) (hc : cos (φ / 2) = χ) (hχ : χ ≠ 0) {K : ℕ}
    (hΘ : K * φ = π) (x p : E) (ζ : ℕ → E) : leap h 0 x p ζ K = (-x, -p) := by
  obtain ⟨h1, h2⟩ := leap_eq hs hc 0 x p ζ K
  rw [hΘ] at h1 h2
  refine Prod.ext (by simpa using h1) (smul_right_injective E hχ ?_)
  simpa using h2

/-! ### SGHMC -/

/-- `prop:sghmc`(ii), stability: both eigenvalues of the transition matrix, whose trace is
`2 - γ h - h²` and determinant `1 - γ h`, lie inside the unit circle iff `h² + 2 γ h < 4`. -/
theorem sghmc_stable_iff {h γ : ℝ} (h0 : 0 < h) (hγ : 0 < γ) :
    (∀ z : ℂ, z ^ 2 - ((2 - γ * h - h ^ 2 : ℝ) : ℂ) * z + ((1 - γ * h : ℝ) : ℂ) = 0 → ‖z‖ < 1) ↔
      h ^ 2 + 2 * γ * h < 4 := by
  have g0 : 0 < γ * h := by positivity
  have hh : 0 < h ^ 2 := by positivity
  set T := 2 - γ * h - h ^ 2 with hT
  set l := 1 - γ * h with hl
  constructor
  · intro H
    by_contra hcon
    have hp : 1 + T + l ≤ 0 := by rw [hT, hl]; linarith
    have hdisc : 0 ≤ T ^ 2 - 4 * l := by nlinarith [sq_nonneg (T + 2)]
    set r := √(T ^ 2 - 4 * l)
    have hr : r ^ 2 = T ^ 2 - 4 * l := sq_sqrt hdisc
    have hr0 : 0 ≤ r := sqrt_nonneg _
    have hle : (T - r) / 2 ≤ -1 := by
      have : |T + 2| ≤ r := abs_le_sqrt (by nlinarith)
      linarith [le_abs_self (T + 2)]
    have hz := H (((T - r) / 2 : ℝ) : ℂ) (by
      norm_cast
      nlinarith)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz
    linarith [hz.1]
  · intro H z hz
    have hp : 0 < 1 + T + l := by rw [hT, hl]; linarith
    have hq : T < 1 + l := by rw [hT, hl]; linarith
    have hl1 : l < 1 := by rw [hl]; linarith
    have hl2 : -1 < l := by rw [hl]; nlinarith
    have e1 := congrArg Complex.re hz
    have e2 := congrArg Complex.im hz
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.zero_re,
      Complex.zero_im] at e1 e2
    have hn : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    suffices z.re * z.re + z.im * z.im < 1 by
      rw [← hn] at this
      exact (sq_lt_one_iff₀ (norm_nonneg z)).mp this
    by_cases hb : z.im = 0
    · rw [hb] at e1 ⊢
      have h1 : z.re < 1 := by
        by_contra hc; rw [not_lt] at hc
        nlinarith [mul_nonneg (sub_nonneg.mpr hc) (by linarith : 0 ≤ z.re - l)]
      have h2 : -1 < z.re := by
        by_contra hc; rw [not_lt] at hc
        nlinarith [mul_nonneg (by linarith : 0 ≤ -1 - z.re) (by linarith : 0 ≤ -(z.re + l))]
      nlinarith
    · have : T = 2 * z.re := by
        have : z.im * (2 * z.re - T) = 0 := by linarith
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd h' hb
        · linarith
      nlinarith

/-- `prop:sghmc`(ii), variant (V3): with `p = √θ p̃` and `θ = 1 + σ² h / (2 γ)`, the momentum
update with noisy scores on `π` is the update with exact scores on `π^{1/θ}` at step `√θ h` and
friction `γ / √θ`. The position updates agree because `h p = (√θ h) p̃`. -/
theorem sghmc_tempering {h γ : ℝ} (h0 : 0 < h) (hγ : 0 < γ) (σ : ℝ) {θ : ℝ}
    (hθ : θ = 1 + σ ^ 2 * h / (2 * γ)) (q s : E) :
    ((stdGaussian E).prod (stdGaussian E)).map
        (fun w => (1 - γ * h) • (√θ • q) + h • (s + σ • w.1) + √(2 * γ * h) • w.2) =
      (stdGaussian E).map fun ξ => √θ • ((1 - γ / √θ * (√θ * h)) • q + (√θ * h) • (θ⁻¹ • s) +
        √(2 * (γ / √θ) * (√θ * h)) • ξ) := by
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hr : √θ ≠ 0 := (sqrt_pos.mpr hθ0).ne'
  have hrr : √θ * √θ = θ := mul_self_sqrt hθ0.le
  have e1 : γ / √θ * (√θ * h) = γ * h := by field_simp
  have e2 : 2 * (γ / √θ) * (√θ * h) = 2 * γ * h := by field_simp
  have key := gauss_shift (E := E) (a := h * σ) (b := √(2 * γ * h)) (c := √θ * √(2 * γ * h))
    (by rw [mul_pow, sq_sqrt hθ0.le, sq_sqrt (by positivity), hθ]; field_simp; ring)
    ((1 - γ * h) • (√θ • q) + h • s)
  convert key using 2
  · funext w; module
  · funext ξ
    rw [e1, e2, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
      show √θ * (√θ * h) * θ⁻¹ = h by rw [← mul_assoc, hrr]; field_simp,
      mul_comm √θ (1 - γ * h)]

end RTS.Reference
