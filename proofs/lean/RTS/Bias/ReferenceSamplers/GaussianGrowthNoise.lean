import RTS.Bias.ReferenceSamplers.ConstantFrictionBias

/-!
# Noise that grows like `exp(b |x|²)` leaves no second moment (paper: Section 9.3 and `app:state`)

The radial profile of the benchmark is `σ²(x) = σ̄² exp(β (|x|² - D)/√(2D))/Z`.

`gauss_square_top`: `E exp(b |m + s ζ|²) = ∞` as soon as `2 b s² ≥ 1`.
`level_top`: if `X` and `m + t σ(X) ζ` have the same law and `σ² ≥ c exp(b |x|²)`, then `E exp(b |X|²) = ∞`.
`spread`: every `m' + t' σ(X) ζ` with `t' ≠ 0` then has an infinite second moment, and so does `X`.
`euclidean`: every stationary law of a chain `x' = x + h p`, `p' = M + h σ(x') ζ` has `E |x + s p|² = ∞` for every `s`. The
record at the middle of a drift is `s = h/2`. Here `M` is any function of the state and of further randomness, so constant
friction, added noise and a thermostat variable are all covered.
`sghmc`: the statement for `eq:sghmc` and the radial profile. `sgnht`: the same for a thermostat with a friction variable.
-/

open MeasureTheory Measure Real ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace RTS.TextDirRadial

/-- `E[exp(t²/2); t ≥ 0]` is infinite for a standard normal `t`. -/
theorem half_line : ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (exp (t ^ 2 / 2)) ∂gaussianReal 0 1 = ∞ := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, restrict_withDensity measurableSet_Ici,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  have e : ∀ t : ℝ, (gaussianPDF 0 1 * fun t => ENNReal.ofReal (exp (t ^ 2 / 2))) t = ENNReal.ofReal ((√(2 * π))⁻¹) := fun t =>
    by
    rw [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 t)]
    congr 1
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, neg_div]
    rw [mul_assoc, ← exp_add]; simp
  simp only [e]
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ici, ENNReal.mul_top]
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For every shift `m` and factor `s` there is a unit vector `e` with `|m + s ζ|² ≥ s² (e · ζ)²` on the half space `e · ζ ≥
0`. -/
theorem half_space [Nontrivial E] (m : E) (s : ℝ) :
    ∃ e : E, ‖e‖ = 1 ∧ ∀ ζ : E, 0 ≤ ⟪e, ζ⟫ → s ^ 2 * ⟪e, ζ⟫ ^ 2 ≤ ‖m + s • ζ‖ ^ 2 := by
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E zero_le_one
  obtain ⟨e, he, hs⟩ : ∃ e : E, ‖e‖ = 1 ∧ 0 ≤ s * ⟪e, m⟫ := by
    rcases le_total 0 (s * ⟪e₀, m⟫) with h | h
    · exact ⟨e₀, he₀, h⟩
    · exact ⟨-e₀, by rwa [norm_neg], by rw [inner_neg_left]; linarith⟩
  refine ⟨e, he, fun ζ hx => ?_⟩
  have h1 := abs_real_inner_le_norm e (m + s • ζ)
  rw [he, one_mul] at h1
  have h2 : ⟪e, m + s • ζ⟫ ^ 2 ≤ ‖m + s • ζ‖ ^ 2 := by rw [← sq_abs]; gcongr
  rw [inner_add_right, real_inner_smul_right] at h2
  nlinarith [mul_nonneg hs hx, sq_nonneg ⟪e, m⟫]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The exponential of a square has an infinite Gaussian mean when its factor is large enough. -/
theorem gauss_square_top [Nontrivial E] {b s : ℝ} (hb : 0 ≤ b) (hs : 1 ≤ 2 * b * s ^ 2) (m : E) :
    ∫⁻ ζ, ENNReal.ofReal (exp (b * ‖m + s • ζ‖ ^ 2)) ∂stdGaussian E = ∞ := by
  obtain ⟨e, he, key⟩ := half_space m s
  have mf : Measurable ((Ici (0 : ℝ)).indicator fun t => ENNReal.ofReal (exp (t ^ 2 / 2))) :=
    Measurable.indicator (by fun_prop) measurableSet_Ici
  refine top_unique ?_
  calc (∞ : ℝ≥0∞) = ∫⁻ t, (Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal (exp (t ^ 2 / 2))) t ∂gaussianReal 0 1 := by
        rw [lintegral_indicator measurableSet_Ici, half_line]
    _ = ∫⁻ ζ, (Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal (exp (t ^ 2 / 2))) ⟪e, ζ⟫ ∂stdGaussian E := by
        rw [← NoiseMoments.law_inner (E := E) he, lintegral_map mf (by fun_prop)]
    _ ≤ _ := lintegral_mono fun ζ => by
        by_cases h : 0 ≤ ⟪e, ζ⟫
        · rw [indicator_of_mem (mem_Ici.mpr h)]
          refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
          have k := mul_le_mul_of_nonneg_left (key ζ h) hb
          nlinarith [sq_nonneg ⟪e, ζ⟫]
        · rw [indicator_of_notMem (fun h' => h (mem_Ici.mp h'))]; exact zero_le

/-- The part of the second moment of a standard normal number on the half line. -/
noncomputable def k₀ : ℝ≥0∞ := ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (t ^ 2) ∂gaussianReal 0 1

theorem k₀_ne : k₀ ≠ 0 := by
  intro h
  rw [k₀, lintegral_eq_zero_iff (by fun_prop)] at h
  have h1 : ∀ᵐ t ∂(gaussianReal 0 1).restrict (Ici (0 : ℝ)), ENNReal.ofReal (exp (t ^ 2 / 2)) = 1 := by
    filter_upwards [h] with t ht
    have : t ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp ht
    have h0 : t ^ 2 = 0 := le_antisymm this (sq_nonneg t)
    simp [h0]
  have h2 := half_line
  rw [lintegral_congr_ae h1, lintegral_one, Measure.restrict_apply_univ] at h2
  exact (measure_lt_top _ _).ne h2

/-- The second moment of `m + s ζ` is at least a fixed multiple of `s²`. -/
theorem second_ge [Nontrivial E] (m : E) (s : ℝ) :
    ENNReal.ofReal (s ^ 2) * k₀ ≤ ∫⁻ ζ, ENNReal.ofReal (‖m + s • ζ‖ ^ 2) ∂stdGaussian E := by
  obtain ⟨e, he, key⟩ := half_space m s
  have mf : Measurable ((Ici (0 : ℝ)).indicator fun t => ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (t ^ 2)) :=
    Measurable.indicator (by fun_prop) measurableSet_Ici
  calc ENNReal.ofReal (s ^ 2) * k₀
      = ∫⁻ t, (Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (t ^ 2)) t ∂gaussianReal 0 1 := by
        rw [lintegral_indicator measurableSet_Ici, lintegral_const_mul _ (by fun_prop), k₀]
    _ = ∫⁻ ζ, (Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (t ^ 2)) ⟪e, ζ⟫ ∂stdGaussian E := by
        rw [← NoiseMoments.law_inner (E := E) he, lintegral_map mf (by fun_prop)]
    _ ≤ _ := lintegral_mono fun ζ => by
        by_cases h : 0 ≤ ⟪e, ζ⟫
        · rw [indicator_of_mem (mem_Ici.mpr h), ← ENNReal.ofReal_mul (sq_nonneg s)]
          exact ENNReal.ofReal_le_ofReal (key ζ h)
        · rw [indicator_of_notMem (fun h' => h (mem_Ici.mp h'))]; exact zero_le

/-- If `E exp(b |X|²)` is infinite, every variable `m + t σ(X) ζ` with `t ≠ 0` has an infinite second moment. -/
theorem spread [Nontrivial E] {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν] {X m : A → E}
    (mX : Measurable X) (mm : Measurable m) {σ : E → ℝ} (mσ : Measurable σ) {t b c : ℝ} (ht : t ≠ 0) (hc : 0 < c)
    (hσ : ∀ x, c * exp (b * ‖x‖ ^ 2) ≤ σ x ^ 2) (top : ∫⁻ a, ENNReal.ofReal (exp (b * ‖X a‖ ^ 2)) ∂ν = ∞) :
    ∫⁻ q, ENNReal.ofReal (‖m q.1 + (t * σ (X q.1)) • q.2‖ ^ 2) ∂ν.prod (stdGaussian E) = ∞ := by
  have mF : Measurable fun q : A × E => ENNReal.ofReal (‖m q.1 + (t * σ (X q.1)) • q.2‖ ^ 2) := by fun_prop
  rw [lintegral_prod _ mF.aemeasurable]
  refine top_unique ?_
  calc (∞ : ℝ≥0∞) = ENNReal.ofReal (t ^ 2 * c) * k₀ * ∫⁻ a, ENNReal.ofReal (exp (b * ‖X a‖ ^ 2)) ∂ν := by
        rw [top, ENNReal.mul_top]
        exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' k₀_ne
    _ = ∫⁻ a, ENNReal.ofReal (t ^ 2 * c) * k₀ * ENNReal.ofReal (exp (b * ‖X a‖ ^ 2)) ∂ν :=
        (lintegral_const_mul _ (by fun_prop)).symm
    _ ≤ _ := lintegral_mono fun a => by
        refine le_trans ?_ (second_ge (m a) (t * σ (X a)))
        rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
        gcongr
        rw [mul_pow, mul_assoc]
        gcongr
        exact hσ _

/-- If `X` and `m + t σ(X) ζ` have the same law, with `ζ` standard normal and independent of `(X, m)`, and `σ²` grows at least
like `exp(b |x|²)`, then `E exp(b |X|²)` is infinite. -/
theorem level_top [Nontrivial E] {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν] {X m : A → E}
    (mX : Measurable X) (mm : Measurable m) {σ : E → ℝ} (mσ : Measurable σ) {t b c : ℝ} (ht : t ≠ 0) (hb : 0 < b) (hc : 0 < c)
    (hσ : ∀ x, c * exp (b * ‖x‖ ^ 2) ≤ σ x ^ 2)
    (law : (ν.prod (stdGaussian E)).map (fun q => m q.1 + (t * σ (X q.1)) • q.2) = ν.map X) :
    ∫⁻ a, ENNReal.ofReal (exp (b * ‖X a‖ ^ 2)) ∂ν = ∞ := by
  by_contra s1
  have mF : Measurable fun q : A × E => m q.1 + (t * σ (X q.1)) • q.2 := by fun_prop
  have T : ∀ G : E → ℝ≥0∞, Measurable G →
      ∫⁻ a, G (X a) ∂ν = ∫⁻ a, ∫⁻ ζ, G (m a + (t * σ (X a)) • ζ) ∂stdGaussian E ∂ν := fun G mG => by
    rw [← lintegral_map mG mX, ← law, lintegral_map mG mF]
    exact lintegral_prod (fun q : A × E => G (m q.1 + (t * σ (X q.1)) • q.2)) (mG.comp mF).aemeasurable
  -- So the noise level is bounded almost surely, and with it the position.
  have s2 : ∀ᵐ a ∂ν, 2 * b * (t * σ (X a)) ^ 2 < 1 := by
    rw [T (fun x => ENNReal.ofReal (exp (b * ‖x‖ ^ 2))) (by fun_prop)] at s1
    have mI : Measurable fun a => ∫⁻ ζ, ENNReal.ofReal (exp (b * ‖m a + (t * σ (X a)) • ζ‖ ^ 2)) ∂stdGaussian E :=
      Measurable.lintegral_prod_right' (f := fun q : A × E => ENNReal.ofReal (exp (b * ‖m q.1 + (t * σ (X q.1)) • q.2‖ ^ 2)))
        (by fun_prop)
    filter_upwards [ae_lt_top mI s1] with a ha
    by_contra h
    exact ha.ne (gauss_square_top hb.le (not_lt.mp h) (m a))
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 / (2 * b ^ 2 * t ^ 2 * c) := ⟨_, rfl⟩
  have t2 : 0 < t ^ 2 := by positivity
  have s3 : ∀ᵐ a ∂ν, ‖X a‖ ^ 2 < ρ := by
    filter_upwards [s2] with a ha
    have h1 := hσ (X a)
    have h2 : b * ‖X a‖ ^ 2 + 1 ≤ exp (b * ‖X a‖ ^ 2) := add_one_le_exp _
    rw [hρ, lt_div_iff₀ (by positivity)]
    have h3 : c * (b * ‖X a‖ ^ 2) ≤ σ (X a) ^ 2 := le_trans (by gcongr; linarith) h1
    have h4 : 2 * b * t ^ 2 * (c * (b * ‖X a‖ ^ 2)) ≤ 2 * b * t ^ 2 * σ (X a) ^ 2 := by gcongr
    rw [mul_pow] at ha
    nlinarith
  -- One more step leaves every bounded set with positive probability.
  have s4 : ∀ᵐ x ∂(ν.prod (stdGaussian E)).map (fun q => m q.1 + (t * σ (X q.1)) • q.2), ‖x‖ ^ 2 < ρ := by
    rw [law]
    exact (ae_map_iff mX.aemeasurable (measurableSet_lt (by fun_prop) measurable_const)).mpr s3
  have s5 := ae_ae_of_ae_prod ((ae_map_iff mF.aemeasurable (measurableSet_lt (by fun_prop) measurable_const)).mp s4)
  obtain ⟨a, ha⟩ := s5.exists
  have p : 0 < (t * σ (X a)) ^ 2 := by
    rw [mul_pow]
    exact mul_pos t2 (lt_of_lt_of_le (by positivity) (hσ (X a)))
  have one : 1 = 2 * (1 / (2 * (t * σ (X a)) ^ 2)) * (t * σ (X a)) ^ 2 := by
    generalize (t * σ (X a)) ^ 2 = w at p ⊢
    field_simp
  have top := gauss_square_top (E := E) (b := 1 / (2 * (t * σ (X a)) ^ 2)) (s := t * σ (X a)) (by positivity)
    one.le (m a)
  refine absurd top (ne_of_lt ?_)
  calc ∫⁻ ζ, ENNReal.ofReal (exp (1 / (2 * (t * σ (X a)) ^ 2) * ‖m a + (t * σ (X a)) • ζ‖ ^ 2)) ∂stdGaussian E
      ≤ ∫⁻ _ζ, ENNReal.ofReal (exp (1 / (2 * (t * σ (X a)) ^ 2) * ρ)) ∂stdGaussian E := by
        refine lintegral_mono_ae ?_
        filter_upwards [ha] with ζ hζ
        exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by gcongr))
    _ < ∞ := by simp

section chain

variable {Z V : Type*} [MeasurableSpace Z] [MeasurableSpace V]

/-- A Euclidean sampler with noise level `σ(x)` and fresh Gaussian score noise `ζ`: the drift `x' = x + h p` and a momentum
`p' = M + h σ(x') ζ`, where `M` may use the state and further randomness `v`. If `σ² ≥ c exp(b |x|²)`, every stationary law has
`E |x + s p|² = ∞` for every `s`, at every step `h`. -/
theorem euclidean [Nontrivial E] {h b c : ℝ} (hh : h ≠ 0) (hb : 0 < b) (hc : 0 < c) {σ : E → ℝ} (mσ : Measurable σ)
    (hσ : ∀ x, c * exp (b * ‖x‖ ^ 2) ≤ σ x ^ 2) {x p : Z → E} (mx : Measurable x) (mp : Measurable p)
    {F : (Z × V) × E → Z} (mF : Measurable F) {M : Z × V → E} (mM : Measurable M)
    (hx : ∀ q, x (F q) = x q.1.1 + h • p q.1.1) (hp : ∀ q, p (F q) = M q.1 + (h * σ (x q.1.1 + h • p q.1.1)) • q.2)
    (κ : Measure V) [IsProbabilityMeasure κ] (μ : Measure Z) [IsProbabilityMeasure μ]
    (st : ((μ.prod κ).prod (stdGaussian E)).map F = μ) (s : ℝ) :
    ∫⁻ z, ENNReal.ofReal (‖x z + s • p z‖ ^ 2) ∂μ = ∞ := by
  let X : Z × V → E := fun q => x q.1 + h • p q.1
  have mX : Measurable X := by fun_prop
  have mG : ∀ s : ℝ, Measurable fun z : Z => x z + s • p z := fun s => by fun_prop
  have after : ∀ (s : ℝ) q, x (F q) + s • p (F q) = (X q.1 + s • M q.1) + (s * h * σ (X q.1)) • q.2 := fun s q => by
    rw [hx, hp]; simp only [X]; module
  have fstlaw : (μ.prod κ).map Prod.fst = μ := (measurePreserving_fst (μ := μ) (ν := κ)).map_eq
  have law : ((μ.prod κ).prod (stdGaussian E)).map (fun q => (X q.1 + h • M q.1) + (h * h * σ (X q.1)) • q.2) =
      (μ.prod κ).map X := by
    have a : (μ.prod κ).map X = μ.map fun z => x z + h • p z := by
      conv_rhs => rw [← fstlaw]
      rw [Measure.map_map (mG h) measurable_fst]; rfl
    rw [a]
    conv_rhs => rw [← st]
    rw [Measure.map_map (mG h) mF]
    congr 1
    funext q
    exact (after h q).symm
  have top := level_top (ν := μ.prod κ) mX (mX.add (mM.const_smul h)) mσ (t := h * h) (mul_ne_zero hh hh) hb hc hσ law
  -- The second moment of `m + t σ(X) ζ` is infinite for every `t ≠ 0`.
  have back : ∀ s : ℝ, ∫⁻ z, ENNReal.ofReal (‖x z + s • p z‖ ^ 2) ∂μ =
      ∫⁻ q, ENNReal.ofReal (‖(X q.1 + s • M q.1) + (s * h * σ (X q.1)) • q.2‖ ^ 2) ∂(μ.prod κ).prod (stdGaussian E) := fun s =>
        by
    have m1 : Measurable fun z : Z => ENNReal.ofReal (‖x z + s • p z‖ ^ 2) := by fun_prop
    conv_lhs => rw [← st]
    rw [lintegral_map m1 mF]
    exact lintegral_congr fun q => by rw [after]
  rcases eq_or_ne s 0 with rfl | hs
  · -- The position after a step is `X`, whose law is that of `X` one step later.
    rw [back 0]
    have e : ∫⁻ q, ENNReal.ofReal (‖X q‖ ^ 2) ∂μ.prod κ = ∞ := by
      have m2 : Measurable fun y : E => ENNReal.ofReal (‖y‖ ^ 2) := by fun_prop
      rw [← lintegral_map (f := fun y : E => ENNReal.ofReal (‖y‖ ^ 2)) m2 mX, ← law, lintegral_map m2 (by fun_prop)]
      exact spread (m := fun q => X q + h • M q) mX (mX.add (mM.const_smul h)) mσ (mul_ne_zero hh hh) hc hσ top
    have h1 := lintegral_map (μ := (μ.prod κ).prod (stdGaussian E)) (g := Prod.fst)
      (f := fun q => ENNReal.ofReal (‖X q‖ ^ 2)) (by fun_prop) measurable_fst
    rw [(measurePreserving_fst (μ := μ.prod κ) (ν := stdGaussian E)).map_eq, e] at h1
    rw [h1]
    exact lintegral_congr fun q => by simp
  · rw [back s]
    exact spread (m := fun q => X q + s • M q) mX (mX.add (mM.const_smul s)) mσ (mul_ne_zero hs hh) hc hσ top

/-- The noise level of the radial profile, `σ²(x) = v exp(β (|x|² - D)/√(2D))` with `v = σ̄²/E exp(β r)`. -/
noncomputable def radial (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v β : ℝ) (x : E) : ℝ :=
  √(v * exp (β * ((‖x‖ ^ 2 - Module.finrank ℝ E) / √(2 * Module.finrank ℝ E))))

theorem measurable_radial (v β : ℝ) : Measurable (radial E v β) := by unfold radial; fun_prop

theorem radial_ge [Nontrivial E] {v β : ℝ} (hv : 0 < v) (hβ : 0 < β) : ∃ b c : ℝ, 0 < b ∧ 0 < c ∧
    ∀ x : E, c * exp (b * ‖x‖ ^ 2) ≤ radial E v β x ^ 2 := by
  have hD : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have hd : 0 < √(2 * Module.finrank ℝ E) := by positivity
  refine ⟨β / √(2 * Module.finrank ℝ E), v * exp (-(β * Module.finrank ℝ E / √(2 * Module.finrank ℝ E))), by positivity,
    by positivity, fun x => ?_⟩
  rw [radial, sq_sqrt (by positivity), mul_assoc, ← exp_add]
  refine le_of_eq ?_
  congr 2
  field_simp; ring

/-- The two noise vectors of a step as a pair of independent vectors. -/
def pairing (q : ((Fin 2 → E) × E) × E) : (Fin 2 → E) × (Fin 2 → E) := (q.1.1, ![q.2, q.1.2])

theorem pairing_law (μ : Measure (Fin 2 → E)) [IsProbabilityMeasure μ] :
    MeasurePreserving (pairing (E := E)) ((μ.prod (stdGaussian E)).prod (stdGaussian E))
      (μ.prod (Measure.pi fun _ : Fin 2 => stdGaussian E)) := by
  have a1 := measurePreserving_prodAssoc μ (stdGaussian E) (stdGaussian E)
  have a2 := (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := stdGaussian E) (ν := stdGaussian E))
  have a3 := (MeasurePreserving.id μ).prod
    (MeasurePreserving.symm MeasurableEquiv.finTwoArrow (measurePreserving_finTwoArrow (stdGaussian E)))
  have a4 := a3.comp (a2.comp a1)
  have a5 : (Prod.map id MeasurableEquiv.finTwoArrow.symm ∘ Prod.map id Prod.swap ∘ MeasurableEquiv.prodAssoc) =
      pairing (E := E) := by
    funext q
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl
  rwa [a5] at a4

/-- **The radial profile with constant friction.** Every stationary law of `eq:sghmc` has `E |x + s p|² = ∞` for every `s`, at
every step size, friction and added noise. -/
theorem sghmc [Nontrivial E] {h Γ Q₀ v β : ℝ} (hh : h ≠ 0) (hv : 0 < v) (hβ : 0 < β) {μ : Measure (Fin 2 → E)}
    [IsProbabilityMeasure μ] (st : ConstFrictionChain.next h Γ Q₀ (radial E v β) μ = μ) (s : ℝ) :
    ∫⁻ z, ENNReal.ofReal (‖z 0 + s • z 1‖ ^ 2) ∂μ = ∞ := by
  obtain ⟨b, c, hb, hc, hσ⟩ := radial_ge (E := E) hv hβ
  have mσ := measurable_radial (E := E) v β
  generalize radial E v β = σ at st hσ mσ
  have me := pairing_law (E := E) μ
  have mc : Measurable fun z : (Fin 2 → E) × (Fin 2 → E) => ConstFrictionChain.chain h Γ Q₀ σ z.1 z.2 :=
    ConstFrictionChain.chain_meas mσ
  obtain ⟨F, hF⟩ : ∃ F : ((Fin 2 → E) × E) × E → Fin 2 → E, F = (fun z => ConstFrictionChain.chain h Γ Q₀ σ z.1 z.2) ∘ pairing :=
    ⟨_, rfl⟩
  have st' : ((μ.prod (stdGaussian E)).prod (stdGaussian E)).map F = μ := by
    rw [hF, ← Measure.map_map mc me.measurable, me.map_eq]; exact st
  refine euclidean (Z := Fin 2 → E) (V := E) (x := fun z => z 0) (p := fun z => z 1) hh hb hc mσ hσ (by fun_prop) (by fun_prop)
    (F := F) (by rw [hF]; exact mc.comp me.measurable)
    (M := fun q => (1 - Γ * h) • q.1 1 - h • (q.1 0 + h • q.1 1) + √Q₀ • q.2) (by fun_prop)
    (fun q => ?_) (fun q => ?_) (stdGaussian E) μ st' s
  · simp [hF, pairing, ConstFrictionChain.chain_eq, ConstFrictionChain.det]
  · simp only [hF, pairing, Function.comp_apply, ConstFrictionChain.chain_eq, ConstFrictionChain.det, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    module

/-- One step of a thermostat with friction variable `ξ`, added noise of strength `A` and thermal mass `Q` on `Normal(0, I)`. -/
noncomputable def nose (h A Q : ℝ) (σ : E → ℝ) (q : ((E × E × ℝ) × E) × E) : E × E × ℝ :=
  let y := q.1.1.1 + h • q.1.1.2.1
  let p := (1 - h * q.1.1.2.2) • q.1.1.2.1 - h • y + √(2 * A * h) • q.1.2 + (h * σ y) • q.2
  (y, p, q.1.1.2.2 + h / Q * (‖p‖ ^ 2 / Module.finrank ℝ E - 1))

/-- **The radial profile with a thermostat variable.** Every stationary law of SGNHT has `E |x + s p|² = ∞` for every `s`. -/
theorem sgnht [Nontrivial E] {h A Q v β : ℝ} (hh : h ≠ 0) (hv : 0 < v) (hβ : 0 < β) {μ : Measure (E × E × ℝ)}
    [IsProbabilityMeasure μ]
    (st : ((μ.prod (stdGaussian E)).prod (stdGaussian E)).map (nose h A Q (radial E v β)) = μ) (s : ℝ) :
    ∫⁻ z, ENNReal.ofReal (‖z.1 + s • z.2.1‖ ^ 2) ∂μ = ∞ := by
  obtain ⟨b, c, hb, hc, hσ⟩ := radial_ge (E := E) hv hβ
  have mσ := measurable_radial (E := E) v β
  refine euclidean (Z := E × E × ℝ) (V := E) (x := fun z => z.1) (p := fun z => z.2.1) hh hb hc mσ hσ
    (by fun_prop) (by fun_prop) (F := nose h A Q (radial E v β)) (by unfold nose; fun_prop)
    (M := fun q => (1 - h * q.1.2.2) • q.1.2.1 - h • (q.1.1 + h • q.1.2.1) + √(2 * A * h) • q.2) (by fun_prop)
    (fun q => rfl) (fun q => rfl) (stdGaussian E) μ st s

end chain

end RTS.TextDirRadial
