import RTS.Bias.SmallArcs.SmallArcBias
import RTS.Basics.MarkovChains.SquaredJumpSharp
import RTS.Dynamics.Flow.RadialTargetFlow

/-!
# The series for the chain, and existence of the radial chain (paper: `res:clean-series`, `prop:reduction`)

`sol_of_growth` turns a solution of the Poisson equation with exponential growth, as the bias theorem of the refreshed
chain provides it, into a `CleanSeries.Sol`. At small arcs all solutions with the same source have the same bias
(`bias_unique`), so the series holds for every pair `(α₂, β₂)` (`series_scheme`). `chain_series` is the series for the
bias of any laws that satisfy the bias theorem. `reduction_ray` is part (i) of `prop:reduction` for the flow, and
`reduction_exists` constructs the chains of `RadialChain.reduction`.
-/

open Real Set MeasureTheory Measure Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.CleanSeriesChain

open Sampler FlowMap RadialChain CleanSeriesGap CleanSeriesPoly CleanSeriesSource CleanSeries ReversibleChain
open GaussianStart (L0)
open ShadowDensity (fld)
open ShadowThm (scr Hess)
open KdkGeneral (phiD)
open ShadowMain (phiW)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E]

omit [Nontrivial E] in
/-- A function of exponential growth is in `L²(π)`. -/
theorem memLp_of_growth {a : E → ℝ} (ma : Measurable a) {A C : ℝ} (ha : ∀ x, |a x| ≤ A * exp (C * ‖x‖)) :
    MemLp a 2 (stdGaussian E) := by
  rw [memLp_two_iff_integrable_sq ma.aestronglyMeasurable]
  refine ((int_weight (E := E) 0 (2 * C)).const_mul (A ^ 2)).mono' (ma.pow_const 2).aestronglyMeasurable (.of_forall fun x => ?_)
  have h := pow_le_pow_left₀ (abs_nonneg _) (ha x) 2
  have e : exp (C * ‖x‖) ^ 2 = exp (2 * C * ‖x‖) := by rw [sq, ← exp_add]; congr 1; ring
  rw [sq_abs, mul_pow, e] at h
  rw [Real.norm_of_nonneg (sq_nonneg _), pow_zero, one_mul]
  exact h

/-- A solution of the Poisson equation at every point, with exponential growth and mean zero, is a solution in `L²(π)`. -/
theorem sol_of_growth (hD : 2 ≤ Module.finrank ℝ E) {S : ℝ} {φ : Phase E → ℝ} (cφ : Continuous φ)
    {a : E → ℝ} (ma : Measurable a) {A C : ℝ}
    (ha : ∀ x, |a x| ≤ A * exp (C * ‖x‖)) (h0 : ∫ x, a x ∂stdGaussian E = 0)
    (h : ∀ x, a x - ∫ u : Dir E, a (flow (fld (scr L0)) S (x, u)).1 ∂unif E =
      ∫ u : Dir E, (φ (flow (fld (scr L0)) S (x, u)) - φ (x, u)) ∂unif E) : Sol S φ a := by
  have hF : LocallyLipschitz (fld (scr (L0 : E → ℝ))) := by rw [fld_eq hD]; exact pull_lip _
  refine ⟨memLp_of_growth ma ha, h0, .of_forall fun x => ?_⟩
  have c1 : Continuous fun u : Dir E => (x, u) := by fun_prop
  have i1 : Integrable (fun u : Dir E => φ (x, u)) (unif E) := SphereMoments.integrable_dir (cφ.comp c1)
  have i2 : Integrable (fun u : Dir E => φ (flow (fld (scr L0)) S (x, u))) (unif E) :=
    SphereMoments.integrable_dir (cφ.comp ((continuous_flow_right hF S).comp c1))
  rw [h x, integral_sub i2 i1]

/-- The bias in terms of `E a |x|²`. -/
theorem bias_eq {S : ℝ} {φ : Phase E → ℝ} {a : E → ℝ} (h : Sol S φ a) :
    bias a = (∫ x, a x * ‖x‖ ^ 2 ∂stdGaussian E) / Module.finrank ℝ E := by
  have mR : MemLp (fun x : E => ‖x‖ ^ 2) 2 (stdGaussian E) := by simpa using pow_memLp (E := E) 1
  have i1 : Integrable (fun x => a x * ‖x‖ ^ 2) (stdGaussian E) := h.lp.integrable_mul mR
  have i2 : Integrable (fun x => a x * (Module.finrank ℝ E : ℝ)) (stdGaussian E) := (h.lp.integrable (by norm_num)).mul_const _
  rw [bias]
  simp only [mul_sub]
  rw [integral_sub i1 i2, integral_mul_const, h.mean, zero_mul, sub_zero]

/-- At small arcs all solutions with the same source have the same bias. -/
theorem bias_unique (hD : 2 ≤ Module.finrank ℝ E) : ∃ S₀ : ℝ, 0 < S₀ ∧ ∀ S : ℝ, 0 < S → S ≤ S₀ →
    ∀ (φ : Phase E → ℝ) (a a' : E → ℝ),
    Sol S φ a → Sol S φ a' → bias a = bias a' := by
  have D2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by linarith
  have l0 : 0 < lm E := by unfold lm; positivity
  have l1 : lm E ≤ 1 := by unfold lm; rw [div_le_one (by positivity)]; linarith
  obtain ⟨S₀, p0, p1, -, hg⟩ := gap (hcD hD) hD
  have S1 : S₀ ≤ 1 := p1.trans (by rw [div_le_one (by positivity)]; linarith)
  refine ⟨S₀, p0, fun S hS hS2 φ a a' h h' => ?_⟩
  have k1 : lm E * S ^ 2 ≤ 1 := by
    have := mul_le_mul l1 (pow_le_one₀ hS.le (hS2.trans S1) (n := 2)) (sq_nonneg S) zero_le_one
    linarith
  have e := h.eq
  have e' := h'.eq
  rw [fld_eq hD] at e e'
  have m := flow_pres (hcD hD) hD S (E := E)
  have hd : (h.lp.toLp a - h'.lp.toLp a') - PP m (h.lp.toLp a - h'.lp.toLp a') = 0 := by
    rw [map_sub]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (h.lp.toLp a - h'.lp.toLp a') (PP m (h.lp.toLp a) - PP m (h'.lp.toLp a')),
      Lp.coeFn_sub (h.lp.toLp a) (h'.lp.toLp a'), Lp.coeFn_sub (PP m (h.lp.toLp a)) (PP m (h'.lp.toLp a')),
      h.lp.coeFn_toLp, h'.lp.coeFn_toLp, PP_ae m h.lp, PP_ae m h'.lp, e, e', Lp.coeFn_zero ℝ 2 (stdGaussian E)] with
          x f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
    rw [f1, Pi.sub_apply, f2, f3, Pi.sub_apply, Pi.sub_apply, f4, f5, f6, f7, f10, Pi.zero_apply]
    linear_combination f8 - f9
  have pr := pairing hD hS k1 (hg S ⟨hS.le, hS2⟩) hd
  rw [norm_zero, zero_mul] at pr
  have z : ⟪h.lp.toLp a - h'.lp.toLp a', gR E (hcD hD) hD⟫ = 0 := by
    by_contra hne
    exact absurd pr (not_le.mpr (mul_pos (mul_pos l0 (pow_pos hS 2)) (abs_pos.mpr hne)))
  have mg := gR_memLp (hcD hD) hD (E := E)
  have i1 : Integrable (fun x : E => a x * (‖x‖ ^ 2 - Module.finrank ℝ E)) (stdGaussian E) := h.lp.integrable_mul mg
  have i2 : Integrable (fun x : E => a' x * (‖x‖ ^ 2 - Module.finrank ℝ E)) (stdGaussian E) := h'.lp.integrable_mul mg
  have ip : ⟪h.lp.toLp a - h'.lp.toLp a', gR E (hcD hD) hD⟫ =
      ∫ x, a x * (‖x‖ ^ 2 - Module.finrank ℝ E) ∂stdGaussian E - ∫ x, a' x * (‖x‖ ^ 2 - Module.finrank ℝ E) ∂stdGaussian E := by
    rw [← integral_sub i1 i2, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (h.lp.toLp a) (h'.lp.toLp a'), h.lp.coeFn_toLp, h'.lp.coeFn_toLp,
        mg.coeFn_toLp] with x f1 f2 f3 f4
    rw [f1, Pi.sub_apply, f2, f3, gR, f4]
    simp; ring
  rw [bias, bias, sub_eq_zero.mp (ip.symm.trans z)]

/-- **`res:clean-series` with (ii).** At small arcs every solution for the pair `(α₂, β₂)` has the bias `12 β₂` times the series,
up to `12 |β₂| C S⁶`. The pair of DKD is `(-1/24, 1/12)`, and the pair of KDK is `(1/12, -1/24)`. -/
theorem series_scheme (hD : 2 ≤ Module.finrank ℝ E) : ∃ S₀ C : ℝ, 0 < S₀ ∧ ∀ S : ℝ, 0 < S → S ≤ S₀ → ∀ (α β : ℝ) (a : E → ℝ),
    Sol S (phiW α β (Hess L0) (scr L0)) a → |bias a - 12 * β * series (Module.finrank ℝ E) S| ≤ |12 * β| * (C * S ^ 6) := by
  obtain ⟨S₀, C, p0, H⟩ := clean_series (E := E) hD
  obtain ⟨S₁, p1, U⟩ := bias_unique (E := E) hD
  refine ⟨min S₀ S₁, C, lt_min p0 p1, fun S hS hS2 α β b hb => ?_⟩
  obtain ⟨⟨a, ha⟩, h1⟩ := H S hS (hS2.trans (min_le_left _ _))
  obtain ⟨h2, h3⟩ := (scheme hD S α β).1 a ha
  have h4 : |bias a - series (Module.finrank ℝ E) S| ≤ C * S ^ 6 := h1 a ha
  rw [U S hS (hS2.trans (min_le_right _ _)) _ b _ hb h2, h3, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)

/-- **`res:clean-series` for the chain.** Let the laws `μ K` satisfy the bias theorem at the arc `S ≤ S₀`, that is
`μ_K f = π f + κ_K (π(a f) + o(1))` uniformly over `|f| ≤ e^{λ|x|}`. Here `κ_K = h²`, and `a` solves the Poisson equation
`a - P_S a = E_u [φ(φ_S(x, u)) - φ(x, u)]` at every point for the pair `(α₂, β₂)`. Then `b/h²`, with `b = E|x|²/D - 1`, is
eventually within `12 |β₂| C S⁶ + ε` of `12 β₂` times the series, for every `ε > 0`. -/
theorem chain_series (hD : 2 ≤ Module.finrank ℝ E) : ∃ S₀ C : ℝ, 0 < S₀ ∧ ∀ S : ℝ, 0 < S → S ≤ S₀ → ∀ (α β : ℝ) (a : E → ℝ),
    Measurable a → (∃ A B : ℝ, ∀ x, |a x| ≤ A * exp (B * ‖x‖)) → ∫ x, a x ∂stdGaussian E = 0 →
    (∀ x, a x - ∫ u : Dir E, a (flow (fld (scr L0)) S (x, u)).1 ∂unif E =
      ∫ u : Dir E, (phiW α β (Hess L0) (scr L0) (flow (fld (scr L0)) S (x, u)) - phiW α β (Hess L0) (scr L0) (x, u)) ∂unif E) →
    ∀ (μ : ℕ → Measure E) (κ : ℕ → ℝ) (lw : ℝ), 0 < lw → (∀ᶠ K in atTop, 0 < κ K) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ K in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ exp (lw * ‖x‖)) →
      |∫ y, f y ∂μ K - ∫ y, f y ∂stdGaussian E - κ K * ∫ x, a x * f x ∂stdGaussian E| ≤ ε * κ K) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ K in atTop, |((∫ y, ‖y‖ ^ 2 ∂μ K) / Module.finrank ℝ E - 1) / κ K -
      12 * β * series (Module.finrank ℝ E) S| ≤ |12 * β| * (C * S ^ 6) + ε := by
  have D2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by linarith
  obtain ⟨S₀, C, p0, H⟩ := series_scheme (E := E) hD
  refine ⟨S₀, C, p0, fun S hS hS2 α β a ma ⟨A, B, ha⟩ a0 he μ κ lw l0 k0 hb ε ε0 => ?_⟩
  have cW : Continuous (phiW α β (Hess (L0 : E → ℝ)) (scr L0)) :=
    (((phiD_cont hD (E := E)).const_mul (12 * β)).add_const (α + β / 2)).congr fun z => (phiW_eq α β z).symm
  have hs := sol_of_growth hD cW ma ha a0 he
  have h1 := H S hS hS2 α β a hs
  rw [bias_eq hs] at h1
  have hc : 0 < lw ^ 2 / 2 := by positivity
  have mR : ∫ y : E, ‖y‖ ^ 2 ∂stdGaussian E = Module.finrank ℝ E := by
    have i : Integrable (fun x : E => ‖x‖ ^ 2) (stdGaussian E) := by
      have := pow_memLp (E := E) 1
      simp only [pow_one] at this
      exact this.integrable (by norm_num)
    have := mean_R (hcD hD) hD (E := E)
    rw [integral_sub i (integrable_const _)] at this
    simp at this; linarith
  filter_upwards [k0, hb (ε * Module.finrank ℝ E * (lw ^ 2 / 2)) (by positivity)] with K kK h2
  have h3 := h2 (fun y => lw ^ 2 / 2 * ‖y‖ ^ 2) (by fun_prop) fun x => by
    have := quadratic_le_exp_of_nonneg (mul_nonneg l0.le (norm_nonneg x))
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg l0.le (norm_nonneg x)]
  have e1 : ∫ x, a x * (lw ^ 2 / 2 * ‖x‖ ^ 2) ∂stdGaussian E = lw ^ 2 / 2 * ∫ x, a x * ‖x‖ ^ 2 ∂stdGaussian E := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x => by ring)
  rw [e1, integral_const_mul, integral_const_mul, mR] at h3
  set I := ∫ y, ‖y‖ ^ 2 ∂μ K
  set J := ∫ x, a x * ‖x‖ ^ 2 ∂stdGaussian E
  have h4 : |(I / Module.finrank ℝ E - 1) / κ K - J / Module.finrank ℝ E| ≤ ε := by
    have e : lw ^ 2 / 2 * I - lw ^ 2 / 2 * Module.finrank ℝ E - κ K * (lw ^ 2 / 2 * J) =
        (lw ^ 2 / 2 * Module.finrank ℝ E * κ K) * ((I / Module.finrank ℝ E - 1) / κ K - J / Module.finrank ℝ E) := by
      field_simp
    rw [e, abs_mul, abs_of_pos (by positivity)] at h3
    refine le_of_mul_le_mul_left (h3.trans (le_of_eq (by ring))) (by positivity : 0 < lw ^ 2 / 2 * Module.finrank ℝ E * κ K)
  have := abs_sub_le ((I / Module.finrank ℝ E - 1) / κ K) (J / Module.finrank ℝ E) (12 * β * series (Module.finrank ℝ E) S)
  linarith

omit [Nontrivial E] in
/-- **`prop:reduction`(i) for the flow.** A ray stays in the plane of `x(0)` and `u(0)`, the pair `(R, q) = (|x|², x·u)`
solves `eq:Rq`, and `(R - q²) e^{-cR}` is constant along it. This constant lies in `[0, (D-1)/e]`, and it is `(D-1)/e` only for
`(R, q) = (D-1, 0)`. -/
theorem reduction_ray (hD : 2 ≤ Module.finrank ℝ E) {c : ℝ} (hc : c = 1 / ((Module.finrank ℝ E : ℝ) - 1)) (z : Phase E)
    {φ : ℝ → Phase E} (hφ : φ = fun t => flow (pull c) t z) :
    (∀ t, (φ t).1 ∈ Submodule.span ℝ {z.1, (z.2 : E)} ∧ ((φ t).2 : E) ∈ Submodule.span ℝ {z.1, (z.2 : E)}) ∧
    (∀ t, HasDerivAt (fun t => ‖(φ t).1‖ ^ 2) (2 * ⟪(φ t).1, ((φ t).2 : E)⟫) t) ∧
    (∀ t, HasDerivAt (fun t => ⟪(φ t).1, ((φ t).2 : E)⟫) (1 - c * (‖(φ t).1‖ ^ 2 - ⟪(φ t).1, ((φ t).2 : E)⟫ ^ 2)) t) ∧
    (∀ t, (‖(φ t).1‖ ^ 2 - ⟪(φ t).1, ((φ t).2 : E)⟫ ^ 2) * exp (-(c * ‖(φ t).1‖ ^ 2)) =
      (‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2) * exp (-(c * ‖z.1‖ ^ 2))) ∧
    0 ≤ (‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2) * exp (-(c * ‖z.1‖ ^ 2)) ∧
    (‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2) * exp (-(c * ‖z.1‖ ^ 2)) ≤ ((Module.finrank ℝ E : ℝ) - 1) / exp 1 ∧
    ((‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2) * exp (-(c * ‖z.1‖ ^ 2)) = ((Module.finrank ℝ E : ℝ) - 1) / exp 1 ↔
      ‖z.1‖ ^ 2 = (Module.finrank ℝ E : ℝ) - 1 ∧ ⟪z.1, (z.2 : E)⟫ = 0) := by
  have D2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have c0 : 0 < c := by rw [hc]; exact one_div_pos.mpr (by linarith)
  have ci : 1 / c = (Module.finrank ℝ E : ℝ) - 1 := by rw [hc, one_div_one_div]
  have ce : 1 / (c * exp 1) = ((Module.finrank ℝ E : ℝ) - 1) / exp 1 := by rw [← ci]; field_simp
  have e : (pull c : E → E) = fun x => c • FlowRadial.rs (fun _ => 1 / 2) x := by
    funext x; rw [pull, FlowRadial.rs]; module
  have dg : ∀ r : ℝ, HasDerivAt (fun r : ℝ => r / 2) (1 / 2) r := fun r => (hasDerivAt_id r).div_const 2
  obtain ⟨h1, h2, h3, h4⟩ := FlowRadial.radial_targets (c := c) dg (LipschitzWith.const (1 / 2 : ℝ)).locallyLipschitz z
    (hφ.trans (by rw [e]))
  have hq := red_mem z
  simp only [red] at hq
  have b := bouguer_bound c0 hq
  have b2 := bouguer_eq_iff c0 hq
  rw [ce] at b b2
  rw [ci] at b2
  refine ⟨h1, h2, fun t => (h3 t).congr_deriv (by ring), fun t => ?_, b.1, b.2, b2⟩
  have h5 := h4 t
  have r : ∀ r : ℝ, 2 * c * (r / 2) = c * r := fun r => by ring
  simp only [r] at h5
  exact h5

omit [Nontrivial E] in
/-- **The chains of `RadialChain.reduction` exist**, for every start law without an atom at the origin: at the ends of
any trajectory of drifts and exact kicks, and at the ends of the exact flow. -/
theorem reduction_exists (hD : 2 ≤ Module.finrank ℝ E) {c : ℝ} (hc : c = 1 / ((Module.finrank ℝ E : ℝ) - 1)) (μ : Measure E)
    [IsProbabilityMeasure μ] (h0 : μ {0} = 0) :
    (∀ l : List Sub, ∃ (Q : Measure (ℕ → E)) (ℱ : Filtration ℕ MeasurableSpace.pi), IsProbabilityMeasure Q ∧
      Chain Q ℱ (ends (run (fun (_ : Unit) => pull c) (l.map fun m => (m, ())))) μ (fun k ω => ω k) ∧
      Chain Q ℱ (radK (Module.finrank ℝ E) (runR c l)) (μ.map fun y => ‖y‖ ^ 2) (fun k ω => ‖ω k‖ ^ 2) ∧
          ∀ k, ∀ᵐ ω ∂Q, 0 < ‖ω k‖ ^ 2) ∧
    ∀ S : ℝ, ∃ (Q : Measure (ℕ → E)) (ℱ : Filtration ℕ MeasurableSpace.pi), IsProbabilityMeasure Q ∧
      Chain Q ℱ (ends (flow (pull c) S)) μ (fun k ω => ω k) ∧
      Chain Q ℱ (radK (Module.finrank ℝ E) (flowR c S)) (μ.map fun y => ‖y‖ ^ 2) (fun k ω => ‖ω k‖ ^ 2) ∧
          ∀ k, ∀ᵐ ω ∂Q, 0 < ‖ω k‖ ^ 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have mg : Measurable fun p : E × Unit => pull c p.1 := by unfold pull; fun_prop
  refine ⟨fun l => ?_, fun S => ?_⟩
  · have := ends_markov (measurable_run' (g := fun (_ : Unit) => pull c) mg (l.map fun m => (m, ()))).1
    have C := EssSharp.exists_chain (ends (run (fun (_ : Unit) => pull c) (l.map fun m => (m, ())))) μ
    have R := (reduction hD hc).2.2.2.1 l C
    exact ⟨_, _, inferInstance, C, R.1, R.2 h0⟩
  · have := ends_markov (measurable_flow_right (pull_lip (E := E) c) S)
    have C := EssSharp.exists_chain (ends (flow (pull c) S)) μ
    have R := (reduction hD hc).2.2.2.2 S C
    exact ⟨_, _, inferInstance, C, R.1, R.2 h0⟩

end RTS.CleanSeriesChain
