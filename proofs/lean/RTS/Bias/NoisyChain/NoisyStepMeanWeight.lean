import RTS.Bias.NoisyChain.NoisyStepUniform

/-!
# The mean weight of one noisy step (paper: `thm:averaged`(ii), `lem:onestep-noise`)

`mE L t τ σ z` is the mean of `e^{-w}` over the noise of one DKD step, where `w` is its energy error. `mean_one`: it differs from `1` by at most
`t³ A e^{B|x|}` for every start `x`, uniformly in the noise level `|σ| ≤ σ̄` and in the factor `1 + τ` of the score, `|τ| ≤ X t²`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.BiasOne

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasTame AvgKick AvgGauss

theorem exp3 (x : ℝ) : |exp (-x) - (1 - x + x ^ 2 / 2)| ≤ |x| ^ 3 * exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ((-x : ℝ) : ℂ) 3
  have e : Complex.exp ((-x : ℝ) : ℂ) - ∑ k ∈ Finset.range 3, ((-x : ℝ) : ℂ) ^ k / k.factorial = ((exp (-x) - (1 - x + x ^ 2 / 2) : ℝ) : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast; ring
  rw [e, Complex.norm_real, Complex.norm_real, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

/-- From the third-order expansion of the exponent to the third-order expansion of the weight. -/
theorem weight_alg {Δ mm b' t a₁ a₂ a₃ a₄ : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (h1 : |Δ| ≤ t * a₁) (h2 : |Δ - mm| ≤ t ^ 3 * a₂) (h3 : |mm - b'| ≤ t ^ 2 * a₃)
    (h4 : |b'| ≤ t * a₄) (n1 : 0 ≤ a₁) (n2 : 0 ≤ a₂) (n3 : 0 ≤ a₃) (n4 : 0 ≤ a₄) :
    |exp (-Δ) - (1 - mm + b' ^ 2 / 2)| ≤ t ^ 3 * (a₁ ^ 3 * exp |Δ| + a₂ + (a₂ + a₃) * (a₁ + a₄)) := by
  have p1 := exp3 Δ
  have p2 : |Δ| ^ 3 * exp |Δ| ≤ t ^ 3 * (a₁ ^ 3 * exp |Δ|) := by
    have := pow_le_pow_left₀ (abs_nonneg Δ) h1 3
    calc _ ≤ (t * a₁) ^ 3 * exp |Δ| := mul_le_mul_of_nonneg_right this (exp_pos _).le
      _ = _ := by ring
  have t32 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one t0 t1 (by norm_num)
  have p3 : |Δ - b'| ≤ t ^ 2 * (a₂ + a₃) := by
    have e : Δ - b' = (Δ - mm) + (mm - b') := by ring
    rw [e, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (h2.trans (mul_le_mul_of_nonneg_right t32 n2)) h3)
  have p4 : |Δ + b'| ≤ t * (a₁ + a₄) := by rw [mul_add]; exact (abs_add_le _ _).trans (add_le_add h1 h4)
  have p5 : |Δ ^ 2 - b' ^ 2| ≤ t ^ 3 * ((a₂ + a₃) * (a₁ + a₄)) := by
    rw [sq_sub_sq, abs_mul]
    calc |Δ + b'| * |Δ - b'| ≤ (t * (a₁ + a₄)) * (t ^ 2 * (a₂ + a₃)) := mul_le_mul p4 p3 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have e : exp (-Δ) - (1 - mm + b' ^ 2 / 2) = (exp (-Δ) - (1 - Δ + Δ ^ 2 / 2)) - (Δ - mm) + (Δ ^ 2 - b' ^ 2) / 2 := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have q := abs_sub (exp (-Δ) - (1 - Δ + Δ ^ 2 / 2)) (Δ - mm)
  rw [abs_div, abs_two]
  have : 0 ≤ |Δ ^ 2 - b' ^ 2| := abs_nonneg _
  have e2 : t ^ 3 * (a₁ ^ 3 * exp |Δ| + a₂ + (a₂ + a₃) * (a₁ + a₄)) = t ^ 3 * (a₁ ^ 3 * exp |Δ|) + t ^ 3 * a₂ + t ^ 3 * ((a₂ + a₃) * (a₁ + a₄)) := by ring
  rw [e2]; linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- The increment of `L`. -/
theorem L_diff (h : Tame L m b M Γ γ) (x y : E) : |L y - L x| ≤ (‖scr L 0‖ + M * (‖x‖ + ‖y - x‖)) * ‖y - x‖ := by
  have M0 := h.M0
  have hc := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := L) (f' := fun x => InnerProductSpace.toDual ℝ E (-(scr L x)))
    (s := Metric.closedBall x ‖y - x‖) (C := ‖scr L 0‖ + M * (‖x‖ + ‖y - x‖)) (fun y _ => (h.score.grad y).hasFDerivAt.hasFDerivWithinAt)
    (fun v hv => by
      rw [LinearIsometryEquiv.norm_map, norm_neg]
      refine (h.growth v).trans ?_
      rw [Metric.mem_closedBall, dist_eq_norm] at hv
      have := norm_le_norm_add_norm_sub' v x
      have := mul_le_mul_of_nonneg_left (this.trans (add_le_add le_rfl hv)) M0.le
      linarith)
    (convex_closedBall _ _) (Metric.mem_closedBall_self (norm_nonneg _)) (by rw [Metric.mem_closedBall, dist_eq_norm])
  exact hc

/-- A crude bound for the energy error of one noisy step. -/
theorem e1_crude (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {Sg : ℝ} (Sg0 : 0 ≤ Sg) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ τ, |τ| ≤ 1 → ∀ σ, |σ| ≤ Sg → ∀ (z : Phase E) (ζ : E),
      |e1 L t z ((nn⁻¹ * (1 + τ)) • (scr L (z.1 + (t / 2) • (z.2 : E)) + σ • ζ))| ≤ t * (C * (1 + ‖z.1‖) + 2 * Sg * ‖ζ‖) := by
  obtain ⟨c0, cp, c1, cc⟩ := cod_facts (E := E) hD
  have M0 := h.M0
  have s0 := norm_nonneg (scr L 0)
  refine ⟨3 * (‖scr L 0‖ + M), by positivity, fun t t0 t1 τ τ1 σ hσ z ζ => ?_⟩
  obtain ⟨x, u⟩ := z
  have tau := abs_le.mp τ1
  have x0 := norm_nonneg x
  have z0 := norm_nonneg ζ
  obtain ⟨y, hy⟩ : ∃ y : E, y = x + (t / 2) • (u : E) := ⟨_, rfl⟩
  have ny : ‖y‖ ≤ ‖x‖ + 1 := by
    rw [hy]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
  have sy := h.growth y
  have p1 : 0 ≤ ‖scr L 0‖ * ‖x‖ := by positivity
  have My : M * ‖y‖ ≤ M * (‖x‖ + 1) := mul_le_mul_of_nonneg_left ny M0.le
  have sy' : ‖scr L y‖ ≤ (‖scr L 0‖ + M) * (1 + ‖x‖) := by nlinarith
  obtain ⟨w, hw⟩ : ∃ w : E, w = t • ((nn⁻¹ * (1 + τ)) • (scr L y + σ • ζ)) := ⟨_, rfl⟩
  have e : e1 L t (x, u) ((nn⁻¹ * (1 + τ)) • (scr L (x + (t / 2) • (u : E)) + σ • ζ)) = L (y + (t / 2) • (KK w u : E)) - L x + nn * log (ZK w u) := by
    simp only [e1]; rw [← hy, ← hw]
  change |e1 L t (x, u) ((nn⁻¹ * (1 + τ)) • (scr L (x + (t / 2) • (u : E)) + σ • ζ))| ≤ t * (3 * (‖scr L 0‖ + M) * (1 + ‖x‖) + 2 * Sg * ‖ζ‖)
  rw [e]
  have nw : nn * ‖w‖ ≤ t * (2 * ((‖scr L 0‖ + M) * (1 + ‖x‖) + Sg * ‖ζ‖)) := by
    rw [hw, norm_smul, norm_smul, Real.norm_of_nonneg t0, norm_mul, Real.norm_of_nonneg cp.le, Real.norm_of_nonneg (by linarith [tau.1] : 0 ≤ 1 + τ)]
    have h1 : ‖scr L y + σ • ζ‖ ≤ (‖scr L 0‖ + M) * (1 + ‖x‖) + Sg * ‖ζ‖ := by
      refine (norm_add_le _ _).trans (add_le_add sy' ?_)
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hσ z0
    calc nn * (t * (nn⁻¹ * (1 + τ) * ‖scr L y + σ • ζ‖)) = t * ((1 + τ) * ‖scr L y + σ • ζ‖) * (nn * nn⁻¹) := by ring
      _ = t * ((1 + τ) * ‖scr L y + σ • ζ‖) := by rw [cc, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [tau.2]) h1 (norm_nonneg _) (by norm_num)) t0
  have k : |nn * log (ZK w u)| ≤ t * (2 * ((‖scr L 0‖ + M) * (1 + ‖x‖) + Sg * ‖ζ‖)) := by
    rw [abs_mul, abs_of_pos c0]; exact (mul_le_mul_of_nonneg_left (abs_log_ZK w u) c0.le).trans nw
  have dx : ‖y + (t / 2) • (KK w u : E) - x‖ ≤ t := by
    have e2 : y + (t / 2) • (KK w u : E) - x = (t / 2) • (u : E) + (t / 2) • (KK w u : E) := by rw [hy]; abel
    rw [e2]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_dir, norm_dir, Real.norm_of_nonneg (by linarith)]; linarith
  have l : |L (y + (t / 2) • (KK w u : E)) - L x| ≤ t * ((‖scr L 0‖ + M) * (1 + ‖x‖)) := by
    refine (L_diff h x _).trans ?_
    have h1 : ‖scr L 0‖ + M * (‖x‖ + ‖y + (t / 2) • (KK w u : E) - x‖) ≤ (‖scr L 0‖ + M) * (1 + ‖x‖) := by
      have := mul_le_mul_of_nonneg_left (add_le_add (le_refl ‖x‖) (dx.trans t1)) M0.le
      nlinarith
    rw [mul_comm t]
    exact mul_le_mul h1 dx (norm_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add l k).trans (le_of_eq ?_))
  ring

theorem meas_KKl {f : E → E} (hf : Measurable f) (u : Dir E) : Measurable fun ζ : E => (KK (f ζ) u : E) := by
  have h1 : Measurable fun ζ : E => (f ζ, u) := hf.prodMk measurable_const
  have h2 := (measurable_KK (E := E)).comp h1
  exact measurable_subtypeVal.comp h2

theorem meas_ZKl {f : E → E} (hf : Measurable f) (u : Dir E) : Measurable fun ζ : E => ZK (f ζ) u := by
  have h1 : Measurable fun ζ : E => (f ζ, u) := hf.prodMk measurable_const
  have h2 := (measurable_ZK (E := E)).comp h1
  exact h2

theorem meas_e1 (h : Tame L m b M Γ γ) (t c σ : ℝ) (z : Phase E) (s : E) : Measurable fun ζ : E => e1 L t z (c • (s + σ • ζ)) := by
  have m1 : Measurable fun ζ : E => t • (c • (s + σ • ζ)) := (((measurable_id.const_smul σ).const_add s).const_smul c).const_smul t
  have m2 := (meas_KKl m1 z.2).const_smul (t / 2)
  have m4 := m2.const_add (z.1 + (t / 2) • (z.2 : E))
  have m5 := (h.smooth.continuous.measurable.comp m4).sub_const (L z.1)
  have m6 := ((meas_ZKl m1 z.2).log).const_mul nn
  exact m5.add m6

/-- The mean of `e^{-w}` over the noise of one step. -/
noncomputable def mE (L : E → ℝ) (t τ σ : ℝ) (z : Phase E) : ℝ :=
  ∫ ζ, exp (-e1 L t z ((nn⁻¹ * (1 + τ)) • (scr L (z.1 + (t / 2) • (z.2 : E)) + σ • ζ))) ∂stdGaussian E

theorem cod_cast (hD : 2 ≤ Module.finrank ℝ E) : nn = Module.finrank ℝ E - 1 := by
  unfold cod; rw [Nat.cast_sub (by omega)]; simp

/-- The terms of the orders `t` and `t²` have the mean one. -/
theorem mean_main (hD : 2 ≤ Module.finrank ℝ E) (t σ : ℝ) (s : E) (u : Dir E) :
    Integrable (fun ζ : E => 1 - mn t σ s u ζ + (t * σ * ⟪(u : E), ζ⟫) ^ 2 / 2) (stdGaussian E) ∧
      ∫ ζ : E, (1 - mn t σ s u ζ + (t * σ * ⟪(u : E), ζ⟫) ^ 2 / 2) ∂stdGaussian E = 1 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨c0, cp, c1, cc⟩ := cod_facts (E := E) hD
  obtain ⟨ξ, hξ⟩ : ∃ ξ : E, ξ = (t * σ) • (u : E) + (t ^ 2 * (σ * nn⁻¹ / 2)) • (s - ⟪(u : E), s⟫ • (u : E)) := ⟨_, rfl⟩
  have e : ∀ ζ : E, 1 - mn t σ s u ζ + (t * σ * ⟪(u : E), ζ⟫) ^ 2 / 2 =
      1 - ⟪ξ, ζ⟫ - t ^ 2 * σ ^ 2 * nn⁻¹ / 2 * ‖ζ‖ ^ 2 + (t ^ 2 * σ ^ 2 * nn⁻¹ / 2 + t ^ 2 * σ ^ 2 / 2) * (⟪ζ, (u : E)⟫ * ⟪ζ, (u : E)⟫) := fun ζ => by
    rw [hξ, mn, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_comm ζ (u : E)]; ring
  have nu : ∀ ζ : E, |⟪ζ, (u : E)⟫| ≤ ‖ζ‖ := fun ζ => by
    have := abs_real_inner_le_norm ζ (u : E); rwa [norm_dir, mul_one] at this
  have i1 : Integrable (fun ζ : E => ⟪ξ, ζ⟫) (stdGaussian E) := integrable_poly (B := ‖ξ‖) (k := 1) (by fun_prop) fun ζ => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := norm_nonneg ζ; have := norm_nonneg ξ; rw [pow_one]; nlinarith
  have i2 : Integrable (fun ζ : E => ‖ζ‖ ^ 2) (stdGaussian E) := integrable_poly (B := 1) (k := 2) (by fun_prop) fun ζ => by
    have := norm_nonneg ζ; rw [abs_of_nonneg (by positivity), one_mul]; exact pow_le_pow_left₀ this (by linarith) 2
  have i3 : Integrable (fun ζ : E => ⟪ζ, (u : E)⟫ * ⟪ζ, (u : E)⟫) (stdGaussian E) := integrable_poly (B := 1) (k := 2) (by fun_prop) fun ζ => by
    have h1 := norm_nonneg ζ
    rw [abs_mul, one_mul, pow_two]
    exact mul_le_mul ((nu ζ).trans (by linarith)) ((nu ζ).trans (by linarith)) (abs_nonneg _) (by positivity)
  have m1 : ∫ ζ : E, ⟪ξ, ζ⟫ ∂stdGaussian E = 0 := integral_strongDual_stdGaussian (innerSL ℝ ξ)
  have m2 : ∫ ζ : E, ‖ζ‖ ^ 2 ∂stdGaussian E = Module.finrank ℝ E := SphereMoments.norm_moments.1
  have m3 : ∫ ζ : E, ⟪ζ, (u : E)⟫ * ⟪ζ, (u : E)⟫ ∂stdGaussian E = 1 := by
    rw [mean_pair, real_inner_self_eq_norm_sq, norm_dir]; norm_num
  have ia := ((integrable_const (μ := stdGaussian E) (1 : ℝ)).sub i1).sub (i2.const_mul (t ^ 2 * σ ^ 2 * nn⁻¹ / 2))
  have ib := i3.const_mul (t ^ 2 * σ ^ 2 * nn⁻¹ / 2 + t ^ 2 * σ ^ 2 / 2)
  constructor
  · exact (ia.add ib).congr (.of_forall fun ζ => (e ζ).symm)
  · have : ∫ ζ : E, (1 - mn t σ s u ζ + (t * σ * ⟪(u : E), ζ⟫) ^ 2 / 2) ∂stdGaussian E = ∫ ζ : E, (1 - ⟪ξ, ζ⟫ - t ^ 2 * σ ^ 2 * nn⁻¹ / 2 * ‖ζ‖ ^ 2 +
        (t ^ 2 * σ ^ 2 * nn⁻¹ / 2 + t ^ 2 * σ ^ 2 / 2) * (⟪ζ, (u : E)⟫ * ⟪ζ, (u : E)⟫)) ∂stdGaussian E := integral_congr_ae (.of_forall e)
    rw [this]
    have s1 := integral_add ia ib
    simp only [Pi.sub_apply] at s1
    rw [s1]
    have s2 := integral_sub ((integrable_const (μ := stdGaussian E) (1 : ℝ)).sub i1) (i2.const_mul (t ^ 2 * σ ^ 2 * nn⁻¹ / 2))
    simp only [Pi.sub_apply] at s2
    rw [s2, integral_sub (integrable_const _) i1, integral_const_mul, integral_const_mul, m1, m2, m3, integral_const, probReal_univ, one_smul]
    have cD : (Module.finrank ℝ E : ℝ) = nn + 1 := by rw [cod_cast hD]; ring
    rw [cD]
    linear_combination (-(t ^ 2 * σ ^ 2 / 2)) * cc

/-- **One noisy step.** The mean weight differs from one by a term of third order, with explicit growth in the start. -/
theorem mean_one (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {Sg X : ℝ} (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ τ, |τ| ≤ 1 → |τ| ≤ X * t ^ 2 → ∀ σ, |σ| ≤ Sg → ∀ z : Phase E,
      |mE L t τ σ z - 1| ≤ t ^ 3 * (A * exp (B * ‖z.1‖)) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨c0, cp, c1, cc⟩ := cod_facts (E := E) hD
  obtain ⟨A, B, A0, B0, H⟩ := e1_main h hD Sg0 X0
  obtain ⟨C, C0, H'⟩ := e1_crude h hD Sg0
  have M0 := h.M0
  have s0 := norm_nonneg (scr L 0)
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = ‖scr L 0‖ + 2 * M := ⟨_, rfl⟩
  have A10 : 0 ≤ A₁ := by rw [hA₁]; positivity
  obtain ⟨G, hG⟩ : ∃ G, G = A₁ + Sg := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  obtain ⟨J, hJ⟩ : ∃ J, J = C + 2 * Sg := ⟨_, rfl⟩
  have J0 : 0 ≤ J := by rw [hJ]; positivity
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ ζ : E, (1 + ‖ζ‖) ^ 4 * exp (2 * Sg * ‖ζ‖) ∂stdGaussian E := ⟨_, rfl⟩
  have I0 : 0 ≤ I := by rw [hI]; exact integral_nonneg fun ζ => by positivity
  obtain ⟨A', hA'⟩ : ∃ A', A' = J ^ 3 * exp C + A + (A + 2 * G ^ 2) * (J + G) := ⟨_, rfl⟩
  have A'0 : 0 ≤ A' := by rw [hA']; positivity
  refine ⟨A' * I, B + C + 4, by positivity, by positivity, fun t t0 t1 τ τ1 τX σ hσ z => ?_⟩
  obtain ⟨x, u⟩ := z
  obtain ⟨s, hs⟩ : ∃ s : E, s = scr L (x + (t / 2) • (u : E)) := ⟨_, rfl⟩
  have x0 := norm_nonneg x
  obtain ⟨e, he⟩ : ∃ e, e = exp ‖x‖ := ⟨_, rfl⟩
  have e1' : 1 ≤ e := by rw [he]; exact one_le_exp x0
  have xe : 1 + ‖x‖ ≤ e := by rw [he]; linarith [add_one_le_exp ‖x‖]
  have bs : ‖s‖ ≤ A₁ * e := by
    rw [hs, hA₁, he]
    refine (h.size x _ ?_).1
    rw [add_sub_cancel_left, norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
  have pw : ∀ ζ : E, |exp (-e1 L t (x, u) ((nn⁻¹ * (1 + τ)) • (s + σ • ζ))) - (1 - mn t σ s u ζ + (t * σ * ⟪(u : E), ζ⟫) ^ 2 / 2)| ≤
      t ^ 3 * (A' * exp ((B + C + 4) * ‖x‖)) * ((1 + ‖ζ‖) ^ 4 * exp (2 * Sg * ‖ζ‖)) := fun ζ => by
    have z0 := norm_nonneg ζ
    have k1 := H' t t0 t1 τ τ1 σ hσ (x, u) ζ
    have k2 := H t t0 t1 τ τ1 τX σ hσ (x, u) ζ
    simp only at k1 k2
    rw [← hs] at k1 k2
    obtain ⟨ns, nz, -⟩ := sizes (ζ := ζ) A10 Sg0 e1' bs hσ
    rw [← hG] at ns nz
    obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = e1 L t (x, u) ((nn⁻¹ * (1 + τ)) • (s + σ • ζ)) := ⟨_, rfl⟩
    rw [← hΔ] at k1 k2 ⊢
    obtain ⟨N, hN⟩ : ∃ N, N = 1 + ‖ζ‖ := ⟨_, rfl⟩
    have N1 : 1 ≤ N := by rw [hN]; linarith
    rw [← hN] at k2 ns nz ⊢
    obtain ⟨U, hU⟩ : ∃ U, U = e * N := ⟨_, rfl⟩
    have U0 : 0 ≤ U := by rw [hU]; positivity
    have eU : e ≤ U := by rw [hU]; exact le_mul_of_one_le_right (by linarith) N1
    have NU : N ≤ U := by rw [hU]; exact le_mul_of_one_le_left (by linarith) e1'
    rw [← hU] at ns nz
    have h1 : |Δ| ≤ t * (J * U) := by
      refine k1.trans (mul_le_mul_of_nonneg_left ?_ t0)
      rw [hJ, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (xe.trans eU) C0) (mul_le_mul_of_nonneg_left ((by rw [hN]; linarith : ‖ζ‖ ≤ N).trans NU) (by positivity))
    have nus : |⟪(u : E), s⟫| ≤ G * U := by
      have := abs_real_inner_le_norm (u : E) s; rw [norm_dir, one_mul] at this; exact this.trans ns
    have nuz : |⟪(u : E), σ • ζ⟫| ≤ G * U := by
      have := abs_real_inner_le_norm (u : E) (σ • ζ); rw [norm_dir, one_mul] at this; exact this.trans nz
    have GU : 0 ≤ G * U := by positivity
    have h3 : |mn t σ s u ζ - t * σ * ⟪(u : E), ζ⟫| ≤ t ^ 2 * (2 * G ^ 2 * U ^ 2) := by
      have e2 : mn t σ s u ζ - t * σ * ⟪(u : E), ζ⟫ = t ^ 2 * (nn⁻¹ / 2 * (⟪s, σ • ζ⟫ - ⟪(u : E), s⟫ * ⟪(u : E), σ • ζ⟫ +
          (‖σ • ζ‖ ^ 2 - ⟪(u : E), σ • ζ⟫ ^ 2))) := by
        rw [mn, inner_smul_right, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
      rw [e2, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ nn⁻¹ / 2)]
      have q1 : |⟪s, σ • ζ⟫| ≤ (G * U) * (G * U) := (abs_real_inner_le_norm _ _).trans (mul_le_mul ns nz (norm_nonneg _) GU)
      have q2 : |⟪(u : E), s⟫ * ⟪(u : E), σ • ζ⟫| ≤ (G * U) * (G * U) := by rw [abs_mul]; exact mul_le_mul nus nuz (abs_nonneg _) GU
      have q3 : |‖σ • ζ‖ ^ 2 - ⟪(u : E), σ • ζ⟫ ^ 2| ≤ (G * U) * (G * U) := by
        have r1 := abs_real_inner_le_norm (u : E) (σ • ζ)
        rw [norm_dir, one_mul] at r1
        have r2 := sq_le_sq' (abs_le.mp r1).1 (abs_le.mp r1).2
        have r3 := pow_le_pow_left₀ (norm_nonneg _) nz 2
        rw [abs_of_nonneg (by linarith)]
        have := sq_nonneg ⟪(u : E), σ • ζ⟫
        linarith [r3, (by ring : (G * U) ^ 2 = (G * U) * (G * U))]
      have q4 : |⟪s, σ • ζ⟫ - ⟪(u : E), s⟫ * ⟪(u : E), σ • ζ⟫ + (‖σ • ζ‖ ^ 2 - ⟪(u : E), σ • ζ⟫ ^ 2)| ≤ 3 * ((G * U) * (G * U)) := by
        refine (abs_add_le _ _).trans ?_
        have := abs_sub ⟪s, σ • ζ⟫ (⟪(u : E), s⟫ * ⟪(u : E), σ • ζ⟫)
        linarith
      have q5 : 0 ≤ (G * U) * (G * U) := by positivity
      calc nn⁻¹ / 2 * |_| ≤ 1 / 2 * (3 * ((G * U) * (G * U))) := mul_le_mul (by linarith) q4 (abs_nonneg _) (by norm_num)
        _ ≤ 2 * ((G * U) * (G * U)) := by linarith
        _ = _ := by ring
    have h4 : |t * σ * ⟪(u : E), ζ⟫| ≤ t * (G * U) := by
      have e2 : t * σ * ⟪(u : E), ζ⟫ = t * ⟪(u : E), σ • ζ⟫ := by rw [inner_smul_right]; ring
      rw [e2, abs_mul, abs_of_nonneg t0]; exact mul_le_mul_of_nonneg_left nuz t0
    have fin := weight_alg t0 t1 h1 k2 h3 h4 (by positivity) (by positivity) (by positivity) (by positivity)
    refine fin.trans ?_
    rw [mul_assoc (t ^ 3)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- sizes of the four terms
    obtain ⟨z', hz'⟩ : ∃ z', z' = exp (2 * Sg * ‖ζ‖) := ⟨_, rfl⟩
    have z1 : 1 ≤ z' := by rw [hz']; exact one_le_exp (by positivity)
    obtain ⟨f, hf⟩ : ∃ f, f = exp (B * ‖x‖) := ⟨_, rfl⟩
    have f1 : 1 ≤ f := by rw [hf]; exact one_le_exp (by positivity)
    obtain ⟨g, hg⟩ : ∃ g, g = exp (C * ‖x‖) := ⟨_, rfl⟩
    have g1 : 1 ≤ g := by rw [hg]; exact one_le_exp (by positivity)
    have ef : exp ((B + C + 4) * ‖x‖) = f * g * e ^ 4 := by
      rw [hf, hg, he, ← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; push_cast; ring
    have ed : exp |Δ| ≤ exp C * g * z' := by
      rw [hg, hz', ← exp_add, ← exp_add]
      refine exp_le_exp.mpr (k1.trans ?_)
      have : 0 ≤ C * (1 + ‖x‖) + 2 * Sg * ‖ζ‖ := by positivity
      calc t * (C * (1 + ‖x‖) + 2 * Sg * ‖ζ‖) ≤ 1 * (C * (1 + ‖x‖) + 2 * Sg * ‖ζ‖) := mul_le_mul_of_nonneg_right t1 this
        _ = _ := by ring
    rw [ef, ← hz', ← hf]
    have e4 : e ^ 3 ≤ e ^ 4 := pow_le_pow_right₀ e1' (by norm_num)
    have N4 : N ^ 3 ≤ N ^ 4 := pow_le_pow_right₀ N1 (by norm_num)
    have e41 : 1 ≤ e ^ 4 := one_le_pow₀ e1'
    have e41' : e ≤ e ^ 4 := le_self_pow₀ e1' (by norm_num)
    obtain ⟨F, hF⟩ : ∃ F, F = f * g * e ^ 4 * (N ^ 4 * z') := ⟨_, rfl⟩
    have t1' : (J * U) ^ 3 * exp |Δ| ≤ J ^ 3 * exp C * F := by
      calc (J * U) ^ 3 * exp |Δ| ≤ (J * U) ^ 3 * (exp C * g * z') := mul_le_mul_of_nonneg_left ed (by positivity)
        _ = J ^ 3 * exp C * (1 * g * e ^ 3 * (N ^ 3 * z')) := by rw [hU]; ring
        _ ≤ J ^ 3 * exp C * (f * g * e ^ 4 * (N ^ 4 * z')) := by gcongr
        _ = _ := by rw [hF]
    have t2' : A * f * N ^ 3 ≤ A * F := by
      calc A * f * N ^ 3 = A * (f * 1 * 1 * (N ^ 3 * 1)) := by ring
        _ ≤ A * (f * g * e ^ 4 * (N ^ 4 * z')) := by gcongr
        _ = _ := by rw [hF]
    have t3' : (A * f * N ^ 3) * U ≤ A * F := by
      calc (A * f * N ^ 3) * U = A * (f * 1 * e * (N ^ 4 * 1)) := by rw [hU]; ring
        _ ≤ A * (f * g * e ^ 4 * (N ^ 4 * z')) := by gcongr
        _ = _ := by rw [hF]
    have t4' : U ^ 2 * U ≤ F := by
      calc U ^ 2 * U = 1 * 1 * e ^ 3 * (N ^ 3 * 1) := by rw [hU]; ring
        _ ≤ f * g * e ^ 4 * (N ^ 4 * z') := by gcongr
        _ = _ := by rw [hF]
    have e5 : (A * f * N ^ 3 + 2 * G ^ 2 * U ^ 2) * (J * U + G * U) = (J + G) * ((A * f * N ^ 3) * U + 2 * G ^ 2 * (U ^ 2 * U)) := by ring
    have t5 : (J + G) * ((A * f * N ^ 3) * U + 2 * G ^ 2 * (U ^ 2 * U)) ≤ (J + G) * (A * F + 2 * G ^ 2 * F) := by gcongr
    rw [e5]
    have e6 : A' * (f * g * e ^ 4) * (N ^ 4 * z') = J ^ 3 * exp C * F + A * F + (J + G) * (A * F + 2 * G ^ 2 * F) := by rw [hA', hF]; ring
    rw [e6]
    exact add_le_add (add_le_add t1' t2') t5
  obtain ⟨im, mm⟩ := mean_main (E := E) hD t σ s u
  have iw : Integrable (fun ζ : E => (1 + ‖ζ‖) ^ 4 * exp (2 * Sg * ‖ζ‖)) (stdGaussian E) := integrable_weight 4 (2 * Sg)
  have me : Measurable fun ζ : E => exp (-e1 L t (x, u) ((nn⁻¹ * (1 + τ)) • (s + σ • ζ))) := (meas_e1 h t (nn⁻¹ * (1 + τ)) σ (x, u) s).neg.exp
  have ie : Integrable (fun ζ : E => exp (-e1 L t (x, u) ((nn⁻¹ * (1 + τ)) • (s + σ • ζ)))) (stdGaussian E) := by
    have d : Integrable (fun ζ : E => exp (-e1 L t (x, u) ((nn⁻¹ * (1 + τ)) • (s + σ • ζ))) - (1 - mn t σ s u ζ + (t * σ * ⟪(u : E), ζ⟫) ^ 2 / 2))
        (stdGaussian E) := (iw.const_mul _).mono' (me.aestronglyMeasurable.sub im.aestronglyMeasurable) (.of_forall pw)
    exact (d.add im).congr (.of_forall fun ζ => sub_add_cancel _ _)
  have ed : mE L t τ σ (x, u) - 1 = ∫ ζ : E, (exp (-e1 L t (x, u) ((nn⁻¹ * (1 + τ)) • (s + σ • ζ))) -
      (1 - mn t σ s u ζ + (t * σ * ⟪(u : E), ζ⟫) ^ 2 / 2)) ∂stdGaussian E := by
    rw [integral_sub ie im, mm, mE, hs]
  rw [ed]
  have pw' : ∀ ζ : E, ‖exp (-e1 L t (x, u) ((nn⁻¹ * (1 + τ)) • (s + σ • ζ))) - (1 - mn t σ s u ζ + (t * σ * ⟪(u : E), ζ⟫) ^ 2 / 2)‖ ≤
      t ^ 3 * (A' * exp ((B + C + 4) * ‖x‖)) * ((1 + ‖ζ‖) ^ 4 * exp (2 * Sg * ‖ζ‖)) := pw
  refine (norm_integral_le_of_norm_le (iw.const_mul _) (.of_forall pw')).trans ?_
  rw [integral_const_mul, ← hI]
  refine le_of_eq ?_
  ring

end RTS.BiasOne
