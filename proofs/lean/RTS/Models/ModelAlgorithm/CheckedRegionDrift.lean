import RTS.Models.ModelAlgorithm.ModelEnergyBalance
import RTS.Models.ModelAlgorithm.CheckedChain

/-!
# The drift of the second chain (paper: `thm:models`)

`region_drift` is the drift inequality for one step of the algorithm from a state of the region, with the weight `Vh` of
`MdlRunWeight`. `drift` carries it to the second chain on the whole space: `E exp (θ V) ≤ (1 - θ h) exp (θ V) + D h` for all
`θ ≤ 1 / 32` and all `h ≤ h₀`, where `h₀` does not depend on `θ`. `Wgt` collects the constants of the weight.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MdlRunDrift

open MdlDefs StepExpansion RandomStep KineticRefresh RefreshExpansion StepSplitting SplitStep ChainStep
  StationaryLaw MdlRunVel MdlRunLevel MdlRunReset MdlRunRegion MdlRunChain MdlRunWeight
open GrowKernel (Msr)

section reals

/-- The mean of exponentials of small numbers. -/
theorem avg {β : Type*} [Fintype β] {p W m : β → ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (pm : ∑ b, p b * m b = 0)
    {V Q CQ C₁ h H θ : ℝ} (hW : ∀ b, W b ≤ V - h * Q + h * m b + C₁ * (h ^ 2 * H ^ 4)) (h0 : 0 < h) (H1 : 1 ≤ H)
    (hQ : |Q| ≤ CQ * H ^ 2) (hm : ∀ b, |m b| ≤ 2 * H ^ 2) (θ0 : 0 < θ) (θ1 : θ ≤ 1) (C10 : 0 ≤ C₁)
    (sm : h * H ^ 4 * ((CQ + 2 + C₁) ^ 2 + (CQ + 2 + C₁) + C₁ + 1) ≤ 1) :
    ∑ b, p b * exp (θ * W b) ≤ exp (θ * V) * (1 - θ * h * (Q - 1)) := by
  have H0 : 0 ≤ H := zero_le_one.trans H1
  have CQ0 : 0 ≤ CQ := by
    by_contra k
    have := (abs_nonneg Q).trans hQ
    nlinarith [one_le_pow₀ H1 (n := 2), not_le.mp k]
  obtain ⟨C, hC⟩ : ∃ C, C = CQ + 2 + C₁ := ⟨_, rfl⟩
  rw [← hC] at sm
  have C0 : 0 ≤ C := by rw [hC]; positivity
  have P0 : 0 ≤ h * H ^ 4 := by positivity
  have H24 : H ^ 2 ≤ H ^ 4 := pow_le_pow_right₀ H1 (by norm_num)
  have s0 : h * H ^ 4 ≤ 1 := by nlinarith [mul_nonneg P0 (by positivity : 0 ≤ C ^ 2 + C + C₁)]
  have s1 : h * H ^ 2 * C ≤ 1 := by
    have : h * H ^ 2 * C ≤ h * H ^ 4 * C := by gcongr
    nlinarith [mul_nonneg P0 (by positivity : 0 ≤ C ^ 2 + C₁ + 1)]
  have s2 : h * H ^ 4 * (C₁ + C ^ 2) ≤ 1 := by nlinarith [mul_nonneg P0 (by positivity : 0 ≤ C + 1)]
  let t : β → ℝ := fun b => θ * (-(h * Q) + h * m b + C₁ * (h ^ 2 * H ^ 4))
  have tb : ∀ b, |t b| ≤ θ * (h * H ^ 2 * C) := fun b => by
    simp only [t]
    rw [abs_mul, abs_of_pos θ0]
    refine mul_le_mul_of_nonneg_left ?_ θ0.le
    have a1 := abs_add_le (-(h * Q) + h * m b) (C₁ * (h ^ 2 * H ^ 4))
    have a2 := abs_add_le (-(h * Q)) (h * m b)
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos h0] at a2
    rw [abs_of_nonneg (by positivity : 0 ≤ C₁ * (h ^ 2 * H ^ 4))] at a1
    have a3 := mul_le_mul_of_nonneg_left hQ h0.le
    have a4 := mul_le_mul_of_nonneg_left (hm b) h0.le
    have a5 : C₁ * (h ^ 2 * H ^ 4) ≤ C₁ * (h * H ^ 2) := by
      have : h ^ 2 * H ^ 4 = h * H ^ 2 * (h * H ^ 2) := by ring
      have q : h * H ^ 2 ≤ 1 := (by gcongr : h * H ^ 2 ≤ h * H ^ 4).trans s0
      rw [this]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) q) C10
    rw [hC]
    linarith
  have one : ∀ b, exp (θ * W b) ≤ exp (θ * V) * (1 + t b + θ * h * (h * H ^ 4 * C ^ 2)) := fun b => by
    have a0 : |t b| ≤ 1 := (tb b).trans (by nlinarith [mul_nonneg (mul_nonneg h0.le (sq_nonneg H)) C0])
    have a1 := (abs_le.mp (abs_exp_sub_one_sub_id_le a0)).2
    have a2 : t b ^ 2 ≤ θ * h * (h * H ^ 4 * C ^ 2) := by
      calc _ = |t b| ^ 2 := (sq_abs _).symm
        _ ≤ (θ * (h * H ^ 2 * C)) ^ 2 := by gcongr; exact tb b
        _ = θ * (θ * h * (h * H ^ 4 * C ^ 2)) := by ring
        _ ≤ 1 * (θ * h * (h * H ^ 4 * C ^ 2)) := by gcongr
        _ = _ := one_mul _
    calc _ ≤ exp (θ * V + t b) := by
          refine exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_left (hW b) θ0.le
          simp only [t]; linarith
      _ = exp (θ * V) * exp (t b) := exp_add _ _
      _ ≤ _ := by gcongr; linarith
  have e : ∑ b, p b * t b = θ * (-(h * Q) + C₁ * (h ^ 2 * H ^ 4)) := by
    have : ∀ b, p b * t b = θ * (-(h * Q) + C₁ * (h ^ 2 * H ^ 4)) * p b + θ * h * (p b * m b) := fun b => by simp only [t]; ring
    simp only [this]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, p1, pm]; ring
  calc _ ≤ ∑ b, p b * (exp (θ * V) * (1 + t b + θ * h * (h * H ^ 4 * C ^ 2))) :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (one b) (p0 b)
    _ = exp (θ * V) * ((1 + θ * h * (h * H ^ 4 * C ^ 2)) * ∑ b, p b + ∑ b, p b * t b) := by
        rw [mul_sum, ← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun b _ => by ring
    _ = exp (θ * V) * (1 - θ * h * (Q - h * H ^ 4 * (C₁ + C ^ 2))) := by rw [p1, e]; ring
    _ ≤ _ := by gcongr

end reals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The constants of the weight `Vh L F a` for a model and a friction `γ`. -/
structure Wgt (L : E → ℝ) (F : E → E) (γ ℓ C α a : ℝ) : Prop where
  l0 : 0 ≤ ℓ
  C0 : 0 ≤ C
  α0 : 0 < α
  a0 : 0 < a
  a1 : a ≤ 1
  lip : ∀ x y, ‖F x - F y‖ ≤ ℓ * ‖x - y‖
  size : ∀ x, ‖F x‖ ^ 2 ≤ C * L x
  inw : Tendsto (fun x => fderiv ℝ L x (F x) - α * ‖F x‖ ^ 2) (cocompact E) atTop
  aC : a ^ 2 * C ≤ 1 / 2
  al : a * ℓ ≤ γ / 8
  aα : 17 / 8 * γ * a ≤ α

theorem wgt {L : E → ℝ} {F : E → E} (h : Model L F) {γ : ℝ} (g : 0 < γ) : ∃ ℓ C α a, Wgt L F γ ℓ C α a := by
  obtain ⟨ℓ, hℓ⟩ := h.lip
  obtain ⟨C, hC⟩ := h.size
  obtain ⟨α, α0, hα⟩ := h.inw
  have l0 := abs_nonneg ℓ
  have C0 := abs_nonneg C
  obtain ⟨a, a0, b1, b2, b3, b4⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a * (2 * (|C| + 1)) ≤ 1 ∧ a * (8 * (|ℓ| + 1)) ≤ γ ∧ a * (17 / 8 * γ) ≤ α := by
    refine ⟨min (min 1 (1 / (2 * (|C| + 1)))) (min (γ / (8 * (|ℓ| + 1))) (α / (17 / 8 * γ))), by positivity, ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (le_div_iff₀ (by positivity)).mp ((min_le_left _ _).trans (min_le_right _ _))
    · exact (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
    · exact (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨|ℓ|, |C|, α, a, l0, C0, α0, a0, b1, fun x y => (hℓ x y).trans ?_, fun x => (hC x).trans ?_, hα, ?_, by linarith, by linarith⟩
  · gcongr; exact le_abs_self _
  · have := h.one x
    gcongr; exact le_abs_self _
  · have : a ^ 2 * |C| ≤ a * |C| := by gcongr; nlinarith
    linarith

variable {L : E → ℝ} {F s : E → E} {γ ℓ C α a : ℝ}

theorem Wgt.cF (W : Wgt L F γ ℓ C α a) : Continuous F :=
  (LipschitzWith.of_dist_le_mul (K := ⟨ℓ, W.l0⟩) fun x y => by rw [dist_eq_norm, dist_eq_norm]; exact W.lip x y).continuous

theorem Wgt.cont (W : Wgt L F γ ℓ C α a) (cL : Continuous L) : Continuous (Vh L F a) := by
  have := W.cF
  unfold Vh; fun_prop

/-- The weight and the energy bound each other. -/
theorem Wgt.two (W : Wgt L F γ ℓ C α a) (one : ∀ x, 1 ≤ L x) (z : E × E) : Nm L z / 4 ≤ Vh L F a z ∧ Vh L F a z ≤ 2 * Nm L z := by
  have a0 := W.a0
  have b := abs_real_inner_le_norm (F z.1) z.2
  have c : a * (‖F z.1‖ * ‖z.2‖) ≤ a ^ 2 * ‖F z.1‖ ^ 2 + ‖z.2‖ ^ 2 / 4 := by nlinarith [sq_nonneg (a * ‖F z.1‖ - ‖z.2‖ / 2)]
  have e : a ^ 2 * ‖F z.1‖ ^ 2 ≤ 1 / 2 * L z.1 := by
    calc _ ≤ a ^ 2 * (C * L z.1) := by gcongr; exact W.size _
      _ = a ^ 2 * C * L z.1 := by ring
      _ ≤ _ := by have := one z.1; gcongr; exact W.aC
  have f : |a * ⟪F z.1, z.2⟫| ≤ 1 / 2 * L z.1 + ‖z.2‖ ^ 2 / 4 := by
    rw [abs_mul, abs_of_pos a0]
    exact ((mul_le_mul_of_nonneg_left b a0.le).trans c).trans (by linarith)
  obtain ⟨g1, g2⟩ := abs_le.mp f
  have := one z.1
  have := sq_nonneg ‖z.2‖
  constructor <;> simp only [Vh, Nm] <;> linarith

/-- The rate at which the weight falls. -/
noncomputable def Qz (L : E → ℝ) (F : E → E) (γ α a : ℝ) (z : E × E) : ℝ :=
  γ / 2 * ‖z.2‖ ^ 2 + a * (fderiv ℝ L z.1 (F z.1) - α * ‖F z.1‖ ^ 2) - 2 * γ * Module.finrank ℝ E

/-- The rate is bounded below, and it is at least two outside a bounded set. -/
theorem Wgt.rate [FiniteDimensional ℝ E] (W : Wgt L F γ ℓ C α a) (g : 0 < γ) (cL : ContDiff ℝ ∞ L) :
    ∃ q V₀, 0 ≤ q ∧ ∀ z, 2 ≤ Qz L F γ α a z ∨ (-q ≤ Qz L F γ α a z ∧ Vh L F a z ≤ V₀) := by
  have a0 := W.a0
  have cF := W.cF
  let G : E → ℝ := fun x => fderiv ℝ L x (F x) - α * ‖F x‖ ^ 2
  have cG : Continuous G := by
    have := cL.continuous_fderiv (by simp)
    exact (this.clm_apply cF).sub (continuous_const.mul (cF.norm.pow 2))
  have d0 : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  obtain ⟨m, hm⟩ : ∃ m, ∀ x, m ≤ G x := by
    obtain ⟨x, hx⟩ := cG.exists_forall_le W.inw
    exact ⟨G x, hx⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (2 + 2 * γ * Module.finrank ℝ E + a * |m|) := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; positivity
  -- the bounded set
  have ev := W.inw.eventually_ge_atTop (T / a)
  obtain ⟨K, cK, hK⟩ := mem_cocompact.mp ev
  have cB : IsCompact (K ×ˢ Metric.closedBall (0 : E) (√(2 * T / γ))) := cK.prod (isCompact_closedBall _ _)
  obtain ⟨V₀, hV₀⟩ := cB.bddAbove_image (W.cont cL.continuous).continuousOn
  have low : ∀ z : E × E, a * -|m| ≤ a * G z.1 := fun z =>
    mul_le_mul_of_nonneg_left ((neg_abs_le m).trans (hm z.1)) a0.le
  refine ⟨T, V₀, T0, fun z => ?_⟩
  by_cases h1 : z.1 ∈ K
  · by_cases h2 : ‖z.2‖ ≤ √(2 * T / γ)
    · right
      refine ⟨?_, hV₀ ⟨z, ⟨h1, by simpa using h2⟩, rfl⟩⟩
      have := low z
      have : 0 ≤ γ / 2 * ‖z.2‖ ^ 2 := by positivity
      simp only [Qz, G] at *
      linarith
    · left
      have k : 2 * T / γ ≤ ‖z.2‖ ^ 2 := ((sqrt_lt' (lt_of_le_of_lt (sqrt_nonneg _) (not_le.mp h2))).mp (not_le.mp h2)).le
      have := low z
      have : T ≤ γ / 2 * ‖z.2‖ ^ 2 := by
        rw [div_le_iff₀ g] at k; linarith
      simp only [Qz, G] at *
      linarith
  · left
    have k : T / a ≤ G z.1 := hK h1
    rw [div_le_iff₀ a0] at k
    have : 0 ≤ γ / 2 * ‖z.2‖ ^ 2 := by positivity
    have : 0 ≤ a * |m| := by positivity
    simp only [Qz, G] at *
    linarith

end RTS.MdlRunDrift
