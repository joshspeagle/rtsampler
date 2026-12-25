import RTS.Bias.ReferenceSamplers.ConstantFrictionBias

/-!
# Uniform constants in `res:const-friction`

`ConstFriction.const_friction` fixes the profile family `T` before the constants. Here the constants `C` and `h₀` come first,
so they depend on `E`, `Γ`, `M`, `A` and `n` alone, and the same proof goes through.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Asymptotics
open scoped RealInnerProductSpace ENNReal

namespace RTS.RevWCf

open ConstFriction ConstFrictionChain ConstFrictionMoments

/-- **`res:const-friction`(i) with constants that do not depend on the profile.** -/
theorem const_friction_unif {M A : ℝ} {n : ℕ} (hM : 1 ≤ M) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Γ : ℝ} (hΓ : 0 < Γ) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ T : ℝ → ℝ → ℝ, Profile T M A n → ∀ β k h v : ℝ, 0 < β → β ≤ 1 → 1 ≤ k →
      0 < h → h ≤ h₀ → k * (v * h / 2) = Γ → ∀ a : E, ‖a‖ = 1 →
      (∃ μ : Measure (Fin 2 → E), IsProbabilityMeasure μ ∧
        next h Γ (2 * (Γ - v * h / 2) * h) (fun x => √(v * T β ⟪a, x⟫)) μ = μ) ∧
      ∀ μ : Measure (Fin 2 → E), IsProbabilityMeasure μ →
        next h Γ (2 * (Γ - v * h / 2) * h) (fun x => √(v * T β ⟪a, x⟫)) μ = μ →
        Integrable (fun z => He3 ⟪a, z 0⟫) μ ∧ Integrable (fun z => He4 ⟪a, z 0⟫) μ ∧
        |∫ z, He3 ⟪a, z 0⟫ ∂μ - 1 / k * (4 * Γ ^ 2 / (2 * Γ ^ 2 + 1) * β)| ≤ C * (β ^ 3 / k + h) ∧
        |∫ z, He3 ⟪a, z 0⟫ ∂μ - (1 / k * (4 * Γ ^ 2 / (2 * Γ ^ 2 + 1) * β) +
          1 / k ^ 2 * (8 * Γ ^ 4 / (2 * Γ ^ 2 + 1) ^ 2 * β ^ 3))| ≤ C * (β ^ 4 / k + h) ∧
        |∫ z, He4 ⟪a, z 0⟫ ∂μ - ku Γ (1 / k) * β ^ 2| ≤ C * (β ^ 4 / k + h) := by
  obtain ⟨θ, B, h₀, θ0, B0, h00, h01, S⟩ := stationary E hΓ (zero_lt_one.trans_le hM)
  have θ3 : 0 < θ / 3 := by positivity
  obtain ⟨C1, c1⟩ := isBigO_top.mp (skew (Γ := Γ) (θ := θ / 3) (B := B) (M := M) (A := A) (n := n) hΓ hM θ3)
  obtain ⟨C2, c2⟩ := isBigO_top.mp (kurt (Γ := Γ) (θ := θ / 3) (B := B) (M := M) (A := A) (n := n) hΓ hM θ3)
  obtain ⟨C3, c3⟩ := isBigO_top.mp (skew_four (Γ := Γ) (θ := θ / 3) (B := B) (M := M) (A := A) (n := n) hΓ hM θ3)
  refine ⟨max (max C1 C2) (max C3 1), h₀, by positivity, h00, h01, fun T P β k h v β0 β1 k1 h0 hh hk a ha => ?_⟩
  have k0 : 0 < k := by linarith
  have h1 : h ≤ 1 := hh.trans h01
  have v0 : 0 < v := by
    by_contra hv
    have : k * (v * h / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos k0.le (by nlinarith [not_lt.mp hv])
    linarith
  have cT := P.cont β β0 β1
  have cσ : Continuous fun x : E => √(v * T β ⟪a, x⟫) := by fun_prop
  have vk : v * h / 2 = 1 / k * Γ := by rw [← hk]; field_simp
  have g1 : v * h / 2 ≤ Γ := by
    rw [vk]; exact mul_le_of_le_one_left hΓ.le ((div_le_one k0).mpr k1)
  have Q0 : 0 ≤ 2 * (Γ - v * h / 2) * h := by have := sub_nonneg.mpr g1; positivity
  have κ0 : 0 ≤ 1 / k := by positivity
  have κ1 : 1 / k ≤ 1 := (div_le_one k0).mpr k1
  have var : ∀ x : E, (h * √(v * T β ⟪a, x⟫)) ^ 2 + 2 * (Γ - v * h / 2) * h = h * (2 * Γ * (1 + 1 / k * (T β ⟪a, x⟫ - 1))) :=
    fun x => by
      rw [mul_pow, sq_sqrt (mul_nonneg v0.le (P.nonneg β β0 β1 _))]
      linear_combination (2 * h * T β ⟪a, x⟫ - 2 * h) * vk
  have adm : Adm h Γ M (2 * (Γ - v * h / 2) * h) fun x : E => √(v * T β ⟪a, x⟫) := by
    refine ⟨cσ, Q0, fun x => ?_⟩
    rw [var]
    have e1 : 1 / k * (T β ⟪a, x⟫ - 1) ≤ M - 1 := by
      calc _ ≤ 1 / k * (M - 1) := mul_le_mul_of_nonneg_left (by linarith [P.le β β0 β1 ⟪a, x⟫]) κ0
        _ ≤ _ := mul_le_of_le_one_left (by linarith) κ1
    have e2 : 0 ≤ 2 * Γ * h := by positivity
    nlinarith [mul_le_mul_of_nonneg_left e1 e2]
  obtain ⟨ex, un⟩ := S h h0 hh _ _ adm
  refine ⟨ex, fun μ hμ st => ?_⟩
  have bd := un μ hμ st
  have mp : Measurable fun z : Fin 2 → E => (⟪a, z 0 + h • z 1⟫, ⟪a, z 1⟫) := by fun_prop
  have sm := fun i j => stat_mono ha θ0 cσ (fun y => h * (2 * Γ * (1 + 1 / k * (T β y - 1)))) Q0 var st bd i j
  let c : Cfg Γ (θ / 3) B M A n :=
    { β := β, h := h, κ := 1 / k, T := T β, ν := μ.map fun z : Fin 2 → E => (⟪a, z 0 + h • z 1⟫, ⟪a, z 1⟫)
      β0 := β0, β1 := β1, h0 := h0, h1 := h1, κ0 := κ0, κ1 := κ1
      prob := (Measure.isProbabilityMeasure_map_iff mp.aemeasurable).mpr inferInstance
      mT := cT.measurable, T0 := P.nonneg β β0 β1, T1 := P.le β β0 β1, near := P.near β β0 β1
      bound := by
        rw [lintegral_map (by fun_prop) mp]
        refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)).trans bd
        have nle : ∀ x : E, ⟪a, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := fun x => by
          rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          simpa [ha] using abs_real_inner_le_norm a x
        have n1 : ‖z 0 + h • z 1‖ ^ 2 ≤ 2 * ‖z 0‖ ^ 2 + 2 * ‖z 1‖ ^ 2 := by
          have : ‖z 0 + h • z 1‖ ≤ ‖z 0‖ + ‖z 1‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, Real.norm_of_nonneg h0.le]
            have := mul_le_of_le_one_left (norm_nonneg (z 1)) h1
            linarith
          have := pow_le_pow_left₀ (norm_nonneg _) this 2
          nlinarith [sq_nonneg (‖z 0‖ - ‖z 1‖)]
        have n2 := nle (z 0 + h • z 1)
        have n3 := nle (z 1)
        have : ⟪a, z 0 + h • z 1⟫ ^ 2 + ⟪a, z 1⟫ ^ 2 ≤ 3 * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) := by
          nlinarith [sq_nonneg ‖z 0‖]
        have := mul_le_mul_of_nonneg_left this θ3.le
        linarith
      stat := fun i j => by
        have mT := cT.measurable
        have mm : ∀ j, Measurable fun z : ℝ × ℝ => mom j (z.2 - h * (Γ * z.2 + z.1)) (h * (2 * Γ * (1 +
            1 / k * (T β z.1 - 1)))) :=
          fun j => by
            induction j using Nat.twoStepInduction with
            | zero => simp only [mom]; fun_prop
            | one => simp only [mom]; fun_prop
            | more j ih0 ih1 => simp only [mom]; fun_prop
        have mL : Measurable fun z : ℝ × ℝ => z.1 ^ i * mom j (z.2 - h * (Γ * z.2 + z.1)) (h * (2 * Γ * (1 +
            1 / k * (T β z.1 - 1)))) :=
          (by fun_prop : Measurable fun z : ℝ × ℝ => z.1 ^ i).mul (mm j)
        have mR : Measurable fun z : ℝ × ℝ => (z.1 - h * z.2) ^ i * z.2 ^ j := by fun_prop
        rw [integral_map mp.aemeasurable mL.aestronglyMeasurable, integral_map mp.aemeasurable mR.aestronglyMeasurable]
        refine (sm i j).2.trans (integral_congr_ae (.of_forall fun z => ?_))
        simp only [inner_add_right, inner_smul_right, add_sub_cancel_right] }
  have ee : ∀ i, e i 0 c = ∫ z, ⟪a, z 0⟫ ^ i ∂μ := fun i => by
    have := (sm i 0).2
    simp only [mom, pow_zero, mul_one] at this
    rw [← this]
    simp only [e, pow_zero, mul_one]
    exact integral_map mp.aemeasurable (by fun_prop)
  have ii : ∀ i, Integrable (fun z => ⟪a, z 0⟫ ^ i) μ := fun i => by simpa using (sm i 0).1
  have i3 : Integrable (fun z => He3 ⟪a, z 0⟫) μ := by
    have := (ii 3).sub ((ii 1).const_mul 3)
    exact this.congr (.of_forall fun z => by simp [He3])
  have i4 : Integrable (fun z => He4 ⟪a, z 0⟫) μ := by
    have := ((ii 4).sub ((ii 2).const_mul 6)).add (integrable_const (3 : ℝ))
    exact this.congr (.of_forall fun z => by simp [He4])
  have v3 : ∫ z, He3 ⟪a, z 0⟫ ∂μ = e 3 0 c - 3 * e 1 0 c := by
    rw [ee, ee, ← integral_const_mul, ← integral_sub (ii 3) ((ii 1).const_mul 3)]
    exact integral_congr_ae (.of_forall fun z => by simp [He3])
  have v4 : ∫ z, He4 ⟪a, z 0⟫ ∂μ = e 4 0 c - 6 * e 2 0 c + 3 := by
    have c3 : ∫ _z : Fin 2 → E, (3 : ℝ) ∂μ = 3 := by simp
    have s1 := integral_add (f := fun z : Fin 2 → E => ⟪a, z 0⟫ ^ 4 - 6 * ⟪a, z 0⟫ ^ 2) (g := fun _ => (3 : ℝ))
      ((ii 4).sub ((ii 2).const_mul 6)) (integrable_const _)
    rw [c3, integral_sub (ii 4) ((ii 2).const_mul 6), integral_const_mul, ← ee, ← ee] at s1
    exact s1
  refine ⟨i3, i4, ?_, ?_, ?_⟩
  · have := c1 c
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Dk_pos 3 c).le] at this
    rw [v3]
    have e1 : Dk 3 c = β ^ 3 / k + h := by change 1 / k * β ^ 3 + h = _; ring
    have e2 : c.κ * (sk Γ * c.β) = 1 / k * (4 * Γ ^ 2 / (2 * Γ ^ 2 + 1) * β) := rfl
    rw [e1, e2] at this
    refine this.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
  · have := c3 c
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Dk_pos 4 c).le] at this
    rw [v3]
    have e1 : Dk 4 c = β ^ 4 / k + h := by change 1 / k * β ^ 4 + h = _; ring
    have e2 : c.κ * (sk Γ * c.β) + c.κ ^ 2 * (sk Γ ^ 2 * c.β ^ 3 / 2) = 1 / k * (4 * Γ ^ 2 / (2 * Γ ^ 2 + 1) * β) +
        1 / k ^ 2 * (8 * Γ ^ 4 / (2 * Γ ^ 2 + 1) ^ 2 * β ^ 3) := by
      change 1 / k * (4 * Γ ^ 2 / (2 * Γ ^ 2 + 1) * β) + (1 / k) ^ 2 * ((4 * Γ ^ 2 / (2 * Γ ^ 2 + 1)) ^ 2 * β ^ 3 / 2) = _
      rw [div_pow, div_pow]; ring
    rw [e1, e2] at this
    refine this.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
  · have := c2 c
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Dk_pos 4 c).le] at this
    rw [v4]
    have e1 : Dk 4 c = β ^ 4 / k + h := by change 1 / k * β ^ 4 + h = _; ring
    have e2 : ku Γ c.κ * c.β ^ 2 = ku Γ (1 / k) * β ^ 2 := rfl
    rw [e1, e2] at this
    refine this.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))

end RTS.RevWCf
