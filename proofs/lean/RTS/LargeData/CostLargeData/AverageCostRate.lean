import RTS.Cost.CostLaw.ReferencePointRegression
import RTS.LargeData.CostLargeData.SumFromCovariances
import RTS.Cost.CostLaw.SecondMomentBoundedError

/-!
# The cost of an average with an error of `C / k`: general lemmas

`RvDRate.cost_add` gives the second moment of the running sum of a random linear recursion up to a constant. `sharpen` applies it
to a chain with a known limit of the cost, whose running sum may differ by a linear function of the state, so that the error
`C / √k` of this limit becomes `C / k`. `of_sum` and `average` pass between the sum and the average of `k` points.
-/

open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.BigCostAny

open NoiseLimit (lin)
open NoiseCost (fn)
open CostDecay (Op)
open CostLinear (Rec Fin3 law N)

variable {B : Type*} [Fintype B] {p : B → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {st : B → ((E × E) × E) × E → (E × E) × E} {T : B → (E × E) →L[ℝ] (E × E)} {r : B → (E × E) →L[ℝ] ℝ}
  {C' : (E × E) →L[ℝ] E} {ψ : E →L[ℝ] (E × E)} {m : E} {X : Measure ((E × E) × E)}

/-- **From `C / √k` to `C / k`.** `st'` is a chain with the same states whose running sum differs by the linear function `ℓ` of the
state, and `z` solves the equation of `RvDRate.cost_add`. If the second moment of the running sum of `st'`, divided by `k`, is
`R` up to `c / √k`, then this second moment is `k R` up to a constant. -/
theorem sharpen (S : Rec p st T r C' ψ m) {G Γ : E × E → ℝ} (cG : Continuous G) (sG : ∀ (t : ℝ) z, G (t • z) = t ^ 2 * G z)
    (G1 : ∀ z, z ≠ 0 → 0 < G z) (le1 : ∀ z, Op p T G z ≤ G z) (lt2 : ∀ z, z ≠ 0 → Op p T (Op p T G) z < G z)
    (hΓ : ∀ z, Γ z = Op p T Γ z + N p r C' z) {D₁ : ℝ} (Γ0 : ∀ z, 0 ≤ Γ z) (Γ1 : ∀ z, Γ z ≤ D₁ * G z) (D1 : 0 ≤ D₁)
    {st' : B → ((E × E) × E) × E → (E × E) × E} (ms' : ∀ b, Measurable (st' b)) {ℓ : E × E → E} (mℓ : Measurable ℓ) {w : E}
    {z : E × E} (hz : ∑ b, p b • T b z + ψ w = z) {y : E × E}
    (hy : ∀ x, ⟪w, ℓ x⟫ = lin m y x) (hℓ : ∀ (z : E × E) w', ∃ z', ∀ x, ⟪w', ℓ x⟫ + lin m z' x = lin m z x)
    (h : ∀ b x ξ, st' b ((x.1, x.2 + ℓ x.1), ξ) = ((st b (x, ξ)).1, (st b (x, ξ)).2 + ℓ (st b (x, ξ)).1))
    (hX : Fin3 m X) {R c : ℝ} (old : ∀ k : ℕ, 0 < k → |(∫ x, ⟪w, x.2⟫ ^ 2 ∂law p st' X k) / k - R| ≤ c / √k) :
    ∃ C, 0 ≤ C ∧ ∀ k : ℕ, |∫ x, ⟪w, x.2⟫ ^ 2 ∂law p st' X k - k * R| ≤ C := by
  have mΦ : Measurable fun x : (E × E) × E => ((x.1, x.2 + ℓ x.1) : (E × E) × E) := by fun_prop
  have mΨ : Measurable fun x : (E × E) × E => ((x.1, x.2 - ℓ x.1) : (E × E) × E) := by fun_prop
  have pX := hX.1
  have inv : (X.map fun x => (x.1, x.2 - ℓ x.1)).map (fun x => (x.1, x.2 + ℓ x.1)) = X := by
    rw [Measure.map_map mΦ mΨ]
    have : ((fun x : (E × E) × E => ((x.1, x.2 + ℓ x.1) : (E × E) × E)) ∘ fun x => (x.1, x.2 - ℓ x.1)) = id := by
      funext x; exact Prod.ext rfl (sub_add_cancel _ _)
    rw [this, Measure.map_id]
  have hX' : Fin3 m (X.map fun x => (x.1, x.2 - ℓ x.1)) :=
    ⟨(Measure.isProbabilityMeasure_map_iff mΨ.aemeasurable).mpr pX, fun z w' => by
      rw [memLp_map_measure_iff (NoiseCost.fn_meas z w').aestronglyMeasurable mΨ.aemeasurable]
      obtain ⟨z', hz'⟩ := hℓ z w'
      refine (hX.2 z' w').ae_eq (.of_forall fun x => ?_)
      simp only [Function.comp, fn, inner_sub_right, ← hz']; ring⟩
  have e : ∀ k, ∫ x, ⟪w, x.2⟫ ^ 2 ∂law p st' X k = ∫ x, fn m y w x ^ 2 ∂law p st (X.map fun x => (x.1, x.2 - ℓ x.1)) k := fun k => by
    conv_lhs => rw [← inv]
    rw [CostLinear.law_map S.meas ms' mΦ (fun b x ξ => h b x ξ) _ S.p1 S.p0 k, integral_map mΦ.aemeasurable (by fun_prop)]
    simp only [inner_add_right, hy, fn, add_comm]
  obtain ⟨A, γ, A0, γ0, γ1, conv⟩ := S.converge cG sG G1 le1 lt2 hΓ Γ0 Γ1 D1 hX'
  obtain ⟨C, C0, hC⟩ := RvDRate.cost_add S cG sG G1 le1 lt2 Γ0 D1 Γ1 hX' A0 γ0 γ1 conv hz rfl y
  simp only [← e] at hC
  refine ⟨C, C0, fun k => ?_⟩
  rw [← BigCostSum.rate_unique (fun k => (hC k).2) old]
  exact (hC k).2

/-- An error of `c (√k + 1)` for the sum is an error of `2 c / √k` after division by `k`. -/
theorem of_sum {V R c : ℝ} {k : ℕ} (hk : 0 < k) (h : |V - k * R| ≤ c * (√k + 1)) : |V / k - R| ≤ 2 * c / √k := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have k1 : 1 ≤ √(k:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hk)
  have c0 : 0 ≤ c := by
    by_contra n
    have := (abs_nonneg _).trans h
    nlinarith [not_le.mp n]
  have e : V / k - R = (V - k * R) / k := by field_simp
  rw [e, abs_div, abs_of_pos k0, div_le_div_iff₀ k0 (by linarith)]
  have s : √(k:ℝ) * √k = k := mul_self_sqrt k0.le
  have a := mul_le_mul_of_nonneg_right h (sqrt_nonneg (k:ℝ))
  nlinarith [mul_nonneg c0 (sub_nonneg.mpr k1), mul_nonneg (mul_nonneg c0 (sub_nonneg.mpr k1)) (sqrt_nonneg (k:ℝ))]

/-- **From the sum to the average.** `sh` is the conclusion of `sharpen`. The average of `k` points is measured in the units of a
cost: `B` is the number of datum-gradients of a step and `a` is the variance of the target. -/
theorem average {μ : ℕ → Measure ((E × E) × E)} {u : E} {a B κ C : ℝ} (a0 : 0 < a) (B0 : 0 < B)
    (sh : ∀ {R c : ℝ}, (∀ k : ℕ, 0 < k → |(∫ x, ⟪u, x.2⟫ ^ 2 ∂μ k) / k - R| ≤ c / √k) →
      ∃ C, 0 ≤ C ∧ ∀ k : ℕ, |∫ x, ⟪u, x.2⟫ ^ 2 ∂μ k - k * R| ≤ C)
    (old : ∀ k : ℕ, 0 < k → |∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ∂μ k| ≤ C / k ∧
      |k * B * (∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ^ 2 ∂μ k) / a - κ| ≤ C / √k) :
    ∃ C, 0 ≤ C ∧ ∀ k : ℕ, 0 < k → |∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ∂μ k| ≤ C / k ∧
      |k * B * (∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ^ 2 ∂μ k) / a - κ| ≤ C / k := by
  have e : ∀ k : ℕ, ∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ^ 2 ∂μ k = (k:ℝ)⁻¹ ^ 2 * ∫ x, ⟪u, x.2⟫ ^ 2 ∂μ k := fun k => by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [real_inner_smul_right]; ring)
  simp only [e] at old ⊢
  obtain ⟨C', C0, hC⟩ := sh (R := a / B * κ) (c := a / B * C) fun k hk => by
    have k0 : (0:ℝ) < k := by exact_mod_cast hk
    have e1 : (∫ x, ⟪u, x.2⟫ ^ 2 ∂μ k) / k - a / B * κ =
        a / B * (k * B * ((k:ℝ)⁻¹ ^ 2 * ∫ x, ⟪u, x.2⟫ ^ 2 ∂μ k) / a - κ) := by field_simp
    rw [e1, abs_mul, abs_of_pos (by positivity : 0 < a / B)]
    exact (mul_le_mul_of_nonneg_left (old k hk).2 (by positivity : 0 ≤ a / B)).trans (le_of_eq (by ring))
  have C1 : 0 ≤ C := by have := (abs_nonneg _).trans (old 1 one_pos).1; simpa using this
  have x1 : 0 ≤ B / a * C' := by positivity
  refine ⟨C + B / a * C', by positivity, fun k hk => ?_⟩
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨(old k hk).1.trans (by gcongr; linarith), ?_⟩
  have e1 : k * B * ((k:ℝ)⁻¹ ^ 2 * ∫ x, ⟪u, x.2⟫ ^ 2 ∂μ k) / a - κ =
      B / a * (∫ x, ⟪u, x.2⟫ ^ 2 ∂μ k - k * (a / B * κ)) / k := by field_simp
  rw [e1, abs_div, abs_mul, abs_of_pos (by positivity : 0 < B / a), abs_of_pos k0]
  gcongr
  linarith [mul_le_mul_of_nonneg_left (hC k) (by positivity : 0 ≤ B / a)]

end RTS.BigCostAny
