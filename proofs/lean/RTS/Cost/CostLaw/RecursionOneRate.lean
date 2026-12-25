import RTS.Cost.CostLaw.RandomRecursionAverages

/-!
# One rate for all starts (paper: `prop:recursion`(i))

`CostLinear.Rec.converge` gives a constant and a rate for each start. Here the rate `γ < 1` is chosen before the start, and only
the constant depends on it. The steps are those of `CostDecay.track` and `CostLinear.Rec.converge`. `recursion` collects the
whole statement of part (i): there is one solution `Γ`, and the first two moments converge to it at one rate from every start
with finite second moments. -/

open Finset Filter Topology Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.RevCRate

open CostDecay (Op Op_mono Op_mul Op_nonneg contract)

section Track

variable {V B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype B] {p : B → ℝ} {T : B → V →L[ℝ] V} {G : V → ℝ}

/-- Means and errors of second moments decay at a rate that does not depend on where they start. -/
theorem track [FiniteDimensional ℝ V] (p0 : ∀ b, 0 ≤ p b) (cG : Continuous G) (sG : ∀ (t : ℝ) z, G (t • z) = t ^ 2 * G z)
    (G1 : ∀ z, z ≠ 0 → 0 < G z) (le1 : ∀ z, Op p T G z ≤ G z) (lt2 : ∀ z, z ≠ 0 → Op p T (Op p T G) z < G z) :
    ∃ γ, 0 < γ ∧ γ < 1 ∧ ∀ (l e : ℕ → V → ℝ) (D : ℝ), 0 ≤ D → (∀ z, l 0 z ^ 2 ≤ D * G z) → (∀ z, e 0 z ≤ D * G z) →
      (∀ k z, l (k + 1) z ^ 2 ≤ Op p T (fun z => l k z ^ 2) z) →
      (∀ k z, ∃ q, 0 ≤ q ∧ q ^ 2 ≤ D * G z * Op p T (fun z => l k z ^ 2) z ∧ e (k + 1) z ≤ Op p T (e k) z + 2 * q) →
      ∃ C, 0 ≤ C ∧ ∀ k z, l k z ^ 2 ≤ (C * γ ^ k) ^ 2 * G z ∧ e k z ≤ C * γ ^ k * G z := by
  obtain ⟨δ, A, L, δ0, δ1, A0, G0, hGL, hLA, hL⟩ := contract p0 cG sG G1 le1 lt2
  refine ⟨δ, δ0, δ1, fun l e D D0 l0 e0 hl he => ?_⟩
  have L0 : ∀ z, 0 ≤ L z := fun z => (G0 z).trans (hGL z)
  have a : ∀ k z, l k z ^ 2 ≤ D * (δ ^ k) ^ 2 * L z := fun k => by
    induction k with
    | zero => intro z; simpa using (l0 z).trans (mul_le_mul_of_nonneg_left (hGL z) D0)
    | succ k ih =>
      intro z
      refine (hl k z).trans ((Op_mono p0 ih z).trans ?_)
      rw [Op_mul]
      calc _ ≤ D * (δ ^ k) ^ 2 * (δ ^ 2 * L z) := mul_le_mul_of_nonneg_left (hL z) (by positivity)
        _ = _ := by ring
  obtain ⟨c, hc⟩ : ∃ c, c = D + 2 * D / (1 - δ) := ⟨_, rfl⟩
  have d1 : 0 < 1 - δ := by linarith
  have c0 : D ≤ c := by rw [hc]; exact le_add_of_nonneg_right (by positivity)
  have c1 : c * δ + 2 * D ≤ c := by
    have : 2 * D / (1 - δ) * (1 - δ) = 2 * D := by field_simp
    have : c * (1 - δ) = D * (1 - δ) + 2 * D := by rw [hc, add_mul, this]
    nlinarith [mul_nonneg D0 d1.le]
  have hc0 := D0.trans c0
  have b : ∀ k z, e k z ≤ c * δ ^ k * L z := fun k => by
    induction k with
    | zero => intro z; simpa using (e0 z).trans (mul_le_mul c0 (hGL z) (G0 z) hc0)
    | succ k ih =>
      intro z
      obtain ⟨q, q0, q1, q2⟩ := he k z
      have h1 : Op p T (e k) z ≤ c * δ ^ k * (δ ^ 2 * L z) := by
        refine (Op_mono p0 ih z).trans ?_
        rw [Op_mul]; exact mul_le_mul_of_nonneg_left (hL z) (by positivity)
      have h2 : Op p T (fun z => l k z ^ 2) z ≤ D * (δ ^ (k + 1)) ^ 2 * L z := by
        refine (Op_mono p0 (a k) z).trans ?_
        rw [Op_mul]
        calc _ ≤ D * (δ ^ k) ^ 2 * (δ ^ 2 * L z) := mul_le_mul_of_nonneg_left (hL z) (by positivity)
          _ = _ := by ring
      have h3 : q ≤ D * δ ^ (k + 1) * L z := by
        refine abs_le_of_sq_le_sq' ?_ (by have := L0 z; positivity) |>.2
        have : D * G z * Op p T (fun z => l k z ^ 2) z ≤ D * L z * (D * (δ ^ (k + 1)) ^ 2 * L z) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hGL z) D0) h2 (Op_nonneg p0 (fun z => sq_nonneg _) z) (mul_nonneg D0 (L0 z))
        calc q ^ 2 ≤ D * L z * (D * (δ ^ (k + 1)) ^ 2 * L z) := q1.trans this
          _ = (D * δ ^ (k + 1) * L z) ^ 2 := by ring
      refine q2.trans ?_
      calc _ ≤ c * δ ^ k * (δ ^ 2 * L z) + 2 * (D * δ ^ (k + 1) * L z) := by linarith
        _ = (c * δ + 2 * D) * (δ ^ (k + 1) * L z) := by ring
        _ ≤ c * (δ ^ (k + 1) * L z) := mul_le_mul_of_nonneg_right c1 (by have := L0 z; positivity)
        _ = _ := by ring
  refine ⟨c * A + √(D * A), by positivity, fun k z => ⟨?_, ?_⟩⟩
  · calc l k z ^ 2 ≤ D * (δ ^ k) ^ 2 * (A * G z) := (a k z).trans (mul_le_mul_of_nonneg_left (hLA z) (by positivity))
      _ = (√(D * A) * δ ^ k) ^ 2 * G z := by rw [mul_pow, sq_sqrt (by positivity)]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (G0 z)
        have : √(D * A) * δ ^ k ≤ (c * A + √(D * A)) * δ ^ k :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
        exact pow_le_pow_left₀ (by positivity) this 2
  · calc _ ≤ c * δ ^ k * (A * G z) := (b k z).trans (mul_le_mul_of_nonneg_left (hLA z) (by positivity))
      _ = c * A * δ ^ k * G z := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (G0 z)
        exact le_add_of_nonneg_right (sqrt_nonneg _)

end Track

open CostLinear
open NoiseLimit (lin lin_meas)
open NoiseCost (fn)

variable {B : Type*} [Fintype B] {p : B → ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {st : B → ((E × E) × E) × E → (E × E) × E} {T : B → (E × E) →L[ℝ] (E × E)}
  {r : B → (E × E) →L[ℝ] ℝ} {C' : (E × E) →L[ℝ] E} {ψ : E →L[ℝ] (E × E)} {m : E}

/-- The first two moments converge at one rate from all starts with finite second moments. -/
theorem converge (S : Rec p st T r C' ψ m) {G Γ : E × E → ℝ} (cG : Continuous G) (sG : ∀ (t : ℝ) z, G (t • z) = t ^ 2 * G z)
    (G1 : ∀ z, z ≠ 0 → 0 < G z) (le1 : ∀ z, Op p T G z ≤ G z) (lt2 : ∀ z, z ≠ 0 → Op p T (Op p T G) z < G z)
    (hΓ : ∀ z, Γ z = Op p T Γ z + N p r C' z) {D₁ : ℝ} (Γ0 : ∀ z, 0 ≤ Γ z) (Γ1 : ∀ z, Γ z ≤ D₁ * G z) (D1 : 0 ≤ D₁) :
    ∃ γ, 0 < γ ∧ γ < 1 ∧ ∀ X : Measure ((E × E) × E), Fin3 m X → ∃ A, 0 ≤ A ∧ ∀ k z,
      (∫ x, lin m z x.1 ∂law p st X k) ^ 2 ≤ (A * γ ^ k) ^ 2 * G z ∧
      |∫ x, lin m z x.1 ^ 2 ∂law p st X k - Γ z| ≤ A * γ ^ k * G z := by
  obtain ⟨γ, γ0, γ1, hγ⟩ := track (p := p) (T := T) (G := G) S.p0 cG sG G1 le1 lt2
  refine ⟨γ, γ0, γ1, fun X hX => ?_⟩
  have G0 : ∀ z, 0 ≤ G z := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · have := sG 0 0; rw [zero_smul, zero_pow two_ne_zero, zero_mul] at this; exact this.ge
    · exact (G1 z hz).le
  have fe : ∀ z (x : (E × E) × E), fn m z 0 x = lin m z x.1 := fun z x => by simp [fn]
  have := hX.1
  have mf : Measurable (Prod.fst : (E × E) × E → E × E) := measurable_fst
  have X2 : NoiseLimit.Fin2 m (X.map Prod.fst) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance, fun z => ?_⟩
    rw [memLp_map_measure_iff (lin_meas z).aestronglyMeasurable mf.aemeasurable]
    exact (hX.2 z 0).ae_eq (.of_forall fun x => fe z x)
  have us : ∀ z, ∫ x, lin m z x.1 ^ 2 ∂X = ∫ y, lin m z y ^ 2 ∂X.map Prod.fst := fun z =>
    (integral_map mf.aemeasurable ((lin_meas z).pow_const 2).aestronglyMeasurable).symm
  have ls : ∀ z, ∫ x, lin m z x.1 ∂X = ∫ y, lin m z y ∂X.map Prod.fst := fun z =>
    (integral_map mf.aemeasurable (lin_meas z).aestronglyMeasurable).symm
  obtain ⟨⟨D, D0, hD⟩, -⟩ := CostDecay.quad (F := fun z => ∫ x, lin m z x.1 ^ 2 ∂X) (G := G)
      (by simp only [us]; exact NoiseLimit.second_cont X2)
    (fun t z => by simp only [NoiseLimit.lin_smul, mul_pow, integral_const_mul]) cG sG G1
  obtain ⟨⟨D', D0', hD'⟩, -⟩ := CostDecay.quad (F := N p r C') (G := G) N_cont N_smul cG sG G1
  have u0 : ∀ z, ∫ x, lin m z x.1 ^ 2 ∂X ≤ D * G z := fun z => (le_abs_self _).trans (hD z)
  have n0 : ∀ z, N p r C' z ≤ D' * G z := fun z => (le_abs_self _).trans (hD' z)
  refine hγ (fun k z => ∫ x, lin m z x.1 ∂law p st X k) (fun k z => |∫ x, lin m z x.1 ^ 2 ∂law p st X k - Γ z|)
    (D + D' + D₁) (by linarith) (fun z => ?_) (fun z => ?_) (fun k z => ?_) fun k z => ?_
  · change (∫ x, lin m z x.1 ∂X) ^ 2 ≤ _
    have h1 := NoiseLimit.mean_sq_le X2 z
    rw [← us, ← ls] at h1
    have := G0 z
    nlinarith [u0 z, mul_nonneg D0' this, mul_nonneg D1 this]
  · change |∫ x, lin m z x.1 ^ 2 ∂X - Γ z| ≤ _
    have a := G0 z
    have b : 0 ≤ ∫ x, lin m z x.1 ^ 2 ∂X := integral_nonneg fun x => sq_nonneg _
    rw [abs_le]
    constructor <;> nlinarith [u0 z, Γ0 z, Γ1 z, mul_nonneg D0' a, mul_nonneg D1 a, mul_nonneg D0 a]
  · rw [law_succ]; exact (S.second_step hΓ (S.fin3_law hX k) z).1
  · rw [law_succ]
    obtain ⟨-, q, q0, q1, q2⟩ := S.second_step hΓ (S.fin3_law hX k) z
    refine ⟨q, q0, q1.trans (mul_le_mul_of_nonneg_right ?_ (Op_nonneg S.p0 (fun z => sq_nonneg _) z)), q2⟩
    have a := G0 z
    nlinarith [n0 z, mul_nonneg D0 a, mul_nonneg D1 a]

/-- **`prop:recursion`(i).** There is exactly one function `Γ` with `Γ = Op Γ + N` between zero and a multiple of `G`, and there
is a rate `γ < 1` such that the first two moments converge at this rate from every start with finite second moments. Only the
constant depends on the start. -/
theorem recursion (S : Rec p st T r C' ψ m) {G : E × E → ℝ} (cG : Continuous G) (sG : ∀ (t : ℝ) z, G (t • z) = t ^ 2 * G z)
    (G1 : ∀ z, z ≠ 0 → 0 < G z) (le1 : ∀ z, Op p T G z ≤ G z) (lt2 : ∀ z, z ≠ 0 → Op p T (Op p T G) z < G z) :
    ∃ Γ : E × E → ℝ, ((∀ z, Γ z = Op p T Γ z + N p r C' z) ∧ (∀ z, 0 ≤ Γ z) ∧ ∃ a, ∀ z, Γ z ≤ a * G z) ∧
      (∀ Γ' : E × E → ℝ, (∀ z, Γ' z = Op p T Γ' z + N p r C' z) → (∀ z, 0 ≤ Γ' z) → (∃ a, ∀ z, Γ' z ≤ a * G z) → Γ' = Γ) ∧
      ∃ γ, 0 < γ ∧ γ < 1 ∧ ∀ X : Measure ((E × E) × E), Fin3 m X → ∃ A, 0 ≤ A ∧ ∀ k z,
        (∫ x, lin m z x.1 ∂law p st X k) ^ 2 ≤ (A * γ ^ k) ^ 2 * G z ∧
        |∫ x, lin m z x.1 ^ 2 ∂law p st X k - Γ z| ≤ A * γ ^ k * G z := by
  have G0 : ∀ z, 0 ≤ G z := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · have := sG 0 0; rw [zero_smul, zero_pow two_ne_zero, zero_mul] at this; exact this.ge
    · exact (G1 z hz).le
  obtain ⟨⟨D', D0', hD'⟩, -⟩ := CostDecay.quad (F := N p r C') (G := G) N_cont N_smul cG sG G1
  obtain ⟨Γ, h1, h2, ⟨a, a0, h3⟩, up, lo⟩ := CostDecay.fixed (T := T) S.p0 cG sG G1 le1 lt2 (N := N p r C')
    (N_nonneg S.p0) D0' fun z => (le_abs_self _).trans (hD' z)
  refine ⟨Γ, ⟨h1, h2, a, h3⟩, fun Γ' g1 g2 ⟨a', g3⟩ => funext fun z => le_antisymm ?_ ?_,
    converge S cG sG G1 le1 lt2 h1 h2 h3 a0⟩
  · refine lo Γ' ⟨max a' 0, le_max_right _ _, fun z => (g3 z).trans ?_⟩ (fun z => (g1 z).le) z
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (G0 z)
  · exact up Γ' g2 (fun z => (g1 z).ge) z

end RTS.RevCRate
