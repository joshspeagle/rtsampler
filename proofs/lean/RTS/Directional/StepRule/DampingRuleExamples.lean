import RTS.Directional.StepRule.BatchesWithoutReplacement
import RTS.Directional.StepRule.HeavyTailedScores
import RTS.Directional.MiniBatchBias.LogisticRegressionBias

/-!
# Examples for `prop:heavy-tails` and `prop:no-rule`

`algo_loss` and `algo_rate` apply `HeavyTail.no_rule` and `HeavyTail.rate` to the algorithm itself. In one dimension its
damping is a function of the errors in the batch with values in `[0, 1]` (`law_fac`), and without errors its variance is
`1 - h²/4` (`quiet_var`).
-/

open Real Finset Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace RTS.ExFactors

open BatchVar CutRule NoiseLimit AlgoTwo CutSharp HeavyTail MinibatchInstances

section index

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The law of the chain does not depend on the names of the batches. -/
theorem law_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (p : B → ℝ) (K : B → E →L[ℝ] E) (H : E →L[ℝ] E) (n : B → E)
    (m : E) (h c s : ℝ) (X : Measure (E × E)) (k : ℕ) :
    NoiseLimit.law (fun a => p (e a)) (fun a => K (e a)) H (fun a => n (e a)) m h c s X k =
      NoiseLimit.law p K H n m h c s X k := by
  have : nxt (fun a => p (e a)) (fun a => K (e a)) H (fun a => n (e a)) m h c s = nxt p K H n m h c s := by
    funext Y
    exact Fintype.sum_equiv e _ _ fun a => rfl
  unfold NoiseLimit.law
  rw [this]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The cut of a multiple of the identity. -/
theorem cutm_smul (r ω : ℝ) : cutm ω (r • ContinuousLinearMap.id ℝ E) = min r ω • ContinuousLinearMap.id ℝ E := by
  have sR : ∀ x y : E, ⟪(r • ContinuousLinearMap.id ℝ E) x, y⟫ = ⟪x, (r • ContinuousLinearMap.id ℝ E) y⟫ := fun x y => by
    change ⟪r • x, y⟫ = ⟪x, r • y⟫
    rw [real_inner_smul_left, real_inner_smul_right]
  have e : ∀ i, ev (r • ContinuousLinearMap.id ℝ E) i = r := fun i => by
    rw [ev_form sR]
    change ⟪r • eb (r • ContinuousLinearMap.id ℝ E) i, eb (r • ContinuousLinearMap.id ℝ E) i⟫ = r
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, (eb _).orthonormal.1 i]; ring
  ext x
  have o := diag_one (eb (r • ContinuousLinearMap.id ℝ E)) x
  unfold cutm
  simp only [e]
  rw [diag_apply] at o ⊢
  change _ = min r ω • x
  conv_rhs => rw [← o]
  rw [smul_sum]
  exact sum_congr rfl fun i _ => by rw [one_mul, smul_smul]

end index

/-! ### The algorithm in one dimension -/

section line

variable {J : Type*} [Fintype J] [DecidableEq J] {h : ℝ}

/-- The noise estimate of one half in one dimension. -/
noncomputable def est (h : ℝ) (g : J → ℝ) : ℝ :=
  h ^ 2 / (2 * (Fintype.card J * (Fintype.card J - 1))) * ∑ j, (g j - (Fintype.card J : ℝ)⁻¹ * ∑ i, g i) ^ 2

omit [DecidableEq J] in
theorem est_nonneg (hN : 2 ≤ Fintype.card J) (g : J → ℝ) : 0 ≤ est h g := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have n1 : 0 < (Fintype.card J : ℝ) - 1 := by linarith
  unfold est; positivity

/-- The damping of the algorithm in one dimension, as a function of the errors in the two halves of the batch. -/
noncomputable def fac (h : ℝ) (g : J ⊕ J → ℝ) : ℝ :=
  1 - (min (est h fun j => g (.inl j)) (3 / 2) + min (est h fun j => g (.inr j)) (3 / 2)) / 4 -
    (min (est h fun j => g (.inl j)) (3 / 2) - min (est h fun j => g (.inr j)) (3 / 2)) ^ 2 / 32

omit [DecidableEq J] in
theorem fac_mem (hN : 2 ≤ Fintype.card J) (g : J ⊕ J → ℝ) : 0 ≤ fac h g ∧ fac h g ≤ 1 :=
  algo_factor (le_min (est_nonneg hN _) (by norm_num)) (min_le_right _ _) (le_min (est_nonneg hN _) (by norm_num))
    (min_le_right _ _)

omit [DecidableEq J] in
theorem fac_zero : fac h (0 : J ⊕ J → ℝ) = 1 := by
  have e : est h (fun _ : J => (0 : ℝ)) = 0 := by simp [est]
  change 1 - (min (est h fun _ : J => (0 : ℝ)) (3 / 2) + min (est h fun _ : J => (0 : ℝ)) (3 / 2)) / 4 -
    (min (est h fun _ : J => (0 : ℝ)) (3 / 2) - min (est h fun _ : J => (0 : ℝ)) (3 / 2)) ^ 2 / 32 = 1
  rw [e, min_eq_left (by norm_num : (0 : ℝ) ≤ 3 / 2)]; norm_num

/-- On the line the estimate from a half is a number. -/
theorem Rb_line {ι : Type*} [Fintype ι] (ξ : ι → ℝ) (β : J → ι) :
    Rb ξ h β = est h (fun j => ξ (β j)) • ContinuousLinearMap.id ℝ ℝ := by
  refine ContinuousLinearMap.ext_ring ?_
  change (1 / 2 : ℝ) • Zh ξ h β 1 = est h (fun j => ξ (β j)) • (1 : ℝ)
  rw [Zh_apply]
  simp only [ip, mul_one, smul_eq_mul, av, est, ← pow_two]
  rw [← mul_assoc, show h ^ 2 / (2 * ((Fintype.card J : ℝ) * (Fintype.card J - 1))) =
    1 / 2 * (h ^ 2 / (Fintype.card J * (Fintype.card J - 1))) by rw [div_mul_div_comm, one_mul]]

/-- **In one dimension the algorithm is a chain of `HeavyTail.no_rule`** with the damping `fac`. The batch consists of two halves
`J`. -/
theorem law_fac (w ξ : Fin 3 → ℝ) (m γ : ℝ) (X : Measure (ℝ × ℝ)) (k : ℕ) :
    ch (fac (J := J) h) w ξ m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k =
      law2 J w ξ (3 / 2) (ContinuousLinearMap.id ℝ ℝ) m h γ X k := by
  unfold ch law2 chain2
  rw [← law_equiv (Equiv.sumArrowEquivProdArrow J J (Fin 3))]
  congr 1
  · funext β
    change ∏ j, w (β j) = (∏ j, w (β (.inl j))) * ∏ j, w (β (.inr j))
    exact Fintype.prod_sum_type _
  · funext β
    change _ = ContinuousLinearMap.id ℝ ℝ - (1 / 2 : ℝ) • Xm (cutm (3 / 2) (Rb ξ h fun j => β (.inl j)))
      (cutm (3 / 2) (Rb ξ h fun j => β (.inr j)))
    rw [Rb_line, Rb_line, cutm_smul, cutm_smul]
    refine ContinuousLinearMap.ext_ring ?_
    simp only [sub_apply, smul_apply, Xm_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, fac]
    ring
  · funext β
    change av ξ β = (1 / 2 : ℝ) • (av ξ (fun j => β (.inl j)) + av ξ fun j => β (.inr j))
    simp only [av, Fintype.sum_sum_type, Fintype.card_sum, Nat.cast_add, smul_eq_mul]
    rw [← two_mul, mul_inv]; ring

/-- The parameters of the refresh. -/
theorem refresh {γ : ℝ} (hγ : 0 < γ) (h0 : 0 < h) : 0 ≤ exp (-γ * h) ∧ exp (-γ * h) < 1 ∧
    exp (-γ * h) ^ 2 + √(1 - exp (-2 * γ * h)) ^ 2 = 1 ∧ 0 < √(1 - exp (-2 * γ * h)) := by
  have gh : 0 < γ * h := mul_pos hγ h0
  have c1 : exp (-γ * h) < 1 := exp_lt_one_iff.mpr (by linarith)
  have c2 : exp (-2 * γ * h) = exp (-γ * h) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have c0 := exp_pos (-γ * h)
  have c3 : 0 < 1 - exp (-γ * h) ^ 2 := by nlinarith
  rw [c2]
  exact ⟨c0.le, c1, by rw [sq_sqrt c3.le]; ring, sqrt_pos.mpr c3⟩

/-- Without errors the variance of the algorithm is `1 - h²/4`. -/
theorem quiet_var (hN : 2 ≤ Fintype.card J) {γ m V₀ : ℝ} (h0 : 0 < h) (h2 : h ^ 2 < 2) (hγ : 0 < γ) {w : Fin 3 → ℝ}
    (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1)
    (t : ∀ X, Fin2 m X → Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂ch (fac (J := J) h) w 0 m h (exp (-γ * h))
      √(1 - exp (-2 * γ * h)) X k) atTop (𝓝 V₀)) : V₀ = 1 - h ^ 2 / 4 := by
  obtain ⟨c0, c1, cs, s0⟩ := refresh hγ h0
  have a := silent (fac (J := J) h) (fun g => (fac_mem hN g).1) (fun g => (fac_mem hN g).2) w0 w1 h0 h2 c0 cs s0
    (BatchNoReplace.fin2_dirac m)
  rw [fac_zero, exact_gradient h2 c0 c1] at a
  exact tendsto_nhds_unique (t _ (BatchNoReplace.fin2_dirac m)) a

/-- **The algorithm cannot be accurate for all scores.** For every step, every friction, every batch size and every value `Z`
of the kick noise there are scores on three points for which the variance of the algorithm is at least
`(1 + (Z / 4) coth (γ h / 2) - ε) (1 - h² / 4)`, and the chance that one of `K₀` batches shows an error is at most `ε`. -/
theorem algo_loss (hN : 2 ≤ Fintype.card J) {γ m Z ε : ℝ} (h0 : 0 < h) (h2 : h ^ 2 < 2) (hγ : 0 < γ) (Z0 : 0 < Z) (ε0 : 0 < ε)
    (K₀ : ℕ) :
    ∃ w ξ : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i * ξ i = 0 ∧
      h ^ 2 / Fintype.card (J ⊕ J) * ∑ i, w i * ξ i ^ 2 = Z ∧ K₀ * loud (J ⊕ J) w ξ ≤ ε ∧
      ∃ V : ℝ, (1 + Z / 4 * ((1 + exp (-γ * h)) / (1 - exp (-γ * h))) - ε) * (1 - h ^ 2 / 4) ≤ V ∧
        ∀ X, Fin2 m X → Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂law2 J w ξ (3 / 2) (ContinuousLinearMap.id ℝ ℝ) m h γ X k)
          atTop (𝓝 V) := by
  have ne : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c0, c1, cs, s0⟩ := refresh hγ h0
  obtain ⟨w, ξ, w0, w1, a, b, l, V₀, V, V0, low, t1, t2⟩ := no_rule (J := J ⊕ J) (fac h) (fun g => (fac_mem hN g).1)
    (fun g => (fac_mem hN g).2) (m := m) h0 h2 c0 cs s0 Z0 ε0 K₀
  rw [quiet_var hN h0 h2 hγ w0 w1 t1] at low
  refine ⟨w, ξ, w0, w1, a, b, l, V, low, fun X hX => ?_⟩
  simp only [← law_fac]
  exact t2 X hX

/-- **The order of the loss, for the algorithm itself.** -/
theorem algo_rate (hN : 2 ≤ Fintype.card J) {δ Mδ γ m : ℝ} (δ0 : 0 ≤ δ) (hM : 0 < Mδ) (hγ : 0 < γ) (h0 : 0 < h) (h1 : h ≤ 1)
    (g1 : γ * h ≤ 1) (small : Mδ * h ≤ 4 * γ * Fintype.card (J ⊕ J)) :
    ∃ w ξ : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i * ξ i = 0 ∧ ∑ i, w i * (ξ i ^ 2) ^ (1 + δ) = Mδ ∧
      ∃ V : ℝ, (1 + 8 / 128 ^ (1 + δ) * (Mδ * h ^ (1 + 2 * δ) / (γ * (Fintype.card (J ⊕ J) : ℝ) ^ (1 + 2 * δ)))) *
          (1 - h ^ 2 / 4) ≤ V ∧
        ∀ X, Fin2 m X → Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂law2 J w ξ (3 / 2) (ContinuousLinearMap.id ℝ ℝ) m h γ X k)
          atTop (𝓝 V) := by
  have ne : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w, ξ, w0, w1, a, b, V₀, V, V0, low, t1, t2⟩ := rate (J := J ⊕ J) (fac h) (fun g => (fac_mem hN g).1)
    (fun g => (fac_mem hN g).2) (m := m) δ0 hM hγ h0 h1 g1 small
  rw [quiet_var hN h0 (by nlinarith) hγ w0 w1 t1] at low
  refine ⟨w, ξ, w0, w1, a, b, V, low, fun X hX => ?_⟩
  simp only [← law_fac]
  exact t2 X hX

end line

end RTS.ExFactors
