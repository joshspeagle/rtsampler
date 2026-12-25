import RTS.Accuracy.Epochs.UniformOrderBias
import RTS.Directional.MiniBatchBias.LogisticRegressionBias

/-!
# Bayesian models on shuffled data (paper: `thm:epochs`)

The hypotheses of `EpoShuffle.shuffled_coef` and `EpoData.algo2` hold for a model with smooth losses, bounded smooth scores of the
data points and a Gaussian prior (`target_bounded`, `bounded_shuffled`, `bounded_algo`), for example for logistic regression
(`logistic_shuffled`, `logistic_algo`). Here the errors of the scores depend on the position.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.EpoBayes

open StepExpansion EpoLaw EpoMain EpoCases EpoData EpoRand EpoShuffle BatchVar LogisticBias
open CutSharp (BD)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Type*} [Fintype D] {l : D → E → ℝ} {r : D → E → E} {lam γ : ℝ}

theorem err_bd (hr : ∀ i, BD (r i)) (i : D) : BD (err r i) := ((hr i).smul _).sub (BD.sum fun i _ => hr i)

theorem err_sum (x : E) : ∑ i, err r i x = 0 := by
  simp only [err, ← smul_sum, sum_sub_distrib, sum_const, card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, sub_self]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The posterior law of a model with bounded scores and a Gaussian prior is a target of the theorem. -/
theorem target_bounded (hl : ∀ i, ContDiff ℝ ∞ (l i)) (hr : ∀ i, BD (r i)) (gr : ∀ i x w, fderiv ℝ (l i) x w = -⟪r i x, w⟫)
    (l0 : 0 < lam) (hγ : 0 < γ) : Target (fun z : E × E => ‖z‖ ^ 2) {0}
      (volume.tilted fun x => -(∑ i, l i x + lam / 2 * ‖x‖ ^ 2)) (full r lam) γ := by
  have bP : BD fun x => ∑ i, r i x := BD.sum fun i _ => hr i
  obtain ⟨S, hS⟩ := force bP lam
  obtain ⟨ζ, hζ⟩ := inward bP l0
  refine target_space (U := fun x => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) hγ ?_ ?_ hS (half_pos l0) hζ
  · exact (ContDiff.sum fun i _ => hl i).add (contDiff_const.mul (contDiff_norm_sq ℝ))
  · intro x w
    have a : HasFDerivAt (fun x => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) (∑ i, fderiv ℝ (l i) x + (lam / 2) • (2 • innerSL ℝ x)) x :=
      (HasFDerivAt.fun_sum fun i _ => ((hl i).differentiable (by simp) x).hasFDerivAt).add
        ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (lam / 2))
    rw [a.fderiv]
    simp only [add_apply, _root_.sum_apply, Finset.sum_apply, gr, smul_apply, innerSL_apply_apply, full, inner_sub_left, sum_inner,
      inner_smul_left]
    simp only [sum_neg_distrib, smul_eq_mul, nsmul_eq_mul, conj_trivial]
    push_cast; ring

variable [DecidableEq D] {K J : Type*} [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J] {m : ℕ}

/-- **Bounded scores, uniformly shuffled data, no damping.** The bias is `h² b + O(h³)` with an explicit coefficient. -/
theorem bounded_shuffled [MeasurableSpace (K → D)] [MeasurableSingletonClass (K → D)] (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (hr : ∀ i, BD (r i)) (gr : ∀ i x w, fderiv ℝ (l i) x w = -⟪r i x, w⟫) (l0 : 0 < lam) (hγ : 0 < γ) (m0 : 0 < m)
    (hN : 2 ≤ Fintype.card D) (hD : Fintype.card D = m * Fintype.card K) :
    SecondWith (fun z : E × E => ‖z‖ ^ 2) {0} (volume.tilted fun x => -(∑ i, l i x + lam / 2 * ‖x‖ ^ 2)) (full r lam) γ
      (fun x => (((m : ℝ) ^ 2 - 1) / (6 * (Fintype.card D - 1))) • dslf (err r) x)
      (epoch (full r lam) (fun (b : K → D) x => av (fun d => err r d x) b) (fun _ _ _ => 1) γ (pe m K D) pass) :=
  shuffled_coef (target_bounded hl hr gr l0 hγ) (err_bd hr) (fun d g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) err_sum
    m0 hN hD

/-- **Bounded scores, shuffled data and the algorithm** with its damping. -/
theorem bounded_algo [Nonempty D] [MeasurableSpace (J → D)] [MeasurableSingletonClass ((J → D) × (J → D))] {κ : ℝ}
    (hl : ∀ i, ContDiff ℝ ∞ (l i)) (hr : ∀ i, BD (r i)) (gr : ∀ i x w, fderiv ℝ (l i) x w = -⟪r i x, w⟫) (l0 : 0 < lam) (hγ : 0 < γ)
    (κ0 : 0 < κ) (m0 : 0 < m) (hJ : 2 ≤ Fintype.card J) (hD : Fintype.card D = m * Fintype.card (J ⊕ J)) :
    Statement (fun z : E × E => ‖z‖ ^ 2) {0} (volume.tilted fun x => -(∑ i, l i x + lam / 2 * ‖x‖ ^ 2)) (full r lam)
      (nA (err r)) (SA (err r)) (KA κ (err r)) γ m (pe m (J ⊕ J) D) halves :=
  algo2 (target_bounded hl hr gr l0 hγ) hJ κ0 (err_bd hr) (fun d g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) err_sum
    (pe_wt hD) m0 id

/-- **Logistic regression with a Gaussian prior**, uniformly shuffled data and no damping. -/
theorem logistic_shuffled [MeasurableSpace (K → D)] [MeasurableSingletonClass (K → D)] (a : D → E) (y : D → ℝ) (l0 : 0 < lam)
    (hγ : 0 < γ) (m0 : 0 < m) (hN : 2 ≤ Fintype.card D) (hD : Fintype.card D = m * Fintype.card K) :
    SecondWith (fun z : E × E => ‖z‖ ^ 2) {0}
      (volume.tilted fun x => -(∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2)) (full (fun i => score (a i) (y i)) lam) γ
      (fun x => (((m : ℝ) ^ 2 - 1) / (6 * (Fintype.card D - 1))) • dslf (err fun i => score (a i) (y i)) x)
      (epoch (full (fun i => score (a i) (y i)) lam) (fun (b : K → D) x => av (fun d => err (fun i => score (a i) (y i)) d x) b)
        (fun _ _ _ => 1) γ (pe m K D) pass) :=
  bounded_shuffled (l := fun i => loss (a i) (y i)) (fun i => loss_smooth _ _) (fun i => score_bd _ _) (fun i => loss_grad _ _)
    l0 hγ m0 hN hD

/-- **Logistic regression with a Gaussian prior**, uniformly shuffled data and the algorithm with its damping. -/
theorem logistic_algo [Nonempty D] [MeasurableSpace (J → D)] [MeasurableSingletonClass ((J → D) × (J → D))] {κ : ℝ} (a : D → E)
    (y : D → ℝ) (l0 : 0 < lam) (hγ : 0 < γ) (κ0 : 0 < κ) (m0 : 0 < m) (hJ : 2 ≤ Fintype.card J)
    (hD : Fintype.card D = m * Fintype.card (J ⊕ J)) :
    Statement (fun z : E × E => ‖z‖ ^ 2) {0}
      (volume.tilted fun x => -(∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2)) (full (fun i => score (a i) (y i)) lam)
      (nA (err fun i => score (a i) (y i))) (SA (err fun i => score (a i) (y i))) (KA κ (err fun i => score (a i) (y i))) γ m
      (pe m (J ⊕ J) D) halves :=
  bounded_algo (l := fun i => loss (a i) (y i)) (fun i => loss_smooth _ _) (fun i => score_bd _ _) (fun i => loss_grad _ _)
    l0 hγ κ0 m0 hJ hD

end RTS.EpoBayes
