import RTS.Optimality.StrongBatchNoise.StrongNoiseCost
import RTS.Optimality.PositionCovariance.IsotropicErrors
import RTS.Accuracy.ErrorOfAverages.AverageConstants
import RTS.Accuracy.BiasSize.BiasCoefficientAlgorithm

/-!
# An example with strong noise: logistic regression (paper: `thm:strong-general`, `cor:strong-cost`)

The errors of the scores are `± a √D e_j` with equal probabilities, where `e_j` is an orthonormal basis of the `D`-dimensional space
and `a = √(2 B γn / h)`. Their covariance is `a² I`, and their third moments vanish. `target` applies the theorem to every target of
`HypoSize.Target` with these errors, `logistic` to logistic regression with a Gaussian prior, and `logistic_mean` gives the cost of the
posterior mean in a direction, for runs that exist from every start.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.StrnCase

open StepExpansion StepBias ChainStep ChainGenerator ChainBounds MinibatchTheorem ExplGrad TavgAlgo CutSharp BatchVar GrowData
  HypoSize StrnAlgo StrnCost
open LogisticBias (score loss)
open ExplThird (tri)

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- The index set of the errors: a direction and a sign. -/
abbrev Ix : Type := Fin (Module.finrank ℝ E) × Bool

variable (E) in
/-- The probability of each error. -/
noncomputable def wx (_ : Ix E) : ℝ := (2 * Module.finrank ℝ E : ℝ)⁻¹

/-- The errors `± √D e_j`. -/
noncomputable def axis (i : Ix E) (_ : E) : E :=
  ((if i.2 then 1 else -1) * √(Module.finrank ℝ E)) • stdOrthonormalBasis ℝ E i.1

theorem dim_pos [Nontrivial E] : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos

theorem wx_sum [Nontrivial E] : ∑ i, wx E i = 1 := by
  have := dim_pos (E := E)
  simp only [wx, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast; field_simp

theorem wx_pos (i : Ix E) : 0 ≤ wx E i := by unfold wx; positivity

theorem axis_mean (x : E) : ∑ i, wx E i • axis i x = 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun j _ => ?_
  simp [axis, wx]

theorem axis_cov [Nontrivial E] (x e : E) : ∑ i, wx E i • ⟪axis i x, e⟫ • axis i x = e := by
  have d := dim_pos (E := E)
  have q := sq_sqrt d.le
  rw [Fintype.sum_prod_type]
  calc _ = ∑ j, ⟪stdOrthonormalBasis ℝ E j, e⟫ • stdOrthonormalBasis ℝ E j := by
        refine sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_bool]
        simp only [axis, wx, real_inner_smul_left, smul_smul, if_true, Bool.false_eq_true, if_false, ← add_smul]
        congr 1
        field_simp
        rw [q]; ring
    _ = e := (stdOrthonormalBasis ℝ E).sum_repr' e

theorem axis_third (x e u : E) : tri (wx E) (fun i => axis i x) e u = 0 := by
  unfold tri
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [axis, wx, real_inner_smul_left, if_true, Bool.false_eq_true, if_false]
  ring

theorem axis_bd (i : Ix E) : BD (axis (E := E) i) := BD.const _

variable [MeasurableSpace E] [BorelSpace E]
variable {J : Type v} [Fintype J] [DecidableEq J] {κ γr γn : ℝ}

/-- The law of the batch of two halves of independent draws from the errors `± √D e_j`. -/
theorem batch_law [Nontrivial E] : ∃ ν : Measure ((J → Ix E) × (J → Ix E)), IsProbabilityMeasure ν ∧ ∀ b, ν.real {b} = pp (pr (wx E)) b := by
  have pr1 : ∑ β : J → Ix E, pr (wx E) β = 1 := pr_sum wx_sum
  refine law_batch (fun b => mul_nonneg (prod_nonneg fun j _ => wx_pos (b.1 j)) (prod_nonneg fun j _ => wx_pos (b.2 j))) ?_
  simp only [pp, Fintype.sum_prod_type, ← mul_sum, pr1, mul_one]

/-- **The theorem holds for every target of `HypoSize.Target`** with the errors `± √D e_j`, and the order of the error is `h`. -/
theorem target [Nontrivial E] {U : E → ℝ} {s : E → E} {η lam : ℝ} (T : Target U s η lam) (g1 : 0 ≤ γr) (g2 : 0 < γn) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) : ∃ (ν : Measure ((J → Ix E) × (J → Ix E))) (_ : IsProbabilityMeasure ν),
      (∀ b, ν.real {b} = pp (pr (wx E)) b) ∧
      StrongRun.{w} (J := J) ν κ γr γn s axis (volume.tilted fun x => -U x) 2 := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  obtain ⟨ν, hν, h⟩ := batch_law (E := E) (J := J)
  exact ⟨ν, hν, h, CovaInst.iso_run.{w} g1 g2 T.smooth T.grad hs α0 inw κ0 hN wx_pos wx_sum axis_bd axis_mean axis_cov h (.inr ⟨rfl, axis_third⟩)⟩

variable (J) in
/-- **The cost of the mean in the direction `e`** without refresh, `γr = 0`: there are a law of the batch, a solution `φ` of the Poisson
equation with the friction `γn`, and for every small step and every long time a run from `z₀` that satisfies the bound for the cost. -/
def MeanCost (pr : Measure E) (s : E → E) (κ γn : ℝ) (e : E) (z₀ : E × E) : Prop :=
  ∃ (ν : Measure ((J → Ix E) × (J → Ix E))) (_ : IsProbabilityMeasure ν) (φ : E × E → ℝ),
    (∀ z, gen s γn φ z = ⟪e, z.1⟫ - ∫ x, ⟪e, x⟫ ∂pr) ∧
    ∀ ε, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ k : ℕ, 0 < k → 1 ≤ δ * (k * h) → k * h * h ^ 2 ≤ δ →
      ∃ (Q : Measure ((E × E) × (ℕ → ((J → Ix E) × (J → Ix E)) × E))) (ℱ : Filtration ℕ inferInstance) (u : _) (z : _),
        IsProbabilityMeasure Q ∧ Run Q ℱ (fun i x => s x + loud J γn axis h i x) ν h 0 κ (dirac z₀) u z ∧
        k * (2 * Fintype.card J) * ∫ o, ((∑ i ∈ range k, ⟪e, (z (i + 1) o).1⟫) / k - ∫ x, ⟪e, x⟫ ∂pr) ^ 2 ∂Q ≤
          2 * (2 * Fintype.card J) * γn / h * ((∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) + ε)

/-- **The cost of the mean** for every target of `HypoSize.Target`. All hypotheses of the theorem hold together: the solution `φ`
exists, and from every start there is a run. -/
theorem mean [Nontrivial E] {U : E → ℝ} {s : E → E} {η lam : ℝ} (T : Target U s η lam) (g2 : 0 < γn)
    (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (e : E) (z₀ : E × E) : MeanCost J (volume.tilted fun x => -U x) s κ γn e z₀ := by
  obtain ⟨ν, hν, -, H⟩ := target.{u, v, max u v} (J := J) (κ := κ) (γr := 0) (γn := γn) T le_rfl g2 κ0 hN
  have t := (ExplSize.mean_fn (E := E) e).1
  have gr : ∀ x : E, |⟪e, x⟫| ≤ ‖e‖ * (1 + ‖x‖ ^ 2) ^ 1 := fun x => by
    refine (abs_real_inner_le_norm e x).trans ?_
    gcongr
    nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
  obtain ⟨φ, tφ, eφ⟩ := (H (fun x => ⟪e, x⟫) t 1 ‖e‖ gr).1
  refine ⟨ν, hν, φ, fun z => by rw [← eφ z, zero_add], fun ε ε0 => ?_⟩
  obtain ⟨δ, δ0, D⟩ := StrnCost.cost H le_rfl g2 t gr tφ eφ z₀ ε0
  refine ⟨δ, δ0, fun h h0 h1 k hk c1 c2 => ?_⟩
  obtain ⟨Q, ℱ, u, z, hQ, R⟩ := run_exists (J := J) (ν := ν) (fun i x => s x + loud J γn axis h i x) h 0 κ (dirac z₀)
  refine ⟨Q, ℱ, u, z, hQ, R, ?_⟩
  have := D h h0 h1 k hk c1 c2 Q ℱ u z R
  rwa [zero_add, div_self g2.ne', one_mul] at this

/-- The posterior of logistic regression with a Gaussian prior of precision `lam`, for every data set `(a i, y i)`. -/
theorem logistic_target {I : Type*} [Fintype I] (a : I → E) (y : I → ℝ) {lam : ℝ} (l0 : 0 < lam) :
    Target (fun x => ∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2) (LogisticBias.full (fun i => score (a i) (y i)) lam)
      lam lam :=
  concave_target (l := fun i => loss (a i) (y i)) (fun i => LogisticBias.loss_smooth _ _) (fun i => LogisticBias.score_bd _ _)
    (fun i => LogisticBias.loss_grad _ _) (fun i x w => TavgCor.logistic_concave _ _ x w) l0

/-- **Logistic regression with a Gaussian prior** of precision `lam`, for every data set `(a i, y i)`. -/
theorem logistic [Nontrivial E] {I : Type*} [Fintype I] (a : I → E) (y : I → ℝ) {lam : ℝ} (l0 : 0 < lam) (g1 : 0 ≤ γr) (g2 : 0 < γn)
    (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) : ∃ (ν : Measure ((J → Ix E) × (J → Ix E))) (_ : IsProbabilityMeasure ν),
      (∀ b, ν.real {b} = pp (pr (wx E)) b) ∧
      StrongRun.{w} (J := J) ν κ γr γn (LogisticBias.full (fun i => score (a i) (y i)) lam) axis
        (volume.tilted fun x => -(∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2)) 2 :=
  target (logistic_target a y l0) g1 g2 κ0 hN

/-- **The cost of the posterior mean in the direction `e`** for logistic regression without refresh. -/
theorem logistic_mean [Nontrivial E] {I : Type*} [Fintype I] (a : I → E) (y : I → ℝ) {lam : ℝ} (l0 : 0 < lam) (g2 : 0 < γn)
    (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (e : E) (z₀ : E × E) :
    MeanCost J (volume.tilted fun x => -(∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2))
      (LogisticBias.full (fun i => score (a i) (y i)) lam) κ γn e z₀ :=
  mean (logistic_target a y l0) g2 κ0 hN e z₀

end RTS.StrnCase
