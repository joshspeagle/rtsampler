import RTS.Accuracy.Epochs.AlgorithmShuffledData
import RTS.Accuracy.BiasSize.PoissonGradientEveryFriction
import RTS.Bias.AveragedStep.GaussianSecondDifferences

/-!
# The damping cools shuffled data: the standard normal target (paper: `thm:epochs`)

For the standard normal target and `f(x) = ⟪e, x⟫²` the Poisson equation has an explicit solution (`sol`), and the coefficient
of `h` for a damping with the mean estimate `S(x)` over an epoch of zero-sum errors is `-1/(2γ) E ⟪S(x) e, e⟫` (`cool_gauss`).
`shuffled_gauss` applies this to a finite set of data with constant errors: the algorithm on uniformly shuffled data has a
negative coefficient of `h` as soon as one error has a component along `e`. Without damping it is zero (`EpoData.shuffled`).
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.EpoEx

open StepLyap ChainLyap ChainStep StepExpansion StepBias ChainDecay ChainGenerator StationaryLaw MinibatchInstances GaussIBP
  ExplGrad ExplSize EpoWord EpoCoeff EpoLaw EpoBias EpoMain EpoCases EpoData BatchVar BatchNoReplace
open CutSharp (BD)
open NfxBias (One Order2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The solution of the Poisson equation for `f(x) = ⟪e, x⟫²` and the standard normal target. -/
noncomputable def sol (γ : ℝ) (e : E) (z : E × E) : ℝ :=
  -(1 / (2 * γ) + γ / 2) * (⟪e, z.1⟫ * ⟪e, z.1⟫) + -1 * (⟪e, z.1⟫ * ⟪e, z.2⟫) + -(1 / (2 * γ)) * (⟪e, z.2⟫ * ⟪e, z.2⟫)

set_option synthInstance.maxHeartbeats 200000 in
/-- The derivative of `sol`, a linear map of the point. -/
noncomputable def dsol (γ : ℝ) (e : E) : (E × E) →L[ℝ] (E × E) →L[ℝ] ℝ :=
  let A : (E × E) →L[ℝ] ℝ := (innerSL ℝ e).comp (ContinuousLinearMap.fst ℝ E E)
  let B : (E × E) →L[ℝ] ℝ := (innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ E E)
  (-(1 / (2 * γ) + γ / 2)) • (A.smulRight A + A.smulRight A) + (-1 : ℝ) • (A.smulRight B + B.smulRight A) +
    (-(1 / (2 * γ))) • (B.smulRight B + B.smulRight B)

set_option synthInstance.maxHeartbeats 200000 in
theorem dsol_apply (γ : ℝ) (e : E) (z w : E × E) : dsol γ e z w =
    -(1 / (2 * γ) + γ / 2) * (⟪e, z.1⟫ * ⟪e, w.1⟫ + ⟪e, z.1⟫ * ⟪e, w.1⟫) + -1 * (⟪e, z.1⟫ * ⟪e, w.2⟫ + ⟪e, z.2⟫ * ⟪e, w.1⟫) +
      -(1 / (2 * γ)) * (⟪e, z.2⟫ * ⟪e, w.2⟫ + ⟪e, z.2⟫ * ⟪e, w.2⟫) := by
  simp [dsol]; ring

set_option synthInstance.maxHeartbeats 200000 in
theorem sol_deriv (γ : ℝ) (e : E) : fderiv ℝ (sol γ e) = dsol γ e := by
  funext z
  let A : (E × E) →L[ℝ] ℝ := (innerSL ℝ e).comp (ContinuousLinearMap.fst ℝ E E)
  let B : (E × E) →L[ℝ] ℝ := (innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ E E)
  have a : HasFDerivAt A A z := A.hasFDerivAt
  have b : HasFDerivAt B B z := B.hasFDerivAt
  have h := (((a.mul a).const_mul (-(1 / (2 * γ) + γ / 2))).add ((a.mul b).const_mul (-1))).add
    ((b.mul b).const_mul (-(1 / (2 * γ))))
  refine (HasFDerivAt.congr_fderiv (f := sol γ e) h ?_).fderiv
  ext w <;> simp [dsol, A, B] <;> ring

theorem SC_snd : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => z.2 :=
  SC_linear (fun _ => sq_nonneg _) (ContinuousLinearMap.snd ℝ E E) (slow_sq (C := 1) (fun _ => sq_nonneg _) zero_le_one fun z => by
    change ‖z.2‖ ^ 2 ≤ 1 * (1 + ‖z‖ ^ 2)
    have := norm_snd_le z
    nlinarith [norm_nonneg z.2])

variable [FiniteDimensional ℝ E]

theorem sol_test (γ : ℝ) (e : E) : Test (fun z : E × E => ‖z‖ ^ 2) {0} (sol γ e) := by
  have V0 : ∀ z : E × E, 0 ≤ ‖z‖ ^ 2 := fun _ => sq_nonneg _
  have a : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => ⟪e, z.1⟫ := SC_inner V0 (SC.const V0 e) SC_fst
  have b : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => ⟪e, z.2⟫ := SC_inner V0 (SC.const V0 e) SC_snd
  exact ⟨(((SC_mul V0 a a).smul _).add ((SC_mul V0 a b).smul _)).add ((SC_mul V0 b b).smul _),
    fun g hg z => by rw [Set.mem_singleton_iff.mp hg, Prod.mk_zero_zero, add_zero]⟩

theorem sq_test (e : E) : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => ⟪e, z.1⟫ ^ 2 := by
  have := (var_fn e 0).1
  simp only [sub_zero] at this; exact this

/-- **The Poisson equation** of `⟪e, x⟫²` for the standard normal target. -/
theorem sol_gen {γ : ℝ} (γ0 : 0 < γ) (e : E) (z : E × E) :
    gen (fun x : E => -x) γ (sol γ e) z = ⟪e, z.1⟫ ^ 2 - ‖e‖ ^ 2 := by
  have p : ∑ i, ⟪e, stdOrthonormalBasis ℝ E i⟫ * ⟪e, stdOrthonormalBasis ℝ E i⟫ = ‖e‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← (stdOrthonormalBasis ℝ E).sum_inner_mul_inner e e]
    exact sum_congr rfl fun i _ => by rw [real_inner_comm e]
  have l : lapV (sol γ e) z = -(1 / γ) * ‖e‖ ^ 2 := by
    rw [lapV, sol_deriv, (dsol γ e).fderiv, ← p, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [dsol_apply]
    simp only [inner_zero_right]
    field_simp; ring
  rw [gen, l, sol_deriv, dsol_apply]
  simp only [inner_sub_right, inner_neg_right, inner_smul_right]
  field_simp; ring

variable [MeasurableSpace E] [BorelSpace E]

/-- **The coefficient of `h` for the standard normal target** and `f(x) = ⟪e, x⟫²`, for a damping with the mean estimate `M`. -/
theorem cool_gauss (γ : ℝ) (e : E) (M : E →L[ℝ] E) :
    1 / 2 * ∫ y, fderiv ℝ (sol γ e) y (0, M y.2) ∂(stdGaussian E).prod (stdGaussian E) = -(1 / (2 * γ)) * ⟪M e, e⟫ := by
  have i0 : ∫ x : E, ⟪e, x⟫ ∂stdGaussian E = 0 := integral_strongDual_stdGaussian (innerSL ℝ e)
  have i1 : Integrable (fun x : E => ⟪e, x⟫) (stdGaussian E) :=
    ((innerSL ℝ e).comp_memLp' (IsGaussian.memLp_two_id (μ := stdGaussian E))).integrable one_le_two
  have i2 : Integrable (fun x : E => ⟪e, M x⟫) (stdGaussian E) :=
    (((innerSL ℝ e).comp M).comp_memLp' (IsGaussian.memLp_two_id (μ := stdGaussian E))).integrable one_le_two
  obtain ⟨g1, g2⟩ := gauss_second (E := E) ((innerSL ℝ e).smulRight ((innerSL ℝ e).comp M))
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul] at g1 g2
  have g3 : ∑ i, ⟪e, stdOrthonormalBasis ℝ E i⟫ * ⟪e, M (stdOrthonormalBasis ℝ E i)⟫ = ⟪M e, e⟫ := by
    have := (stdOrthonormalBasis ℝ E).sum_inner_mul_inner e (M.adjoint e)
    rw [ContinuousLinearMap.adjoint_inner_right, ] at this
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm e]
  have e1 : ∀ y : E × E, fderiv ℝ (sol γ e) y (0, M y.2) =
      -1 * (⟪e, y.1⟫ * ⟪e, M y.2⟫) + -(1 / γ) * (1 * (⟪e, y.2⟫ * ⟪e, M y.2⟫)) := fun y => by
    rw [sol_deriv, dsol_apply]; simp only [inner_zero_right]; field_simp; ring
  simp only [e1]
  rw [integral_add ((i1.mul_prod i2).const_mul _) (((integrable_const (1 : ℝ)).mul_prod g1).const_mul _),
    integral_const_mul, integral_const_mul, integral_prod_mul (fun x => ⟪e, x⟫) (fun v => ⟪e, M v⟫),
    integral_prod_mul (fun _ : E => (1 : ℝ)) (fun v => ⟪e, v⟫ * ⟪e, M v⟫), i0, g2, g3]
  simp
  ring

/-- The standard normal target. -/
theorem target_gauss {γ : ℝ} (γ0 : 0 < γ) : Target (fun z : E × E => ‖z‖ ^ 2) {0} (stdGaussian E) (fun x => -x) γ := by
  obtain ⟨S, hS⟩ := HypoGrad.half_force (E := E)
  have := target_space γ0 (U := fun x : E => ‖x‖ ^ 2 / 2) ((contDiff_norm_sq ℝ).div_const 2) HypoGrad.half_sq hS one_pos
    HypoGrad.half_inw
  rwa [HypoGrad.gauss_law] at this

section data
variable {D J : Type*} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J] {m : ℕ} {ξ : D → E} {γ κ : ℝ}
  [MeasurableSpace (J → D)] [MeasurableSingletonClass ((J → D) × (J → D))]

/-- **The damping of the algorithm cools shuffled data.** The target is the standard normal law, for example the posterior law of
the mean of normal data, where the errors `ξ d` do not depend on the position. Every epoch passes through the data in a new
uniformly random order, in `m` batches of two halves. The mean of `⟪e, x⟫²` under the stationary law is `|e|² + h c + O(h²)`,
and `c` is negative as soon as one error has a component along `e`. -/
theorem shuffled_gauss [Nonempty D] (γ0 : 0 < γ) (κ0 : 0 < κ) (hJ : 2 ≤ Fintype.card J) (m0 : 0 < m)
    (hD : Fintype.card D = m * Fintype.card (J ⊕ J)) (z : ∑ d, ξ d = 0) (e : E) :
    let c := -(1 / (2 * γ)) * ((2 * Fintype.card J * (Fintype.card D - 1) : ℝ)⁻¹ * ∑ d, ⟪ξ d, e⟫ ^ 2)
    ∃ h₁ b, 0 < h₁ ∧ (∀ h, 0 < h → h ≤ h₁ → One {0} (epoch (fun x : E => -x) (nA (J := J) fun d _ => ξ d)
        (KA κ fun d _ => ξ d) γ (pe m (J ⊕ J) D) halves h)) ∧
      ∫ x, ⟪e, x⟫ ^ 2 ∂stdGaussian E = ‖e‖ ^ 2 ∧
      Order12 {0} (stdGaussian E) (epoch (fun x : E => -x) (nA (J := J) fun d _ => ξ d) (KA κ fun d _ => ξ d) γ
        (pe m (J ⊕ J) D) halves) h₁ (fun x => ⟪e, x⟫ ^ 2) c b ∧ ((∃ d, ⟪ξ d, e⟫ ≠ 0) → c < 0) := by
  intro c
  have N1 : (1 : ℝ) < Fintype.card D := by
    have : 2 ≤ Fintype.card D := by rw [hD, Fintype.card_sum]; nlinarith
    exact_mod_cast this
  have J0 : (0 : ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
  have g2 : ∫ x : E, ⟪e, x⟫ ^ 2 ∂stdGaussian E = ‖e‖ ^ 2 := by
    rw [← SphereMoments.gauss_sq e]
    exact integral_congr_ae (.of_forall fun x => by beta_reduce; rw [real_inner_comm])
  obtain ⟨h₁, h10, O, F⟩ := algo2 (J := J) (target_gauss (E := E) γ0) hJ κ0 (ξ := fun d _ => ξ d) (fun d => BD.const (ξ d))
    (fun _ _ _ _ => rfl) (fun _ => z) (pe_wt hD) m0 id
  obtain ⟨-, F⟩ := F (fun x => ⟪e, x⟫ ^ 2) (sq_test e)
  obtain ⟨⟨v, tv, ev⟩, F⟩ := F _ (sol_test γ e) fun y => by rw [sol_gen γ0, g2]
  have k := F v tv ev
  have hc : cool (stdGaussian E) m (pe m (J ⊕ J) D) (fun i => halves (id i)) (nA (J := J) fun d _ => ξ d) (SA fun d _ => ξ d)
      (sol γ e) = c := by
    have := cool_uniform (J := J) (ξ := fun d _ => ξ d) m0 hJ hD (fun _ => z) (stdGaussian E) (sol γ e)
    refine this.trans ?_
    have q := cool_gauss γ e ((2 * Fintype.card J : ℝ)⁻¹ • Cv (un D) ξ)
    simp only [smul_apply] at q
    have r : ⟪Cv (un D) ξ e, e⟫ = (Fintype.card D : ℝ)⁻¹ * ∑ d, ⟪ξ d, e⟫ ^ 2 := by
      rw [Cv_form, mul_sum]; rfl
    rw [mul_right_comm, q, inner_smul_left, r]
    simp only [c, conj_trivial]
    have : (Fintype.card D : ℝ) - 1 ≠ 0 := by linarith
    have : (Fintype.card D : ℝ) ≠ 0 := by linarith
    field_simp
  rw [hc] at k
  refine ⟨h₁, _, h10, O, g2, k, fun ⟨d, hd⟩ => ?_⟩
  have s : 0 < ∑ d, ⟪ξ d, e⟫ ^ 2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨d, mem_univ _, by positivity⟩
  have : (0 : ℝ) < Fintype.card D - 1 := by linarith
  have : 0 < 1 / (2 * γ) * ((2 * Fintype.card J * (Fintype.card D - 1) : ℝ)⁻¹ * ∑ d, ⟪ξ d, e⟫ ^ 2) := by positivity
  simp only [c]; linarith

end data

end RTS.EpoEx
