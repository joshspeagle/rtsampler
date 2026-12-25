import RTS.HighDim.ProductQuartic.CoordinateIntegrationByParts
import RTS.HighDim.ProductQuartic.ProductShadowModifier
import RTS.Dynamics.Flow.FrequencyLaplacian

/-!
# The anharmonicity ratio of product targets (paper: Section 2.4, after `thm:omega-L`)

On a product target `L(x) = Σ L₁(x_i)` the ratio `Ω_FL⁴/Ω_L⁴ - 1` stays bounded away from zero as `D → ∞`, unless `L₁''` is constant.

`pair_centered`: centered fourth moments of a uniform direction. `second_dot`: the second derivative of `L` along the flow in coordinates.
`product_ratio`: a lower bound of the ratio in every dimension `D ≥ 2`. It comes from the component of the second derivative of `L` along
`Σ (L₁''(x_i) - E L₁'') (u_i² - 1/D)`, and it tends to `2 Var(L₁) Var(L₁'')/(E L₁'')²`.
`bounded_away`: the statement of the paper. `quartic`: the product quartic.
-/

open Real MeasureTheory Measure ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace RTS.TextCleanProduct

open Sampler MartsLimit ProductStart MeanStart MeanResponse MeanShadow MeanIbp
open MeanFree (Po)
open SamplerRun (sv LD)
open FlowOmega (dot om2 om4 ctr contDiff_gradient)
open FlowLaplace (piL)

section sphere
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `E[(u·w)² ((u·e)² - 1/D)] = 2/(D(D+2)) ((w·e)² - |w|²/D)` for a unit vector `e`. -/
theorem pair_centered [Nontrivial E] (w : E) {e : E} (he : ‖e‖ = 1) :
    ∫ u : Dir E, ⟪(u : E), w⟫ ^ 2 * (⟪(u : E), e⟫ ^ 2 - 1 / (Module.finrank ℝ E : ℝ)) ∂unif E =
      2 / ((Module.finrank ℝ E : ℝ) * (Module.finrank ℝ E + 2)) * (⟪w, e⟫ ^ 2 - ‖w‖ ^ 2 / Module.finrank ℝ E) := by
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have i4 : Integrable (fun u : Dir E => ⟪(u : E), w⟫ ^ 2 * ⟪(u : E), e⟫ ^ 2) (unif E) :=
    SphereMoments.integrable_dir (by fun_prop)
  have i2 : Integrable (fun u : Dir E => ⟪(u : E), w⟫ ^ 2 * (1 / (Module.finrank ℝ E : ℝ))) (unif E) :=
    SphereMoments.integrable_dir (by fun_prop)
  simp only [mul_sub]
  rw [integral_sub i4 i2, integral_mul_const, SphereMoments.fourth_pair, SphereMoments.second, he]
  field_simp; ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- The second derivative through the Hessian. -/
theorem second_eq {L : E → ℝ} (hL : ContDiff ℝ 3 L) (x u v : E) :
    fderiv ℝ (fderiv ℝ L) x u v = ⟪ShadowThm.Hess L x u, v⟫ := by
  have h1 : HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) x) x :=
    ((hL.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  have h2 : HasFDerivAt (fun y => gradient L y) (ShadowThm.Hess L x) x :=
    ((contDiff_gradient hL).differentiable (by norm_num) x).hasFDerivAt
  have h3 : HasFDerivAt (fun y => fderiv ℝ L y v) ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ L) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x h1
  have h4 := h2.inner ℝ (hasFDerivAt_const v x)
  have e : (fun y => fderiv ℝ L y v) = fun y => ⟪gradient L y, v⟫ := funext fun y => FlowLaplace.fderiv_grad L y v
  rw [e] at h3
  have := congrArg (fun T : E →L[ℝ] ℝ => T u) (h3.unique h4)
  simpa using this

end sphere

variable {L l l1 : ℝ → ℝ} {n : ℕ}

theorem cL3 (P : Po L l l1) : ContDiff ℝ 3 L := by
  have e : deriv L = l := funext fun x => (P.d0 x).deriv
  rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨fun x => (P.d0 x).differentiableAt, by simp, by rw [e]; exact P.Cl⟩

theorem cLD (P : Po L l l1) (b : ℝ) : ContDiff ℝ 3 (LD (n := n) L b) := by
  unfold LD
  exact ContDiff.sum fun i _ => ((cL3 P).comp (contDiff_euclidean.mp contDiff_id i)).add contDiff_const

theorem fin_Sp (n : ℕ) : (Module.finrank ℝ (Sp n) : ℝ) = (n : ℝ) + 1 := by simp [Sp]

/-- The first derivative of the potential along the flow. -/
theorem first_dot (P : Po L l l1) (b : ℝ) (z : Phase (Sp n)) :
    dot (FlowOmega.fld (LD L b)) (LD L b) 1 z = ⟪(z.2 : Sp n), sv l z.1⟫ := by
  rw [FlowLaplace.dot_one (cLD P b), MeanPhi.grad_eq P]

/-- The second derivative of the potential along the flow. -/
theorem second_dot (P : Po L l l1) (b : ℝ) (z : Phase (Sp n)) :
    dot (FlowOmega.fld (LD L b)) (LD L b) 2 z =
      ∑ i, l1 (z.1 i) * (z.2 : Sp n) i ^ 2 - (n : ℝ)⁻¹ * (∑ i, l (z.1 i) ^ 2 - ⟪(z.2 : Sp n), sv l z.1⟫ ^ 2) := by
  rw [FlowLaplace.dot_two (cLD P b), second_eq (cLD P b), SamplerRun.inner_sum, MeanPhi.grad_eq P, cod_Sp, SamplerRun.norm_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeanPhi.hess_eq P]; ring

/-- The test function `Σ f(x_i) (u_i² - 1/D)`. -/
noncomputable def Fd (f : ℝ → ℝ) (z : Phase (Sp n)) : ℝ := ∑ i, f (z.1 i) * ((z.2 : Sp n) i ^ 2 - 1 / ((n : ℝ) + 1))

/-- The coordinate vectors. -/
noncomputable def ei (i : Fin (n + 1)) : Sp n := EuclideanSpace.single i 1

theorem inner_ei (u : Sp n) (i : Fin (n + 1)) : ⟪u, ei i⟫ = u i := by simp [ei, EuclideanSpace.inner_single_right]

theorem norm_ei (i : Fin (n + 1)) : ‖(ei i : Sp n)‖ = 1 := by simp [ei]

theorem cont_co (i : Fin (n + 1)) : Continuous fun u : Dir (Sp n) => (u : Sp n) i := by fun_prop

theorem cont_F (f : ℝ → ℝ) (x : Sp n) : Continuous fun u : Dir (Sp n) => Fd f (x, u) := by
  have h : Continuous fun u : Dir (Sp n) => ∑ i, f (x i) * ((u : Sp n) i ^ 2 - 1 / ((n : ℝ) + 1)) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (((cont_co i).pow 2).sub continuous_const)
  exact h

/-- The mean of a quadratic form in the direction against the test function. -/
theorem avg_sq_F (f : ℝ → ℝ) (x w : Sp n) : ∫ u : Dir (Sp n), ⟪(u : Sp n), w⟫ ^ 2 * Fd f (x, u) ∂unif (Sp n) =
    2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) * ∑ i, f (x i) * (w i ^ 2 - ‖w‖ ^ 2 / ((n : ℝ) + 1)) := by
  have e : (fun u : Dir (Sp n) => ⟪(u : Sp n), w⟫ ^ 2 * Fd f (x, u)) =
      fun u : Dir (Sp n) => ∑ i, f (x i) * (⟪(u : Sp n), w⟫ ^ 2 * (⟪(u : Sp n), ei i⟫ ^ 2 - 1 / (Module.finrank ℝ (Sp n) : ℝ))) := by
    funext u
    rw [Fd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_ei, fin_Sp]; ring
  rw [e, integral_finsetSum _ fun i _ => (SphereMoments.integrable_dir (by fun_prop)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, pair_centered w (norm_ei i), inner_ei, fin_Sp, show (n : ℝ) + 1 + 2 = n + 3 by ring]; ring

theorem avg_co_sq (i : Fin (n + 1)) : ∫ u : Dir (Sp n), (u : Sp n) i ^ 2 ∂unif (Sp n) = 1 / ((n : ℝ) + 1) := by
  have := SphereMoments.second (ei i : Sp n)
  simpa only [inner_ei, norm_ei, one_pow, fin_Sp] using this

theorem avg_F (f : ℝ → ℝ) (x : Sp n) : ∫ u : Dir (Sp n), Fd f (x, u) ∂unif (Sp n) = 0 := by
  have ii : ∀ i, Integrable (fun u : Dir (Sp n) => f (x i) * ((u : Sp n) i ^ 2 - 1 / ((n : ℝ) + 1))) (unif (Sp n)) := fun i =>
    SphereMoments.integrable_dir (continuous_const.mul (((cont_co i).pow 2).sub continuous_const))
  change ∫ u : Dir (Sp n), ∑ i, f (x i) * ((u : Sp n) i ^ 2 - 1 / ((n : ℝ) + 1)) ∂unif (Sp n) = 0
  rw [integral_finsetSum _ fun i _ => ii i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, integral_sub (SphereMoments.integrable_dir (by fun_prop)) (integrable_const _), avg_co_sq]
  simp

theorem avg_co_F (f : ℝ → ℝ) (x : Sp n) (j : Fin (n + 1)) : ∫ u : Dir (Sp n), (u : Sp n) j ^ 2 * Fd f (x, u) ∂unif (Sp n) =
    2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) * (f (x j) - (∑ i, f (x i)) / ((n : ℝ) + 1)) := by
  have := avg_sq_F f x (ei j)
  simp only [inner_ei, norm_ei, one_pow] at this
  rw [this]
  congr 1
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single j]
    · simp [ei]
    · intro i _ hij; simp [ei, hij]
    · simp
  · rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring

/-- The square of the test function. -/
theorem avg_F_sq (f : ℝ → ℝ) (x : Sp n) : ∫ u : Dir (Sp n), Fd f (x, u) ^ 2 ∂unif (Sp n) =
    2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) * (∑ i, f (x i) * f (x i) - (∑ i, f (x i)) * (∑ i, f (x i)) / ((n : ℝ) + 1)) := by
  have cF := cont_F f x
  have e : (fun u : Dir (Sp n) => Fd f (x, u) ^ 2) =
      fun u : Dir (Sp n) => ∑ j, f (x j) * ((u : Sp n) j ^ 2 * Fd f (x, u)) - (∑ j, f (x j)) / ((n : ℝ) + 1) * Fd f (x, u) := by
    funext u
    have : Fd f (x, u) = ∑ j, f (x j) * (u : Sp n) j ^ 2 - (∑ j, f (x j)) / ((n : ℝ) + 1) := by
      rw [Fd, Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j, f (x j) * ((u : Sp n) j ^ 2 * Fd f (x, u)) = (∑ j, f (x j) * (u : Sp n) j ^ 2) * Fd f (x, u) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, ← sub_mul, ← this]; ring
  have ij : ∀ j, Integrable (fun u : Dir (Sp n) => f (x j) * ((u : Sp n) j ^ 2 * Fd f (x, u))) (unif (Sp n)) := fun j =>
    SphereMoments.integrable_dir (continuous_const.mul (((cont_co j).pow 2).mul cF))
  rw [e, integral_sub (integrable_finsetSum _ fun j _ => ij j) ((SphereMoments.integrable_dir cF).const_mul _), integral_const_mul,
    avg_F, mul_zero, sub_zero, integral_finsetSum _ fun j _ => ij j]
  simp only [integral_const_mul, avg_co_F]
  rw [mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The second derivative of the potential against the test function. -/
theorem avg_dot_F (f a s : ℝ → ℝ) (x : Sp n) :
    ∫ u : Dir (Sp n), (∑ i, a (x i) * (u : Sp n) i ^ 2 - (n : ℝ)⁻¹ * (∑ i, s (x i) ^ 2 - ⟪(u : Sp n), sv s x⟫ ^ 2)) * Fd f (x, u)
      ∂unif (Sp n) =
    2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) * (∑ i, f (x i) * (a (x i) + (n : ℝ)⁻¹ * s (x i) ^ 2) -
      (∑ i, f (x i)) * (∑ i, (a (x i) + (n : ℝ)⁻¹ * s (x i) ^ 2)) / ((n : ℝ) + 1)) := by
  have cF := cont_F f x
  have cw : Continuous fun u : Dir (Sp n) => ⟪(u : Sp n), sv s x⟫ := by fun_prop
  have ij : ∀ j, Integrable (fun u : Dir (Sp n) => a (x j) * ((u : Sp n) j ^ 2 * Fd f (x, u))) (unif (Sp n)) := fun j =>
    SphereMoments.integrable_dir (continuous_const.mul (((cont_co j).pow 2).mul cF))
  have i1 : Integrable (fun u : Dir (Sp n) => ∑ j, a (x j) * ((u : Sp n) j ^ 2 * Fd f (x, u))) (unif (Sp n)) :=
    integrable_finsetSum _ fun j _ => ij j
  have i2 : Integrable (fun u : Dir (Sp n) => (n : ℝ)⁻¹ * (⟪(u : Sp n), sv s x⟫ ^ 2 * Fd f (x, u))) (unif (Sp n)) :=
    SphereMoments.integrable_dir (continuous_const.mul ((cw.pow 2).mul cF))
  have i3 : Integrable (fun u : Dir (Sp n) => -((n : ℝ)⁻¹ * ∑ i, s (x i) ^ 2) * Fd f (x, u)) (unif (Sp n)) :=
    SphereMoments.integrable_dir (continuous_const.mul cF)
  have i12 : Integrable (fun u : Dir (Sp n) => ∑ j, a (x j) * ((u : Sp n) j ^ 2 * Fd f (x, u)) +
      (n : ℝ)⁻¹ * (⟪(u : Sp n), sv s x⟫ ^ 2 * Fd f (x, u))) (unif (Sp n)) := i1.add i2
  have e : (fun u : Dir (Sp n) => (∑ i, a (x i) * (u : Sp n) i ^ 2 - (n : ℝ)⁻¹ * (∑ i, s (x i) ^ 2 - ⟪(u : Sp n), sv s x⟫ ^ 2)) *
      Fd f (x, u)) = fun u : Dir (Sp n) => ∑ j, a (x j) * ((u : Sp n) j ^ 2 * Fd f (x, u)) +
        (n : ℝ)⁻¹ * (⟪(u : Sp n), sv s x⟫ ^ 2 * Fd f (x, u)) + -((n : ℝ)⁻¹ * ∑ i, s (x i) ^ 2) * Fd f (x, u) := by
    funext u
    have h2 : ∑ j, a (x j) * ((u : Sp n) j ^ 2 * Fd f (x, u)) = (∑ j, a (x j) * (u : Sp n) j ^ 2) * Fd f (x, u) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2]; ring
  rw [e, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, avg_F, mul_zero, add_zero,
    integral_finsetSum _ fun j _ => ij j, avg_sq_F]
  simp only [integral_const_mul, avg_co_F]
  have hs : ‖sv s x‖ ^ 2 = ∑ i, s (x i) ^ 2 := by rw [SamplerRun.norm_sum]; rfl
  have hv : ∀ i, sv s x i = s (x i) := fun i => rfl
  simp only [hs, hv]
  set Sf := ∑ i, f (x i) with hSf
  set S2 := ∑ i, s (x i) ^ 2 with hS2
  have t1 : ∑ j, a (x j) * (2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) * (f (x j) - Sf / ((n : ℝ) + 1))) =
      2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) * (∑ i, f (x i) * a (x i) - Sf * (∑ i, a (x i)) / ((n : ℝ) + 1)) := by
    have : Sf * (∑ i, a (x i)) / ((n : ℝ) + 1) = ∑ i, a (x i) * (Sf / ((n : ℝ) + 1)) := by rw [← Finset.sum_mul]; ring
    rw [this, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have t2 : ∑ i, f (x i) * (s (x i) ^ 2 - S2 / ((n : ℝ) + 1)) = ∑ i, f (x i) * s (x i) ^ 2 - Sf * S2 / ((n : ℝ) + 1) := by
    have : Sf * S2 / ((n : ℝ) + 1) = ∑ i, f (x i) * (S2 / ((n : ℝ) + 1)) := by rw [← Finset.sum_mul]; ring
    rw [this, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have t3 : ∑ i, f (x i) * (a (x i) + (n : ℝ)⁻¹ * s (x i) ^ 2) =
      ∑ i, f (x i) * a (x i) + (n : ℝ)⁻¹ * ∑ i, f (x i) * s (x i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have t4 : ∑ i, (a (x i) + (n : ℝ)⁻¹ * s (x i) ^ 2) = ∑ i, a (x i) + (n : ℝ)⁻¹ * S2 := by
    rw [hS2, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [t1, t2, t3, t4]; ring

/-- The mean of the second derivative over the direction. -/
theorem avg_dot (a s : ℝ → ℝ) (hn : 1 ≤ n) (x : Sp n) :
    ∫ u : Dir (Sp n), (∑ i, a (x i) * (u : Sp n) i ^ 2 - (n : ℝ)⁻¹ * (∑ i, s (x i) ^ 2 - ⟪(u : Sp n), sv s x⟫ ^ 2)) ∂unif (Sp n) =
      ∑ i, (a (x i) - s (x i) ^ 2) / ((n : ℝ) + 1) := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have n1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have cw : Continuous fun u : Dir (Sp n) => ⟪(u : Sp n), sv s x⟫ := by fun_prop
  have ij : ∀ j, Integrable (fun u : Dir (Sp n) => a (x j) * (u : Sp n) j ^ 2) (unif (Sp n)) := fun j =>
    SphereMoments.integrable_dir (continuous_const.mul ((cont_co j).pow 2))
  have i2 : Integrable (fun u : Dir (Sp n) => ⟪(u : Sp n), sv s x⟫ ^ 2) (unif (Sp n)) := SphereMoments.integrable_dir (cw.pow 2)
  have i3 : Integrable (fun u : Dir (Sp n) => ∑ i, s (x i) ^ 2 - ⟪(u : Sp n), sv s x⟫ ^ 2) (unif (Sp n)) := (integrable_const _).sub i2
  rw [integral_sub (integrable_finsetSum _ fun j _ => ij j) (i3.const_mul _), integral_const_mul,
    integral_sub (integrable_const _) i2, integral_finsetSum _ fun j _ => ij j, SphereMoments.second, fin_Sp]
  simp only [integral_const_mul, avg_co_sq, integral_const, probReal_univ, one_smul]
  have hs : ‖sv s x‖ ^ 2 = ∑ i, s (x i) ^ 2 := by rw [SamplerRun.norm_sum]; rfl
  rw [hs]
  simp only [sub_div, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div]
  field_simp; ring

/-! ### Integrals over the target -/

section target
variable (P : Po L l l1)
include P

theorem mp_coord (i : Fin (n + 1)) : MeasurePreserving (fun z : Phase (Sp n) => z.1 i) (rh L n) (pr L) := by
  have := prob_pr P
  have h2 := target_mp (n := n) P
  have hp : IsProbabilityMeasure ((volume : Measure (Sp n)).withDensity fun x => ENNReal.ofReal (exp (-LD L (lz1 L) x))) := by
    rw [← h2.map_eq]; exact (Measure.isProbabilityMeasure_map_iff h2.measurable.aemeasurable).mpr inferInstance
  have h1 : MeasurePreserving (Prod.fst : Phase (Sp n) → Sp n) (rh L n)
      ((volume : Measure (Sp n)).withDensity fun x => ENNReal.ofReal (exp (-LD L (lz1 L) x))) := measurePreserving_fst
  have h3 : MeasurePreserving (fun x : Sp n => x i)
      ((volume : Measure (Sp n)).withDensity fun x => ENNReal.ofReal (exp (-LD L (lz1 L) x))) (pr L) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← h2.map_eq, Measure.map_map (by fun_prop) h2.measurable]
    exact (measurePreserving_eval (fun _ : Fin (n + 1) => pr L) i).map_eq
  exact h3.comp h1

/-- An integral over the stationary law, through the mean over the direction and the product law of the coordinates. -/
theorem int_rh {Φ : Phase (Sp n) → ℝ} (hΦ : Integrable Φ (rh L n)) {ψ : (Fin (n + 1) → ℝ) → ℝ}
    (hψ : ∀ y : Fin (n + 1) → ℝ, ∫ u, Φ (WithLp.toLp 2 y, u) ∂unif (Sp n) = ψ y) :
    ∫ z, Φ z ∂rh L n = ∫ y, ψ y ∂(Measure.pi fun _ : Fin (n + 1) => pr L) := by
  have h2 := target_mp (n := n) P
  have m : AEStronglyMeasurable (fun x => ∫ u, Φ (x, u) ∂unif (Sp n))
      ((volume : Measure (Sp n)).withDensity fun x => ENNReal.ofReal (exp (-LD L (lz1 L) x))) :=
    Integrable.aestronglyMeasurable (Integrable.integral_prod_left hΦ)
  change ∫ z, Φ z ∂(((volume : Measure (Sp n)).withDensity fun x => ENNReal.ofReal (exp (-LD L (lz1 L) x))).prod (unif (Sp n))) = _
  rw [integral_prod _ hΦ]
  rw [← h2.map_eq] at m ⊢
  rw [integral_map h2.measurable.aemeasurable m]
  exact integral_congr_ae (.of_forall hψ)

theorem mem_one {f : ℝ → ℝ} (F : Fam L fun _ y => f y.1) : MemLp f 2 (pr L) := by
  have c : Continuous f := (F.c1 0).comp (Continuous.prodMk_left (0 : ℝ))
  exact (memLp_two_iff_integrable_sq c.aestronglyMeasurable).mpr (pr_int P (Fam.npow P F 2))

theorem mem_x {f : ℝ → ℝ} (h : MemLp f 2 (pr L)) (i : Fin (n + 1)) : MemLp (fun z : Phase (Sp n) => f (z.1 i)) 2 (rh L n) :=
  h.comp_measurePreserving (mp_coord P i)

/-- Mean of a sum of functions of single coordinates. -/
theorem pi_sum {f : ℝ → ℝ} (h : Integrable f (pr L)) :
    ∫ y, ∑ i, f (y i) ∂(Measure.pi fun _ : Fin (n + 1) => pr L) = ((n : ℝ) + 1) * ∫ x, f x ∂pr L := by
  have := prob_pr P
  have mp := fun i : Fin (n + 1) => measurePreserving_eval (fun _ : Fin (n + 1) => pr L) i
  have ii : ∀ i : Fin (n + 1), Integrable (fun y : Fin (n + 1) → ℝ => f (y i)) (Measure.pi fun _ : Fin (n + 1) => pr L) := fun i =>
    (mp i).integrable_comp_of_integrable h
  rw [integral_finsetSum _ fun i _ => ii i]
  have : ∀ i : Fin (n + 1), ∫ y : Fin (n + 1) → ℝ, f (y i) ∂(Measure.pi fun _ : Fin (n + 1) => pr L) = ∫ x, f x ∂pr L := fun i =>
    integral_comp_eval (μ := fun _ : Fin (n + 1) => pr L) (i := i) h.aestronglyMeasurable
  simp [this]

/-- Mean of a product of sums, one of them centered. -/
theorem pi_prod {f g : ℝ → ℝ} (hf : MemLp f 2 (pr L)) (hg : MemLp g 2 (pr L)) (h0 : ∫ x, f x ∂pr L = 0) :
    ∫ y, (∑ i, f (y i)) * (∑ i, g (y i)) ∂(Measure.pi fun _ : Fin (n + 1) => pr L) = ((n : ℝ) + 1) * ∫ x, f x * g x ∂pr L := by
  have := prob_pr P
  rw [orth_pi (G := fun _ => f) (F := fun _ => g) (fun _ => hf) (fun _ => hg) fun _ => h0]
  simp

/-- The combination that comes from the centered fourth moments. -/
theorem pi_comb {f g : ℝ → ℝ} (mf : MemLp f 2 (pr L)) (mg : MemLp g 2 (pr L)) (z0 : ∫ x, f x ∂pr L = 0) (κ : ℝ) :
    ∫ y, κ * (∑ i, f (y i) * g (y i) - (∑ i, f (y i)) * (∑ i, g (y i)) / ((n : ℝ) + 1)) ∂(Measure.pi fun _ : Fin (n + 1) => pr L) =
      κ * (n * ∫ x, f x * g x ∂pr L) := by
  have := prob_pr P
  have ifg : Integrable (fun x => f x * g x) (pr L) := mf.integrable_mul mg
  have emp := fun i : Fin (n + 1) => measurePreserving_eval (fun _ : Fin (n + 1) => pr L) i
  have is : Integrable (fun y : Fin (n + 1) → ℝ => ∑ i, f (y i) * g (y i)) (Measure.pi fun _ : Fin (n + 1) => pr L) :=
    integrable_finsetSum _ fun i _ => (emp i).integrable_comp_of_integrable ifg
  have ip : Integrable (fun y : Fin (n + 1) → ℝ => (∑ i, f (y i)) * ∑ i, g (y i)) (Measure.pi fun _ : Fin (n + 1) => pr L) :=
    (memLp_finsetSum _ fun i _ => mf.comp_measurePreserving (emp i)).integrable_mul
      (memLp_finsetSum _ fun i _ => mg.comp_measurePreserving (emp i))
  rw [integral_const_mul, integral_sub is (ip.div_const _), integral_div, pi_sum P (f := fun x => f x * g x) ifg, pi_prod P mf mg z0]
  field_simp; ring

end target

/-- The moments of one coordinate in the bound. -/
noncomputable def Jm (L l1 : ℝ → ℝ) : ℝ := ∫ x, l1 x ∂pr L
noncomputable def Am (L l1 : ℝ → ℝ) : ℝ := ∫ x, (l1 x - Jm L l1) ^ 2 ∂pr L
noncomputable def Bm (L l l1 : ℝ → ℝ) : ℝ := ∫ x, (l1 x - Jm L l1) * l x ^ 2 ∂pr L
noncomputable def Vm (L : ℝ → ℝ) : ℝ := ∫ x, (L x - ∫ y, L y ∂pr L) ^ 2 ∂pr L

section main
variable (P : Po L l l1)
include P

theorem mems : MemLp L 2 (pr L) ∧ MemLp l 2 (pr L) ∧ MemLp l1 2 (pr L) ∧ MemLp (fun x => l x ^ 2) 2 (pr L) := by
  obtain ⟨F0, F1, F2⟩ := fam_pot P
  exact ⟨mem_one P F0, mem_one P F1, mem_one P F2, mem_one P (Fam.npow P F1 2)⟩

theorem ctr_eq (z : Phase (Sp n)) : ctr (LD L (lz1 L)) z = ∑ i, (L (z.1 i) - ∫ y, L y ∂pr L) := by
  have := prob_pr P
  have hr := prob_rh (n := n) P
  obtain ⟨m0, -, -, -⟩ := mems P
  have i0 : Integrable L (pr L) := m0.integrable (by norm_num)
  have e : ∫ z : Phase (Sp n), LD L (lz1 L) z.1 ∂rh L n = ∑ _i : Fin (n + 1), ((∫ y, L y ∂pr L) + lz1 L) := by
    unfold LD
    have ii : ∀ i : Fin (n + 1), Integrable (fun z : Phase (Sp n) => L (z.1 i) + lz1 L) (rh L n) := fun i =>
      ((mem_x P m0 i).integrable (by norm_num)).add (integrable_const _)
    rw [integral_finsetSum _ fun i _ => ii i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_add ((mem_x P m0 i).integrable (by norm_num)) (integrable_const _), integral_const, probReal_univ, one_smul]
    congr 1
    rw [← (mp_coord (n := n) P i).map_eq, integral_map (mp_coord P i).measurable.aemeasurable]
    rw [(mp_coord P i).map_eq]; exact m0.aestronglyMeasurable
  rw [ctr, e, LD, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem mem_ctr : MemLp (ctr (LD L (lz1 L)) : Phase (Sp n) → ℝ) 2 (rh L n) := by
  have hr := prob_rh (n := n) P
  have e : (ctr (LD L (lz1 L)) : Phase (Sp n) → ℝ) = fun z => ∑ i, (L (z.1 i) - ∫ y, L y ∂pr L) := funext (ctr_eq P)
  rw [e]
  exact memLp_finsetSum _ fun i _ => (mem_x P (mems P).1 i).sub (memLp_const _)

theorem abs_co_le (u : Dir (Sp n)) (i : Fin (n + 1)) : |(u : Sp n) i| ≤ 1 := by
  have := abs_real_inner_le_norm (u : Sp n) (ei i)
  rwa [inner_ei, norm_ei, norm_dir, mul_one] at this

theorem mem_F {f : ℝ → ℝ} (cf : Continuous f) (hf : MemLp f 2 (pr L)) : MemLp (Fd f : Phase (Sp n) → ℝ) 2 (rh L n) := by
  unfold Fd
  refine memLp_finsetSum _ fun i _ => ?_
  refine (mem_x P hf i).mono (by fun_prop) (.of_forall fun z => ?_)
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  have h1 := abs_co_le P z.2 i
  have h2 : (z.2 : Sp n) i ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
  have h3 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have h4 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg ((z.2 : Sp n) i)]

/-- The second derivative as a function of the phase. -/
theorem mem_dot : MemLp (dot (FlowOmega.fld (LD L (lz1 L))) (LD L (lz1 L)) 2 : Phase (Sp n) → ℝ) 2 (rh L n) := by
  obtain ⟨-, m1, m2, m4⟩ := mems P
  have cl := P.cl
  have cl1 := P.cl1
  have csv : Continuous fun z : Phase (Sp n) => sv l z.1 := by unfold sv; fun_prop
  have e : (dot (FlowOmega.fld (LD L (lz1 L))) (LD L (lz1 L)) 2 : Phase (Sp n) → ℝ) = fun z =>
      ∑ i, l1 (z.1 i) * (z.2 : Sp n) i ^ 2 - (n : ℝ)⁻¹ * (∑ i, l (z.1 i) ^ 2 - ⟪(z.2 : Sp n), sv l z.1⟫ ^ 2) := funext (second_dot P _)
  rw [e]
  have s2 : MemLp (fun z : Phase (Sp n) => ∑ i, l (z.1 i) ^ 2) 2 (rh L n) := memLp_finsetSum _ fun i _ => mem_x P m4 i
  refine (memLp_finsetSum _ fun i _ => ?_).sub ((s2.sub ?_).const_mul _)
  · refine (mem_x P m2 i).mono (by fun_prop) (.of_forall fun z => ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_co_le P z.2 i)
  · refine s2.mono (by fun_prop) (.of_forall fun z => ?_)
    have h := abs_real_inner_le_norm (z.2 : Sp n) (sv l z.1)
    rw [norm_dir, one_mul] at h
    have hs : ‖sv l z.1‖ ^ 2 = ∑ i, l (z.1 i) ^ 2 := by rw [SamplerRun.norm_sum]; rfl
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, ← hs, abs_of_nonneg (sq_nonneg ‖sv l z.1‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- `E (dL/dt)² = E L₁''`. -/
theorem int_first : ∫ z, dot (FlowOmega.fld (LD L (lz1 L))) (LD L (lz1 L)) 1 z ^ 2 ∂rh L n = Jm L l1 := by
  obtain ⟨-, m1, m2, m4⟩ := mems P
  have cl := P.cl
  have csv : Continuous fun z : Phase (Sp n) => sv l z.1 := by unfold sv; fun_prop
  have hr := prob_rh (n := n) P
  simp only [first_dot P]
  have i : Integrable (fun z : Phase (Sp n) => ⟪(z.2 : Sp n), sv l z.1⟫ ^ 2) (rh L n) := by
    have s2 : Integrable (fun z : Phase (Sp n) => ∑ i, l (z.1 i) ^ 2) (rh L n) :=
      integrable_finsetSum _ fun i _ => (mem_x P m4 i).integrable (by norm_num)
    refine s2.mono' (by fun_prop) (.of_forall fun z => ?_)
    have h := abs_real_inner_le_norm (z.2 : Sp n) (sv l z.1)
    rw [norm_dir, one_mul] at h
    have hs : ‖sv l z.1‖ ^ 2 = ∑ i, l (z.1 i) ^ 2 := by rw [SamplerRun.norm_sum]; rfl
    rw [Real.norm_eq_abs, abs_pow, ← hs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [int_rh P i (ψ := fun y => ∑ i, l (y i) ^ 2 / ((n : ℝ) + 1)) fun y => ?_]
  · rw [pi_sum P (f := fun x => l x ^ 2 / ((n : ℝ) + 1)) ((m4.integrable (by norm_num)).div_const _), integral_div, (mean_l P).2, Jm]
    field_simp
  · have := SphereMoments.second (sv l (WithLp.toLp 2 y) : Sp n)
    rw [this, fin_Sp, SamplerRun.norm_sum, Finset.sum_div]; rfl

/-- `Var L = D Var L₁`. -/
theorem int_ctr : ∫ z, ctr (LD L (lz1 L)) z ^ 2 ∂rh L n = ((n : ℝ) + 1) * Vm L := by
  have := prob_pr P
  obtain ⟨m0, -, -, -⟩ := mems P
  have mm := m0.sub (memLp_const (∫ y, L y ∂pr L))
  have z0 : ∫ x, (L x - ∫ y, L y ∂pr L) ∂pr L = 0 := by
    rw [integral_sub (m0.integrable (by norm_num)) (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  rw [int_rh P (mem_ctr P).integrable_sq (ψ := fun y => (∑ i, (L (y i) - ∫ y, L y ∂pr L)) * ∑ i, (L (y i) - ∫ y, L y ∂pr L)) fun y => ?_]
  · rw [pi_prod P (f := fun x => L x - ∫ y, L y ∂pr L) (g := fun x => L x - ∫ y, L y ∂pr L) mm mm z0, Vm]
    congr 1; exact integral_congr_ae (.of_forall fun x => (sq _).symm)
  · simp only [ctr_eq P, integral_const, probReal_univ, one_smul]; exact sq _

/-- `E[(d²L/dt²) (L - E L)] = -E (dL/dt)²`. -/
theorem int_dot_ctr (hn : 1 ≤ n) :
    ∫ z, dot (FlowOmega.fld (LD L (lz1 L))) (LD L (lz1 L)) 2 z * ctr (LD L (lz1 L)) z ∂rh L n = -Jm L l1 := by
  have := prob_pr P
  obtain ⟨m0, m1, m2, m4⟩ := mems P
  have n1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have mm := m0.sub (memLp_const (∫ y, L y ∂pr L))
  have mg : MemLp (fun x => (l1 x - l x ^ 2) / ((n : ℝ) + 1)) 2 (pr L) := by
    have := (m2.sub m4).mul_const (((n : ℝ) + 1)⁻¹)
    simpa [div_eq_mul_inv] using this
  have i2 := m2.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have i4 := m4.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have z0 : ∫ x, (l1 x - l x ^ 2) / ((n : ℝ) + 1) ∂pr L = 0 := by
    rw [integral_div, integral_sub i2 i4, (mean_l P).2, sub_self, zero_div]
  have hi : Integrable (fun z => dot (FlowOmega.fld (LD L (lz1 L))) (LD L (lz1 L)) 2 z * ctr (LD L (lz1 L)) z) (rh L n) :=
    (mem_dot P).integrable_mul (mem_ctr P)
  rw [int_rh P hi (ψ := fun y => (∑ i, (l1 (y i) - l (y i) ^ 2) / ((n : ℝ) + 1)) * ∑ i, (L (y i) - ∫ y, L y ∂pr L)) fun y => ?_]
  · rw [pi_prod P (f := fun x => (l1 x - l x ^ 2) / ((n : ℝ) + 1)) (g := fun x => L x - ∫ y, L y ∂pr L) mg mm z0]
    have e : ∀ x, (l1 x - l x ^ 2) / ((n : ℝ) + 1) * (L x - ∫ y, L y ∂pr L) =
        ((n : ℝ) + 1)⁻¹ * ((l1 x - l x ^ 2) * L x) - (∫ y, L y ∂pr L) * ((l1 x - l x ^ 2) / ((n : ℝ) + 1)) := fun x => by ring
    have im : Integrable (fun x => (l1 x - l x ^ 2) * L x) (pr L) := (m2.sub m4).integrable_mul m0
    simp only [e]
    rw [integral_sub (im.const_mul _) ((mg.integrable (by norm_num)).const_mul _), integral_const_mul, integral_const_mul, z0, cov_gen P, Jm]
    field_simp; ring
  · simp only [second_dot P, ctr_eq P]
    rw [integral_mul_const, avg_dot l1 l hn]

theorem mean_f : ∫ x, (l1 x - Jm L l1) ∂pr L = 0 := by
  have := prob_pr P
  rw [integral_sub ((mems P).2.2.1.integrable (by norm_num)) (integrable_const _), integral_const, probReal_univ, one_smul, Jm, sub_self]

theorem mem_f : MemLp (fun x => l1 x - Jm L l1) 2 (pr L) := by
  have := prob_pr P
  exact (mems P).2.2.1.sub (memLp_const _)

theorem mean_fg (a : ℝ) : ∫ x, (l1 x - Jm L l1) * (l1 x + a * l x ^ 2) ∂pr L = Am L l1 + a * Bm L l l1 := by
  have mf := mem_f P
  have := prob_pr P
  have h : ∀ x, (l1 x - Jm L l1) * (l1 x + a * l x ^ 2) =
      (l1 x - Jm L l1) ^ 2 + Jm L l1 * (l1 x - Jm L l1) + a * ((l1 x - Jm L l1) * l x ^ 2) := fun x => by ring
  have i1 : Integrable (fun x => (l1 x - Jm L l1) ^ 2) (pr L) := mf.integrable_sq
  have i2 : Integrable (fun x => Jm L l1 * (l1 x - Jm L l1)) (pr L) := (mf.integrable (by norm_num)).const_mul _
  have i3 : Integrable (fun x => a * ((l1 x - Jm L l1) * l x ^ 2)) (pr L) := (mf.integrable_mul (mems P).2.2.2).const_mul _
  have i12 : Integrable (fun x => (l1 x - Jm L l1) ^ 2 + Jm L l1 * (l1 x - Jm L l1)) (pr L) := i1.add i2
  simp only [h]
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, mean_f P, mul_zero, add_zero, Am, Bm]

/-- The second derivative against the test function. -/
theorem int_dot_F (hn : 1 ≤ n) :
    ∫ z, dot (FlowOmega.fld (LD L (lz1 L))) (LD L (lz1 L)) 2 z * Fd (fun x => l1 x - Jm L l1) z ∂rh L n =
      2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) * (n * Am L l1 + Bm L l l1) := by
  have := prob_pr P
  have cl1 := P.cl1
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have mf := mem_f P
  have mg : MemLp (fun x => l1 x + (n : ℝ)⁻¹ * l x ^ 2) 2 (pr L) := (mems P).2.2.1.add ((mems P).2.2.2.const_mul _)
  have hi : Integrable (fun z => dot (FlowOmega.fld (LD L (lz1 L))) (LD L (lz1 L)) 2 z * Fd (fun x => l1 x - Jm L l1) z) (rh L n) :=
    (mem_dot P).integrable_mul (mem_F P (by fun_prop) mf)
  have key : ∀ y : Fin (n + 1) → ℝ, ∫ u, dot (FlowOmega.fld (LD L (lz1 L))) (LD L (lz1 L)) 2 (WithLp.toLp 2 y, u) *
      Fd (fun x => l1 x - Jm L l1) (WithLp.toLp 2 y, u) ∂unif (Sp n) =
      2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) * (∑ i, (l1 (y i) - Jm L l1) * (l1 (y i) + (n : ℝ)⁻¹ * l (y i) ^ 2) -
        (∑ i, (l1 (y i) - Jm L l1)) * (∑ i, (l1 (y i) + (n : ℝ)⁻¹ * l (y i) ^ 2)) / ((n : ℝ) + 1)) := by
    intro y
    simp only [second_dot P]
    exact avg_dot_F (fun x => l1 x - Jm L l1) l1 l (WithLp.toLp 2 y)
  rw [int_rh P hi key, pi_comb P (f := fun x => l1 x - Jm L l1) (g := fun x => l1 x + (n : ℝ)⁻¹ * l x ^ 2) mf mg (mean_f P), mean_fg P]
  field_simp

/-- The square of the test function. -/
theorem int_F : ∫ z, Fd (fun x => l1 x - Jm L l1) z ^ 2 ∂rh L n =
    2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) * (n * Am L l1) := by
  have := prob_pr P
  have cl1 := P.cl1
  have mf := mem_f P
  have key : ∀ y : Fin (n + 1) → ℝ, ∫ u, Fd (fun x => l1 x - Jm L l1) (WithLp.toLp 2 y, u) ^ 2 ∂unif (Sp n) =
      2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) * (∑ i, (l1 (y i) - Jm L l1) * (l1 (y i) - Jm L l1) -
        (∑ i, (l1 (y i) - Jm L l1)) * (∑ i, (l1 (y i) - Jm L l1)) / ((n : ℝ) + 1)) :=
    fun y => avg_F_sq (fun x => l1 x - Jm L l1) (WithLp.toLp 2 y)
  rw [int_rh P (mem_F P (by fun_prop) mf).integrable_sq key, pi_comb P (f := fun x => l1 x - Jm L l1) (g := fun x => l1 x - Jm L l1) mf mf (mean_f P)]
  have e : ∫ x, (l1 x - Jm L l1) * (l1 x - Jm L l1) ∂pr L = Am L l1 := integral_congr_ae (.of_forall fun x => (sq _).symm)
  rw [e]

/-- The test function is orthogonal to functions of the position. -/
theorem int_ctr_F : ∫ z, ctr (LD L (lz1 L)) z * Fd (fun x => l1 x - Jm L l1) z ∂rh L n = 0 := by
  have := prob_pr P
  obtain ⟨m0, m1, m2, m4⟩ := mems P
  have cl1 := P.cl1
  have mf : MemLp (fun x => l1 x - Jm L l1) 2 (pr L) := m2.sub (memLp_const _)
  have hi : Integrable (fun z => ctr (LD L (lz1 L)) z * Fd (fun x => l1 x - Jm L l1) z) (rh L n) :=
    (mem_ctr P).integrable_mul (mem_F P (by fun_prop) mf)
  rw [int_rh P hi (ψ := fun _ => 0) fun y => ?_]
  · simp
  · simp only [ctr_eq P]
    rw [integral_const_mul, avg_F, mul_zero]

/-- Lower bound of the second moment of the second derivative, by Bessel's inequality. -/
theorem second_moment (hn : 1 ≤ n) (hV : 0 < Vm L) (hA : 0 < Am L l1) :
    Jm L l1 ^ 2 / (((n : ℝ) + 1) * Vm L) +
      2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) * (n * Am L l1 + Bm L l l1) ^ 2 / (n * Am L l1) ≤
    ∫ z, dot (FlowOmega.fld (LD L (lz1 L))) (LD L (lz1 L)) 2 z ^ 2 ∂rh L n := by
  have := prob_pr P
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨m0, m1, m2, m4⟩ := mems P
  have cl1 := P.cl1
  have mf : MemLp (fun x => l1 x - Jm L l1) 2 (pr L) := m2.sub (memLp_const _)
  have M := mem_dot (n := n) P
  have C := mem_ctr (n := n) P
  have G := mem_F (n := n) P (by fun_prop : Continuous fun x => l1 x - Jm L l1) mf
  have v1 := int_ctr (n := n) P
  have v2 := int_dot_ctr P hn
  have v3 := int_dot_F P hn
  have v4 := int_F (n := n) P
  have v5 := int_ctr_F (n := n) P
  set M' : Phase (Sp n) → ℝ := dot (FlowOmega.fld (LD L (lz1 L))) (LD L (lz1 L)) 2
  set C' : Phase (Sp n) → ℝ := ctr (LD L (lz1 L))
  set G' : Phase (Sp n) → ℝ := Fd fun x => l1 x - Jm L l1
  set κ : ℝ := 2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) with hκ
  have κ0 : 0 < κ := by rw [hκ]; positivity
  set α : ℝ := Jm L l1 / (((n : ℝ) + 1) * Vm L) with hα
  set β : ℝ := (n * Am L l1 + Bm L l l1) / (n * Am L l1) with hβ
  have h0 : 0 ≤ ∫ z, (M' z + α * C' z - β * G' z) ^ 2 ∂rh L n := integral_nonneg fun z => sq_nonneg _
  have e : ∀ z, (M' z + α * C' z - β * G' z) ^ 2 = M' z ^ 2 + (α ^ 2 * C' z ^ 2 + (β ^ 2 * G' z ^ 2 + (2 * α * (M' z * C' z) +
      (-(2 * β) * (M' z * G' z) + -(2 * α * β) * (C' z * G' z))))) := fun z => by ring
  have j1 : Integrable (fun z => M' z ^ 2) (rh L n) := M.integrable_sq
  have j2 : Integrable (fun z => α ^ 2 * C' z ^ 2) (rh L n) := C.integrable_sq.const_mul _
  have j3 : Integrable (fun z => β ^ 2 * G' z ^ 2) (rh L n) := G.integrable_sq.const_mul _
  have j4 : Integrable (fun z => 2 * α * (M' z * C' z)) (rh L n) := (M.integrable_mul C).const_mul _
  have j5 : Integrable (fun z => -(2 * β) * (M' z * G' z)) (rh L n) := (M.integrable_mul G).const_mul _
  have j6 : Integrable (fun z => -(2 * α * β) * (C' z * G' z)) (rh L n) := (C.integrable_mul G).const_mul _
  have k5 : Integrable (fun z => -(2 * β) * (M' z * G' z) + -(2 * α * β) * (C' z * G' z)) (rh L n) := j5.add j6
  have k4 : Integrable (fun z => 2 * α * (M' z * C' z) + (-(2 * β) * (M' z * G' z) + -(2 * α * β) * (C' z * G' z))) (rh L n) := j4.add k5
  have k3 : Integrable (fun z => β ^ 2 * G' z ^ 2 + (2 * α * (M' z * C' z) + (-(2 * β) * (M' z * G' z) +
      -(2 * α * β) * (C' z * G' z)))) (rh L n) := j3.add k4
  have k2 : Integrable (fun z => α ^ 2 * C' z ^ 2 + (β ^ 2 * G' z ^ 2 + (2 * α * (M' z * C' z) + (-(2 * β) * (M' z * G' z) +
      -(2 * α * β) * (C' z * G' z))))) (rh L n) := j2.add k3
  simp only [e] at h0
  rw [integral_add j1 k2, integral_add j2 k3, integral_add j3 k4, integral_add j4 k5, integral_add j5 j6, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, v1, v2, v3, v4, v5] at h0
  have a1 : α * (((n : ℝ) + 1) * Vm L) = Jm L l1 := by rw [hα]; field_simp
  have b1 : β * (n * Am L l1) = n * Am L l1 + Bm L l l1 := by rw [hβ]; field_simp
  have t1 : Jm L l1 ^ 2 / (((n : ℝ) + 1) * Vm L) = α * Jm L l1 := by rw [hα]; ring
  have t2 : κ * (n * Am L l1 + Bm L l l1) ^ 2 / (n * Am L l1) = κ * (β * (n * Am L l1 + Bm L l l1)) := by rw [hβ]; ring
  rw [t1, t2]
  have s1 : α ^ 2 * (((n : ℝ) + 1) * Vm L) = α * Jm L l1 := by rw [← a1]; ring
  have s2 : β ^ 2 * (κ * (n * Am L l1)) = κ * (β * (n * Am L l1 + Bm L l l1)) := by rw [← b1]; ring
  rw [s1, s2] at h0
  linarith

/-- **The anharmonicity ratio of a product target in dimension `D = n + 1`** is at least
`2 V ((D-1) A + B)² / ((D+2) (D-1) A J²)` with `V = Var L₁`, `A = Var L₁''`, `B = Cov(L₁'', L₁'²)` and `J = E L₁''`. -/
theorem product_ratio (hn : 1 ≤ n) (hV : 0 < Vm L) (hA : 0 < Am L l1) (hJ : 0 < Jm L l1) :
    2 * Vm L * (n * Am L l1 + Bm L l l1) ^ 2 / (((n : ℝ) + 3) * (n * Am L l1) * Jm L l1 ^ 2) ≤
      om4 (LD (n := n) L (lz1 L)) / om2 (LD (n := n) L (lz1 L)) ^ 2 - 1 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := second_moment P hn hV hA
  have hv : Var[fun z : Phase (Sp n) => LD L (lz1 L) z.1; rho (LD L (lz1 L))] = ((n : ℝ) + 1) * Vm L := by
    rw [FlowOmega.var_eq (cLD P _)]; exact int_ctr P
  rw [om4, om2, hv]
  change _ ≤ (∫ z, dot (FlowOmega.fld (LD L (lz1 L))) (LD L (lz1 L)) 2 z ^ 2 ∂rh L n) / _ /
    ((∫ z, dot (FlowOmega.fld (LD L (lz1 L))) (LD L (lz1 L)) 1 z ^ 2 ∂rh L n) / _) ^ 2 - 1
  rw [int_first P]
  set I := ∫ z, dot (FlowOmega.fld (LD (n := n) L (lz1 L))) (LD L (lz1 L)) 2 z ^ 2 ∂rh L n
  have e : I / (((n : ℝ) + 1) * Vm L) / (Jm L l1 / (((n : ℝ) + 1) * Vm L)) ^ 2 = I * (((n : ℝ) + 1) * Vm L) / Jm L l1 ^ 2 := by
    field_simp
  rw [e]
  have h2 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((n : ℝ) + 1) * Vm L / Jm L l1 ^ 2)
  have e2 : (Jm L l1 ^ 2 / (((n : ℝ) + 1) * Vm L) +
      2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) * (n * Am L l1 + Bm L l l1) ^ 2 / (n * Am L l1)) * (((n : ℝ) + 1) * Vm L / Jm L l1 ^ 2) =
      1 + 2 * Vm L * (n * Am L l1 + Bm L l l1) ^ 2 / (((n : ℝ) + 3) * (n * Am L l1) * Jm L l1 ^ 2) := by
    field_simp
  rw [e2] at h2
  have e3 : I * (((n : ℝ) + 1) * Vm L / Jm L l1 ^ 2) = I * (((n : ℝ) + 1) * Vm L) / Jm L l1 ^ 2 := by ring
  rw [e3] at h2
  linarith

/-- A continuous function that vanishes almost everywhere under the law of one coordinate vanishes. -/
theorem zero_of_ae {f : ℝ → ℝ} (cf : Continuous f) (h : f =ᵐ[pr L] 0) : ∀ x, f x = 0 := by
  have ac : (volume : Measure ℝ) ≪ pr L := absolutelyContinuous_tilted (int_L P)
  exact fun x => congrFun ((cf.ae_eq_iff_eq volume continuous_const).mp (ac.ae_eq h)) x

/-- The three moments are positive unless `L₁''` is constant. -/
theorem moments_pos (hl : ∃ x y, l1 x ≠ l1 y) : 0 < Vm L ∧ 0 < Am L l1 ∧ 0 < Jm L l1 := by
  have := prob_pr P
  obtain ⟨m0, m1, m2, m4⟩ := mems P
  obtain ⟨x, y, hxy⟩ := hl
  have cL := P.cL
  have cl := P.cl
  have cl1 := P.cl1
  have zero : ∀ f : ℝ → ℝ, Continuous f → MemLp f 2 (pr L) → ∫ x, f x ^ 2 ∂pr L ≤ 0 → ∀ x, f x = 0 := by
    intro f cf mf h
    refine zero_of_ae P cf ?_
    have h0 : ∫ x, f x ^ 2 ∂pr L = 0 := le_antisymm h (integral_nonneg fun x => sq_nonneg _)
    rw [integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) mf.integrable_sq] at h0
    filter_upwards [h0] with x hx
    exact pow_eq_zero_iff two_ne_zero |>.mp hx
  have l0 : (∀ x, l x = 0) → False := by
    intro h
    have : ∀ x, l1 x = 0 := fun x => by
      have e : l = fun _ => 0 := funext h
      have d := P.d1 x
      rw [e] at d
      exact d.unique (hasDerivAt_const x 0)
    exact hxy (by rw [this, this])
  refine ⟨?_, ?_, ?_⟩
  · by_contra hV
    have h := zero _ (cL.sub continuous_const) (m0.sub (memLp_const _)) (not_lt.mp hV)
    refine l0 fun x => ?_
    have e : L = fun _ => ∫ y, L y ∂pr L := funext fun x => by have := h x; simp only [Pi.sub_apply] at this; linarith
    have d := P.d0 x
    rw [e] at d
    exact d.unique (hasDerivAt_const x _)
  · by_contra hA
    have h := zero _ (cl1.sub continuous_const) (m2.sub (memLp_const _)) (not_lt.mp hA)
    have h1 := h x
    have h2 := h y
    simp only [Pi.sub_apply] at h1 h2
    exact hxy (by linarith)
  · by_contra hJ
    have : ∫ x, l x ^ 2 ∂pr L ≤ 0 := by rw [(mean_l P).2]; exact not_lt.mp hJ
    exact l0 (zero l cl m1 this)

/-- **Section 2.4**: on a product target whose `L₁''` is not constant the anharmonicity ratio stays bounded away from zero as `D → ∞`.
Every number below `2 Var(L₁) Var(L₁'')/(E L₁'')²` is a lower bound for large `D`. -/
theorem bounded_away (hl : ∃ x y, l1 x ≠ l1 y) : 0 < 2 * Vm L * Am L l1 / Jm L l1 ^ 2 ∧
    ∀ r < 2 * Vm L * Am L l1 / Jm L l1 ^ 2, ∀ᶠ n : ℕ in atTop,
      r < om4 (LD (n := n) L (lz1 L)) / om2 (LD (n := n) L (lz1 L)) ^ 2 - 1 := by
  obtain ⟨hV, hA, hJ⟩ := moments_pos P hl
  refine ⟨by positivity, fun r hr => ?_⟩
  have t0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have t1 : Tendsto (fun n : ℕ => 2 * Vm L * (Am L l1 + Bm L l l1 * (1 / (n : ℝ))) ^ 2 /
      ((1 + 3 * (1 / (n : ℝ))) * Am L l1 * Jm L l1 ^ 2)) atTop
      (𝓝 (2 * Vm L * (Am L l1 + Bm L l l1 * 0) ^ 2 / ((1 + 3 * 0) * Am L l1 * Jm L l1 ^ 2))) := by
    refine Tendsto.div (((tendsto_const_nhds.add (t0.const_mul _)).pow 2).const_mul _)
      (((tendsto_const_nhds.add (t0.const_mul _)).mul_const _).mul_const _) ?_
    have : (1 + 3 * (0 : ℝ)) * Am L l1 * Jm L l1 ^ 2 = Am L l1 * Jm L l1 ^ 2 := by ring
    rw [this]; positivity
  have e : 2 * Vm L * (Am L l1 + Bm L l l1 * 0) ^ 2 / ((1 + 3 * 0) * Am L l1 * Jm L l1 ^ 2) = 2 * Vm L * Am L l1 / Jm L l1 ^ 2 := by
    rw [mul_zero, add_zero, mul_zero, add_zero, one_mul]; field_simp
  rw [e] at t1
  filter_upwards [t1.eventually_const_lt hr, eventually_ge_atTop 1] with n h1 hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine h1.trans_le ((le_of_eq ?_).trans (product_ratio P hn hV hA hJ))
  field_simp

end main

/-- The product quartic `L₁ = x²/2 + x⁴/4`. -/
theorem quartic : ∃ r > 0, ∀ᶠ n : ℕ in atTop,
    r < om4 (LD (n := n) (fun x => x ^ 2 / 2 + x ^ 4 / 4) (lz1 fun x => x ^ 2 / 2 + x ^ 4 / 4)) /
      om2 (LD (n := n) (fun x => x ^ 2 / 2 + x ^ 4 / 4) (lz1 fun x => x ^ 2 / 2 + x ^ 4 / 4)) ^ 2 - 1 := by
  obtain ⟨h0, h⟩ := bounded_away MeanGauss.quartic_po ⟨0, 1, by norm_num⟩
  exact ⟨_, half_pos h0, h _ (half_lt_self h0)⟩

end RTS.TextCleanProduct
