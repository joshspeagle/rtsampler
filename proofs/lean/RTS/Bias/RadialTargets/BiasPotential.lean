import RTS.Bias.RadialTargets.ErgodicityRadial

/-!
# The potential of the leading bias (paper: `prop:gc-source`, `prop:gc-regularity`)

* `src_growth`, `src_cont`, `src_mean`: the source `E_u [φ(z_S) - φ(z_0)]` grows at most quadratically, is continuous and has the mean zero.
* `feller`: the chain with exact trajectories maps continuous functions of bounded growth to continuous functions.
* `potential`: for a continuous source `q` of mean zero the equation `a - P a = q` has a continuous solution `a = ∑ Pⁿ q` of mean zero.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.BiasPot

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity ShadowWord ShadowMain BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain BiasTame BiasSource BiasErgodic

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- A quadratic function is bounded by every exponential weight. -/
theorem quad_wt {lam : ℝ} (l0 : 0 < lam) : ∃ A : ℝ, 0 < A ∧ ∀ x : E, (1 + ‖x‖) ^ 2 ≤ A * wt lam x := by
  refine ⟨2 * (1 + 2 / lam ^ 2), by positivity, fun x => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ‖x‖ := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact norm_nonneg x
  have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ lam * r by positivity)
  have h2 : (lam * r) ^ 2 / 2 ≤ exp (lam * r) := by nlinarith [mul_nonneg l0.le r0]
  have h3 : 1 ≤ exp (lam * r) := one_le_exp (by positivity)
  have h4 : r ^ 2 ≤ 2 / lam ^ 2 * exp (lam * r) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
  unfold wt
  rw [← hr]
  nlinarith [sq_nonneg (r - 1)]

/-- The modifier grows at most quadratically. -/
theorem phi_quad (h : Tame L m b M Γ γ) (l : List Sub) : ∃ A, 0 ≤ A ∧ ∀ z : Phase E, |ph L l z| ≤ A * (1 + ‖z.1‖) ^ 2 := by
  have M0 := h.M0
  have s0 := norm_nonneg (scr L 0)
  refine ⟨|alpha l| * M + |beta l| * ((cod E : ℝ)⁻¹ * (‖scr L 0‖ + M) ^ 2), by positivity, fun z => ?_⟩
  obtain ⟨x, u⟩ := z
  have nx := norm_nonneg x
  have q1 : |⟪(u : E), Hess L x u⟫| ≤ M := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_dir, one_mul]
    have := (Hess L x).le_opNorm (u : E)
    rw [norm_dir, mul_one] at this
    exact this.trans (h.hess x)
  have q2 : 0 ≤ KdkGeneral.perp (u : E) (scr L x) ∧ KdkGeneral.perp (u : E) (scr L x) ≤ ‖scr L x‖ ^ 2 := by
    rw [perp_eq]
    have := abs_real_inner_le_norm (scr L x) (u : E)
    rw [norm_dir, mul_one] at this
    have := sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
    exact ⟨by linarith, by linarith [sq_nonneg ⟪scr L x, (u : E)⟫]⟩
  have q3 : ‖scr L x‖ ^ 2 ≤ (‖scr L 0‖ + M) ^ 2 * (1 + ‖x‖) ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((h.growth x).trans ?_) 2
    nlinarith [mul_nonneg s0 nx]
  have e1 : 1 ≤ (1 + ‖x‖) ^ 2 := by nlinarith
  have ci : 0 ≤ (cod E : ℝ)⁻¹ := by positivity
  change |alpha l * ⟪(u : E), Hess L x u⟫ + beta l * ((cod E : ℝ)⁻¹ * KdkGeneral.perp (u : E) (scr L x))| ≤ _ * (1 + ‖x‖) ^ 2
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ci, abs_of_nonneg q2.1, add_mul]
  refine add_le_add ?_ ?_
  · calc |alpha l| * |⟪(u : E), Hess L x u⟫| ≤ |alpha l| * M * 1 := by rw [mul_one]; exact mul_le_mul_of_nonneg_left q1 (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left e1 (by positivity)
  · have := q2.2.trans q3
    calc |beta l| * ((cod E : ℝ)⁻¹ * KdkGeneral.perp (u : E) (scr L x)) ≤ |beta l| * ((cod E : ℝ)⁻¹ * ((‖scr L 0‖ + M) ^ 2 * (1 + ‖x‖) ^ 2)) := by
          gcongr
      _ = _ := by ring

theorem cont_fl (h : Tame L m b M Γ γ) (S : ℝ) : Continuous (fl L S) := continuous_flow_right (fld_lip h) S

variable [Nontrivial E]

/-- A mean over the sphere of a continuous function is continuous. -/
theorem cont_mean {f : E × Dir E → ℝ} (hf : Continuous f) : Continuous fun x => ∫ u, f (x, u) ∂unif E := by
  have := continuous_parametric_integral_of_continuous (μ := unif E) (f := fun (x : E) (u : Dir E) => f (x, u)) hf (isCompact_univ (X := Dir E))
  simpa only [Measure.restrict_univ] using this

theorem src_cont (h : Tame L m b M Γ γ) (l : List Sub) (S : ℝ) : Continuous (src L l S) :=
  cont_mean (((phi_cont h l).comp (cont_fl h S)).sub (phi_cont h l))

theorem int_dir {f : Dir E → ℝ} (mf : Measurable f) {A : ℝ} (hf : ∀ u, |f u| ≤ A) : Integrable f (unif E) ∧ |∫ u, f u ∂unif E| ≤ A := by
  have hf' : ∀ u, ‖f u‖ ≤ A := hf
  refine ⟨Integrable.of_bound mf.aestronglyMeasurable A (.of_forall hf'), ?_⟩
  have := norm_integral_le_of_norm_le (μ := unif E) (integrable_const A) (.of_forall hf')
  rwa [integral_const, probReal_univ, one_smul] at this

theorem fl_norm (h : Tame L m b M Γ γ) {S : ℝ} (S0 : 0 ≤ S) (z : Phase E) : ‖(fl L S z).1‖ ≤ ‖z.1‖ + S := by
  have := norm_flow_le (fld_lip h) S z
  rwa [abs_of_nonneg S0] at this

theorem src_growth (h : Tame L m b M Γ γ) (l : List Sub) {S : ℝ} (S0 : 0 ≤ S) {lam : ℝ} (l0 : 0 < lam) : ∃ A, 0 < A ∧ ∀ x, |src L l S x| ≤ A * wt lam x := by
  obtain ⟨A, A0, hA⟩ := phi_quad h l
  obtain ⟨A', A0', hA'⟩ := quad_wt (E := E) l0
  refine ⟨(A * ((1 + S) ^ 2 + 1) + 1) * A', by positivity, fun x => ?_⟩
  have nx := norm_nonneg x
  have b : ∀ u : Dir E, |ph L l (fl L S (x, u)) - ph L l (x, u)| ≤ A * ((1 + S) ^ 2 + 1) * (1 + ‖x‖) ^ 2 := fun u => by
    refine (abs_sub _ _).trans ?_
    have h1 := hA (fl L S (x, u))
    have h2 := hA (x, u)
    have h3 : (1 + ‖(fl L S (x, u)).1‖) ^ 2 ≤ ((1 + S) * (1 + ‖x‖)) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have := fl_norm h S0 (x, u)
      nlinarith [mul_nonneg S0 nx]
    calc |ph L l (fl L S (x, u))| + |ph L l (x, u)| ≤ A * ((1 + S) * (1 + ‖x‖)) ^ 2 + A * (1 + ‖x‖) ^ 2 :=
          add_le_add (h1.trans (mul_le_mul_of_nonneg_left h3 A0)) h2
      _ = _ := by ring
  have mm : Measurable fun u : Dir E => ph L l (fl L S (x, u)) - ph L l (x, u) :=
    ((((phi_cont h l).comp (cont_fl h S)).sub (phi_cont h l)).measurable).comp measurable_prodMk_left
  refine (int_dir mm b).2.trans ?_
  calc A * ((1 + S) ^ 2 + 1) * (1 + ‖x‖) ^ 2 ≤ (A * ((1 + S) ^ 2 + 1) + 1) * (1 + ‖x‖) ^ 2 := by gcongr; linarith
    _ ≤ (A * ((1 + S) ^ 2 + 1) + 1) * (A' * wt lam x) := by gcongr; exact hA' x
    _ = _ := by ring

theorem wt_int (h : Tame L m b M Γ γ) (lam : ℝ) : Integrable (wt lam) (pos L) := h.expint lam

theorem src_mean (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (l : List Sub) (S : ℝ) : ∫ x, src L l S x ∂pos L = 0 := by
  haveI := h.prob
  obtain ⟨A, A0, hA⟩ := phi_growth h l
  have i1 : Integrable (ph L l) ((pos L).prod (unif E)) := by
    refine Integrable.mono' (((h.expint 2).const_mul A).comp_fst (unif E)) (phi_cont h l).aestronglyMeasurable (.of_forall fun z => hA z)
  have mp := FlowInvariance.flow_target h.score hD S
  rw [rho_eq] at mp
  have i2 : Integrable (fun z => ph L l (fl L S z)) ((pos L).prod (unif E)) := mp.integrable_comp_of_integrable i1
  have e : ∫ z, ph L l (fl L S z) ∂((pos L).prod (unif E)) = ∫ z, ph L l z ∂((pos L).prod (unif E)) := by
    conv_rhs => rw [← mp.map_eq]
    rw [integral_map mp.measurable.aemeasurable (phi_cont h l).aestronglyMeasurable]
    rfl
  have i3 := i2.sub i1
  have := integral_prod _ i3
  unfold src
  refine this.symm.trans ?_
  rw [integral_sub' i2 i1, e, sub_self]

/-- The chain with exact trajectories maps continuous functions to continuous functions. -/
theorem feller (h : Tame L m b M Γ γ) (S : ℝ) {f : E → ℝ} (cf : Continuous f) : Continuous fun x => ∫ y, f y ∂Pk L S x := by
  have e : (fun x => ∫ y, f y ∂Pk L S x) = fun x => ∫ u, f (fl L S (x, u)).1 ∂unif E := by
    funext x; rw [Pk, integral_ker (meas_fend h S) cf.measurable]; rfl
  rw [e]
  exact cont_mean (f := fun p => f (fl L S p).1) (cf.comp (continuous_fst.comp (cont_fl h S)))

theorem int_Pk (h : Tame L m b M Γ γ) (S : ℝ) {f : E → ℝ} (mf : Measurable f) (x : E) : ∫ y, f y ∂Pk L S x = ∫ u, f (fl L S (x, u)).1 ∂unif E := by
  rw [Pk, integral_ker (meas_fend h S) mf]; rfl

/-- The solution of `a - P a = q`. -/
theorem potential (h : Tame L m b M Γ γ) {S lam : ℝ} {q₀ K₁ C ρ M' : ℝ} (D : Drift (Pk L S) (wt lam) q₀ K₁) (Er : Erg (Pk L S) (wt lam) C ρ M' (pos L))
    {q : E → ℝ} (cq : Continuous q) {A : ℝ} (A0 : 0 < A) (hq : ∀ x, |q x| ≤ A * wt lam x) (q0 : ∫ x, q x ∂pos L = 0) :
    ∃ a : E → ℝ, Continuous a ∧ (∀ x, |a x| ≤ A * (C / (1 - ρ)) * wt lam x) ∧ (∀ x, a x - ∫ y, a y ∂Pk L S x = q x) ∧ ∫ x, a x ∂pos L = 0 ∧
      ∀ x, HasSum (fun n => ∫ y, q y ∂(Pk L S ^ n) x) (a x) := by
  haveI := markov_Pk h S
  obtain ⟨a, -, h2, h3, h4, h5⟩ := solve Er D cq.measurable A0 hq q0
  have cw : Continuous (wt lam : E → ℝ) := by unfold wt; fun_prop
  exact ⟨a, continuous_solution Er cw (fun f cf _ => feller h S cf) D cq A0 hq q0 h5, h2, h3, h4, h5⟩

end RTS.BiasPot
