import RTS.Bias.SmallArcs.SmallArcContraction
import RTS.Dynamics.Flow.FlowInvariance

/-!
# The spectral gap of the refreshed Gaussian flow at small arcs (paper: `res:clean-series`)

`PP S` is the refreshed flow of arc `S` as a self-adjoint contraction of `L²(π)`, `π = N(0, I_D)`. On the closure `Hz`
of the mean-zero radial functions with a weighted Lipschitz constant, `‖PP S h‖ ≤ (1 - S²/(4D)) ‖h‖` for every `S ≤
S₀` (`gap`). The Poisson equation `a - PP S a = h` therefore has a solution in `Hz` with `‖a‖ ≤ (4D/S²) ‖h‖`
(`solve`).
-/

open Real Set MeasureTheory Measure Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.CleanSeriesGap

open Sampler FlowMap RadialChain CleanSeriesPath CleanSeriesLip ReversibleChain

/-! ### Self-adjoint operators -/

section abstract_gap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : H →L[ℝ] H}

/-- For a self-adjoint operator the norms of the iterates are log-convex. A geometric bound with any constant
therefore bounds the first step with constant one. -/
theorem first_step (hs : ∀ f g, ⟪P f, g⟫ = ⟪f, P g⟫) {γ C : ℝ} (γ0 : 0 ≤ γ) {h : H} (hC : ∀ n : ℕ, ‖(P ^ n) h‖ ≤ C * γ ^ n) :
    ‖P h‖ ≤ γ * ‖h‖ := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun n => ‖(P ^ n) h‖ := ⟨_, rfl⟩
  have a0 : a 0 = ‖h‖ := by rw [ha]; simp
  have a1 : a 1 = ‖P h‖ := by rw [ha]; simp
  have an : ∀ n, 0 ≤ a n := fun n => by rw [ha]; exact norm_nonneg _
  have conv : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2) := fun n => by
    have e1 : (P ^ (n + 1)) h = P ((P ^ n) h) := by rw [pow_succ']; rfl
    have e2 : (P ^ (n + 2)) h = P ((P ^ (n + 1)) h) := by rw [pow_succ']; rfl
    have : a (n + 1) ^ 2 = ⟪(P ^ n) h, (P ^ (n + 2)) h⟫ := by
      rw [ha]; simp only
      rw [← real_inner_self_eq_norm_sq, e2, ← hs, ← e1]
    rw [this, ha]
    exact real_inner_le_norm _ _
  by_contra hlt
  push Not at hlt
  rw [← a0, ← a1] at hlt
  have p0 : 0 < a 0 := by
    rcases (an 0).eq_or_lt with h0 | h0
    · exfalso
      have : h = 0 := by rw [a0] at h0; exact norm_eq_zero.mp h0.symm
      rw [a1, this, map_zero, norm_zero, ← h0, mul_zero] at hlt
      exact lt_irrefl _ hlt
    · exact h0
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = a 1 / a 0 := ⟨_, rfl⟩
  have ρ1 : γ < ρ := by rw [hρ, lt_div_iff₀ p0]; exact hlt
  have ρ0 : 0 < ρ := γ0.trans_lt ρ1
  have step : ∀ n, 0 < a n ∧ ρ * a n ≤ a (n + 1) := fun n => by
    induction n with
    | zero => exact ⟨p0, by rw [hρ, div_mul_cancel₀ _ p0.ne']⟩
    | succ n ih =>
      obtain ⟨i1, i2⟩ := ih
      have p1 : 0 < a (n + 1) := (mul_pos ρ0 i1).trans_le i2
      refine ⟨p1, ?_⟩
      have h2 : a n * (ρ * a (n + 1)) ≤ a n * a (n + 2) := by
        calc a n * (ρ * a (n + 1)) = (ρ * a n) * a (n + 1) := by ring
          _ ≤ a (n + 1) * a (n + 1) := mul_le_mul_of_nonneg_right i2 p1.le
          _ = a (n + 1) ^ 2 := by ring
          _ ≤ _ := conv n
      exact le_of_mul_le_mul_left h2 i1
  have low : ∀ n, a 0 * ρ ^ n ≤ a n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      calc a 0 * ρ ^ (n + 1) = ρ * (a 0 * ρ ^ n) := by ring
        _ ≤ ρ * a n := mul_le_mul_of_nonneg_left ih ρ0.le
        _ ≤ _ := (step n).2
  have up : ∀ n, a 0 * ρ ^ n ≤ C * γ ^ n := fun n => (low n).trans (by rw [ha]; exact hC n)
  rcases γ0.eq_or_lt with h0 | h0
  · have := up 1
    rw [← h0, zero_pow one_ne_zero, mul_zero, pow_one] at this
    linarith [mul_pos p0 ρ0]
  · have t := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div h0).mpr ρ1)
    obtain ⟨n, hn⟩ := (t.eventually_gt_atTop (C / a 0)).exists
    rw [div_pow, div_lt_div_iff₀ p0 (pow_pos h0 n)] at hn
    linarith [up n]

/-- The bound extends to the closure of an invariant subspace. -/
theorem closure_step (hs : ∀ f g, ⟪P f, g⟫ = ⟪f, P g⟫) {γ : ℝ} (γ0 : 0 ≤ γ) {N : Submodule ℝ H} (hN : ∀ h ∈ N, P h ∈ N)
    (hC : ∀ h ∈ N, ∃ C, ∀ n : ℕ, ‖(P ^ n) h‖ ≤ C * γ ^ n) {h : H} (hh : h ∈ N.topologicalClosure) :
    ‖P h‖ ≤ γ * ‖h‖ ∧ P h ∈ N.topologicalClosure := by
  constructor
  · have cl : IsClosed {h : H | ‖P h‖ ≤ γ * ‖h‖} := isClosed_le (by fun_prop) (by fun_prop)
    refine closure_minimal (s := (N : Set H)) (fun x hx => ?_) cl hh
    obtain ⟨C, hC⟩ := hC x hx
    exact first_step hs γ0 hC
  · exact map_mem_closure P.continuous hh fun x hx => hN x hx

/-- The Neumann series on an invariant closed subspace. -/
theorem neumann [CompleteSpace H] {γ : ℝ} (γ0 : 0 ≤ γ) (γ1 : γ < 1) {N : Submodule ℝ H} (cN : IsClosed (N : Set H))
    (hN : ∀ h ∈ N, ‖P h‖ ≤ γ * ‖h‖ ∧ P h ∈ N) {h : H} (hh : h ∈ N) : ∃ a ∈ N, a - P a = h := by
  have it : ∀ n : ℕ, (P ^ n) h ∈ N ∧ ‖(P ^ n) h‖ ≤ γ ^ n * ‖h‖ := fun n => by
    induction n with
    | zero => simpa using hh
    | succ n ih =>
      have e1 : (P ^ (n + 1)) h = P ((P ^ n) h) := by rw [pow_succ']; rfl
      rw [e1]
      refine ⟨(hN _ ih.1).2, (hN _ ih.1).1.trans ?_⟩
      rw [pow_succ']
      calc γ * ‖(P ^ n) h‖ ≤ γ * (γ ^ n * ‖h‖) := mul_le_mul_of_nonneg_left ih.2 γ0
        _ = _ := by ring
  have sm : Summable fun n : ℕ => (P ^ n) h :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one γ0 γ1).mul_right ‖h‖) fun n => (it n).2
  refine ⟨∑' n : ℕ, (P ^ n) h, ?_, ?_⟩
  · exact cN.mem_of_tendsto sm.hasSum (.of_forall fun s => N.sum_mem fun n _ => (it n).1)
  · have e : P (∑' n : ℕ, (P ^ n) h) = ∑' n : ℕ, (P ^ (n + 1)) h := by
      rw [P.map_tsum sm]
      exact tsum_congr fun n => by rw [pow_succ']; rfl
    rw [e, sm.tsum_eq_zero_add]
    simp

end abstract_gap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Polynomial and exponential weights are integrable under the Gaussian law. -/
theorem int_weight (k : ℕ) (C : ℝ) : Integrable (fun x : E => ‖x‖ ^ k * exp (C * ‖x‖)) (stdGaussian E) := by
  obtain ⟨δ, δ0, hδ⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  refine (hδ.const_mul (k.factorial * exp ((C + 1) ^ 2 / (4 * δ)))).mono' (by fun_prop) (.of_forall fun x => ?_)
  have n0 := norm_nonneg x
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖x‖ ^ k ≤ k.factorial * exp ‖x‖ := by
    have := Real.pow_div_factorial_le_exp ‖x‖ n0 k
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h2 : (C + 1) * ‖x‖ ≤ (C + 1) ^ 2 / (4 * δ) + δ * ‖x‖ ^ 2 := by
    have : 0 ≤ ((C + 1) - 2 * δ * ‖x‖) ^ 2 / (4 * δ) := by positivity
    have e : ((C + 1) - 2 * δ * ‖x‖) ^ 2 / (4 * δ) = (C + 1) ^ 2 / (4 * δ) - (C + 1) * ‖x‖ + δ * ‖x‖ ^ 2 := by field_simp; ring
    linarith
  calc ‖x‖ ^ k * exp (C * ‖x‖) ≤ k.factorial * exp ‖x‖ * exp (C * ‖x‖) := mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = k.factorial * exp ((C + 1) * ‖x‖) := by rw [mul_assoc, ← exp_add]; ring_nf
    _ ≤ k.factorial * exp ((C + 1) ^ 2 / (4 * δ) + δ * ‖x‖ ^ 2) := by gcongr
    _ = _ := by rw [exp_add]; ring

/-! ### The refreshed flow on `L²` -/

/-- The law `π ⊗ unif` on the phase space. -/
noncomputable def gp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] : Measure (Phase E) := (stdGaussian E).prod (unif E)

theorem gauss_score : FlowInvariance.Score (GaussianStart.L0 : E → ℝ) fun x => -x where
  lip := (LipschitzWith.id.neg).locallyLipschitz
  grad x := by
    have h : HasFDerivAt (fun x : E => ‖x‖ ^ 2) (2 • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have h2 := (h.const_mul (1 / 2 : ℝ)).add_const (Module.finrank ℝ E / 2 * log (2 * π))
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun y => ?_)
    · ext v
      simp
    · simp only [GaussianStart.L0]; ring

/-- The Gaussian flow preserves `π ⊗ unif`. -/
theorem flow_pres {c : ℝ} (hc : c * ((Module.finrank ℝ E : ℝ) - 1) = 1) (hD : 2 ≤ Module.finrank ℝ E) (t : ℝ) :
    MeasurePreserving (flow (pull c) t : Phase E → Phase E) (gp E) (gp E) := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h := FlowInvariance.flow_target (gauss_score (E := E)) hD t
  have e : (fun x : E => (cod E : ℝ)⁻¹ • -x) = pull c := by
    funext x
    have : (cod E : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by rw [cod, Nat.cast_sub (by omega)]; simp
    rw [this, pull, eq_inv_of_mul_eq_one_left hc]; module
  rwa [e, GaussianStart.rho_L0] at h

/-! ### Operators -/

section ops

variable [Nontrivial E]

instance : IsProbabilityMeasure (gp E) := by unfold gp; infer_instance

theorem mp_pos : MeasurePreserving (Prod.fst : Phase E → E) (gp E) (stdGaussian E) := measurePreserving_fst

theorem flip_pres : MeasurePreserving (Sampler.flip : Phase E → Phase E) (gp E) (gp E) :=
  (MeasurePreserving.id (stdGaussian E)).prod unif_neg

/-- Functions of the position as functions on the phase space. -/
noncomputable def JJ : Lp ℝ 2 (stdGaussian E) →ₗᵢ[ℝ] Lp ℝ 2 (gp E) := Lp.compMeasurePreservingₗᵢ ℝ Prod.fst mp_pos

/-- The average over the direction. -/
noncomputable def Av : Lp ℝ 2 (gp E) →L[ℝ] Lp ℝ 2 (stdGaussian E) :=
  ContinuousLinearMap.adjoint (JJ (E := E)).toContinuousLinearMap

theorem JJ_ae (f : Lp ℝ 2 (stdGaussian E)) : JJ f =ᵐ[gp E] fun z => f z.1 := Lp.coeFn_compMeasurePreserving f mp_pos

theorem inner_Av (f : Lp ℝ 2 (stdGaussian E)) (G : Lp ℝ 2 (gp E)) : ⟪f, Av G⟫ = ⟪JJ f, G⟫ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem norm_Av (G : Lp ℝ 2 (gp E)) : ‖Av G‖ ≤ ‖G‖ := by
  have h : ‖Av G‖ * ‖Av G‖ ≤ ‖Av G‖ * ‖G‖ := by
    rw [← real_inner_self_eq_norm_mul_norm, inner_Av]
    refine (real_inner_le_norm _ _).trans ?_
    rw [LinearIsometry.norm_map]
  rcases (norm_nonneg (Av G)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left h h0

/-- `Av` integrates out the direction. -/
theorem Av_ae {F : Phase E → ℝ} (hF : MemLp F 2 (gp E)) :
    Av (hF.toLp F) =ᵐ[stdGaussian E] fun x => ∫ u : Dir E, F (x, u) ∂unif E := by
  have iF : Integrable F ((stdGaussian E).prod (unif E)) := hF.integrable (by norm_num)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ ((Lp.memLp (Av (hF.toLp F))).integrable (by norm_num))
    iF.integral_prod_left fun A hA _ => ?_
  have hA2 : MemLp (A.indicator fun _ => (1 : ℝ)) 2 (stdGaussian E) :=
    memLp_indicator_const 2 hA.nullMeasurableSet 1 (.inr (measure_ne_top _ _))
  let φ : Lp ℝ 2 (stdGaussian E) := hA2.toLp _
  have e1 : ∫ x in A, Av (hF.toLp F) x ∂stdGaussian E = ⟪φ, Av (hF.toLp F)⟫ := by
    rw [L2.inner_def, ← integral_indicator hA]
    refine integral_congr_ae ?_
    filter_upwards [hA2.coeFn_toLp] with x hx
    rw [hx]; by_cases h : x ∈ A <;> simp [h]
  rw [e1, inner_Av, L2.inner_def]
  have e2 : ∫ z, ⟪(JJ φ) z, (hF.toLp F) z⟫ ∂gp E = ∫ z in A ×ˢ univ, F z ∂((stdGaussian E).prod (unif E)) := by
    rw [← integral_indicator (hA.prod MeasurableSet.univ)]
    refine integral_congr_ae ?_
    filter_upwards [JJ_ae φ, hF.coeFn_toLp, mp_pos.quasiMeasurePreserving.ae hA2.coeFn_toLp] with z h1 h2 h3
    rw [h1, h2]
    change ⟪φ z.1, F z⟫ = _
    rw [h3]; by_cases h : z.1 ∈ A <;> simp [h]
  rw [e2, setIntegral_prod _ iF.integrableOn]
  simp

variable {φ : Phase E → Phase E}

/-- The composition with a map that preserves `π ⊗ unif`. -/
noncomputable def Ko (m : MeasurePreserving φ (gp E) (gp E)) : Lp ℝ 2 (gp E) →ₗᵢ[ℝ] Lp ℝ 2 (gp E) :=
  Lp.compMeasurePreservingₗᵢ ℝ φ m

theorem Ko_toLp (m : MeasurePreserving φ (gp E) (gp E)) {F : Phase E → ℝ} (hF : MemLp F 2 (gp E)) :
    Ko m (hF.toLp F) = (hF.comp_measurePreserving m).toLp (F ∘ φ) := Lp.toLp_compMeasurePreserving hF m

/-- **The refreshed map** as an operator on `L²(π)`: draw a uniform direction, apply `φ` and read the position. -/
noncomputable def PP (m : MeasurePreserving φ (gp E) (gp E)) : Lp ℝ 2 (stdGaussian E) →L[ℝ] Lp ℝ 2 (stdGaussian E) :=
  Av ∘L (Ko m).toContinuousLinearMap ∘L (JJ (E := E)).toContinuousLinearMap

theorem PP_apply (m : MeasurePreserving φ (gp E) (gp E)) (f : Lp ℝ 2 (stdGaussian E)) : PP m f = Av (Ko m (JJ f)) := rfl

theorem PP_ae (m : MeasurePreserving φ (gp E) (gp E)) {f : E → ℝ} (hf : MemLp f 2 (stdGaussian E)) :
    PP m (hf.toLp f) =ᵐ[stdGaussian E] fun x => ∫ u : Dir E, f (φ (x, u)).1 ∂unif E := by
  have h1 : JJ (hf.toLp f) = (hf.comp_measurePreserving mp_pos).toLp (f ∘ Prod.fst) := Lp.toLp_compMeasurePreserving hf mp_pos
  rw [PP_apply, h1, Ko_toLp]
  exact Av_ae _

theorem PP_ae' (m : MeasurePreserving φ (gp E) (gp E)) (f : Lp ℝ 2 (stdGaussian E)) :
    PP m f =ᵐ[stdGaussian E] fun x => ∫ u : Dir E, f (φ (x, u)).1 ∂unif E := by
  have := PP_ae m (Lp.memLp f)
  rwa [Lp.toLp_coeFn] at this

theorem norm_PP (m : MeasurePreserving φ (gp E) (gp E)) (f : Lp ℝ 2 (stdGaussian E)) : ‖PP m f‖ ≤ ‖f‖ := by
  rw [PP_apply]
  refine (norm_Av _).trans ?_
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map]

theorem inner_PP (m : MeasurePreserving φ (gp E) (gp E)) (f g : Lp ℝ 2 (stdGaussian E)) :
    ⟪f, PP m g⟫ = ∫ z : Phase E, f z.1 * g (φ z).1 ∂gp E := by
  rw [PP_apply, inner_Av, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [JJ_ae f, Lp.coeFn_compMeasurePreserving (JJ g) m, m.quasiMeasurePreserving.ae (JJ_ae g)] with z h1 h2 h3
  have h4 : (Ko m (JJ g)) z = g (φ z).1 := by
    change (Lp.compMeasurePreserving φ m (JJ g)) z = _
    rw [h2]; exact h3
  rw [h1, h4]
  simp [mul_comm]

/-- A map that preserves the law and is reversed by the flip gives a self-adjoint operator. -/
theorem PP_symm (m : MeasurePreserving φ (gp E) (gp E)) (hr : ∀ z, φ (Sampler.flip (φ z)) = Sampler.flip z)
    (f g : Lp ℝ 2 (stdGaussian E)) : ⟪PP m f, g⟫ = ⟪f, PP m g⟫ := by
  rw [real_inner_comm, inner_PP, inner_PP]
  have mT : MeasurePreserving (Sampler.flip ∘ φ) (gp E) (gp E) := flip_pres.comp m
  have a1 : AEStronglyMeasurable (fun z : Phase E => g z.1 * f (φ z).1) (gp E) :=
    ((Lp.aestronglyMeasurable g).comp_measurePreserving mp_pos).mul
      (((Lp.aestronglyMeasurable f).comp_measurePreserving mp_pos).comp_measurePreserving m)
  rw [← integral_mp mT a1]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [Function.comp_apply, hr]
  simp [Sampler.flip, mul_comm]

/-- The operator keeps the mean. -/
theorem mean_avg (m : MeasurePreserving φ (gp E) (gp E)) {f : E → ℝ} (hf : MemLp f 2 (stdGaussian E)) :
    ∫ x, ∫ u : Dir E, f (φ (x, u)).1 ∂unif E ∂stdGaussian E = ∫ x, f x ∂stdGaussian E := by
  have h1 := (hf.comp_measurePreserving mp_pos).comp_measurePreserving m
  have i1 : Integrable (fun z : Phase E => f (φ z).1) ((stdGaussian E).prod (unif E)) := h1.integrable (by norm_num)
  rw [← integral_prod _ i1]
  have h2 := integral_mp m (hf.comp_measurePreserving mp_pos).aestronglyMeasurable
  have h3 := integral_mp mp_pos hf.aestronglyMeasurable
  exact h2.trans h3

end ops

/-! ### The gap -/

section gap

variable {lam : ℝ}

theorem Wt_le (l0 : 0 ≤ lam) {r : ℝ} (hr : 0 ≤ r) : |Wt lam r| ≤ exp lam * (r * exp (lam * r)) := by
  have h := Wt_diff l0 0 r
  have e0 : Wt lam 0 = 0 := intervalIntegral.integral_same
  have e1 : wt lam 0 = exp lam := by simp [wt]
  rw [e0, e1, sub_zero, sub_zero, abs_of_nonneg hr] at h
  exact h.trans (le_of_eq (by ring))

theorem Wt_memLp (l0 : 0 ≤ lam) : MemLp (fun x : E => Wt lam ‖x‖) 2 (stdGaussian E) := by
  have cW : Continuous fun x : E => Wt lam ‖x‖ := (Wt_cont (lam := lam)).comp continuous_norm
  rw [memLp_two_iff_integrable_sq cW.aestronglyMeasurable]
  refine ((int_weight (E := E) 2 (2 * lam)).const_mul (exp lam ^ 2)).mono' (cW.pow 2).aestronglyMeasurable
      (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (Wt_le l0 (norm_nonneg x)) 2).trans (le_of_eq ?_)
  have : exp (lam * ‖x‖) ^ 2 = exp (2 * lam * ‖x‖) := by rw [sq, ← exp_add]; congr 1; ring
  rw [mul_pow, mul_pow, this]

theorem Cls.osc {L : ℝ} {f : E → ℝ} (h : Cls lam L f) (x : E) : |f x - f 0| ≤ L * |Wt lam ‖x‖| := by
  have := h.2 x 0
  have e0 : Wt lam ‖(0 : E)‖ = 0 := by rw [norm_zero]; exact intervalIntegral.integral_same
  rwa [e0, sub_zero] at this

theorem Cls.memLp (l0 : 0 ≤ lam) {L : ℝ} {f : E → ℝ} (h : Cls lam L f) : MemLp f 2 (stdGaussian E) := by
  have h1 : MemLp (fun x => f x - f 0) 2 (stdGaussian E) :=
    MemLp.of_le_mul (c := L) (Wt_memLp l0) (h.cont.sub continuous_const).aestronglyMeasurable (.of_forall fun x => by
      simp only [Real.norm_eq_abs]; exact Cls.osc h x)
  have h2 := h1.add (memLp_const (f 0))
  refine h2.congr_norm h.cont.aestronglyMeasurable (.of_forall fun x => ?_)
  simp

/-- The norm of a mean-zero function of the class. -/
theorem Cls.norm_le (l0 : 0 ≤ lam) {L : ℝ} {f : E → ℝ} (h : Cls lam L f)
    (h0 : ∫ x, f x ∂stdGaussian E = 0) {g : Lp ℝ 2 (stdGaussian E)}
    (hg : g =ᵐ[stdGaussian E] f) : ‖g‖ ≤ √(∫ x : E, Wt lam ‖x‖ ^ 2 ∂stdGaussian E) * L := by
  have mf := Cls.memLp l0 h
  have i1 : Integrable f (stdGaussian E) := mf.integrable (by norm_num)
  have i2 : Integrable (fun x => f x ^ 2) (stdGaussian E) := mf.integrable_sq
  have iW : Integrable (fun x : E => Wt lam ‖x‖ ^ 2) (stdGaussian E) := (Wt_memLp l0).integrable_sq
  have e1 : ‖g‖ ^ 2 = ∫ x, f x ^ 2 ∂stdGaussian E := by
    rw [← ReversibleChain.norm_sq]; exact integral_congr_ae (hg.mono fun x hx => by simp only [hx])
  have e2 : ∫ x, (f x - f 0) ^ 2 ∂stdGaussian E = ∫ x, f x ^ 2 ∂stdGaussian E + f 0 ^ 2 := by
    have : ∀ x, (f x - f 0) ^ 2 = f x ^ 2 + ((-(2 * f 0)) * f x + f 0 ^ 2) := fun x => by ring
    simp only [this]
    have i3 : Integrable (fun x => (-(2 * f 0)) * f x + f 0 ^ 2) (stdGaussian E) := (i1.const_mul _).add (integrable_const _)
    rw [integral_add i2 i3, integral_add (i1.const_mul _) (integrable_const _), integral_const_mul, h0]
    simp
  have e3 : ∫ x, (f x - f 0) ^ 2 ∂stdGaussian E ≤ L ^ 2 * ∫ x : E, Wt lam ‖x‖ ^ 2 ∂stdGaussian E := by
    rw [← integral_const_mul]
    refine integral_mono (mf.sub (memLp_const (f 0))).integrable_sq (iW.const_mul _) fun x => ?_
    have := pow_le_pow_left₀ (abs_nonneg _) (Cls.osc h x) 2
    rwa [sq_abs, mul_pow, sq_abs] at this
  have pW : 0 ≤ ∫ x : E, Wt lam ‖x‖ ^ 2 ∂stdGaussian E := integral_nonneg fun x => sq_nonneg _
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) h.1) |>.2
  rw [mul_pow, Real.sq_sqrt pW, e1]
  nlinarith [sq_nonneg (f 0)]

variable (E) in
/-- The mean-zero radial functions with a weighted Lipschitz constant. -/
noncomputable def Dz (l0 : 0 ≤ lam) : Submodule ℝ (Lp ℝ 2 (stdGaussian E)) where
  carrier := {g | ∃ L f, Cls lam L f ∧ ∫ x, f x ∂stdGaussian E = 0 ∧ g =ᵐ[stdGaussian E] f}
  zero_mem' := ⟨0, fun _ => 0, ⟨le_rfl, by simp⟩, by simp, Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro g g' ⟨L, f, h1, h2, h3⟩ ⟨L', f', h1', h2', h3'⟩
    refine ⟨L + L', fun x => f x + f' x, ⟨add_nonneg h1.1 h1'.1, fun x y => ?_⟩, ?_, ?_⟩
    · have a := h1.2 x y
      have b := h1'.2 x y
      calc |f x + f' x - (f y + f' y)| = |(f x - f y) + (f' x - f' y)| := by congr 1; ring
        _ ≤ |f x - f y| + |f' x - f' y| := abs_add_le _ _
        _ ≤ _ := by rw [add_mul]; exact add_le_add a b
    · rw [integral_add ((Cls.memLp l0 h1).integrable (by norm_num))
        ((Cls.memLp l0 h1').integrable (by norm_num)), h2, h2', add_zero]
    · filter_upwards [Lp.coeFn_add g g', h3, h3'] with x a b d
      rw [a, Pi.add_apply, b, d]
  smul_mem' := by
    rintro k g ⟨L, f, h1, h2, h3⟩
    refine ⟨|k| * L, fun x => k * f x, ⟨mul_nonneg (abs_nonneg _) h1.1, fun x y => ?_⟩, ?_, ?_⟩
    · rw [← mul_sub, abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h1.2 x y) (abs_nonneg _)
    · rw [integral_const_mul, h2, mul_zero]
    · filter_upwards [Lp.coeFn_smul k g, h3] with x a b
      rw [a, Pi.smul_apply, b, smul_eq_mul]

/-- Powers of `|x|²` are in the class. -/
theorem pow_cls (l0 : 0 < lam) (k : ℕ) : ∃ L, Cls lam L fun x : E => (‖x‖ ^ 2) ^ k := by
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * k := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = n * ((n - 1).factorial / lam ^ (n - 1)) := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; positivity
  have b : ∀ r : ℝ, 0 ≤ r → n * r ^ (n - 1) ≤ L * wt lam r := fun r hr => by
    have h1 := Real.pow_div_factorial_le_exp (lam * r) (by positivity) (n - 1)
    rw [div_le_iff₀ (by positivity), mul_pow] at h1
    have h2 : exp (lam * r) ≤ wt lam r := by
      refine exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ l0.le)
      exact Real.le_sqrt_of_sq_le (by linarith)
    have h3 : r ^ (n - 1) ≤ (n - 1).factorial / lam ^ (n - 1) * wt lam r := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc r ^ (n - 1) * lam ^ (n - 1) = lam ^ (n - 1) * r ^ (n - 1) := mul_comm _ _
        _ ≤ exp (lam * r) * (n - 1).factorial := h1
        _ ≤ wt lam r * (n - 1).factorial := by gcongr
        _ = _ := mul_comm _ _
    calc n * r ^ (n - 1) ≤ n * ((n - 1).factorial / lam ^ (n - 1) * wt lam r) := by gcongr
      _ = _ := by rw [hL]; ring
  have ord : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ^ n - s ^ n ≤ L * (Wt lam t - Wt lam s) := fun s t hs hst => by
    have h := le_of_deriv_nonneg (S := t - s) (f := fun r => L * Wt lam (s + r) - (s + r) ^ n)
      (f' := fun r => L * wt lam (s + r) - n * (s + r) ^ (n - 1)) (fun r _ => by
        have h1 : HasDerivAt (fun r => Wt lam (s + r)) (wt lam (s + r)) r := (Wt_deriv (lam := lam) (s + r)).comp_const_add s r
        have h2 : HasDerivAt (fun r : ℝ => (s + r) ^ n) (n * (s + r) ^ (n - 1)) r := by
          simpa using ((hasDerivAt_id r).const_add s).fun_pow n
        exact (h1.const_mul L).fun_sub h2)
      (fun r hr => sub_nonneg.mpr (b _ (by linarith [hr.1]))) (t - s) ⟨by linarith, le_rfl⟩
    simp only [add_zero, add_sub_cancel] at h
    linarith
  refine ⟨L, L0, fun x y => ?_⟩
  simp only [← pow_mul, ← hn]
  have mono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → 0 ≤ Wt lam t - Wt lam s := fun s t hs hst => by
    have h2 := Wt_step l0.le hs (h := t - s) (by linarith)
    rw [add_sub_cancel] at h2
    exact (mul_nonneg (by linarith) (wt_pos _).le).trans h2
  rcases le_total ‖x‖ ‖y‖ with h | h
  · rw [abs_sub_comm, abs_sub_comm (Wt lam ‖x‖), abs_of_nonneg (mono _ _ (norm_nonneg x) h),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg x) h n))]
    exact ord _ _ (norm_nonneg x) h
  · rw [abs_of_nonneg (mono _ _ (norm_nonneg y) h), abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg y) h n))]
    exact ord _ _ (norm_nonneg y) h

variable {c : ℝ}

variable (E) in
/-- The rate `1/(4D)`. -/
noncomputable def lm : ℝ := 1 / (4 * Module.finrank ℝ E)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem lm_nonneg [InnerProductSpace ℝ E] : 0 ≤ lm E := by unfold lm; positivity

variable (E) in
/-- The closed subspace of `L²(π)` on which the refreshed flow contracts. -/
noncomputable def Hz : Submodule ℝ (Lp ℝ 2 (stdGaussian E)) := (Dz E (lm_nonneg (E := E))).topologicalClosure

theorem Hz_closed : IsClosed (Hz E : Set (Lp ℝ 2 (stdGaussian E))) := Submodule.isClosed_topologicalClosure _

/-- A mean-zero function of the class is in `Hz`. -/
theorem mem_Hz {L : ℝ} {f : E → ℝ} (h : Cls (lm E) L f) (h0 : ∫ x, f x ∂stdGaussian E = 0) {g : Lp ℝ 2 (stdGaussian E)}
    (hg : g =ᵐ[stdGaussian E] f) : g ∈ Hz E := Submodule.le_topologicalClosure _ ⟨L, f, h, h0, hg⟩

/-- **The gap.** On `Hz` the refreshed Gaussian flow of arc `S ≤ S₀` contracts the norm of `L²(π)` by `1 - S²/(4D)`.
The same `S₀` keeps the class of weighted Lipschitz functions. -/
theorem gap (hc : c * ((Module.finrank ℝ E : ℝ) - 1) = 1) (hD : 2 ≤ Module.finrank ℝ E) [Nontrivial E] :
    ∃ S₀ : ℝ, 0 < S₀ ∧ S₀ ≤ 1 / (64 * Module.finrank ℝ E) ∧
      (∀ S ∈ Icc 0 S₀, ∀ (L : ℝ) (f : E → ℝ), Cls (lm E) L f → Cls (lm E) ((1 - lm E * S ^ 2) * L) (avg c S f)) ∧
      ∀ S ∈ Icc 0 S₀, ∀ h ∈ Hz E, ‖PP (flow_pres hc hD S) h‖ ≤ (1 - lm E * S ^ 2) * ‖h‖ ∧ PP (flow_pres hc hD S) h ∈ Hz E := by
  obtain ⟨S₀, p0, p1, H'⟩ := avg_cls (E := E) hc hD
  have H : ∀ S ∈ Icc 0 S₀, ∀ (L : ℝ) (f : E → ℝ), Cls (lm E) L f → Cls (lm E) ((1 - lm E * S ^ 2) * L) (avg c S f) := H'
  have D2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have l1 : lm E ≤ 1 := by unfold lm; rw [div_le_one (by positivity)]; linarith
  refine ⟨S₀, p0, p1, H, fun S hS h hh => ?_⟩
  have S1 : S ≤ 1 := hS.2.trans (p1.trans (by rw [div_le_one (by positivity)]; linarith))
  have g0 : 0 ≤ 1 - lm E * S ^ 2 := by
    have := mul_le_mul l1 (pow_le_one₀ hS.1 S1 (n := 2)) (sq_nonneg S) zero_le_one
    linarith
  have m := flow_pres hc hD S
  -- one step on the class
  have one : ∀ L f, Cls (lm E) L f → ∫ x, f x ∂stdGaussian E = 0 → ∀ g : Lp ℝ 2 (stdGaussian E), g =ᵐ[stdGaussian E] f →
      ∫ x, avg c S f x ∂stdGaussian E = 0 ∧ PP m g =ᵐ[stdGaussian E] avg c S f := fun L f hf h0 g hg => by
    have mf := Cls.memLp lm_nonneg hf
    have e : g = mf.toLp f := Lp.ext (hg.trans mf.coeFn_toLp.symm)
    refine ⟨(mean_avg m mf).trans h0, ?_⟩
    rw [e]
    exact PP_ae m mf
  refine closure_step (fun f g => PP_symm m (flow_flip_flow (pull_lip c) S) f g) g0 (N := Dz E lm_nonneg) ?_ ?_ hh
  · rintro g ⟨L, f, hf, h0, hg⟩
    obtain ⟨a, b⟩ := one L f hf h0 g hg
    exact ⟨_, _, H S hS L f hf, a, b⟩
  · rintro g ⟨L, f, hf, h0, hg⟩
    refine ⟨√(∫ x : E, Wt (lm E) ‖x‖ ^ 2 ∂stdGaussian E) * L, fun n => ?_⟩
    have it : ∀ n : ℕ, ∃ f', Cls (lm E) ((1 - lm E * S ^ 2) ^ n * L) f' ∧ ∫ x, f' x ∂stdGaussian E = 0 ∧
        ((PP m) ^ n) g =ᵐ[stdGaussian E] f' := fun n => by
      induction n with
      | zero => exact ⟨f, by simpa using hf, h0, by simpa using hg⟩
      | succ n ih =>
        obtain ⟨f', h1, h2, h3⟩ := ih
        obtain ⟨a, b⟩ := one _ f' h1 h2 _ h3
        refine ⟨avg c S f', ?_, a, ?_⟩
        · have := H S hS _ f' h1
          rwa [← mul_assoc, ← pow_succ'] at this
        · have e : ((PP m) ^ (n + 1)) g = PP m (((PP m) ^ n) g) := by rw [pow_succ']; rfl
          rw [e]; exact b
    obtain ⟨f', h1, h2, h3⟩ := it n
    refine (Cls.norm_le lm_nonneg h1 h2 h3).trans (le_of_eq (by ring))

/-- **The resolvent bound**: on `Hz` the Poisson equation of the refreshed flow of arc `S ≤ S₀` has a solution, and every element
satisfies `‖a‖ ≤ (4D/S²) ‖a - PP S a‖`. -/
theorem solve {P : Lp ℝ 2 (stdGaussian E) →L[ℝ] Lp ℝ 2 (stdGaussian E)} {κ : ℝ} (k0 : 0 < κ) (k1 : κ ≤ 1)
    (h : ∀ h ∈ Hz E, ‖P h‖ ≤ (1 - κ) * ‖h‖ ∧ P h ∈ Hz E) :
    (∀ h ∈ Hz E, ∃ a ∈ Hz E, a - P a = h) ∧ ∀ a ∈ Hz E, κ * ‖a‖ ≤ ‖a - P a‖ := by
  refine ⟨fun g hg => neumann (by linarith) (by linarith) Hz_closed h hg, fun a ha => ?_⟩
  have h1 := (h a ha).1
  have h2 := norm_sub_norm_le a (P a)
  linarith

end gap

end RTS.CleanSeriesGap
