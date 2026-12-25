import RTS.Directional.GaussianNoise.GaussianIntegrationByParts
import RTS.Directional.MiniBatchBias.BiasFromOneStep

/-!
# Expansion of the refresh (paper: `thm:minibatch`)

The refresh `v ↦ e^{-γ t} v + (1 - e^{-2 γ t})^{1/2} ξ` acts on smooth slow functions as
`1 + t O + t² O²/2 + t³ O³/6 + O(t⁴)` with `O = γ (Δ_v - v·∇_v)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.KineticRefresh

open DerivNorm ChainPoisson ChainGenerator StepExpansion CurveTaylor RandomStep GaussIBP StepBias

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : E × E → ℝ}

/-- The velocity after the refresh with coefficients `a` and `σ`. -/
def mv (z : E × E) (a σ : ℝ) (ξ : E) : E × E := (z.1, a • z.2 + σ • ξ)

/-- `V` is nonnegative, grows at most quadratically and controls the velocity. -/
structure Quad (V : E × E → ℝ) (Cv : ℝ) : Prop where
  cont : Continuous V
  nonneg : ∀ z, 0 ≤ V z
  C0 : 0 ≤ Cv
  slow : ∀ z w, V (z + w) ≤ 2 * V z + Cv * (1 + ‖w‖ ^ 2)
  vel : ∀ z, ‖z.2‖ ^ 2 ≤ Cv * (1 + V z)

/-- The velocity field, the fixed directions and the generator of the refresh. -/
def velF (z : E × E) : E × E := (0, z.2)

noncomputable def lap (ψ : E × E → ℝ) (z : E × E) : ℝ :=
  ∑ i, dir (0, stdOrthonormalBasis ℝ E i) (dir (0, stdOrthonormalBasis ℝ E i) ψ) z

noncomputable def gO (γ : ℝ) (ψ : E × E → ℝ) (z : E × E) : ℝ :=
  γ • lap ψ z + (-γ) • along velF ψ z

variable {Cv : ℝ}

theorem SC_dir (hV : ∀ z, 0 ≤ V z) (c : E × E) {ψ : E × E → ℝ} (h : SC V ψ) : SC V (dir c ψ) :=
  h.along (SC.const hV c)

theorem SC_vel (Q : Quad V Cv) : SC V (velF : E × E → E × E) := by
  have : SC V fun z => ((ContinuousLinearMap.inr ℝ E E).comp (ContinuousLinearMap.snd ℝ E E)) z := by
    refine SC_linear Q.nonneg _ (slow_sq Q.nonneg Q.C0 fun z => ?_)
    have : ‖((ContinuousLinearMap.inr ℝ E E).comp (ContinuousLinearMap.snd ℝ E E)) z‖ = ‖z.2‖ := by
      change ‖((0 : E), z.2)‖ = _
      simp [Prod.norm_def]
    rw [this]; exact Q.vel z
  exact this

theorem test_gO (Q : Quad V Cv) {Γ : Set E} (γ : ℝ) {ψ : E × E → ℝ} (h : Test V Γ ψ) :
    Test V Γ (gO γ ψ) := by
  constructor
  · exact ((SC.sum _ Q.nonneg fun i _ => SC_dir Q.nonneg _ (SC_dir Q.nonneg _ h.1)).smul γ).add
      ((h.1.along (SC_vel Q)).smul (-γ))
  · intro g hg z
    have d : ∀ (c : E × E) {f : E × E → ℝ}, ChainDecay.Inv Γ f → ChainDecay.Inv Γ (dir c f) :=
      fun c f hf => along_inv hf (X := fun _ => c) fun _ _ _ => rfl
    have a := along_inv h.2 (X := velF) (fun g _ z => by simp [velF]) g hg z
    have b : lap ψ (z + (g, 0)) = lap ψ z := sum_congr rfl fun i _ => d _ (d _ h.2) g hg z
    simp only [gO, a, b]

section growth

/-- Slow functions of the refreshed state are dominated by `C exp (|ξ|²/8)`. -/
theorem dom (Q : Quad V Cv) {f : E × E → ℝ} (hf : Slow V f) (z : E × E) : ∃ C, 0 ≤ C ∧ ∀ a σ : ℝ,
    0 ≤ a → a ≤ 1 → 0 ≤ σ → σ ≤ 1 → ∀ ξ, |f (mv z a σ ξ)| ≤ C * exp (1 / 8 * ‖ξ‖ ^ 2) := by
  have C0 := Q.C0
  obtain ⟨A, A0, hA⟩ := hf (1 / (16 * Cv + 16)) (by positivity)
  refine ⟨A * exp (1 / (16 * Cv + 16) * (2 * V z + Cv * (1 + 2 * ‖z.2‖ ^ 2))), by positivity, ?_⟩
  intro a σ a0 a1 s0 s1 ξ
  refine (hA _).trans ?_
  rw [mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) A0
  have e : mv z a σ ξ = z + (0, (a - 1) • z.2 + σ • ξ) := by
    refine Prod.ext (add_zero _).symm ?_
    change a • z.2 + σ • ξ = z.2 + ((a - 1) • z.2 + σ • ξ)
    module
  have n : ‖((0 : E), (a - 1) • z.2 + σ • ξ)‖ ^ 2 ≤ 2 * ‖z.2‖ ^ 2 + 2 * ‖ξ‖ ^ 2 := by
    have : ‖((0 : E), (a - 1) • z.2 + σ • ξ)‖ = ‖(a - 1) • z.2 + σ • ξ‖ := by simp [Prod.norm_def]
    rw [this]
    have h : ‖(a - 1) • z.2 + σ • ξ‖ ≤ ‖z.2‖ + ‖ξ‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg s0]; exact mul_le_of_le_one_left (norm_nonneg _) s1
    calc _ ≤ (‖z.2‖ + ‖ξ‖) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (‖z.2‖ - ‖ξ‖)]
  have s := (Q.slow z ((0 : E), (a - 1) • z.2 + σ • ξ)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl n) C0))
  rw [← e] at s
  have t := mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ 1 / (16 * Cv + 16))
  have u : 1 / (16 * Cv + 16) * (Cv * (2 * ‖ξ‖ ^ 2)) ≤ 1 / 8 * ‖ξ‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖ξ‖, mul_nonneg C0 (sq_nonneg ‖ξ‖)]
  linarith

theorem lin_le (r : ℝ) (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 ≤ r) :
    (c + d * r) * exp (1 / 8 * r ^ 2) ≤ (c + d) * exp 2 * exp (1 / 4 * r ^ 2) := by
  have h : 1 + r ≤ exp 2 * exp (1 / 8 * r ^ 2) := by
    rw [← exp_add]
    refine le_trans ?_ (add_one_le_exp _)
    nlinarith [sq_nonneg (r - 4)]
  calc _ ≤ (c + d) * (1 + r) * exp (1 / 8 * r ^ 2) := by gcongr; nlinarith [mul_nonneg hc hr]
    _ ≤ (c + d) * (exp 2 * exp (1 / 8 * r ^ 2)) * exp (1 / 8 * r ^ 2) := by gcongr
    _ = (c + d) * exp 2 * (exp (1 / 8 * r ^ 2) * exp (1 / 8 * r ^ 2)) := by ring
    _ = _ := by rw [← exp_add]; congr 2; ring

variable [MeasurableSpace E] [BorelSpace E]

theorem mv_meas (z : E × E) (a σ : ℝ) : Measurable (mv z a σ) := by unfold mv; fun_prop

theorem gauss_dom {f : E → ℝ} (mf : Measurable f) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ ξ, |f ξ| ≤ (c + d * ‖ξ‖) * exp (1 / 8 * ‖ξ‖ ^ 2)) : Integrable f (stdGaussian E) :=
  (exp_sq_int.const_mul ((c + d) * exp 2)).mono' mf.aestronglyMeasurable
    (.of_forall fun ξ => (h ξ).trans (lin_le ‖ξ‖ c d hc hd (norm_nonneg ξ)))

/-- The mean over the refresh. -/
noncomputable def Um (ψ : E × E → ℝ) (z : E × E) (a σ : ℝ) : ℝ := ∫ ξ, ψ (mv z a σ ξ) ∂stdGaussian E

theorem Um_int (Q : Quad V Cv) {ψ : E × E → ℝ} (cψ : Continuous ψ) (h : Slow V ψ) (z : E × E) {a σ : ℝ}
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (s0 : 0 ≤ σ) (s1 : σ ≤ 1) :
    Integrable (fun ξ => ψ (mv z a σ ξ)) (stdGaussian E) := by
  obtain ⟨C, C0, hC⟩ := dom Q h z
  exact gauss_dom (cψ.measurable.comp (mv_meas z a σ)) C0 le_rfl fun ξ => by
    rw [zero_mul, add_zero]; exact hC a σ a0 a1 s0 s1 ξ

/-- Integration by parts in the refreshed velocity. -/
theorem mv_ibp (Q : Quad V Cv) {ψ : E × E → ℝ} (h : SC V ψ) (z : E × E) {a σ : ℝ}
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (s0 : 0 ≤ σ) (s1 : σ ≤ 1) :
    Integrable (fun ξ => fderiv ℝ ψ (mv z a σ ξ) (0, ξ)) (stdGaussian E) ∧
    ∫ ξ, fderiv ℝ ψ (mv z a σ ξ) (0, ξ) ∂stdGaussian E = σ * Um (lap ψ) z a σ := by
  let b := stdOrthonormalBasis ℝ E
  have s : ∀ i, SC V (dir (0, b i) ψ) := fun i => SC_dir Q.nonneg _ h
  have s2 : ∀ i, SC V (dir (0, b i) (dir (0, b i) ψ)) := fun i => SC_dir Q.nonneg _ (s i)
  have e : ∀ ξ, fderiv ℝ ψ (mv z a σ ξ) (0, ξ) = ∑ i, ⟪ξ, b i⟫ * dir (0, b i) ψ (mv z a σ ξ) := fun ξ => by
    have q : ((0 : E), ξ) = ∑ i, ⟪b i, ξ⟫ • ((0 : E), b i) := by
      have := congrArg (ContinuousLinearMap.inr ℝ E E) (b.sum_repr' ξ)
      rw [_root_.map_sum] at this
      simp only [map_smul] at this
      exact this.symm
    conv_lhs => rw [q]
    rw [_root_.map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, real_inner_comm]; rfl
  have dm : ∀ ξ, HasFDerivAt (mv z a σ) (σ • ContinuousLinearMap.inr ℝ E E) ξ := fun ξ => by
    have h1 : HasFDerivAt (fun ξ : E => (z.1, a • z.2) + (σ • ContinuousLinearMap.inr ℝ E E) ξ)
      (σ • ContinuousLinearMap.inr ℝ E E) ξ := ((σ • ContinuousLinearMap.inr ℝ E E).hasFDerivAt).const_add _
    have h2 : mv z a σ = fun ξ : E => (z.1, a • z.2) + (σ • ContinuousLinearMap.inr ℝ E E) ξ := by
      funext ξ
      refine Prod.ext ?_ rfl
      change z.1 = z.1 + σ • (0 : E)
      simp
    rw [h2]; exact h1
  have each : ∀ i, Integrable (fun ξ => ⟪ξ, b i⟫ * dir (0, b i) ψ (mv z a σ ξ)) (stdGaussian E) ∧
      ∫ ξ, ⟪ξ, b i⟫ * dir (0, b i) ψ (mv z a σ ξ) ∂stdGaussian E =
        σ * ∫ ξ, dir (0, b i) (dir (0, b i) ψ) (mv z a σ ξ) ∂stdGaussian E := fun i => by
    have c1 := (s i).1.continuous
    have df : ∀ ξ, HasFDerivAt (fun ξ => dir (0, b i) ψ (mv z a σ ξ))
        ((fderiv ℝ (dir (0, b i) ψ) (mv z a σ ξ)).comp (σ • ContinuousLinearMap.inr ℝ E E)) ξ := fun ξ =>
      (((s i).1.differentiable (by simp)).differentiableAt.hasFDerivAt).comp ξ (dm ξ)
    have fe : ∀ ξ, fderiv ℝ (fun ξ => dir (0, b i) ψ (mv z a σ ξ)) ξ (b i) =
        σ * dir (0, b i) (dir (0, b i) ψ) (mv z a σ ξ) := fun ξ => by
      rw [(df ξ).fderiv]
      change fderiv ℝ (dir (0, b i) ψ) (mv z a σ ξ) (σ • ((0 : E), b i)) = _
      rw [map_smul, smul_eq_mul]; rfl
    obtain ⟨C, C0, hC⟩ := dom Q (s i).slow' z
    have i0 := Um_int Q c1 (s i).slow' z a0 a1 s0 s1
    have i2 := Um_int Q (s2 i).1.continuous (s2 i).slow' z a0 a1 s0 s1
    have i1 : Integrable (fun ξ => ⟪ξ, b i⟫ * dir (0, b i) ψ (mv z a σ ξ)) (stdGaussian E) := by
      refine gauss_dom (c := 0) (d := C) ?_ le_rfl C0 fun ξ => ?_
      · exact (by fun_prop : Measurable fun ξ : E => ⟪ξ, b i⟫).mul (c1.measurable.comp (mv_meas z a σ))
      · rw [abs_mul, zero_add]
        have n1 : |⟪ξ, b i⟫| ≤ ‖ξ‖ := by
          have := abs_real_inner_le_norm ξ (b i)
          rwa [b.orthonormal.1 i, mul_one] at this
        calc _ ≤ ‖ξ‖ * (C * exp (1 / 8 * ‖ξ‖ ^ 2)) := by gcongr; exact hC a σ a0 a1 s0 s1 ξ
          _ = _ := by ring
    refine ⟨i1, ?_⟩
    rw [gauss_ibp (fun ξ => (df ξ).differentiableAt) (b i) i0 i1 (by simp only [fe]; exact i2.const_mul σ)]
    simp only [fe, integral_const_mul]
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => (each i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (each i).1, Um]
  simp only [lap]
  rw [integral_finsetSum _ fun i _ => Um_int Q (s2 i).1.continuous (s2 i).slow' z a0 a1 s0 s1, mul_sum]
  exact sum_congr rfl fun i _ => (each i).2

end growth

end RTS.KineticRefresh
