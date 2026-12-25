import RTS.Models.PoissonModels.ModelTargetIntegrals
import RTS.Directional.MiniBatchStep.RefreshThirdOrder

/-!
# The refresh of the velocity for potentials of any growth (paper: `thm:models`)

`KineticRefresh.Quad` asks that the weight `V` grows at most like a square. The energy `L(x) + |v|²` of a model does not, because
`L` may grow like any power or like an exponential. The refresh moves the velocity only, so it is enough that `V` grows at most
like a square in the velocity (`Vel`). `refresh_expands` is the expansion of the refresh under this weaker condition. The proofs
are those of `KineticRefresh` and `RefreshExpansion`, whose statements follow from the ones here by `of_quad`.

The modules `MdlRun*` prove `thm:models` for Algorithm 2 with a check, which goes back to a fixed state when `M(x) + |v|² > l h`:
* `MdlRunVel` (refresh), `MdlRunAlg` (means of the terms of the expansion), `MdlRunBatch` (scores of the data points and batch noise);
* `MdlRunLevel`, `MdlRunRegion`, `MdlRunRadius` (the region of the check and its level);
* `MdlRunReset`, `MdlRunChain`, `MdlRunExpand` (the chain with the check and the expansion of one step);
* `MdlRunWeight`, `MdlRunDrift`, `MdlRunFall`, `MdlRunLaw` (energy, drift, stationary law);
* `MdlRunBias`, `MdlRunKit`, `MdlRunAve`, `MdlRunRich` (bias, averages, two step sizes);
* `MdlRunSame` (runs with and without the check), `MdlRunMain` (statement and proof for a general check), `MdlRun` (the theorem);
* `MdlRunCor` (the algorithm without the check);
* `MdlRunGrow` (scores of exponential growth), with the instances `MdlRunLin` (scores of linear growth), `MdlRunEx` (networks,
  hierarchical models, Poisson regression) and `MdlRunNoise` (unknown noise levels, half-normal scales).
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MdlRunVel

open DerivNorm hiding ca
open ChainPoisson ChainGenerator StepExpansion CurveTaylor RandomStep GaussIBP StepBias
open KineticRefresh (Quad mv velF lap gO SC_dir lin_le mv_meas gauss_dom Um)
open RefreshExpansion (ca cs ca_mem cs_mem cs_pos cs_mono cs_sq ca_deriv cs_deriv Ot Ot_zero gain_open refresh mv_meas2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {Cv γ : ℝ}

/-- `V` is nonnegative, grows at most like a square in the velocity, and controls the velocity. -/
structure Vel (V : E × E → ℝ) (Cv : ℝ) : Prop where
  cont : Continuous V
  nonneg : ∀ z, 0 ≤ V z
  C0 : 0 ≤ Cv
  slow : ∀ (z : E × E) (u : E), V (z + (0, u)) ≤ 2 * V z + Cv * (1 + ‖u‖ ^ 2)
  vel : ∀ z, ‖z.2‖ ^ 2 ≤ Cv * (1 + V z)

theorem Vel.of_quad (Q : Quad V Cv) : Vel V Cv :=
  ⟨Q.cont, Q.nonneg, Q.C0, fun z u => by simpa [Prod.norm_def] using Q.slow z (0, u), Q.vel⟩

/-- The energy of a potential `L ≥ 1`. -/
theorem vel_Nm {L : E → ℝ} (cL : Continuous L) (one : ∀ x, 1 ≤ L x) : Vel (MdlDefs.Nm L) 2 := by
  refine ⟨by unfold MdlDefs.Nm; fun_prop, fun z => MdlCutLaw.Nm_nonneg one z, by norm_num, fun z u => ?_, fun z => ?_⟩
  · have a : ‖z.2 + u‖ ^ 2 ≤ 2 * ‖z.2‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z.2 u) 2
      nlinarith [sq_nonneg (‖z.2‖ - ‖u‖)]
    have b := one z.1
    simp only [MdlDefs.Nm, Prod.fst_add, Prod.snd_add, add_zero]
    linarith
  · have b := one z.1
    unfold MdlDefs.Nm; linarith [sq_nonneg ‖z.2‖]

variable [FiniteDimensional ℝ E]

theorem SC_vel (Q : Vel V Cv) : SC V (velF : E × E → E × E) := by
  have : SC V fun z => ((ContinuousLinearMap.inr ℝ E E).comp (ContinuousLinearMap.snd ℝ E E)) z := by
    refine SC_linear Q.nonneg _ (slow_sq Q.nonneg Q.C0 fun z => ?_)
    have : ‖((ContinuousLinearMap.inr ℝ E E).comp (ContinuousLinearMap.snd ℝ E E)) z‖ = ‖z.2‖ := by
      change ‖((0 : E), z.2)‖ = _
      simp [Prod.norm_def]
    rw [this]; exact Q.vel z
  exact this

theorem test_gO (Q : Vel V Cv) {Γ : Set E} (γ : ℝ) {ψ : E × E → ℝ} (h : Test V Γ ψ) :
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

/-- Slow functions of the refreshed state are dominated by `C exp (|ξ|²/8)`. -/
theorem dom (Q : Vel V Cv) {f : E × E → ℝ} (hf : Slow V f) (z : E × E) : ∃ C, 0 ≤ C ∧ ∀ a σ : ℝ,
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
  have n : ‖(a - 1) • z.2 + σ • ξ‖ ^ 2 ≤ 2 * ‖z.2‖ ^ 2 + 2 * ‖ξ‖ ^ 2 := by
    have h : ‖(a - 1) • z.2 + σ • ξ‖ ≤ ‖z.2‖ + ‖ξ‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg s0]; exact mul_le_of_le_one_left (norm_nonneg _) s1
    calc _ ≤ (‖z.2‖ + ‖ξ‖) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (‖z.2‖ - ‖ξ‖)]
  have s := (Q.slow z ((a - 1) • z.2 + σ • ξ)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl n) C0))
  rw [← e] at s
  have t := mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ 1 / (16 * Cv + 16))
  have u : 1 / (16 * Cv + 16) * (Cv * (2 * ‖ξ‖ ^ 2)) ≤ 1 / 8 * ‖ξ‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖ξ‖, mul_nonneg C0 (sq_nonneg ‖ξ‖)]
  linarith

omit [FiniteDimensional ℝ E] in
/-- The growth of `V` over the refresh. -/
theorem V_mv (Q : Vel V Cv) (z : E × E) {a σ : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (s0 : 0 ≤ σ) (s1 : σ ≤ 1)
    (ξ : E) : V (mv z a σ ξ) ≤ (2 + 2 * Cv ^ 2) * V z + (Cv + 2 * Cv ^ 2) + 2 * Cv * ‖ξ‖ ^ 2 := by
  have C0 := Q.C0
  have e : mv z a σ ξ = z + (0, (a - 1) • z.2 + σ • ξ) := by
    refine Prod.ext (add_zero _).symm ?_
    change a • z.2 + σ • ξ = z.2 + ((a - 1) • z.2 + σ • ξ)
    module
  have n : ‖(a - 1) • z.2 + σ • ξ‖ ^ 2 ≤ 2 * ‖z.2‖ ^ 2 + 2 * ‖ξ‖ ^ 2 := by
    have h : ‖(a - 1) • z.2 + σ • ξ‖ ≤ ‖z.2‖ + ‖ξ‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg s0]; exact mul_le_of_le_one_left (norm_nonneg _) s1
    calc _ ≤ (‖z.2‖ + ‖ξ‖) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (‖z.2‖ - ‖ξ‖)]
  have s := Q.slow z ((a - 1) • z.2 + σ • ξ)
  rw [← e] at s
  have v := Q.vel z
  have m := mul_le_mul_of_nonneg_left (n.trans (add_le_add (mul_le_mul_of_nonneg_left v two_pos.le) le_rfl)) C0
  linarith

variable [MeasurableSpace E] [BorelSpace E]

theorem Um_int (Q : Vel V Cv) {ψ : E × E → ℝ} (cψ : Continuous ψ) (h : Slow V ψ) (z : E × E) {a σ : ℝ}
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (s0 : 0 ≤ σ) (s1 : σ ≤ 1) :
    Integrable (fun ξ => ψ (mv z a σ ξ)) (stdGaussian E) := by
  obtain ⟨C, C0, hC⟩ := dom Q h z
  exact gauss_dom (cψ.measurable.comp (mv_meas z a σ)) C0 le_rfl fun ξ => by
    rw [zero_mul, add_zero]; exact hC a σ a0 a1 s0 s1 ξ

/-- Integration by parts in the refreshed velocity. -/
theorem mv_ibp (Q : Vel V Cv) {ψ : E × E → ℝ} (h : SC V ψ) (z : E × E) {a σ : ℝ}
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

/-- The weight integrates over the refresh, uniformly in the coefficients. -/
theorem weight (Q : Vel V Cv) {θ : ℝ} (hθ : 0 < θ) : ∃ η A, 0 < η ∧ 0 ≤ A ∧ ∀ a σ : ℝ,
    0 ≤ a → a ≤ 1 → 0 ≤ σ → σ ≤ 1 → ∀ z : E × E,
    ∫⁻ ξ, ENNReal.ofReal (exp (η * V (mv z a σ ξ))) ∂stdGaussian E ≤ ENNReal.ofReal (A * exp (θ * V z)) := by
  have C0 := Q.C0
  let η := min (θ / (2 + 2 * Cv ^ 2)) (1 / (8 * Cv + 8))
  have η0 : 0 < η := lt_min (by positivity) (by positivity)
  have h1 : η * (2 + 2 * Cv ^ 2) ≤ θ := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_left _ _
  have h2 : η * (2 * Cv) ≤ 1 / 4 := by
    have := (le_div_iff₀ (by positivity : 0 < 8 * Cv + 8)).mp (min_le_right (θ / (2 + 2 * Cv ^ 2)) (1 / (8 * Cv + 8)))
    change η * (8 * Cv + 8) ≤ 1 at this
    nlinarith
  let I := ∫ ξ : E, exp (1 / 4 * ‖ξ‖ ^ 2) ∂stdGaussian E
  have I0 : 0 ≤ I := integral_nonneg fun _ => (exp_pos _).le
  have eI : ∫⁻ ξ : E, ENNReal.ofReal (exp (1 / 4 * ‖ξ‖ ^ 2)) ∂stdGaussian E = ENNReal.ofReal I :=
    (ofReal_integral_eq_lintegral_ofReal exp_sq_int (.of_forall fun _ => (exp_pos _).le)).symm
  refine ⟨η, exp (η * (Cv + 2 * Cv ^ 2)) * I, η0, by positivity, fun a σ a0 a1 s0 s1 z => ?_⟩
  let c := exp (η * (Cv + 2 * Cv ^ 2)) * exp (θ * V z)
  calc _ ≤ ∫⁻ ξ : E, ENNReal.ofReal c * ENNReal.ofReal (exp (1 / 4 * ‖ξ‖ ^ 2)) ∂stdGaussian E := by
        refine lintegral_mono fun ξ => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [c]
        rw [← exp_add, ← exp_add]
        refine exp_le_exp.mpr ?_
        have v := mul_le_mul_of_nonneg_left (V_mv Q z a0 a1 s0 s1 ξ) η0.le
        have w1 := mul_le_mul_of_nonneg_right h1 (Q.nonneg z)
        have w2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖ξ‖)
        linarith
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, eI, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; simp only [c]; ring

/-- Slow functions stay slow, uniformly in the coefficients. -/
theorem Um_slow (Q : Vel V Cv) {f : E × E → ℝ} (hf : Slow V f) {θ : ℝ} (hθ : 0 < θ) :
    ∃ A, 0 ≤ A ∧ ∀ a σ : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ σ → σ ≤ 1 → ∀ z, |Um f z a σ| ≤ A * exp (θ * V z) := by
  obtain ⟨η, A, η0, A0, hA⟩ := weight (E := E) Q hθ
  obtain ⟨B, B0, hB⟩ := hf η η0
  refine ⟨B * A, by positivity, fun a σ a0 a1 s0 s1 z => ?_⟩
  refine (norm_integral_le_lintegral_norm (μ := stdGaussian E) (fun ξ => f (mv z a σ ξ))).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  calc _ ≤ ∫⁻ ξ, ENNReal.ofReal B * ENNReal.ofReal (exp (η * V (mv z a σ ξ))) ∂stdGaussian E := by
        refine lintegral_mono fun ξ => ?_
        rw [← ENNReal.ofReal_mul B0]; exact ENNReal.ofReal_le_ofReal (hB _)
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal (A * exp (θ * V z)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr; exact hA a σ a0 a1 s0 s1 z
    _ = _ := by rw [← ENNReal.ofReal_mul B0]; congr 1; ring

theorem Ot_cont (Q : Vel V Cv) (g : 0 < γ) {ψ : E × E → ℝ} (h : SC V ψ) (z : E × E) {t : ℝ} :
    ContinuousOn (Ot γ ψ z) (Set.Icc 0 t) := by
  obtain ⟨C, C0, hC⟩ := dom Q h.slow' z
  have cψ := h.1.continuous
  have ce : Integrable (fun ξ : E => C * exp (1 / 8 * ‖ξ‖ ^ 2)) (stdGaussian E) :=
    gauss_dom (c := C) (d := 0) (by fun_prop) C0 le_rfl fun ξ => by
      rw [zero_mul, add_zero, abs_of_nonneg (by positivity)]
  intro u hu
  refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun ξ => C * exp (1 / 8 * ‖ξ‖ ^ 2))
    (.of_forall fun w => (cψ.measurable.comp (mv_meas z _ _)).aestronglyMeasurable) ?_ ce
    (.of_forall fun ξ => ?_)
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact .of_forall fun ξ => hC _ _ (ca_mem g hw.1).1 (ca_mem g hw.1).2 (cs_mem γ w).1 (cs_mem γ w).2 ξ
  · have : Continuous fun w : ℝ => ψ (mv z (ca γ w) (cs γ w) ξ) := by
      unfold mv ca cs; fun_prop
    exact this.continuousWithinAt

/-- **The refresh solves the heat flow of its generator.** -/
theorem Ot_deriv (Q : Vel V Cv) (g : 0 < γ) {ψ : E × E → ℝ} (h : SC V ψ) (z : E × E) {t : ℝ}
    (ht : 0 < t) : HasDerivAt (Ot γ ψ z) (Ot γ (gO γ ψ) z t) t := by
  have cψ := h.1.continuous
  have dψ : Differentiable ℝ ψ := h.1.differentiable (by simp)
  have cD : Continuous (fderiv ℝ ψ) := h.fderiv.1.continuous
  let r : ℝ → ℝ := fun u => γ * ca γ u ^ 2 / cs γ u
  let F' : ℝ → E → ℝ := fun u ξ =>
    fderiv ℝ ψ (mv z (ca γ u) (cs γ u) ξ) (0, (-γ * ca γ u) • z.2 + r u • ξ)
  obtain ⟨C, C0, hC⟩ := dom Q h.fderiv.slow z
  let κ := γ / cs γ (t / 2)
  have p2 := cs_pos g (half_pos ht)
  have κ0 : 0 ≤ κ := by positivity
  have mF' : ∀ u, Measurable (F' u) := fun u => by
    have a1 : Continuous fun ξ : E => mv z (ca γ u) (cs γ u) ξ := by unfold mv; fun_prop
    have a2 : Continuous fun ξ : E => ((0 : E), (-γ * ca γ u) • z.2 + r u • ξ) := by fun_prop
    exact ((cD.comp a1).clm_apply a2).measurable
  let bd : E → ℝ := fun ξ => (C * (γ * ‖z.2‖) + C * κ * ‖ξ‖) * exp (1 / 8 * ‖ξ‖ ^ 2)
  have ibd : Integrable bd (stdGaussian E) :=
    gauss_dom (c := C * (γ * ‖z.2‖)) (d := C * κ) (by fun_prop) (by positivity) (by positivity) fun ξ => by
      rw [abs_of_nonneg (by positivity)]
  have hs : Set.Ioi (t / 2) ∈ 𝓝 t := Ioi_mem_nhds (by linarith)
  have hb : ∀ ξ, ∀ u ∈ Set.Ioi (t / 2), ‖F' u ξ‖ ≤ bd ξ := fun ξ u hu => by
    have u0 : 0 < u := (half_pos ht).trans hu
    have cu := ca_mem g u0.le
    have n1 : ‖((0 : E), (-γ * ca γ u) • z.2 + r u • ξ)‖ ≤ γ * ‖z.2‖ + κ * ‖ξ‖ := by
      have : ‖((0 : E), (-γ * ca γ u) • z.2 + r u • ξ)‖ = ‖(-γ * ca γ u) • z.2 + r u • ξ‖ := by
        simp [Prod.norm_def]
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos g, abs_of_nonneg cu.1]
        gcongr; exact mul_le_of_le_one_right g.le cu.2
      · have pu := cs_pos g u0
        have r0 : 0 ≤ r u := by positivity
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg r0]
        gcongr
        exact div_le_div₀ g.le (mul_le_of_le_one_right g.le (pow_le_one₀ cu.1 cu.2)) p2
          (cs_mono g (le_of_lt hu))
    have n2 := (le_abs_self _).trans (hC _ _ cu.1 cu.2 (cs_mem γ u).1 (cs_mem γ u).2 ξ)
    calc _ ≤ ‖fderiv ℝ ψ (mv z (ca γ u) (cs γ u) ξ)‖ * ‖((0 : E), (-γ * ca γ u) • z.2 + r u • ξ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * exp (1 / 8 * ‖ξ‖ ^ 2) * (γ * ‖z.2‖ + κ * ‖ξ‖) := by gcongr
      _ = _ := by simp only [bd]; ring
  have hd : ∀ ξ, ∀ u ∈ Set.Ioi (t / 2),
      HasDerivAt (fun u => ψ (mv z (ca γ u) (cs γ u) ξ)) (F' u ξ) u := fun ξ u hu => by
    have u0 : 0 < u := (half_pos ht).trans hu
    have k : HasDerivAt (fun u => mv z (ca γ u) (cs γ u) ξ) (0, (-γ * ca γ u) • z.2 + r u • ξ) u :=
      (hasDerivAt_const u z.1).prodMk (((ca_deriv γ u).smul_const z.2).add ((cs_deriv g u0).smul_const ξ))
    exact (dψ _).hasFDerivAt.comp_hasDerivAt u k
  have ct := ca_mem g ht.le
  have st := cs_mem γ t
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGaussian E)
    (F := fun u ξ => ψ (mv z (ca γ u) (cs γ u) ξ)) (F' := F') (bound := bd) hs
    (.of_forall fun w => (cψ.measurable.comp (mv_meas z _ _)).aestronglyMeasurable)
    (Um_int Q cψ h.slow' z ct.1 ct.2 st.1 st.2) (mF' t).aestronglyMeasurable
    (.of_forall hb) ibd (.of_forall hd)).2
  refine key.congr_deriv ?_
  -- identify the derivative
  obtain ⟨j1, e1⟩ := mv_ibp Q h z ct.1 ct.2 st.1 st.2
  have pt := cs_pos g ht
  have sl : SC V (lap ψ) := SC.sum _ Q.nonneg fun i _ => SC_dir Q.nonneg _ (SC_dir Q.nonneg _ h)
  have sv : SC V (along velF ψ) := h.along (SC_vel Q)
  have i1 := Um_int Q sl.1.continuous sl.slow' z ct.1 ct.2 st.1 st.2
  have i2 := Um_int Q sv.1.continuous sv.slow' z ct.1 ct.2 st.1 st.2
  -- `D ψ (0, a v + σ ξ)` splits
  have sp : ∀ ξ, along velF ψ (mv z (ca γ t) (cs γ t) ξ) =
      ca γ t * fderiv ℝ ψ (mv z (ca γ t) (cs γ t) ξ) (0, z.2) +
        cs γ t * fderiv ℝ ψ (mv z (ca γ t) (cs γ t) ξ) (0, ξ) := fun ξ => by
    have : velF (mv z (ca γ t) (cs γ t) ξ) = ca γ t • ((0 : E), z.2) + cs γ t • ((0 : E), ξ) := by
      simp [velF, mv]
    rw [along, this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have fe : ∀ ξ, F' t ξ = -γ * along velF ψ (mv z (ca γ t) (cs γ t) ξ) +
      (r t + γ * cs γ t) * fderiv ℝ ψ (mv z (ca γ t) (cs γ t) ξ) (0, ξ) := fun ξ => by
    have : ((0 : E), (-γ * ca γ t) • z.2 + r t • ξ) = (-γ * ca γ t) • ((0 : E), z.2) + r t • ((0 : E), ξ) := by
      simp
    simp only [F']
    rw [this, map_add, map_smul, map_smul, sp]; simp only [smul_eq_mul]; ring
  have ec : (r t + γ * cs γ t) * cs γ t = γ := by
    have := cs_sq g ht.le
    simp only [r]; field_simp; nlinarith
  calc ∫ ξ, F' t ξ ∂stdGaussian E = -γ * Um (along velF ψ) z (ca γ t) (cs γ t) +
        (r t + γ * cs γ t) * (cs γ t * Um (lap ψ) z (ca γ t) (cs γ t)) := by
        simp only [fe]
        rw [integral_add (i2.const_mul _) (j1.const_mul _), integral_const_mul, integral_const_mul, e1]; rfl
    _ = γ * Um (lap ψ) z (ca γ t) (cs γ t) + -γ * Um (along velF ψ) z (ca γ t) (cs γ t) := by
        rw [← mul_assoc, ec]; ring
    _ = _ := by
        simp only [Ot, Um, gO, smul_eq_mul]
        rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]

/-- **Expansion of the refresh.** -/
theorem refresh_expands (Q : Vel V Cv) (g : 0 < γ) (Γ : Set E) {h₀ : ℝ} :
    Expands V Γ h₀ (refresh E γ) (gO γ) (fun φ z => (1 / 2 : ℝ) • gO γ (gO γ φ) z)
      (fun φ z => (1 / 6 : ℝ) • gO γ (gO γ (gO γ φ)) z) := by
  have smulT : ∀ {f : E × E → ℝ} (c : ℝ), Test V Γ f → Test V Γ fun z => c • f z :=
    fun c hf => ⟨hf.1.smul c, fun a ha z => by simp only [hf.2 a ha z]⟩
  have mV : Measurable V := Q.cont.measurable
  refine ⟨fun θ hθ => ?_, fun φ hφ => test_gO Q γ hφ,
    fun φ hφ => smulT _ (test_gO Q γ (test_gO Q γ hφ)),
    fun φ hφ => smulT _ (test_gO Q γ (test_gO Q γ (test_gO Q γ hφ))), fun φ hφ θ hθ => ?_⟩
  · obtain ⟨η, A, η0, A0, hA⟩ := weight (E := E) Q hθ
    refine ⟨η, A, η0, A0, fun h h0 _ z => ?_⟩
    rw [refresh, lint_rk (mv_meas2 _ _) (by fun_prop)]
    exact hA _ _ (ca_mem g h0.le).1 (ca_mem g h0.le).2 (cs_mem γ h).1 (cs_mem γ h).2 z
  · have t1 := test_gO Q γ hφ
    have t2 := test_gO Q γ t1
    have t3 := test_gO Q γ t2
    have t4 := test_gO Q γ t3
    obtain ⟨A, A0, hA⟩ := Um_slow Q t4.1.slow' hθ
    refine ⟨A, A0, fun h h0 _ z => ?_⟩
    let C := A * exp (θ * V z)
    have C0 : 0 ≤ C := by positivity
    have b4 : ∀ u, 0 ≤ u → |Ot γ (gO γ (gO γ (gO γ (gO γ φ)))) z u| ≤ C := fun u u0 =>
      hA _ _ (ca_mem g u0).1 (ca_mem g u0).2 (cs_mem γ u).1 (cs_mem γ u).2 z
    obtain ⟨x0, e0⟩ : ∃ x, x = φ z := ⟨_, rfl⟩
    obtain ⟨x1, e1⟩ : ∃ x, x = gO γ φ z := ⟨_, rfl⟩
    obtain ⟨x2, e2⟩ : ∃ x, x = gO γ (gO γ φ) z := ⟨_, rfl⟩
    obtain ⟨x3, e3⟩ : ∃ x, x = gO γ (gO γ (gO γ φ)) z := ⟨_, rfl⟩
    have s3 : ∀ u, 0 ≤ u → |Ot γ (gO γ (gO γ (gO γ φ))) z u - x3| ≤ C * u ^ 1 := fun u u0 =>
      gain_open (p := fun _ => x3) (p' := fun _ => 0) 0 u0 C0 (Ot_cont Q g t3.1 z)
        (fun w w0 => Ot_deriv Q g t3.1 z w0) (fun w => hasDerivAt_const w x3) (by rw [Ot_zero, e3])
        fun w hw => by rw [sub_zero, pow_zero, mul_one]; exact b4 w hw.1
    have s2 : ∀ u, 0 ≤ u → |Ot γ (gO γ (gO γ φ)) z u - (x2 + u * x3)| ≤ C * u ^ 2 := fun u u0 =>
      gain_open (p := fun u => x2 + u * x3) (p' := fun _ => x3) 1 u0 C0 (Ot_cont Q g t2.1 z)
        (fun w w0 => Ot_deriv Q g t2.1 z w0)
        (fun w => (((hasDerivAt_id' w).mul_const x3).const_add x2).congr_deriv (one_mul _))
        (by rw [Ot_zero, e2]; ring) fun w hw => s3 w hw.1
    have q2 : ∀ w : ℝ, HasDerivAt (fun u : ℝ => u ^ 2) (2 * w) w := fun w => by simpa using hasDerivAt_pow 2 w
    have q3 : ∀ w : ℝ, HasDerivAt (fun u : ℝ => u ^ 3) (3 * w ^ 2) w := fun w => by
      simpa using hasDerivAt_pow 3 w
    have s1 : ∀ u, 0 ≤ u → |Ot γ (gO γ φ) z u - (x1 + u * x2 + u ^ 2 * (1 / 2 * x3))| ≤ C * u ^ 3 :=
      fun u u0 => gain_open (p := fun u => x1 + u * x2 + u ^ 2 * (1 / 2 * x3)) (p' := fun u => x2 + u * x3)
        2 u0 C0 (Ot_cont Q g t1.1 z) (fun w w0 => Ot_deriv Q g t1.1 z w0)
        (fun w => ((((hasDerivAt_id' w).mul_const x2).const_add x1).add
          ((q2 w).mul_const (1 / 2 * x3))).congr_deriv (by ring))
        (by rw [Ot_zero, e1]; ring) fun w hw => s2 w hw.1
    have s0 := gain_open (p := fun u => x0 + u * x1 + u ^ 2 * (1 / 2 * x2) + u ^ 3 * (1 / 6 * x3))
      (p' := fun u => x1 + u * x2 + u ^ 2 * (1 / 2 * x3)) 3 h0.le C0 (Ot_cont Q g hφ.1 z)
      (fun w w0 => Ot_deriv Q g hφ.1 z w0)
      (fun w => (((((hasDerivAt_id' w).mul_const x1).const_add x0).add
        ((q2 w).mul_const (1 / 2 * x2))).add ((q3 w).mul_const (1 / 6 * x3))).congr_deriv (by ring))
      (by rw [Ot_zero, e0]; ring) fun w hw => s1 w hw.1
    have ea : act (refresh E γ h) φ z = Ot γ φ z h := by
      rw [act, refresh, int_rk (mv_meas2 _ _) hφ.1.1.continuous.measurable]; rfl
    beta_reduce
    rw [ea, ← e0, ← e1, ← e2, ← e3]
    calc _ = |Ot γ φ z h - (x0 + h * x1 + h ^ 2 * (1 / 2 * x2) + h ^ 3 * (1 / 6 * x3))| := by
          simp only [smul_eq_mul]
      _ ≤ C * h ^ 4 := s0
      _ = _ := by simp only [C]; ring

end RTS.MdlRunVel
