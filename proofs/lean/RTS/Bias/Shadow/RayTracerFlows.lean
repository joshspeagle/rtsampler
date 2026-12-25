import RTS.Bias.Shadow.FlowCompositionsThirdOrder
import RTS.Bias.AveragedStep.KickRapidityVector
import RTS.Dynamics.Flow.FlowInvariance
import RTS.Dynamics.GaussianEnergy.KdkGeneralStatement

/-!
# The two flows of the ray tracer (paper: `thm:shadow`, `prop:palindromic`)

`pr` is the pair of flows of `ShadowWord` for the ray tracer: the drift `x ↦ x + t u`, the kick
`u ↦ K(t c s(x)) u` with its exact Jacobian, `q = u·s`, and the energies `L(x + t u) - L(x)` and
`(D-1) log Z`. The statements of the paper are in `ShadowThm`.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal
open RTS.ShadowTaylor RTS.ShadowWord RTS.Sampler RTS.FlowSteps RTS.AvgKick

namespace RTS.ShadowDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### A kick is undone by the opposite kick -/

theorem KK_neg_left (w : E) (v : Dir E) : KK (-w) v = -KK w (-v) := by
  ext
  change kick ‖-w‖ (‖-w‖⁻¹ • -w) (v : E) = -kick ‖w‖ (‖w‖⁻¹ • w) (-(v : E))
  rw [norm_neg, smul_neg, kick, kick]
  have : Z ‖w‖ (-(‖w‖⁻¹ • w)) (v : E) = Z ‖w‖ (‖w‖⁻¹ • w) (-(v : E)) := by
    simp [Z, inner_neg_left, inner_neg_right]
  rw [this, inner_neg_right, inner_neg_left]
  module

theorem KK_neg_cancel (w : E) (u : Dir E) : KK (-w) (KK w u) = u := by
  rw [KK_neg_left, KK_neg_KK, neg_neg]

theorem ZK_neg_cancel (w : E) (u : Dir E) : ZK (-w) (KK w u) = (ZK w u)⁻¹ := by
  rw [← ZK_neg_KK]; simp [ZK, Z, inner_neg_left, inner_neg_right]

/-! ### The target -/

/-- `L` has the score `s = -∇L`, of class `C²` with a symmetric derivative. -/
structure Tgt [CompleteSpace E] (L : E → ℝ) (s : E → E) : Prop where
  grad : ∀ x, HasGradientAt L (-(s x)) x
  cd : ContDiff ℝ 2 s
  symm : ∀ x v w, ⟪fderiv ℝ s x v, w⟫ = ⟪v, fderiv ℝ s x w⟫

/-- The score is one order less smooth than `L`. -/
theorem contDiff_score [CompleteSpace E] {L : E → ℝ} {n m : WithTop ℕ∞} (h : ContDiff ℝ n L) (hm : m + 1 ≤ n) :
    ContDiff ℝ m fun x => -(gradient L x) :=
  ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp (h.fderiv_right hm)).neg

/-- The hypothesis `log π ∈ C³` gives a target. -/
theorem Tgt.of_contDiff [CompleteSpace E] {L : E → ℝ} (h : ContDiff ℝ 3 L) : Tgt L fun x => -(gradient L x) where
  grad x := by
    rw [neg_neg]
    exact (h.differentiable (by norm_num) x).hasGradientAt
  cd := contDiff_score h (by norm_num)
  symm x v w := by
    have hs : ContDiff ℝ 2 fun x => -(gradient L x) := contDiff_score h (by norm_num)
    have hf : ContDiff ℝ 2 (fderiv ℝ L) := h.fderiv_right (by norm_num)
    have e : ∀ v w, ⟪fderiv ℝ (fun x => -(gradient L x)) x v, w⟫ = -(fderiv ℝ (fderiv ℝ L) x v w) := fun v w => by
      have h1 : HasFDerivAt (fun y => ⟪-(gradient L y), w⟫)
          ((innerSL ℝ w).comp (fderiv ℝ (fun x => -(gradient L x)) x)) x := by
        have := (innerSL ℝ w).hasFDerivAt.comp x ((hs.differentiable (by norm_num)) x).hasFDerivAt
        refine this.congr_of_eventuallyEq (.of_forall fun y => ?_)
        simp [real_inner_comm]
      have h2 : HasFDerivAt (fun y => ⟪-(gradient L y), w⟫)
          (-((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ L) x))) x := by
        have := ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x
          ((hf.differentiable (by norm_num)) x).hasFDerivAt).neg
        refine this.congr_of_eventuallyEq (.of_forall fun y => ?_)
        simp [gradient, inner_neg_left]
      have := congrArg (fun T : E →L[ℝ] ℝ => T v) (h1.unique h2)
      simpa [real_inner_comm] using this
    rw [e, real_inner_comm, e]
    congr 1
    exact (h.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w

section pair
variable [FiniteDimensional ℝ E]

/-- The field `c s` of the kick, `c = 1/(D-1)`. -/
noncomputable def fld (s : E → E) (x : E) : E := (cod E : ℝ)⁻¹ • s x

omit [FiniteDimensional ℝ E] in
theorem line (x v : E) (t : ℝ) : HasDerivAt (fun t : ℝ => x + t • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add x

theorem continuous_KK {Y : Type*} [TopologicalSpace Y] {w : Y → E} {u : Y → Dir E} (hw : Continuous w)
    (hu : Continuous u) : Continuous fun y => KK (w y) (u y) := by
  have h0 : Continuous fun p : E × E => Ut p.1 p.2 := (contDiff_Ut (E := E) (n := 1)).continuous
  have h1 : Continuous fun y => (w y, (u y : E)) := by fun_prop
  have h := h0.comp h1
  simp only [Function.comp_def] at h
  have e : (fun y => Ut (w y) (u y : E)) = fun y => (KK (w y) (u y) : E) := funext fun y => Ut_dir _ _
  rw [e] at h
  exact h.subtype_mk _

/-- The kick along its arc, for the field `c s(x)`. -/
theorem kick_arc (s : E → E) (x : E) (u : Dir E) (t : ℝ) : HasDerivAt (fun t : ℝ => (KK (t • fld s x) u : E))
    ((cod E : ℝ)⁻¹ • (s x - ⟪s x, (KK (t • fld s x) u : E)⟫ • (KK (t • fld s x) u : E))) t := by
  refine (hasDerivAt_KK (fld s x) u t).congr_deriv ?_
  rw [fld, inner_smul_right, real_inner_comm]; module

variable {L : E → ℝ} {s : E → E}

/-! The functions of the pair, for a point `x` and a vector `v`. The signs are those of `s = -∇L`:
`q = u·s`, `A q = u·(∇s u)` and `B q = c |P_u s|²`. -/

noncomputable def q0 (s : E → E) (x v : E) : ℝ := ⟪s x, v⟫
noncomputable def q1 (s : E → E) (x v : E) : ℝ := ⟪fderiv ℝ s x v, v⟫
noncomputable def q2 (s : E → E) (x v : E) : ℝ := (cod E : ℝ)⁻¹ * (‖s x‖ ^ 2 - ⟪s x, v⟫ ^ 2)
noncomputable def q11 (s : E → E) (x v : E) : ℝ := ⟪fderiv ℝ (fderiv ℝ s) x v v, v⟫
noncomputable def q12 (s : E → E) (x v : E) : ℝ :=
  2 * (cod E : ℝ)⁻¹ * (⟪fderiv ℝ s x v, s x⟫ - ⟪s x, v⟫ * ⟪fderiv ℝ s x v, v⟫)
noncomputable def q22 (s : E → E) (x v : E) : ℝ :=
  -(2 * (cod E : ℝ)⁻¹ ^ 2 * ⟪s x, v⟫ * (‖s x‖ ^ 2 - ⟪s x, v⟫ ^ 2))

omit [FiniteDimensional ℝ E] in
theorem d_s (hs : ContDiff ℝ 2 s) (x v : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => s (x + t • v)) (fderiv ℝ s (x + t • v) v) t :=
  ((hs.differentiable (by norm_num)) (x + t • v)).hasFDerivAt.comp_hasDerivAt t (line x v t)

omit [FiniteDimensional ℝ E] in
theorem A_q0 (hs : ContDiff ℝ 2 s) (x v : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => q0 s (x + t • v) v) (q1 s (x + t • v) v) t := by
  refine ((d_s hs x v t).inner ℝ (hasDerivAt_const t v)).congr_deriv ?_
  rw [inner_zero_right, zero_add]; rfl

omit [FiniteDimensional ℝ E] in
theorem A_q1 (hs : ContDiff ℝ 2 s) (x v : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => q1 s (x + t • v) v) (q11 s (x + t • v) v) t := by
  have hS : ContDiff ℝ 1 (fderiv ℝ s) := hs.fderiv_right (by norm_num)
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ s (x + t • v)) (fderiv ℝ (fderiv ℝ s) (x + t • v) v) t :=
    ((hS.differentiable (by norm_num)) (x + t • v)).hasFDerivAt.comp_hasDerivAt t (line x v t)
  have h2 := h1.clm_apply (hasDerivAt_const t v)
  refine (h2.inner ℝ (hasDerivAt_const t v)).congr_deriv ?_
  rw [inner_zero_right, zero_add, map_zero, add_zero]; rfl

theorem A_q2 (hs : ContDiff ℝ 2 s) (x v : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => q2 s (x + t • v) v) (q12 s (x + t • v) v) t := by
  have h1 := d_s hs x v t
  have h2 := h1.inner ℝ (hasDerivAt_const t v)
  refine ((h1.norm_sq.fun_sub (h2.fun_pow 2)).const_mul (cod E : ℝ)⁻¹).congr_deriv ?_
  rw [q12, inner_zero_right, zero_add, real_inner_comm (s (x + t • v))]
  push_cast; ring

theorem B_q0 (x : E) (u : Dir E) (t : ℝ) : HasDerivAt (fun t : ℝ => q0 s x (KK (t • fld s x) u : E))
    (q2 s x (KK (t • fld s x) u : E)) t := by
  refine ((hasDerivAt_const t (s x)).inner ℝ (kick_arc s x u t)).congr_deriv ?_
  rw [q2, inner_zero_left, add_zero, inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

theorem B_q1 (hS : ∀ x v w, ⟪fderiv ℝ s x v, w⟫ = ⟪v, fderiv ℝ s x w⟫) (x : E) (u : Dir E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => q1 s x (KK (t • fld s x) u : E)) (q12 s x (KK (t • fld s x) u : E)) t := by
  have h1 := kick_arc s x u t
  have h2 := (fderiv ℝ s x).hasFDerivAt.comp_hasDerivAt t h1
  refine (h2.inner ℝ h1).congr_deriv ?_
  rw [q12, map_smul, map_sub, map_smul, Function.comp_apply]
  set k : E := (KK (t • fld s x) u : E)
  have e : ⟪fderiv ℝ s x (s x), k⟫ = ⟪fderiv ℝ s x k, s x⟫ := by rw [hS, real_inner_comm]
  simp only [inner_smul_right, inner_sub_right, real_inner_smul_left, inner_sub_left, e]
  ring

theorem B_q2 (x : E) (u : Dir E) (t : ℝ) : HasDerivAt (fun t : ℝ => q2 s x (KK (t • fld s x) u : E))
    (q22 s x (KK (t • fld s x) u : E)) t := by
  have h1 := B_q0 (s := s) x u t
  refine (((h1.fun_pow 2).const_sub (‖s x‖ ^ 2)).const_mul (cod E : ℝ)⁻¹).congr_deriv ?_
  rw [q22, q2, q0]
  push_cast; ring

omit [FiniteDimensional ℝ E] in
theorem c_q11 (hs : ContDiff ℝ 2 s) : Continuous fun z : Phase E => q11 s z.1 z.2 := by
  have hS : ContDiff ℝ 1 (fderiv ℝ s) := hs.fderiv_right (by norm_num)
  have hSS : Continuous (fderiv ℝ (fderiv ℝ s)) := hS.continuous_fderiv (by norm_num)
  have hu : Continuous fun z : Phase E => (z.2 : E) := by fun_prop
  exact (((hSS.comp continuous_fst).clm_apply hu).clm_apply hu).inner hu

theorem c_q12 (hs : ContDiff ℝ 2 s) : Continuous fun z : Phase E => q12 s z.1 z.2 := by
  have hS : Continuous (fderiv ℝ s) := hs.continuous_fderiv (by norm_num)
  have hu : Continuous fun z : Phase E => (z.2 : E) := by fun_prop
  have h0 : Continuous fun z : Phase E => s z.1 := hs.continuous.comp continuous_fst
  have hSu : Continuous fun z : Phase E => fderiv ℝ s z.1 z.2 := (hS.comp continuous_fst).clm_apply hu
  exact continuous_const.mul ((hSu.inner h0).sub ((h0.inner hu).mul (hSu.inner hu)))

theorem c_q22 (hs : ContDiff ℝ 2 s) : Continuous fun z : Phase E => q22 s z.1 z.2 := by
  have hu : Continuous fun z : Phase E => (z.2 : E) := by fun_prop
  have h0 : Continuous fun z : Phase E => s z.1 := hs.continuous.comp continuous_fst
  exact ((continuous_const.mul (h0.inner hu)).mul ((h0.norm.pow 2).sub ((h0.inner hu).pow 2))).neg

theorem d_GA (h : Tgt L s) (x v : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => L (x + t • v) - L x) (-q0 s (x + t • v) v) t := by
  refine (((h.grad _).hasFDerivAt.comp_hasDerivAt t (line x v t)).sub_const (L x)).congr_deriv ?_
  rw [InnerProductSpace.toDual_apply_apply, inner_neg_left]; rfl

theorem d_GB (hc : (cod E : ℝ) ≠ 0) (x : E) (u : Dir E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => cod E * log (ZK (t • fld s x) u)) (q0 s x (KK (t • fld s x) u : E)) t := by
  refine ((hasDerivAt_log_ZK (fld s x) u t).const_mul (cod E : ℝ)).congr_deriv ?_
  rw [fld, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, real_inner_comm]; rfl

theorem c_B (hs : ContDiff ℝ 2 s) : Continuous fun p : ℝ × Phase E => (p.2.1, KK (p.1 • fld s p.2.1) p.2.2) := by
  refine Continuous.prodMk (by fun_prop) (continuous_KK ?_ (by fun_prop))
  have : Continuous (fld s) := hs.continuous.const_smul _
  exact continuous_fst.smul (this.comp (continuous_fst.comp continuous_snd))

/-- The ray tracer as a pair of flows. -/
noncomputable def pr (h : Tgt L s) (hc : (cod E : ℝ) ≠ 0) : Pair (Phase E) where
  A t z := (z.1 + t • (z.2 : E), z.2)
  B t z := (z.1, KK (t • fld s z.1) z.2)
  GA t z := L (z.1 + t • (z.2 : E)) - L z.1
  GB t z := cod E * log (ZK (t • fld s z.1) z.2)
  q z := q0 s z.1 z.2
  qA z := q1 s z.1 z.2
  qB z := q2 s z.1 z.2
  qAA z := q11 s z.1 z.2
  qAB z := q12 s z.1 z.2
  qBB z := q22 s z.1 z.2
  contA := by fun_prop
  contB := c_B h.cd
  A0 z := by simp
  B0 z := by simp [KK_zero]
  An t z := by simp
  Bn t z := by simp only [neg_smul, KK_neg_cancel]
  GA0 z := by simp
  GB0 z := by simp [ZK, Z]
  GAn t z := by simp
  GBn t z := by simp only [neg_smul, ZK_neg_cancel, log_inv, mul_neg]
  dGA z t := d_GA h z.1 z.2 t
  dGB z t := d_GB hc z.1 z.2 t
  Aq z t := A_q0 h.cd z.1 z.2 t
  AqA z t := A_q1 h.cd z.1 z.2 t
  AqB z t := A_q2 h.cd z.1 z.2 t
  Bq z t := B_q0 z.1 z.2 t
  BqA z t := B_q1 h.symm z.1 z.2 t
  BqB z t := B_q2 z.1 z.2 t
  cAA := c_q11 h.cd
  cAB := c_q12 h.cd
  cBB := c_q22 h.cd

end pair

end RTS.ShadowDensity
