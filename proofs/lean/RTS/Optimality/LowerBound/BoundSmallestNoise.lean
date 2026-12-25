import RTS.Optimality.LowerBound.BoundValue
import RTS.Accuracy.TwoSided.TwoSidedFrictionMatrix
import RTS.Accuracy.Blocks.BlockPoisson

/-!
# The value of the information bound is the smallest noise along a field (paper: `thm:optimal`)

The covariance `Σ(x)` of the errors of the scores depends on the position, and `P(x)` is its inverse (`Cov`). The target is `π ∝ exp (-U)`
in class (b), with the score `s`. `val U f P` is the supremum of `Cov_π (f, ψ)² / E_π [∇ψ · Σ⁻¹ ∇ψ]` over the smooth functions `ψ` with
compact support, the constant of the information bound. It is related to the fields `X(x)` with `∇ · X + s · X = f - E_π f`:

* `le_noise`: `val U f P ≤ E_π [X · Σ X]` for every such field.
* `le_energy`: `val U f P ≤ E [∇_v φ · Σ ∇_v φ]` for the solution `φ` of the kinetic Poisson equation with any friction matrix.
* `field`: for every `ε > 0` there is such a field in the class `𝒮` with `E_π [X · Σ X] ≤ val U f P + ε`.

For the last statement let `ψ` be close to the supremum and normalized. The field `Σ⁻¹ ∇ψ` misses the equation by a small amount, and the
gradient of the solution of an ordinary Poisson equation corrects it. No Hilbert space is completed.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.OptField

open DerivNorm StepExpansion StepSplitting ExplGrad ExplNoise HypoBoch DuoMatrix InfoValue InfoCutoff
open GrowExpand (Nz)
open ExplSize (quadN)
open OverDeriv (Cx)
open CurveTaylor (dir)
open CutSharp (BD)
open ChainGenerator (gen)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A covariance that depends on the position.** `S x` is the covariance and `P x` its inverse. The eigenvalues of `S x` lie between `g₀`
and `Λ`. -/
structure Cov (S P : E → E →L[ℝ] E) (g₀ Λ : ℝ) : Prop where
  g0 : 0 < g₀
  bS : BD S
  smooth : ContDiff ℝ ∞ P
  sym : ∀ x a b, ⟪a, S x b⟫ = ⟪b, S x a⟫
  lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, S x a⟫
  hi : ∀ x, ‖S x‖ ≤ Λ
  inv : ∀ x a, S x (P x a) = a

namespace Cov
variable {S P : E → E →L[ℝ] E} {g₀ Λ : ℝ} (C : Cov S P g₀ Λ)
include C

theorem Λ0 : 0 ≤ Λ := (norm_nonneg _).trans (C.hi 0)

/-- The inverse is symmetric. -/
theorem symm (x a b : E) : ⟪a, P x b⟫ = ⟪P x a, b⟫ := by
  have h := C.sym x (P x b) (P x a)
  rw [C.inv, C.inv] at h
  rw [real_inner_comm, h]

theorem norm_le (x a : E) : ‖P x a‖ ≤ g₀⁻¹ * ‖a‖ := by
  rw [le_inv_mul_iff₀ C.g0]
  have h := C.lo x (P x a)
  rw [C.inv] at h
  have k := h.trans (real_inner_le_norm _ _)
  rcases (norm_nonneg (P x a)).eq_or_lt with z | z
  · rw [← z, mul_zero]; exact norm_nonneg _
  · refine le_of_mul_le_mul_left ?_ z
    calc _ = g₀ * ‖P x a‖ ^ 2 := by ring
      _ ≤ _ := k

/-- The form of the inverse is nonnegative. -/
theorem form_nonneg (x a : E) : 0 ≤ ⟪a, P x a⟫ := by
  have h := C.lo x (P x a)
  rw [C.inv, real_inner_comm] at h
  exact le_trans (by have := C.g0; positivity) h

theorem form_le (x a : E) : ⟪a, P x a⟫ ≤ g₀⁻¹ * ‖a‖ ^ 2 := by
  refine (real_inner_le_norm _ _).trans ?_
  calc _ ≤ ‖a‖ * (g₀⁻¹ * ‖a‖) := by gcongr; exact C.norm_le x a
    _ = _ := by ring

theorem pos (x a : E) : 0 ≤ ⟪a, S x a⟫ := le_trans (by have := C.g0; positivity) (C.lo x a)

/-- The norm is bounded by the form of the inverse. -/
theorem le_form (x a : E) : ‖a‖ ^ 2 ≤ (Λ + 1) * ⟪a, P x a⟫ := by
  have L0 := C.Λ0
  obtain ⟨q, hq⟩ : ∃ q, q = P x a := ⟨_, rfl⟩
  have e : S x q = a := by rw [hq, C.inv]
  have h := C.pos x (q - (Λ + 1)⁻¹ • a)
  have a1 : ⟪a, S x a⟫ ≤ Λ * ‖a‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    calc _ ≤ ‖a‖ * (Λ * ‖a‖) := by gcongr; exact (S x).le_of_opNorm_le (C.hi x) a
      _ = _ := by ring
  have a2 : ⟪q, S x a⟫ = ‖a‖ ^ 2 := by rw [C.sym, e, real_inner_self_eq_norm_sq]
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, e, a2,
    real_inner_self_eq_norm_sq] at h
  rw [← hq, real_inner_comm]
  have i0 : 0 < (Λ + 1)⁻¹ := by positivity
  have i1 : (Λ + 1)⁻¹ * (Λ + 1) = 1 := inv_mul_cancel₀ (by positivity)
  have a3 : (Λ + 1)⁻¹ * ((Λ + 1)⁻¹ * ⟪a, S x a⟫) ≤ (Λ + 1)⁻¹ * ‖a‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ i0.le
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖a‖]
  have a4 : (Λ + 1)⁻¹ * ‖a‖ ^ 2 ≤ ⟪q, a⟫ := by linarith
  rwa [inv_mul_le_iff₀ (by positivity)] at a4

/-- The mixed term of the form of `Σ`. -/
theorem mix (x a b : E) {η : ℝ} (η0 : 0 < η) : ⟪a + b, S x (a + b)⟫ ≤ (1 + η) * ⟪a, S x a⟫ + (1 + η⁻¹) * ⟪b, S x b⟫ := by
  have h := C.pos x (η • a - b)
  simp only [map_sub, map_smul, map_add, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, C.sym x b a] at h ⊢
  have k : 0 ≤ η⁻¹ * (η * (η * ⟪a, S x a⟫) - η * ⟪a, S x b⟫ - (η * ⟪a, S x b⟫ - ⟪b, S x b⟫)) := by
    refine mul_nonneg (by positivity) ?_
    linarith
  have e : η⁻¹ * (η * (η * ⟪a, S x a⟫) - η * ⟪a, S x b⟫ - (η * ⟪a, S x b⟫ - ⟪b, S x b⟫)) =
      η * ⟪a, S x a⟫ - 2 * ⟪a, S x b⟫ + η⁻¹ * ⟪b, S x b⟫ := by field_simp; ring
  rw [e] at k
  linarith

end Cov

/-- Smooth functions with compact support. -/
def CS (u : E → ℝ) : Prop := ContDiff ℝ ∞ u ∧ HasCompactSupport u

variable [FiniteDimensional ℝ E]

theorem CS.pos {u : E → ℝ} (h : CS u) : Pos u := pos_compact h.1 h.2

theorem gradient_comb {u w : E → ℝ} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (t : ℝ) (x : E) :
    gradient (fun x => u x + t * w x) x = gradient u x + t • gradient w x := by
  have a : DifferentiableAt ℝ u x := (hu.differentiable (by simp)).differentiableAt
  have b : DifferentiableAt ℝ w x := (hw.differentiable (by simp)).differentiableAt
  have e : fderiv ℝ (fun x => u x + t * w x) x = fderiv ℝ u x + t • fderiv ℝ w x := by
    rw [fderiv_fun_add a (b.const_mul t), fderiv_const_mul b]
  rw [gradient, e, map_add]
  congr 1
  rw [gradient]; simp

theorem CS.comb {u w : E → ℝ} (hu : CS u) (hw : CS w) (t : ℝ) : CS fun x => u x + t * w x :=
  ⟨hu.1.add (contDiff_const.mul hw.1), hu.2.add hw.2.mul_left⟩

theorem contDiff_gradient {u : E → ℝ} (h : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (gradient u) :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp (h.fderiv_right (by simp))

theorem gradient_off {u : E → ℝ} {x : E} (h : x ∉ tsupport u) : gradient u x = 0 := by
  have : fderiv ℝ u x = 0 := by
    have := support_fderiv_subset ℝ (f := u)
    by_contra k
    exact h (this k)
  rw [gradient, this, map_zero]

/-- The gradient of a function of the class. -/
theorem SC_gradient {u : E → ℝ} (h : Pos u) : SC (Nz : E × E → ℝ) fun z : E × E => gradient u z.1 := by
  refine cast (congrArg (SC (Nz : E × E → ℝ)) (funext fun z => ?_)) (SC_gx (quadN (E := E)).nonneg h.1)
  refine ext_inner_right ℝ fun a => ?_
  rw [gx_inner, (pos_fd (diff_of h.1) z).fderiv, gradient, InnerProductSpace.toDual_symm_apply]; simp

section number

variable [MeasurableSpace E] [BorelSpace E]

/-- The form `E_π [∇u · P ∇w]`. -/
noncomputable def frm (U : E → ℝ) (P : E → E →L[ℝ] E) (u w : E → ℝ) : ℝ :=
  ∫ x, ⟪gradient u x, P x (gradient w x)⟫ ∂volume.tilted fun x => -U x

/-- **The constant of the information bound** for errors whose covariance has the inverse `P(x)`: the supremum of
`Cov_π (f, ψ)² / E_π [∇ψ · P ∇ψ]` over the smooth functions `ψ` with compact support. -/
noncomputable def val (U f : E → ℝ) (P : E → E →L[ℝ] E) : ℝ :=
  sSup {v | ∃ ψ : E → ℝ, CS ψ ∧ 0 < frm U P ψ ψ ∧ v = cov[f, ψ; volume.tilted fun x => -U x] ^ 2 / frm U P ψ ψ}

variable {U f : E → ℝ} {s : E → E} {S P : E → E →L[ℝ] E} {g₀ Λ : ℝ}

theorem val_nonneg (C : Cov S P g₀ Λ) : 0 ≤ val U f P :=
  Real.sSup_nonneg fun v ⟨ψ, _, h, e⟩ => by rw [e]; positivity

theorem int_frm (T : Target U s) (C : Cov S P g₀ Λ) {u w : E → ℝ} (hu : CS u) (hw : CS w) :
    Integrable (fun x => ⟪gradient u x, P x (gradient w x)⟫) (volume.tilted fun x => -U x) := by
  have := T.prob
  have c : Continuous fun x => ⟪gradient u x, P x (gradient w x)⟫ :=
    (contDiff_gradient hu.1).continuous.inner (C.smooth.continuous.clm_apply (contDiff_gradient hw.1).continuous)
  exact c.integrable_of_hasCompactSupport (HasCompactSupport.intro hu.2 fun x hx => by rw [gradient_off hx, inner_zero_left])

theorem frm_nonneg (C : Cov S P g₀ Λ) (u : E → ℝ) : 0 ≤ frm U P u u := integral_nonneg fun x => C.form_nonneg x _

theorem frm_symm (C : Cov S P g₀ Λ) (u w : E → ℝ) : frm U P u w = frm U P w u := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [C.symm, real_inner_comm]

/-- The form of a combination. -/
theorem frm_comb (T : Target U s) (C : Cov S P g₀ Λ) {ψ u : E → ℝ} (hψ : CS ψ) (hu : CS u) (t : ℝ) :
    frm U P (fun x => ψ x + t * u x) (fun x => ψ x + t * u x) = frm U P ψ ψ + 2 * t * frm U P u ψ + t ^ 2 * frm U P u u := by
  have e : ∀ x, ⟪gradient (fun x => ψ x + t * u x) x, P x (gradient (fun x => ψ x + t * u x) x)⟫ =
      ⟪gradient ψ x, P x (gradient ψ x)⟫ + 2 * t * ⟪gradient u x, P x (gradient ψ x)⟫ + t ^ 2 * ⟪gradient u x, P x (gradient u x)⟫ := fun x => by
    rw [gradient_comb hψ.1 hu.1]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [C.symm x (gradient ψ x) (gradient u x), real_inner_comm (gradient u x)]; ring
  have i1 := int_frm T C hψ hψ
  have i2 := (int_frm T C hu hψ).const_mul (2 * t)
  have i3 := (int_frm T C hu hu).const_mul (t ^ 2)
  have i12 : Integrable (fun x => ⟪gradient ψ x, P x (gradient ψ x)⟫ + 2 * t * ⟪gradient u x, P x (gradient ψ x)⟫)
      (volume.tilted fun x => -U x) := i1.add i2
  simp only [frm, e]
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul]

theorem cov_comb (T : Target U s) (f2 : MemLp f 2 (volume.tilted fun x => -U x)) {ψ u : E → ℝ} (hψ : CS ψ) (hu : CS u) (t : ℝ) :
    cov[f, fun x => ψ x + t * u x; volume.tilted fun x => -U x] =
      cov[f, ψ; volume.tilted fun x => -U x] + t * cov[f, u; volume.tilted fun x => -U x] := by
  have := T.prob
  have h := covariance_add_right f2 (T.mem hψ.pos) ((T.mem hu.pos).const_mul t)
  rw [covariance_const_mul_right] at h
  exact h

/-- A bound for the covariance by the form. -/
theorem cov_bdd (T : Target U s) (C : Cov S P g₀ Λ) (hf : Cx f) :
    ∃ K, 0 ≤ K ∧ ∀ u, CS u → cov[f, u; volume.tilted fun x => -U x] ^ 2 ≤ K * frm U P u u := by
  have := T.prob
  obtain ⟨w, hw, e⟩ := T.exists_solution hf
  have W0 : 0 ≤ ∫ x, ‖gradient w x‖ ^ 2 ∂volume.tilted fun x => -U x := integral_nonneg fun x => sq_nonneg _
  have L0 := C.Λ0
  refine ⟨(∫ x, ‖gradient w x‖ ^ 2 ∂volume.tilted fun x => -U x) * (Λ + 1), by positivity, fun u hu => ?_⟩
  refine (T.cov_le hu.pos hw e).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ W0
  rw [frm, ← integral_const_mul]
  exact integral_mono ((memLp_two_iff_integrable_sq_norm (contDiff_gradient hu.1).continuous.aestronglyMeasurable).mp (T.mem_gradient hu.pos))
    ((int_frm T C hu hu).const_mul _) fun x => C.le_form x _

/-- **The bound with the constant.** -/
theorem le_val (T : Target U s) (C : Cov S P g₀ Λ) (hf : Cx f) {u : E → ℝ} (hu : CS u) :
    cov[f, u; volume.tilted fun x => -U x] ^ 2 ≤ val U f P * frm U P u u := by
  obtain ⟨K, K0, hK⟩ := cov_bdd T C hf
  rcases (frm_nonneg (U := U) C u).eq_or_lt with z | z
  · have := hK u hu
    rw [← z, mul_zero] at this ⊢
    exact this
  · rw [← div_le_iff₀ z]
    refine le_csSup ⟨K, ?_⟩ ⟨u, hu, z, rfl⟩
    rintro v ⟨ψ, hψ, h, rfl⟩
    rw [div_le_iff₀ h]; exact hK ψ hψ

/-- The Cauchy-Schwarz inequality for the forms of `Σ` and of its inverse. -/
theorem cs_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (C : Cov S P g₀ Λ) {p g Y : Ω → E}
    (i1 : Integrable (fun o => ⟪Y o, S (p o) (Y o)⟫) μ) (i2 : Integrable (fun o => ⟪g o, Y o⟫) μ)
    (i3 : Integrable (fun o => ⟪g o, P (p o) (g o)⟫) μ) :
    (∫ o, ⟪g o, Y o⟫ ∂μ) ^ 2 ≤ (∫ o, ⟪Y o, S (p o) (Y o)⟫ ∂μ) * ∫ o, ⟪g o, P (p o) (g o)⟫ ∂μ := by
  have k : ∀ t : ℝ, 0 ≤ (∫ o, ⟪g o, P (p o) (g o)⟫ ∂μ) * (t * t) + 2 * (∫ o, ⟪g o, Y o⟫ ∂μ) * t + ∫ o, ⟪Y o, S (p o) (Y o)⟫ ∂μ := fun t => by
    have e : ∀ o, ⟪Y o + t • P (p o) (g o), S (p o) (Y o + t • P (p o) (g o))⟫ =
        ⟪Y o, S (p o) (Y o)⟫ + 2 * t * ⟪g o, Y o⟫ + t ^ 2 * ⟪g o, P (p o) (g o)⟫ := fun o => by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, C.inv]
      rw [C.sym (p o) (P (p o) (g o)) (Y o), C.inv, real_inner_comm (g o) (Y o), real_inner_comm (g o) (P (p o) (g o))]; ring
    have i12 : Integrable (fun o => ⟪Y o, S (p o) (Y o)⟫ + 2 * t * ⟪g o, Y o⟫) μ := i1.add (i2.const_mul _)
    have h : 0 ≤ ∫ o, ⟪Y o + t • P (p o) (g o), S (p o) (Y o + t • P (p o) (g o))⟫ ∂μ := integral_nonneg fun o => C.pos _ _
    simp only [e] at h
    rw [integral_add i12 (i3.const_mul _), integral_add i1 (i2.const_mul _), integral_const_mul, integral_const_mul] at h
    linarith
  have d := discrim_le_zero k
  rw [discrim] at d
  linarith

theorem bd_compact {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : E → F} (cY : ContDiff ℝ ∞ Y) (sY : HasCompactSupport Y) : BD Y :=
  ⟨cY, fun k => (sY.iteratedFDeriv k).exists_bound_of_continuous (cY.continuous_iteratedFDeriv (by exact_mod_cast le_top))⟩

theorem smooth_score (T : Target U s) : ContDiff ℝ ∞ s := by obtain ⟨_, hs⟩ := T.force; exact hs.smooth

/-- The divergence of a smooth field with compact support. -/
theorem cs_pdiv (hs : ContDiff ℝ ∞ s) {Y : E → E} (cY : ContDiff ℝ ∞ Y) (sY : HasCompactSupport Y) : CS (pdiv s Y) := by
  refine ⟨?_, HasCompactSupport.intro sY fun x hx => ?_⟩
  · have a : ContDiff ℝ ∞ fun x => trc (fderiv ℝ Y x) := by
      unfold trc
      exact ContDiff.sum fun i _ => contDiff_const.inner ℝ ((cY.fderiv_right (by simp)).clm_apply contDiff_const)
    exact a.add (hs.inner ℝ cY)
  · have a : fderiv ℝ Y x = 0 := by
      by_contra k; exact hx (support_fderiv_subset ℝ k)
    rw [pdiv, a, image_eq_zero_of_notMem_tsupport hx]; simp [trc]

theorem pdiv_add {Y Z : E → E} (cY : ContDiff ℝ ∞ Y) (cZ : ContDiff ℝ ∞ Z) (x : E) :
    pdiv s (fun x => Y x + Z x) x = pdiv s Y x + pdiv s Z x := by
  rw [pdiv, pdiv, pdiv, fderiv_fun_add (cY.differentiable (by simp)).differentiableAt (cZ.differentiable (by simp)).differentiableAt]
  simp only [trc, _root_.add_apply, inner_add_right, sum_add_distrib]; ring

/-- The divergence of a gradient is the generator of the overdamped dynamics. -/
theorem pdiv_gradient {w : E → ℝ} (cw : ContDiff ℝ ∞ w) (x : E) : pdiv s (gradient w) x = OverStep.gen s w x := by
  have dg : DifferentiableAt ℝ (gradient w) x := ((contDiff_gradient cw).differentiable (by simp)).differentiableAt
  have e : ∀ a : E, ⟪a, fderiv ℝ (gradient w) x a⟫ = fderiv ℝ (fderiv ℝ w) x a a := fun a => by
    rw [← second_dir cw]
    have h : dir a w = fun y => ⟪a, gradient w y⟫ := funext fun y => by
      rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]; rfl
    have k : HasFDerivAt (fun y => ⟪a, gradient w y⟫) ((innerSL ℝ a).comp (fderiv ℝ (gradient w) x)) x :=
      (innerSL ℝ a).hasFDerivAt.comp x dg.hasFDerivAt
    rw [dir, h, k.fderiv]; rfl
  rw [pdiv, OverStep.gen, OverStep.lap, add_comm, trc]
  congr 1
  · rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  · exact sum_congr rfl fun i _ => e _

section means
variable (T : Target U s)
include T

theorem per (g : E) (hg : g ∈ ({0} : Set E)) (x : E) : s (x + g) = s x := by rw [Set.mem_singleton_iff.mp hg, add_zero]

/-- The covariance with a divergence. -/
theorem cov_field (hf : MemLp f 2 (volume.tilted fun x => -U x)) {X : E → E} {c : ℝ} (sX : SC (Nz : E × E → ℝ) fun z : E × E => X z.1)
    (l : ∀ x, pdiv s X x = f x - c) {u : E → ℝ} (hu : Pos u) :
    cov[f, u; volume.tilted fun x => -U x] = -∫ x, ⟪gradient u x, X x⟫ ∂volume.tilted fun x => -U x := by
  have := T.prob
  have pX : ∀ g ∈ ({0} : Set E), ∀ x, X (x + g) = X x := fun g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]
  have a := div_ibp quadN T.prd T.scs (per T) sX pX hu
  have b := div_ibp (w := fun _ => 1) quadN T.prd T.scs (per T) sX pX ⟨SC.const quadN.nonneg 1, fun _ _ _ => rfl⟩
  simp only [one_mul, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, integral_zero, neg_zero, l] at b
  rw [integral_sub (hf.integrable one_le_two) (integrable_const c)] at b
  simp only [integral_const, probReal_univ, one_smul] at b
  have u1 := (T.mem hu).integrable one_le_two
  have fu : Integrable (fun x => f x * u x) (volume.tilted fun x => -U x) := hf.integrable_mul (T.mem hu)
  have e : ∀ x, u x * pdiv s X x = f x * u x - c * u x := fun x => by rw [l]; ring
  simp only [e] at a
  rw [integral_sub fu (u1.const_mul c), integral_const_mul] at a
  rw [covariance_eq_sub hf (T.mem hu)]
  have g : ∀ x, fderiv ℝ u x (X x) = ⟪gradient u x, X x⟫ := fun x => by rw [gradient, InnerProductSpace.toDual_symm_apply]
  simp only [g] at a
  rw [← a, show ∫ x, f x ∂(volume.tilted fun x => -U x) = c by linarith]
  rfl

end means

/-- **The constant is a lower bound for the noise along every field** with `∇ · X + s · X = f - c`. -/
theorem le_noise (T : Target U s) (C : Cov S P g₀ Λ) (hf : Cx f) {X : E → E} {c : ℝ} (sX : SC (Nz : E × E → ℝ) fun z : E × E => X z.1)
    (l : ∀ x, pdiv s X x = f x - c) : val U f P ≤ ∫ x, ⟪X x, S x (X x)⟫ ∂volume.tilted fun x => -U x := by
  have V0 := (quadN (E := E)).nonneg
  refine Real.sSup_le (fun v hv => ?_) (integral_nonneg fun x => C.pos _ _)
  obtain ⟨ψ, hψ, h, rfl⟩ := hv
  rw [div_le_iff₀ h, cov_field T (T.mem (test_cx hf)) sX l hψ.pos, neg_sq]
  exact cs_int (p := fun x => x) C (int1 T.prd (SC_inner V0 sX (SC.app (BlkAlgo.SC_bd C.bS) sX)))
    (int1 T.prd (SC_inner V0 (SC_gradient hψ.pos) sX)) (int_frm T C hψ hψ)

/-- **The constant is a lower bound for the statistical error at every friction matrix.** `φ` solves the kinetic Poisson equation for `f` with the
friction matrix `G(x)`. -/
theorem le_energy (T : Target U s) (C : Cov S P g₀ Λ) (hf : Cx f) {G : E → E →L[ℝ] E} (sG : SC (Nz : E × E → ℝ) fun z : E × E => G z.1)
    {φ : E × E → ℝ} {c : ℝ} (t : Test (Nz : E × E → ℝ) {0} φ) (e : ∀ z, genM s G φ z = f z.1 - c) :
    val U f P ≤ ∫ z, ⟪gv φ z, S z.1 (gv φ z)⟫ ∂(volume.tilted fun x => -U x).prod (stdGaussian E) := by
  have := T.prob
  have V0 := (quadN (E := E)).nonneg
  have tf : SC (Nz : E × E → ℝ) fun z : E × E => f z.1 := (test_cx hf).1
  refine Real.sSup_le (fun v hv => ?_) (integral_nonneg fun x => C.pos _ _)
  obtain ⟨ψ, hψ, h, rfl⟩ := hv
  have a := genM_test quadN T.prd T.scs (per T) sG t e tf hψ.pos
  have b := genM_test (u := fun _ => 1) quadN T.prd T.scs (per T) sG t e tf ⟨SC.const V0 1, fun _ _ _ => rfl⟩
  simp only [mul_one, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, integral_zero, neg_zero] at b
  have f2 := T.mem (test_cx hf)
  rw [integral_sub (f2.integrable one_le_two) (integrable_const c)] at b
  simp only [integral_const, probReal_univ, one_smul] at b
  have g : ∀ z : E × E, fderiv ℝ ψ z.1 (gv φ z) = ⟪gradient ψ z.1, gv φ z⟫ := fun z => by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have k : cov[f, ψ; volume.tilted fun x => -U x] =
      -∫ z, ⟪gradient ψ z.1, gv φ z⟫ ∂(volume.tilted fun x => -U x).prod (stdGaussian E) := by
    simp only [g] at a
    have fu : Integrable (fun x => f x * ψ x) (volume.tilted fun x => -U x) := f2.integrable_mul (T.mem hψ.pos)
    have u1 := (T.mem hψ.pos).integrable one_le_two
    simp only [sub_mul] at a
    rw [integral_sub fu (u1.const_mul c), integral_const_mul] at a
    rw [covariance_eq_sub f2 (T.mem hψ.pos), ← a, show ∫ x, f x ∂(volume.tilted fun x => -U x) = c by linarith]
    rfl
  rw [div_le_iff₀ h, k, neg_sq]
  have m : ∫ z : E × E, ⟪gradient ψ z.1, P z.1 (gradient ψ z.1)⟫ ∂(volume.tilted fun x => -U x).prod (stdGaussian E) = frm U P ψ ψ :=
    mean_fst T.prd fun x => ⟪gradient ψ x, P x (gradient ψ x)⟫
  rw [← m]
  have sv := SC_gv V0 t.1
  refine cs_int (p := fun z : E × E => z.1) C (T.prd.int _ (SC_inner V0 sv (SC.app (BlkAlgo.SC_bd C.bS) sv)))
    (T.prd.int _ (SC_inner V0 (SC_gradient hψ.pos) sv)) ((int_frm T C hψ hψ).comp_fst _)

/-- The class of functions whose derivatives grow at most exponentially is closed under differences. -/
theorem cx_sub {g : E → ℝ} (hf : Cx f) (hg : Cx g) : Cx fun x => f x - g x := by
  refine ⟨hf.1.sub hg.1, fun i => ?_⟩
  obtain ⟨A, B, A0, B0, h⟩ := hf.2 i
  obtain ⟨A', B', A0', B0', h'⟩ := hg.2 i
  refine ⟨A + A', B + B', by positivity, by positivity, fun z => ?_⟩
  have W : 0 ≤ OverDrift.V z := (norm_nonneg z).trans (OverDrift.norm_le_V z)
  have a := dn_sub hf.1 hg.1 i z
  refine a.trans ((add_le_add (h z) (h' z)).trans ?_)
  rw [add_mul]
  gcongr <;> linarith

theorem CS.zero : CS fun _ : E => (0 : ℝ) := ⟨contDiff_const, HasCompactSupport.zero⟩

/-- **A normalized function close to the supremum.** -/
theorem near (T : Target U s) (C : Cov S P g₀ Λ) (hf : Cx f) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ ψ, CS ψ ∧ cov[f, ψ; volume.tilted fun x => -U x] = -frm U P ψ ψ ∧ val U f P - δ ≤ frm U P ψ ψ := by
  have z1 : ∀ u : E → ℝ, frm U P u (fun _ => 0) = 0 := fun u => by simp [frm, gradient]
  have z2 : cov[f, fun _ : E => (0 : ℝ); volume.tilted fun x => -U x] = 0 := covariance_zero_right
  by_cases h : val U f P ≤ δ
  · exact ⟨fun _ => 0, CS.zero, by rw [z1, z2, neg_zero], by rw [z1]; linarith⟩
  push Not at h
  have ne : {v | ∃ ψ : E → ℝ, CS ψ ∧ 0 < frm U P ψ ψ ∧ v = cov[f, ψ; volume.tilted fun x => -U x] ^ 2 / frm U P ψ ψ}.Nonempty := by
    by_contra k
    rw [Set.not_nonempty_iff_eq_empty] at k
    rw [val, k, Real.sSup_empty] at h
    linarith
  obtain ⟨_, ⟨ψ, hψ, F0, rfl⟩, hv⟩ := exists_lt_of_lt_csSup ne (show val U f P - δ < val U f P by linarith)
  obtain ⟨c, hc⟩ : ∃ c, c = cov[f, ψ; volume.tilted fun x => -U x] := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = frm U P ψ ψ := ⟨_, rfl⟩
  rw [← hc, ← hF] at hv
  rw [← hF] at F0
  have e1 := frm_comb T C CS.zero hψ (-(c / F))
  have e2 := cov_comb T (T.mem (test_cx hf)) CS.zero hψ (-(c / F))
  rw [z1, z1, ← hF] at e1
  rw [z2, ← hc] at e2
  refine ⟨_, CS.zero.comb hψ (-(c / F)), ?_, ?_⟩
  · rw [e1, e2]; field_simp; ring
  · rw [e1]
    refine hv.le.trans (le_of_eq ?_)
    field_simp; ring

/-- The defect of a normalized function close to the supremum. -/
theorem defect (T : Target U s) (C : Cov S P g₀ Λ) (hf : Cx f) {δ : ℝ} {ψ u : E → ℝ} (hψ : CS ψ) (hu : CS u)
    (h1 : cov[f, ψ; volume.tilted fun x => -U x] = -frm U P ψ ψ) (h2 : val U f P - δ ≤ frm U P ψ ψ) :
    (cov[f, u; volume.tilted fun x => -U x] + frm U P u ψ) ^ 2 ≤ δ * frm U P u u := by
  obtain ⟨v, hv⟩ : ∃ v, v = val U f P := ⟨_, rfl⟩
  have v0 : 0 ≤ v := hv ▸ val_nonneg C
  have A0 := frm_nonneg (U := U) C u
  have k : ∀ t : ℝ, 0 ≤ frm U P u u * (t * t) + 2 * (cov[f, u; volume.tilted fun x => -U x] + frm U P u ψ) * t + (v - frm U P ψ ψ) := fun t => by
    have a := le_val T C hf (hψ.comb hu t)
    have b := frm_nonneg (U := U) C fun x => ψ x + t * u x
    rw [frm_comb T C hψ hu, cov_comb T (T.mem (test_cx hf)) hψ hu, h1, ← hv] at a
    rw [frm_comb T C hψ hu] at b
    obtain ⟨y, hy⟩ : ∃ y, y = -frm U P ψ ψ + t * cov[f, u; volume.tilted fun x => -U x] := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = frm U P ψ ψ + 2 * t * frm U P u ψ + t ^ 2 * frm U P u u := ⟨_, rfl⟩
    rw [← hy, ← hq] at a
    rw [← hq] at b
    have : -(2 * y) ≤ v + q := by
      by_contra n
      push Not at n
      nlinarith [sq_nonneg (v - q)]
    rw [hy, hq] at this
    linarith
  have d := discrim_le_zero k
  rw [discrim] at d
  have : (v - frm U P ψ ψ) * frm U P u u ≤ δ * frm U P u u := mul_le_mul_of_nonneg_right (by linarith) A0
  linarith

/-- **A field that attains the constant** up to `ε`. -/
theorem field (T : Target U s) (C : Cov S P g₀ Λ) (hf : Cx f) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ X : E → E, SC (Nz : E × E → ℝ) (fun z : E × E => X z.1) ∧ (∀ x, pdiv s X x = f x - ∫ y, f y ∂volume.tilted fun x => -U x) ∧
      ∫ x, ⟪X x, S x (X x)⟫ ∂(volume.tilted fun x => -U x) ≤ val U f P + ε := by
  have := T.prob
  have V0 : ∀ z : E × E, 0 ≤ Nz z := (quadN (E := E)).nonneg
  have f2 := T.mem (test_cx hf)
  obtain ⟨v, hv⟩ : ∃ v, v = val U f P := ⟨_, rfl⟩
  have v0 : 0 ≤ v := hv ▸ val_nonneg C
  have L0 := C.Λ0
  have g0 := C.g0
  obtain ⟨η, hη⟩ : ∃ η, η = ε / (2 * (v + 1)) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have η1 : η * v ≤ ε / 2 := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε * g₀ / (2 * (1 + η⁻¹) * (Λ + 1)) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δ1 : (1 + η⁻¹) * (Λ * (g₀⁻¹ * δ)) ≤ ε / 2 := by
    have : (1 + η⁻¹) * ((Λ + 1) * (g₀⁻¹ * δ)) = ε / 2 := by rw [hδ]; field_simp
    rw [← this]; gcongr; linarith
  obtain ⟨ψ, hψ, h1, h2⟩ := near T C hf δ0
  obtain ⟨I, hI⟩ : ∃ I, I = frm U P ψ ψ := ⟨_, rfl⟩
  have I0 : 0 ≤ I := hI ▸ frm_nonneg C ψ
  have Iv : I ≤ v := by
    have a := le_val T C hf hψ
    rw [h1, ← hI, ← hv, neg_sq] at a
    rcases I0.eq_or_lt with z | z
    · rw [← z]; exact v0
    · exact le_of_mul_le_mul_right (by linarith [sq I]) z
  -- the field `Σ⁻¹ ∇ψ` and its divergence
  obtain ⟨Y, hY⟩ : ∃ Y : E → E, Y = fun x => P x (gradient ψ x) := ⟨_, rfl⟩
  have cY : ContDiff ℝ ∞ Y := by rw [hY]; exact C.smooth.clm_apply (contDiff_gradient hψ.1)
  have kY : HasCompactSupport Y := HasCompactSupport.intro hψ.2 fun x hx => by rw [hY]; simp only [gradient_off hx, map_zero]
  have sY : SC (Nz : E × E → ℝ) fun z : E × E => Y z.1 := BlkAlgo.SC_bd (bd_compact cY kY)
  have d := cs_pdiv (smooth_score T) cY kY
  have hd : Cx (pdiv s Y) := cx_compact d.1 d.2
  have cd : ∀ u, CS u → cov[pdiv s Y, u; volume.tilted fun x => -U x] = -frm U P u ψ := fun u hu => by
    rw [cov_field T (T.mem d.pos) (c := 0) sY (fun x => by rw [sub_zero]) hu.pos, frm, hY]
  have md : ∫ x, pdiv s Y x ∂(volume.tilted fun x => -U x) = 0 := by
    have b := div_ibp (w := fun _ => 1) quadN T.prd T.scs (per T) sY (fun g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero])
      ⟨SC.const V0 1, fun _ _ _ => rfl⟩
    simpa using b
  -- the correction
  have hf' : Cx fun x => f x - pdiv s Y x := cx_sub hf hd
  have f2' := T.mem (test_cx hf')
  obtain ⟨w, hw, e⟩ := T.exists_solution hf'
  obtain ⟨D, hD⟩ : ∃ D, D = ∫ x, ‖gradient w x‖ ^ 2 ∂volume.tilted fun x => -U x := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; exact integral_nonneg fun x => sq_nonneg _
  have small : D ≤ g₀⁻¹ * δ := by
    obtain ⟨q, cq, sq', l1, l2⟩ := approx hw.smooth (T.mem hw) (T.mem_gradient hw) f2'
      (B := fun _ => ContinuousLinearMap.id ℝ E) continuous_const (K := 1) fun _ => ContinuousLinearMap.norm_id_le
    simp only [ContinuousLinearMap.id_apply] at l2
    have b : ∀ n, cov[fun x => f x - pdiv s Y x, q n; volume.tilted fun x => -U x] ^ 2 ≤
        g₀⁻¹ * δ * ∫ x, ‖gradient (q n) x‖ ^ 2 ∂volume.tilted fun x => -U x := fun n => by
      have hq : CS (q n) := ⟨cq n, sq' n⟩
      have a := covariance_sub_left f2 (T.mem d.pos) (T.mem hq.pos)
      rw [cd _ hq, sub_neg_eq_add] at a
      have a' : cov[fun x => f x - pdiv s Y x, q n; volume.tilted fun x => -U x] =
          cov[f, q n; volume.tilted fun x => -U x] + frm U P (q n) ψ := a
      rw [a']
      refine (defect T C hf hψ hq h1 h2).trans ?_
      rw [mul_comm g₀⁻¹, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ δ0.le
      rw [frm, ← integral_const_mul]
      exact integral_mono (int_frm T C hq hq) (((memLp_two_iff_integrable_sq_norm
        (contDiff_gradient hq.1).continuous.aestronglyMeasurable).mp (T.mem_gradient hq.pos)).const_mul _) fun x => C.form_le x _
    have k := le_of_tendsto_of_tendsto' (l1.pow 2) (l2.const_mul (g₀⁻¹ * δ)) b
    rw [T.cov_self hw e, neg_sq, ← hD] at k
    rcases D0.eq_or_lt with z | z
    · rw [← z]; positivity
    · exact le_of_mul_le_mul_right (by linarith [sq D]) z
  have sw := SC_gradient hw
  have cw := contDiff_gradient hw.smooth
  have sX : SC (Nz : E × E → ℝ) fun z : E × E => Y z.1 + gradient w z.1 := sY.add sw
  have bS : SC (Nz : E × E → ℝ) fun z : E × E => S z.1 := BlkAlgo.SC_bd C.bS
  refine ⟨fun x => Y x + gradient w x, sX, fun x => ?_, ?_⟩
  · rw [pdiv_add cY cw, pdiv_gradient hw.smooth, e, integral_sub (f2.integrable one_le_two) ((T.mem d.pos).integrable one_le_two), md]; ring
  · have i1 : Integrable (fun x => ⟪Y x + gradient w x, S x (Y x + gradient w x)⟫) (volume.tilted fun x => -U x) :=
      int1 T.prd (SC_inner V0 sX (SC.app bS sX))
    have i2 : Integrable (fun x => ⟪Y x, S x (Y x)⟫) (volume.tilted fun x => -U x) := int1 T.prd (SC_inner V0 sY (SC.app bS sY))
    have i3 : Integrable (fun x => ⟪gradient w x, S x (gradient w x)⟫) (volume.tilted fun x => -U x) :=
      int1 T.prd (SC_inner V0 sw (SC.app bS sw))
    have a := integral_mono i1 ((i2.const_mul (1 + η)).add (i3.const_mul (1 + η⁻¹))) fun x => C.mix x (Y x) (gradient w x) η0
    simp only [Pi.add_apply] at a
    rw [integral_add (i2.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul] at a
    have eY : ∫ x, ⟪Y x, S x (Y x)⟫ ∂(volume.tilted fun x => -U x) = I := by
      rw [hI, frm]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hY]
      rw [C.inv, real_inner_comm]
    have eW : ∫ x, ⟪gradient w x, S x (gradient w x)⟫ ∂(volume.tilted fun x => -U x) ≤ Λ * D := by
      rw [hD, ← integral_const_mul]
      refine integral_mono i3 (((memLp_two_iff_integrable_sq_norm cw.continuous.aestronglyMeasurable).mp (T.mem_gradient hw)).const_mul _)
        fun x => ?_
      refine (real_inner_le_norm _ _).trans ?_
      calc _ ≤ ‖gradient w x‖ * (Λ * ‖gradient w x‖) := by gcongr; exact (S x).le_of_opNorm_le (C.hi x) _
        _ = _ := by ring
    rw [eY] at a
    have b1 : (1 + η⁻¹) * ∫ x, ⟪gradient w x, S x (gradient w x)⟫ ∂(volume.tilted fun x => -U x) ≤ ε / 2 := by
      refine le_trans ?_ δ1
      gcongr
      exact eW.trans (by gcongr)
    have b2 : (1 + η) * I ≤ v + η * v := by nlinarith
    rw [← hv]
    linarith

/-- **The constant is the smallest noise along a field** with `∇ · X + s · X = f - E_π f`. -/
theorem glb (T : Target U s) (C : Cov S P g₀ Λ) (hf : Cx f) :
    IsGLB {v | ∃ X : E → E, SC (Nz : E × E → ℝ) (fun z : E × E => X z.1) ∧ (∀ x, pdiv s X x = f x - ∫ y, f y ∂volume.tilted fun x => -U x) ∧
      v = ∫ x, ⟪X x, S x (X x)⟫ ∂(volume.tilted fun x => -U x)} (val U f P) := by
  refine ⟨?_, fun b hb => le_of_forall_pos_le_add fun ε ε0 => ?_⟩
  · rintro _ ⟨X, sX, l, rfl⟩
    exact le_noise T C hf sX l
  · obtain ⟨X, sX, l, h⟩ := field T C hf ε0
    exact (hb ⟨X, sX, l, rfl⟩).trans h

end number

end RTS.OptField
