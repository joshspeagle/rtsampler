import RTS.Optimality.LowerBound.BoundEveryTarget
import RTS.Optimality.LowerBound.NonCompactPerturbations
import RTS.Accuracy.BiasSize.PoissonGradientEveryFriction
import RTS.Accuracy.BiasSize.BiasSizeEveryFriction

/-!
# The value of the information bound (paper: `thm:info`)

The target `π ∝ exp (-L)` belongs to class (b) of the paper: `L` is smooth, the derivatives of its score `s = -∇L` are bounded, and
`x · s(x) ≤ -α |x|² + ζ`. Let `w` solve `Δw + s · ∇w = f - E_π f`, and put `V(f) = E_π |∇w|²`.

* `cov_poisson`: `Cov_π (f, u) = -E_π ⟨∇u, ∇w⟩` for every `u` in the class.
* `cov_le`: `Cov_π (f, u)² ≤ V(f) E_π |∇u|²`.
* `V_iso`: the value of the information bound for errors with covariance `σ₁² I` is `σ₁² V(f)` (part (i) of the theorem).
* `value`: `V(f)` is the supremum of `Cov_π (f, ψ)² / E_π |∇ψ|²` over the smooth functions `ψ` with compact support.
* `value_unique`: `V(f)` does not depend on the choice of the solution. `exists_solution`: a solution exists if the derivatives of `f`
  grow at most exponentially.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.InfoValue

open InfoTilt InfoDirection InfoCutoff InfoMain StepExpansion HypoBoch
open GrowExpand (Nz)
open ChainBounds (Force)
open CurveTaylor (dir)
open ExplSize (quadN)
open OverDeriv (Cx)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth function of the position in the class `𝒮` of the paper: all its derivatives are bounded by multiples of `exp (θ |x|²)` for
every `θ > 0`. -/
def Pos (u : E → ℝ) : Prop := Test (Nz : E × E → ℝ) {0} fun z : E × E => u z.1

theorem dir_gradient (u : E → ℝ) (e x : E) : dir e u x = ⟪gradient u x, e⟫ := by
  rw [dir, gradient, InnerProductSpace.toDual_symm_apply]

theorem sum_dir (u w : E → ℝ) (x : E) :
    ∑ i, dir (stdOrthonormalBasis ℝ E i) u x * dir (stdOrthonormalBasis ℝ E i) w x = ⟪gradient u x, gradient w x⟫ := by
  rw [← (stdOrthonormalBasis ℝ E).sum_inner_mul_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [dir_gradient, dir_gradient, real_inner_comm (gradient w x)]

theorem Pos.smooth {u : E → ℝ} (h : Pos u) : ContDiff ℝ (⊤ : ℕ∞) u := smooth_of h.1

theorem pos_compact {u : E → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) u) (k : HasCompactSupport u) : Pos u := test_cx (cx_compact h k)

variable [MeasurableSpace E] [BorelSpace E]

/-- **Class (b) of the paper.** The potential `L` is smooth, `s` is its score, the derivatives of `s` of order one and higher are bounded,
and `x · s(x) ≤ -α |x|² + ζ` with `α > 0`. -/
structure Target (L : E → ℝ) (s : E → E) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) L
  grad : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫
  force : ∃ S, Force s S
  inward : ∃ α ζ : ℝ, 0 < α ∧ ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ

/-- Class (b) with a bound for the Hessian and a Poincaré inequality, as in the statements on the size of the bias, is a special case. -/
theorem of_size {L : E → ℝ} {s : E → E} {η lam : ℝ} (T : HypoSize.Target L s η lam) : Target L s := ⟨T.smooth, T.grad, T.force, T.inward⟩

namespace Target
variable {L : E → ℝ} {s : E → E} {u w f : E → ℝ} {a : ℝ}

theorem prd (T : Target L s) : BiasFormula.Prd (Nz : E × E → ℝ) {0} s (volume.tilted fun x => -L x) := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  exact GrowTheorem.prd_space one_pos T.smooth T.grad hs α0 inw

theorem scs (T : Target L s) : SC (Nz : E × E → ℝ) fun z : E × E => s z.1 := by
  obtain ⟨S, hs⟩ := T.force
  exact scs_space hs

theorem prob (T : Target L s) : IsProbabilityMeasure (volume.tilted fun x => -L x) := T.prd.prob

/-- `exp (-L)` is integrable. -/
theorem integrable (T : Target L s) : Integrable fun x => exp (-L x) := by
  by_contra h
  have := T.prob
  have z : (volume.tilted fun x => -L x) = 0 := tilted_of_not_integrable h
  exact (IsProbabilityMeasure.ne_zero (volume.tilted fun x => -L x)) z

omit [MeasurableSpace E] [BorelSpace E] in
theorem gradient_eq (T : Target L s) (x : E) : gradient L x = -s x := by
  refine ext_inner_right ℝ fun y => ?_
  rw [gradient, InnerProductSpace.toDual_symm_apply, T.grad, inner_neg_left]

theorem mem (T : Target L s) (hu : Pos u) : MemLp u 2 (volume.tilted fun x => -L x) := mem1 quadN T.prd hu.1

theorem mem_gradient (T : Target L s) (hu : Pos u) : MemLp (gradient u) 2 (volume.tilted fun x => -L x) := by
  refine (memLp_two_iff_integrable_sq_norm
    (continuous_gradient (hu.smooth.of_le (by simp))).aestronglyMeasurable).mpr ?_
  simp only [norm_gradient]
  exact int1 T.prd (d2_sc quadN.nonneg hu)

theorem gen_pos (T : Target L s) (hw : Pos w) : Pos (OverStep.gen s w) :=
  test_L quadN T.scs (fun g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) hw

/-- The function on the right side of the Poisson equation is square integrable, and the constant is its mean. -/
theorem data (T : Target L s) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) :
    MemLp f 2 (volume.tilted fun x => -L x) ∧ ∫ x, f x ∂(volume.tilted fun x => -L x) = a := by
  have := T.prob
  have m := T.mem (T.gen_pos hw)
  have ef : f = fun x => OverStep.gen s w x + a := funext fun x => by rw [e]; ring
  refine ⟨by rw [ef]; exact m.add (memLp_const a), ?_⟩
  rw [ef, integral_add (m.integrable one_le_two) (integrable_const _), mean_L quadN T.prd T.scs hw]
  simp

/-- **The covariance as a mean of gradients.** If `Δw + s · ∇w = f - a`, then `Cov_π (f, u) = -E_π ⟨∇u, ∇w⟩`. -/
theorem cov_poisson (T : Target L s) (hu : Pos u) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) :
    cov[f, u; volume.tilted fun x => -L x] = -∫ x, ⟪gradient u x, gradient w x⟫ ∂volume.tilted fun x => -L x := by
  have := T.prob
  have hV := (quadN (E := E)).nonneg
  obtain ⟨f2, ha⟩ := T.data hw e
  have u2 := T.mem hu
  have h := ibp quadN T.prd T.scs hu hw
  have i1 : Integrable (fun x => ⟪gradient u x, gradient w x⟫) (volume.tilted fun x => -L x) := by
    simp only [← sum_dir]
    exact integrable_finsetSum _ fun i _ => int1 T.prd (test_mul hV (test_d hV hu _) (test_d hV hw _)).1
  have i2 : Integrable (fun x => u x * OverStep.gen s w x) (volume.tilted fun x => -L x) :=
    int1 T.prd (test_mul hV hu (T.gen_pos hw)).1
  simp only [sum_dir] at h
  rw [integral_add i1 i2] at h
  rw [covariance_eq_sub f2 u2, ha]
  have k : ∫ x, u x * OverStep.gen s w x ∂(volume.tilted fun x => -L x) =
      ∫ x, f x * u x ∂(volume.tilted fun x => -L x) - a * ∫ x, u x ∂volume.tilted fun x => -L x := by
    have i3 : Integrable (fun x => f x * u x) (volume.tilted fun x => -L x) := f2.integrable_mul u2
    rw [← integral_const_mul, ← integral_sub i3 ((u2.integrable one_le_two).const_mul a)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [e]; ring
  change ∫ x, f x * u x ∂(volume.tilted fun x => -L x) - a * ∫ x, u x ∂(volume.tilted fun x => -L x) = _
  linarith

/-- The covariance of `f` with the solution itself. -/
theorem cov_self (T : Target L s) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) :
    cov[f, w; volume.tilted fun x => -L x] = -∫ x, ‖gradient w x‖ ^ 2 ∂volume.tilted fun x => -L x := by
  rw [T.cov_poisson hw hw e]
  simp only [real_inner_self_eq_norm_sq]

/-- **The Cauchy-Schwarz bound** `Cov_π (f, u)² ≤ V(f) E_π |∇u|²`. -/
theorem cov_le (T : Target L s) (hu : Pos u) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) :
    cov[f, u; volume.tilted fun x => -L x] ^ 2 ≤ (∫ x, ‖gradient w x‖ ^ 2 ∂volume.tilted fun x => -L x) *
      ∫ x, ‖gradient u x‖ ^ 2 ∂volume.tilted fun x => -L x := by
  have := T.prob
  have hV := (quadN (E := E)).nonneg
  have h := cs_d quadN T.prd T.scs (fun g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) hu hw
  have k := ibp quadN T.prd T.scs hu hw
  have i1 : Integrable (fun x => ⟪gradient u x, gradient w x⟫) (volume.tilted fun x => -L x) := by
    simp only [← sum_dir]
    exact integrable_finsetSum _ fun i _ => int1 T.prd (test_mul hV (test_d hV hu _) (test_d hV hw _)).1
  have i2 : Integrable (fun x => u x * OverStep.gen s w x) (volume.tilted fun x => -L x) :=
    int1 T.prd (test_mul hV hu (T.gen_pos hw)).1
  simp only [sum_dir] at k
  rw [integral_add i1 i2] at k
  have c : cov[f, u; volume.tilted fun x => -L x] = ∫ x, u x * OverStep.gen s w x ∂volume.tilted fun x => -L x := by
    rw [T.cov_poisson hu hw e]; linarith
  simp only [← norm_gradient] at h
  rw [c, ← sq_abs]
  have a0 : 0 ≤ ∫ x, ‖gradient u x‖ ^ 2 ∂volume.tilted fun x => -L x := integral_nonneg fun x => sq_nonneg _
  have b0 : 0 ≤ ∫ x, ‖gradient w x‖ ^ 2 ∂volume.tilted fun x => -L x := integral_nonneg fun x => sq_nonneg _
  calc _ ≤ (√(∫ x, ‖gradient u x‖ ^ 2 ∂volume.tilted fun x => -L x) * √(∫ x, ‖gradient w x‖ ^ 2 ∂volume.tilted fun x => -L x)) ^ 2 := by
        gcongr
    _ = _ := by rw [mul_pow, sq_sqrt a0, sq_sqrt b0, mul_comm]

/-- The value `V(f) = E_π |∇w|²` is the same for all solutions `w` of the Poisson equation in the class. -/
theorem value_unique (T : Target L s) {w' : E → ℝ} {a' : ℝ} (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) (hw' : Pos w')
    (e' : ∀ x, OverStep.gen s w' x = f x - a') : ∫ x, ‖gradient w x‖ ^ 2 ∂(volume.tilted fun x => -L x) =
      ∫ x, ‖gradient w' x‖ ^ 2 ∂volume.tilted fun x => -L x := by
  have h1 := T.cov_self hw e
  have h2 := T.cov_self hw' e'
  have h3 := T.cov_poisson hw hw' e'
  have h4 := T.cov_poisson hw' hw e
  simp only [real_inner_comm (gradient w _)] at h4
  linarith

/-- **A solution of the Poisson equation** exists in the class if all derivatives of `f` grow at most exponentially. -/
theorem exists_solution (T : Target L s) (hf : Cx f) :
    ∃ w, Pos w ∧ ∀ x, OverStep.gen s w x = f x - ∫ y, f y ∂volume.tilted fun x => -L x := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  obtain ⟨S0, gw⟩ := force_growth hs
  obtain ⟨w, a, cw, e⟩ := OverLimit.poisson hs (fun θ₀ h0 => OverDrift.drift_exists S0 α0 (le_max_right ζ 0) (norm_nonneg (s 0)) gw
    (fun x => by have := inw x; have := le_max_left ζ 0; linarith) h0) hf
  exact ⟨w, test_cx cw, fun x => by rw [e, (T.data (test_cx cw) e).2]⟩

/-- **The value of the bound.** Let `w` solve `Δw + s · ∇w = f - a`, and let `V(f) = E_π |∇w|²` be positive. Then `V(f)` is the supremum of
`Cov_π (f, ψ)² / E_π |∇ψ|²` over all smooth functions `ψ` with compact support and `E_π |∇ψ|² > 0`. -/
theorem value (T : Target L s) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a)
    (V0 : 0 < ∫ x, ‖gradient w x‖ ^ 2 ∂volume.tilted fun x => -L x) :
    IsLUB {v | ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ 0 < ∫ x, ‖gradient ψ x‖ ^ 2 ∂(volume.tilted fun x => -L x) ∧
      v = cov[f, ψ; volume.tilted fun x => -L x] ^ 2 / ∫ x, ‖gradient ψ x‖ ^ 2 ∂volume.tilted fun x => -L x}
      (∫ x, ‖gradient w x‖ ^ 2 ∂volume.tilted fun x => -L x) := by
  have := T.prob
  constructor
  · rintro v ⟨ψ, cψ, sψ, J0, rfl⟩
    rw [div_le_iff₀ J0]
    exact T.cov_le (pos_compact cψ sψ) hw e
  · intro y hy
    obtain ⟨ψ, cψ, sψ, l1, l2⟩ := approx hw.smooth (T.mem hw) (T.mem_gradient hw) (T.data hw e).1
      (B := fun _ => ContinuousLinearMap.id ℝ E) continuous_const (K := 1) fun _ => ContinuousLinearMap.norm_id_le
    simp only [ContinuousLinearMap.id_apply] at l2
    have l3 := (l1.pow 2).div l2 V0.ne'
    rw [T.cov_self hw e, neg_sq, sq, mul_div_assoc, div_self V0.ne', mul_one] at l3
    exact le_of_tendsto l3 ((l2.eventually (lt_mem_nhds V0)).mono fun n h => hy ⟨ψ n, cψ n, sψ n, h, rfl⟩)

/-- **The value of the information bound in closed form** (`thm:info`(i)). For errors with covariance `σ₁² I` and a target of class (b) it is
`σ₁² E_π |∇w|²`, where `w` solves the Poisson equation `Δw + s · ∇w = f - a`. -/
theorem V_iso (T : Target L s) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) {σ₁ : ℝ} (σ0 : 0 < σ₁) :
    V (fun _ => σ₁ • (1 : E →L[ℝ] E)) L f = ENNReal.ofReal (σ₁ ^ 2 * ∫ x, ‖gradient w x‖ ^ 2 ∂volume.tilted fun x => -L x) := by
  have inf : ∀ ψ : E → ℝ, ∫ x, info (fun _ => σ₁ • (1 : E →L[ℝ] E)) ψ x ∂(volume.tilted fun x => -L x) =
      σ₁⁻¹ ^ 2 * ∫ x, ‖gradient ψ x‖ ^ 2 ∂volume.tilted fun x => -L x := fun ψ => by
    simp only [info_iso σ0]; rw [integral_const_mul]
  have s0 : 0 < σ₁⁻¹ ^ 2 := by positivity
  have ratio : ∀ p q : ℝ, p / (σ₁⁻¹ ^ 2 * q) = σ₁ ^ 2 * (p / q) := fun p q => by field_simp
  have W0 : 0 ≤ ∫ x, ‖gradient w x‖ ^ 2 ∂volume.tilted fun x => -L x := integral_nonneg fun x => sq_nonneg _
  rcases W0.eq_or_lt with z | z
  · rw [← z, mul_zero, ENNReal.ofReal_zero, V]
    refine le_antisymm (iSup₂_le fun ψ h => ?_) zero_le
    have k := T.cov_le (pos_compact h.1 h.2.1) hw e
    rw [← z, zero_mul] at k
    rw [le_antisymm k (sq_nonneg _), zero_div, ENNReal.ofReal_zero]
  · refine V_of_isLUB ?_
    have h := T.value hw e z
    constructor
    · rintro v ⟨ψ, cψ, sψ, J0, rfl⟩
      rw [inf] at J0 ⊢
      rw [ratio]
      exact mul_le_mul_of_nonneg_left (h.1 ⟨ψ, cψ, sψ, (mul_pos_iff_of_pos_left s0).mp J0, rfl⟩) (sq_nonneg _)
    · intro y hy
      rw [← le_div_iff₀' (by positivity)]
      refine h.2 ?_
      rintro v ⟨ψ, cψ, sψ, J0, rfl⟩
      rw [le_div_iff₀' (by positivity), ← ratio, ← inf]
      exact hy ⟨ψ, cψ, sψ, by rw [inf]; positivity, rfl⟩

end Target

end RTS.InfoValue
