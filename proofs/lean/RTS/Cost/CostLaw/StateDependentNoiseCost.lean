import RTS.Directional.NoiseLimit.NoiseLimitCost
import RTS.Directional.Midpoint.NoiseAsRefresh
import RTS.Cost.CostLaw.ControlVariateCost

/-!
# The setting of a noise that depends on the state (paper: `thm:control`(v))

On a Gaussian target the kick has the noise `C(y) ξ` with a covariance `Z(y)` that may depend on the midpoint `y` in any
measurable way, and the damping is `P(y) = (1 + Z(y) / 4)⁻¹`. `Data` collects these conditions, and `exists_data` shows that they can hold. -/

open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.CostState

open GaussOp (IsN isN_std ext_pair prod_cf)
open MidpointLaw (Damp split)
open NoiseLimit (gm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### The thermostat on a Gaussian target -/

/-- The data of the chain: `J = H⁻¹`, `W = (1 - h² H / 4)⁻¹`, `P y = (1 + Z y / 4)⁻¹`, `C' y` is the adjoint of `C y` and
`C y (C' y) = Z y`. The laws `μ`, `ν` and `η` are those of the position, of the velocity and of the midpoint. -/
structure Data (Z P C C' : E → E →L[ℝ] E) (H J W : E →L[ℝ] E) (m : E) (h : ℝ) (μ ν η : Measure E) : Prop where
  D : ∀ y, Damp (Z y) (P y)
  adj : ∀ y x z, ⟪C y x, z⟫ = ⟪x, C' y z⟫
  hC : ∀ y x, ‖C' y x‖ ^ 2 = ⟪Z y x, x⟫
  mZ : ∀ x, Measurable fun y => Z y x
  mP : ∀ x, Measurable fun y => P y x
  mC : ∀ x, Measurable fun y => C y x
  h0 : 0 < h
  sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫
  sJ : ∀ x y, ⟪J x, y⟫ = ⟪x, J y⟫
  sW : ∀ x y, ⟪W x, y⟫ = ⟪x, W y⟫
  JH : ∀ x, J (H x) = x
  HJ : ∀ x, H (J x) = x
  hW : ∀ x, W x = x + (h ^ 2 / 4) • W (H x)
  WH : ∀ x, W (H x) = H (W x)
  W0 : ∀ x, 0 ≤ ⟪W x, x⟫
  hμ : IsN μ m fun t => ⟪J t, t⟫
  hν : IsN ν 0 fun t => ⟪W t, t⟫
  hη : IsN η m fun t => ⟪J (W t), t⟫

variable {Z P C C' : E → E →L[ℝ] E} {H J W : E →L[ℝ] E} {m : E} {h : ℝ} {μ ν η : Measure E}

/-- **The setting exists** for every symmetric positive definite precision `H` with `h² H ≤ g < 4` and every measurable size
`z(y) ≥ 0` of the noise. -/
theorem exists_data {H : E →L[ℝ] E} {h g : ℝ} (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h)
    (g0 : 0 < g) (g4 : g < 4)
    (hg : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) (m : E) {z : E → ℝ} (mz : Measurable z) (z0 : ∀ y, 0 ≤ z y) :
    ∃ J W, ∃ μ ν η : Measure E, Data (fun y => z y • ContinuousLinearMap.id ℝ E)
        (fun y => (1 + z y / 4)⁻¹ • ContinuousLinearMap.id ℝ E)
      (fun y => √(z y) • ContinuousLinearMap.id ℝ E) (fun y => √(z y) • ContinuousLinearMap.id ℝ E) H J W m h μ ν η := by
  have H0 : ∀ x, 0 ≤ ⟪H x, x⟫ := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (posH x hx).le
  obtain ⟨J, HJ, JH⟩ := NoiseLimit.inverse H posH
  obtain ⟨W, hW, sW, W1⟩ := CostControl.inverse_half sH H0 g0 g4 hg
  have sJ : ∀ x y, ⟪J x, y⟫ = ⟪x, J y⟫ := fun x y => by
    conv_lhs => rw [← HJ y]
    rw [← sH, HJ]
  have J0 : ∀ x, 0 ≤ ⟪J x, x⟫ := fun x => by have := H0 (J x); rwa [HJ, real_inner_comm] at this
  have W0 : ∀ x, 0 ≤ ⟪W x, x⟫ := fun x => by rw [real_inner_comm]; exact (sq_nonneg _).trans (W1 x)
  have hW' : ∀ x, W x = x + (h ^ 2 / 4) • W (H x) := fun x => by
    have := hW x
    rw [map_sub, map_smul] at this
    exact (sub_eq_iff_eq_add.mp this)
  have h1 : ∀ x, W x - (h ^ 2 / 4) • H (W x) = x := fun x => ext_inner_right ℝ fun y => by
    rw [inner_sub_left, real_inner_smul_left, sH, sW, sW, ← real_inner_smul_right, ← inner_sub_right, ← map_smul, ← map_sub, hW]
  have hh : (h ^ 2 / 4 : ℝ) ≠ 0 := by positivity
  have WH : ∀ x, W (H x) = H (W x) := fun x => by
    have k : (h ^ 2 / 4) • W (H x) = (h ^ 2 / 4) • H (W x) := by
      rw [← sub_eq_iff_eq_add'.mpr (hW' x), sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', h1]
    exact smul_right_injective E hh k
  have JW : ∀ x, J (W x) = J x + (h ^ 2 / 4) • W x := fun x => by
    conv_lhs => rw [hW' x, map_add, map_smul, WH, JH]
  obtain ⟨μ, hμ⟩ := GaussOp.exists_isN m J sJ J0
  obtain ⟨ν, hν⟩ := GaussOp.exists_isN 0 W sW W0
  obtain ⟨η, hη⟩ := GaussOp.exists_isN m (J ∘L W) (fun x y => by
    change ⟪J (W x), y⟫ = ⟪x, J (W y)⟫
    rw [JW, JW, inner_add_left, inner_add_right, sJ, real_inner_smul_left, real_inner_smul_right, sW]) fun x => by
      change 0 ≤ ⟪J (W x), x⟫
      rw [JW, inner_add_left, real_inner_smul_left]
      have := J0 x; have := W0 x; positivity
  have ap : ∀ (r : ℝ) (x : E), (r • ContinuousLinearMap.id ℝ E) x = r • x := fun _ _ => rfl
  refine ⟨J, W, μ, ν, η, ⟨fun y => ⟨fun x x' => ?_, fun x => ?_, fun x => ?_⟩, fun y x x' => ?_, fun y x => ?_, fun x => ?_,
      fun x => ?_, fun x => ?_, h0, sH, sJ, sW, JH,
    HJ, hW', WH, W0, hμ, hν, hη⟩⟩
  · rw [ap, ap, real_inner_smul_left, real_inner_smul_right]
  · rw [ap, real_inner_smul_left, real_inner_self_eq_norm_sq]; have := z0 y; positivity
  · have : 1 + z y / 4 ≠ 0 := by have := z0 y; positivity
    rw [ap, ap, show x + (1 / 4 : ℝ) • z y • x = (1 + z y / 4) • x by module, smul_smul, inv_mul_cancel₀ this, one_smul]
  · rw [ap, ap, real_inner_smul_left, real_inner_smul_right]
  · rw [ap, ap, norm_smul, mul_pow, norm_eq_abs, sq_abs, sq_sqrt (z0 y), real_inner_smul_left, real_inner_self_eq_norm_sq]
  · simp only [ap]; exact mz.smul_const x
  · simp only [ap]; exact (((mz.div_const 4).const_add 1).inv).smul_const x
  · simp only [ap]; exact mz.sqrt.smul_const x

end RTS.CostState
