import RTS.LargeData.GaussianRates.DampingForcing
import RTS.LargeData.GaussianRates.EnergyOneStep

/-!
# A weight for the distance from the mode

Supplement to the main theorem of Part B (`GsrRule.near_gauss`), last part of the statement. The weight of a state with the midpoint `y` and the velocity `v` is
`P·(1 - cA)P + h(1+c) P·R(y)Yv + (400h²/a³)(U(y) + k|v|²)`, where `A` is the mean damping at the mode `m`, `Y = (1 - cA)⁻¹`, `R(y)` the change of the mean
damping and `P = y - m + (h(1+c)/2) Y A v` the corrected position, whose increments have a mean of order `h²`. This module has the weight `Wy` and its
bounds (`low`). `GsrHop` shows that its mean grows by at most a multiple of `h²` in one step.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrLyap

open ChainStep RandomStep RateEnergy GsrDef GsrCorr GsrWork

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `A` is symmetric with `0 ≤ A ≤ 1 - a`, and `Y` is the inverse of `1 - cA`. -/
structure Inv (A Y : E →L[ℝ] E) (c a : ℝ) : Prop where
  a0 : 0 < a
  a1 : a ≤ 1
  sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫
  A0 : ∀ x, 0 ≤ ⟪A x, x⟫
  hA : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪x - A x, x⟫
  nA : ∀ x, ‖A x‖ ≤ ‖x‖
  le : ∀ x, Y (x - c • A x) = x
  ri : ∀ x, Y x - c • A (Y x) = x
  nY : ∀ x, ‖Y x‖ ≤ ‖x‖ / a

theorem inv_mk [FiniteDimensional ℝ E] {A : E →L[ℝ] E} {c a : ℝ} (c0 : 0 ≤ c) (c1 : c < 1) (a0 : 0 < a) (a1 : a ≤ 1) (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (A0 : ∀ x, 0 ≤ ⟪A x, x⟫) (hA : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪x - A x, x⟫) (nA : ∀ x, ‖A x‖ ≤ ‖x‖) : ∃ Y : E →L[ℝ] E, Inv A Y c a := by
  obtain ⟨Y, le, nY⟩ := inv_ex c0 c1 a0 a1 hA
  have sj : Function.Surjective (Y : E →ₗ[ℝ] E) := fun x => ⟨x - c • A x, le x⟩
  have inj : Function.Injective (Y : E →ₗ[ℝ] E) := LinearMap.injective_iff_surjective.mpr sj
  exact ⟨Y, a0, a1, sA, A0, hA, nA, le, fun x => inj (le (Y x)), nY⟩

variable {B : Type*} [Fintype B] {p : B → ℝ} {A H Y : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m : E} {U : E → ℝ}
variable {h c δ L ε θ a M : ℝ}

omit [Fintype B] in
theorem Inv.SY (I : Inv A Y c a) (P x : E) : ⟪P - c • A P, Y x⟫ = ⟪P, x⟫ := by
  rw [inner_sub_left, real_inner_smul_left, I.sA, ← real_inner_smul_right, ← inner_sub_right, I.ri]

theorem Inv.YA (I : Inv A Y c a) (x : E) : Y x = x + c • Y (A x) := by
  have := I.le x
  rw [_root_.map_sub, _root_.map_smul] at this
  exact sub_eq_iff_eq_add.mp this

/-- The corrected position. -/
noncomputable def Pc (A Y : E →L[ℝ] E) (m : E) (h c : ℝ) (y v : E) : E := (y - m) + (h * (1 + c) / 2) • Y (A v)

/-- The weight of a state with the midpoint `y` and the velocity `v`. -/
noncomputable def Wy (U : E → ℝ) (p : B → ℝ) (K : B → E → E →L[ℝ] E) (A Y : E →L[ℝ] E) (m : E) (h c a : ℝ) (y v : E) : ℝ :=
  ⟪Pc A Y m h c y v, Pc A Y m h c y v - c • A (Pc A Y m h c y v)⟫ + h * (1 + c) * ⟪Pc A Y m h c y v, Rb p K m y (Y v)⟫ +
    400 * (h ^ 2 / a ^ 3) * (U y + kc c * ‖v‖ ^ 2)

/-- The quadratic form of `1 - cA`. -/
theorem Inv.quad (I : Inv A Y c a) (c0 : 0 ≤ c) (c1 : c ≤ 1) (q : E) : a * ‖q‖ ^ 2 ≤ ⟪q, q - c • A q⟫ ∧ ⟪q, q - c • A q⟫ ≤ ‖q‖ ^ 2 := by
  have e : ⟪q, q - c • A q⟫ = ‖q‖ ^ 2 - c * ⟪A q, q⟫ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
  have b1 := I.hA q
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at b1
  have b2 := mul_le_mul_of_nonneg_left b1 c0
  have b3 := mul_nonneg (sub_nonneg.2 c1) (mul_nonneg (sub_nonneg.2 I.a1) (sq_nonneg ‖q‖))
  have b4 := mul_nonneg c0 (I.A0 q)
  rw [e]
  constructor <;> linarith

/-- The change of the mean damping, applied to the corrected velocity. -/
theorem RY_nn (I : Inv A Y c a) (N : Near p H s n K m h δ L ε θ) (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (δa : δ ≤ 0.4 * a) (y v : E) :
    ‖Rb p K m y (Y v)‖ ≤ 0.4 * ‖v‖ := by
  have a0 := I.a0
  refine (Rb_le N p0 p1 y (Y v)).trans ?_
  calc δ * ‖Y v‖ ≤ (0.4 * a) * (‖v‖ / a) := mul_le_mul δa (I.nY v) (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

/-- **Bounds of the weight.** It is at least `a/4` times the square of the distance of the midpoint from the mode. -/
theorem low (I : Inv A Y c a) (N : Near p H s n K m h δ L ε θ) (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (P : Pot U s H m M h c) (c2 : 1 / 2 ≤ c) (c1 : c ≤ 1)
    (h0 : 0 < h) (δa : δ ≤ 0.4 * a) (y v : E) : a / 4 * ‖y - m‖ ^ 2 ≤ Wy U p K A Y m h c a y v ∧
      Wy U p K A Y m h c a y v ≤ 4 * ‖y - m‖ ^ 2 + h ^ 2 / a ^ 3 * (400 * U y + 205 * ‖v‖ ^ 2) := by
  have a0 := I.a0
  have a1 := I.a1
  obtain ⟨q, hq⟩ : ∃ q, q = Pc A Y m h c y v := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = h * ‖v‖ / a := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have θ1 : 0 ≤ h * (1 + c) / 2 ∧ h * (1 + c) / 2 ≤ h := by constructor <;> nlinarith
  have y1 : ‖(h * (1 + c) / 2) • Y (A v)‖ ≤ t := by
    rw [norm_smul, norm_eq_abs, abs_of_nonneg θ1.1, ht]
    calc _ ≤ h * (‖v‖ / a) := mul_le_mul θ1.2 ((I.nY _).trans (div_le_div_of_nonneg_right (I.nA v) a0.le)) (norm_nonneg _) h0.le
      _ = _ := by ring
  have e1 : q = (y - m) + (h * (1 + c) / 2) • Y (A v) := hq
  have n1 : ‖y - m‖ ≤ ‖q‖ + t := by
    have e : y - m = q - (h * (1 + c) / 2) • Y (A v) := by rw [e1, add_sub_cancel_right]
    rw [e]; exact (norm_sub_le _ _).trans (by linarith)
  have n2 : ‖q‖ ≤ ‖y - m‖ + t := by rw [e1]; exact (norm_add_le _ _).trans (by linarith)
  have k1 : 3 / 8 ≤ kc c := by
    have : 0 ≤ 1 - c ^ 2 := by nlinarith
    rw [kc]; nlinarith
  obtain ⟨-, -, -, -, k2⟩ := kc_num (σ := √(1 - c ^ 2)) c2 c1 (Real.sq_sqrt (by nlinarith))
  obtain ⟨i1, i1'⟩ := I.quad (by linarith) c1 q
  have i3 : |h * (1 + c) * ⟪q, Rb p K m y (Y v)⟫| ≤ 0.8 * (a * (‖q‖ * t)) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ h * (1 + c))]
    have i2 := (abs_real_inner_le_norm q (Rb p K m y (Y v))).trans (mul_le_mul_of_nonneg_left (RY_nn I N p0 p1 δa y v) (norm_nonneg q))
    calc _ ≤ (2 * h) * (‖q‖ * (0.4 * ‖v‖)) := mul_le_mul (by linarith) i2 (abs_nonneg _) (by positivity)
      _ = _ := by rw [ht]; field_simp; ring
  obtain ⟨g, hg⟩ : ∃ g, g = h ^ 2 / a ^ 3 := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by rw [hg]; positivity
  have gv : g * ‖v‖ ^ 2 * a = t ^ 2 := by rw [hg, ht]; field_simp
  have g1 : t ^ 2 ≤ g * ‖v‖ ^ 2 := by rw [← gv]; exact mul_le_of_le_one_right (by positivity) a1
  have g2 : a * t ^ 2 ≤ t ^ 2 := mul_le_of_le_one_left (sq_nonneg t) a1
  have u0 := P.U0 y
  have v0 := sq_nonneg ‖v‖
  have s1 : ‖y - m‖ ^ 2 ≤ 2 * ‖q‖ ^ 2 + 2 * t ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) n1 2
    nlinarith [sq_nonneg (‖q‖ - t)]
  have s1' : ‖q‖ ^ 2 ≤ 2 * ‖y - m‖ ^ 2 + 2 * t ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) n2 2
    nlinarith [sq_nonneg (‖y - m‖ - t)]
  have s2 := mul_le_mul_of_nonneg_left s1 a0.le
  have s3 : 0 ≤ a * (‖q‖ - 0.8 * t) ^ 2 := by positivity
  have s4 : g * (3 / 8 * ‖v‖ ^ 2) ≤ g * (U y + kc c * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) g0
  have s5 : g * (U y + kc c * ‖v‖ ^ 2) ≤ g * (U y + 1 / 2 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) g0
  have s6 : a * (‖q‖ * t) ≤ ‖q‖ * t := mul_le_of_le_one_left (by positivity) a1
  obtain ⟨j1, j2⟩ := abs_le.mp i3
  rw [Wy, ← hq, ← hg]
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (‖q‖ - 0.4 * t)]

end RTS.GsrLyap
