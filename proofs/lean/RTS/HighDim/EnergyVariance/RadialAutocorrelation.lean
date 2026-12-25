import RTS.HighDim.EnergyVariance.RadialCorrelators
import RTS.HighDim.EnergyVariance.RadialHierarchy
import RTS.Dynamics.GaussianEnergy.MartsEnergyError

/-!
# The autocorrelation of `m` at large `D` (paper: `res:VarW-limit`)

`r_m` along the flow on `N(0, I_D)` at `t = √D ϑ`, `θ = √2 ϑ`, is `cos θ + F_m(θ)/D + O(D^{-2})` locally
uniformly. Its largest value over `π ≤ θ ≤ 3π` is taken at `θ = 2π(1 - 1/(6D)) + O(D^{-2})`, where
`1 - r_m = π²/(9D²) + O(D^{-3})`.
-/

open MeasureTheory Measure Real Set Metric ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.LargeVarW

open Sampler FlowVarW GaussianStart LargeFlow LargeCorr LargeHier MartsLimit

/-! ### Taylor estimates for the trigonometric sums -/

/-- The entries of the derivative. -/
noncomputable def dl : List (ℕ × ℕ × ℝ × ℝ) → List (ℕ × ℕ × ℝ × ℝ)
  | [] => []
  | (p, k, a, b) :: l => (p - 1, k, p * a, p * b) :: (p, k, k * b, -(k * a)) :: dl l

theorem dv_eq (τ : ℝ) : ∀ l, dv l τ = ev (dl l) τ
  | [] => rfl
  | (p, k, a, b) :: l => by simp only [dv, dl, ev, dv_eq τ l]; ring

theorem ev_cont (l : List (ℕ × ℕ × ℝ × ℝ)) : Continuous (ev l) :=
  continuous_iff_continuousAt.mpr fun τ => (ev_deriv l τ).continuousAt

theorem ev_bound (l : List (ℕ × ℕ × ℝ × ℝ)) (T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ x ∈ Icc (-T) T, |ev l x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-T) T) (ev_cont l).continuousOn
  exact ⟨|C|, abs_nonneg _, fun x hx => (hC x hx).trans (le_abs_self _)⟩

/-- Value, increment and first-order remainder on a compact interval. -/
theorem taylor (l : List (ℕ × ℕ × ℝ × ℝ)) (T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ x ∈ Icc (-T) T, ∀ y ∈ Icc (-T) T,
    |ev l x| ≤ C ∧ |ev l y - ev l x| ≤ C * |y - x| ∧
      |ev l y - ev l x - dv l x * (y - x)| ≤ C * (y - x) ^ 2 := by
  obtain ⟨C0, p0, h0⟩ := ev_bound l T
  obtain ⟨C1, p1, h1⟩ := ev_bound (dl l) T
  obtain ⟨C2, p2, h2⟩ := ev_bound (dl (dl l)) T
  refine ⟨C0 + C1 + C2, by positivity, fun x hx y hy => ?_⟩
  have lip : ∀ (l : List (ℕ × ℕ × ℝ × ℝ)) (C : ℝ), (∀ x ∈ Icc (-T) T, |ev (dl l) x| ≤ C) →
      ∀ z ∈ Icc (-T) T, |ev l z - ev l x| ≤ C * |z - x| := fun l C hC z hz =>
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun w _ => (ev_deriv l w).hasDerivWithinAt)
      (fun w hw => by rw [norm_eq_abs, dv_eq]; exact hC w hw) (convex_Icc (-T) T) hx hz
  have ax := abs_nonneg (y - x)
  refine ⟨(h0 x hx).trans (by linarith), (lip l C1 h1 y hy).trans (by gcongr; linarith), ?_⟩
  have sub : uIcc x y ⊆ Icc (-T) T := uIcc_subset_Icc hx hy
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := uIcc x y) (C := C2 * |y - x|)
    (f := fun w => ev l w - dv l x * w) (f' := fun w => dv l w - dv l x)
    (fun w _ => ((ev_deriv l w).fun_sub (by simpa using (hasDerivAt_id' w).const_mul (dv l x))).hasDerivWithinAt)
    (fun w hw => by
      rw [norm_eq_abs, dv_eq, dv_eq]
      refine (lip (dl l) C2 h2 w (sub hw)).trans (mul_le_mul_of_nonneg_left ?_ p2)
      rcases le_total x y with h | h
      · rw [uIcc_of_le h] at hw
        rw [abs_of_nonneg (by linarith [hw.1]), abs_of_nonneg (by linarith)]; linarith [hw.2]
      · rw [uIcc_of_ge h] at hw
        rw [abs_of_nonpos (by linarith [hw.2]), abs_of_nonpos (by linarith)]; linarith [hw.1])
    (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  rw [norm_eq_abs, norm_eq_abs] at key
  have e : ev l y - ev l x - dv l x * (y - x) = ev l y - dv l x * y - (ev l x - dv l x * x) := by ring
  rw [e]
  refine key.trans ?_
  have s : C2 * |y - x| * |y - x| = C2 * (y - x) ^ 2 := by rw [mul_assoc, abs_mul_abs_self]; ring
  rw [s]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-! ### The coefficients -/

/-- `f₂ = (τ/6) sin τ + (4/9)(cos 2τ - cos τ)` -/
noncomputable def l2 : List (ℕ × ℕ × ℝ × ℝ) := [(0, 1, -(4 / 9), 0), (0, 2, 4 / 9, 0), (1, 1, 0, 1 / 6)]
/-- `f₄` -/
noncomputable def l4 : List (ℕ × ℕ × ℝ × ℝ) := [(0, 1, 551 / 3456, 0), (0, 2, -(10 / 27), 0),
  (0, 3, 27 / 128, 0), (1, 1, 0, -(13 / 96)), (1, 2, 0, 2 / 9), (2, 1, -(1 / 48), 0)]
/-- `cos τ` -/
noncomputable def lc : List (ℕ × ℕ × ℝ × ℝ) := [(0, 1, 1, 0)]

theorem lc_eq (τ : ℝ) : ev lc τ = cos τ ∧ dv lc τ = -sin τ := by simp [lc, ev, dv]

theorem ap_eq (e τ : ℝ) : ev (ap e 1 0) τ = cos τ + e ^ 2 * ev l2 τ + e ^ 4 * ev l4 τ := by
  simp only [ap, l2, l4, ev]; push_cast; ring_nf

theorem ap_deriv (e τ : ℝ) : dv (ap e 1 0) τ = -sin τ + e ^ 2 * dv l2 τ + e ^ 4 * dv l4 τ := by
  simp only [ap, l2, l4, dv]; push_cast; ring_nf

theorem at_turn : ev l2 (2 * π) = 0 ∧ dv l2 (2 * π) = π / 3 ∧ ev l4 (2 * π) = -(π ^ 2 / 12) := by
  have c1 : cos ((1 : ℕ) * (2 * π)) = 1 := by simp
  have s1 : sin ((1 : ℕ) * (2 * π)) = 0 := by simp
  have c2 : cos ((2 : ℕ) * (2 * π)) = 1 := cos_nat_mul_two_pi 2
  have s2 : sin ((2 : ℕ) * (2 * π)) = 0 := by
    rw [show ((2 : ℕ) : ℝ) * (2 * π) = ((4 : ℕ) : ℝ) * π by push_cast; ring]; exact sin_nat_mul_pi 4
  have c3 : cos ((3 : ℕ) * (2 * π)) = 1 := cos_nat_mul_two_pi 3
  have s3 : sin ((3 : ℕ) * (2 * π)) = 0 := by
    rw [show ((3 : ℕ) : ℝ) * (2 * π) = ((6 : ℕ) : ℝ) * π by push_cast; ring]; exact sin_nat_mul_pi 6
  refine ⟨?_, ?_, ?_⟩
  · simp only [l2, ev, c1, s1, c2, s2]; norm_num
  · simp only [l2, dv, c1, s1, c2, s2]; norm_num; ring
  · simp only [l4, ev, c1, s1, c2, s2, c3, s3]; norm_num; ring

/-- `F_m(θ) = -(θ/6) sin θ - (8/9) cos θ + (8/9) cos 2θ` -/
noncomputable def Fm (θ : ℝ) : ℝ := -(θ / 6) * sin θ - 8 / 9 * cos θ + 8 / 9 * cos (2 * θ)

theorem Fm_eq (θ : ℝ) : Fm θ = -(θ / 2) * sin θ + 2 * ev l2 θ := by
  simp only [Fm, l2, ev]; push_cast; ring_nf

/-! ### The correlators of the flow -/

theorem hier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hD : 2 ≤ Module.finrank ℝ E) :
    Hier (eps E) (co E 1) (mA E) (mB E) where
  pos := eps_pos hD
  le := eps_le hD
  d := co_deriv hD 1
  z := co_zero hD 1
  a0 := (moments_zero hD).1
  b0 := (moments_zero hD).2.1
  a := mA_succ hD
  b := mB_succ hD
  bd := fun _ _ _ h τ => co_bound hD h τ

/-- The second-order expansion of `E[μ₀ μ_τ]` and of its derivative, locally uniformly in `τ`. -/
theorem second_order (T : ℝ) : ∃ C, 0 < C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E], 2 ≤ Module.finrank ℝ E → ∀ τ ∈ Icc 0 T,
      |co E 1 1 0 τ - (cos τ + eps E ^ 2 * ev l2 τ + eps E ^ 4 * ev l4 τ)| ≤ C * eps E ^ 6 ∧
      ∃ d, HasDerivAt (co E 1 1 0) d τ ∧
        |d - (-sin τ + eps E ^ 2 * dv l2 τ + eps E ^ 4 * dv l4 τ)| ≤ C * eps E ^ 6 := by
  obtain ⟨C, C0, H⟩ := approx T
  refine ⟨2 * C, by positivity, fun E _ _ _ _ _ hD τ hτ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H _ _ _ _ (hier hD) τ hτ
  have e0 := eps_pos hD
  have p6 : 0 < eps E ^ 6 := by positivity
  refine ⟨?_, _, co_deriv hD 1 1 0 τ, ?_⟩
  · rw [← ap_eq]; exact h1.trans (by nlinarith)
  · rw [← ap_deriv, ap_hier (eps E) τ (by norm_num) (by norm_num)]
    simp only [er] at h2 h3
    simp only [Nat.sub_self, zero_add, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, sub_zero]
    have e : co E 1 0 1 τ + eps E * co E 1 1 1 τ - (ev (ap (eps E) 0 1) τ + eps E * ev (ap (eps E) 1 1) τ) =
        (co E 1 0 1 τ - ev (ap (eps E) 0 1) τ) + eps E * (co E 1 1 1 τ - ev (ap (eps E) 1 1) τ) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos e0]
    have : eps E * |co E 1 1 1 τ - ev (ap (eps E) 1 1) τ| ≤ eps E * (C * eps E ^ 5) :=
      mul_le_mul_of_nonneg_left h3 e0.le
    have e2 : eps E * (C * eps E ^ 5) = C * eps E ^ 6 := by ring
    linarith

/-! ### From `ε` and `τ` to `D` and `ϑ` -/

section scale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (E) in
/-- `y = √(D/(D-1))`, so that `τ = y θ`. -/
noncomputable def yy : ℝ := √(dm E / (dm E - 1))

theorem scale (hD : 2 ≤ Module.finrank ℝ E) :
    eps E ^ 2 = 2 / (dm E - 1) ∧ (∀ ϑ : ℝ, eps E * (√(dm E) * ϑ) = yy E * (√2 * ϑ)) ∧ 1 ≤ yy E ∧
      yy E ^ 2 * (dm E - 1) = dm E ∧ |yy E - 1 - 1 / (2 * dm E)| ≤ 2 / dm E ^ 2 ∧ yy E ≤ 1 + 1 / dm E := by
  have N2 := two_le_dm hD
  have n1 : 0 < dm E - 1 := by linarith
  have n0 : 0 < dm E := by linarith
  have hnu : nu E = dm E - 1 := by rw [nu, cod_eq hD]
  have y2 : yy E ^ 2 * (dm E - 1) = dm E := by
    rw [yy, sq_sqrt (by positivity)]; field_simp
  have y1 : 1 ≤ yy E := by
    rw [yy, one_le_sqrt, le_div_iff₀ n1]; linarith
  obtain ⟨x, hx⟩ : ∃ x, x = 1 / dm E := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have x1 : x ≤ 1 / 2 := by rw [hx]; exact one_div_le_one_div_of_le (by norm_num) N2
  have hy : yy E ^ 2 * (1 - x) = 1 := by
    rw [hx]; field_simp; linear_combination y2
  have up : yy E ≤ 1 + x := by
    have : yy E ^ 2 * (1 - x) ≤ (1 + x) ^ 2 * (1 - x) := by rw [hy]; nlinarith [mul_pos x0 x0]
    have h2 : yy E ^ 2 ≤ (1 + x) ^ 2 := le_of_mul_le_mul_right this (by linarith)
    exact abs_le_of_sq_le_sq' h2 (by linarith) |>.2
  refine ⟨by rw [eps_sq hD, hnu], fun ϑ => ?_, y1, y2, ?_, by rw [← hx]; exact up⟩
  · have : eps E * √(dm E) = yy E * √2 := by
      rw [eps, yy, hnu, ← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]; congr 1; ring
    linear_combination ϑ * this
  · have e1 : 1 / (2 * dm E) = x / 2 := by rw [hx]; ring
    have e2 : 2 / dm E ^ 2 = 2 * x ^ 2 := by rw [hx]; ring
    rw [e1, e2, abs_le]
    obtain ⟨w, hw⟩ : ∃ w, yy E = 1 + w := ⟨yy E - 1, by ring⟩
    rw [hw] at hy up y1 ⊢
    -- `(1 + w)² (1 - x) = 1`
    have h3 : 2 * w = x + 2 * w * x - w ^ 2 + w ^ 2 * x := by nlinarith
    have w0 : 0 ≤ w := by linarith
    have wx : w ≤ x := by linarith
    have q1 : w ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ w0 wx 2
    have q2 : w * x ≤ x ^ 2 := by nlinarith
    have q3 : 0 ≤ w * x := by positivity
    have q4 : 0 ≤ w ^ 2 * x := by positivity
    have q5 : w ^ 2 * x ≤ x ^ 2 := by nlinarith [sq_nonneg w]
    constructor <;> nlinarith

end scale

/-- The relations between `x = 1/D`, `ε²` and `y`. -/
theorem scale_x {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hD : 2 ≤ Module.finrank ℝ E) :
    ∃ x e y : ℝ, x = 1 / dm E ∧ e = eps E ^ 2 ∧ y = yy E ∧ 0 < x ∧ x ≤ 1 / 2 ∧ 0 < e ∧ 2 * x ≤ e ∧ e ≤ 4 * x ∧
      e - 2 * x ≤ 4 * x ^ 2 ∧ 1 ≤ y ∧ y ≤ 1 + x ∧ |y - 1 - x / 2| ≤ 2 * x ^ 2 := by
  have N2 := two_le_dm hD
  obtain ⟨se, -, y1, -, y3, y4⟩ := scale hD
  have n0 : 0 < dm E := by linarith
  have n1 : 0 < dm E - 1 := by linarith
  have x0 : 0 < 1 / dm E := by positivity
  have x1 : 1 / dm E ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) N2
  obtain ⟨x, hx⟩ : ∃ x, x = 1 / dm E := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = eps E ^ 2 := ⟨_, rfl⟩
  have rel : e * (1 - x) = 2 * x := by rw [he, se, hx]; field_simp
  rw [← hx] at x0 x1
  have e0 : 0 < e := by rw [he, se]; positivity
  refine ⟨x, e, yy E, hx, he, rfl, x0, x1, e0, ?_, ?_, ?_, y1, by rw [hx]; exact y4, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · have a1 : 1 / (2 * dm E) = x / 2 := by rw [hx]; ring
    have a2 : 2 / dm E ^ 2 = 2 * x ^ 2 := by rw [hx]; ring
    rwa [a1, a2] at y3

/-- `res:VarW-limit`, expansion: `r_m = cos θ + F_m(θ)/D + O(D^{-2})` at `t = √D ϑ`, `θ = √2 ϑ`, uniformly for
`ϑ` in `[0, Θ]`. -/
theorem expansion {Θ : ℝ} (hΘ : 0 ≤ Θ) : ∃ C, 0 < C ∧ ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    2 ≤ Module.finrank ℝ E → ∀ ϑ ∈ Icc 0 Θ,
      |rm E (√(dm E) * ϑ) - (cos (√2 * ϑ) + Fm (√2 * ϑ) / dm E)| ≤ C / dm E ^ 2 := by
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * (√2 * Θ) := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; positivity
  obtain ⟨C0, p0, H⟩ := second_order T
  obtain ⟨Cc, pc, tc⟩ := taylor lc T
  obtain ⟨C2, p2, t2⟩ := taylor l2 T
  obtain ⟨C4, p4, t4⟩ := taylor l4 T
  refine ⟨64 * C0 + Cc * T ^ 2 + T + 4 * C2 * T + 4 * C2 + 16 * C4, by positivity, fun E _ _ _ _ _ hD ϑ hϑ => ?_⟩
  obtain ⟨x, e, y, hx, he, hy, x0, x1, e0, e1, e2, e3, y1, y2, y3⟩ := scale_x hD
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = √2 * ϑ := ⟨_, rfl⟩
  have θ0 : 0 ≤ θ := by rw [hθ]; exact mul_nonneg (sqrt_nonneg _) hϑ.1
  have θ1 : 2 * θ ≤ T := by
    rw [hθ, hT]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hϑ.2 (sqrt_nonneg _)) (by norm_num)
  rw [rm_eq hD, (scale hD).2.1, ← hθ, ← hy]
  have τ0 : y * θ ∈ Icc 0 T := ⟨by positivity, by nlinarith⟩
  have h := (H E hD (y * θ) τ0).1
  have e4 : eps E ^ 4 = e ^ 2 := by rw [he]; ring
  have e6 : eps E ^ 6 = e ^ 3 := by rw [he]; ring
  rw [e4, e6, ← he] at h
  have mτ : y * θ ∈ Icc (-T) T := ⟨by linarith [τ0.1], τ0.2⟩
  have mθ : θ ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = y * θ - θ := ⟨_, rfl⟩
  have x2 : 0 ≤ x ^ 2 := sq_nonneg x
  have d1 : |δ| ≤ T * x := by
    rw [hδ, show y * θ - θ = (y - 1) * θ by ring, abs_of_nonneg (by nlinarith)]; nlinarith
  have d2 : |δ - θ * x / 2| ≤ T * x ^ 2 := by
    rw [hδ, show y * θ - θ - θ * x / 2 = θ * (y - 1 - x / 2) by ring, abs_mul, abs_of_nonneg θ0]
    calc θ * |y - 1 - x / 2| ≤ θ * (2 * x ^ 2) := by gcongr
      _ ≤ T * x ^ 2 := by nlinarith
  have d3 : δ ^ 2 ≤ T ^ 2 * x ^ 2 := by
    rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) d1 2
  -- the four contributions
  have A := (tc θ mθ (y * θ) mτ).2.2
  rw [(lc_eq _).1, (lc_eq _).1, (lc_eq _).2, ← hδ] at A
  have A' : |cos (y * θ) - cos θ - -sin θ * δ| ≤ Cc * T ^ 2 * x ^ 2 :=
    A.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left d3 pc)
  have A2 : |sin θ * (δ - θ * x / 2)| ≤ T * x ^ 2 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)).trans d2
  obtain ⟨b1, b2, -⟩ := t2 θ mθ (y * θ) mτ
  rw [← hδ] at b2
  have B1 : |e * (ev l2 (y * θ) - ev l2 θ)| ≤ 4 * C2 * T * x ^ 2 := by
    rw [abs_mul, abs_of_pos e0]
    calc e * |ev l2 (y * θ) - ev l2 θ| ≤ 4 * x * (C2 * (T * x)) :=
          mul_le_mul e2 (b2.trans (mul_le_mul_of_nonneg_left d1 p2)) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have B2 : |(e - 2 * x) * ev l2 θ| ≤ 4 * C2 * x ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ e - 2 * x)]
    calc (e - 2 * x) * |ev l2 θ| ≤ 4 * x ^ 2 * C2 := mul_le_mul e3 b1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have eq2 : e ^ 2 ≤ 16 * x ^ 2 := by
    calc e ^ 2 ≤ (4 * x) ^ 2 := pow_le_pow_left₀ e0.le e2 2
      _ = _ := by ring
  have B3 : |e ^ 2 * ev l4 (y * θ)| ≤ 16 * C4 * x ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg e)]
    calc e ^ 2 * |ev l4 (y * θ)| ≤ 16 * x ^ 2 * C4 :=
          mul_le_mul eq2 (t4 (y * θ) mτ (y * θ) mτ).1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have B4 : C0 * e ^ 3 ≤ 64 * C0 * x ^ 2 := by
    have : e ^ 3 ≤ 64 * x ^ 2 := by
      calc e ^ 3 = e ^ 2 * e := by ring
        _ ≤ 16 * x ^ 2 * (4 * x) := mul_le_mul eq2 e2 e0.le (by positivity)
        _ ≤ 64 * x ^ 2 := by nlinarith
    calc C0 * e ^ 3 ≤ C0 * (64 * x ^ 2) := mul_le_mul_of_nonneg_left this p0.le
      _ = _ := by ring
  have goal_eq : co E 1 1 0 (y * θ) - (cos θ + Fm θ / dm E) =
      (co E 1 1 0 (y * θ) - (cos (y * θ) + e * ev l2 (y * θ) + e ^ 2 * ev l4 (y * θ))) +
        (cos (y * θ) - cos θ - -sin θ * δ) - sin θ * (δ - θ * x / 2) + e * (ev l2 (y * θ) - ev l2 θ) +
        (e - 2 * x) * ev l2 θ + e ^ 2 * ev l4 (y * θ) := by
    rw [Fm_eq, div_eq_mul_one_div _ (dm E), ← hx]; ring
  have rhs : (64 * C0 + Cc * T ^ 2 + T + 4 * C2 * T + 4 * C2 + 16 * C4) / dm E ^ 2 =
      64 * C0 * x ^ 2 + Cc * T ^ 2 * x ^ 2 + T * x ^ 2 + 4 * C2 * T * x ^ 2 + 4 * C2 * x ^ 2 + 16 * C4 * x ^ 2 := by
    rw [hx]; ring
  rw [goal_eq, rhs]
  have h' := h.trans B4
  rw [abs_le] at *
  constructor <;> linarith [h'.1, h'.2, A'.1, A'.2, A2.1, A2.2, B1.1, B1.2, B2.1, B2.2, B3.1, B3.2]

/-! ### The recurrence -/

/-- `r_m` as a function of `θ = √2 ϑ`. -/
noncomputable def rr (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (θ : ℝ) : ℝ := rm E (√(dm E) * (θ / √2))

theorem rr_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hD : 2 ≤ Module.finrank ℝ E) (θ : ℝ) :
    rr E θ = co E 1 1 0 (yy E * θ) := by
  have : √2 * (θ / √2) = θ := by field_simp
  rw [rr, rm_eq hD, (scale hD).2.1, this]

set_option maxHeartbeats 1000000 in
/-- The place and the depth of the recurrence in terms of `e = ε²` and `τ = 2π + δ`. -/
theorem local_max : ∃ K, 0 < K ∧ ∃ e₀, 0 < e₀ ∧ ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    2 ≤ Module.finrank ℝ E → eps E ^ 2 ≤ e₀ → yy E ≤ 7 / 6 → ∀ θ ∈ Icc π (3 * π),
      IsMaxOn (rr E) (Icc π (3 * π)) θ →
      |yy E * θ - 2 * π - eps E ^ 2 * (π / 3)| ≤ K * (eps E ^ 2) ^ 2 ∧
        |1 - rr E θ - (eps E ^ 2) ^ 2 * (π ^ 2 / 36)| ≤ K * (eps E ^ 2) ^ 3 := by
  have pi0 := pi_pos
  have pi3 := pi_gt_three
  have pi4 : π < 3.15 := pi_lt_d2
  obtain ⟨T, hT⟩ : ∃ T, T = 4 * π := ⟨_, rfl⟩
  obtain ⟨C0, p0, H⟩ := second_order T
  obtain ⟨C2, p2, t2⟩ := taylor l2 T
  obtain ⟨C4, p4, t4⟩ := taylor l4 T
  obtain ⟨Cs, ps, ts⟩ := taylor (dl lc) T
  obtain ⟨D2, q2, u2⟩ := taylor (dl l2) T
  obtain ⟨D4, q4, u4⟩ := taylor (dl l4) T
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = 1 + 2 * C0 + C2 + C4 := ⟨_, rfl⟩
  have k1 : 1 ≤ K1 := by rw [hK1]; linarith
  obtain ⟨K3, hK3⟩ : ∃ K3, K3 = 2 * (2 + D2 + D4 + C0) := ⟨_, rfl⟩
  have k3 : 0 < K3 := by rw [hK3]; linarith
  obtain ⟨K4, hK4⟩ : ∃ K4, K4 = D2 * K3 + D4 + C0 + Cs * K3 ^ 2 := ⟨_, rfl⟩
  have k4 : 0 < K4 := by rw [hK4]; positivity
  obtain ⟨K5, hK5⟩ : ∃ K5, K5 = K4 ^ 2 + K3 ^ 4 + C2 * K3 ^ 2 + C4 * K3 + C0 := ⟨_, rfl⟩
  have k5 : 0 < K5 := by rw [hK5]; positivity
  refine ⟨K4 + K5, by positivity, min 1 (1 / (32 * K1)), by positivity, fun E _ _ _ _ _ hD he₀ hy θ hθ hmax => ?_⟩
  obtain ⟨-, -, y1, -, -, -⟩ := scale hD
  have e0 : 0 < eps E ^ 2 := pow_pos (eps_pos hD) 2
  have ee4 : eps E ^ 4 = (eps E ^ 2) ^ 2 := by ring
  have ee6 : eps E ^ 6 = (eps E ^ 2) ^ 3 := by ring
  have fr := rr_eq (E := E) hD
  have H' : ∀ τ ∈ Icc 0 T, |co E 1 1 0 τ - (cos τ + eps E ^ 2 * ev l2 τ + (eps E ^ 2) ^ 2 * ev l4 τ)| ≤
      C0 * (eps E ^ 2) ^ 3 ∧ ∃ d, HasDerivAt (co E 1 1 0) d τ ∧
        |d - (-sin τ + eps E ^ 2 * dv l2 τ + (eps E ^ 2) ^ 2 * dv l4 τ)| ≤ C0 * (eps E ^ 2) ^ 3 := fun τ hτ => by
    have := H E hD τ hτ
    rwa [ee4, ee6] at this
  obtain ⟨e, he⟩ : ∃ e, e = eps E ^ 2 := ⟨_, rfl⟩
  obtain ⟨y, hyy⟩ : ∃ y, y = yy E := ⟨_, rfl⟩
  rw [← he] at he₀ e0 H' ⊢
  rw [← hyy] at hy y1 fr ⊢
  clear H ee4 ee6
  have e1 : e ≤ 1 := he₀.trans (min_le_left _ _)
  have e2 : 32 * K1 * e ≤ 1 := by
    have := he₀.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have ee : e ^ 2 ≤ e := by nlinarith
  have eee : e ^ 3 ≤ e ^ 2 := by nlinarith [sq_nonneg e]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = y * θ := ⟨_, rfl⟩
  have τ1 : π ≤ τ := by rw [hτ]; nlinarith [hθ.1]
  have τ2 : τ ≤ 7 / 2 * π := by rw [hτ]; nlinarith [hθ.2, hθ.1]
  have mτ : τ ∈ Icc 0 T := ⟨by linarith, by rw [hT]; linarith⟩
  have mτ' : τ ∈ Icc (-T) T := ⟨by rw [hT]; linarith, mτ.2⟩
  have mp : 2 * π ∈ Icc 0 T := ⟨by linarith, by rw [hT]; linarith⟩
  have mp' : 2 * π ∈ Icc (-T) T := ⟨by rw [hT]; linarith, mp.2⟩
  obtain ⟨at0, at1, at4⟩ := at_turn
  -- the maximum is at least the value at `τ = 2π`
  have base : co E 1 1 0 (2 * π) ≤ co E 1 1 0 τ := by
    have m : 2 * π / y ∈ Icc π (3 * π) := by
      constructor
      · rw [le_div_iff₀ (by linarith)]; nlinarith
      · rw [div_le_iff₀ (by linarith)]; nlinarith
    have h := hmax m
    simp only [mem_setOf_eq] at h
    rw [fr, fr, ← hτ] at h
    have : y * (2 * π / y) = 2 * π := by field_simp
    rwa [this] at h
  have v0 := (H' (2 * π) mp).1
  rw [at0, at4, cos_two_pi] at v0
  obtain ⟨v1, d, hd, v2⟩ := H' τ mτ
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = τ - 2 * π := ⟨_, rfl⟩
  have cδ : cos τ = cos δ := by rw [hδ, cos_sub_two_pi]
  have sδ : sin τ = sin δ := by rw [hδ, sin_sub_two_pi]
  have f2 := (t2 τ mτ' τ mτ').1
  have f4 := (t4 τ mτ' τ mτ').1
  have g2 : |e * ev l2 τ| ≤ e * C2 := by rw [abs_mul, abs_of_pos e0]; gcongr
  have g4 : |e ^ 2 * ev l4 τ| ≤ e ^ 2 * C4 := by rw [abs_mul, abs_of_pos (by positivity : 0 < e ^ 2)]; gcongr
  have low : 1 - K1 * e ≤ cos δ := by
    rw [cδ] at v1
    have r1 := (abs_le.mp v0).1
    have r2 := (abs_le.mp v1).2
    have r3 := (abs_le.mp g2).2
    have r4 := (abs_le.mp g4).2
    have r5 : e ^ 2 * (π ^ 2 / 12) ≤ e := by
      have : π ^ 2 / 12 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg e]
    have r6 : C0 * e ^ 3 ≤ C0 * e := mul_le_mul_of_nonneg_left (eee.trans ee) p0.le
    have r7 : e ^ 2 * C4 ≤ e * C4 := mul_le_mul_of_nonneg_right ee p4
    rw [hK1]; linarith
  have δ1 : |δ| ≤ π := by
    rw [abs_le]
    refine ⟨by rw [hδ]; linarith, ?_⟩
    by_contra hn
    have : cos δ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by rw [hδ]; linarith)
    nlinarith
  have δ2 : |δ| ≤ 1 := by
    have q := cos_le_one_sub_mul_cos_sq δ1
    have h : 2 / π ^ 2 * δ ^ 2 ≤ K1 * e := by linarith
    have p : 1 / 16 ≤ 2 / π ^ 2 * (1 / 2) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    by_contra hn
    have : 1 ≤ δ ^ 2 := by rw [← sq_abs]; nlinarith [not_le.mp hn]
    have : 2 / π ^ 2 * 1 ≤ 2 / π ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith
  -- the derivative vanishes at the maximum
  have d0 : d = 0 := by
    have dl := (abs_le.mp δ2).1
    have dr := (abs_le.mp δ2).2
    have l1 : π < θ := by
      by_contra hn
      have : τ ≤ 7 / 6 * π := by rw [hτ]; nlinarith [hθ.1]
      linarith
    have l2 : θ < 3 * π := by
      have : θ ≤ τ := by rw [hτ]; nlinarith [hθ.1]
      linarith
    have lm : IsLocalMax (rr E) θ := hmax.isLocalMax (Icc_mem_nhds l1 l2)
    have hr : HasDerivAt (rr E) (d * y) θ := by
      have a : HasDerivAt (fun θ => y * θ) y θ := by simpa using (hasDerivAt_id' θ).const_mul y
      have b : HasDerivAt (co E 1 1 0) d (y * θ) := by rw [← hτ]; exact hd
      have := HasDerivAt.comp θ b a
      have e : rr E = co E 1 1 0 ∘ fun θ => y * θ := funext fr
      rwa [e]
    have := lm.hasDerivAt_eq_zero hr
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · linarith
  rw [d0, sδ] at v2
  -- `sin δ = e π/3 + O(e |δ|) + O(e²)`
  have w1 := (u2 (2 * π) mp' τ mτ').2.1
  rw [← dv_eq, ← dv_eq, at1, ← hδ] at w1
  have w4 := (u4 τ mτ' τ mτ').1
  rw [← dv_eq] at w4
  have s1 : |sin δ - e * (π / 3)| ≤ D2 * e * |δ| + (D4 + C0) * e ^ 2 := by
    have a1 : |e * (dv l2 τ - π / 3)| ≤ D2 * e * |δ| := by
      rw [abs_mul, abs_of_pos e0]; calc e * |dv l2 τ - π / 3| ≤ e * (D2 * |δ|) := by gcongr
        _ = _ := by ring
    have a2 : |e ^ 2 * dv l4 τ| ≤ D4 * e ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < e ^ 2), mul_comm]; gcongr
    have a3 : C0 * e ^ 3 ≤ C0 * e ^ 2 := mul_le_mul_of_nonneg_left eee p0.le
    have v3 := v2.trans a3
    rw [abs_le] at *
    constructor <;> linarith [v3.1, v3.2, a1.1, a1.2, a2.1, a2.2]
  have δ3 : |δ| ≤ K3 * e := by
    have j : 2 / π * |δ| ≤ |sin δ| := mul_abs_le_abs_sin (by linarith)
    have j2 : 1 / 2 * |δ| ≤ 2 / π * |δ| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [div_le_div_iff₀ (by norm_num) pi0]; linarith
    have j3 : |sin δ| ≤ |sin δ - e * (π / 3)| + e * (π / 3) := by
      have := abs_add_le (sin δ - e * (π / 3)) (e * (π / 3))
      rw [sub_add_cancel, abs_of_nonneg (by positivity : 0 ≤ e * (π / 3))] at this; exact this
    have j4 : D2 * e * |δ| ≤ D2 * e := mul_le_of_le_one_right (by positivity) δ2
    have j5 : (D4 + C0) * e ^ 2 ≤ (D4 + C0) * e := mul_le_mul_of_nonneg_left ee (by linarith)
    have j6 : e * (π / 3) ≤ 2 * e := by nlinarith
    rw [hK3]; linarith
  -- `sin δ = δ + O(δ²)`
  have δ4 : δ ^ 2 ≤ K3 ^ 2 * e ^ 2 := by
    rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) δ3 2
  have s2 : |sin δ - δ| ≤ Cs * (K3 ^ 2 * e ^ 2) := by
    have a := (ts (2 * π) mp' τ mτ').2.2
    have b1 : ∀ z, ev (dl lc) z = -sin z := fun z => by rw [← dv_eq, (lc_eq z).2]
    have b2 : dv (dl lc) (2 * π) = -1 := by
      have : cos ((1 : ℕ) * (2 * π)) = 1 := by simp
      simp only [lc, dl, dv, this]; simp
    rw [b1, b1, b2, sin_two_pi, sδ, ← hδ] at a
    have : |sin δ - δ| = |-sin δ - -0 - -1 * δ| := by rw [← abs_neg]; congr 1; ring
    rw [this]; exact a.trans (mul_le_mul_of_nonneg_left δ4 ps)
  have loc : |δ - e * (π / 3)| ≤ K4 * e ^ 2 := by
    have a1 : D2 * e * |δ| ≤ D2 * K3 * e ^ 2 := by
      calc D2 * e * |δ| ≤ D2 * e * (K3 * e) := by gcongr
        _ = _ := by ring
    have : δ - e * (π / 3) = (sin δ - e * (π / 3)) - (sin δ - δ) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [hK4]; linarith
  constructor
  · rw [← hτ, ← hδ]; exact loc.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  -- the depth
  · rw [fr, ← hτ]
    have cb := cos_bound δ2
    have c4 : |δ| ^ 4 * (5 / 96) ≤ K3 ^ 4 * e ^ 3 := by
      have a : |δ| ^ 4 ≤ (K3 * e) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) δ3 4
      have b : (K3 * e) ^ 4 ≤ K3 ^ 4 * e ^ 3 := by
        rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc e ^ 4 = e ^ 3 * e := by ring
          _ ≤ e ^ 3 * 1 := mul_le_mul_of_nonneg_left e1 (by positivity)
          _ = e ^ 3 := by ring
      have : 0 ≤ |δ| ^ 4 := by positivity
      linarith
    have b2 := (t2 (2 * π) mp' τ mτ').2.2
    rw [at0, at1, ← hδ, sub_zero] at b2
    have b2' : |e * (ev l2 τ - π / 3 * δ)| ≤ C2 * K3 ^ 2 * e ^ 3 := by
      rw [abs_mul, abs_of_pos e0]
      calc e * |ev l2 τ - π / 3 * δ| ≤ e * (C2 * (K3 ^ 2 * e ^ 2)) := by
            gcongr; exact b2.trans (mul_le_mul_of_nonneg_left δ4 p2)
        _ = _ := by ring
    have b4 := (t4 (2 * π) mp' τ mτ').2.1
    rw [at4, ← hδ] at b4
    have b4' : |e ^ 2 * (ev l4 τ - -(π ^ 2 / 12))| ≤ C4 * K3 * e ^ 3 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < e ^ 2)]
      calc e ^ 2 * |ev l4 τ - -(π ^ 2 / 12)| ≤ e ^ 2 * (C4 * (K3 * e)) := by
            gcongr; exact b4.trans (mul_le_mul_of_nonneg_left δ3 p4)
        _ = _ := by ring
    have sq : (δ - e * (π / 3)) ^ 2 ≤ K4 ^ 2 * e ^ 3 := by
      rw [← sq_abs]
      calc |δ - e * (π / 3)| ^ 2 ≤ (K4 * e ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) loc 2
        _ = K4 ^ 2 * (e ^ 3 * e) := by ring
        _ ≤ K4 ^ 2 * (e ^ 3 * 1) := by gcongr
        _ = _ := by ring
    have sq0 := sq_nonneg (δ - e * (π / 3))
    rw [cδ] at v1
    have id : 1 - co E 1 1 0 τ - e ^ 2 * (π ^ 2 / 36) = (δ - e * (π / 3)) ^ 2 / 2 -
        (cos δ - (1 - δ ^ 2 / 2)) - e * (ev l2 τ - π / 3 * δ) - e ^ 2 * (ev l4 τ - -(π ^ 2 / 12)) -
        (co E 1 1 0 τ - (cos δ + e * ev l2 τ + e ^ 2 * ev l4 τ)) := by ring
    rw [id]
    have fin : (K4 + K5) * e ^ 3 = K4 * e ^ 3 + (K4 ^ 2 * e ^ 3 + K3 ^ 4 * e ^ 3 + C2 * K3 ^ 2 * e ^ 3 +
        C4 * K3 * e ^ 3 + C0 * e ^ 3) := by rw [hK5]; ring
    have e3 : 0 ≤ K4 * e ^ 3 := by positivity
    have cb' := cb.trans c4
    rw [fin]
    rw [abs_le] at *
    constructor <;> linarith [cb'.1, cb'.2, b2'.1, b2'.2, b4'.1, b4'.2, v1.1, v1.2]

theorem continuous_rr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hD : 2 ≤ Module.finrank ℝ E) : Continuous (rr E) := by
  have c : Continuous (co E 1 1 0) :=
    continuous_iff_continuousAt.mpr fun τ => (co_deriv hD 1 1 0 τ).continuousAt
  have : rr E = co E 1 1 0 ∘ fun θ => yy E * θ := funext (rr_eq hD)
  rw [this]; exact c.comp (continuous_const.mul continuous_id)

/-- `res:VarW-limit`, recurrence: over `π ≤ θ ≤ 3π` the correlation `r_m` is largest at
`θ = 2π(1 - 1/(6D)) + O(D^{-2})`, and there `1 - r_m = π²/(9D²) + O(D^{-3})`. -/
theorem recurrence : ∃ C, 0 < C ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    D₀ ≤ Module.finrank ℝ E → (∃ θ ∈ Icc π (3 * π), IsMaxOn (rr E) (Icc π (3 * π)) θ) ∧
      ∀ θ ∈ Icc π (3 * π), IsMaxOn (rr E) (Icc π (3 * π)) θ →
        |θ - 2 * π * (1 - 1 / (6 * dm E))| ≤ C / dm E ^ 2 ∧
          |1 - rr E θ - π ^ 2 / (9 * dm E ^ 2)| ≤ C / dm E ^ 3 := by
  have pi0 := pi_pos
  have pi4 : π < 3.15 := pi_lt_d2
  obtain ⟨K, K0, e₀, he₀, H⟩ := local_max
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / e₀)
  refine ⟨64 * K + 18, by positivity, max 6 m, (by norm_num : 2 ≤ 6).trans (le_max_left _ _),
    fun E _ _ _ _ _ hD => ⟨?_, fun θ hθ hmax => ?_⟩⟩
  · have h2 : 2 ≤ Module.finrank ℝ E := ((by norm_num : 2 ≤ 6).trans (le_max_left _ _)).trans hD
    exact isCompact_Icc.exists_isMaxOn ⟨π, le_rfl, by linarith⟩ (continuous_rr h2).continuousOn
  have h6 : 6 ≤ Module.finrank ℝ E := (le_max_left _ _).trans hD
  have h2 : 2 ≤ Module.finrank ℝ E := by omega
  have d6 : (6 : ℝ) ≤ dm E := by rw [dm]; exact_mod_cast h6
  have dm' : (m : ℝ) ≤ dm E := by rw [dm]; exact_mod_cast (le_max_right _ _).trans hD
  obtain ⟨x, e, y, hx, he, hy, x0, x1, e0, e1, e2, e3, y1, y2, y3⟩ := scale_x h2
  have n0 : 0 < dm E := by linarith
  have x6 : x ≤ 1 / 6 := by rw [hx]; exact one_div_le_one_div_of_le (by norm_num) d6
  have small : e ≤ e₀ := by
    refine e2.trans ?_
    have : 4 / e₀ < dm E := hm.trans_le dm'
    rw [div_lt_iff₀ he₀] at this
    rw [hx, mul_one_div, div_le_iff₀ n0]; linarith
  obtain ⟨loc, dep⟩ := H E h2 (by rwa [← he]) (by rw [← hy]; linarith) θ hθ hmax
  rw [← he, ← hy] at loc
  rw [← he] at dep
  have x2 : 0 < x ^ 2 := by positivity
  have eq2 : e ^ 2 ≤ 16 * x ^ 2 := by
    calc e ^ 2 ≤ (4 * x) ^ 2 := pow_le_pow_left₀ e0.le e2 2
      _ = _ := by ring
  have eq3 : e ^ 3 ≤ 64 * x ^ 3 := by
    calc e ^ 3 ≤ (4 * x) ^ 3 := pow_le_pow_left₀ e0.le e2 3
      _ = _ := by ring
  constructor
  · have r1 : 1 / (6 * dm E) = x / 6 := by rw [hx]; ring
    have r2 : (64 * K + 18) / dm E ^ 2 = (64 * K + 18) * x ^ 2 := by rw [hx]; ring
    rw [r1, r2]
    obtain ⟨η, hη⟩ : ∃ η, η = y - 1 - x / 2 := ⟨_, rfl⟩
    rw [← hη] at y3
    have ye : y = 1 + x / 2 + η := by rw [hη]; ring
    have id : y * (θ - 2 * π * (1 - x / 6)) = (y * θ - 2 * π - e * (π / 3)) + (e - 2 * x) * (π / 3) +
        π * x ^ 2 / 6 - 2 * π * (1 - x / 6) * η := by
      have : 2 * π * (1 - x / 6) * y = 2 * π * (1 - x / 6) * (1 + x / 2 + η) := by rw [← ye]
      linear_combination -this
    have b1 : |y * (θ - 2 * π * (1 - x / 6))| ≤ (64 * K + 18) * x ^ 2 := by
      have c1 : K * e ^ 2 ≤ 16 * K * x ^ 2 := by
        calc K * e ^ 2 ≤ K * (16 * x ^ 2) := by gcongr
          _ = _ := by ring
      have c2 : (e - 2 * x) * (π / 3) ≤ 4 * x ^ 2 * (π / 3) := by gcongr
      have c2' : 0 ≤ (e - 2 * x) * (π / 3) := mul_nonneg (by linarith) (by positivity)
      have c3 : |2 * π * (1 - x / 6) * η| ≤ 2 * π * (2 * x ^ 2) := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
        have : 2 * π * (1 - x / 6) ≤ 2 * π := by nlinarith
        exact mul_le_mul this y3 (abs_nonneg _) (by positivity)
      have c4 : π * x ^ 2 ≤ 3.15 * x ^ 2 := mul_le_mul_of_nonneg_right pi4.le x2.le
      have c5 : 0 < π * x ^ 2 := by positivity
      have c6 : 0 < K * x ^ 2 := by positivity
      have loc' := loc.trans c1
      rw [id]
      rw [abs_le] at *
      constructor <;> linarith [loc'.1, loc'.2, c3.1, c3.2]
    rw [abs_mul, abs_of_pos (by linarith : 0 < y)] at b1
    exact (le_mul_of_one_le_left (abs_nonneg _) y1).trans b1
  · have r1 : π ^ 2 / (9 * dm E ^ 2) = π ^ 2 * x ^ 2 / 9 := by rw [hx]; field_simp
    have r2 : (64 * K + 18) / dm E ^ 3 = (64 * K + 18) * x ^ 3 := by rw [hx]; ring
    rw [r1, r2]
    have x3 : 0 < x ^ 3 := by positivity
    have c1 : K * e ^ 3 ≤ 64 * K * x ^ 3 := by
      calc K * e ^ 3 ≤ K * (64 * x ^ 3) := by gcongr
        _ = _ := by ring
    have p2 : π ^ 2 ≤ 10 := by nlinarith
    have c2 : (e - 2 * x) * (e + 2 * x) ≤ 4 * x ^ 2 * (6 * x) :=
      mul_le_mul e3 (by linarith) (by positivity) (by positivity)
    have c3 : 0 ≤ (e - 2 * x) * (e + 2 * x) := mul_nonneg (by linarith) (by positivity)
    have c4 : π ^ 2 / 36 * ((e - 2 * x) * (e + 2 * x)) ≤ 10 / 36 * (4 * x ^ 2 * (6 * x)) :=
      mul_le_mul (by linarith) c2 c3 (by norm_num)
    have c5 : 0 ≤ π ^ 2 / 36 * ((e - 2 * x) * (e + 2 * x)) := by positivity
    have id : 1 - rr E θ - π ^ 2 * x ^ 2 / 9 = (1 - rr E θ - e ^ 2 * (π ^ 2 / 36)) +
        π ^ 2 / 36 * ((e - 2 * x) * (e + 2 * x)) := by ring
    have dep' := dep.trans c1
    rw [id]
    rw [abs_le] at *
    constructor <;> nlinarith [dep'.1, dep'.2]

/-! ### The limit at fixed `ϑ` -/

theorem rm_limit {ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    Tendsto (fun n => rm (Sp n) (√(dm (Sp n)) * ϑ)) atTop (𝓝 (cos (√2 * ϑ))) := by
  obtain ⟨C, -, H⟩ := expansion hϑ
  have d : Tendsto (fun n : ℕ => dm (Sp n)) atTop atTop := by
    have : (fun n : ℕ => dm (Sp n)) = fun n : ℕ => (n : ℝ) + 1 := funext fun n => by simp [dm]
    rw [this]; exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have a : Tendsto (fun n : ℕ => cos (√2 * ϑ) + Fm (√2 * ϑ) / dm (Sp n)) atTop (𝓝 (cos (√2 * ϑ) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop d)
  have b : Tendsto (fun n : ℕ => rm (Sp n) (√(dm (Sp n)) * ϑ) - (cos (√2 * ϑ) + Fm (√2 * ϑ) / dm (Sp n)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp d) :
      Tendsto (fun n : ℕ => C / dm (Sp n) ^ 2) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact H (Sp n) (by simp; omega) ϑ ⟨hϑ, le_rfl⟩
  have := b.add a
  simpa using this

/-- `res:VarW-limit`, profile: the leading coefficient `D/(36(D-1)) (1 - r_m)` of `Var W/(D h_⊥⁴)` in
`thm:energy`(i) tends to `sin²(ϑ/√2)/18`. -/
theorem profile {ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    Tendsto (fun n => dm (Sp n) / (36 * (dm (Sp n) - 1)) * (1 - rm (Sp n) (√(dm (Sp n)) * ϑ))) atTop
      (𝓝 (1 / 18 * sin (ϑ / √2) ^ 2)) := by
  have e : ∀ n : ℕ, dm (Sp n) = (n : ℝ) + 1 := fun n => by simp [dm]
  have a : Tendsto (fun n : ℕ => dm (Sp n) / (36 * (dm (Sp n) - 1))) atTop (𝓝 (1 / 36)) := by
    have h : Tendsto (fun n : ℕ => 1 / 36 + 1 / 36 * (1 / (n : ℝ))) atTop (𝓝 (1 / 36 + 1 / 36 * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat)
    rw [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    rw [e, add_sub_cancel_right]; field_simp
  have b := a.mul (tendsto_const_nhds.sub (rm_limit hϑ) (a := (1 : ℝ)))
  have c : 1 / 36 * (1 - cos (√2 * ϑ)) = 1 / 18 * sin (ϑ / √2) ^ 2 := by
    have h2 : √2 * ϑ = 2 * (ϑ / √2) := by
      have : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
      field_simp; linear_combination ϑ * this
    rw [h2, cos_two_mul, sin_sq]; ring
  rwa [c] at b

end RTS.LargeVarW
