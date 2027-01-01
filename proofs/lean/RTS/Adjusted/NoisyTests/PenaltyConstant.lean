import RTS.Dynamics.ProductTargets.AcceptanceOfGaussian
import RTS.Adjusted.NoisyTests.PenaltyTest

/-!
# Numbers of the penalty test (paper: `prop:f-batch-tests`)

The penalty test with noise level `s` accepts a pair and its swap with a mean probability of at most `2Φ(-s/2)`. The cost of an
effective sample depends on the maximum of `2 s² Φ(-s/2)` over `s`. `max_le` and `cap_max` bound it by `4/3.01`.
-/

open Real Filter Topology ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace RTS.PenaltyConst

open Tuning

/-- The factor of the standard normal density on `ℝ`. -/
noncomputable def kk : ℝ := (√(2 * π))⁻¹

theorem kk_bounds : 0.39894 < kk ∧ kk < 0.39895 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have p : 0 < 2 * π := by positivity
  have k0 : 0 < kk := by unfold kk; positivity
  have k2 : kk ^ 2 * (2 * π) = 1 := by
    unfold kk; rw [inv_pow, sq_sqrt p.le]; exact inv_mul_cancel₀ p.ne'
  constructor
  · by_contra h
    have := pow_le_pow_left₀ k0.le (not_lt.mp h) 2
    nlinarith
  · by_contra h
    have := pow_le_pow_left₀ (by norm_num) (not_lt.mp h) 2
    nlinarith

/-- `e^{-y²/2}` against its Taylor polynomial on `|y| ≤ r`. -/
theorem taylor_gen {y r : ℝ} (hy : |y| ≤ r) (hr : r ^ 2 / 2 ≤ 1) : |exp (-(y ^ 2 / 2)) -
    (1 - y ^ 2 / 2 + y ^ 4 / 8 - y ^ 6 / 48 + y ^ 8 / 384 - y ^ 10 / 3840)| ≤ (r ^ 2 / 2) ^ 6 * (7 / 4320) := by
  have h2 : y ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  have ha : |-(y ^ 2 / 2)| = y ^ 2 / 2 := by rw [abs_neg, abs_of_nonneg (by positivity)]
  have h := Real.exp_bound (x := -(y ^ 2 / 2)) (by rw [ha]; linarith) (n := 6) (by norm_num)
  rw [ha] at h
  have e : ∑ m ∈ range 6, (-(y ^ 2 / 2)) ^ m / (m.factorial : ℝ) =
      1 - y ^ 2 / 2 + y ^ 4 / 8 - y ^ 6 / 48 + y ^ 8 / 384 - y ^ 10 / 3840 := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring
  rw [e] at h
  refine h.trans ?_
  have h6 : (y ^ 2 / 2) ^ 6 ≤ (r ^ 2 / 2) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
  refine (mul_le_mul_of_nonneg_right h6 (by positivity)).trans (le_of_eq ?_)
  norm_num [Nat.factorial]

theorem Phi_zero : Phi 0 = 1 / 2 := by
  have h : ENNReal.ofReal (Phi 0) = gaussianReal 0 1 (Set.Iic 0) := ofReal_cdf _ _
  rw [FluctAll.half] at h
  have := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (Phi_pos 0).le] at this
  rw [this]; simp

theorem phi_kk (x : ℝ) : phi x = kk * exp (-(x ^ 2 / 2)) := by rw [phi_eq, kk]; congr 2; ring

theorem hasDerivAt_tail (x : ℝ) : HasDerivAt (fun x => Phi (-x)) (-phi x) x := by
  have := (hasDerivAt_Phi (-x)).comp x (hasDerivAt_neg x)
  rw [phi_neg] at this
  exact this.congr_deriv (by ring)

theorem tail_tendsto : Tendsto (fun x => Phi (-x)) atTop (𝓝 0) := (tendsto_cdf_atBot _).comp tendsto_neg_atTop_atBot

theorem gauss_tendsto : Tendsto (fun x : ℝ => exp (-(x ^ 2 / 2))) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos)

/-- **The constant of the penalty test**: `2 s² Φ(-s/2) ≤ 4/3.01 ≈ 1.3289` for every noise level `s ≥ 0`. The maximum is
`1.3257…`, at `s = 2.381…` (numerically, `test_penalty_constants`). -/
theorem max_le {s : ℝ} (hs : 0 ≤ s) : 2 * s ^ 2 * Phi (-s / 2) ≤ 4 / 3.01 := by
  obtain ⟨k1, k2⟩ := kk_bounds
  have k0 : 0 < kk := by linarith
  -- `φ` at the point `1.192`, just above the half of the maximizer
  have T := abs_le.mp ((taylor_gen (y := 1.192) (r := 1.192) (by norm_num) (by norm_num)))
  -- the tail at this point
  have dp : ∀ (n : ℕ) (y : ℝ), HasDerivAt (fun y : ℝ => y ^ (n + 1) / (n + 1)) (y ^ n) y := fun n y => by
    refine ((hasDerivAt_pow (n + 1) y).div_const (n + 1 : ℝ)).congr_deriv ?_
    have : (n + 1 : ℝ) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]; push_cast; field_simp
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun y => Phi (-y) + kk * (y ^ (0 + 1) / ((0:ℕ) + 1) - y ^ (2 + 1) / ((2:ℕ) + 1) / 2 +
      y ^ (4 + 1) / ((4:ℕ) + 1) / 8 - y ^ (6 + 1) / ((6:ℕ) + 1) / 48 + y ^ (8 + 1) / ((8:ℕ) + 1) / 384 -
      y ^ (10 + 1) / ((10:ℕ) + 1) / 3840 - y * 2.1e-4) := ⟨_, rfl⟩
  have d : ∀ y, HasDerivAt F (-phi y + kk * (1 - y ^ 2 / 2 + y ^ 4 / 8 - y ^ 6 / 48 + y ^ 8 / 384 - y ^ 10 / 3840 - 2.1e-4)) y :=
    fun y => by
      rw [hF]
      refine ((hasDerivAt_tail y).add ((((((((dp 0 y).sub ((dp 2 y).div_const 2)).add ((dp 4 y).div_const 8)).sub
        ((dp 6 y).div_const 48)).add ((dp 8 y).div_const 384)).sub ((dp 10 y).div_const 3840)).sub
        ((hasDerivAt_id' y).mul_const 2.1e-4)).const_mul kk)).congr_deriv ?_
      ring
  have m : AntitoneOn F (Set.Icc 0 1.192) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun y _ => (d y).continuousAt.continuousWithinAt)
      (fun y _ => (d y).differentiableAt.differentiableWithinAt) fun y hy => by
        rw [interior_Icc] at hy
        have hy' : |y| ≤ 1.192 := abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩
        have t := (abs_le.mp ((taylor_gen hy' (by norm_num)).trans (by norm_num : _ ≤ (2.1e-4 : ℝ)))).1
        rw [(d y).deriv, phi_kk]
        nlinarith
  have h := m ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (0:ℝ) ≤ 1.192)
  rw [hF] at h
  norm_num [Phi_zero] at h T
  have E : phi 1.192 = kk * exp (-(1.192 ^ 2 / 2)) := phi_kk _
  norm_num at E
  have g : 4 * Phi (-1.192) - 2.384 * phi 1.192 ≤ 0 := by norm_num; rw [E]; nlinarith
  have top : 4 * 1.192 ^ 3 * phi 1.192 ≤ 4 / 3.01 := by norm_num; rw [E]; nlinarith
  -- so the maximizer `w` is at most `2 · 1.192`
  obtain ⟨w, w0, hw, hmax⟩ := exists_unique_max (p := 2) two_pos
  have w1 : w ≤ 2.384 := by
    obtain ⟨r, r0, -, pos, neg⟩ := exists_root (c := 4) (by norm_num)
    have hG : G 4 w = 0 := by rw [G]; linarith
    by_contra h
    have : 0 < G 4 2.384 := pos _ (by norm_num) ((not_le.mp h).trans_le (not_lt.mp fun h => (neg w h).ne hG))
    rw [G, show (-2.384 : ℝ) / 2 = -1.192 by norm_num, show (2.384 : ℝ) / 2 = 1.192 by norm_num] at this
    linarith
  have h1 : 2 * s ^ 2 * Phi (-s / 2) ≤ 2 * w ^ 2 * Phi (-w / 2) := by
    rcases eq_or_ne s w with rfl | hs'
    · exact le_rfl
    · have := hmax s hs hs'
      rw [rpow_two, rpow_two] at this; linarith
  -- and `x³ φ(x)` increases up to there
  obtain ⟨x, hx⟩ : ∃ x, x = w / 2 := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have x1 : x ≤ 1.192 := by rw [hx]; linarith
  have h2 : x ^ 3 * phi x ≤ 1.192 ^ 3 * phi 1.192 := by
    have e : phi 1.192 = phi x * exp (-((1.192 ^ 2 - x ^ 2) / 2)) := by
      rw [phi_kk, phi_kk, mul_assoc, ← exp_add]; congr 2; ring
    have b := add_one_le_exp (-((1.192 ^ 2 - x ^ 2) / 2))
    have p : x ^ 3 ≤ 1.192 ^ 3 * (-((1.192 ^ 2 - x ^ 2) / 2) + 1) := by
      norm_num at x1 ⊢
      nlinarith [mul_nonneg x0 (sub_nonneg.mpr x1), mul_nonneg (mul_nonneg x0 x0) (sub_nonneg.mpr x1)]
    rw [e]
    nlinarith [phi_pos x, mul_le_mul_of_nonneg_left (p.trans (mul_le_mul_of_nonneg_left b (by norm_num))) (phi_pos x).le]
  have h3 : 2 * w ^ 2 * Phi (-w / 2) = 4 * (x ^ 3 * phi x) := by
    rw [hx]; linear_combination w ^ 2 / 2 * hw
  linarith

theorem cap_eq (s : ℝ) : Penalty.cap s = ENNReal.ofReal (2 * Phi (-s / 2)) := by
  rw [Penalty.cap, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
  congr 1
  exact (ofReal_cdf _ _).symm

theorem cap_max (t : ℝ≥0) : (t : ℝ≥0∞) ^ 2 * Penalty.cap t ≤ ENNReal.ofReal (4 / 3.01) := by
  rw [cap_eq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow t.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (max_le t.coe_nonneg))
  ring

end RTS.PenaltyConst
