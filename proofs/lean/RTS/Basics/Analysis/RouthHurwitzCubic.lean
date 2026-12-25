import Mathlib

/-!
# The Routh-Hurwitz criterion for a cubic (paper: `res:collapse`)
-/

namespace RTS.Routh

open Complex

/-- A cubic with positive coefficients and `c < a b` has all its roots in the open left half plane. -/
theorem hurwitz {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (hab : c < a * b) {z : ℂ}
    (hz : z ^ 3 + a * z ^ 2 + b * z + c = 0) : z.re < 0 := by
  have hb : 0 < b := by by_contra h; nlinarith [not_lt.mp h]
  obtain ⟨x, y⟩ := z
  have h1 := congrArg Complex.re hz
  have h2 := congrArg Complex.im hz
  simp [pow_succ, Complex.mul_re, Complex.mul_im] at h1 h2
  by_contra hx
  have hx : 0 ≤ x := not_lt.mp hx
  by_cases hy : y = 0
  · subst hy
    have : 0 < x ^ 3 + a * x ^ 2 + b * x + c := by positivity
    nlinarith
  · -- the imaginary part gives `y² = 3x² + 2ax + b`
    have h3 : y ^ 2 = 3 * x ^ 2 + 2 * a * x + b := by
      refine mul_left_cancel₀ hy ?_
      nlinarith
    have h4 : -(8 * x ^ 3) - 8 * a * x ^ 2 - 2 * (a ^ 2 + b) * x + (c - a * b) = 0 := by
      have e : x ^ 3 - 3 * x * y ^ 2 + a * (x ^ 2 - y ^ 2) + b * x + c = 0 := by nlinarith
      rw [h3] at e; nlinarith
    have : 0 ≤ 8 * x ^ 3 + 8 * a * x ^ 2 + 2 * (a ^ 2 + b) * x := by positivity
    linarith

/-- The moment polynomial of `res:collapse`, with `p = (k-2) γ` and `q = 2 (k-3) γ`. -/
noncomputable def poly (p q w : ℝ) (z : ℂ) : ℂ :=
  z ^ 3 + (p + q) * z ^ 2 + (p * q + 4 * w ^ 2) * z + 2 * w ^ 2 * q

variable {γ w : ℝ}

/-- `res:collapse`: for `k > 3` all moments decay. -/
theorem decay {k : ℝ} (hk : 3 < k) (hγ : 0 < γ) (hw : w ≠ 0) {z : ℂ}
    (hz : poly ((k - 2) * γ) (2 * (k - 3) * γ) w z = 0) : z.re < 0 := by
  have w2 : 0 < w ^ 2 := by positivity
  have hp : 0 < (k - 2) * γ := mul_pos (by linarith) hγ
  have hq : 0 < 2 * (k - 3) * γ := mul_pos (by linarith) hγ
  refine hurwitz (a := (k - 2) * γ + 2 * (k - 3) * γ)
    (b := (k - 2) * γ * (2 * (k - 3) * γ) + 4 * w ^ 2) (c := 2 * w ^ 2 * (2 * (k - 3) * γ))
    (by linarith) (by positivity) ?_ (by rw [poly] at hz; push_cast at hz ⊢; exact hz)
  nlinarith [mul_pos hp hq, mul_pos hp w2, mul_pos hq w2, mul_pos (mul_pos hp hq) (add_pos hp hq)]

/-- `res:collapse`: at `k = 3` zero is a simple root and the other roots decay. -/
theorem marginal (hγ : 0 < γ) (hw : w ≠ 0) :
    poly ((3 - 2) * γ) (2 * (3 - 3) * γ) w 0 = 0 ∧
      ∀ z : ℂ, z ≠ 0 → poly ((3 - 2) * γ) (2 * (3 - 3) * γ) w z = 0 → z.re < 0 := by
  constructor
  · simp [poly]
  · intro z h0 hz
    have h1 : z ^ 2 + γ * z + 4 * w ^ 2 = 0 := by
      refine mul_left_cancel₀ h0 ?_
      rw [poly] at hz; push_cast at hz
      linear_combination hz
    obtain ⟨x, y⟩ := z
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    simp [pow_succ, Complex.mul_re, Complex.mul_im] at h2 h3
    have w2 : 0 < w ^ 2 := by positivity
    by_contra hx'
    have hx : 0 ≤ x := not_lt.mp hx'
    by_cases hy : y = 0
    · subst hy; nlinarith [mul_nonneg hγ.le hx, sq_nonneg x]
    · have : 2 * x + γ = 0 := mul_left_cancel₀ hy (by linarith)
      linarith

/-- `res:collapse`: at `k = 2` there is a positive real root, so the second moments grow. -/
theorem growth (hγ : 0 < γ) (hw : w ≠ 0) :
    ∃ x : ℝ, 0 < x ∧ poly ((2 - 2) * γ) (2 * (2 - 3) * γ) w x = 0 := by
  have w2 : 0 < w ^ 2 := by positivity
  let f : ℝ → ℝ := fun x => x ^ 3 - 2 * γ * x ^ 2 + 4 * w ^ 2 * x - 4 * w ^ 2 * γ
  have hf : ContinuousOn f (Set.Icc 0 (2 * γ)) := by fun_prop
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc (by linarith : (0:ℝ) ≤ 2 * γ) hf
    (show (0:ℝ) ∈ Set.Icc (f 0) (f (2 * γ)) from
      ⟨by simp only [f]; nlinarith [mul_pos w2 hγ], by simp only [f]; nlinarith [mul_pos w2 hγ]⟩)
  refine ⟨x, ?_, ?_⟩
  · rcases hx.1.eq_or_lt with h | h
    · rw [← h] at e; simp only [f] at e; nlinarith [mul_pos w2 hγ]
    · exact h
  · have : ((f x : ℝ) : ℂ) = 0 := by rw [e]; simp
    simp only [f] at this; push_cast at this
    rw [poly]; push_cast
    linear_combination this

/-- The generator `U ∂_X - (ω² X + p U) ∂_U + γ U² ∂_U²` maps `X², XU, U²` to the combinations
whose matrix has the characteristic polynomial above. -/
theorem moment_matrix (p γ w μ : ℝ) :
    (Matrix.of ![![μ, -2, 0], ![w ^ 2, μ + p, -1], ![0, 2 * w ^ 2, μ + (2 * p - 2 * γ)]]).det =
      μ ^ 3 + (p + (2 * p - 2 * γ)) * μ ^ 2 + (p * (2 * p - 2 * γ) + 4 * w ^ 2) * μ +
        2 * w ^ 2 * (2 * p - 2 * γ) := by
  rw [Matrix.det_fin_three]
  simp
  ring

end RTS.Routh
