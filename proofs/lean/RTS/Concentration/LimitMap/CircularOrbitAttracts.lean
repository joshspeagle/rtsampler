import RTS.Concentration.LimitMap.GlobalAttraction

/-!
# The noisy circular orbit as an attracting fixed point (paper: `lem:apx-local`)

`orbit` collects the statements of the lemma: the fixed point `(R_σ, 0)` with `|R_σ - 1| ≤ C h`, the invariant set
`E_h = {‖z - z*‖_E² < q}` inside `{Q² < R}`, the contraction on `E_h`, and the uniqueness of the fixed point there.
-/

open Real Set

namespace RTS.LocalOrbit

open LyapunovStep LocalContraction Attraction

/-- `A_*ᵀ P_E + P_E A_* = -I`, as an identity of quadratic forms along the field `(2v, -u - γ v)`. -/
theorem lyapunov_form {γ : ℝ} (hγ : 0 < γ) (u v : ℝ) :
    2 * (γ / 4 + 3 / (4 * γ)) * u * (2 * v) + (u * (-u - γ * v) + v * (2 * v)) + 2 * (3 / (2 * γ)) * v * (-u - γ * v) =
      -(u ^ 2 + v ^ 2) := by
  field_simp; ring

theorem orbit {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h6, 0 < h6 ∧ ∃ q, 0 < q ∧ ∃ c, 0 < c ∧ ∃ C, 0 ≤ C ∧
    ∀ h, 0 < h → h ≤ h6 → ∃ Rs, |Rs - 1| ≤ C * h ∧ F γn γr h (Rs, 0) = (Rs, 0) ∧
      (∀ z : ℝ × ℝ, qE (γn + γr) (z.1 - Rs) z.2 < q → 0 < mz z ∧
        qE (γn + γr) ((F γn γr h z).1 - Rs) (F γn γr h z).2 < q ∧ (F γn γr h z = z → z = (Rs, 0))) ∧
      ∀ z z' : ℝ × ℝ, qE (γn + γr) (z.1 - Rs) z.2 < q → qE (γn + γr) (z'.1 - Rs) z'.2 < q →
        qE (γn + γr) ((F γn γr h z).1 - (F γn γr h z').1) ((F γn γr h z).2 - (F γn γr h z').2) ≤
          (1 - c * h) * qE (γn + γr) (z.1 - z'.1) (z.2 - z'.2) := by
  have hg : 0 < γn + γr := by linarith
  have l0 := lam_pos hg
  obtain ⟨r, r0, h6, h60, c, c0, C, C0, H⟩ := local_contraction hγ hr
  -- the box of side `s` around `(1, 0)`
  obtain ⟨s, s0, sr, s1⟩ : ∃ s, 0 < s ∧ s ≤ r ∧ s ≤ 1 / 4 := ⟨min r (1 / 4), by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨min h6 (min (1 / (2 * c)) (s / (2 * (C + 1)))), by positivity, 1 / (8 * lam (γn + γr)) * (s / 2) ^ 2, by positivity,
    c, c0, C, C0, fun h h0 hh => ?_⟩
  obtain ⟨⟨Rs, b1, e1, e2⟩, con⟩ := H h h0 (hh.trans (min_le_left _ _))
  have hc : c * h ≤ 1 / 2 := by
    have : h ≤ 1 / (2 * c) := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc c * h ≤ c * (1 / (2 * c)) := by gcongr
      _ = 1 / 2 := by field_simp
  have hs : C * h ≤ s / 2 := by
    have h1 : h ≤ s / (2 * (C + 1)) := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc C * h ≤ (C + 1) * (s / (2 * (C + 1))) := by gcongr; linarith
      _ = s / 2 := by field_simp
  have fix : F γn γr h (Rs, 0) = (Rs, 0) := Prod.ext e1 e2
  -- `E_h` lies in the box
  have box : ∀ z : ℝ × ℝ, qE (γn + γr) (z.1 - Rs) z.2 < 1 / (8 * lam (γn + γr)) * (s / 2) ^ 2 →
      |z.1 - Rs| < s / 2 ∧ |z.2| < s / 2 := by
    intro z hz
    have h1 := (qE_ge hg (z.1 - Rs) z.2).trans_lt hz
    have h2 := lt_of_mul_lt_mul_left h1 (by positivity)
    constructor <;> refine abs_lt_of_sq_lt_sq ?_ (by positivity) <;> nlinarith [sq_nonneg (z.1 - Rs), sq_nonneg z.2]
  have box' : ∀ z : ℝ × ℝ, qE (γn + γr) (z.1 - Rs) z.2 < 1 / (8 * lam (γn + γr)) * (s / 2) ^ 2 → |z.1 - 1| ≤ s ∧ |z.2| ≤ s := by
    intro z hz
    obtain ⟨a1, a2⟩ := box z hz
    refine ⟨?_, by linarith⟩
    have := abs_add_le (z.1 - Rs) (Rs - 1)
    rw [sub_add_sub_cancel] at this; linarith
  have Rbox : |Rs - 1| ≤ r := b1.trans (hs.trans (by linarith))
  have to_fix : ∀ z : ℝ × ℝ, qE (γn + γr) (z.1 - Rs) z.2 < 1 / (8 * lam (γn + γr)) * (s / 2) ^ 2 →
      qE (γn + γr) ((F γn γr h z).1 - Rs) (F γn γr h z).2 ≤ (1 - c * h) * qE (γn + γr) (z.1 - Rs) z.2 := by
    intro z hz
    obtain ⟨a1, a2⟩ := box' z hz
    have := con z.1 z.2 Rs 0 (a1.trans sr) (a2.trans sr) Rbox (by simpa using r0.le)
    rw [e1, e2, sub_zero, sub_zero] at this
    exact this
  have q0 : ∀ a b, 0 ≤ qE (γn + γr) a b := fun a b => le_trans (by positivity) (qE_ge hg a b)
  refine ⟨Rs, b1, fix, fun z hz => ⟨?_, ?_, fun hf => ?_⟩, fun z z' hz hz' => ?_⟩
  · obtain ⟨a1, a2⟩ := box' z hz
    have a1 := (abs_le.mp a1).1
    have a3 : z.2 ^ 2 ≤ s ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a2 2
    rw [mz]; nlinarith
  · refine (to_fix z hz).trans_lt (lt_of_le_of_lt ?_ hz)
    have := mul_nonneg (mul_pos c0 h0).le (q0 (z.1 - Rs) z.2)
    linarith
  · have h1 := to_fix z hz
    rw [hf] at h1
    have h2 : qE (γn + γr) (z.1 - Rs) z.2 ≤ 0 := by
      have := q0 (z.1 - Rs) z.2
      by_contra hne
      push Not at hne
      have := mul_pos (mul_pos c0 h0) hne
      linarith
    have h3 := (qE_ge hg (z.1 - Rs) z.2).trans h2
    have h4 : (z.1 - Rs) ^ 2 + z.2 ^ 2 ≤ 0 := by
      by_contra hne
      push Not at hne
      have : 0 < 1 / (8 * lam (γn + γr)) * ((z.1 - Rs) ^ 2 + z.2 ^ 2) := by positivity
      linarith
    have h5 : z.1 - Rs = 0 := by nlinarith [sq_nonneg (z.1 - Rs), sq_nonneg z.2]
    have h6 : z.2 = 0 := by nlinarith [sq_nonneg (z.1 - Rs), sq_nonneg z.2]
    exact Prod.ext (by linarith) h6
  · obtain ⟨a1, a2⟩ := box' z hz
    obtain ⟨b1, b2⟩ := box' z' hz'
    exact con z.1 z.2 z'.1 z'.2 (a1.trans sr) (a2.trans sr) (b1.trans sr) (b2.trans sr)

end RTS.LocalOrbit
