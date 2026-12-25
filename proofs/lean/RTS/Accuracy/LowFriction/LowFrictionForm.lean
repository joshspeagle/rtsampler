import RTS.Accuracy.Contraction.CleanContractionFactor

/-!
# A quadratic form that contracts at low friction (paper: `prop:low-friction`)

`d` is the difference of the midpoints of two copies, `p` the difference of their previous midpoints and `a` minus the difference of the
scores. One step with exact gradients is `(d, p) ↦ ((1 + c) d - c p - e a, d)` with `c = q² = e^{-γh}` and `e = h² (1 + c) / 2`.

* `circle`: the form `|d|² - 2 b d·p + c |p|²` contracts by `σ²` under the conditions `Cir`.
* `cir_rate`: if `gap > 0`, then `σ = 1 - rat` satisfies them, with an explicit rate `rat`.
* `gap_small`: for `γ > √M - √m` the gap is positive for all small steps.
* `two_roots`: the algebra for `ExplSharp.sharp`, which shows that the gap is not negative if a quadratic form works.
-/

open Real
open scoped RealInnerProductSpace

namespace RTS.ExplCircle

open RateTarget

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The form** in the differences of the midpoints and of the previous midpoints. -/
noncomputable def Wf (b c : ℝ) (d p : E) : ℝ := ‖d‖ ^ 2 - 2 * b * ⟪d, p⟫ + c * ‖p‖ ^ 2

/-- The change of the form in one step, exactly. -/
theorem step_id {b c σ e : ℝ} (c0 : c ≠ 0) (d p a : E) :
    (σ ^ 2 - c) * (Wf b c ((1 + c) • d - c • p - e • a) d - σ ^ 2 * Wf b c d p) =
      -(c * ‖(σ ^ 2 - c) • p - (b * (σ ^ 2 + c) / c) • d + ((1 + c) • d - e • a)‖ ^ 2) +
        (‖(σ * e) • a - ((1 - σ) * (σ - c)) • d‖ ^ 2 -
          2 * (σ ^ 2 + c - 2 * b * σ) * ⟪(σ * e) • a - ((1 - σ) * (σ - c)) • d, d⟫ +
          (2 * c * σ - b * (σ ^ 2 + c)) ^ 2 / c * ‖d‖ ^ 2) := by
  unfold Wf
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm d p, real_inner_comm d a, real_inner_comm p a]
  field_simp
  ring

/-- The conditions for a contraction by `σ`. -/
structure Cir (q σ e m M ζ : ℝ) : Prop where
  q0 : 0 < q
  qσ : q < σ
  σ1 : σ ≤ 1
  e0 : 0 < e
  m0 : 0 < m
  mM : m ≤ M
  lo : (1 - σ) * (σ - q ^ 2) ≤ σ * e * m
  ζ0 : 0 ≤ ζ
  ζ2 : ζ ^ 2 = (σ * e * m - (1 - σ) * (σ - q ^ 2)) * (σ * e * M - (1 - σ) * (σ - q ^ 2))
  ζ1 : ζ < (σ + q) ^ 2
  key : (σ ^ 2 + q ^ 2) * (σ * e * (m + M) - 2 * ((1 - σ) * (σ - q ^ 2))) ≤ 2 * (σ ^ 2 - q ^ 2) ^ 2 + 4 * σ * q * ζ

/-- The coefficient of the form. -/
noncomputable def bf (q σ ζ : ℝ) : ℝ := q * (2 * q * σ - ζ) / (σ ^ 2 + q ^ 2)

/-- **The form contracts** for every increment of the score that is allowed by the curvature. -/
theorem circle {q σ e m M ζ : ℝ} (H : Cir q σ e m M ζ) {d a : E} (T : 0 ≤ ⟪a - m • d, M • d - a⟫) (p : E) :
    Wf (bf q σ ζ) (q ^ 2) ((1 + q ^ 2) • d - q ^ 2 • p - e • a) d ≤ σ ^ 2 * Wf (bf q σ ζ) (q ^ 2) d p := by
  obtain ⟨q0, qσ, σ1, e0, m0, mM, lo, ζ0, ζ2, -, key⟩ := H
  have σ0 : 0 < σ := q0.trans qσ
  have g0 : 0 < σ ^ 2 - q ^ 2 := by nlinarith
  have w0 : 0 < σ ^ 2 + q ^ 2 := by positivity
  obtain ⟨S, hS⟩ : ∃ S, S = (1 - σ) * (σ - q ^ 2) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = bf q σ ζ := ⟨_, rfl⟩
  have b1 : b * (σ ^ 2 + q ^ 2) = q * (2 * q * σ - ζ) := by rw [hb, bf]; field_simp
  have id := step_id (b := b) (c := q ^ 2) (σ := σ) (e := e) (by positivity) d p a
  rw [← hb]
  rw [← hS] at id lo ζ2 key
  have mo := two_mono mM T
  have e1 : ⟪a - m • d, M • d - a⟫ = (m + M) * ⟪a, d⟫ - m * M * ‖d‖ ^ 2 - ‖a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm a d]; ring
  rw [e1] at T
  have z : (2 * q ^ 2 * σ - b * (σ ^ 2 + q ^ 2)) ^ 2 / q ^ 2 = ζ ^ 2 := by rw [b1]; field_simp; ring
  have n1 : ‖(σ * e) • a - S • d‖ ^ 2 = (σ * e) ^ 2 * ‖a‖ ^ 2 - 2 * (σ * e * S) * ⟪a, d⟫ + S ^ 2 * ‖d‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm a d]; ring
  have n2 : ⟪(σ * e) • a - S • d, d⟫ = σ * e * ⟪a, d⟫ - S * ‖d‖ ^ 2 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  obtain ⟨N, hN⟩ : ∃ N, N = σ ^ 2 + q ^ 2 - 2 * b * σ := ⟨_, rfl⟩
  have N1 : (σ ^ 2 + q ^ 2) * N = (σ ^ 2 - q ^ 2) ^ 2 + 2 * σ * q * ζ := by rw [hN]; linear_combination (-(2 * σ)) * b1
  have k1 : σ * e * (m + M) - 2 * S - 2 * N ≤ 0 := by
    by_contra bad
    have := mul_pos w0 (not_le.mp bad)
    nlinarith
  obtain ⟨X, hX⟩ : ∃ X, X = ⟪a, d⟫ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ‖d‖ ^ 2 := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  have se : 0 < σ * e := mul_pos σ0 e0
  rw [z, n1, n2, ← hN, ← hX, ← hY] at id
  rw [← hX, ← hY] at T mo
  have k2 : 0 ≤ σ * e * X - S * Y := by
    have h1 := mul_le_mul_of_nonneg_left mo se.le
    have h2 := mul_le_mul_of_nonneg_right lo Y0
    linarith
  have T2 := mul_le_mul_of_nonneg_left (show ‖a‖ ^ 2 ≤ (m + M) * X - m * M * Y by linarith) (sq_nonneg (σ * e))
  have R : (σ * e) ^ 2 * ‖a‖ ^ 2 - 2 * (σ * e * S) * X + S ^ 2 * Y - 2 * N * (σ * e * X - S * Y) + ζ ^ 2 * Y ≤ 0 := by
    have h1 := mul_nonneg_of_nonpos_of_nonpos k1 (neg_nonpos.mpr k2)
    rw [ζ2]
    nlinarith
  have sq : 0 ≤ q ^ 2 * ‖(σ ^ 2 - q ^ 2) • p - (b * (σ ^ 2 + q ^ 2) / q ^ 2) • d + ((1 + q ^ 2) • d - e • a)‖ ^ 2 := by positivity
  have fin : (σ ^ 2 - q ^ 2) * (Wf b (q ^ 2) ((1 + q ^ 2) • d - q ^ 2 • p - e • a) d - σ ^ 2 * Wf b (q ^ 2) d p) ≤ 0 := by
    rw [id]; linarith
  have := nonpos_of_mul_nonpos_right fin g0
  linarith

/-! ### The form is positive -/

theorem Wf_low {b c : ℝ} (c0 : 0 < c) (d p : E) : (1 - b ^ 2 / c) * ‖d‖ ^ 2 ≤ Wf b c d p := by
  have h : Wf b c d p - (1 - b ^ 2 / c) * ‖d‖ ^ 2 = c * ‖p - (b / c) • d‖ ^ 2 := by
    unfold Wf
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm d p]; field_simp; ring
  have : 0 ≤ c * ‖p - (b / c) • d‖ ^ 2 := by positivity
  linarith

theorem Wf_low' (b c : ℝ) (d p : E) : (c - b ^ 2) * ‖p‖ ^ 2 ≤ Wf b c d p := by
  have h : Wf b c d p - (c - b ^ 2) * ‖p‖ ^ 2 = ‖d - b • p‖ ^ 2 := by
    unfold Wf
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm d p]; ring
  have := sq_nonneg ‖d - b • p‖
  linarith

theorem Wf_nonneg {b c : ℝ} (h : b ^ 2 ≤ c) (d p : E) : 0 ≤ Wf b c d p :=
  le_trans (mul_nonneg (by linarith) (sq_nonneg _)) (Wf_low' b c d p)

/-- The coefficient of `Cir` gives a positive definite form. -/
theorem bf_lt {q σ e m M ζ : ℝ} (H : Cir q σ e m M ζ) : bf q σ ζ ^ 2 < q ^ 2 := by
  have σ0 : 0 < σ := H.q0.trans H.qσ
  have q0 := H.q0
  have w0 : 0 < σ ^ 2 + q ^ 2 := by positivity
  have a : |2 * q * σ - ζ| < σ ^ 2 + q ^ 2 := by
    rw [abs_lt]
    constructor
    · have := H.ζ1; nlinarith
    · have := H.ζ0; have := H.qσ; nlinarith [mul_pos (sub_pos.mpr H.qσ) (sub_pos.mpr H.qσ)]
  have b : (2 * q * σ - ζ) ^ 2 < (σ ^ 2 + q ^ 2) ^ 2 := sq_lt_sq' (by linarith [(abs_lt.mp a).1]) (abs_lt.mp a).2
  rw [bf, div_pow, mul_pow, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left b (by positivity)

/-- The position `x` is a mean of the two midpoints, `(1 + c) x = d + c p`. -/
theorem pos_le {b c : ℝ} (c0 : 0 < c) (h : b ^ 2 < c) {x d p : E} (hx : (1 + c) • x = d + c • p) :
    ‖x‖ ^ 2 ≤ 2 * c / ((1 + c) * (c - b ^ 2)) * Wf b c d p := by
  have k0 : 0 < c - b ^ 2 := by linarith
  have W0 := Wf_nonneg h.le d p
  have a1 := Wf_low (b := b) c0 d p
  have a2 := Wf_low' b c d p
  have a1' : ‖d‖ ^ 2 ≤ c / (c - b ^ 2) * Wf b c d p := by
    calc ‖d‖ ^ 2 = c / (c - b ^ 2) * ((1 - b ^ 2 / c) * ‖d‖ ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  have a2' : ‖p‖ ^ 2 ≤ 1 / (c - b ^ 2) * Wf b c d p := by
    calc ‖p‖ ^ 2 = 1 / (c - b ^ 2) * ((c - b ^ 2) * ‖p‖ ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  have n1 : (1 + c) ^ 2 * ‖x‖ ^ 2 ≤ 2 * ‖d‖ ^ 2 + 2 * c ^ 2 * ‖p‖ ^ 2 := by
    have e1 : (1 + c) ^ 2 * ‖x‖ ^ 2 = ‖d + c • p‖ ^ 2 := by rw [← hx, norm_smul, mul_pow, norm_eq_abs, sq_abs]
    have := parallelogram_law_with_norm ℝ d (c • p)
    have e2 : ‖c • p‖ ^ 2 = c ^ 2 * ‖p‖ ^ 2 := by rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]
    rw [e1]
    nlinarith [mul_self_nonneg ‖d - c • p‖]
  refine le_of_mul_le_mul_left ?_ (show 0 < (1 + c) ^ 2 by positivity)
  refine n1.trans ?_
  calc 2 * ‖d‖ ^ 2 + 2 * c ^ 2 * ‖p‖ ^ 2 ≤ 2 * (c / (c - b ^ 2) * Wf b c d p) + 2 * c ^ 2 * (1 / (c - b ^ 2) * Wf b c d p) := by gcongr
    _ = _ := by field_simp

/-! ### The numbers -/

/-- The conditions from two bounds for the loss `s`. -/
theorem cir_of {q σ e m M g s : ℝ} (q0 : 0 < q) (qσ : q < σ) (σ1 : σ ≤ 1) (e0 : 0 < e) (m0 : 0 < m) (mM : m ≤ M) (g0 : 0 < g)
    (g2 : g ^ 2 = m * M) (hs : (1 - σ) * (σ - q ^ 2) = σ * s) (s0 : 0 ≤ s)
    (a0 : 0 < 2 * (1 - q ^ 2) ^ 2 - (1 + q ^ 2) * e * (m + M) + 4 * q * e * g)
    (a1 : 3 * (1 + q ^ 2) * (m + M) * s ≤ g * (2 * (1 - q ^ 2) ^ 2 - (1 + q ^ 2) * e * (m + M) + 4 * q * e * g))
    (a2 : 3 * (m + M) * s ≤ 2 * e * g ^ 2) :
    Cir q σ e m M (σ * √((e * m - s) * (e * M - s))) ∧ e ^ 2 * g ^ 2 ≤ 3 * √((e * m - s) * (e * M - s)) ^ 2 ∧
      √((e * m - s) * (e * M - s)) ≤ e * g - s := by
  have σ0 : 0 < σ := q0.trans qσ
  have M0 : 0 < M := m0.trans_le mM
  have q1 : q < 1 := qσ.trans_le σ1
  have gs : 2 * g ≤ m + M := le_of_sq_le_sq (by nlinarith [sq_nonneg (m - M)]) (by positivity)
  have gm : m ≤ g := le_of_sq_le_sq (by nlinarith) g0.le
  have s1 : s ≤ e * m := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 3 * (m + M) by positivity)
    rw [g2] at a2
    have : 0 ≤ e * m * (3 * m + M) := by positivity
    nlinarith
  have s2 : s ≤ e * M := s1.trans (by gcongr)
  have P0 : 0 ≤ (e * m - s) * (e * M - s) := mul_nonneg (by linarith) (by linarith)
  obtain ⟨z, hz⟩ : ∃ z, z = √((e * m - s) * (e * M - s)) := ⟨_, rfl⟩
  have z0 : 0 ≤ z := hz ▸ sqrt_nonneg _
  have z2 : z ^ 2 = e ^ 2 * g ^ 2 - e * s * (m + M) + s ^ 2 := by rw [hz, sq_sqrt P0, g2]; ring
  rw [← hz]
  have v0 : 0 ≤ e * g ^ 2 - s * (m + M) := by nlinarith [mul_pos e0 (pow_pos g0 2)]
  have zl : e * g ^ 2 - s * (m + M) ≤ g * z := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, z2]
    have h1 : 0 ≤ s * (m + M) * (e * g ^ 2 - s * (m + M)) := mul_nonneg (by positivity) v0
    have h2 : 0 ≤ g ^ 2 * s ^ 2 := by positivity
    linarith
  have sg : s ≤ e * g := s1.trans (by gcongr)
  have zu : z ≤ e * g - s := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [z2]
    have : 0 ≤ e * s * (m + M - 2 * g) := mul_nonneg (by positivity) (by linarith)
    linarith
  have eg : e * g < (1 + q) ^ 2 := by
    have h1 : 0 < 2 * (1 - q) ^ 2 * ((1 + q) ^ 2 - e * g) := by
      have : (1 + q ^ 2) * e * (2 * g) ≤ (1 + q ^ 2) * e * (m + M) := by gcongr
      linarith
    have h2 : 0 < 2 * (1 - q) ^ 2 := by have : 0 < 1 - q := by linarith
                                        positivity
    have := pos_of_mul_pos_right h1 h2.le
    linarith
  have c2 : σ ^ 2 + q ^ 2 = σ * (1 + q ^ 2 - s) := by linear_combination (-1 : ℝ) * hs
  refine ⟨⟨q0, qσ, σ1, e0, m0, mM, ?_, by positivity, ?_, ?_, ?_⟩, ?_, zu⟩
  · rw [hs, mul_assoc]; gcongr
  · rw [hs, mul_pow, hz, sq_sqrt P0]; ring
  · have h1 : σ * z ≤ σ * (e * g - s) := by gcongr
    have h2 : σ * (e * g) < σ * (1 + q) ^ 2 := by gcongr
    have h3 : (σ + q) ^ 2 = σ * (1 + q) ^ 2 - σ * s := by linear_combination (-1 : ℝ) * hs
    rw [h3]; linarith
  · have k : 0 ≤ g * (2 * (1 + q ^ 2 - s) * (1 + q ^ 2) - 8 * q ^ 2 + 4 * q * z - (1 + q ^ 2 - s) * e * (m + M)) := by
      have h1 := mul_le_mul_of_nonneg_left zl (show 0 ≤ 4 * q by positivity)
      have h2 : 4 * q * (s * (m + M)) ≤ 2 * (1 + q ^ 2) * (s * (m + M)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith [sq_nonneg (1 - q)]
      have h3 : (1 + q ^ 2) * s * (2 * g) ≤ (1 + q ^ 2) * s * (m + M) := by gcongr
      have h4 : 0 ≤ g * (s * e * (m + M)) := by positivity
      linarith
    have k2 := nonneg_of_mul_nonneg_right k g0
    have k3 := mul_nonneg (sq_nonneg σ) k2
    have e1 : (σ ^ 2 - q ^ 2) ^ 2 = σ ^ 2 * (1 + q ^ 2 - s) ^ 2 - 4 * σ ^ 2 * q ^ 2 := by
      have : (σ ^ 2 - q ^ 2) ^ 2 = (σ ^ 2 + q ^ 2) ^ 2 - 4 * σ ^ 2 * q ^ 2 := by ring
      rw [this, c2]; ring
    rw [e1, c2, hs]
    linarith
  · rw [z2]
    have : 3 * (e * s * (m + M)) ≤ 2 * e ^ 2 * g ^ 2 := by
      calc _ = e * (3 * (m + M) * s) := by ring
        _ ≤ e * (2 * e * g ^ 2) := by gcongr
        _ = _ := by ring
    nlinarith [sq_nonneg s]

/-- **The gap.** For small steps it is `(γ² - (√M - √m)²) h²` to leading order. -/
noncomputable def gap (γ h m M : ℝ) : ℝ := 4 * tanh (γ * h / 2) ^ 2 - (m + M - 2 * √(m * M) / cosh (γ * h / 2)) * h ^ 2

/-- **The rate.** -/
noncomputable def rat (γ h m M : ℝ) : ℝ := √(m * M) * min (gap γ h m M) (2 * √(m * M) * h ^ 2) / (3 * (m + M) * (γ * h))

theorem tanh_q (x : ℝ) : tanh x = (1 - exp (-x) ^ 2) / (1 + exp (-x) ^ 2) := by
  have r : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  rw [tanh_eq, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (2 * exp (-x)) * r

theorem cosh_q (x : ℝ) : cosh x = (1 + exp (-x) ^ 2) / (2 * exp (-x)) := by
  have r : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  rw [cosh_eq, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination 2 * r

theorem gap_q (γ h m M : ℝ) : (1 + exp (-(γ * h / 2)) ^ 2) ^ 2 / 2 * gap γ h m M =
    2 * (1 - exp (-(γ * h / 2)) ^ 2) ^ 2 - (1 + exp (-(γ * h / 2)) ^ 2) * (h ^ 2 * (1 + exp (-(γ * h / 2)) ^ 2) / 2) * (m + M) +
      4 * exp (-(γ * h / 2)) * (h ^ 2 * (1 + exp (-(γ * h / 2)) ^ 2) / 2) * √(m * M) := by
  rw [gap, tanh_q, cosh_q]
  have q0 := exp_pos (-(γ * h / 2))
  field_simp
  ring

/-- The gap is at most `4 tanh²`. -/
theorem gap_le {γ h m M : ℝ} (m0 : 0 < m) (mM : m ≤ M) : gap γ h m M ≤ 4 * tanh (γ * h / 2) ^ 2 := by
  have M0 : 0 < M := m0.trans_le mM
  have g2 : √(m * M) ^ 2 = m * M := sq_sqrt (by positivity)
  have gs : 2 * √(m * M) ≤ m + M := le_of_sq_le_sq (by nlinarith [sq_nonneg (m - M)]) (by positivity)
  have a : 2 * √(m * M) / cosh (γ * h / 2) ≤ m + M := (div_le_self (by positivity) (one_le_cosh _)).trans gs
  have : 0 ≤ (m + M - 2 * √(m * M) / cosh (γ * h / 2)) * h ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  unfold gap; linarith

/-- **The explicit rate** is admissible for every step with a positive gap. -/
theorem cir_rate {γ h m M : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (m0 : 0 < m) (mM : m ≤ M) (G0 : 0 < gap γ h m M) :
    0 < rat γ h m M ∧ rat γ h m M ≤ tanh (γ * h / 2) / 3 ∧ ∃ z s : ℝ, 0 ≤ s ∧ 0 ≤ z ∧
      Cir (exp (-(γ * h / 2))) (1 - rat γ h m M) (h ^ 2 * (1 + exp (-(γ * h / 2)) ^ 2) / 2) m M ((1 - rat γ h m M) * z) ∧
      (h ^ 2 * (1 + exp (-(γ * h / 2)) ^ 2) / 2) ^ 2 * (m * M) ≤ 3 * z ^ 2 ∧
      z ≤ h ^ 2 * (1 + exp (-(γ * h / 2)) ^ 2) / 2 * √(m * M) - s ∧
      rat γ h m M * (1 - rat γ h m M - exp (-(γ * h / 2)) ^ 2) = (1 - rat γ h m M) * s := by
  have M0 : 0 < M := m0.trans_le mM
  obtain ⟨g, hg⟩ : ∃ g, g = √(m * M) := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; positivity
  have g2 : g ^ 2 = m * M := by rw [hg, sq_sqrt (by positivity)]
  have gs : 2 * g ≤ m + M := le_of_sq_le_sq (by nlinarith [sq_nonneg (m - M)]) (by positivity)
  obtain ⟨y, hy⟩ : ∃ y, y = γ * h := ⟨_, rfl⟩
  have y0 : 0 < y := by rw [hy]; positivity
  have T4 := gap_le (γ := γ) (h := h) m0 mM
  have Gq := gap_q γ h m M
  have th := RateSharp.tanh_bound (x := γ * h / 2) (by positivity)
  have tq := tanh_q (γ * h / 2)
  obtain ⟨G, hG⟩ : ∃ G, G = gap γ h m M := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = rat γ h m M := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = tanh (γ * h / 2) := ⟨_, rfl⟩
  have ρ1 : ρ = g * min G (2 * g * h ^ 2) / (3 * (m + M) * y) := by rw [hρ, rat, ← hG, ← hg, ← hy]
  rw [← hG] at G0 T4 Gq
  rw [← hτ] at T4 tq
  rw [← hg] at Gq
  rw [← hρ, ← hg, ← hτ]
  obtain ⟨q, hq⟩ : ∃ q, q = exp (-(γ * h / 2)) := ⟨_, rfl⟩
  have q0 : 0 < q := hq ▸ exp_pos _
  have q1 : q < 1 := by rw [hq, exp_lt_one_iff, ← hy]; linarith
  rw [← hq] at Gq th tq ⊢
  rw [← hy] at th
  have mn : 0 < min G (2 * g * h ^ 2) := lt_min G0 (by positivity)
  have ρ0 : 0 < ρ := by rw [ρ1]; positivity
  have ρe : 3 * (m + M) * y * ρ = g * min G (2 * g * h ^ 2) := by rw [ρ1]; field_simp
  have τe : τ * (1 + q ^ 2) = 1 - q ^ 2 := by rw [tq]; field_simp
  have τ0 : 0 < τ := by rw [tq]; have : 0 < 1 - q ^ 2 := by nlinarith
                        positivity
  have τy : τ ≤ y / 2 := by
    refine le_of_mul_le_mul_right ?_ (show 0 < 1 + q ^ 2 by positivity)
    rw [τe]; exact th
  have ρτ : ρ ≤ τ / 3 := by
    have h1 : 6 * g * y * ρ ≤ g * G := by
      calc 6 * g * y * ρ = 3 * (2 * g) * y * ρ := by ring
        _ ≤ 3 * (m + M) * y * ρ := by gcongr
        _ ≤ g * G := by rw [ρe]; gcongr; exact min_le_left _ _
    have h2 : 6 * y * ρ ≤ G := le_of_mul_le_mul_left (by linarith) g0
    have h3 : G ≤ 2 * τ * y := by nlinarith
    have h4 : y * (6 * ρ) ≤ y * (2 * τ) := by linarith
    have := le_of_mul_le_mul_left h4 y0
    linarith
  have qσ : q < 1 - ρ := by
    have h1 : τ * (1 + q ^ 2) < 3 * (1 - q) * (1 + q ^ 2) := by rw [τe]; nlinarith [mul_pos (sub_pos.mpr q1) q0, sq_nonneg q]
    have := lt_of_mul_lt_mul_right h1 (by positivity)
    linarith
  have σ0 : 0 < 1 - ρ := q0.trans qσ
  have qq : q ^ 2 < q := by nlinarith
  obtain ⟨s, hs⟩ : ∃ s, s = ρ * (1 - ρ - q ^ 2) / (1 - ρ) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; have : 0 < 1 - ρ - q ^ 2 := by linarith
                        positivity
  have se : ρ * (1 - ρ - q ^ 2) = (1 - ρ) * s := by rw [hs]; field_simp
  have s1 : s ≤ ρ * (y / 2 * (1 + q ^ 2)) := by
    have h1 : s ≤ ρ * (1 - q ^ 2) := by
      rw [hs, div_le_iff₀ σ0]
      have : 0 ≤ ρ * (q ^ 2 * ρ) := by positivity
      nlinarith
    exact h1.trans (by gcongr)
  have e0 : 0 < h ^ 2 * (1 + q ^ 2) / 2 := by positivity
  have a1 : 3 * (1 + q ^ 2) * (m + M) * s ≤ g * ((1 + q ^ 2) ^ 2 / 2 * G) := by
    calc _ ≤ 3 * (1 + q ^ 2) * (m + M) * (ρ * (y / 2 * (1 + q ^ 2))) := by gcongr
      _ = (1 + q ^ 2) ^ 2 / 2 * (3 * (m + M) * y * ρ) := by ring
      _ ≤ (1 + q ^ 2) ^ 2 / 2 * (g * G) := by rw [ρe]; gcongr; exact min_le_left _ _
      _ = _ := by ring
  have a2 : 3 * (m + M) * s ≤ 2 * (h ^ 2 * (1 + q ^ 2) / 2) * g ^ 2 := by
    calc _ ≤ 3 * (m + M) * (ρ * (y / 2 * (1 + q ^ 2))) := by gcongr
      _ = (1 + q ^ 2) / 2 * (3 * (m + M) * y * ρ) := by ring
      _ ≤ (1 + q ^ 2) / 2 * (g * (2 * g * h ^ 2)) := by rw [ρe]; gcongr; exact min_le_right _ _
      _ = _ := by ring
  have a0 : 0 < (1 + q ^ 2) ^ 2 / 2 * G := by positivity
  rw [Gq] at a0 a1
  obtain ⟨C, c1, c2⟩ := cir_of (σ := 1 - ρ) q0 qσ (by linarith) e0 m0 mM g0 g2 (by rw [← se]; ring) s0 a0 a1 a2
  exact ⟨ρ0, ρτ, _, s, s0, sqrt_nonneg _, C, by rw [← g2]; exact c1, c2, se⟩

/-- **Small steps have a positive gap** if `γ > √M - √m`. -/
theorem gap_small {γ h m M : ℝ} (m0 : 0 < m) (mM : m ≤ M)
    (hh : γ ^ 2 * (γ ^ 2 + √(m * M)) * h ^ 2 ≤ 2 * (γ ^ 2 - (√M - √m) ^ 2)) :
    (γ ^ 2 - (√M - √m) ^ 2) / 2 * h ^ 2 ≤ gap γ h m M := by
  have M0 : 0 < M := m0.trans_le mM
  obtain ⟨g, hg⟩ : ∃ g, g = √(m * M) := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; positivity
  have δ : (√M - √m) ^ 2 = m + M - 2 * g := by
    rw [hg, sqrt_mul m0.le]
    have h1 := sq_sqrt m0.le
    have h2 := sq_sqrt M0.le
    linear_combination h1 + h2
  obtain ⟨x, hx⟩ : ∃ x, x = γ * h / 2 := ⟨_, rfl⟩
  have x2 : γ ^ 2 * h ^ 2 = 4 * x ^ 2 := by rw [hx]; ring
  have t : x ^ 2 * (1 - x ^ 2) ≤ tanh x ^ 2 := by
    have c0 := cosh_pos x
    have e1 : cosh x ^ 2 = 1 + sinh x ^ 2 := by have := cosh_sq x; linarith
    have s2 : x ^ 2 ≤ sinh x ^ 2 := by
      rw [← sq_abs x, ← sq_abs (sinh x)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rcases le_total 0 x with p | p
      · rw [abs_of_nonneg p, abs_of_nonneg (sinh_nonneg_iff.mpr p)]; exact self_le_sinh_iff.mpr p
      · rw [abs_of_nonpos p, abs_of_nonpos (sinh_nonpos_iff.mpr p)]; linarith [sinh_le_self_iff.mpr p]
    rw [tanh_eq_sinh_div_cosh, div_pow, le_div_iff₀ (by positivity), e1]
    have : 0 ≤ x ^ 2 * (x ^ 2 * sinh x ^ 2) := by positivity
    have : 0 ≤ (1 - x ^ 2) * 0 := by simp
    nlinarith [sq_nonneg (x ^ 2), mul_nonneg (sq_nonneg x) (sub_nonneg.mpr s2)]
  have k : 1 - x ^ 2 / 2 ≤ 1 / cosh x := by
    have c0 := cosh_pos x
    have c1 := cosh_le_exp_half_sq x
    have c2 := add_one_le_exp (-(x ^ 2 / 2))
    have c3 : exp (-(x ^ 2 / 2)) ≤ 1 / cosh x := by rw [exp_neg, ← one_div]; gcongr
    linarith
  rw [δ] at hh ⊢
  rw [gap, ← hx, ← hg]
  rw [← hg] at hh
  have h2 := sq_nonneg h
  have k2 := mul_le_mul_of_nonneg_left k (show 0 ≤ 2 * g * h ^ 2 by positivity)
  have hh2 := mul_le_mul_of_nonneg_right hh h2
  have e2 : 2 * g / cosh x * h ^ 2 = 2 * g * h ^ 2 * (1 / cosh x) := by ring
  have e3 : γ ^ 2 * (γ ^ 2 + g) * h ^ 2 * h ^ 2 = 4 * x ^ 2 * (4 * x ^ 2) + 4 * x ^ 2 * g * h ^ 2 := by
    calc _ = (γ ^ 2 * h ^ 2) * (γ ^ 2 * h ^ 2) + (γ ^ 2 * h ^ 2) * g * h ^ 2 := by ring
      _ = _ := by rw [x2]
  rw [e3] at hh2
  have e4 : (m + M - 2 * g / cosh x) * h ^ 2 = (m + M) * h ^ 2 - 2 * g / cosh x * h ^ 2 := by ring
  rw [e4, e2]
  linarith

/-! ### The range is sharp -/

/-- The core of `ExplSharp.sharp`: both squares satisfy the same quadratic inequality. -/
theorem two_roots {κ x y r : ℝ} (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1) (x0 : 0 < x) (y0 : 0 < y) (x1 : x ≤ 1) (y1 : y ≤ 1) (xy : x ≤ κ * y)
    (hx : x ^ 2 * x ^ 2 - (1 - κ ^ 2 + 2 * κ * r) * x ^ 2 + r ^ 2 ≤ 0) (hy : y ^ 2 * y ^ 2 - (1 - κ ^ 2 + 2 * κ * r) * y ^ 2 + r ^ 2 ≤ 0) :
    x ^ 2 + y ^ 2 - 2 * κ * (x * y) ≤ 1 - κ ^ 2 := by
  have t0 : 0 ≤ 1 - κ ^ 2 := by nlinarith
  have side : ∀ {u : ℝ}, 0 < u → u ≤ 1 → u ^ 2 * u ^ 2 - (1 - κ ^ 2 + 2 * κ * r) * u ^ 2 + r ^ 2 ≤ 0 →
      |r - κ * u ^ 2| ≤ u * √((1 - κ ^ 2) * (1 - u ^ 2)) := fun {u} u0 u1 hu => by
    have q0 : 0 ≤ (1 - κ ^ 2) * (1 - u ^ 2) := mul_nonneg t0 (by nlinarith)
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt q0]; nlinarith
  have a := (abs_le.mp (side x0 x1 hx)).2
  have b := (abs_le.mp (side y0 y1 hy)).1
  by_contra bad
  have bad := not_le.mp bad
  have qx : 0 ≤ (1 - κ ^ 2) * (1 - x ^ 2) := mul_nonneg t0 (by nlinarith)
  have qy : 0 ≤ (1 - κ ^ 2) * (1 - y ^ 2) := mul_nonneg t0 (by nlinarith)
  have k1 : κ * x + √((1 - κ ^ 2) * (1 - x ^ 2)) < y := by
    have h1 : √((1 - κ ^ 2) * (1 - x ^ 2)) < y - κ * x := by
      have p : 0 ≤ y - κ * x := by nlinarith [mul_nonneg κ0 (mul_nonneg κ0 y0.le)]
      rw [sqrt_lt' (lt_of_le_of_ne p fun h => by
        have : y = κ * x := by linarith
        rw [this] at xy
        nlinarith [mul_nonneg κ0 κ0])]
      nlinarith
    linarith
  have k2 : √((1 - κ ^ 2) * (1 - y ^ 2)) < κ * y - x ∨ κ * y - x ≤ √((1 - κ ^ 2) * (1 - y ^ 2)) := lt_or_ge _ _
  have r1 : r < x * y := by nlinarith
  rcases k2 with k2 | k2
  · -- the lower bound for `r` is above the upper bound
    have : x * y < r := by nlinarith
    linarith
  · have : (κ * y - x) ^ 2 ≤ (1 - κ ^ 2) * (1 - y ^ 2) := by
      rw [← sq_sqrt qy]; exact pow_le_pow_left₀ (by linarith) k2 2
    nlinarith

end RTS.ExplCircle
