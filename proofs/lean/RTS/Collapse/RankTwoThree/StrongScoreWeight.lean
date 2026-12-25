import RTS.Collapse.RankTwoThree.StrongScoreInequalities

/-!
# The weight for noise of rank `k ≥ 3` and an unbounded data score (paper: `res:collapse-three`)

`Ψ = P - (q - N q² / 2) / (k - 1) + b / (2 (k - 1))` with `P = P_d + P_n` and `N = (2/3) / (1 + √(1 + S²))`. `psi_le`: with `θ = 1/48`,
`𝓛Ψ + θ Γ(Ψ, Ψ)/2 ≤ γ (2 ε² - Q / 20) / (k - 1)`, `Q = S² / (S + 2)`. `noise_psi`: the size of the noise on `Ψ`. `cross`: the cross term with `U`.
-/

namespace RTS.RankStrongWeight

open RankStrongReal

variable {k Λ ε b qd qn hd hn Sd Sn Pd Pn N R S Q l : ℝ}

/-- `(k - 1) 𝓛Ψ / γ`, where `l` is `u·∇(N/2) / γ`. -/
def lw (k b qd qn hd hn Sd S N l : ℝ) : ℝ :=
  -N * (qd + qn) ^ 2 * (k - 1 + 2 * b) + b * (qd + qn) + N * (qd + qn) * qn - b * (k - 3 * (1 - b)) -
    (1 - N * (qd + qn)) * (S ^ 2 - (qd + qn) ^ 2 + (hd + hn)) + N * (Sd ^ 2 - 2 * (qd + qn) * qd + (1 - b) * (qd + qn) ^ 2) +
      (qd + qn) ^ 2 * l

/-- Bounds of `N`. -/
theorem n_facts (S0 : 0 ≤ S) (R0 : 0 ≤ R) (hR : R ^ 2 = 1 + S ^ 2) (hN : N * (1 + R) = 2 / 3) :
    0 < N ∧ N ≤ 1 / 3 ∧ N * (S + 1) ≤ 2 / 3 ∧ 2 / 3 ≤ N * (S + 2) := by
  have R1 : 1 ≤ R := by nlinarith [sq_nonneg S]
  have RS : S ≤ R := by nlinarith
  have RS2 : R ≤ S + 1 := by nlinarith
  have N0 : 0 < N := by
    by_contra h1
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h1) (by linarith : 0 ≤ 1 + R)
    linarith
  refine ⟨N0, by nlinarith, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (by linarith : S + 1 ≤ 1 + R) N0.le
    linarith
  · have := mul_le_mul_of_nonneg_left (by linarith : 1 + R ≤ S + 2) N0.le
    linarith

/-- The polynomial inequality. -/
theorem poly {w p : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    0 ≤ 2 / 3 * p ^ 2 * (77 / 40 + w ^ 2 - w) + 143 / 48 * w ^ 4 * (p + 5) - w ^ 2 * p * (p + 5) := by
  obtain ⟨a, ha⟩ : ∃ a, a = 77 / 60 - 2 / 3 * w - w ^ 2 / 3 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = w ^ 2 * (143 / 48 * w ^ 2 - 5) := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; nlinarith
  have w2 : w ^ 2 ≤ 1 := by nlinarith
  have disc : d ^ 2 ≤ 4 * a * (715 / 48 * w ^ 4) := by
    have h1 : (143 / 48 * w ^ 2 - 5) ^ 2 ≤ 4 * a * (715 / 48) := by rw [ha]; nlinarith [sq_nonneg (w ^ 2), sq_nonneg w]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ w ^ 4)
    rw [hd]; nlinarith
  have e : 2 / 3 * p ^ 2 * (77 / 40 + w ^ 2 - w) + 143 / 48 * w ^ 4 * (p + 5) - w ^ 2 * p * (p + 5) =
      a * p ^ 2 + d * p + 715 / 48 * w ^ 4 := by rw [ha, hd]; ring
  rw [e]
  have h2 : 0 ≤ 4 * a * (a * p ^ 2 + d * p + 715 / 48 * w ^ 4) := by nlinarith [sq_nonneg (2 * a * p + d)]
  exact nonneg_of_mul_nonneg_right h2 (by linarith)

/-- The scalar inequality behind the bound of the weight: `p = |q|`, `w² = b`, `D = S² - q²`. -/
theorem core {w p D : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) (p0 : 0 ≤ p) (D0 : 0 ≤ D) (S0 : 0 ≤ S) (hS : S ^ 2 = p ^ 2 + D) (N0 : 0 < N)
    (N2 : 2 / 3 ≤ N * (S + 2)) : w ^ 2 * p ≤ N * p ^ 2 * (77 / 40 + w ^ 2 - w) + 143 / 48 * w ^ 4 + D / 6 := by
  have g0 : 0 ≤ 77 / 40 + w ^ 2 - w := by nlinarith [sq_nonneg (w - 1 / 2)]
  have w2 : w ^ 2 ≤ 1 := by nlinarith
  rcases le_total (6 * (w ^ 2 * p)) D with c | c
  · have : 0 ≤ N * p ^ 2 * (77 / 40 + w ^ 2 - w) := by positivity
    have : 0 ≤ 143 / 48 * w ^ 4 := by positivity
    linarith
  · have h1 : w ^ 2 * p ≤ 1 * p := mul_le_mul_of_nonneg_right w2 p0
    have h2 : S ≤ p + 3 := by
      refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by linarith))
      rw [hS]; nlinarith
    have h3 : 2 / 3 ≤ N * (p + 5) := N2.trans (mul_le_mul_of_nonneg_left (by linarith) N0.le)
    have h4 := poly (p := p) w0 w1
    have h5 : 2 / 3 * (p ^ 2 * (77 / 40 + w ^ 2 - w)) ≤ N * (p + 5) * (p ^ 2 * (77 / 40 + w ^ 2 - w)) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    have h6 : 0 ≤ (p + 5) * (N * p ^ 2 * (77 / 40 + w ^ 2 - w) + 143 / 48 * w ^ 4 - w ^ 2 * p) := by linarith
    have h7 := nonneg_of_mul_nonneg_right h6 (by linarith)
    linarith

/-- The bound of the noise on `Ψ`: `(k - 1)² Γ(Ψ, Ψ) / (2γ)` with `T = 1 - N q`. -/
theorem noise_psi (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) (S0 : 0 ≤ S) (hS : S ^ 2 = Sd ^ 2 + Sn ^ 2) (N0 : 0 < N)
    (N1 : N * (S + 1) ≤ 2 / 3) :
    0 ≤ S ^ 2 - (qd + qn) ^ 2 ∧ Sd ^ 2 - 2 * (qd + qn) * qd + (1 - b) * (qd + qn) ^ 2 ≤ S ^ 2 - (qd + qn) ^ 2 ∧
      |N * (qd + qn)| ≤ 2 / 3 ∧
      gq (Sd ^ 2) qd (1 - b) (-(1 - N * (qd + qn))) ((1 - N * (qd + qn)) * (qd + qn) - b) (-(1 - N * (qd + qn)))
          ((1 - N * (qd + qn)) * (qd + qn) - b) ≤ 50 / 9 * (S ^ 2 - (qd + qn) ^ 2) + 2 * b ^ 2 := by
  obtain ⟨q, hq⟩ : ∃ q, q = qd + qn := ⟨_, rfl⟩
  have b0 := h.b0; have b1 := h.b1
  have D0 : 0 ≤ S ^ 2 - q ^ 2 := by rw [hq, hS]; linarith [h.q_le]
  have q1 : |q| ≤ S := abs_le_of_sq_le_sq (by linarith) S0
  have G1 : Sd ^ 2 - 2 * q * qd + (1 - b) * q ^ 2 ≤ S ^ 2 - q ^ 2 := by
    -- the difference is the quadratic form of `(S_n², q_n, b)` at `(1, -q)`
    have h1 := gq_nonneg (sq_nonneg Sn) b0 h.cn 1 (-q)
    rw [gq] at h1
    have h2 : qn = q - qd := by rw [hq]; ring
    rw [hS]; rw [h2] at h1; nlinarith
  have T1 : |N * q| ≤ 2 / 3 := by
    rw [abs_mul, abs_of_pos N0]
    exact (mul_le_mul_of_nonneg_left (by linarith) N0.le).trans N1
  rw [← hq]
  refine ⟨D0, G1, T1, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 1 - N * q := ⟨_, rfl⟩
  have T2 := abs_le.mp T1
  have T3 : T ^ 2 ≤ 25 / 9 := by
    have : T ^ 2 ≤ (5 / 3) ^ 2 := sq_le_sq' (by rw [hT]; linarith) (by rw [hT]; linarith)
    linarith
  rw [← hT]
  have h1 := gq_nonneg (sq_nonneg Sd) (sub_nonneg.mpr b1) h.cd T (-(T * q) - b)
  have h2 := gq_nonneg (sq_nonneg Sd) (sub_nonneg.mpr b1) h.cd 1 (-q)
  have e1 : gq (Sd ^ 2) qd (1 - b) 1 (-q) 1 (-q) = Sd ^ 2 - 2 * q * qd + (1 - b) * q ^ 2 := by rw [gq]; ring
  have e2 : gq (Sd ^ 2) qd (1 - b) (-T) (T * q - b) (-T) (T * q - b) + gq (Sd ^ 2) qd (1 - b) T (-(T * q) - b) T (-(T * q) - b) =
      2 * T ^ 2 * (Sd ^ 2 - 2 * q * qd + (1 - b) * q ^ 2) + 2 * b ^ 2 * (1 - b) := by rw [gq, gq]; ring
  rw [e1] at h2
  have h3 : T ^ 2 * (Sd ^ 2 - 2 * q * qd + (1 - b) * q ^ 2) ≤ 25 / 9 * (S ^ 2 - q ^ 2) := mul_le_mul T3 G1 h2 (by norm_num)
  have h4 : b ^ 2 * (1 - b) ≤ b ^ 2 := by nlinarith [mul_nonneg (sq_nonneg b) b0]
  linarith

/-- **The generator on the weight.** -/
theorem psi_le (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) (S0 : 0 ≤ S) (hS : S ^ 2 = Sd ^ 2 + Sn ^ 2) (R0 : 0 ≤ R)
    (hR : R ^ 2 = 1 + S ^ 2) (hN : N * (1 + R) = 2 / 3) (hQ : Q * (S + 2) = S ^ 2) (hl : |(qd + qn) ^ 2 * l| ≤ ε ^ 2 / 3) :
    lw k b qd qn hd hn Sd S N l + 1 / 96 * gq (Sd ^ 2) qd (1 - b) (-(1 - N * (qd + qn))) ((1 - N * (qd + qn)) * (qd + qn) - b)
      (-(1 - N * (qd + qn))) ((1 - N * (qd + qn)) * (qd + qn) - b) ≤ 2 * ε ^ 2 - Q / 20 := by
  obtain ⟨N0, N3, N1, N2⟩ := n_facts S0 R0 hR hN
  obtain ⟨D0, G1, T1, G2⟩ := noise_psi h S0 hS N0 N1
  have b0 := h.b0; have b1 := h.b1
  have hh : |hd + hn| ≤ ε ^ 2 := by
    refine (abs_add_le _ _).trans ((add_le_add h.hd' h.hn').trans (le_of_eq (by ring)))
  have cn := h.cn
  have q1 : |qd + qn| ≤ S := abs_le_of_sq_le_sq (h.q_le.trans hS.ge) S0
  have sn : Sn ^ 2 ≤ S ^ 2 := by rw [hS]; linarith [sq_nonneg Sd]
  rw [lw]
  generalize gq (Sd ^ 2) qd (1 - b) (-(1 - N * (qd + qn))) ((1 - N * (qd + qn)) * (qd + qn) - b)
      (-(1 - N * (qd + qn))) ((1 - N * (qd + qn)) * (qd + qn) - b) = G at *
  generalize Sd ^ 2 - 2 * (qd + qn) * qd + (1 - b) * (qd + qn) ^ 2 = Gq at *
  generalize hd + hn = hh' at *
  generalize qd + qn = q at *
  obtain ⟨D, hD⟩ : ∃ D, D = S ^ 2 - q ^ 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = √b := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; exact Real.sqrt_nonneg _
  have w2 : w ^ 2 = b := by rw [hw]; exact Real.sq_sqrt b0
  have w1 : w ≤ 1 := by nlinarith
  rw [← hD] at D0 G1 G2 ⊢
  have T2 := abs_le.mp T1
  have q2 := abs_le.mp q1
  -- the terms with `D`
  have s1 : -((1 - N * q) * (D + hh')) + N * Gq ≤ -(D / 3) + 5 / 3 * ε ^ 2 := by
    have h1 : N * Gq ≤ N * D := mul_le_mul_of_nonneg_left G1 N0.le
    have h2 : N * q + N ≤ 2 / 3 := by
      have := mul_le_mul_of_nonneg_left q2.2 N0.le
      linarith
    have h3 : (N * q + N) * D ≤ 2 / 3 * D := mul_le_mul_of_nonneg_right h2 D0
    have h4 : -((1 - N * q) * hh') ≤ 5 / 3 * ε ^ 2 := by
      have h5 : |(1 - N * q) * hh'| ≤ 5 / 3 * ε ^ 2 := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hh (abs_nonneg _) (by norm_num)
      linarith [(abs_le.mp h5).1]
    linarith
  -- the terms with `q²`
  have s2 : -N * q ^ 2 * (k - 1 + 2 * b) ≤ -(2 * (N * q ^ 2) * (1 + b)) := by
    have : 0 ≤ N * q ^ 2 * (k - 3) := mul_nonneg (mul_nonneg N0.le (sq_nonneg _)) (by linarith [h.hk])
    linarith
  have s3 : N * q * qn ≤ N * q ^ 2 * (w + w ^ 2) + D / 12 := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    have h1 : (N * q * qn) ^ 2 ≤ (N * q) ^ 2 * ((q ^ 2 + D) * w ^ 2) := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left (cn.trans ?_) (sq_nonneg _)
      rw [w2]; exact mul_le_mul_of_nonneg_right (by linarith) b0
    have h2 : (N * q) ^ 2 * (D * w ^ 2) ≤ N * q ^ 2 * (D * w ^ 2) / 3 := by
      have : N * (N * q ^ 2 * (D * w ^ 2)) ≤ 1 / 3 * (N * q ^ 2 * (D * w ^ 2)) := mul_le_mul_of_nonneg_right N3 (by positivity)
      linarith
    have h3 : 0 ≤ (N * q ^ 2 * w ^ 2 - D / 12) ^ 2 := sq_nonneg _
    have h4 : 0 ≤ 2 * (N * q ^ 2 * w) * (N * q ^ 2 * w ^ 2 + D / 12) := by positivity
    linarith
  have s4 : b * (k - 3 * (1 - b)) ≥ 3 * w ^ 4 := by
    have h1 : 0 ≤ b * (k - 3) := mul_nonneg b0 (by linarith [h.hk])
    have h2 : w ^ 4 = b ^ 2 := by rw [← w2]; ring
    rw [h2]; linarith
  have s5 : b * q ≤ w ^ 2 * |q| := by rw [w2]; exact mul_le_mul_of_nonneg_left (le_abs_self _) b0
  have s6 := core (N := N) w0 w1 (abs_nonneg q) D0 S0 (by rw [sq_abs, hD]; ring) N0 N2
  rw [sq_abs] at s6
  -- the size of `Q`
  have s7 : Q ≤ 3 / 2 * (N * q ^ 2) + D / 2 := by
    have h1 : 0 < S + 2 := by linarith
    refine le_of_mul_le_mul_right ?_ h1
    have h2 : 2 / 3 * q ^ 2 ≤ N * (S + 2) * q ^ 2 := mul_le_mul_of_nonneg_right N2 (sq_nonneg _)
    have h3 : D * 2 ≤ D * (S + 2) := mul_le_mul_of_nonneg_left (by linarith) D0
    rw [hQ]; linarith
  have s8 : G / 96 ≤ 25 / 432 * D + w ^ 4 / 48 := by
    have h2 : w ^ 4 = b ^ 2 := by rw [← w2]; ring
    rw [h2]; linarith
  have s9 := (abs_le.mp hl).2
  have s10 : N * q ^ 2 * (1 + b) = N * q ^ 2 * (1 + w ^ 2) := by rw [w2]
  linarith

/-- The cross term of `U` and `Ψ`: `(k - 1) Γ(U, Ψ) / (2γ)`. -/
theorem cross (h : Pt k Λ ε b qd qn hd hn Sd Sn Pd Pn) (S0 : 0 ≤ S) (hS : S ^ 2 = Sd ^ 2 + Sn ^ 2) (N0 : 0 < N)
    (N1 : N * (S + 1) ≤ 2 / 3) {A B U : ℝ} (U0 : 0 ≤ U) (hU : gq (Sd ^ 2) qd (1 - b) A B A B ≤ (30 * U) ^ 2) :
    |gq (Sd ^ 2) qd (1 - b) A B (-(1 - N * (qd + qn))) ((1 - N * (qd + qn)) * (qd + qn) - b)| ≤ 90 * (S + 1) * U := by
  obtain ⟨D0, G1, T1, G2⟩ := noise_psi h S0 hS N0 N1
  have b0 := h.b0; have b1 := h.b1
  refine abs_le_of_sq_le_sq ((gq_cs h.cd _ _ _ _).trans ?_) (by positivity)
  have h1 : gq (Sd ^ 2) qd (1 - b) (-(1 - N * (qd + qn))) ((1 - N * (qd + qn)) * (qd + qn) - b)
      (-(1 - N * (qd + qn))) ((1 - N * (qd + qn)) * (qd + qn) - b) ≤ (3 * (S + 1)) ^ 2 := by
    refine G2.trans ?_
    nlinarith [sq_nonneg (qd + qn)]
  calc _ ≤ (30 * U) ^ 2 * (3 * (S + 1)) ^ 2 :=
        mul_le_mul hU h1 (gq_nonneg (sq_nonneg Sd) (sub_nonneg.mpr b1) h.cd _ _) (sq_nonneg _)
    _ = _ := by ring

end RTS.RankStrongWeight
