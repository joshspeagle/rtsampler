import RTS.Dynamics.ProductTargets.KickMidpoint

/-!
# One exact kick in the variables of the product limit (paper: `thm:product`)

`v` has mean square one over the `D` coordinates, `g` is the score at the midpoint with mean square `P ≤ B`, and
`D η⁴ = Λ`. The kick is the leapfrog kick `v + η g` plus a coupling of the coordinates through two scalars `q` and `ε`.
-/

open Real Finset

namespace RTS.KickStep

/-- Mean over the coordinates. -/
noncomputable def avg {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ := (∑ i, f i) / Fintype.card ι

/-- The rapidity of the kick, with `r² = P`. -/
noncomputable def dl (D η r : ℝ) : ℝ := η * (D / (D - 1)) * r

/-- `0 ≤ tanh x ≤ x` for `x ≥ 0`. -/
theorem tanh_le {x : ℝ} (h : 0 ≤ x) : 0 ≤ tanh x ∧ tanh x ≤ x := by
  have c := cosh_pos x
  rw [tanh_eq_sinh_div_cosh]
  refine ⟨div_nonneg (sinh_nonneg_iff.mpr h) c.le, ?_⟩
  rw [div_le_iff₀ c]
  have m : MonotoneOn (fun x => x * cosh x - sinh x) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun y hy => ?_
    rw [interior_Ici] at hy
    have d : HasDerivAt (fun x => x * cosh x - sinh x) (1 * cosh y + y * sinh y - cosh y) y :=
      ((hasDerivAt_id' y).fun_mul (hasDerivAt_cosh y)).fun_sub (hasDerivAt_sinh y)
    rw [d.deriv]
    have := mul_nonneg (le_of_lt hy) (sinh_nonneg_iff.mpr (le_of_lt hy))
    linarith
  have := m Set.self_mem_Ici h h
  simp only [zero_mul, sinh_zero, sub_zero] at this
  linarith

set_option maxHeartbeats 1600000 in
/-- The strength of the kick, `2 tanh (δ/2) = η r (1 + ε)`. -/
theorem strength {B Λ D η r : ℝ} (B1 : 1 ≤ B) (Λ0 : 0 < Λ) (hD : 2 ≤ D) (h0 : 0 < η) (hΛ : D * η ^ 4 = Λ)
    (r0 : 0 ≤ r) (rB : r ≤ B) (small : 2 * (2 / Λ + 5 * B ^ 2) * η ≤ 1) : ∃ ε : ℝ,
      2 * tanh (dl D η r / 2) = η * r * (1 + ε) ∧ |ε| ≤ (2 / Λ + 5 * B ^ 2) * η ^ 2 ∧ |ε| ≤ 1 / 2 ∧
      |ε + η ^ 2 * r ^ 2 / 12| ≤ (2 / Λ + B ^ 2 * (2 / Λ + 5 * B ^ 2) + 4 * B ^ 4) * η ^ 4 ∧
      0 ≤ tanh (dl D η r / 2) ∧ tanh (dl D η r / 2) ≤ η * B ∧ η * B ≤ 1 / 2 ∧ η ≤ 1 := by
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = 2 / Λ + 5 * B ^ 2 := ⟨_, rfl⟩
  have l0 : 0 < 2 / Λ := by positivity
  have c5 : 5 ≤ c1 := by rw [hc1]; nlinarith
  have cB : 5 * B ≤ c1 := by rw [hc1]; nlinarith
  rw [← hc1] at small ⊢
  have η1 : η ≤ 1 := by nlinarith
  have ηB : η * B ≤ 1 / 2 := by nlinarith
  have κ : D / (D - 1) = 1 + 1 / (D - 1) := by
    have : D - 1 ≠ 0 := by linarith
    field_simp; ring
  have κ1 : 1 / (D - 1) ≤ 2 / Λ * η ^ 4 := by
    rw [div_le_iff₀ (by linarith)]
    have : 2 / Λ * η ^ 4 * (D - 1) = 2 / Λ * (D * η ^ 4) * ((D - 1) / D) := by field_simp
    rw [this, hΛ, div_mul_cancel₀ _ Λ0.ne', mul_div_assoc', le_div_iff₀ (by linarith)]
    linarith
  have κ0 : 0 ≤ 1 / (D - 1) := by have : 0 < D - 1 := by linarith
                                  positivity
  have κ2 : 1 / (D - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  obtain ⟨k, hk⟩ : ∃ k, k = 1 / (D - 1) := ⟨_, rfl⟩
  rw [← hk] at κ κ1 κ0 κ2
  have δe : dl D η r = η * r * (1 + k) := by rw [dl, κ]; ring
  have y0 : 0 ≤ η * r := by positivity
  have yB : η * r ≤ η * B := by gcongr
  have δ0 : 0 ≤ dl D η r / 2 := by rw [δe]; positivity
  obtain ⟨t0, t1⟩ := tanh_le δ0
  have t2 : tanh (dl D η r / 2) ≤ η * r := t1.trans (by rw [δe]; nlinarith)
  have d := KickMid.delta_of (dl D η r) (by rw [abs_of_nonneg t0]; linarith)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = tanh (dl D η r / 2) := ⟨_, rfl⟩
  rw [← hτ] at t0 t1 t2 d ⊢
  rcases y0.eq_or_lt with y | y
  · have τ0 : τ = 0 := le_antisymm (by rw [y]; exact t2) t0
    have r' : r = 0 := (mul_eq_zero.mp y.symm).resolve_left h0.ne'
    refine ⟨0, by rw [τ0, r']; ring, by rw [abs_zero]; positivity, by norm_num, ?_, t0, by linarith, ηB, η1⟩
    rw [r']; norm_num; positivity
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = η * r := ⟨_, rfl⟩
    rw [δe] at d
    rw [← hY] at y yB t2 d ⊢
    let ε := 2 * τ / Y - 1
    have e1 : 2 * τ = Y * (1 + ε) := by simp only [ε]; field_simp; ring
    have d' : |k - ε - 2 / 3 * τ ^ 3 / Y| ≤ 4 * Y ^ 4 := by
      have : Y * (1 + k) - 2 * τ - 2 / 3 * τ ^ 3 = Y * (k - ε - 2 / 3 * τ ^ 3 / Y) := by rw [e1]; field_simp; ring
      rw [this, abs_mul, abs_of_pos y] at d
      refine le_of_mul_le_mul_left (d.trans ?_) y
      rw [abs_of_nonneg t0]
      calc 4 * τ ^ 5 ≤ 4 * Y ^ 5 := by gcongr
        _ = _ := by ring
    have τ3 : 2 / 3 * τ ^ 3 / Y ≤ 2 / 3 * Y ^ 2 := by
      rw [div_le_iff₀ y]
      calc _ ≤ 2 / 3 * Y ^ 3 := by gcongr
        _ = _ := by ring
    have τ4 : 0 ≤ 2 / 3 * τ ^ 3 / Y := by positivity
    have Y1 : Y ≤ 1 := by linarith
    have Y2 : Y ^ 4 ≤ Y ^ 2 := pow_le_pow_of_le_one y.le Y1 (by norm_num)
    have YB : Y ^ 2 ≤ B ^ 2 * η ^ 2 := by
      calc _ ≤ (η * B) ^ 2 := by gcongr
        _ = _ := by ring
    have η42 : η ^ 4 ≤ η ^ 2 := pow_le_pow_of_le_one h0.le η1 (by norm_num)
    obtain ⟨u1, u2⟩ := abs_le.mp d'
    have a1 : |ε| ≤ c1 * η ^ 2 := by
      have : k ≤ 2 / Λ * η ^ 2 := κ1.trans (by gcongr)
      have x : c1 * η ^ 2 = 2 / Λ * η ^ 2 + 5 * (B ^ 2 * η ^ 2) := by rw [hc1]; ring
      rw [x, abs_le]
      constructor <;> nlinarith
    have a2 : |ε| ≤ 1 / 2 := a1.trans (by nlinarith)
    refine ⟨ε, e1, a1, a2, ?_, t0, by linarith, ηB, η1⟩
    have x : 2 / 3 * τ ^ 3 / Y = Y ^ 2 * (1 + ε) ^ 3 / 12 := by
      have : τ = Y * (1 + ε) / 2 := by linarith
      rw [this]; field_simp; ring
    have z : ε + η ^ 2 * r ^ 2 / 12 = k - (k - ε - 2 / 3 * τ ^ 3 / Y) - Y ^ 2 * ((1 + ε) ^ 3 - 1) / 12 := by
      rw [x, hY]; ring
    obtain ⟨v1, v2⟩ := abs_le.mp a2
    have c3 : |(1 + ε) ^ 3 - 1| ≤ 5 * |ε| := by
      have : (1 + ε) ^ 3 - 1 = ε * (3 + 3 * ε + ε ^ 2) := by ring
      rw [this, abs_mul, mul_comm]
      gcongr
      rw [abs_le]; constructor <;> nlinarith
    rw [z]
    refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
    rw [abs_of_nonneg κ0, abs_div, abs_mul, abs_of_nonneg (sq_nonneg Y), abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    have w1 : Y ^ 2 * |(1 + ε) ^ 3 - 1| / 12 ≤ B ^ 2 * c1 * η ^ 4 := by
      calc _ ≤ (B ^ 2 * η ^ 2) * (5 * (c1 * η ^ 2)) / 12 := by gcongr; exact c3.trans (by gcongr)
        _ = 5 / 12 * (B ^ 2 * c1 * η ^ 4) := by ring
        _ ≤ 1 * (B ^ 2 * c1 * η ^ 4) := by gcongr; norm_num
        _ = _ := one_mul _
    have w2 : 4 * Y ^ 4 ≤ 4 * B ^ 4 * η ^ 4 := by
      calc _ ≤ 4 * (η * B) ^ 4 := by gcongr
        _ = _ := by ring
    calc _ ≤ 2 / Λ * η ^ 4 + 4 * B ^ 4 * η ^ 4 + B ^ 2 * c1 * η ^ 4 := by linarith
      _ = _ := by ring

set_option maxHeartbeats 3200000 in
/-- The scalar form of the kick estimates. `a` is the cosine between velocity and score, `Zz` the volume factor. -/
theorem scalar {B Λ : ℝ} (B1 : 1 ≤ B) (Λ0 : 0 < Λ) : ∃ c, 1 ≤ c ∧ ∀ D η r a : ℝ, 2 ≤ D → 0 < η → c * η ≤ 1 →
    D * η ^ 4 = Λ → 0 ≤ r → r ≤ B → |a| ≤ 1 → ∃ q ε : ℝ,
      let δ := dl D η r
      let Zz := cosh δ + a * sinh δ
      0 < Zz ∧ 0 < 1 + η * q / 2 ∧ 1 / 2 ≤ 1 + η * q / 2 ∧
      1 / Zz = 1 + -(η * q) / (1 + η * q / 2) ∧
      (0 < r → (sinh δ + a * (cosh δ - 1)) / Zz / r = η * (1 + ε) / (1 + η * q / 2)) ∧
      (r = 0 → q = 0) ∧
      |q| ≤ 2 * B ∧ |ε| ≤ c * η ^ 2 ∧ |ε + η ^ 2 * r ^ 2 / 12| ≤ c * η ^ 4 ∧
      |q - (a * r + η / 2 * r ^ 2)| ≤ c * η * (|q| + η ^ 2) ∧
      |log Zz - δ * ((a + (a + sinh δ + a * (cosh δ - 1)) / Zz) / 2) - η ^ 3 * r ^ 2 * q / 6| ≤
        c * η ^ 3 * |q| * (η + |q|) := by
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = 2 / Λ + 5 * B ^ 2 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = 2 / Λ + B ^ 2 * c1 + 4 * B ^ 4 := ⟨_, rfl⟩
  have l0 : 0 < 2 / Λ := by positivity
  have c10 : 0 ≤ c1 := by rw [hc1]; positivity
  have c20 : 0 ≤ c2 := by rw [hc2]; positivity
  have q1 : 0 ≤ c1 * B ^ 2 := by positivity
  have q2 : 0 ≤ B ^ 4 := by positivity
  refine ⟨2 * c1 + c1 * B ^ 2 + c2 + 2 * B + 20 * B ^ 4, by nlinarith, fun D η r a hD h0 hc hΛ r0 rB ha => ?_⟩
  obtain ⟨c, hcc⟩ : ∃ c, c = 2 * c1 + c1 * B ^ 2 + c2 + 2 * B + 20 * B ^ 4 := ⟨_, rfl⟩
  rw [← hcc] at hc ⊢
  have c11 : 2 * c1 ≤ c := by rw [hcc]; linarith
  have cc2 : c2 ≤ c := by rw [hcc]; linarith
  obtain ⟨ε, e1, e2, e3, e4, t0, t1, ηB, η1⟩ := strength B1 Λ0 hD h0 hΛ r0 rB (by
    rw [← hc1]; exact (by gcongr : 2 * c1 * η ≤ c * η).trans hc)
  rw [← hc1] at e2 e4
  rw [← hc2] at e4
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = dl D η r := ⟨_, rfl⟩
  have K := KickMid.tanh_half δ
  rw [← hδ] at e1 t0 t1 ⊢
  have C := fun b => KickMid.coupling (δ := δ) (b := b)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = tanh (δ / 2) := ⟨_, rfl⟩
  simp only [← hτ] at e1 t0 t1 K C
  have aτ : |τ| = τ := abs_of_nonneg t0
  have τ1 : |τ| < 1 := by rw [aτ]; linarith
  obtain ⟨b1, ab⟩ := KickMid.mid_of τ1 ha
  obtain ⟨b, hb⟩ : ∃ b, b = (a + τ) / (1 + a * τ) := ⟨_, rfl⟩
  simp only [← hb] at b1 ab
  obtain ⟨p1, p2, z1, z2⟩ := KickMid.kick_mid τ1 b1
  rw [← ab] at z1 z2
  obtain ⟨K1, K2, K3⟩ := K
  rw [← K1, ← K2] at z1 z2
  have C := C b (by rw [aτ]; linarith) b1
  have bτ : |b * τ| ≤ η * B := by
    rw [abs_mul, aτ]; exact (mul_le_of_le_one_left t0 b1).trans t1
  obtain ⟨m1, m2⟩ := abs_le.mp bτ
  have aτ1 : 0 < 1 + a * τ := by
    have : |a * τ| ≤ η * B := by rw [abs_mul, aτ]; exact (mul_le_of_le_one_left t0 ha).trans t1
    linarith [(abs_le.mp this).1]
  let q := 2 * (b * τ) / η
  have hq : η * q / 2 = b * τ := by simp only [q]; field_simp
  have q3 : |q| ≤ 2 * B := by
    simp only [q]
    rw [abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_mul, abs_of_pos two_pos]; linarith
  have q4 : q = (1 + ε) * (r * b) := by
    have : η * q = η * ((1 + ε) * (r * b)) := by linear_combination 2 * hq + b * e1
    exact mul_left_cancel₀ h0.ne' this
  have aq := abs_nonneg q
  have c0 : 0 ≤ c := by linarith
  obtain ⟨v1, v2⟩ := abs_le.mp e3
  have ρ : |r * b| ≤ 2 * |q| := by
    have : |q| = (1 + ε) * |r * b| := by rw [q4, abs_mul (1 + ε), abs_of_pos (by linarith : 0 < 1 + ε)]
    rw [this]; nlinarith [abs_nonneg (r * b)]
  have Zp : 0 < cosh δ + a * sinh δ := by rw [z1]; positivity
  refine ⟨q, ε, Zp, by rw [hq]; exact p2, by rw [hq]; linarith, ?_, fun rp => ?_, fun rz => ?_, q3,
    e2.trans (by gcongr; linarith), e4.trans (by gcongr), ?_, ?_⟩
  · have : -(η * q) = -(2 * (b * τ)) := by linarith
    rw [z1, hq, this]; field_simp; ring
  · rw [z2, hq, e1]; field_simp
  · rw [q4, rz]; ring
  · have f : r * b * (1 + a * τ) = a * r + r * τ := by rw [hb]; field_simp
    have g : q - (a * r + η / 2 * r ^ 2) = ε * (r * b) + η * r ^ 2 * ε / 2 - a * τ * (r * b) := by
      rw [q4]; linear_combination f + r / 2 * e1
    rw [g]
    have s1 : |ε * (r * b)| ≤ 2 * c1 * η * |q| := by
      rw [abs_mul]
      calc _ ≤ c1 * η ^ 2 * (2 * |q|) := by gcongr
        _ = 2 * c1 * (η * η) * |q| := by ring
        _ ≤ 2 * c1 * (η * 1) * |q| := by gcongr
        _ = _ := by ring
    have s2 : |η * r ^ 2 * ε / 2| ≤ c1 * B ^ 2 * η * η ^ 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ η * r ^ 2), abs_of_pos (two_pos : (0 : ℝ) < 2)]
      calc _ ≤ η * B ^ 2 * (c1 * η ^ 2) / 1 := by gcongr; norm_num
        _ = _ := by ring
    have s3 : |a * τ * (r * b)| ≤ 2 * B * η * |q| := by
      rw [abs_mul, abs_mul, aτ]
      calc _ ≤ 1 * (η * B) * (2 * |q|) := by gcongr
        _ = _ := by ring
    calc _ ≤ 2 * c1 * η * |q| + c1 * B ^ 2 * η * η ^ 2 + 2 * B * η * |q| :=
          (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add s1 s2)) s3)
      _ ≤ _ := by
          have n1 : 0 ≤ η * |q| := by positivity
          have n2 : 0 ≤ η * η ^ 2 := by positivity
          have : c * η * (|q| + η ^ 2) = c * (η * |q|) + c * (η * η ^ 2) := by ring
          rw [this]
          have w1 : (2 * c1 + 2 * B) * (η * |q|) ≤ c * (η * |q|) := by gcongr; rw [hcc]; linarith
          have w2 : c1 * B ^ 2 * (η * η ^ 2) ≤ c * (η * η ^ 2) := by gcongr; rw [hcc]; linarith
          linarith
  · have mc : (a + (a + sinh δ + a * (cosh δ - 1)) / (cosh δ + a * sinh δ)) / 2 =
        b * (1 - τ ^ 2) / (1 - b ^ 2 * τ ^ 2) := by
      rw [add_assoc a, add_div a _ (cosh δ + a * sinh δ), z2, z1, ab]
      have n1 := p1.ne'
      have n2 := p2.ne'
      have n3 : 1 - b ^ 2 * τ ^ 2 ≠ 0 := by
        have : 1 - b ^ 2 * τ ^ 2 = (1 - b * τ) * (1 + b * τ) := by ring
        rw [this]; exact mul_ne_zero n1 n2
      have : 1 - b ^ 2 * τ ^ 2 = (1 - b * τ) * (1 + b * τ) := by ring
      rw [this, div_div_div_cancel_right₀ n1]
      field_simp; ring
    rw [mc, z1]
    have τq : τ ^ 2 = η ^ 2 * r ^ 2 * (1 + ε) ^ 2 / 4 := by
      have : τ = η * r * (1 + ε) / 2 := by linarith
      rw [this]; ring
    have x1 : 4 / 3 * b * τ ^ 3 * (1 - b ^ 2) = η ^ 3 * r ^ 2 * q / 6 +
        (η ^ 3 * r ^ 2 * q * (ε * (2 + ε)) / 6 - 4 / 3 * (η * q / 2) ^ 3) := by
      have : 4 / 3 * b * τ ^ 3 * (1 - b ^ 2) = 4 / 3 * (b * τ) * τ ^ 2 - 4 / 3 * (b * τ) ^ 3 := by ring
      rw [this, ← hq, τq]; ring
    have e : log ((1 + b * τ) / (1 - b * τ)) - δ * (b * (1 - τ ^ 2) / (1 - b ^ 2 * τ ^ 2)) - η ^ 3 * r ^ 2 * q / 6 =
        (log ((1 + b * τ) / (1 - b * τ)) - δ * (b * (1 - τ ^ 2) / (1 - b ^ 2 * τ ^ 2)) -
          4 / 3 * b * τ ^ 3 * (1 - b ^ 2)) + (η ^ 3 * r ^ 2 * q * (ε * (2 + ε)) / 6 - 4 / 3 * (η * q / 2) ^ 3) := by
      rw [x1]; ring
    rw [e]
    have η2 : η ^ 2 ≤ η := by nlinarith
    have N : 0 ≤ η ^ 3 * |q| := by positivity
    have s1 : 40 * (|b| * |τ| ^ 5) ≤ 20 * B ^ 4 * (η ^ 3 * |q| * η) := by
      have : |b| * |τ| ^ 5 = |η * q / 2| * τ ^ 4 := by rw [hq, abs_mul, aτ]; ring
      rw [this, abs_div, abs_mul, abs_of_pos h0, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      calc _ ≤ 40 * (η * |q| / 2 * (η * B) ^ 4) := by gcongr
        _ = 20 * B ^ 4 * (η ^ 3 * |q| * η ^ 2) := by ring
        _ ≤ _ := by gcongr
    have s2 : |η ^ 3 * r ^ 2 * q * (ε * (2 + ε)) / 6| ≤ c1 * B ^ 2 * (η ^ 3 * |q| * η) := by
      rw [abs_div, abs_mul, abs_mul, abs_mul ε, abs_of_nonneg (by positivity : 0 ≤ η ^ 3 * r ^ 2),
        abs_of_pos (by linarith : 0 < 2 + ε), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      calc _ ≤ η ^ 3 * B ^ 2 * |q| * (c1 * η ^ 2 * 6) / 6 := by
            have : 0 ≤ 2 + ε := by linarith
            gcongr; linarith
        _ = c1 * B ^ 2 * (η ^ 3 * |q| * η ^ 2) := by ring
        _ ≤ _ := by gcongr
    have s3 : |4 / 3 * (η * q / 2) ^ 3| ≤ 2 * B * (η ^ 3 * |q| * |q|) := by
      rw [abs_mul (4 / 3 : ℝ), abs_pow, abs_div (η * q), abs_mul η, abs_of_pos h0, abs_of_pos (two_pos : (0 : ℝ) < 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
      calc _ = 1 / 6 * |q| * (η ^ 3 * |q| * |q|) := by ring
        _ ≤ 1 * (2 * B) * (η ^ 3 * |q| * |q|) := by gcongr; norm_num
        _ = _ := by ring
    calc _ ≤ 20 * B ^ 4 * (η ^ 3 * |q| * η) + (c1 * B ^ 2 * (η ^ 3 * |q| * η) + 2 * B * (η ^ 3 * |q| * |q|)) :=
          (abs_add_le _ _).trans (add_le_add (C.trans s1) ((abs_sub _ _).trans (add_le_add s2 s3)))
      _ = (20 * B ^ 4 + c1 * B ^ 2) * (η ^ 3 * |q| * η) + 2 * B * (η ^ 3 * |q| * |q|) := by ring
      _ ≤ c * (η ^ 3 * |q| * η) + c * (η ^ 3 * |q| * |q|) := by
          have : 2 * B ≤ c := by rw [hcc]; linarith
          have : 20 * B ^ 4 + c1 * B ^ 2 ≤ c := by rw [hcc]; linarith
          gcongr
      _ = _ := by ring

end RTS.KickStep
