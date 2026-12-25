import RTS.Concentration.LimitMap.GlobalAttraction

/-!
# One refreshed cycle at large radius (paper: `ass:C`(ii) with full refreshes)

A cycle starts at `Q = 0` and applies the limit map without friction refresh `K` times. While the midpoint radius stays above
`ρ₃ = 256 + 8 γₙ` it decreases by at least `min (K h, 2)² / 8` over the cycle.
-/

open Real

namespace RTS.CoordCycleLarge

open LyapunovStep Attraction

variable {γn h : ℝ}

/-- The radius after a step in terms of the new cosine. -/
theorem rad_next (hγ : 0 < γn) (h0 : 0 < h) {z : ℝ × ℝ} (hz : 0 < mz z) (ht : cs h (F γn 0 h z) ≤ 0) :
    rad h (F γn 0 h z) ≤ rad h z + h * cs h (F γn 0 h z) := by
  obtain ⟨p0, e, -, -, -⟩ := rad_spec (h := h) hz
  have hz' := (step_pos hγ le_rfl h0 (by simp) hz).1
  obtain ⟨p0', e', ep', c1', c2'⟩ := rad_spec (h := h) hz'
  obtain ⟨n1, n2⟩ := next_mid (γn := γn) (γr := 0) (h := h) z
  rw [e', e] at n1
  rw [ep'] at n2
  have k : (rad h (F γn 0 h z) - h * cs h (F γn 0 h z)) ^ 2 ≤ rad h z ^ 2 := by
    have s : cs h (F γn 0 h z) ^ 2 ≤ 1 := by nlinarith
    have : rad h (F γn 0 h z) ^ 2 = rad h z ^ 2 + 2 * h * (rad h (F γn 0 h z) * cs h (F γn 0 h z)) - h ^ 2 := by
      rw [n1, n2]; ring
    nlinarith [mul_le_mul_of_nonneg_left s (sq_nonneg h)]
  have := abs_le_of_sq_le_sq k p0.le
  linarith [(abs_le.mp this).2]

/-- **Decrease of the radius over a cycle.** -/
theorem cycle (hγ : 0 < γn) (h0 : 0 < h) (h2 : 2 * γn * h ≤ 1) (h3 : h ≤ 1 / 384) {R : ℝ} (hR : 0 < R) {K : ℕ}
    (hK : ∀ j, j ≤ K → 256 + 8 * γn ≤ rad h ((F γn 0 h)^[j] (R, 0))) :
    rad h ((F γn 0 h)^[K] (R, 0)) ≤ rad h (R, 0) - min (K * h) 2 ^ 2 / 8 := by
  have z0 : 0 < mz (R, 0) := by simpa [mz] using hR
  have pos := mz_iter hγ le_rfl h0 (by simp) z0
  have key : ∀ j : ℕ, j ≤ K → cs h ((F γn 0 h)^[j] (R, 0)) ≤ max (-(1 / 2)) (h / 512 - j * h / 2) ∧
      rad h ((F γn 0 h)^[j] (R, 0)) ≤ rad h (R, 0) - min (j * h) 2 ^ 2 / 8 := by
    intro j
    induction j with
    | zero =>
      intro _
      have r0 := hK 0 (Nat.zero_le _)
      rw [Function.iterate_zero_apply] at r0
      refine ⟨le_max_of_le_right ?_, by simp⟩
      rw [Function.iterate_zero_apply, cs, div_le_iff₀ (by linarith)]
      simp only [pp, zero_add, Nat.cast_zero, zero_mul, zero_div, sub_zero]
      nlinarith
    | succ j ih =>
      intro hj
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hr := hK j (by omega)
      have p := pos j
      rw [Function.iterate_succ_apply']
      generalize (F γn 0 h)^[j] (R, 0) = z at *
      obtain ⟨L1, L2⟩ := large_step hγ le_rfl h0 h2 (by linarith) p (by linarith) (by linarith)
      have t1 : cs h (F γn 0 h z) ≤ max (-(1 / 2)) (h / 512 - ((j + 1 : ℕ) : ℝ) * h / 2) := by
        rcases le_or_gt (cs h z) (-(1 / 2)) with a | a
        · exact le_max_of_le_left (L1 a).1
        · have b := (L2 a).1
          have c : cs h z ≤ h / 512 - j * h / 2 := (le_max_iff.mp i1).resolve_left (by linarith)
          have d : (0 : ℝ) ≤ j * h := by positivity
          refine le_max_of_le_right ?_
          push_cast
          nlinarith
      refine ⟨t1, ?_⟩
      obtain ⟨y, hy⟩ : ∃ y, y = min (((j + 1 : ℕ) : ℝ) * h) 2 := ⟨_, rfl⟩
      obtain ⟨x, hx⟩ : ∃ x, x = min ((j : ℝ) * h) 2 := ⟨_, rfl⟩
      have t2 : cs h (F γn 0 h z) ≤ -(y / 4) := by
        refine t1.trans (max_le ?_ ?_)
        · have := min_le_right (((j + 1 : ℕ) : ℝ) * h) 2
          rw [hy]; linarith
        · have := min_le_left (((j + 1 : ℕ) : ℝ) * h) 2
          have d : (0 : ℝ) ≤ j * h := by positivity
          rw [hy]; push_cast at this ⊢; linarith
      have y0 : 0 ≤ y := by rw [hy]; positivity
      have x0 : 0 ≤ x := by rw [hx]; positivity
      have xy : x ≤ y := by rw [hx, hy]; refine min_le_min_right _ ?_; push_cast; nlinarith
      have yx : y ≤ x + h := by
        rw [hx, hy]
        push_cast
        rcases min_choice ((j : ℝ) * h) 2 with c | c <;> rw [c]
        · exact (min_le_left _ _).trans (by linarith)
        · exact (min_le_right _ _).trans (by linarith)
      have r1 := rad_next hγ h0 p (t2.trans (by linarith))
      rw [← hx] at i2
      rw [← hy]
      have m := mul_le_mul_of_nonneg_left t2 h0.le
      nlinarith [mul_nonneg (sub_nonneg.mpr yx) y0]
  exact (key K le_rfl).2

/-- Between the endpoint and the midpoint radius. -/
theorem rad_zero_le (h0 : 0 < h) {z : ℝ × ℝ} (hz : 0 < mz z) : rad h (z.1, 0) ≤ rad h z + h := by
  obtain ⟨p0, e, ep, c1, c2⟩ := rad_spec (h := h) hz
  rw [rad, sqrt_le_left (by linarith)]
  have e2 : rr h z.1 0 = rr h z.1 z.2 - h * z.2 := by simp only [rr]; ring
  have e3 : z.2 = rad h z * cs h z - h / 2 := by rw [← ep]; simp only [pp]; ring
  rw [e2, e, e3]
  nlinarith [mul_nonneg (mul_pos h0 p0).le (by linarith : 0 ≤ cs h z + 1), mul_pos h0 p0]

theorem rad_iter (hγ : 0 < γn) (h0 : 0 < h) {z : ℝ × ℝ} (hz : 0 < mz z) (k : ℕ) :
    rad h ((F γn 0 h)^[k] z) ≤ rad h z + k * h := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine (rad_le hγ le_rfl h0 (by simp) (mz_iter hγ le_rfl h0 (by simp) hz k)).trans ?_
    push_cast; linarith

/-- **One refreshed cycle.** The endpoint radius decreases by a fixed amount or is below a fixed bound. -/
theorem endpoint (hγ : 0 < γn) (h0 : 0 < h) (h2 : 2 * γn * h ≤ 1) (h3 : h ≤ 1 / 384) {R : ℝ} (hR : 0 < R) {K : ℕ} {a b : ℝ}
    (ha : 0 < a) (hKa : a ≤ K * h) (hKb : K * h ≤ b) :
    rad h (((F γn 0 h)^[K] (R, 0)).1, 0) ≤ max (256 + 8 * γn + b + h) (rad h (R, 0) - min a 2 ^ 2 / 8 + h) := by
  have z0 : 0 < mz (R, 0) := by simpa [mz] using hR
  have pos := mz_iter hγ le_rfl h0 (by simp) z0
  refine (rad_zero_le h0 (pos K)).trans ?_
  by_cases hc : ∀ j, j ≤ K → 256 + 8 * γn ≤ rad h ((F γn 0 h)^[j] (R, 0))
  · refine le_max_of_le_right ?_
    have k1 := cycle hγ h0 h2 h3 hR hc
    have k2 : min a 2 ≤ min (K * h) 2 := min_le_min_right _ hKa
    have k3 : 0 ≤ min a 2 := by positivity
    nlinarith [pow_le_pow_left₀ k3 k2 2]
  · push Not at hc
    obtain ⟨j, hj, hr⟩ := hc
    refine le_max_of_le_left ?_
    have e : (F γn 0 h)^[K] (R, 0) = (F γn 0 h)^[K - j] ((F γn 0 h)^[j] (R, 0)) := by
      rw [← Function.iterate_add_apply]; congr 2; omega
    have k := rad_iter hγ h0 (pos j) (K - j)
    rw [← e] at k
    have k2 : ((K - j : ℕ) : ℝ) * h ≤ K * h := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) h0.le
    linarith

end RTS.CoordCycleLarge
