import RTS.LargeData.Window.CloseDensitiesMeans

/-!
# A potential near its minimum and its quadratic approximation (paper: `thm:large-data`, the posterior)

`L` is the potential of the posterior for `N` data, `m` its minimum and `N H` the Hessian there. The width of the posterior is of the order `N ^ (-1/2)`, so the
bounds use the variable `u = √N (x - m)`.

* `Pot`: the assumptions. The quadratic approximation holds in a ball of radius `r`, and outside `L` exceeds its minimum by at least `a |u|`.
* `Pot.of_convex`: a convex potential satisfies them.
* `Pot.upper`, `Pot.close`, `Pot.lower`: `exp (-(L - L m))` and `exp (-Q)` are at most a constant times `exp (-a |u|)`, their difference is of the order
  `N ^ (-1/2)`, and both are bounded below near `m`.

`BigPostGen` integrates these bounds, and `BigPost` applies the result to a data set.
-/

open MeasureTheory Measure Real Filter Topology Set
open scoped RealInnerProductSpace

namespace RTS.BigPostPot

open BigPostLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A potential near its minimum.** In the ball of radius `r` around `m` the third order error of the quadratic approximation is at most `N κ |x - m|³`. Outside
of the ball the potential exceeds its minimum by at least `a √N |x - m|`. -/
structure Pot (L : E → ℝ) (m : E) (H : E →L[ℝ] E) (N κ l r a : ℝ) : Prop where
  N1 : 1 ≤ N
  κ0 : 0 ≤ κ
  l0 : 0 < l
  r0 : 0 < r
  a0 : 0 < a
  cont : Continuous L
  low : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫
  top : ∀ x, ⟪H x, x⟫ ≤ κ * ‖x‖ ^ 2
  small : κ * r ≤ l / 4
  near : ∀ x, ‖x - m‖ ≤ r → |L x - L m - N / 2 * ⟪H (x - m), x - m⟫| ≤ N * (κ * ‖x - m‖ ^ 3)
  far : ∀ x, r ≤ ‖x - m‖ → a * (√N * ‖x - m‖) ≤ L x - L m

variable {L : E → ℝ} {m : E} {H : E →L[ℝ] E} {N κ l r a : ℝ}

/-- The error of the quadratic approximation, from the error of the linear approximation of the gradient. -/
theorem taylor [CompleteSpace E] {G : E → E} (hL : ∀ x, HasGradientAt L (G x) x) (N0 : 0 ≤ N) (κ0 : 0 ≤ κ)
    (hG : ∀ x, ‖x - m‖ ≤ r → ‖G x - N • H (x - m)‖ ≤ N * (κ * ‖x - m‖ ^ 2)) {x : E} (hx : ‖x - m‖ ≤ r) :
    |L x - L m - N / 2 * ⟪H (x - m), x - m⟫| ≤ N * (κ * ‖x - m‖ ^ 3) := by
  obtain ⟨d, hd⟩ : ∃ d, d = x - m := ⟨_, rfl⟩
  rw [← hd] at hx ⊢
  have dl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => m + t • d) d t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const d).const_add m
  have dφ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => L (m + t • d) - N / 2 * t ^ 2 * ⟪H d, d⟫) ⟪G (m + t • d) - N • H (t • d), d⟫ t := fun t => by
    have h1 := (hL (m + t • d)).hasFDerivAt.comp_hasDerivAt t (dl t)
    have h2 := (((hasDerivAt_pow 2 t).const_mul (N / 2)).mul_const ⟪H d, d⟫)
    refine (h1.sub h2).congr_deriv ?_
    rw [inner_sub_left, map_smul, inner_smul_left, inner_smul_left]
    simp; ring
  have bd : ∀ t ∈ Ico (0 : ℝ) 1, ‖⟪G (m + t • d) - N • H (t • d), d⟫‖ ≤ N * (κ * ‖d‖ ^ 3) := fun t ht => by
    have h1 : ‖m + t • d - m‖ = t * ‖d‖ := by rw [add_sub_cancel_left, norm_smul, norm_eq_abs, abs_of_nonneg ht.1]
    have h2 : t * ‖d‖ ≤ ‖d‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2.le
    have h3 := hG (m + t • d) (by rw [h1]; exact h2.trans hx)
    rw [h1, add_sub_cancel_left] at h3
    have h4 : (t * ‖d‖) ^ 2 ≤ ‖d‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg ht.1 (norm_nonneg _)) h2 2
    calc ‖⟪G (m + t • d) - N • H (t • d), d⟫‖ ≤ ‖G (m + t • d) - N • H (t • d)‖ * ‖d‖ := norm_inner_le_norm _ _
      _ ≤ N * (κ * ‖d‖ ^ 2) * ‖d‖ := mul_le_mul_of_nonneg_right (h3.trans (by gcongr)) (norm_nonneg _)
      _ = N * (κ * ‖d‖ ^ 3) := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t _ => (dφ t).hasDerivWithinAt) bd
  rw [norm_eq_abs] at h
  refine le_of_eq_of_le (congrArg abs ?_) h
  have e : m + d = x := by rw [hd]; abel
  simp [e]; ring

/-- The potential in the ball is at least half of its quadratic approximation. -/
theorem low_in (N0 : 0 ≤ N) (low : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (small : κ * r ≤ l / 4) (κ0 : 0 ≤ κ)
    (near : ∀ x, ‖x - m‖ ≤ r → |L x - L m - N / 2 * ⟪H (x - m), x - m⟫| ≤ N * (κ * ‖x - m‖ ^ 3)) {x : E} (hx : ‖x - m‖ ≤ r) :
    N * (l / 4 * ‖x - m‖ ^ 2) ≤ L x - L m := by
  have h1 := neg_le_of_abs_le (near x hx)
  have h2 := mul_le_mul_of_nonneg_left (low (x - m)) (by linarith : 0 ≤ N / 2)
  have h3 : κ * ‖x - m‖ ≤ l / 4 := (mul_le_mul_of_nonneg_left hx κ0).trans small
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖x - m‖)) N0
  linarith [show N * (κ * ‖x - m‖ * ‖x - m‖ ^ 2) = N * (κ * ‖x - m‖ ^ 3) by ring,
    show N * (l / 4 * ‖x - m‖ ^ 2) = N / 2 * (l * ‖x - m‖ ^ 2) - N * (l / 4 * ‖x - m‖ ^ 2) by ring]

/-- **Convex potentials** grow at least linearly outside of the ball. -/
theorem low_out (N0 : 0 ≤ N) (r0 : 0 < r) (cv : ConvexOn ℝ univ L) (hr : ∀ x, ‖x - m‖ ≤ r → N * (l / 4 * ‖x - m‖ ^ 2) ≤ L x - L m)
    {x : E} (hx : r ≤ ‖x - m‖) : N * (l * r / 4 * ‖x - m‖) ≤ L x - L m := by
  have d0 : 0 < ‖x - m‖ := r0.trans_le hx
  obtain ⟨t, ht⟩ : ∃ t, t = r / ‖x - m‖ := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have t1 : t ≤ 1 := by rw [ht]; exact div_le_one_of_le₀ hx d0.le
  have hn : ‖(1 - t) • m + t • x - m‖ = r := by
    rw [show (1 - t) • m + t • x - m = t • (x - m) by module, norm_smul, norm_eq_abs, abs_of_pos t0, ht]; field_simp
  have h1 := hr _ hn.le
  have h2 := cv.2 (mem_univ m) (mem_univ x) (by linarith : 0 ≤ 1 - t) t0.le (by ring)
  rw [hn] at h1
  simp only [smul_eq_mul] at h2
  have h3 : N * (l / 4 * r ^ 2) ≤ t * (L x - L m) := by linarith
  have h4 : t * ‖x - m‖ = r := by rw [ht]; field_simp
  have h5 : t * (N * (l * r / 4 * ‖x - m‖)) = N * (l / 4 * r ^ 2) := by linear_combination (N * (l * r / 4)) * h4
  exact le_of_mul_le_mul_left (h5 ▸ h3) t0

/-- **A convex potential** whose gradient is close to `N H (x - m)` near `m` satisfies the assumptions. -/
theorem Pot.of_convex [CompleteSpace E] {G : E → E} (hL : ∀ x, HasGradientAt L (G x) x) (cv : ConvexOn ℝ univ L) (N1 : 1 ≤ N) (κ0 : 0 ≤ κ) (l0 : 0 < l)
    (r0 : 0 < r) (small : κ * r ≤ l / 4) (low : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (top : ∀ x, ⟪H x, x⟫ ≤ κ * ‖x‖ ^ 2)
    (hG : ∀ x, ‖x - m‖ ≤ r → ‖G x - N • H (x - m)‖ ≤ N * (κ * ‖x - m‖ ^ 2)) : Pot L m H N κ l r (l * r / 4) := by
  have N0 : 0 ≤ N := zero_le_one.trans N1
  have near := fun x (hx : ‖x - m‖ ≤ r) => taylor hL N0 κ0 hG hx
  refine ⟨N1, κ0, l0, r0, by positivity, continuous_iff_continuousAt.2 fun x => (hL x).hasFDerivAt.continuousAt, low, top, small, near, fun x hx => ?_⟩
  refine le_trans ?_ (low_out N0 r0 cv (fun x hx => low_in N0 low small κ0 near hx) hx)
  have h1 : √N ≤ N := by
    calc √N ≤ √(N ^ 2) := sqrt_le_sqrt (by nlinarith)
      _ = N := sqrt_sq N0
  calc l * r / 4 * (√N * ‖x - m‖) = √N * (l * r / 4 * ‖x - m‖) := by ring
    _ ≤ N * (l * r / 4 * ‖x - m‖) := mul_le_mul_of_nonneg_right h1 (by positivity)

theorem exp_sub {x y B : ℝ} (hx : exp (-x) ≤ B) (hy : exp (-y) ≤ B) : |exp (-x) - exp (-y)| ≤ |x - y| * B := by
  have key : ∀ {x y : ℝ}, exp (-x) ≤ B → x ≤ y → |exp (-x) - exp (-y)| ≤ |x - y| * B := fun {x y} hx h => by
    have e : exp (-y) = exp (-x) * exp (-(y - x)) := by rw [← exp_add]; congr 1; ring
    have h1 := add_one_le_exp (-(y - x))
    have h2 : exp (-y) ≤ exp (-x) := exp_le_exp.2 (by linarith)
    rw [abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ y - x)]
    calc exp (-x) - exp (-y) = (1 - exp (-(y - x))) * exp (-x) := by rw [e]; ring
      _ ≤ (y - x) * exp (-x) := mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
      _ ≤ (y - x) * B := mul_le_mul_of_nonneg_left hx (by linarith)
  rcases le_total x y with h | h
  · exact key hx h
  · rw [abs_sub_comm, abs_sub_comm x]; exact key hy h

section bounds

variable (P : Pot L m H N κ l r a)

include P

theorem Pot.s1 : 1 ≤ √N := by rw [← sqrt_one]; exact sqrt_le_sqrt P.N1

theorem Pot.sN : √N * √N = N := mul_self_sqrt (zero_le_one.trans P.N1)

/-- Both densities are at most a constant times `exp (-a |u|)`. -/
theorem Pot.upper (x : E) : exp (-(L x - L m)) ≤ exp (a ^ 2 / l) * exp (-(a * (√N * ‖x - m‖))) ∧
    exp (-(N / 2 * ⟪H (x - m), x - m⟫)) ≤ exp (a ^ 2 / l) * exp (-(a * (√N * ‖x - m‖))) := by
  have N0 : 0 ≤ N := zero_le_one.trans P.N1
  have l0 := P.l0
  have q : a * (√N * ‖x - m‖) - a ^ 2 / l ≤ N * (l / 4 * ‖x - m‖ ^ 2) := by
    have e : N * (l / 4 * ‖x - m‖ ^ 2) - (a * (√N * ‖x - m‖) - a ^ 2 / l) = (l * (√N * ‖x - m‖) - 2 * a) ^ 2 / (4 * l) := by
      have h := P.sN
      field_simp
      linear_combination (-(l ^ 2 * ‖x - m‖ ^ 2)) * h
    have : 0 ≤ (l * (√N * ‖x - m‖) - 2 * a) ^ 2 / (4 * l) := by positivity
    linarith
  have a2 : 0 ≤ a ^ 2 / l := by positivity
  refine ⟨?_, ?_⟩ <;> rw [← exp_add] <;> refine exp_le_exp.2 ?_
  · rcases le_total ‖x - m‖ r with h | h
    · linarith [low_in N0 P.low P.small P.κ0 P.near h]
    · linarith [P.far x h]
  · have h1 := mul_le_mul_of_nonneg_left (P.low (x - m)) (by linarith : 0 ≤ N / 2)
    have h2 : 0 ≤ N * (l / 4 * ‖x - m‖ ^ 2) := by positivity
    linarith [show N / 2 * (l * ‖x - m‖ ^ 2) = 2 * (N * (l / 4 * ‖x - m‖ ^ 2)) by ring]

/-- The difference of the densities is of the order `N ^ (-1/2)`. -/
theorem Pot.close (x : E) : |exp (-(L x - L m)) - exp (-(N / 2 * ⟪H (x - m), x - m⟫))| ≤
    1 / √N * ((κ + 1 / r) * exp (a ^ 2 / l)) * ((1 + √N * ‖x - m‖) ^ 3 * exp (-(a * (√N * ‖x - m‖)))) := by
  obtain ⟨u1, u2⟩ := P.upper x
  have s0 : 0 < √N := zero_lt_one.trans_le P.s1
  have r0 := P.r0
  have κ0 := P.κ0
  obtain ⟨t, ht⟩ : ∃ t, t = √N * ‖x - m‖ := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  rw [← ht] at u1 u2 ⊢
  have key : |exp (-(L x - L m)) - exp (-(N / 2 * ⟪H (x - m), x - m⟫))| ≤ 1 / √N * (κ * t ^ 3 + t / r) * (exp (a ^ 2 / l) * exp (-(a * t))) := by
    rcases le_total ‖x - m‖ r with h | h
    · refine (exp_sub u1 u2).trans (mul_le_mul_of_nonneg_right ((P.near x h).trans ?_) (by positivity))
      have e : N * (κ * ‖x - m‖ ^ 3) = 1 / √N * (κ * t ^ 3) := by
        rw [ht]; have h := P.sN; field_simp; linear_combination (-(κ * ‖x - m‖ ^ 3)) * h
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith [div_nonneg t0 r0.le]) (by positivity)
    · have h1 : |exp (-(L x - L m)) - exp (-(N / 2 * ⟪H (x - m), x - m⟫))| ≤ exp (a ^ 2 / l) * exp (-(a * t)) :=
        abs_sub_le_iff.2 ⟨by linarith [exp_pos (-(N / 2 * ⟪H (x - m), x - m⟫))], by linarith [exp_pos (-(L x - L m))]⟩
      have h2 : 1 ≤ 1 / √N * (κ * t ^ 3 + t / r) := by
        have : 1 ≤ 1 / √N * (t / r) := by
          rw [ht, show 1 / √N * (√N * ‖x - m‖ / r) = ‖x - m‖ / r by field_simp, le_div_iff₀ r0]; linarith
        have h3 : 0 ≤ 1 / √N * (κ * t ^ 3) := by positivity
        rw [mul_add]; linarith
      exact h1.trans (le_mul_of_one_le_left (by positivity) h2)
  refine key.trans ?_
  have h3 : κ * t ^ 3 + t / r ≤ (κ + 1 / r) * (1 + t) ^ 3 := by
    have h4 : t ^ 3 ≤ (1 + t) ^ 3 := pow_le_pow_left₀ t0 (by linarith) 3
    have h5 : t ≤ (1 + t) ^ 3 := by nlinarith [pow_nonneg t0 3, pow_nonneg t0 2]
    have h6 := mul_le_mul_of_nonneg_left h4 κ0
    have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 1 / r)
    rw [add_mul]; linarith [show t / r = 1 / r * t by ring]
  calc 1 / √N * (κ * t ^ 3 + t / r) * (exp (a ^ 2 / l) * exp (-(a * t)))
      ≤ 1 / √N * ((κ + 1 / r) * (1 + t) ^ 3) * (exp (a ^ 2 / l) * exp (-(a * t))) := by gcongr
    _ = _ := by ring

/-- Both densities are bounded below for `|u| ≤ r`. -/
theorem Pot.lower {x : E} (hx : √N * ‖x - m‖ ≤ r) : exp (-(κ * r ^ 2 + κ * r ^ 3)) ≤ exp (-(L x - L m)) ∧
    exp (-(κ * r ^ 2 + κ * r ^ 3)) ≤ exp (-(N / 2 * ⟪H (x - m), x - m⟫)) := by
  have s1 := P.s1
  have s0 : 0 < √N := zero_lt_one.trans_le s1
  have κ0 := P.κ0
  have r0 := P.r0
  have d0 := norm_nonneg (x - m)
  have d1 : ‖x - m‖ ≤ r := (le_mul_of_one_le_left d0 s1).trans hx
  have t0 : 0 ≤ √N * ‖x - m‖ := by positivity
  have h1 : N / 2 * ⟪H (x - m), x - m⟫ ≤ κ * r ^ 2 := by
    calc N / 2 * ⟪H (x - m), x - m⟫ ≤ N / 2 * (κ * ‖x - m‖ ^ 2) := mul_le_mul_of_nonneg_left (P.top _) (by linarith [P.N1])
      _ = κ / 2 * (√N * ‖x - m‖) ^ 2 := by linear_combination (-(κ / 2 * ‖x - m‖ ^ 2)) * P.sN
      _ ≤ κ / 2 * r ^ 2 := by gcongr
      _ ≤ κ * r ^ 2 := by nlinarith [mul_nonneg κ0 (sq_nonneg r)]
  have h2 : N * (κ * ‖x - m‖ ^ 3) ≤ κ * r ^ 3 := by
    calc N * (κ * ‖x - m‖ ^ 3) = κ * ((√N * ‖x - m‖) ^ 2 * ‖x - m‖) := by linear_combination (-(κ * ‖x - m‖ ^ 3)) * P.sN
      _ ≤ κ * (r ^ 2 * r) := by gcongr
      _ = κ * r ^ 3 := by ring
  have h3 := (abs_le.1 (P.near x d1)).2
  have h4 : 0 ≤ κ * r ^ 3 := by positivity
  exact ⟨exp_le_exp.2 (by linarith), exp_le_exp.2 (by linarith)⟩

end bounds

end RTS.BigPostPot
