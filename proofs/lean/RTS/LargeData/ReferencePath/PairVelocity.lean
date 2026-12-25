import RTS.LargeData.ReferencePath.CorrectedPosition

/-!
# The pair of chains: averages and the velocity (paper: `thm:large-data`)

The chain and its reference chain use the same batches and the same refresh vectors. This module bounds the mean square of the difference of the two
velocities after one step.

* `mono`: the constant of `Cmp` may be enlarged, so that one number `C` with `1 ≤ C α` serves for all bounds;
* `Sz`: the sizes of a pair of states. The unit of length is `e`, `d` is the distance of the midpoints, `a` the distance of the reference midpoint from the mode, and `r`
  bounds the squares of `a` and of the velocities;
* `split`: a mean square of the form `(q e d) ^ 2`, where `d` and `q` are not bounded. Its other bound `q ^ 2` helps for `q > 1 / e`;
* `dK`, `ds`, `dn`: the change of the damping, of the score and of the error of the batch between the two chains;
* `kick_diff`: the difference of the velocities after the kick. The damping contracts it, and the changes add a multiple of `d ^ 2` and a term of the order `e ^ 2`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigPairVel

open RateEnergy GrowRuns BigDefs BigCorr
open RatePair (vk norm_mean_le var_id)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*} [Fintype B]
variable {p : B → ℝ} {H : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m q₀ : E} {h c σ e C α : ℝ}

/-- The constant in `Cmp` may be enlarged. -/
theorem mono (N : Cmp p H s n K m q₀ h c σ e C α) {C' : ℝ} (hC : C ≤ C') : Cmp p H s n K m q₀ h c σ e C' α where
  p0 := N.p0
  p1 := N.p1
  cs := N.cs
  cn := N.cn
  cK := N.cK
  e0 := N.e0
  e1 := N.e1
  C1 := N.C1.trans hC
  α0 := N.α0
  α1 := N.α1
  h0 := N.h0
  hh := N.hh.trans (by gcongr)
  c0 := N.c0
  c1 := N.c1
  hc := N.hc.trans (by gcongr)
  σ0 := N.σ0
  hσ := N.hσ
  hq := N.hq.trans (by have := N.e0; gcongr)
  mean := N.mean
  firm := N.firm
  gap := N.gap
  lipK x y v := (N.lipK x y v).trans (by have := N.C1; gcongr)
  lipn x y := (N.lipn x y).trans (by have := N.C1; gcongr)
  bdn b y := (N.bdn b y).trans hC
  bds y := (N.bds y).trans hC
  lips x y := (N.lips x y).trans (by gcongr)
  lin y := (N.lin y).trans (by gcongr)
  nH x := (N.nH x).trans (by gcongr)

/-- **The sizes of a pair of states**, in units of `e`. -/
structure Sz (y y' v v' m : E) (e d a r : ℝ) : Prop where
  e0 : 0 < e
  e1 : e ≤ 1
  d0 : 0 ≤ d
  a0 : 0 ≤ a
  hd : ‖y - y'‖ = e * d
  ha : ‖y' - m‖ = e * a
  r1 : 1 ≤ r
  ra : a ^ 2 ≤ r
  rv : ‖v‖ ^ 2 ≤ r
  rv' : ‖v'‖ ^ 2 ≤ r

/-- The sizes of any two states. -/
theorem sz (e0 : 0 < e) (e1 : e ≤ 1) (y y' v v' m : E) :
    Sz y y' v v' m e (‖y - y'‖ / e) (‖y' - m‖ / e) (1 + (‖y' - m‖ / e) ^ 2 + ‖v‖ ^ 2 + ‖v'‖ ^ 2) where
  e0 := e0
  e1 := e1
  d0 := by positivity
  a0 := by positivity
  hd := by field_simp
  ha := by field_simp
  r1 := by nlinarith [sq_nonneg (‖y' - m‖ / e), sq_nonneg ‖v‖, sq_nonneg ‖v'‖]
  ra := by nlinarith [sq_nonneg (‖y' - m‖ / e), sq_nonneg ‖v‖, sq_nonneg ‖v'‖]
  rv := by nlinarith [sq_nonneg (‖y' - m‖ / e), sq_nonneg ‖v‖, sq_nonneg ‖v'‖]
  rv' := by nlinarith [sq_nonneg (‖y' - m‖ / e), sq_nonneg ‖v‖, sq_nonneg ‖v'‖]

/-! ### Averages -/

theorem add_sq_le {η : ℝ} (η0 : 0 < η) (a b : E) : ‖a + b‖ ^ 2 ≤ (1 + η) * ‖a‖ ^ 2 + (1 + 1 / η) * ‖b‖ ^ 2 := by
  have h1 := norm_add_le a b
  have h2 : 2 * (‖a‖ * ‖b‖) ≤ η * ‖a‖ ^ 2 + 1 / η * ‖b‖ ^ 2 := by
    have k : η * ‖a‖ ^ 2 + 1 / η * ‖b‖ ^ 2 - 2 * (‖a‖ * ‖b‖) = (η * ‖a‖ - ‖b‖) ^ 2 / η := by field_simp; ring
    have : 0 ≤ (η * ‖a‖ - ‖b‖) ^ 2 / η := by positivity
    linarith
  nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]

theorem mean_add (p0 : ∀ b, 0 ≤ p b) {η : ℝ} (η0 : 0 < η) (x y : B → E) :
    ∑ b, p b * ‖x b + y b‖ ^ 2 ≤ (1 + η) * ∑ b, p b * ‖x b‖ ^ 2 + (1 + 1 / η) * ∑ b, p b * ‖y b‖ ^ 2 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have := mul_le_mul_of_nonneg_left (add_sq_le η0 (x b) (y b)) (p0 b)
  linarith

theorem mean_add3 (p0 : ∀ b, 0 ≤ p b) (x y z : B → E) :
    ∑ b, p b * ‖x b + y b + z b‖ ^ 2 ≤ 3 * (∑ b, p b * ‖x b‖ ^ 2 + ∑ b, p b * ‖y b‖ ^ 2 + ∑ b, p b * ‖z b‖ ^ 2) := by
  rw [mul_add, mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have k : ‖x b + y b + z b‖ ^ 2 ≤ 3 * (‖x b‖ ^ 2 + ‖y b‖ ^ 2 + ‖z b‖ ^ 2) := by
    have := norm_add₃_le (a := x b) (b := y b) (c := z b)
    nlinarith [norm_nonneg (x b + y b + z b), sq_nonneg (‖x b‖ - ‖y b‖), sq_nonneg (‖x b‖ - ‖z b‖), sq_nonneg (‖y b‖ - ‖z b‖),
      norm_nonneg (x b), norm_nonneg (y b), norm_nonneg (z b)]
  have := mul_le_mul_of_nonneg_left k (p0 b)
  linarith

/-- The mean over the batch of a square with a bound that does not depend on the batch. -/
theorem mean_const (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) {x : B → ℝ} {X : ℝ} (hx : ∀ b, x b ≤ X) : ∑ b, p b * x b ≤ X := by
  calc ∑ b, p b * x b ≤ ∑ b, p b * X := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hx b) (p0 b)
    _ = X := by rw [← sum_mul, p1, one_mul]

/-! ### The changes between the two chains -/

/-- The square of the distance from `q₀` in units of `e`. -/
theorem sum_sq {d a r : ℝ} (C1 : 1 ≤ C) (r1 : 1 ≤ r) (ha : a ^ 2 ≤ r) : (d + a + C) ^ 2 ≤ 2 * d ^ 2 + 8 * C ^ 2 * r := by
  have C2 : 1 ≤ C ^ 2 := one_le_pow₀ C1
  nlinarith [sq_nonneg (d - (a + C)), sq_nonneg (a - C), mul_le_mul_of_nonneg_right C2 (show 0 ≤ r by linarith), mul_le_mul_of_nonneg_left r1 (sq_nonneg C)]

/-- **A product of two unbounded factors.** The mean square `X` has the bound `(L q e (d + a + C)) ^ 2` and the bound `(L q) ^ 2`. The first is used for `q ≤ 1 / e` and
the second for larger `q`. -/
theorem split {κ L q d a r X : ℝ} (e1 : e ≤ 1) (e0 : 0 ≤ e) (C1 : 1 ≤ C) (r1 : 1 ≤ r) (ha : a ^ 2 ≤ r) (κ0 : 0 ≤ κ) (hq : q ^ 2 ≤ κ * r)
    (h1 : X ≤ (L * q * (e * (d + a + C))) ^ 2) (h2 : X ≤ (L * q) ^ 2) : X ≤ L ^ 2 * (2 + 8 * C ^ 2 * κ + κ ^ 2) * (d ^ 2 + e ^ 2 * r ^ 2) := by
  have r0 : 0 ≤ r := by linarith
  have L2 := sq_nonneg L
  have z1 : 0 ≤ d ^ 2 := sq_nonneg d
  have z2 : 0 ≤ e ^ 2 * r ^ 2 := by positivity
  rcases le_total (e ^ 2 * q ^ 2) 1 with k | k
  · have a1 := sum_sq C1 r1 ha (d := d)
    have a2 : q ^ 2 * e ^ 2 * (2 * d ^ 2) ≤ 2 * d ^ 2 := by
      have := mul_le_mul_of_nonneg_right k (show 0 ≤ 2 * d ^ 2 by positivity)
      linarith
    have a3 : q ^ 2 * e ^ 2 * (8 * C ^ 2 * r) ≤ 8 * C ^ 2 * κ * (e ^ 2 * r ^ 2) := by
      calc q ^ 2 * e ^ 2 * (8 * C ^ 2 * r) ≤ κ * r * e ^ 2 * (8 * C ^ 2 * r) := by gcongr
        _ = _ := by ring
    calc X ≤ L ^ 2 * (q ^ 2 * e ^ 2 * (d + a + C) ^ 2) := h1.trans (le_of_eq (by ring))
      _ ≤ L ^ 2 * (q ^ 2 * e ^ 2 * (2 * d ^ 2 + 8 * C ^ 2 * r)) := by gcongr
      _ ≤ L ^ 2 * ((2 + 8 * C ^ 2 * κ + κ ^ 2) * (d ^ 2 + e ^ 2 * r ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ L2
          have : 0 ≤ 8 * C ^ 2 * κ * d ^ 2 := by positivity
          nlinarith [mul_nonneg (sq_nonneg κ) z1, mul_nonneg (sq_nonneg κ) z2]
      _ = _ := by ring
  · have a1 : q ^ 2 ≤ κ ^ 2 * (e ^ 2 * r ^ 2) := by
      calc q ^ 2 ≤ q ^ 2 * (e ^ 2 * q ^ 2) := le_mul_of_one_le_right (sq_nonneg q) k
        _ = e ^ 2 * (q ^ 2) ^ 2 := by ring
        _ ≤ e ^ 2 * (κ * r) ^ 2 := by gcongr
        _ = _ := by ring
    calc X ≤ L ^ 2 * q ^ 2 := h2.trans (le_of_eq (by ring))
      _ ≤ L ^ 2 * ((2 + 8 * C ^ 2 * κ + κ ^ 2) * (d ^ 2 + e ^ 2 * r ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ L2
          have : 0 ≤ 8 * C ^ 2 * κ * (d ^ 2 + e ^ 2 * r ^ 2) := by positivity
          nlinarith [mul_nonneg (sq_nonneg κ) z1, mul_nonneg (sq_nonneg κ) z2]
      _ = _ := by ring

variable {y y' v v' : E} {d a r : ℝ}

/-- The distance of the midpoint from the point `q₀`. -/
theorem dist_q (N : Cmp p H s n K m q₀ h c σ e C α) (S : Sz y y' v v' m e d a r) : ‖y - q₀‖ ≤ e * (d + a + C) := by
  have e1 : y - q₀ = (y - y') + (y' - m) - (q₀ - m) := by abel
  have h1 := norm_sub_le ((y - y') + (y' - m)) (q₀ - m)
  have h2 := norm_add_le (y - y') (y' - m)
  have h3 := N.hq
  rw [S.hd, S.ha] at h2
  rw [e1]; linarith

/-- The change of the damping between the two chains, applied to the velocity of the reference chain. -/
theorem dK (N : Cmp p H s n K m q₀ h c σ e C α) (S : Sz y y' v v' m e d a r) :
    ∑ b, p b * ‖K b y v' - K b q₀ v'‖ ^ 2 ≤ 44 * C ^ 4 * (d ^ 2 + e ^ 2 * r ^ 2) := by
  have C1 := N.C1
  have e0 := S.e0
  have h1 : ∑ b, p b * ‖K b y v' - K b q₀ v'‖ ^ 2 ≤ (2 * C * ‖v'‖ * (e * (d + a + C))) ^ 2 := by
    refine (N.lipK y q₀ v').trans ?_
    have := dist_q N S
    have : C * ‖v'‖ * ‖y - q₀‖ ≤ 2 * C * ‖v'‖ * (e * (d + a + C)) := by
      calc C * ‖v'‖ * ‖y - q₀‖ ≤ C * ‖v'‖ * (e * (d + a + C)) := by gcongr
        _ ≤ 2 * (C * ‖v'‖ * (e * (d + a + C))) := by
            have := S.d0; have := S.a0
            linarith [show 0 ≤ C * ‖v'‖ * (e * (d + a + C)) by positivity]
        _ = _ := by ring
    gcongr
  have h2 : ∑ b, p b * ‖K b y v' - K b q₀ v'‖ ^ 2 ≤ (2 * C * ‖v'‖) ^ 2 := by
    refine mean_const N.p0 N.p1 fun b => ?_
    have k : ‖K b y v' - K b q₀ v'‖ ≤ 2 * C * ‖v'‖ := by
      have := norm_sub_le (K b y v') (K b q₀ v')
      have := K_le N b y v'
      have := K_le N b q₀ v'
      nlinarith [norm_nonneg v']
    gcongr
  have := split (κ := 1) S.e1 S.e0.le C1 S.r1 S.ra zero_le_one (by linarith [S.rv']) h1 h2
  refine this.trans ?_
  have : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ C1 (by norm_num)
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-- The change of the score between the two chains. -/
theorem ds (N : Cmp p H s n K m q₀ h c σ e C α) (S : Sz y y' v v' m e d a r) : ‖h • (s y + H (y' - m))‖ ≤ C * e * (d + e * a ^ 2) := by
  have h1 := N.lips y y'
  have h2 := N.lin y'
  rw [S.hd] at h1
  rw [S.ha] at h2
  rw [norm_smul, norm_eq_abs, abs_of_pos N.h0]
  have e1 : s y + H (y' - m) = (s y - s y') + (s y' + H (y' - m)) := by abel
  have h3 := mul_le_mul_of_nonneg_left (norm_add_le (s y - s y') (s y' + H (y' - m))) N.h0.le
  rw [← e1] at h3
  nlinarith

/-- The change of the error of the batch between the two chains. -/
theorem dn (N : Cmp p H s n K m q₀ h c σ e C α) (S : Sz y y' v v' m e d a r) :
    ∑ b, p b * ‖h • (n b y - n b q₀)‖ ^ 2 ≤ 8 * C ^ 4 * (d ^ 2 + e ^ 2 * r ^ 2) := by
  have C1 := N.C1
  have e0 := S.e0
  have C2 : 1 ≤ C ^ 2 := one_le_pow₀ C1
  have d0 := S.d0
  have a0 := S.a0
  have k : ∀ b, ‖h • (n b y - n b q₀)‖ = h * ‖n b y - n b q₀‖ := fun b => by rw [norm_smul, norm_eq_abs, abs_of_pos N.h0]
  simp only [k]
  have a1 := sum_sq C1 S.r1 S.ra (d := d)
  have e2 : e ^ 2 ≤ 1 := pow_le_one₀ e0.le S.e1
  have rr : r ≤ r ^ 2 := by nlinarith [S.r1]
  calc ∑ b, p b * (h * ‖n b y - n b q₀‖) ^ 2 ≤ (C * ‖y - q₀‖) ^ 2 := N.lipn y q₀
    _ ≤ (C * (e * (d + a + C))) ^ 2 := by have := dist_q N S; gcongr
    _ = C ^ 2 * (e ^ 2 * (d + a + C) ^ 2) := by ring
    _ ≤ C ^ 2 * (e ^ 2 * (2 * d ^ 2 + 8 * C ^ 2 * r)) := by gcongr
    _ = 2 * C ^ 2 * (e ^ 2 * d ^ 2) + 8 * C ^ 4 * (e ^ 2 * r) := by ring
    _ ≤ 8 * C ^ 4 * (1 * d ^ 2) + 8 * C ^ 4 * (e ^ 2 * r ^ 2) := by
        have : 2 * C ^ 2 ≤ 8 * C ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left C2 (sq_nonneg C)]
        gcongr
    _ = _ := by ring

/-- **The difference of the velocities after the kick.** -/
theorem kick_diff (N : Cmp p H s n K m q₀ h c σ e C α) (hα : 1 ≤ C * α) (S : Sz y y' v v' m e d a r) :
    ∑ b, p b * ‖vk s n K h b y v - vk (fun y => -H (y - m)) (fun b _ => n b q₀) (fun b _ => K b q₀) h b y' v'‖ ^ 2 ≤
      (1 - α / 2) * ‖v - v'‖ ^ 2 + 500 * C ^ 5 * (d ^ 2 + e ^ 2 * r ^ 2) := by
  have C1 := N.C1
  have α0 := N.α0
  have e0 := S.e0
  have ex : ∀ b, vk s n K h b y v - vk (fun y => -H (y - m)) (fun b _ => n b q₀) (fun b _ => K b q₀) h b y' v' =
      K b y (v - v') + ((K b y v' - K b q₀ v') + h • (s y + H (y' - m)) + h • (n b y - n b q₀)) := fun b => by
    simp only [vk, map_sub]; module
  simp only [ex]
  obtain ⟨X, hX⟩ : ∃ X, X = d ^ 2 + e ^ 2 * r ^ 2 := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have m1 := K_sq N y (v - v')
  have m2 : ∑ b, p b * ‖(K b y v' - K b q₀ v') + h • (s y + H (y' - m)) + h • (n b y - n b q₀)‖ ^ 2 ≤ 166 * C ^ 4 * X := by
    refine (mean_add3 N.p0 _ _ _).trans ?_
    have k1 := dK N S
    have k2 := dn N S
    have k3 : ∑ b, p b * ‖h • (s y + H (y' - m))‖ ^ 2 ≤ 2 * C ^ 4 * X := by
      refine mean_const N.p0 N.p1 fun b => ?_
      have e2 : e ^ 2 ≤ 1 := pow_le_one₀ e0.le S.e1
      have e4 : e ^ 4 ≤ e ^ 2 := pow_le_pow_of_le_one e0.le S.e1 (by norm_num)
      have := S.d0
      calc ‖h • (s y + H (y' - m))‖ ^ 2 ≤ (C * e * (d + e * a ^ 2)) ^ 2 := by have := ds N S; gcongr
        _ ≤ 2 * C ^ 2 * (e ^ 2 * d ^ 2 + e ^ 4 * (a ^ 2) ^ 2) := by
            have := mul_nonneg (show 0 ≤ C ^ 2 * e ^ 2 by positivity) (sq_nonneg (d - e * a ^ 2))
            nlinarith
        _ ≤ 2 * C ^ 4 * (1 * d ^ 2 + e ^ 2 * r ^ 2) := by
            have : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ C1 (by norm_num)
            have := S.ra
            gcongr
        _ = _ := by rw [hX, one_mul]
    rw [← hX] at k1 k2
    have : 0 ≤ C ^ 4 * X := by positivity
    linarith
  have η0 : 0 < α / 2 := by linarith
  refine (mean_add N.p0 η0 _ _).trans ?_
  have f1 : 1 + 1 / (α / 2) ≤ 3 * C := by
    have : 1 / (α / 2) ≤ 2 * C := by rw [div_le_iff₀ η0]; nlinarith
    linarith
  have k1 := mul_le_mul_of_nonneg_left m1 (show 0 ≤ 1 + α / 2 by linarith)
  have k2 := mul_le_mul f1 m2 (sum_nonneg fun b _ => mul_nonneg (N.p0 b) (sq_nonneg _)) (by positivity)
  have k3 : (1 + α / 2) * ((1 - α) * ‖v - v'‖ ^ 2) ≤ (1 - α / 2) * ‖v - v'‖ ^ 2 := by nlinarith [mul_nonneg (sq_nonneg α) (sq_nonneg ‖v - v'‖)]
  have k4 : 3 * C * (166 * C ^ 4 * X) ≤ 500 * C ^ 5 * X := by
    have : 0 ≤ C ^ 5 * X := by positivity
    nlinarith
  rw [← hX]; linarith

end RTS.BigPairVel
