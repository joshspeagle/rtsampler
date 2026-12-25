import RTS.LargeData.LongRuns.LongRunPowers

/-!
# One step of the corrected position near the mode (paper: `prop:long-runs`)

The corrected position `P` moves in one step by four terms: by the mean kick, by a term with mean zero that depends on the batch, by a linear function of the refresh
vector, and by a rest of the order `e ^ 3`. If the midpoint is close to the mode, the mean kick pulls the position back.

* `Low`: the lower bounds of the matrix `H` and of the step;
* `En`: the energy `h ⟪H P, P⟫` of a position `P`;
* `Yi_low`: the matrix `Y(y)` is at least `α` in the direction of every vector;
* `pull`: the mean kick decreases the energy by the factor `1 - (b₀ α l / 4) e ^ 2`;
* `split`: the four terms and their sizes.

`BigLongDrift` uses this module.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigLongPos

open BigDefs BigCorr RateEnergy
open RatePair (vk)
open ChainStep (mid)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*} [Fintype B]

/-- **What the drift uses** in addition to the comparison. The matrix `H` is symmetric, the kick `h H x` is at least `l ‖x‖` in the direction of `x`, and the step is at least
`b₀ e ^ 2`. -/
structure Low (H : E →L[ℝ] E) (h e b₀ l : ℝ) : Prop where
  b0 : 0 < b₀
  l0 : 0 < l
  hb : b₀ * e ^ 2 ≤ h
  symm : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫
  low : ∀ x, l * ‖x‖ ^ 2 ≤ h * ⟪H x, x⟫

/-- The energy `h ⟪H P, P⟫` of a position `P`. -/
noncomputable def En (H : E →L[ℝ] E) (h : ℝ) (P : E) : ℝ := h * ⟪H P, P⟫

variable {p : B → ℝ} {H : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m q₀ : E} {h c σ e C α b₀ l : ℝ}

theorem En_eq (P : E) : En H h P = ⟪h • H P, P⟫ := (real_inner_smul_left _ _ _).symm

theorem kick (D : Cmp p H s n K m q₀ h c σ e C α) (x : E) : ‖h • H x‖ ≤ C * ‖x‖ := by
  rw [norm_smul, norm_eq_abs, abs_of_pos D.h0]; exact D.nH x

theorem En_nonneg (L : Low H h e b₀ l) (P : E) : 0 ≤ En H h P := le_trans (by have := L.l0; positivity) (L.low P)

theorem En_top (D : Cmp p H s n K m q₀ h c σ e C α) (P : E) : En H h P ≤ C * ‖P‖ ^ 2 := by
  rw [En_eq]
  calc _ ≤ ‖h • H P‖ * ‖P‖ := real_inner_le_norm _ _
    _ ≤ (C * ‖P‖) * ‖P‖ := by have := kick D P; gcongr
    _ = _ := by ring

/-- The kick is at least as large as the energy says. -/
theorem kick_low (L : Low H h e b₀ l) (P : E) : l * ‖P‖ ≤ ‖h • H P‖ ∧ l * En H h P ≤ ‖h • H P‖ ^ 2 := by
  have l0 := L.l0
  have a := L.low P
  have b : h * ⟪H P, P⟫ ≤ ‖h • H P‖ * ‖P‖ := by rw [← real_inner_smul_left]; exact real_inner_le_norm _ _
  have k : l * ‖P‖ ≤ ‖h • H P‖ := by
    rcases (norm_nonneg P).eq_or_lt with z | z
    · rw [← z, mul_zero]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right (by linarith : l * ‖P‖ * ‖P‖ ≤ ‖h • H P‖ * ‖P‖) z
  refine ⟨k, ?_⟩
  calc l * En H h P ≤ l * (‖h • H P‖ * ‖P‖) := by unfold En; gcongr
    _ = ‖h • H P‖ * (l * ‖P‖) := by ring
    _ ≤ ‖h • H P‖ * ‖h • H P‖ := by gcongr
    _ = _ := by ring

theorem kick_top (D : Cmp p H s n K m q₀ h c σ e C α) (L : Low H h e b₀ l) (P : E) : ‖h • H P‖ ^ 2 ≤ C ^ 2 / l * En H h P := by
  have l0 := L.l0
  have C1 := D.C1
  calc ‖h • H P‖ ^ 2 ≤ (C * ‖P‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (kick D P) 2
    _ = C ^ 2 / l * (l * ‖P‖ ^ 2) := by field_simp
    _ ≤ _ := by have := L.low P; unfold En; gcongr

theorem En_add (L : Low H h e b₀ l) (P d : E) : En H h (P + d) = En H h P + 2 * ⟪h • H P, d⟫ + En H h d := by
  have k : ⟪H d, P⟫ = ⟪H P, d⟫ := by rw [L.symm, real_inner_comm]
  unfold En
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, k, real_inner_smul_left]; ring

/-! ### The matrix `Y(y)` from below -/

/-- The matrix `1 - c A(y)` does not increase the norm. -/
theorem co_le (D : Cmp p H s n K m q₀ h c σ e C α) (y w : E) : ‖w - c • Am p K y w‖ ≤ ‖w‖ := by
  have c0 := D.c0
  have c1 := D.c1
  have one : ∀ b, ‖w - K b y w‖ ≤ ‖w‖ := fun b => by
    have f := D.firm b y w
    have k : ‖w - K b y w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
      linarith [sq_nonneg ‖K b y w‖]
    exact (abs_le_of_sq_le_sq' k (norm_nonneg _)).2
  have k : w - c • Am p K y w = ∑ b, p b • ((1 - c) • w + c • (w - K b y w)) := by
    have : ∀ b, p b • ((1 - c) • w + c • (w - K b y w)) = p b • w - c • (p b • K b y w) := fun b => by module
    simp only [this, sum_sub_distrib]
    rw [← sum_smul, D.p1, one_smul, ← smul_sum, ← Am_apply]
  rw [k]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ b, p b * ‖w‖ := sum_le_sum fun b _ => by
        rw [norm_smul, norm_eq_abs, abs_of_nonneg (D.p0 b)]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (D.p0 b)
        rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - c), abs_of_nonneg (by linarith : 0 ≤ c)]
        have := mul_le_mul_of_nonneg_left (one b) (by linarith : 0 ≤ c)
        linarith
    _ = _ := by rw [← sum_mul, D.p1, one_mul]

/-- **The matrix `Y(y)` is at least `α`** in the direction of every vector. -/
theorem Yi_low [FiniteDimensional ℝ E] (D : Cmp p H s n K m q₀ h c σ e C α) (y u : E) : α * ‖u‖ ^ 2 ≤ ⟪u, Yi p K c y u⟫ := by
  obtain ⟨w, hw⟩ : ∃ w, w = Yi p K c y u := ⟨_, rfl⟩
  have r := Yi_right D y u
  have a := low D y w
  have k := co_le D y w
  rw [← hw] at r ⊢
  rw [r] at a k
  have := D.α0
  calc α * ‖u‖ ^ 2 ≤ α * ‖w‖ ^ 2 := by gcongr
    _ ≤ _ := a

theorem gs_low (D : Cmp p H s n K m q₀ h c σ e C α) (L : Low H h e b₀ l) : 3 / 4 * b₀ * e ≤ gs h c e := by
  have e0 := D.e0
  have hb := L.hb
  have b0 := L.b0
  have x0 : 0 ≤ b₀ * e ^ 2 := by positivity
  rw [gs, le_div_iff₀ (by positivity)]
  nlinarith [D.c0, D.h0]

/-! ### The mean kick -/

/-- **The mean kick decreases the energy of the corrected position**, if the midpoint is in the ball of radius `ρ` around the mode. -/
theorem pull [FiniteDimensional ℝ E] (D : Cmp p H s n K m q₀ h c σ e C α) (L : Low H h e b₀ l) {ρ : ℝ} (ρ1 : ρ ≤ 1) (small : 4 * C ^ 2 * ρ ≤ b₀ * α ^ 2 * l) {z : E × E}
    (hz : ‖mid h z - m‖ ≤ ρ) : ⟪h • H (P1 p K m h c e z), gs h c e • Yi p K c (mid h z) (h • s (mid h z))⟫ ≤
      -(b₀ * α * l / 4) * e ^ 2 * En H h (P1 p K m h c e z) + 4 * C ^ 6 / (b₀ * α ^ 5) * e ^ 4 * ‖z.2‖ ^ 2 := by
  have e0 := D.e0
  have a0 := D.α0
  have C1 := D.C1
  have b0 := L.b0
  have l0 := L.l0
  have h0 := D.h0
  obtain ⟨g0, g1⟩ := gs_le D
  have g2 := gs_low D L
  have ρ0 : 0 ≤ ρ := (norm_nonneg _).trans hz
  obtain ⟨y, hy⟩ : ∃ y, y = mid h z := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = P1 p K m h c e z := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = gs h c e := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = gs h c e • Psi p K c y z.2 := ⟨_, rfl⟩
  have nq : ‖q‖ ≤ C / α * e * ‖z.2‖ := by rw [hq]; exact corr_le D y z.2
  have ym : y - m = e • (P - q) := by
    rw [hP, hq, P1, ← hy, add_sub_cancel_right, smul_smul, mul_inv_cancel₀ e0.ne', one_smul]
  obtain ⟨u, hu⟩ : ∃ u, u = h • H P := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = h • (s y + H (y - m)) := ⟨_, rfl⟩
  have ks : h • s y = r - e • u + e • (h • H q) := by
    have : H (y - m) = e • H P - e • H q := by rw [ym, map_smul, map_sub, smul_sub]
    rw [hr, hu, this]; module
  obtain ⟨u1, u2⟩ := kick_low L P
  rw [← hu] at u1 u2
  obtain ⟨U, hU⟩ : ∃ U, U = ‖u‖ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ‖z.2‖ := ⟨_, rfl⟩
  have U0 : 0 ≤ U := hU ▸ norm_nonneg _
  have V0 : 0 ≤ V := hV ▸ norm_nonneg _
  rw [← hV] at nq
  rw [← hU] at u1 u2
  have nP : ‖P‖ ≤ U / l := by rw [le_div_iff₀ l0]; linarith
  have ny : ‖y - m‖ ≤ e * (U / l + C / α * e * V) := by
    rw [ym, norm_smul, norm_eq_abs, abs_of_pos e0]
    have := norm_sub_le P q
    gcongr; linarith
  have nr : ‖r‖ ≤ C * ρ * (e * (U / l + C / α * e * V)) := by
    rw [hr, norm_smul, norm_eq_abs, abs_of_pos h0]
    calc _ ≤ C * ‖y - m‖ ^ 2 := D.lin y
      _ = C * ‖y - m‖ * ‖y - m‖ := by ring
      _ ≤ C * ρ * (e * (U / l + C / α * e * V)) := by rw [← hy] at hz; gcongr
  -- the three terms
  have t1 := Yi_low D y u
  rw [← hU] at t1
  have t2 : ⟪u, Yi p K c y (h • H q)⟫ ≤ C ^ 2 / α ^ 2 * e * (U * V) := by
    calc _ ≤ ‖u‖ * ‖Yi p K c y (h • H q)‖ := real_inner_le_norm _ _
      _ ≤ U * (C * (C / α * e * V) / α) := by
          rw [← hU]
          refine mul_le_mul_of_nonneg_left ((Yi_le D y _).trans (div_le_div_of_nonneg_right ((kick D q).trans ?_) a0.le)) U0
          gcongr
      _ = _ := by field_simp
  have t3 : ⟪u, Yi p K c y r⟫ ≤ C * ρ / (α * l) * e * U ^ 2 + C ^ 2 / α ^ 2 * ρ * e ^ 2 * (U * V) := by
    calc _ ≤ ‖u‖ * ‖Yi p K c y r‖ := real_inner_le_norm _ _
      _ ≤ U * (C * ρ * (e * (U / l + C / α * e * V)) / α) := by
          rw [← hU]
          exact mul_le_mul_of_nonneg_left ((Yi_le D y _).trans (div_le_div_of_nonneg_right nr a0.le)) U0
      _ = _ := by field_simp
  have UV : 0 ≤ U * V := mul_nonneg U0 V0
  rw [← hy, ← hP, ← hu, ← hg, ks, map_add, map_sub, map_smul, map_smul, real_inner_smul_right, inner_add_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, ← hV]
  rw [← hg] at g0 g1 g2
  -- the first term
  have s1 : g * (e * (α * U ^ 2)) ≥ 3 / 4 * b₀ * α * e ^ 2 * U ^ 2 := by
    calc g * (e * (α * U ^ 2)) ≥ (3 / 4 * b₀ * e) * (e * (α * U ^ 2)) := by gcongr
      _ = _ := by ring
  have s2 : g * (C * ρ / (α * l) * e * U ^ 2) ≤ b₀ * α / 4 * e ^ 2 * U ^ 2 := by
    have k : C * (C * ρ / (α * l)) ≤ b₀ * α / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      calc C * (C * ρ) = 4 * C ^ 2 * ρ / 4 := by ring
        _ ≤ b₀ * α ^ 2 * l / 4 := by linarith
        _ = _ := by ring
    calc _ ≤ (C * e) * (C * ρ / (α * l) * e * U ^ 2) := by gcongr
      _ = (C * (C * ρ / (α * l))) * (e ^ 2 * U ^ 2) := by ring
      _ ≤ b₀ * α / 4 * (e ^ 2 * U ^ 2) := by gcongr
      _ = _ := by ring
  have s3 : g * (C ^ 2 / α ^ 2 * ρ * e ^ 2 * (U * V)) + g * (e * (C ^ 2 / α ^ 2 * e * (U * V))) ≤ 2 * C ^ 3 / α ^ 2 * e ^ 3 * (U * V) := by
    calc _ ≤ (C * e) * (C ^ 2 / α ^ 2 * 1 * e ^ 2 * (U * V)) + (C * e) * (e * (C ^ 2 / α ^ 2 * e * (U * V))) := by gcongr
      _ = _ := by ring
  have s4 : 2 * C ^ 3 / α ^ 2 * e ^ 3 * (U * V) ≤ b₀ * α / 4 * e ^ 2 * U ^ 2 + 4 * C ^ 6 / (b₀ * α ^ 5) * e ^ 4 * V ^ 2 := by
    have k : b₀ * α / 4 * e ^ 2 * U ^ 2 + 4 * C ^ 6 / (b₀ * α ^ 5) * e ^ 4 * V ^ 2 - 2 * C ^ 3 / α ^ 2 * e ^ 3 * (U * V) =
        e ^ 2 / (b₀ * α) * (b₀ * α / 2 * U - 2 * C ^ 3 / α ^ 2 * e * V) ^ 2 := by field_simp; ring
    have : 0 ≤ e ^ 2 / (b₀ * α) * (b₀ * α / 2 * U - 2 * C ^ 3 / α ^ 2 * e * V) ^ 2 := by positivity
    linarith
  have s5 : b₀ * α * l / 4 * e ^ 2 * En H h P ≤ b₀ * α / 4 * e ^ 2 * U ^ 2 := by
    calc _ = b₀ * α / 4 * e ^ 2 * (l * En H h P) := by ring
      _ ≤ _ := by gcongr
  have i1 := mul_le_mul_of_nonneg_left t1 (mul_nonneg g0.le e0.le)
  have i2 := mul_le_mul_of_nonneg_left t2 (mul_nonneg g0.le e0.le)
  have i3 := mul_le_mul_of_nonneg_left t3 g0.le
  linarith

/-! ### The other terms -/

/-- **The move of the corrected position**: the mean kick, a term `X b` of the batch with mean zero, a linear function of the refresh vector, and a rest `R` of the order
`e ^ 3`. -/
theorem split [FiniteDimensional ℝ E] (D : Cmp p H s n K m q₀ h c σ e C α) (z : E × E) : ∃ (X : B → E) (A : E →L[ℝ] E) (R : B → E → E),
    (∀ b ζ, P1 p K m h c e (F1 s n K h c σ z (b, ζ)) = P1 p K m h c e z + (gs h c e • Yi p K c (mid h z) (h • s (mid h z)) + X b + A ζ + R b ζ)) ∧
    ∑ b, p b • X b = 0 ∧ (∀ b, ‖X b‖ ≤ 2 * C ^ 2 / α * e * (1 + ‖z.2‖)) ∧ (∀ ζ, ‖A ζ‖ ≤ 2 * C ^ 2 / α * e * ‖ζ‖) ∧
    ∀ b ζ, ‖R b ζ‖ ≤ 4 * C ^ 5 / α ^ 2 * e ^ 3 * (1 + ‖z.2‖ + ‖ζ‖) ^ 2 := by
  have a0 := D.α0
  have a1 := D.α1
  have e0 := D.e0
  have C1 := D.C1
  have h0 := D.h0
  have c0 := D.c0
  have c1 := D.c1
  have s0 := D.σ0
  have s1 := (σ_le D).1
  obtain ⟨g0, g1⟩ := gs_le D
  have Ca : C ≤ C / α := by rw [le_div_iff₀ a0]; exact mul_le_of_le_one_right (by linarith) a1
  have Cκ : 2 * (C / α) ≤ 2 * C ^ 2 / α := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith) a0.le
  obtain ⟨y, hy⟩ : ∃ y, y = mid h z := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = z.2 := ⟨_, rfl⟩
  rw [← hy, ← hv]
  refine ⟨fun b => gs h c e • Yi p K c y ((K b y v - Am p K y v) + h • n b y), gs h c e • σ • Psi p K c y + (h * σ / (2 * e)) • ContinuousLinearMap.id ℝ E,
    fun b ζ => gs h c e • (c • (Psi p K c (mid h (F1 s n K h c σ z (b, ζ))) (vk s n K h b y v) - Psi p K c y (vk s n K h b y v)) +
      σ • (Psi p K c (mid h (F1 s n K h c σ z (b, ζ))) ζ - Psi p K c y ζ)), fun b ζ => ?_, ?_, fun b => ?_, fun ζ => ?_, fun b ζ => ?_⟩
  · have eL : (gs h c e • σ • Psi p K c y + (h * σ / (2 * e)) • ContinuousLinearMap.id ℝ E) ζ = gs h c e • (σ • Psi p K c y ζ) + (h * σ / (2 * e)) • ζ := rfl
    rw [P1_step D, ← hy, ← hv, eL]
    simp only [map_add, smul_add, smul_sub]
    abel
  · have k1 : ∑ b, p b • (gs h c e • Yi p K c y ((K b y v - Am p K y v) + h • n b y)) =
        gs h c e • Yi p K c y (∑ b, p b • ((K b y v - Am p K y v) + h • n b y)) := by
      rw [_root_.map_sum, smul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [map_smul, smul_comm]
    have k2 : ∑ b, p b • ((K b y v - Am p K y v) + h • n b y) = 0 := by
      simp only [smul_add, smul_sub, sum_add_distrib, sum_sub_distrib, smul_comm (p _) h]
      rw [← Am_apply, ← sum_smul, D.p1, one_smul, sub_self, ← smul_sum, D.mean, smul_zero, add_zero]
    rw [k1, k2, map_zero, smul_zero]
  · have k1 : ‖(K b y v - Am p K y v) + h • n b y‖ ≤ 2 * C * (1 + ‖v‖) := by
      have j1 := norm_add_le (K b y v - Am p K y v) (h • n b y)
      have j2 := norm_sub_le (K b y v) (Am p K y v)
      have j3 : ‖h • n b y‖ ≤ C := by rw [norm_smul, norm_eq_abs, abs_of_pos h0]; exact D.bdn b y
      have j4 := K_le D b y v
      have j5 := Am_le D y v
      nlinarith [norm_nonneg v]
    rw [norm_smul, norm_eq_abs, abs_of_pos g0]
    calc _ ≤ (C * e) * (2 * C * (1 + ‖v‖) / α) := mul_le_mul g1 ((Yi_le D y _).trans (div_le_div_of_nonneg_right k1 a0.le)) (norm_nonneg _) (g0.le.trans g1)
      _ = _ := by ring
  · have eL : (gs h c e • σ • Psi p K c y + (h * σ / (2 * e)) • ContinuousLinearMap.id ℝ E) ζ = gs h c e • Psi p K c y (σ • ζ) + (h * σ / (2 * e)) • ζ := by
      rw [map_smul]; rfl
    have k1 := corr_le D y (σ • ζ)
    have k2 : ‖σ • ζ‖ ≤ ‖ζ‖ := by rw [norm_smul, norm_eq_abs, abs_of_nonneg s0]; exact mul_le_of_le_one_left (norm_nonneg _) s1
    have k3 : ‖(h * σ / (2 * e)) • ζ‖ ≤ C / α * e * ‖ζ‖ := by
      rw [norm_smul, norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [div_le_iff₀ (by positivity)]
      calc h * σ ≤ h * 1 := by gcongr
        _ ≤ C * e ^ 2 := by linarith [D.hh]
        _ ≤ C / α * e ^ 2 := by gcongr
        _ ≤ _ := by
          have : 0 ≤ C / α * e ^ 2 := by positivity
          linarith
    rw [eL]
    refine (norm_add_le _ _).trans ?_
    calc _ ≤ C / α * e * ‖ζ‖ + C / α * e * ‖ζ‖ := by
          refine add_le_add (k1.trans ?_) k3
          gcongr
      _ = 2 * (C / α) * e * ‖ζ‖ := by ring
      _ ≤ _ := by gcongr
  · obtain ⟨w, hw⟩ : ∃ w, w = vk s n K h b y v := ⟨_, rfl⟩
    obtain ⟨y', hy'⟩ : ∃ y', y' = mid h (F1 s n K h c σ z (b, ζ)) := ⟨_, rfl⟩
    have nw : ‖w‖ ≤ ‖v‖ + 2 * C := by
      have k : w = K b y v + h • (s y + n b y) := by rw [hw]; unfold vk; abel
      have k' : ‖h • (s y + n b y)‖ ≤ 2 * C := by
        rw [norm_smul, norm_eq_abs, abs_of_pos h0]
        have := mul_le_mul_of_nonneg_left (norm_add_le (s y) (n b y)) h0.le
        linarith [D.bds y, D.bdn b y]
      rw [k]; exact (norm_add_le _ _).trans (add_le_add (K_le D b y v) k')
    have dy : y' - y = (h * (1 + c) / 2) • w + (h / 2 * σ) • ζ := by
      have m1 : mid h (F1 s n K h c σ z (b, ζ)) = mid h z + ((h * (1 + c) / 2) • vk s n K h b (mid h z) z.2 + (h / 2 * σ) • ζ) := Fs_mid s n K h c σ z b ζ
      rw [hy', m1, hw, hy, hv, add_sub_cancel_left]
    obtain ⟨T, hT⟩ : ∃ T, T = ‖w‖ + ‖ζ‖ := ⟨_, rfl⟩
    have T0 : 0 ≤ T := by rw [hT]; positivity
    have T1 : T ≤ 2 * C * (1 + ‖v‖ + ‖ζ‖) := by rw [hT]; nlinarith [norm_nonneg v, norm_nonneg ζ]
    have nd : ‖y' - y‖ ≤ C * e ^ 2 * T := by
      rw [dy]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), hT]
      have k1 : h * (1 + c) / 2 ≤ C * e ^ 2 := by nlinarith [D.hh]
      have k2 : h / 2 * σ ≤ C * e ^ 2 := by nlinarith [D.hh]
      calc _ ≤ C * e ^ 2 * ‖w‖ + C * e ^ 2 * ‖ζ‖ := by gcongr
        _ = _ := by ring
    have r1 := Psi_lip D y' y w
    have r2 := Psi_lip D y' y ζ
    beta_reduce
    rw [← hw, ← hy', norm_smul, norm_eq_abs, abs_of_pos g0]
    have k : ‖c • (Psi p K c y' w - Psi p K c y w) + σ • (Psi p K c y' ζ - Psi p K c y ζ)‖ ≤ C / α ^ 2 * T * ‖y' - y‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ c), abs_of_nonneg s0]
      calc _ ≤ 1 * (C / α ^ 2 * ‖w‖ * ‖y' - y‖) + 1 * (C / α ^ 2 * ‖ζ‖ * ‖y' - y‖) := by gcongr
        _ = _ := by rw [hT]; ring
    calc _ ≤ (C * e) * (C / α ^ 2 * T * (C * e ^ 2 * T)) := by
          refine mul_le_mul g1 (k.trans ?_) (norm_nonneg _) (g0.le.trans g1)
          gcongr
      _ = C ^ 3 / α ^ 2 * e ^ 3 * T ^ 2 := by ring
      _ ≤ C ^ 3 / α ^ 2 * e ^ 3 * (2 * C * (1 + ‖v‖ + ‖ζ‖)) ^ 2 := by gcongr
      _ = _ := by ring

end RTS.BigLongPos
