import Mathlib

/-!
# Covariance of the damped mini-batch step with a random damping (paper: `thm:noise-limit`)

A step is a half drift, the kick `v ↦ K_b v + h g`, a half drift and a partial refresh, on a Gaussian target of precision `H`.
The damping `K_b` is any symmetric matrix computed from the batch. `T` is the step acting on linear functions of the state, and
`Gs` the second moment of the comparison chain. `below` and `above` compare the two, and `two_steps` gives the contraction.
-/

open Real Finset
open scoped RealInnerProductSpace

namespace RTS.DampCov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy-Schwarz for a positive quadratic form. -/
theorem cs {Q : E →L[ℝ] E} {q : ℝ} (sy : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) (h0 : ∀ x, 0 ≤ ⟪Q x, x⟫) (hq : ∀ x, ⟪Q x, x⟫ ≤ q * ‖x‖ ^ 2)
    (q0 : 0 < q) (x : E) : ‖Q x‖ ^ 2 ≤ q * ⟪Q x, x⟫ := by
  have a := h0 (x - q⁻¹ • Q x)
  have b := hq (Q x)
  have e : ⟪Q (x - q⁻¹ • Q x), x - q⁻¹ • Q x⟫ = ⟪Q x, x⟫ - 2 * q⁻¹ * ‖Q x‖ ^ 2 + q⁻¹ ^ 2 * ⟪Q (Q x), Q x⟫ := by
    rw [map_sub, _root_.map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right, sy (Q x) x, real_inner_self_eq_norm_sq]
    simp; ring
  rw [e] at a
  have c : q⁻¹ ^ 2 * ⟪Q (Q x), Q x⟫ ≤ q⁻¹ * ‖Q x‖ ^ 2 := by
    calc _ ≤ q⁻¹ ^ 2 * (q * ‖Q x‖ ^ 2) := by gcongr
      _ = _ := by field_simp
  have d : q⁻¹ * ‖Q x‖ ^ 2 ≤ ⟪Q x, x⟫ := by linarith
  rwa [inv_mul_le_iff₀ q0] at d

variable {B : Type*} [Fintype B]

/-- The data of a step. `p` are the batch probabilities, `A` the mean damping, `J = H⁻¹` and `V = (1 - Q/4)⁻¹` with
`Q = 2 (1 - A) + h² H`. -/
structure Step (p : B → ℝ) (K : B → E →L[ℝ] E) (A H J V : E →L[ℝ] E) (h c s q : ℝ) : Prop where
  p0 : ∀ b, 0 ≤ p b
  p1 : ∑ b, p b = 1
  mean : ∀ e, ∑ b, p b • K b e = A e
  sK : ∀ b x y, ⟪K b x, y⟫ = ⟪x, K b y⟫
  sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫
  HJ : ∀ x, H (J x) = x
  JH : ∀ x, J (H x) = x
  posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫
  h0 : 0 < h
  cs1 : c ^ 2 + s ^ 2 = 1
  q4 : q < 4
  q0 : 0 < q
  Q0 : ∀ x, 0 ≤ 2 * ⟪x - A x, x⟫ + h ^ 2 * ⟪H x, x⟫
  Qq : ∀ x, 2 * ⟪x - A x, x⟫ + h ^ 2 * ⟪H x, x⟫ ≤ q * ‖x‖ ^ 2
  hV : ∀ x, V x - (1 / 4 : ℝ) • ((2 : ℝ) • (V x - A (V x)) + h ^ 2 • H (V x)) = x
  hV' : ∀ x, V (x - (1 / 4 : ℝ) • ((2 : ℝ) • (x - A x) + h ^ 2 • H x)) = x

variable {p : B → ℝ} {K : B → E →L[ℝ] E} {A H J V : E →L[ℝ] E} {h c s q : ℝ}

namespace Step

theorem sA (S : Step p K A H J V h c s q) (x y : E) : ⟪A x, y⟫ = ⟪x, A y⟫ := by
  rw [← S.mean, ← S.mean, sum_inner, inner_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [inner_smul_left, inner_smul_right, S.sK]; simp

theorem sJ (S : Step p K A H J V h c s q) (x y : E) : ⟪J x, y⟫ = ⟪x, J y⟫ := by
  conv_lhs => rw [← S.HJ y]
  rw [← S.sH, S.HJ]

theorem sV (S : Step p K A H J V h c s q) (x y : E) : ⟪V x, y⟫ = ⟪x, V y⟫ := by
  conv_lhs => rw [← S.hV y]
  conv_rhs => rw [← S.hV x]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, S.sA, S.sH]
  simp

end Step

/-- `Q = 2 (1 - A) + h² H`. -/
noncomputable def QQ (A H : E →L[ℝ] E) (h : ℝ) : E →L[ℝ] E := (2 : ℝ) • (ContinuousLinearMap.id ℝ E - A) + h ^ 2 • H

theorem QQ_apply (x : E) : QQ A H h x = (2 : ℝ) • (x - A x) + h ^ 2 • H x := rfl

theorem QQ_inner (x : E) : ⟪QQ A H h x, x⟫ = 2 * ⟪x - A x, x⟫ + h ^ 2 * ⟪H x, x⟫ := by
  rw [QQ_apply, inner_add_left, inner_smul_left, inner_smul_left]; simp

namespace Step

theorem Q_cs (S : Step p K A H J V h c s q) (x : E) : ‖QQ A H h x‖ ^ 2 ≤ q * ⟪QQ A H h x, x⟫ := by
  refine cs (fun x y => ?_) (fun x => by rw [QQ_inner]; exact S.Q0 x) (fun x => by rw [QQ_inner]; exact S.Qq x) S.q0 x
  simp only [QQ_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, S.sA, S.sH]
  simp

/-- `V ≥ 1`. -/
theorem V_ge (S : Step p K A H J V h c s q) (x : E) : ‖x‖ ^ 2 ≤ ⟪x, V x⟫ := by
  have a := S.hV x
  rw [← QQ_apply] at a
  obtain ⟨y, hy⟩ : ∃ y, y = V x := ⟨_, rfl⟩
  rw [← hy] at a ⊢
  have b := S.Q_cs y
  have q4 := S.q4
  have k : 0 ≤ ⟪QQ A H h y, y⟫ := by rw [QQ_inner]; exact S.Q0 y
  have e1 : ‖x‖ ^ 2 = ‖y‖ ^ 2 - 1 / 2 * ⟪QQ A H h y, y⟫ + 1 / 16 * ‖QQ A H h y‖ ^ 2 := by
    rw [← a, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, real_inner_comm]; norm_num; ring
  have e2 : ⟪x, y⟫ = ‖y‖ ^ 2 - 1 / 4 * ⟪QQ A H h y, y⟫ := by
    rw [← a, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp
  rw [e1, e2]
  nlinarith

/-- `V ≤ (1 - q/4)⁻¹`. -/
theorem V_le (S : Step p K A H J V h c s q) (x : E) : (1 - q / 4) * ⟪x, V x⟫ ≤ ‖x‖ ^ 2 := by
  have a := S.hV x
  rw [← QQ_apply] at a
  obtain ⟨y, hy⟩ : ∃ y, y = V x := ⟨_, rfl⟩
  rw [← hy] at a ⊢
  have r : 0 < 1 - q / 4 := by linarith [S.q4]
  have b : ⟪QQ A H h y, y⟫ ≤ q * ‖y‖ ^ 2 := by rw [QQ_inner]; exact S.Qq y
  have e2 : ⟪x, y⟫ = ‖y‖ ^ 2 - 1 / 4 * ⟪QQ A H h y, y⟫ := by
    rw [← a, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp
  have t : (1 - q / 4) * ‖y‖ ^ 2 ≤ ⟪x, y⟫ := by rw [e2]; linarith
  have u : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have y0 := norm_nonneg y
  have x0 := norm_nonneg x
  have v : (1 - q / 4) * ‖y‖ ≤ ‖x‖ := by
    rcases y0.eq_or_lt with z | z
    · rw [← z, mul_zero]; exact x0
    · have := t.trans u
      nlinarith
  calc _ ≤ (1 - q / 4) * (‖x‖ * ‖y‖) := by gcongr
    _ = ‖x‖ * ((1 - q / 4) * ‖y‖) := by ring
    _ ≤ ‖x‖ * ‖x‖ := by gcongr
    _ = _ := by ring

end Step

/-- The direction in which the kick acts on a linear function. -/
noncomputable def ee (h c : ℝ) (z : E × E) : E := (h / 2) • z.1 + c • z.2

/-- One step acting on linear functions of the state, with damping `k`. -/
noncomputable def T (H : E →L[ℝ] E) (h c : ℝ) (k : E →L[ℝ] E) (z : E × E) : E × E :=
  (z.1 - h • H (ee h c z), (h / 2) • z.1 + k (ee h c z) - (h ^ 2 / 2) • H (ee h c z))

/-- The second moments of the comparison chain. -/
noncomputable def Gs (J V : E →L[ℝ] E) (z : E × E) : ℝ := ⟪z.1, J z.1⟫ + ⟪z.2, V z.2⟫

/-- The variance of the damping. -/
noncomputable def chi (p : B → ℝ) (K : B → E →L[ℝ] E) (A : E →L[ℝ] E) (e : E) : ℝ := ∑ b, p b * ‖K b e - A e‖ ^ 2

/-- One step acting on functions. -/
noncomputable def Op (p : B → ℝ) (K : B → E →L[ℝ] E) (H : E →L[ℝ] E) (h c : ℝ) (F : E × E → ℝ) (z : E × E) : ℝ :=
  ∑ b, p b * F (T H h c (K b) z)

namespace Step

/-- **The comparison chain is stationary up to the refresh.** -/
theorem exact (S : Step p K A H J V h c s q) (z : E × E) :
    Gs J V (T H h c A z) = Gs J V z - 2 * ⟪ee h c z - A (ee h c z), ee h c z⟫ - s ^ 2 * ⟪z.2, V z.2⟫ := by
  obtain ⟨a, b⟩ := z
  obtain ⟨e, he⟩ : ∃ e, e = ee h c (a, b) := ⟨_, rfl⟩
  have hb : c • b = e - (h / 2) • a := by rw [he, ee]; simp
  have hs : s ^ 2 * ⟪b, V b⟫ = ⟪b, V b⟫ - ⟪c • b, V (c • b)⟫ := by
    rw [_root_.map_smul, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    linear_combination ⟪b, V b⟫ * S.cs1
  obtain ⟨g, hg⟩ : ∃ g, g = c • b := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = e - (1 / 4 : ℝ) • ((2 : ℝ) • (e - A e) + h ^ 2 • H e) := ⟨_, rfl⟩
  have VP : V P = e := by rw [hP]; exact S.hV' e
  have e2 : (h / 2) • a + A e - (h ^ 2 / 2) • H e = (2 : ℝ) • P - g := by
    rw [hg, hb, hP]; module
  simp only [Gs, T, ← he]
  rw [e2, hs, ← hg]
  have q1 : ⟪a - h • H e, J (a - h • H e)⟫ = ⟪a, J a⟫ - 2 * h * ⟪a, e⟫ + h ^ 2 * ⟪H e, e⟫ := by
    rw [map_sub, _root_.map_smul, S.JH, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right, ← S.sJ (H e) a, S.JH, real_inner_comm a e]
    simp only [RCLike.conj_to_real]; ring
  have q2 : ⟪(2 : ℝ) • P - g, V ((2 : ℝ) • P - g)⟫ = 4 * ⟪P, e⟫ - 4 * ⟪g, e⟫ + ⟪g, V g⟫ := by
    rw [map_sub, _root_.map_smul, VP, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right, ← S.sV P g, VP, real_inner_comm g e]
    simp only [RCLike.conj_to_real]; ring
  have q3 : ⟪P, e⟫ = ⟪e, e⟫ - 1 / 4 * (2 * ⟪e - A e, e⟫ + h ^ 2 * ⟪H e, e⟫) := by
    rw [hP, inner_sub_left, inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left]; simp
  have q4 : ⟪g, e⟫ = ⟪e, e⟫ - h / 2 * ⟪a, e⟫ := by rw [hg, hb, inner_sub_left, inner_smul_left]; simp
  rw [q1, q2, q3, q4]; ring

theorem spread (S : Step p K A H J V h c s q) (z : E × E) : Op p K H h c (Gs J V) z = Gs J V (T H h c A z) +
    ∑ b, p b * ⟪K b (ee h c z) - A (ee h c z), V (K b (ee h c z) - A (ee h c z))⟫ := by
  obtain ⟨e, he⟩ : ∃ e, e = ee h c z := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (h / 2) • z.1 + A e - (h ^ 2 / 2) • H e := ⟨_, rfl⟩
  simp only [Op, Gs, T, ← he, ← hm]
  have x : ∀ b, (h / 2) • z.1 + K b e - (h ^ 2 / 2) • H e = m + (K b e - A e) := fun b => by rw [hm]; module
  have y : ∀ b, p b * (⟪z.1 - h • H e, J (z.1 - h • H e)⟫ + ⟪m + (K b e - A e), V (m + (K b e - A e))⟫) =
      p b * (⟪z.1 - h • H e, J (z.1 - h • H e)⟫ + ⟪m, V m⟫) + 2 * (p b * ⟪K b e - A e, V m⟫) +
        p b * ⟪K b e - A e, V (K b e - A e)⟫ := fun b => by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, ← S.sV m (K b e - A e), real_inner_comm (V m) (K b e - A e)]; ring
  have w : ∑ b, p b * ⟪K b e - A e, V m⟫ = 0 := by
    have : ∑ b, p b * ⟪K b e - A e, V m⟫ = ⟪∑ b, p b • (K b e - A e), V m⟫ := by
      rw [sum_inner]; exact sum_congr rfl fun b _ => by rw [inner_smul_left]; simp
    rw [this]
    simp only [smul_sub, sum_sub_distrib, S.mean, ← sum_smul, S.p1, one_smul, sub_self, inner_zero_left]
  simp only [x, y]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, w, ← sum_mul, S.p1]; ring

theorem chi_nonneg (S : Step p K A H J V h c s q) (e : E) : 0 ≤ chi p K A e :=
  sum_nonneg fun b _ => mul_nonneg (S.p0 b) (sq_nonneg _)

/-- The comparison from above. -/
theorem above (S : Step p K A H J V h c s q) (z : E × E) : Op p K H h c (Gs J V) z ≤ Gs J V z -
    (2 * ⟪ee h c z - A (ee h c z), ee h c z⟫ - chi p K A (ee h c z) / (1 - q / 4)) - s ^ 2 * ⟪z.2, V z.2⟫ := by
  have r : 0 < 1 - q / 4 := by linarith [S.q4]
  rw [S.spread, S.exact]
  have : ∑ b, p b * ⟪K b (ee h c z) - A (ee h c z), V (K b (ee h c z) - A (ee h c z))⟫ ≤ chi p K A (ee h c z) / (1 - q / 4) := by
    rw [chi, sum_div]
    refine sum_le_sum fun b _ => ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (S.p0 b)
    rw [le_div_iff₀ r, mul_comm]; exact S.V_le _
  linarith

/-- The comparison from below. -/
theorem below (S : Step p K A H J V h c s q) (z : E × E) : Gs J V z -
    (2 * ⟪ee h c z - A (ee h c z), ee h c z⟫ - chi p K A (ee h c z)) - s ^ 2 * ⟪z.2, V z.2⟫ ≤ Op p K H h c (Gs J V) z := by
  rw [S.spread, S.exact]
  have : chi p K A (ee h c z) ≤ ∑ b, p b * ⟪K b (ee h c z) - A (ee h c z), V (K b (ee h c z) - A (ee h c z))⟫ :=
    sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (S.V_ge _) (S.p0 b)
  linarith

theorem Gs_nonneg (S : Step p K A H J V h c s q) (z : E × E) : 0 ≤ Gs J V z := by
  have a : 0 ≤ ⟪z.1, J z.1⟫ := by
    have := S.HJ z.1
    by_cases h0 : J z.1 = 0
    · rw [h0, inner_zero_right]
    · have := S.posH _ h0
      rw [S.HJ] at this; exact this.le
  have := S.V_ge z.2
  unfold Gs; nlinarith [sq_nonneg ‖z.2‖]

theorem Gs_pos (S : Step p K A H J V h c s q) {z : E × E} (hz : z ≠ 0) : 0 < Gs J V z := by
  have b := S.V_ge z.2
  by_cases h1 : z.1 = 0
  · have h2 : z.2 ≠ 0 := fun h2 => hz (Prod.ext h1 h2)
    have := norm_pos_iff.mpr h2
    unfold Gs; rw [h1, inner_zero_left]; nlinarith
  · have h0 : J z.1 ≠ 0 := fun h0 => h1 (by have := S.HJ z.1; rw [h0, map_zero] at this; exact this.symm)
    have := S.posH _ h0
    rw [S.HJ] at this
    unfold Gs; nlinarith [sq_nonneg ‖z.2‖]

theorem Op_mono (S : Step p K A H J V h c s q) {F G : E × E → ℝ} (hF : ∀ z, F z ≤ G z) (z : E × E) : Op p K H h c F z ≤ Op p K H h c G z :=
  sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hF _) (S.p0 b)

/-- If one step loses nothing in two rounds, the function is zero. -/
theorem strict (S : Step p K A H J V h c s q) (s0 : 0 < s) (hχ : ∀ e, 0 ≤ 2 * ⟪e - A e, e⟫ - chi p K A e / (1 - q / 4)) {z : E × E} (hz : z ≠ 0) :
    Op p K H h c (Op p K H h c (Gs J V)) z < Gs J V z := by
  have s2 : 0 < s ^ 2 := pow_pos s0 2
  have V0 : ∀ x, 0 ≤ ⟪x, V x⟫ := fun x => (sq_nonneg _).trans (S.V_ge x)
  have D : ∀ y : E × E, Op p K H h c (Gs J V) y ≤ Gs J V y - s ^ 2 * ⟪y.2, V y.2⟫ := fun y => by
    linarith [S.above y, hχ (ee h c y)]
  have a : Op p K H h c (Op p K H h c (Gs J V)) z ≤ Op p K H h c (Gs J V) z - s ^ 2 * ∑ b, p b * ⟪(T H h c (K b) z).2, V (T H h c (K b) z).2⟫ := by
    refine (S.Op_mono D z).trans (le_of_eq ?_)
    simp only [Op, mul_sub, sum_sub_distrib, mul_sum]
    congr 1; exact sum_congr rfl fun b _ => by ring
  have n0 : 0 ≤ ∑ b, p b * ⟪(T H h c (K b) z).2, V (T H h c (K b) z).2⟫ := sum_nonneg fun b _ => mul_nonneg (S.p0 b) (V0 _)
  refine lt_of_le_of_ne (by nlinarith [D z, V0 z.2]) fun eq => hz ?_
  have m1 := mul_nonneg s2.le n0
  have m2 := mul_nonneg s2.le (V0 z.2)
  have z2 : ⟪z.2, V z.2⟫ = 0 := by
    have : s ^ 2 * ⟪z.2, V z.2⟫ = 0 := by linarith [D z]
    exact (mul_eq_zero.mp this).resolve_left s2.ne'
  have zs : ∑ b, p b * ⟪(T H h c (K b) z).2, V (T H h c (K b) z).2⟫ = 0 := by
    have : s ^ 2 * ∑ b, p b * ⟪(T H h c (K b) z).2, V (T H h c (K b) z).2⟫ = 0 := by linarith [D z]
    exact (mul_eq_zero.mp this).resolve_left s2.ne'
  have nz : ∀ x : E, ⟪x, V x⟫ = 0 → x = 0 := fun x hx => by
    have := S.V_ge x
    rw [hx] at this
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _)))
  have b0 : z.2 = 0 := nz _ z2
  have all : ∀ b, p b • (T H h c (K b) z).2 = 0 := fun b => by
    have := (sum_eq_zero_iff_of_nonneg fun b _ => mul_nonneg (S.p0 b) (V0 _)).mp zs b (mem_univ b)
    rcases mul_eq_zero.mp this with k | k
    · rw [k, zero_smul]
    · rw [nz _ k, smul_zero]
  have av : (h / 2) • z.1 + A (ee h c z) - (h ^ 2 / 2) • H (ee h c z) = 0 := by
    have t := sum_congr (rfl : (univ : Finset B) = univ) fun b _ => all b
    simp only [T, smul_sub, smul_add, sum_sub_distrib, sum_add_distrib, S.mean, ← sum_smul, S.p1, one_smul, sum_const_zero] at t
    exact t
  have e0 : ee h c z = (h / 2) • z.1 := by rw [ee, b0, smul_zero, add_zero]
  obtain ⟨e, he⟩ : ∃ e, e = ee h c z := ⟨_, rfl⟩
  rw [← e0, ← he] at av
  have k1 := S.hV' e
  have k2 : e - (1 / 4 : ℝ) • ((2 : ℝ) • (e - A e) + h ^ 2 • H e) = 0 := by
    rw [show e - (1 / 4 : ℝ) • ((2 : ℝ) • (e - A e) + h ^ 2 • H e) = (1 / 2 : ℝ) • (e + A e - (h ^ 2 / 2) • H e) by module, av, smul_zero]
  rw [k2, map_zero] at k1
  have a0 : z.1 = 0 := by
    rw [he, e0] at k1
    exact (smul_eq_zero.mp k1.symm).resolve_left (half_pos S.h0).ne'
  exact Prod.ext a0 b0

end Step

end RTS.DampCov
