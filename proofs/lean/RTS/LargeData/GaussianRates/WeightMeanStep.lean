import RTS.LargeData.GaussianRates.WeightStepGrowth

/-!
# The mean of the weight after one step

Supplement to the main theorem of Part B (`GsrRule.near_gauss`), last part of the statement. `avg` takes the mean over the batch of the bound in `GsrHop.one`,
where the terms of order `h` cancel and the squares are paid by the loss of energy (`pay`). `drift` is the result: from a state with `|y - m| ≤ R` the mean
of the weight grows by at most `640 (h²/a³) (Z + σ² d) + 8 M (δ R h/a)² + δ⁴ R²`.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrMove

open ChainStep RandomStep RateEnergy RatePair RateKernel GsrStat GsrDef GsrCorr GsrWork GsrFour GsrDrift GsrBatch GsrRule GsrLyap GsrHop

/-- The energy pays for the squares. -/
theorem pay {a c h g G3 V S u Z R δ M kK s1 s2 W2 O2 : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (c2 : 1 / 2 ≤ c) (c1 : c ≤ 1) (h0 : 0 < h) (hg : g = h / a)
    (hG : G3 = h ^ 2 / a ^ 3) (u0 : 0 ≤ u) (V0 : 0 ≤ V) (S0 : 0 ≤ S) (Z0 : 0 ≤ Z) (M0 : 0 < M) (δ0 : 0 ≤ δ) (δa : δ ≤ 0.4 * a)
    (hM : 100 * (M * h ^ 2) ≤ a ^ 2) (hS : S ^ 2 ≤ 2 * M * h ^ 2 * u) (hk : (1 + c) / 4 ≤ kK) (e1 : s1 ≤ -(1.5 * (h ^ 2 * u)) + 2 * (g ^ 2 * (V * S)))
    (e2 : s2 ≤ 2 * g * δ * (R + g * V) * (δ * V + S)) (hW : W2 ≤ (1 - 0.3 * a) * V ^ 2 + 3 * Z) (hO : O2 ≤ Z) :
    s1 + s2 + 37 * g ^ 2 * (V ^ 2 + S ^ 2 + O2) + 400 * G3 * ((1 + c) / 4 * W2) ≤
      400 * G3 * (kK * V ^ 2) + 640 * G3 * Z + 8 * M * (δ * R * g) ^ 2 + δ ^ 4 * R ^ 2 := by
  have c0 : 0 ≤ c := by linarith
  have δ1 : δ ≤ 0.4 := by linarith
  have G0 : 0 ≤ G3 := by rw [hG]; positivity
  have g2a : G3 * a = g ^ 2 := by rw [hg, hG]; field_simp
  have gG : g ^ 2 ≤ G3 := by rw [← g2a]; exact mul_le_of_le_one_right G0 a1
  have gV : 0 ≤ g ^ 2 * V ^ 2 := by positivity
  have hu : 0 ≤ h ^ 2 * u := by positivity
  have GZ : 0 ≤ G3 * Z := by positivity
  have f1 : 2 * g * δ * (R + g * V) * (δ * V + S) =
      2 * ((g * V) * (δ ^ 2 * R)) + 2 * ((δ * R * g) * S) + 2 * δ ^ 2 * (g ^ 2 * V ^ 2) + 2 * δ * (g ^ 2 * (V * S)) := by ring
  have f2 : 2 * ((g * V) * (δ ^ 2 * R)) ≤ g ^ 2 * V ^ 2 + δ ^ 4 * R ^ 2 := by
    have := sq_nonneg (g * V - δ ^ 2 * R)
    linarith [(by ring : (g * V - δ ^ 2 * R) ^ 2 = g ^ 2 * V ^ 2 - 2 * ((g * V) * (δ ^ 2 * R)) + δ ^ 4 * R ^ 2)]
  have f3 : 2 * ((δ * R * g) * S) ≤ 8 * M * (δ * R * g) ^ 2 + h ^ 2 * u / 4 := by
    have i1 : 0 ≤ (8 * M * (δ * R * g) - S) ^ 2 / (8 * M) := by positivity
    have i2 : (8 * M * (δ * R * g) - S) ^ 2 / (8 * M) = 8 * M * (δ * R * g) ^ 2 - 2 * ((δ * R * g) * S) + S ^ 2 / (8 * M) := by field_simp; ring
    have i3 : S ^ 2 / (8 * M) ≤ h ^ 2 * u / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have f4 : δ ^ 2 ≤ 0.16 := by nlinarith
  have f5 : 2 * δ ^ 2 * (g ^ 2 * V ^ 2) ≤ 0.32 * (g ^ 2 * V ^ 2) := mul_le_mul_of_nonneg_right (by linarith) gV
  have f6 : 2 * δ * (g ^ 2 * (V * S)) ≤ 0.8 * (g ^ 2 * (V * S)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have f7 : g ^ 2 * (V * S) ≤ g ^ 2 * ((V ^ 2 + S ^ 2) / 2) := mul_le_mul_of_nonneg_left (by linarith [two_mul_le_add_sq V S]) (sq_nonneg g)
  have f8 : g ^ 2 * S ^ 2 ≤ 0.02 * (h ^ 2 * u) := by
    have i1 := mul_le_mul_of_nonneg_right hM u0
    have i2 : S ^ 2 ≤ 0.02 * a ^ 2 * u := by linarith
    have i3 := mul_le_mul_of_nonneg_left i2 (sq_nonneg g)
    have e : g ^ 2 * (0.02 * a ^ 2 * u) = 0.02 * (h ^ 2 * u) := by rw [hg]; field_simp
    linarith
  have f9 : 400 * G3 * ((1 + c) / 4 * W2) ≤ 400 * G3 * ((1 + c) / 4 * ((1 - 0.3 * a) * V ^ 2 + 3 * Z)) := by gcongr
  have f10 : 1200 * ((1 + c) / 4) * (G3 * Z) ≤ 600 * (G3 * Z) := mul_le_mul_of_nonneg_right (by linarith) GZ
  have f11 : 45 * (g ^ 2 * V ^ 2) ≤ 120 * ((1 + c) / 4) * (g ^ 2 * V ^ 2) := mul_le_mul_of_nonneg_right (by linarith) gV
  have f12 : 400 * G3 * ((1 + c) / 4 * V ^ 2) ≤ 400 * G3 * (kK * V ^ 2) := by gcongr
  have f13 : 37 * g ^ 2 * O2 ≤ 37 * (G3 * Z) := by
    have i1 : g ^ 2 * O2 ≤ g ^ 2 * Z := mul_le_mul_of_nonneg_left hO (sq_nonneg g)
    have i2 : g ^ 2 * Z ≤ G3 * Z := mul_le_mul_of_nonneg_right gG Z0
    linarith
  have f14 : 400 * G3 * ((1 + c) / 4 * ((1 - 0.3 * a) * V ^ 2 + 3 * Z)) =
      400 * G3 * ((1 + c) / 4 * V ^ 2) - 120 * ((1 + c) / 4) * (G3 * a * V ^ 2) + 1200 * ((1 + c) / 4) * (G3 * Z) := by ring
  rw [g2a] at f14
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A map with `|x|² ≤ x·v` does not increase the norm. -/
theorem firm_le {x v : E} (f : ‖x‖ ^ 2 ≤ ⟪x, v⟫) : ‖x‖ ≤ ‖v‖ := by
  by_contra e
  push Not at e
  have i := real_inner_le_norm x v
  have := mul_pos (sub_pos.2 e) ((norm_nonneg v).trans_lt e)
  nlinarith

variable {B : Type*} [Fintype B] {p : B → ℝ} {A H Y : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m : E} {U : E → ℝ}
variable {h c σ δ L ε θ a M : ℝ}

/-- The mean of the kick before the refresh. -/
theorem w_mean (N : Near p H s n K m h δ L ε θ) (p1 : ∑ b, p b = 1) (mA : ∀ e, ∑ b, p b • K b m e = A e) (y v : E) :
    ∑ b, p b • vk s n K h b y v = A v + (Rb p K m y v + h • s y) := by
  have k2 : ∀ b, p b • vk s n K h b y v = p b • K b m v + p b • (K b y v - K b m v) + p b • (h • s y) + h • (p b • n b y) := fun b => by unfold vk; module
  simp only [k2]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, mA, ← Rb_apply, ← sum_smul, p1, one_smul, ← smul_sum, N.mean, smul_zero, add_zero, add_assoc]

variable [FiniteDimensional ℝ E]

/-- The mean square of the kick without the score. -/
theorem w_sq (I : Inv A Y c a) (N : Near p H s n K m h δ L ε θ) (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (δa : δ ≤ 0.4 * a)
    (mA : ∀ e, ∑ b, p b • K b m e = A e) (firm : ∀ b y v, ‖K b y v‖ ^ 2 ≤ ⟪K b y v, v⟫) {Z : ℝ} (hZ : ∀ y, ∑ b, p b * ‖h • n b y‖ ^ 2 ≤ Z) (y v : E) :
    ∑ b, p b * ‖K b y v + h • n b y‖ ^ 2 ≤ (1 - 0.3 * a) * ‖v‖ ^ 2 + 3 * Z := by
  have pt : ∀ b, p b * ‖K b y v + h • n b y‖ ^ 2 ≤
      p b * ‖v‖ ^ 2 - 1 / 2 * (p b * ⟪v - K b y v, v⟫) + 3 * (p b * ‖h • n b y‖ ^ 2) + 2 * h * ⟪v, p b • n b y⟫ := fun b => by
    have i0 := firm b y v
    have i1 : ‖K b y v + h • n b y‖ ^ 2 = ‖K b y v‖ ^ 2 + 2 * ⟪K b y v, h • n b y⟫ + ‖h • n b y‖ ^ 2 := norm_add_sq_real _ _
    have i2 := sq_nonneg ‖(K b y v - v) - (2 : ℝ) • (h • n b y)‖
    have n2 : ‖(2 : ℝ)‖ = 2 := by norm_num
    rw [norm_sub_sq_real, norm_smul (2 : ℝ) (h • n b y), mul_pow, real_inner_smul_right, inner_sub_left, norm_sub_sq_real, n2] at i2
    have i3 : ⟪v - K b y v, v⟫ = ‖v‖ ^ 2 - ⟪K b y v, v⟫ := by rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have i4 : ‖K b y v + h • n b y‖ ^ 2 ≤ ‖v‖ ^ 2 - 1 / 2 * ⟪v - K b y v, v⟫ + 3 * ‖h • n b y‖ ^ 2 + 2 * ⟪v, h • n b y⟫ := by rw [i1, i3]; linarith
    have i5 := mul_le_mul_of_nonneg_left i4 (p0 b)
    have i6 : h * ⟪v, p b • n b y⟫ = p b * ⟪v, h • n b y⟫ := by rw [real_inner_smul_right, real_inner_smul_right]; ring
    linarith
  refine (sum_le_sum fun b _ => pt b).trans ?_
  have la := loss_at p0 p1 N mA I.hA y v
  have zz := hZ y
  have mz : ∑ b, 2 * h * ⟪v, p b • n b y⟫ = 0 := by rw [← mul_sum, ← inner_sum, N.mean, inner_zero_right, mul_zero]
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← sum_mul, p1, one_mul, ← mul_sum, ← mul_sum, mz]
  have : 0.6 * a * ‖v‖ ^ 2 ≤ (a - δ) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- **The mean over the batch.** -/
theorem avg (I : Inv A Y c a) (N : Near p H s n K m h δ L ε θ) (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (P : Pot U s H m M h c) (c2 : 1 / 2 ≤ c)
    (c1 : c ≤ 1) (h0 : 0 < h) (δa : δ ≤ 0.4 * a) (mA : ∀ e, ∑ b, p b • K b m e = A e) (firm : ∀ b y v, ‖K b y v‖ ^ 2 ≤ ⟪K b y v, v⟫) {Z : ℝ}
    (hZ : ∀ y, ∑ b, p b * ‖h • n b y‖ ^ 2 ≤ Z) (hM : 100 * (M * h ^ 2) ≤ a ^ 2) (cv : ∀ y, U y ≤ -⟪s y, y - m⟫) {R : ℝ} (y v : E) (hy : ‖y - m‖ ≤ R) :
    ∑ b, p b * Ab U s p n K A Y m h c a y v b ≤
      Wy U p K A Y m h c a y v + (640 * (h ^ 2 / a ^ 3) * Z + 8 * M * (δ * R * (h / a)) ^ 2 + δ ^ 4 * R ^ 2) := by
  have a0 := I.a0
  have δ0 := N.δ0
  have u0 := P.U0 y
  have c0 : 0 ≤ c := by linarith
  have Z0 : 0 ≤ Z := (sum_nonneg fun b _ => mul_nonneg (p0 b) (sq_nonneg _)).trans (hZ y)
  obtain ⟨q, hq⟩ : ∃ q, q = Pc A Y m h c y v := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = h * (1 + c) / 2 := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have th : t ≤ h := by rw [ht]; nlinarith
  have tl : 1.5 * h ≤ 2 * t := by rw [ht]; nlinarith
  have h2t : h * (1 + c) = 2 * t := by rw [ht]; ring
  obtain ⟨g, hg⟩ : ∃ g, g = h / a := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; positivity
  have ga : g * a = h := by rw [hg]; field_simp
  have hgg : h ≤ g := by rw [← ga]; exact mul_le_of_le_one_right g0.le I.a1
  obtain ⟨S, hS⟩ : ∃ S, S = h * ‖s y‖ := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have V0 := norm_nonneg v
  have S2 : S ^ 2 = h ^ 2 * ‖s y‖ ^ 2 := by rw [hS, mul_pow]
  have eq : q = (y - m) + t • Y (A v) := by rw [hq, Pc, ht]
  have nYA : ‖Y (A v)‖ ≤ ‖v‖ / a := (I.nY _).trans (div_le_div_of_nonneg_right (I.nA v) a0.le)
  obtain ⟨x, hx⟩ : ∃ x, x = Rb p K m y v + h • s y := ⟨_, rfl⟩
  have k1 := w_mean (A := A) N p1 mA y v
  rw [← hx] at k1
  -- the means of the linear terms
  have m1 : ∑ b, p b * ⟪q, vk s n K h b y v - A v⟫ = ⟪q, Rb p K m y v⟫ + h * ⟪q, s y⟫ := by
    have e : ∀ b, p b * ⟪q, vk s n K h b y v - A v⟫ = ⟪q, p b • vk s n K h b y v⟫ - p b * ⟪q, A v⟫ := fun b => by
      rw [inner_sub_right, real_inner_smul_right]; ring
    simp only [e]
    rw [sum_sub_distrib, ← sum_mul, p1, one_mul, ← inner_sum, k1, hx, inner_add_right, inner_add_right, real_inner_smul_right]; ring
  have m2 : ∑ b, p b * ⟪q, Rb p K m y (Y (vk s n K h b y v))⟫ = ⟪q, Rb p K m y (Y (A v))⟫ + ⟪q, Rb p K m y (Y x)⟫ := by
    have e : ∀ b, p b * ⟪q, Rb p K m y (Y (vk s n K h b y v))⟫ = ⟪q, Rb p K m y (Y (p b • vk s n K h b y v))⟫ := fun b => by
      rw [_root_.map_smul, _root_.map_smul, real_inner_smul_right]
    simp only [e]
    rw [← inner_sum, ← _root_.map_sum, ← _root_.map_sum, k1, _root_.map_add, _root_.map_add, inner_add_right]
  have m3 : c * ⟪q, Rb p K m y (Y (A v))⟫ = ⟪q, Rb p K m y (Y v)⟫ - ⟪q, Rb p K m y v⟫ := by
    have e : c • Y (A v) = Y v - v := by rw [I.YA v]; module
    rw [← real_inner_smul_right, ← _root_.map_smul, e, _root_.map_sub, inner_sub_right]
  -- the two terms that remain
  have e1 : 2 * t * (h * ⟪q, s y⟫) ≤ -(1.5 * (h ^ 2 * U y)) + 2 * (g ^ 2 * (‖v‖ * S)) := by
    have i1 : ⟪y - m, s y⟫ ≤ -U y := by rw [real_inner_comm]; linarith [cv y]
    have i2 : 2 * t * (h * ⟪y - m, s y⟫) ≤ 2 * t * (h * -U y) := by gcongr
    have i3 : 1.5 * h * (h * U y) ≤ 2 * t * (h * U y) := by gcongr
    have i4 : ⟪Y (A v), s y⟫ ≤ ‖v‖ / a * ‖s y‖ := (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right nYA (norm_nonneg _))
    have i5 : 2 * t * (h * (t * ⟪Y (A v), s y⟫)) ≤ 2 * g ^ 2 * (‖v‖ * S) := by
      calc _ ≤ 2 * t * (h * (t * (‖v‖ / a * ‖s y‖))) := by gcongr
        _ ≤ 2 * g * (h * (h * (‖v‖ / a * ‖s y‖))) := by gcongr; exact th.trans hgg
        _ = _ := by rw [hS, hg]; ring
    rw [eq, inner_add_left, real_inner_smul_left]
    linarith
  have e2 : 2 * t * (c * ⟪q, Rb p K m y (Y x)⟫) ≤ 2 * g * δ * (R + g * ‖v‖) * (δ * ‖v‖ + S) := by
    have nq : ‖q‖ ≤ R + g * ‖v‖ := by
      rw [eq]
      refine (norm_add_le _ _).trans (add_le_add hy ?_)
      rw [norm_smul, norm_eq_abs, abs_of_nonneg t0]
      calc _ ≤ h * (‖v‖ / a) := mul_le_mul th nYA (norm_nonneg _) h0.le
        _ = _ := by rw [hg]; ring
    have nx : ‖x‖ ≤ δ * ‖v‖ + S := by
      rw [hx, hS]
      refine (norm_add_le _ _).trans (add_le_add (Rb_le N p0 p1 y v) (le_of_eq ?_))
      rw [norm_smul, norm_eq_abs, abs_of_pos h0]
    have nr : ‖Rb p K m y (Y x)‖ ≤ δ * ((δ * ‖v‖ + S) / a) :=
      (Rb_le N p0 p1 y (Y x)).trans (mul_le_mul_of_nonneg_left ((I.nY x).trans (div_le_div_of_nonneg_right nx a0.le)) δ0)
    have R0 : 0 ≤ R := (norm_nonneg _).trans hy
    have ip : ⟪q, Rb p K m y (Y x)⟫ ≤ (R + g * ‖v‖) * (δ * ((δ * ‖v‖ + S) / a)) :=
      (real_inner_le_norm _ _).trans (mul_le_mul nq nr (norm_nonneg _) (by positivity))
    calc _ ≤ 2 * t * (c * ((R + g * ‖v‖) * (δ * ((δ * ‖v‖ + S) / a)))) := by gcongr
      _ ≤ 2 * h * (1 * ((R + g * ‖v‖) * (δ * ((δ * ‖v‖ + S) / a)))) := by gcongr
      _ = _ := by rw [hg]; ring
  have sc : S ^ 2 ≤ 2 * M * h ^ 2 * U y := by
    rw [S2]
    have := mul_le_mul_of_nonneg_left (P.score_sq y) (sq_nonneg h)
    linarith
  obtain ⟨-, -, -, k4, -⟩ := kc_num (σ := √(1 - c ^ 2)) c2 c1 (Real.sq_sqrt (by nlinarith))
  have fin := pay a0 I.a1 c2 c1 h0 hg rfl u0 V0 S0 Z0 P.M0 δ0 δa hM sc k4 e1 e2 (w_sq I N p0 p1 δa mA firm hZ y v) (hZ y)
  have e : ∀ b, p b * Ab U s p n K A Y m h c a y v b =
      p b * (⟪q, q - c • A q⟫ + 37 * g ^ 2 * (‖v‖ ^ 2 + S ^ 2) + 400 * (h ^ 2 / a ^ 3) * U y) + 2 * t * (p b * ⟪q, vk s n K h b y v - A v⟫) +
        2 * t * c * (p b * ⟪q, Rb p K m y (Y (vk s n K h b y v))⟫) + 37 * g ^ 2 * (p b * ‖h • n b y‖ ^ 2) +
        400 * (h ^ 2 / a ^ 3) * ((1 + c) / 4) * (p b * ‖K b y v + h • n b y‖ ^ 2) := fun b => by
    rw [GsrHop.Ab, ← hq, h2t, S2, hg]; ring
  simp only [e]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, p1, one_mul, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, m1, m2,
    Wy, ← hq, h2t, ← hg]
  have m4 : 2 * t * c * (⟪q, Rb p K m y (Y (A v))⟫ + ⟪q, Rb p K m y (Y x)⟫) =
      2 * t * ⟪q, Rb p K m y (Y v)⟫ - 2 * t * ⟪q, Rb p K m y v⟫ + 2 * t * (c * ⟪q, Rb p K m y (Y x)⟫) := by
    have : 2 * t * c * (⟪q, Rb p K m y (Y (A v))⟫ + ⟪q, Rb p K m y (Y x)⟫) =
      2 * t * (c * ⟪q, Rb p K m y (Y (A v))⟫) + 2 * t * (c * ⟪q, Rb p K m y (Y x)⟫) := by ring
    rw [this, m3]; ring
  rw [m4]
  linarith

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace B] [MeasurableSingletonClass B] {ν : Measure B} [IsProbabilityMeasure ν]

theorem Wy_cont (N : Near p H s n K m h δ L ε θ) (P : Pot U s H m M h c) : Continuous fun z : E × E => Wy U p K A Y m h c a (mid h z) z.2 := by
  have cR := Rb_cont N
  have cU := P.cU
  unfold Wy Pc mid
  fun_prop

/-- **The mean of the weight after one step** from a state whose midpoint is in the ball of radius `R` around the mode. -/
theorem drift (I : Inv A Y c a) (N : Near p H s n K m h δ L ε θ) (hν : ∀ b, ν.real {b} = p b) (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1)
    (P : Pot U s H m M h c) (c2 : 1 / 2 ≤ c) (c1 : c ≤ 1) (hσ : σ ^ 2 = 1 - c ^ 2) (h0 : 0 < h) (δa : δ ≤ 0.4 * a) (mA : ∀ e, ∑ b, p b • K b m e = A e)
    (firm : ∀ b y v, ‖K b y v‖ ^ 2 ≤ ⟪K b y v, v⟫) {Z : ℝ} (hZ : ∀ y, ∑ b, p b * ‖h • n b y‖ ^ 2 ≤ Z) (hM : 100 * (M * h ^ 2) ≤ a ^ 2)
    (cv : ∀ y, U y ≤ -⟪s y, y - m⟫) {R : ℝ} (RL : R * L ≤ 1) (z : E × E) (hz : ‖mid h z - m‖ ≤ R) :
    ∫⁻ o, ENNReal.ofReal (Wy U p K A Y m h c a (mid h (Fs s n K h c σ (z, o))) (Fs s n K h c σ (z, o)).2) ∂ν.prod (stdGaussian E) ≤
      ENNReal.ofReal (Wy U p K A Y m h c a (mid h z) z.2 +
        (640 * (h ^ 2 / a ^ 3) * (Z + σ ^ 2 * Module.finrank ℝ E) + 8 * M * (δ * R * (h / a)) ^ 2 + δ ^ 4 * R ^ 2)) := by
  have a0 := I.a0
  have M0 := P.M0
  have mF := Fs_meas (c := c) (σ := σ) (h := h) N.cs N.cn N.cK
  have cW := Wy_cont (A := A) (Y := Y) (a := a) N P
  have pos : ∀ z' : E × E, 0 ≤ Wy U p K A Y m h c a (mid h z') z'.2 := fun z' => (by positivity : 0 ≤ a / 4 * ‖mid h z' - m‖ ^ 2).trans
    (low I N p0 p1 P c2 c1 h0 δa _ _).1
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = σ ^ 2 * (37 * (h ^ 2 / a ^ 2) + 400 * (h ^ 2 / a ^ 3) * (kc c + M * h ^ 2 / 8)) := ⟨_, rfl⟩
  obtain ⟨-, -, -, k4, k5⟩ := kc_num (σ := √(1 - c ^ 2)) c2 c1 (Real.sq_sqrt (by nlinarith))
  have k0 : 0 ≤ kc c := by linarith
  have C0 : 0 ≤ C₀ := by rw [hC₀]; positivity
  have d0 : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  have nK : ∀ b y v, ‖K b y v‖ ≤ ‖v‖ := fun b y v => firm_le (firm b y v)
  have st := fun b => one (σ := σ) I N p0 p1 P c2 c1 hσ h0 δa nK RL z hz b
  have key : ∀ b, ∫⁻ ζ, ENNReal.ofReal (Wy U p K A Y m h c a (mid h (Fs s n K h c σ (z, (b, ζ)))) (Fs s n K h c σ (z, (b, ζ))).2) ∂stdGaussian E ≤
      ENNReal.ofReal (Ab U s p n K A Y m h c a (mid h z) z.2 b + C₀ * Module.finrank ℝ E) := fun b => by
    obtain ⟨G, hG⟩ := st b
    exact gau1 G (fun ζ => pos _) (by rw [hC₀]; exact hG)
  have A0 : ∀ b, 0 ≤ Ab U s p n K A Y m h c a (mid h z) z.2 b + C₀ * Module.finrank ℝ E := fun b => by
    obtain ⟨G, hG⟩ := st b
    have := (pos _).trans (hG 0)
    rw [inner_zero_left, norm_zero] at this
    have := mul_nonneg C0 d0
    linarith
  rw [lintegral_prod (fun o : B × E => ENNReal.ofReal (Wy U p K A Y m h c a (mid h (Fs s n K h c σ (z, o))) (Fs s n K h c σ (z, o)).2))
    (cW.measurable.ennreal_ofReal.comp (mF.comp measurable_prodMk_left)).aemeasurable]
  calc _ ≤ ∫⁻ b, ENNReal.ofReal (Ab U s p n K A Y m h c a (mid h z) z.2 b + C₀ * Module.finrank ℝ E) ∂ν := lintegral_mono key
    _ = ENNReal.ofReal (∫ b, (Ab U s p n K A Y m h c a (mid h z) z.2 b + C₀ * Module.finrank ℝ E) ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (.of_forall A0)).symm
    _ = ENNReal.ofReal (∑ b, p b * Ab U s p n K A Y m h c a (mid h z) z.2 b + C₀ * Module.finrank ℝ E) := by
        rw [integral_fintype Integrable.of_finite]
        simp only [hν, smul_eq_mul, mul_add]
        rw [sum_add_distrib, ← sum_mul, p1, one_mul]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have i1 := avg I N p0 p1 P c2 c1 h0 δa mA firm hZ hM cv (mid h z) z.2 hz
        obtain ⟨G3, hG3⟩ : ∃ G3, G3 = h ^ 2 / a ^ 3 := ⟨_, rfl⟩
        have G0 : 0 ≤ G3 := by rw [hG3]; positivity
        have gG : h ^ 2 / a ^ 2 ≤ G3 := by
          have e : G3 * a = h ^ 2 / a ^ 2 := by rw [hG3]; field_simp
          rw [← e]; exact mul_le_of_le_one_right G0 I.a1
        have i2 : 37 * (h ^ 2 / a ^ 2) + 400 * G3 * (kc c + M * h ^ 2 / 8) ≤ 640 * G3 := by
          have a2 : a ^ 2 ≤ 1 := pow_le_one₀ a0.le I.a1
          have j0 : kc c + M * h ^ 2 / 8 ≤ 1 / 2 + 1 / 800 := by linarith
          have j : 400 * G3 * (kc c + M * h ^ 2 / 8) ≤ 400 * G3 * (1 / 2 + 1 / 800) := mul_le_mul_of_nonneg_left j0 (by positivity)
          linarith
        have i3 : C₀ * Module.finrank ℝ E ≤ 640 * G3 * (σ ^ 2 * Module.finrank ℝ E) := by
          rw [hC₀, ← hG3]
          calc _ ≤ σ ^ 2 * (640 * G3) * Module.finrank ℝ E := by gcongr
            _ = _ := by ring
        rw [← hG3] at i1 ⊢
        linarith

end RTS.GsrMove
