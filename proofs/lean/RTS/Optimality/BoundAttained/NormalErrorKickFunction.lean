import RTS.Optimality.BoundAttained.NearTargetsDefs
import RTS.Accuracy.GrowingNoise.CutEstimatesEnergy
import RTS.Cost.CostLaw.CostTwoHalves

/-!
# The kick of the algorithm as a function of the normal errors (paper: `thm:optimal`)

The scores of one half of the batch at `y` are `s y - t p y + σ A(y) w_j`. The score at `y` cancels in the estimate of the covariance, so the estimate is
`(h σ)² samp (A y) w`, where `samp B w` is a quadratic function of the errors `w`.
* `cut_rest`, `damp_small`, `damp_cap`, `damp_rest`: the damping `Y` of two cut estimates `X`, `Z` is at most `(1/4 + κ/8) (|X| + |Z|)`, it is bounded by the cut `κ`
  alone, and it is `(X + Z) / 4` up to `(1/κ + 1) (|X|² + |Z|²)`.
* `gk₁_eq`, `gk₂_eq`, `gk₂_zero`: the kicks of `LamDefs` as functions of the errors. The kick without refresh is the kick with refresh at the rate zero.
* `gk₁_cont`, `gk₂_cont`: the kicks are continuous functions of the state and the errors.
-/

open Real Finset
open scoped RealInnerProductSpace

namespace RTS.LamNormCut

open AlgoTwo CutRule CutSharp GrowCut GrowScores LamDefs
open ChainStep (mid)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The damping of two cut estimates -/

section cut

variable [FiniteDimensional ℝ E] {κ : ℝ} {X Z : E →L[ℝ] E}

/-- The cut lowers the norm. -/
theorem cut_norm (κ0 : 0 ≤ κ) (sX : Sy X) (nX : ∀ x, 0 ≤ ⟪X x, x⟫) : ‖cutm κ X‖ ≤ ‖X‖ :=
  (cutm κ X).opNorm_le_bound (norm_nonneg _) fun x =>
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (CostHalves.cutm_norm κ0 sX nX x)).trans (X.le_opNorm x)

/-- The norm after the cut is at most `κ`. -/
theorem cut_cap (κ0 : 0 ≤ κ) (sX : Sy X) (nX : ∀ x, 0 ≤ ⟪X x, x⟫) : ‖cutm κ X‖ ≤ κ :=
  nn_norm κ0 cutm_sym (cutm_nn sX nX κ0) cutm_top

/-- **What the cut removes** is at most `|X|² / κ`. -/
theorem cut_rest (κ0 : 0 < κ) (sX : Sy X) (nX : ∀ x, 0 ≤ ⟪X x, x⟫) : ‖X - cutm κ X‖ ≤ ‖X‖ ^ 2 / κ := by
  have top : ∀ i, ev X i ≤ ‖X‖ := fun i => by
    have h := X.le_opNorm (eb X i)
    rw [(eb X).orthonormal.1 i, mul_one] at h
    rw [ev_form sX]
    refine (real_inner_le_norm _ _).trans ?_
    rw [(eb X).orthonormal.1 i, mul_one]
    exact h
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have e : (X - cutm κ X) x = diag (eb X) (fun i => ev X i - min (ev X i) κ) x := by
    rw [_root_.sub_apply, ← spec sX x, cutm, diag_apply, diag_apply, diag_apply, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [← sub_smul, ← sub_mul]
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [e, diag_norm, mul_pow, ← (eb X).sum_sq_inner_right x, mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h0 := ev_nonneg sX nX i
  refine pow_le_pow_left₀ (sub_nonneg.mpr (min_le_left _ _)) ?_ 2
  rw [le_div_iff₀ κ0]
  have h1 : ev X i ^ 2 ≤ ‖X‖ ^ 2 := pow_le_pow_left₀ h0 (top i) 2
  rcases le_total (ev X i) κ with k | k
  · rw [min_eq_left k, sub_self, zero_mul]; positivity
  · rw [min_eq_right k]; nlinarith

/-- The damping is at most a multiple of the size of the two estimates. -/
theorem damp_small (κ0 : 0 < κ) (sX : Sy X) (nX : ∀ x, 0 ≤ ⟪X x, x⟫) (sZ : Sy Z) (nZ : ∀ x, 0 ≤ ⟪Z x, x⟫) :
    ‖Y (cutm κ X) (cutm κ Z)‖ ≤ (1 / 4 + κ / 8) * (‖X‖ + ‖Z‖) := by
  have z : ‖(0 : E →L[ℝ] E)‖ ≤ κ := by rw [norm_zero]; exact κ0.le
  have h := Y_lip (cut_cap κ0.le sX nX) (cut_cap κ0.le sZ nZ) z z
  have y0 : Y (0 : E →L[ℝ] E) 0 = 0 := by simp [Y, Xm]
  rw [y0, sub_zero, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (cut_norm κ0.le sX nX) (cut_norm κ0.le sZ nZ)) (by positivity))

/-- The damping is bounded by the cut alone. -/
theorem damp_cap (κ0 : 0 ≤ κ) (sX : Sy X) (nX : ∀ x, 0 ≤ ⟪X x, x⟫) (sZ : Sy Z) (nZ : ∀ x, 0 ≤ ⟪Z x, x⟫) :
    ‖Y (cutm κ X) (cutm κ Z)‖ ≤ (κ + κ ^ 2 / 16) / 2 :=
  Y_norm κ0 cutm_sym cutm_sym (cutm_nn sX nX κ0) (cutm_nn sZ nZ κ0) cutm_top cutm_top

/-- **The damping to first order.** It is the mean of the two estimates divided by two, up to terms of second order. -/
theorem damp_rest (κ0 : 0 < κ) (sX : Sy X) (nX : ∀ x, 0 ≤ ⟪X x, x⟫) (sZ : Sy Z) (nZ : ∀ x, 0 ≤ ⟪Z x, x⟫) :
    ‖Y (cutm κ X) (cutm κ Z) - (1 / 4 : ℝ) • (X + Z)‖ ≤ (1 / κ + 1) * (‖X‖ ^ 2 + ‖Z‖ ^ 2) := by
  have a1 := cut_rest κ0 sX nX
  have a2 := cut_rest κ0 sZ nZ
  have b1 := cut_norm κ0.le sX nX
  have b2 := cut_norm κ0.le sZ nZ
  obtain ⟨P, hP⟩ : ∃ P, P = cutm κ X := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = cutm κ Z := ⟨_, rfl⟩
  rw [← hP] at a1 b1 ⊢
  rw [← hQ] at a2 b2 ⊢
  have e : Y P Q - (1 / 4 : ℝ) • (X + Z) = (1 / 32 : ℝ) • ((P - Q).comp (P - Q)) - (1 / 4 : ℝ) • ((X - P) + (Z - Q)) := by
    unfold Y Xm; module
  have c1 : ‖P - Q‖ ≤ ‖X‖ + ‖Z‖ := (norm_sub_le _ _).trans (add_le_add b1 b2)
  have c2 : ‖(P - Q).comp (P - Q)‖ ≤ (‖X‖ + ‖Z‖) * (‖X‖ + ‖Z‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul c1 c1 (norm_nonneg _) (by positivity))
  have c3 : ‖(X - P) + (Z - Q)‖ ≤ ‖X‖ ^ 2 / κ + ‖Z‖ ^ 2 / κ := (norm_add_le _ _).trans (add_le_add a1 a2)
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 32), norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have d : 0 ≤ ‖X‖ ^ 2 / κ + ‖Z‖ ^ 2 / κ := by positivity
  have g : (1 / κ + 1) * (‖X‖ ^ 2 + ‖Z‖ ^ 2) = ‖X‖ ^ 2 / κ + ‖Z‖ ^ 2 / κ + (‖X‖ ^ 2 + ‖Z‖ ^ 2) := by ring
  rw [g]
  nlinarith [sq_nonneg (‖X‖ - ‖Z‖), sq_nonneg ‖X‖, sq_nonneg ‖Z‖]

end cut

/-! ### The estimates as functions of the errors -/

section estimate

variable {J : Type*} [Fintype J] {B : E →L[ℝ] E} {w : J → E}

/-- **The estimate of one half from the errors `w`** when the errors of the scores are `B (w j)`. -/
noncomputable def samp (B : E →L[ℝ] E) (w : J → E) : E →L[ℝ] E := hest 1 fun j => B (w j)

theorem samp_sym : Sy (samp B w) := fun x y => by
  change ⟪(1 / 2 : ℝ) • est 1 _ x, y⟫ = ⟪x, (1 / 2 : ℝ) • est 1 _ y⟫
  rw [real_inner_smul_left, real_inner_smul_right, est_sym]

theorem samp_nonneg (x : E) : 0 ≤ ⟪samp B w x, x⟫ := by
  change 0 ≤ ⟪(1 / 2 : ℝ) • est 1 _ x, x⟫
  rw [real_inner_smul_left]
  exact mul_nonneg (by norm_num) (est_nonneg _ _ _)

theorem avg_map (B : E →L[ℝ] E) (w : J → E) : avg (fun j => B (w j)) = B (avg w) := by
  rw [avg, avg, _root_.map_smul, map_sum]

theorem avg_neg (w : J → E) : avg (-w) = -avg w := by simp [avg]

theorem avg_le (w : J → E) : ‖avg w‖ ≤ ‖w‖ := by
  rw [avg, norm_smul, norm_inv, Real.norm_natCast]
  rcases Nat.eq_zero_or_pos (Fintype.card J) with h | h
  · rw [h, Nat.cast_zero, inv_zero, zero_mul]; exact norm_nonneg _
  · have h' : (0 : ℝ) < Fintype.card J := by exact_mod_cast h
    rw [inv_mul_le_iff₀ h']
    refine (norm_sum_le_of_le _ fun j _ => norm_le_pi_norm w j).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]

/-- The quadratic form of the estimate: the sample covariance of the vectors `B (w j)` divided by `2 |J|`. -/
theorem samp_form (hN : 2 ≤ Fintype.card J) (a b : E) : ⟪samp B w a, b⟫ =
    (2 * (Fintype.card J * (Fintype.card J - 1)) : ℝ)⁻¹ * ∑ j, ⟪B (w j - avg w), a⟫ * ⟪B (w j - avg w), b⟫ := by
  have h2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have h0 : (0 : ℝ) ≤ Fintype.card J * (Fintype.card J - 1) := by nlinarith
  change ⟪(1 / 2 : ℝ) • est 1 _ a, b⟫ = _
  rw [real_inner_smul_left, est_apply, sum_inner, mul_inv, mul_assoc, mul_sum, mul_sum, mul_sum]
  have r : (1 / √(Fintype.card J * (Fintype.card J - 1) : ℝ)) ^ 2 = (Fintype.card J * (Fintype.card J - 1) : ℝ)⁻¹ := by
    rw [div_pow, one_pow, sq_sqrt h0, one_div]
  refine sum_congr rfl fun j _ => ?_
  rw [qv, avg_map, ← map_sub, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, ← r]
  ring

/-- The estimate does not change with the sign of the errors. -/
theorem samp_neg : samp B (-w) = samp B w := by
  have q : ∀ j, qv 1 (fun j => B ((-w) j)) j = -qv 1 (fun j => B (w j)) j := fun j => by
    rw [qv, qv, avg_map, avg_map, avg_neg, Pi.neg_apply, map_neg, map_neg]; module
  unfold samp hest est
  congr 1
  refine sum_congr rfl fun j _ => ?_
  ext x
  simp only [q, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_neg_left, smul_neg, neg_smul, neg_neg]

/-- The size of the estimate. -/
theorem samp_le [FiniteDimensional ℝ E] (hN : 2 ≤ Fintype.card J) : ‖samp B w‖ ≤ 2 * ‖B‖ ^ 2 * ‖w‖ ^ 2 := by
  have h2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  refine nn_norm (by positivity) samp_sym samp_nonneg fun x => ?_
  have k : ∀ j, ⟪B (w j - avg w), x⟫ * ⟪B (w j - avg w), x⟫ ≤ 4 * (‖B‖ ^ 2 * ‖w‖ ^ 2 * ‖x‖ ^ 2) := fun j => by
    have a : |⟪B (w j - avg w), x⟫| ≤ ‖B‖ * (2 * ‖w‖) * ‖x‖ := by
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((B.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (norm_nonneg _))
      exact (norm_sub_le _ _).trans (by linarith [norm_le_pi_norm w j, avg_le w])
    calc _ = |⟪B (w j - avg w), x⟫| ^ 2 := by rw [sq_abs, sq]
      _ ≤ (‖B‖ * (2 * ‖w‖) * ‖x‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) a 2
      _ = _ := by ring
  have s := sum_le_sum fun j (_ : j ∈ univ) => k j
  rw [sum_const, card_univ, nsmul_eq_mul] at s
  rw [samp_form hN, inv_mul_le_iff₀ (by nlinarith)]
  have p : 0 ≤ Fintype.card J * ((Fintype.card J : ℝ) - 2) * (‖B‖ ^ 2 * ‖w‖ ^ 2 * ‖x‖ ^ 2) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith

variable {s p : E → E} {A : E → E →L[ℝ] E} {σ t h κ : ℝ} {y : E}

/-- The mean of the scores of one half. -/
theorem avg_half [Nonempty J] : avg (half s p A σ t w y) = s y - t • p y + σ • A y (avg w) := by
  have h0 : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold avg half
  rw [sum_add_distrib, sum_const, card_univ, ← smul_sum, ← map_sum, ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, inv_mul_cancel₀ h0,
    one_smul, smul_comm, _root_.map_smul]

/-- **The score at `y` cancels in the estimate.** -/
theorem hest_half [Nonempty J] : hest h (half s p A σ t w y) = (h * σ) ^ 2 • samp (A y) w := by
  have q : ∀ j, qv h (half s p A σ t w y) j = (h * σ) • qv 1 (fun j => A y (w j)) j := fun j => by
    rw [qv, qv, avg_half, avg_map]
    unfold half
    module
  unfold samp hest est
  rw [smul_comm]
  congr 1
  rw [smul_sum]
  refine sum_congr rfl fun j _ => ?_
  ext x
  simp only [q, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_left, smul_smul, _root_.smul_apply]
  congr 1; ring

end estimate

/-! ### The kicks -/

section kicks

variable {J : Type*} [Fintype J] [FiniteDimensional ℝ E] {B : E →L[ℝ] E} {κ r : ℝ}

/-- **The damping of one step** as a function of the errors of the two halves, with `r = (h σ)²`. -/
noncomputable def dmp (κ r : ℝ) (B : E →L[ℝ] E) (w : (J → E) × (J → E)) : E →L[ℝ] E :=
  Y (cutm κ (r • samp B w.1)) (cutm κ (r • samp B w.2))

theorem dmp_neg (w : (J → E) × (J → E)) : dmp κ r B (-w) = dmp κ r B w := by
  unfold dmp; rw [Prod.fst_neg, Prod.snd_neg, samp_neg, samp_neg]

theorem nn_smul (r0 : 0 ≤ r) (w : J → E) (x : E) : 0 ≤ ⟪(r • samp B w) x, x⟫ := by
  rw [_root_.smul_apply, real_inner_smul_left]; exact mul_nonneg r0 (samp_nonneg x)

theorem smul_le (hN : 2 ≤ Fintype.card J) (r0 : 0 ≤ r) {w : J → E} {q : ℝ} (hw : ‖w‖ ≤ q) : ‖r • samp B w‖ ≤ 2 * r * ‖B‖ ^ 2 * q ^ 2 := by
  rw [norm_smul, norm_of_nonneg r0]
  have := mul_le_mul_of_nonneg_left ((samp_le (B := B) hN).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2)
    (by positivity : 0 ≤ 2 * ‖B‖ ^ 2))) r0
  linarith

/-- The size of the damping: it is at most a multiple of `r |w|²`. -/
theorem dmp_small (hN : 2 ≤ Fintype.card J) (κ0 : 0 < κ) (r0 : 0 ≤ r) (w : (J → E) × (J → E)) :
    ‖dmp κ r B w‖ ≤ (1 + κ) * ‖B‖ ^ 2 * r * ‖w‖ ^ 2 := by
  refine (damp_small κ0 (smul_sy samp_sym r) (nn_smul r0 _) (smul_sy samp_sym r) (nn_smul r0 _)).trans ?_
  have a := smul_le (B := B) hN r0 (norm_fst_le w)
  have b := smul_le (B := B) hN r0 (norm_snd_le w)
  have k := mul_le_mul_of_nonneg_left (add_le_add a b) (by positivity : 0 ≤ 1 / 4 + κ / 8)
  refine k.trans ?_
  have : 0 ≤ κ * (‖B‖ ^ 2 * r * ‖w‖ ^ 2) := by positivity
  linarith

/-- The damping never exceeds a number that depends on the cut only. -/
theorem dmp_cap (κ0 : 0 < κ) (r0 : 0 ≤ r) (w : (J → E) × (J → E)) : ‖dmp κ r B w‖ ≤ (κ + κ ^ 2 / 16) / 2 :=
  damp_cap κ0.le (smul_sy samp_sym r) (nn_smul r0 _) (smul_sy samp_sym r) (nn_smul r0 _)

/-- **The damping is a quarter of the sum of the two estimates**, up to terms of the order `r² |w|⁴`. -/
theorem dmp_rest (hN : 2 ≤ Fintype.card J) (κ0 : 0 < κ) (r0 : 0 ≤ r) (w : (J → E) × (J → E)) :
    ‖dmp κ r B w - (r / 4) • (samp B w.1 + samp B w.2)‖ ≤ (1 / κ + 1) * (8 * ‖B‖ ^ 4) * r ^ 2 * ‖w‖ ^ 4 := by
  have k := damp_rest κ0 (smul_sy (samp_sym (B := B) (w := w.1)) r) (nn_smul r0 _) (smul_sy (samp_sym (B := B) (w := w.2)) r) (nn_smul r0 _)
  have e : (r / 4) • (samp B w.1 + samp B w.2) = (1 / 4 : ℝ) • (r • samp B w.1 + r • samp B w.2) := by module
  rw [e]
  refine k.trans ?_
  have a := pow_le_pow_left₀ (norm_nonneg _) (smul_le (B := B) hN r0 (norm_fst_le w)) 2
  have b := pow_le_pow_left₀ (norm_nonneg _) (smul_le (B := B) hN r0 (norm_snd_le w)) 2
  refine (mul_le_mul_of_nonneg_left (add_le_add a b) (by positivity)).trans (le_of_eq ?_)
  ring

omit [FiniteDimensional ℝ E] in
theorem damp2_eq [FiniteDimensional ℝ E] (h : ℝ) (g₁ g₂ : J → E) (v : E) :
    damp2 h κ g₁ g₂ v = v - Y (cutm κ (hest h g₁)) (cutm κ (hest h g₂)) v := by
  change _ = v - (1 / 2 : ℝ) • Xm _ _ v
  rw [Xm_apply]
  simp only [damp2]
  module

variable {γ c t e : ℝ} {s p : E → E} {A : E → E →L[ℝ] E}

/-- **The kick as a function of the errors**: the score at the midpoint, the damping, which is even in the errors, and the mean error, which is odd. -/
theorem gk₁_eq (hN : 2 ≤ Fintype.card J) (z : E × E) (w : ((J → E) × (J → E)) × E) : gk₁ κ c s p A t e z w =
    e ^ 2 • (s (mid (e ^ 2) z) - t • p (mid (e ^ 2) z)) - dmp κ ((e * c) ^ 2) (A (mid (e ^ 2) z)) w.1 z.2 +
      (e * c / 2) • A (mid (e ^ 2) z) (avg w.1.1 + avg w.1.2) := by
  haveI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have r : e ^ 2 * (c / e) = e * c := by
    rcases eq_or_ne e 0 with h | h
    · simp [h]
    · field_simp
  have r' : e * c / 2 = e ^ 2 / 2 * (c / e) := by rw [← r]; ring
  rw [gk₁, damp2_eq, hest_half, hest_half, avg_half, avg_half, r, dmp, map_add, r']
  module

/-- The kick with the refresh. -/
theorem gk₂_eq (z : E × E) (w : ((J → E) × (J → E)) × E) : gk₂ γ κ c s p A t e z w =
    exp (-γ * e ^ 2) • gk₁ κ c s p A t e z w + (exp (-γ * e ^ 2) - 1) • z.2 + √(1 - exp (-2 * γ * e ^ 2)) • w.2 := by
  unfold gk₂; module

/-- The kick without refresh is the kick with refresh at the rate zero. -/
theorem gk₂_zero (z : E × E) (w : ((J → E) × (J → E)) × E) : gk₂ 0 κ c s p A t e z w = gk₁ κ c s p A t e z w := by
  rw [gk₂_eq]; simp

/-! ### Continuity -/

omit [FiniteDimensional ℝ E] in
theorem hest_sym (h : ℝ) (g : J → E) : Sy (hest h g) := fun x y => by
  change ⟪(1 / 2 : ℝ) • est h g x, y⟫ = ⟪x, (1 / 2 : ℝ) • est h g y⟫
  rw [real_inner_smul_left, real_inner_smul_right, est_sym]

/-- The cut estimate is a continuous function of the scores. -/
theorem hest_cont {T : Type*} [TopologicalSpace T] {g : T → J → E} (hg : Continuous g) (h : ℝ) :
    Continuous fun x => cutm κ (hest h (g x)) := by
  refine cutm_cont ?_ fun x => hest_sym h (g x)
  have q : ∀ j, Continuous fun x => qv h (g x) j := fun j => by unfold qv avg; fun_prop
  have k : ∀ j, Continuous fun x => (innerSL ℝ (qv h (g x) j)).smulRight (qv h (g x) j) := fun j =>
    ((StrongDual.smulRightL ℝ E E).continuous.comp ((innerSL ℝ).continuous.comp (q j))).clm_apply (q j)
  exact (continuous_const_smul (1 / 2 : ℝ)).comp (continuous_finsetSum _ fun j _ => k j)

omit [FiniteDimensional ℝ E] in
/-- The estimate is a continuous function of the errors. -/
theorem samp_cont (B : E →L[ℝ] E) : Continuous fun w : J → E => samp B w := by
  have q : ∀ j, Continuous fun w : J → E => qv 1 (fun i => B (w i)) j := fun j => by unfold qv avg; fun_prop
  have k : ∀ j, Continuous fun w : J → E => (innerSL ℝ (qv 1 (fun i => B (w i)) j)).smulRight (qv 1 (fun i => B (w i)) j) := fun j =>
    ((StrongDual.smulRightL ℝ E E).continuous.comp ((innerSL ℝ).continuous.comp (q j))).clm_apply (q j)
  exact (continuous_const_smul (1 / 2 : ℝ)).comp (continuous_finsetSum _ fun j _ => k j)

/-- The damping is a continuous function of the errors. -/
theorem dmp_cont (B : E →L[ℝ] E) : Continuous fun w : (J → E) × (J → E) => dmp κ r B w := by
  have a : Continuous fun w : (J → E) × (J → E) => cutm κ (r • samp B w.1) :=
    cutm_cont (((samp_cont B).comp continuous_fst).const_smul r) fun w => smul_sy samp_sym r
  have b : Continuous fun w : (J → E) × (J → E) => cutm κ (r • samp B w.2) :=
    cutm_cont (((samp_cont B).comp continuous_snd).const_smul r) fun w => smul_sy samp_sym r
  have d := (a.sub b).clm_comp (a.sub b)
  exact (continuous_const_smul (1 / 2 : ℝ)).comp (((continuous_const_smul (1 / 2 : ℝ)).comp (a.add b)).add
    ((continuous_const_smul (1 / 16 : ℝ)).comp d))

theorem damp2_cont {T : Type*} [TopologicalSpace T] {g₁ g₂ : T → J → E} {v : T → E} (h1 : Continuous g₁) (h2 : Continuous g₂)
    (hv : Continuous v) (h : ℝ) : Continuous fun x => damp2 h κ (g₁ x) (g₂ x) (v x) := by
  have a := hest_cont (κ := κ) h1 h
  have b := hest_cont (κ := κ) h2 h
  have d := (a.sub b).clm_comp (a.sub b)
  have y : Continuous fun x => Y (cutm κ (hest h (g₁ x))) (cutm κ (hest h (g₂ x))) :=
    (continuous_const_smul (1 / 2 : ℝ)).comp (((continuous_const_smul (1 / 2 : ℝ)).comp (a.add b)).add
      ((continuous_const_smul (1 / 16 : ℝ)).comp d))
  simp only [damp2_eq]
  exact hv.sub (y.clm_apply hv)

/-- **The kick is a continuous function** of the state and the errors. -/
theorem gk₁_cont (cs : Continuous s) (cp : Continuous p) (cA : Continuous A) :
    Continuous fun q : (E × E) × (((J → E) × (J → E)) × E) => gk₁ κ c s p A t e q.1 q.2 := by
  have y : Continuous fun q : (E × E) × (((J → E) × (J → E)) × E) => mid (e ^ 2) q.1 := by unfold mid; fun_prop
  have a : ∀ f : (((J → E) × (J → E)) × E) → J → E, Continuous f →
      Continuous fun q : (E × E) × (((J → E) × (J → E)) × E) => half s p A (c / e) t (f q.2) (mid (e ^ 2) q.1) := fun f hf => by
    refine continuous_pi fun j => ?_
    have g : Continuous fun q : (E × E) × (((J → E) × (J → E)) × E) => A (mid (e ^ 2) q.1) (f q.2 j) :=
      (cA.comp y).clm_apply ((continuous_apply j).comp (hf.comp continuous_snd))
    have g1 := cs.comp y
    have g2 := cp.comp y
    exact (g1.sub (g2.const_smul t)).add (g.const_smul _)
  have a1 := a (fun w => w.1.1) (by fun_prop)
  have a2 := a (fun w => w.1.2) (by fun_prop)
  have m : ∀ g : (E × E) × (((J → E) × (J → E)) × E) → J → E, Continuous g → Continuous fun q => avg (g q) := fun g hg => by
    unfold avg; fun_prop
  have d := damp2_cont (κ := κ) a1 a2 (v := fun q => q.1.2) (by fun_prop) (e ^ 2)
  unfold gk₁
  exact (d.add (((m _ a1).add (m _ a2)).const_smul _)).sub (by fun_prop)

theorem gk₂_cont (cs : Continuous s) (cp : Continuous p) (cA : Continuous A) :
    Continuous fun q : (E × E) × (((J → E) × (J → E)) × E) => gk₂ γ κ c s p A t e q.1 q.2 := by
  have := gk₁_cont (J := J) (κ := κ) (c := c) (t := t) (e := e) cs cp cA
  unfold gk₂; fun_prop

end kicks

end RTS.LamNormCut
