import RTS.Accuracy.GrowingNoise.GrowthAlgorithm

/-!
# Clipped scores of single-index models (paper: `thm:minibatch`)

`clv ℓ u` shortens the vector `u` to length `ℓ`. For a term `c • a` of a generalized linear model this is a clip of the number
`c`, so that the clipped mean force still has a potential. `prim` is the potential of a clipped derivative.
-/

open MeasureTheory Measure Real Finset
open scoped RealInnerProductSpace

namespace RTS.GrowClip

/-- The clip of a number at `±L`. -/
noncomputable def cl (L c : ℝ) : ℝ := max (-L) (min L c)

theorem cl_cont (L : ℝ) : Continuous (cl L) := continuous_const.max (continuous_const.min continuous_id)

theorem cl_eq {L c : ℝ} (h : |c| ≤ L) : cl L c = c := by
  rw [cl, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

theorem cl_le {L : ℝ} (L0 : 0 ≤ L) (c : ℝ) : |cl L c| ≤ L :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem cl_lip (L c c' : ℝ) : |cl L c - cl L c'| ≤ |c - c'| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

theorem cl_zero {L : ℝ} (L0 : 0 ≤ L) : cl L 0 = 0 := cl_eq (by rwa [abs_zero])

theorem cl_abs {L : ℝ} (L0 : 0 ≤ L) (c : ℝ) : |cl L c| ≤ |c| := by
  have := cl_lip L c 0
  rwa [cl_zero L0, sub_zero, sub_zero] at this

/-- The clip keeps the sign. -/
theorem cl_sign {L : ℝ} (L0 : 0 ≤ L) (c : ℝ) : (0 ≤ c → 0 ≤ cl L c) ∧ (c ≤ 0 → cl L c ≤ 0) := by
  constructor <;> intro h
  · exact le_max_of_le_right (le_min L0 h)
  · exact max_le (by linarith) ((min_le_right _ _).trans h)

theorem cl_inward {L : ℝ} (L0 : 0 ≤ L) {k t c : ℝ} (k0 : 0 ≤ k) (h : -k * |t| ≤ t * c) : -k * |t| ≤ t * cl L c := by
  have a := cl_abs L0 c
  have b := abs_nonneg t
  rcases le_total 0 (t * c) with p | p
  · have : 0 ≤ t * cl L c := by
      rcases le_total 0 t with q | q
      · rcases eq_or_lt_of_le q with r | r
        · rw [← r, zero_mul]
        · exact mul_nonneg q ((cl_sign L0 c).1 (nonneg_of_mul_nonneg_right p r))
      · rcases eq_or_lt_of_le q with r | r
        · rw [r, zero_mul]
        · exact mul_nonneg_of_nonpos_of_nonpos q ((cl_sign L0 c).2 (by nlinarith))
    have : 0 ≤ k * |t| := by positivity
    linarith
  · have e : |t * cl L c| ≤ |t * c| := by rw [abs_mul, abs_mul]; gcongr
    rw [abs_of_nonpos p] at e
    linarith [neg_abs_le (t * cl L c)]

theorem cl_scale {k : ℝ} (hk : 0 < k) (L c : ℝ) : cl (k * L) (k * c) = k * cl L c := by
  rw [cl, cl, ← mul_min_of_nonneg _ _ hk.le, mul_max_of_nonneg _ _ hk.le, mul_neg]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The clip of a vector at the length `ℓ`. -/
noncomputable def clv (ℓ : ℝ) (u : E) : E := min 1 (ℓ / ‖u‖) • u

theorem clv_eq {ℓ : ℝ} {u : E} (h : ‖u‖ ≤ ℓ) : clv ℓ u = u := by
  rcases eq_or_ne u 0 with k | k
  · rw [clv, k, smul_zero]
  · have := norm_pos_iff.mpr k
    rw [clv, min_eq_left ((one_le_div this).mpr h), one_smul]

theorem clv_le {ℓ : ℝ} (h : 0 ≤ ℓ) (u : E) : ‖clv ℓ u‖ ≤ ℓ := by
  rcases eq_or_ne u 0 with k | k
  · rw [clv, k, smul_zero, norm_zero]; exact h
  · have p := norm_pos_iff.mpr k
    rw [clv, norm_smul, norm_of_nonneg (by positivity)]
    calc _ ≤ ℓ / ‖u‖ * ‖u‖ := by gcongr; exact min_le_right _ _
      _ = ℓ := by field_simp

/-- **The clip of a term of a generalized linear model is a clip of its coefficient.** -/
theorem clv_smul {ℓ : ℝ} (h : 0 ≤ ℓ) (c : ℝ) (a : E) : clv ℓ (c • a) = cl (ℓ / ‖a‖) c • a := by
  rcases eq_or_ne a 0 with k | k
  · rw [k, smul_zero, smul_zero, clv, smul_zero]
  have p := norm_pos_iff.mpr k
  have q : 0 ≤ ℓ / ‖a‖ := by positivity
  rcases le_or_gt |c| (ℓ / ‖a‖) with b | b
  · rw [cl_eq b, clv_eq]
    rw [norm_smul, Real.norm_eq_abs]
    exact (le_div_iff₀ p).mp b
  · have c0 : 0 < |c| := q.trans_lt b
    have e : min 1 (ℓ / ‖c • a‖) = ℓ / ‖a‖ / |c| := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm, ← div_div]
      exact min_eq_right ((div_le_one c0).mpr b.le)
    rw [clv, e, smul_smul]
    congr 1
    rcases le_total 0 c with s | s
    · rw [abs_of_nonneg s] at b c0 ⊢
      rw [cl, min_eq_left b.le, max_eq_right (by linarith)]
      field_simp
    · rw [abs_of_nonpos s] at b c0 ⊢
      rw [cl, min_eq_right (by linarith), max_eq_left (by linarith)]
      have : c ≠ 0 := by intro h; rw [h, neg_zero] at c0; exact lt_irrefl _ c0
      field_simp

/-! ### The potential of a scalar force -/

/-- The primitive of `q` that vanishes at the origin. -/
noncomputable def prim (q : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, q u

theorem prim_zero (q : ℝ → ℝ) : prim q 0 = 0 := intervalIntegral.integral_same

variable {q : ℝ → ℝ} (hq : Continuous q)
include hq

theorem prim_add (t e : ℝ) : prim q (t + e) = prim q t + ∫ u in t..(t + e), q u :=
  (intervalIntegral.integral_add_adjacent_intervals (hq.intervalIntegrable _ _) (hq.intervalIntegrable _ _)).symm

/-- The potential along a step. -/
theorem prim_step {M : ℝ} (hM : ∀ t t', |q t - q t'| ≤ M * |t - t'|) (t e : ℝ) : |prim q (t + e) - (prim q t + q t * e)| ≤ M *
    e ^ 2 := by
  have M0 : 0 ≤ M := by have := (abs_nonneg _).trans (hM 1 0); simpa using this
  have i : ∫ u in t..(t + e), (q u - q t) = (∫ u in t..(t + e), q u) - q t * e := by
    rw [intervalIntegral.integral_sub (hq.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const]
    simp [mul_comm]
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + e) (f := fun u => q u - q t) (C := M * |e|)
      fun u hu => by
    refine (hM u t).trans (mul_le_mul_of_nonneg_left ?_ M0)
    rcases le_total 0 e with k | k
    · rw [Set.uIoc_of_le (by linarith)] at hu
      rw [abs_of_nonneg k, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
    · rw [Set.uIoc_of_ge (by linarith)] at hu
      rw [abs_of_nonpos k, abs_of_nonpos (by linarith [hu.2])]; linarith [hu.1]
  rw [i, Real.norm_eq_abs, add_sub_cancel_left] at b
  rw [prim_add hq]
  calc _ = |(∫ u in t..(t + e), q u) - q t * e| := by congr 1; ring
    _ ≤ _ := b
    _ = M * e ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

theorem prim_cont {M : ℝ} (hM : ∀ t t', |q t - q t'| ≤ M * |t - t'|) : Continuous (prim q) :=
  intervalIntegral.continuous_primitive (fun _ _ => hq.intervalIntegrable _ _) 0

theorem prim_lower {k : ℝ} (hk : ∀ t, -k * |t| ≤ t * q t) (t : ℝ) : -k * |t| ≤ prim q t := by
  rcases le_total 0 t with s | s
  · have : ∫ _u in (0 : ℝ)..t, -k ≤ prim q t := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo s (continuous_const.intervalIntegrable _ _)
          (hq.intervalIntegrable _ _) fun u hu => ?_
      have := hk u
      rw [abs_of_pos hu.1] at this
      nlinarith [hu.1]
    rw [intervalIntegral.integral_const] at this
    rw [abs_of_nonneg s]
    simpa [mul_comm] using this
  · have : prim q t = -∫ u in t..(0 : ℝ), q u := by rw [prim, intervalIntegral.integral_symm]
    have b : ∫ u in t..(0 : ℝ), q u ≤ ∫ _u in t..(0 : ℝ), k := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo s (hq.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun u hu => ?_
      have := hk u
      rw [abs_of_neg hu.2] at this
      nlinarith [hu.2]
    rw [intervalIntegral.integral_const] at b
    rw [this, abs_of_nonpos s]
    simp only [zero_sub, smul_eq_mul] at b
    linarith

end RTS.GrowClip
