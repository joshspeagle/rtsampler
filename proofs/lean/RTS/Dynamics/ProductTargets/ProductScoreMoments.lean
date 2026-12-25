import Mathlib

/-!
# One coordinate of a product target (paper: `thm:product`)

`Pot L s s1 s2 s3 M`: a potential with derivatives `L' = -s`, `s' = s1`, … bounded by `M` from the second on.
The score has a Gaussian moment, `∫ exp (ε s²) exp (-L) < ∞`, and `∫ (f' + f s) exp (-L) = 0`.
-/

open MeasureTheory Measure Real Set
open scoped ENNReal

namespace RTS.ScoreMoments

structure Pot (L s s1 s2 s3 : ℝ → ℝ) (M : ℝ) : Prop where
  M1 : 1 ≤ M
  d0 : ∀ x, HasDerivAt L (-s x) x
  d1 : ∀ x, HasDerivAt s (s1 x) x
  d2 : ∀ x, HasDerivAt s1 (s2 x) x
  d3 : ∀ x, HasDerivAt s2 (s3 x) x
  b1 : ∀ x, |s1 x| ≤ M
  b2 : ∀ x, |s2 x| ≤ M
  b3 : ∀ x, |s3 x| ≤ M
  l3 : ∀ x y, |s3 x - s3 y| ≤ M * |x - y|
  int : Integrable fun x => exp (-L x)

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ}

theorem lip_of_deriv {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) (b : ∀ x, |f' x| ≤ M) (x y : ℝ) :
    |f x - f y| ≤ M * |x - y| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (fun x _ => (h x).hasDerivWithinAt)
    (fun x _ => b x) convex_univ (mem_univ y) (mem_univ x)
  simpa using this

namespace Pot

theorem M0 (P : Pot L s s1 s2 s3 M) : 0 < M := by linarith [P.M1]
theorem lip (P : Pot L s s1 s2 s3 M) (x y : ℝ) : |s x - s y| ≤ M * |x - y| := lip_of_deriv P.d1 P.b1 x y
theorem lip1 (P : Pot L s s1 s2 s3 M) (x y : ℝ) : |s1 x - s1 y| ≤ M * |x - y| := lip_of_deriv P.d2 P.b2 x y
theorem lip2 (P : Pot L s s1 s2 s3 M) (x y : ℝ) : |s2 x - s2 y| ≤ M * |x - y| := lip_of_deriv P.d3 P.b3 x y
theorem cL (P : Pot L s s1 s2 s3 M) : Continuous L := continuous_iff_continuousAt.mpr fun x => (P.d0 x).continuousAt
theorem cs (P : Pot L s s1 s2 s3 M) : Continuous s := continuous_iff_continuousAt.mpr fun x => (P.d1 x).continuousAt
theorem c1 (P : Pot L s s1 s2 s3 M) : Continuous s1 := continuous_iff_continuousAt.mpr fun x => (P.d2 x).continuousAt
theorem c2 (P : Pot L s s1 s2 s3 M) : Continuous s2 := continuous_iff_continuousAt.mpr fun x => (P.d3 x).continuousAt

/-- The descent bound `L (x + d) ≤ L x - s x d + M d²/2`. -/
theorem descent (P : Pot L s s1 s2 s3 M) (x d : ℝ) : |L (x + d) - L x + s x * d| ≤ M * d ^ 2 := by
  have h : ∀ y, HasDerivAt (fun y => L y + s x * y) (-s y + s x) y := fun y => by
    have := (P.d0 y).fun_add ((hasDerivAt_id' y).const_mul (s x))
    rwa [mul_one] at this
  have b := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := uIcc x (x + d)) (C := M * |d|)
    (fun y _ => (h y).hasDerivWithinAt) (fun y hy => by
      rw [norm_eq_abs, show -s y + s x = s x - s y by ring]
      refine (P.lip x y).trans ?_
      have : |x - y| ≤ |d| := by
        have := abs_sub_left_of_mem_uIcc hy
        rw [abs_sub_comm] at this
        simpa using this
      exact mul_le_mul_of_nonneg_left this P.M0.le) (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
  rw [norm_eq_abs, norm_eq_abs] at b
  have e : L (x + d) + s x * (x + d) - (L x + s x * x) = L (x + d) - L x + s x * d := by ring
  rw [e, add_sub_cancel_left] at b
  calc _ ≤ _ := b
    _ = M * |d| ^ 2 := by ring
    _ = _ := by rw [sq_abs]

/-- **The Gaussian moment of the score.** -/
theorem exp_moment (P : Pot L s s1 s2 s3 M) :
    Integrable fun x => exp (1 / (8 * M) * s x ^ 2) * exp (-L x) := by
  have M0 := P.M0
  obtain ⟨a, ha⟩ : ∃ a, a = 1 / (4 * M) := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  have aM : a * M = 1 / 4 := by rw [ha]; field_simp
  let φ : ℝ → ℝ := fun x => x + a * s x
  have dφ : ∀ x, HasDerivAt φ (1 + a * s1 x) x := fun x => (hasDerivAt_id x).add ((P.d1 x).const_mul a)
  have as1 : ∀ x, |a * s1 x| ≤ 1 / 4 := fun x => by
    rw [abs_mul, abs_of_pos a0, ← aM]; exact mul_le_mul_of_nonneg_left (P.b1 x) a0.le
  have pos : ∀ x, 3 / 4 ≤ 1 + a * s1 x := fun x => by linarith [(abs_le.mp (as1 x)).1]
  have inj : Function.Injective φ := (strictMono_of_deriv_pos fun x => by
    rw [(dφ x).deriv]; linarith [pos x]).injective
  have key : IntegrableOn (fun x => |1 + a * s1 x| • exp (-L (φ x))) univ :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ (fun x _ => (dφ x).hasDerivWithinAt)
      inj.injOn (fun y => exp (-L y))).mp P.int.integrableOn
  rw [integrableOn_univ] at key
  refine (key.const_mul (4 / 3)).mono' (by have := P.cs; have := P.cL; fun_prop) (.of_forall fun x => ?_)
  rw [norm_eq_abs, abs_of_pos (by positivity), ← exp_add, smul_eq_mul, abs_of_nonneg (by linarith [pos x])]
  have d := (abs_le.mp (P.descent x (a * s x))).2
  have e : exp (1 / (8 * M) * s x ^ 2 + -L x) ≤ exp (-L (φ x)) := by
    refine exp_le_exp.mpr ?_
    simp only [φ]
    have q : 1 / (8 * M) = a / 2 := by rw [ha]; field_simp; norm_num
    have q2 : M * (a * s x) ^ 2 = a / 4 * s x ^ 2 := by
      calc _ = (a * M) * a * s x ^ 2 := by ring
        _ = _ := by rw [aM]; ring
    rw [q2] at d
    rw [q]
    nlinarith [mul_nonneg a0.le (sq_nonneg (s x))]
  calc _ ≤ exp (-L (φ x)) := e
    _ = 4 / 3 * (3 / 4 * exp (-L (φ x))) := by ring
    _ ≤ _ := by gcongr; exact pos x

/-- Powers of the score are integrable. -/
theorem pow_int (P : Pot L s s1 s2 s3 M) (k : ℕ) : Integrable fun x => (1 + |s x|) ^ k * exp (-L x) := by
  have M0 := P.M0
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 / (8 * M) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  -- a polynomial against an exponential of the square
  obtain ⟨C, hC⟩ : ∃ C, ∀ t : ℝ, 0 ≤ t → (1 + t) ^ k ≤ C * exp (ε * t ^ 2) := by
    refine ⟨k.factorial * exp (1 + 1 / ε), fun t ht => ?_⟩
    have a := pow_div_factorial_le_exp (1 + t) (by positivity) k
    rw [div_le_iff₀ (by positivity)] at a
    refine a.trans ?_
    rw [mul_comm, mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    have : 0 ≤ (ε * t - 1) ^ 2 / ε := by positivity
    have e : (ε * t - 1) ^ 2 / ε = ε * t ^ 2 - 2 * t + 1 / ε := by field_simp; ring
    rw [e] at this
    linarith
  have hE := P.exp_moment
  rw [← hε] at hE
  refine (hE.const_mul C).mono' (by have := P.cs; have := P.cL; fun_prop) (.of_forall fun x => ?_)
  rw [norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc]
  gcongr
  have := hC |s x| (abs_nonneg _)
  rwa [sq_abs] at this

/-- Integration by parts. -/
theorem ibp (P : Pot L s s1 s2 s3 M) {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (mf : Measurable f') {C : ℝ}
    {k : ℕ} (b : ∀ x, |f x| ≤ C * (1 + |s x|) ^ k) (b' : ∀ x, |f' x| ≤ C * (1 + |s x|) ^ k) :
    ∫ x, (f' x + f x * s x) * exp (-L x) = 0 := by
  have C0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (b 0)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have h : ∀ x, HasDerivAt (fun x => f x * exp (-L x)) ((f' x + f x * s x) * exp (-L x)) x := fun x => by
    have := (hf x).fun_mul (P.d0 x).fun_neg.exp
    convert this using 1
    ring
  refine integral_eq_zero_of_hasDerivAt_of_integrable h ?_ ?_
  · refine ((P.pow_int (k + 1)).const_mul (2 * C)).mono' (by have := P.cs; have := P.cL; fun_prop)
      (.of_forall fun x => ?_)
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _), ← mul_assoc]
    gcongr
    have s0 := abs_nonneg (s x)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    calc _ ≤ C * (1 + |s x|) ^ k + C * (1 + |s x|) ^ k * |s x| := by gcongr; exacts [b' x, b x]
      _ = C * (1 + |s x|) ^ (k + 1) := by ring
      _ ≤ _ := by gcongr; linarith
  · refine ((P.pow_int k).const_mul C).mono' (by have := P.cL; fun_prop) (.of_forall fun x => ?_)
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _), ← mul_assoc]
    gcongr
    exact b x

/-- `E s = 0` and `E s² = -E s'`. -/
theorem score_sq (P : Pot L s s1 s2 s3 M) :
    ∫ x, s x * exp (-L x) = 0 ∧ ∫ x, (s1 x + s x * s x) * exp (-L x) = 0 := by
  have M0 := P.M0
  have M1 := P.M1
  constructor
  · have := P.ibp (f := fun _ => 1) (f' := fun _ => 0) (fun x => hasDerivAt_const x 1) measurable_const (C := 1)
      (k := 0) (by simp) (by simp)
    simpa using this
  · refine P.ibp (f := s) (f' := s1) P.d1 P.c1.measurable (C := M) (k := 1) (fun x => ?_) fun x => ?_
    · have := abs_nonneg (s x); rw [pow_one]; nlinarith
    · have := abs_nonneg (s x); rw [pow_one]; nlinarith [P.b1 x]

end Pot

end RTS.ScoreMoments
