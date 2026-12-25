import RTS.Optimality.BoundAttained.NormalErrorLaw

/-!
# Moments of a kick from its even and its odd part (paper: `thm:optimal`)

A kick is `u + n`, where `u` is an even and `n` an odd function of the errors `w` of one step. The law of the errors is symmetric. Therefore products with an odd
number of factors `n` have mean zero, and the moments of `u + n` follow from pathwise bounds of `u` and `n`:
* `mean_le`: the mean is the mean of `u`, of the order `e²`.
* `sq_le`: the second moments are those of `n`, up to `|u|² = O(e⁴)`.
* `cube_le`: the third moments contain `u` three times, or `u` once and `n` twice. Both are `O(e⁴)`.
* `kickM_of`: a kick with such a split satisfies all conditions of `KickM`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.LamNormMom

open LamDefs LamNormLaw
open ChainStep (mid)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J]

/-! ### Polynomial moments of the errors -/

/-- The sixth moment `E (1 + |w|²)³` of the errors of one step. -/
noncomputable def Q3 (J E : Type*) [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] : ℝ := ∫ w, (1 + ‖w‖ ^ 2) ^ 3 ∂noise J E

theorem norm_meas : Measurable fun w : ((J → E) × (J → E)) × E => ‖w‖ := by
  have b : BorelSpace (((J → E) × (J → E)) × E) := inferInstance
  exact continuous_norm.measurable

theorem int_cube : Integrable (fun w => (1 + ‖w‖ ^ 2) ^ 3) (noise J E) := by
  obtain ⟨l, l0, h⟩ := exp_sq J E
  have m : Measurable fun w : ((J → E) × (J → E)) × E => ‖w‖ := norm_meas
  have i : Integrable (fun w => exp (l * ‖w‖ ^ 2)) (noise J E) :=
    ⟨(by fun_prop : Measurable fun w : ((J → E) × (J → E)) × E => exp (l * ‖w‖ ^ 2)).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun w => (exp_pos _).le)]; exact h⟩
  refine (i.const_mul (6 * exp l / l ^ 3)).mono' (by fun_prop : Measurable fun w : ((J → E) × (J → E)) × E =>
    (1 + ‖w‖ ^ 2) ^ 3).aestronglyMeasurable (.of_forall fun w => ?_)
  rw [norm_of_nonneg (by positivity)]
  have k := pow_div_factorial_le_exp (x := l * (1 + ‖w‖ ^ 2)) (by positivity) 3
  have e : exp (l * (1 + ‖w‖ ^ 2)) = exp l * exp (l * ‖w‖ ^ 2) := by rw [← exp_add]; ring_nf
  have f6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [e, f6, div_le_iff₀ (by norm_num)] at k
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

theorem Q3_nonneg : 0 ≤ Q3 J E := integral_nonneg fun w => by positivity

/-- A function that is at most `C (1 + |w|²)³` is integrable, and its mean is at most `C` times the sixth moment. -/
theorem dom {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {f : ((J → E) × (J → E)) × E → F} (mf : Measurable f) {C : ℝ} (h : ∀ w, ‖f w‖ ≤ C * (1 + ‖w‖ ^ 2) ^ 3) :
    Integrable f (noise J E) ∧ ‖∫ w, f w ∂noise J E‖ ≤ C * Q3 J E := by
  refine ⟨(int_cube.const_mul C).mono' mf.aestronglyMeasurable (.of_forall h), ?_⟩
  refine (norm_integral_le_of_norm_le (int_cube.const_mul C) (.of_forall h)).trans (le_of_eq ?_)
  rw [integral_const_mul, Q3]

/-! ### The split -/

/-- **The split of a kick** into an even part `u` and an odd part `n`. `N` is the size of the state, `e²` the step, `e² m` the mean and `2 e² M` the covariance, both up
to `O(e⁴)`. -/
structure Split (u n : ((J → E) × (J → E)) × E → E) (e N R : ℝ) (m : E) (M : E →L[ℝ] E) : Prop where
  mu : Measurable u
  mn : Measurable n
  even : ∀ w, u (-w) = u w
  odd : ∀ w, n (-w) = -n w
  u1 : ∀ w, ‖u w‖ ≤ R * (e ^ 2 * (1 + ‖w‖ ^ 2) * N)
  u2 : ∀ w, ‖u w‖ ≤ R * N
  n1 : ∀ w, ‖n w‖ ≤ R * (e * ‖w‖)
  mean : ‖∫ w, u w ∂noise J E - e ^ 2 • m‖ ≤ R * e ^ 4 * N
  cov : ∀ a b, |∫ w, ⟪n w, a⟫ * ⟪n w, b⟫ ∂noise J E - 2 * e ^ 2 * ⟪a, M b⟫| ≤ R * e ^ 4 * (‖a‖ * ‖b‖)

/-- Products of two components of functions of the size `1 + |w|²` are integrable. -/
theorem int_two {f g : ((J → E) × (J → E)) × E → E} (mf : Measurable f) (mg : Measurable g) {F G : ℝ} (F0 : 0 ≤ F)
    (hf : ∀ w, ‖f w‖ ≤ F * (1 + ‖w‖ ^ 2)) (hg : ∀ w, ‖g w‖ ≤ G * (1 + ‖w‖ ^ 2)) (a b : E) :
    Integrable (fun w => ⟪f w, a⟫ * ⟪g w, b⟫) (noise J E) := by
  refine (dom (C := F * G * (‖a‖ * ‖b‖)) (by fun_prop) fun w => ?_).1
  have q1 : 1 ≤ 1 + ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have G0 : 0 ≤ G := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hg w)) (by linarith)
  rw [norm_mul]
  calc ‖⟪f w, a⟫‖ * ‖⟪g w, b⟫‖ ≤ (F * (1 + ‖w‖ ^ 2) * ‖a‖) * (G * (1 + ‖w‖ ^ 2) * ‖b‖) :=
        mul_le_mul ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hf w) (norm_nonneg _)))
          ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hg w) (norm_nonneg _))) (norm_nonneg _) (by positivity)
    _ = F * G * (‖a‖ * ‖b‖) * (1 + ‖w‖ ^ 2) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1 (by norm_num)) (by positivity)

/-- Products of three components of functions of the size `1 + |w|²` are integrable. -/
theorem int_three {f g h : ((J → E) × (J → E)) × E → E} (mf : Measurable f) (mg : Measurable g) (mh : Measurable h) {F G H : ℝ} (F0 : 0 ≤ F)
    (G0 : 0 ≤ G) (hf : ∀ w, ‖f w‖ ≤ F * (1 + ‖w‖ ^ 2)) (hg : ∀ w, ‖g w‖ ≤ G * (1 + ‖w‖ ^ 2)) (hh : ∀ w, ‖h w‖ ≤ H * (1 + ‖w‖ ^ 2))
    (a b c : E) : Integrable (fun w => ⟪f w, a⟫ * ⟪g w, b⟫ * ⟪h w, c⟫) (noise J E) := by
  refine (dom (C := F * G * H * (‖a‖ * ‖b‖ * ‖c‖)) (by fun_prop) fun w => ?_).1
  rw [norm_mul, norm_mul]
  calc ‖⟪f w, a⟫‖ * ‖⟪g w, b⟫‖ * ‖⟪h w, c⟫‖
      ≤ (F * (1 + ‖w‖ ^ 2) * ‖a‖) * (G * (1 + ‖w‖ ^ 2) * ‖b‖) * (H * (1 + ‖w‖ ^ 2) * ‖c‖) :=
        mul_le_mul (mul_le_mul ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hf w) (norm_nonneg _)))
          ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hg w) (norm_nonneg _))) (norm_nonneg _) (by positivity))
          ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hh w) (norm_nonneg _))) (norm_nonneg _) (by positivity)
    _ = _ := by ring

section split

variable {u n : ((J → E) × (J → E)) × E → E} {e N R : ℝ} {m : E} {M : E →L[ℝ] E}

theorem u_dom (H : Split u n e N R m M) (R0 : 0 ≤ R) (N1 : 1 ≤ N) (w : ((J → E) × (J → E)) × E) : ‖u w‖ ≤ R * N * (1 + ‖w‖ ^ 2) :=
  (H.u2 w).trans (le_mul_of_one_le_right (by positivity) (by nlinarith [norm_nonneg w]))

theorem n_dom (H : Split u n e N R m M) (R0 : 0 ≤ R) (e0 : 0 < e) (w : ((J → E) × (J → E)) × E) : ‖n w‖ ≤ R * e * (1 + ‖w‖ ^ 2) := by
  refine (H.n1 w).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖w‖ - 1)]) e0.le) R0

/-- The mean of the kick is the mean of its even part. -/
theorem mean_eq (H : Split u n e N R m M) (R0 : 0 ≤ R) (e0 : 0 < e) (N1 : 1 ≤ N) : ∫ w, u w + n w ∂noise J E = ∫ w, u w ∂noise J E := by
  have q : ∀ (w : ((J → E) × (J → E)) × E) {C : ℝ}, 0 ≤ C → C * (1 + ‖w‖ ^ 2) ≤ C * (1 + ‖w‖ ^ 2) ^ 3 := fun w C C0 =>
    mul_le_mul_of_nonneg_left (le_self_pow₀ (by nlinarith [norm_nonneg w]) (by norm_num)) C0
  rw [integral_add (dom H.mu fun w => (u_dom H R0 N1 w).trans (q w (by positivity))).1
    (dom H.mn fun w => (n_dom H R0 e0 w).trans (q w (by positivity))).1, odd_zero H.odd, add_zero]

theorem mean_le (H : Split u n e N R m M) (R0 : 0 ≤ R) (e0 : 0 < e) (N1 : 1 ≤ N) :
    ‖∫ w, u w + n w ∂noise J E‖ ≤ R * Q3 J E * e ^ 2 * N := by
  rw [mean_eq H R0 e0 N1]
  refine (dom (C := R * (e ^ 2 * N)) H.mu fun w => (H.u1 w).trans ?_).2.trans (le_of_eq (by ring))
  have := mul_le_mul_of_nonneg_left (le_self_pow₀ (by nlinarith [norm_nonneg w] : 1 ≤ 1 + ‖w‖ ^ 2) (by norm_num : 3 ≠ 0))
    (by positivity : 0 ≤ R * (e ^ 2 * N))
  linarith

/-- **Second moments.** The mixed products are odd, and the products of two even factors are `O(e⁴)`. -/
theorem sq_le (H : Split u n e N R m M) (R0 : 0 ≤ R) (e0 : 0 < e) (N1 : 1 ≤ N) (a b : E) :
    |∫ w, ⟪u w + n w, a⟫ * ⟪u w + n w, b⟫ ∂noise J E - 2 * e ^ 2 * ⟪a, M b⟫| ≤ (R ^ 2 * Q3 J E + R) * e ^ 4 * N ^ 2 * (‖a‖ * ‖b‖) := by
  have mu := H.mu
  have mn := H.mn
  have hu := u_dom H R0 N1
  have hn := n_dom H R0 e0
  have i1 := int_two mu mu (by positivity) hu hu a b
  have i2 := int_two mn mn (by positivity) hn hn a b
  have i3 := (int_two mu mn (by positivity) hu hn a b).add (int_two mn mu (by positivity) hn hu a b)
  have o : ∫ w, (⟪u w, a⟫ * ⟪n w, b⟫ + ⟪n w, a⟫ * ⟪u w, b⟫) ∂noise J E = 0 := odd_zero fun w => by
    rw [H.even, H.odd, inner_neg_left, inner_neg_left]; ring
  have k : ∀ w, ⟪u w + n w, a⟫ * ⟪u w + n w, b⟫ = ⟪u w, a⟫ * ⟪u w, b⟫ + ⟪n w, a⟫ * ⟪n w, b⟫ + (⟪u w, a⟫ * ⟪n w, b⟫ + ⟪n w, a⟫ * ⟪u w, b⟫) :=
    fun w => by rw [inner_add_left, inner_add_left]; ring
  have i4 : Integrable (fun w => ⟪u w, a⟫ * ⟪u w, b⟫ + ⟪n w, a⟫ * ⟪n w, b⟫) (noise J E) := i1.add i2
  have i5 : Integrable (fun w => ⟪u w, a⟫ * ⟪n w, b⟫ + ⟪n w, a⟫ * ⟪u w, b⟫) (noise J E) := i3
  simp only [k]
  rw [integral_add i4 i5, integral_add i1 i2, o, add_zero, add_sub_assoc]
  have h1 : |∫ w, ⟪u w, a⟫ * ⟪u w, b⟫ ∂noise J E| ≤ R ^ 2 * (e ^ 4 * N ^ 2) * (‖a‖ * ‖b‖) * Q3 J E := by
    refine (dom (f := fun w => ⟪u w, a⟫ * ⟪u w, b⟫) (by fun_prop) fun w => ?_).2
    have q1 : 1 ≤ 1 + ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    rw [norm_mul]
    calc ‖⟪u w, a⟫‖ * ‖⟪u w, b⟫‖ ≤ (R * (e ^ 2 * (1 + ‖w‖ ^ 2) * N) * ‖a‖) * (R * (e ^ 2 * (1 + ‖w‖ ^ 2) * N) * ‖b‖) :=
          mul_le_mul ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (H.u1 w) (norm_nonneg _)))
            ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (H.u1 w) (norm_nonneg _))) (norm_nonneg _) (by positivity)
      _ = R ^ 2 * (e ^ 4 * N ^ 2) * (‖a‖ * ‖b‖) * (1 + ‖w‖ ^ 2) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1 (by norm_num)) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add h1 (H.cov a b)).trans ?_)
  have h2 : R * e ^ 4 * (‖a‖ * ‖b‖) ≤ R * e ^ 4 * (‖a‖ * ‖b‖) * N ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ N1)
  linarith

/-- **Third moments.** Only products with three even factors, or with one even and two odd factors, have a mean different from zero. -/
theorem cube_le (H : Split u n e N R m M) (R0 : 0 ≤ R) (e0 : 0 < e) (N1 : 1 ≤ N) (a b c : E) :
    |∫ w, ⟪u w + n w, a⟫ * ⟪u w + n w, b⟫ * ⟪u w + n w, c⟫ ∂noise J E| ≤ 4 * R ^ 3 * Q3 J E * e ^ 4 * N ^ 3 * (‖a‖ * ‖b‖ * ‖c‖) := by
  have mu := H.mu
  have mn := H.mn
  have hu := u_dom H R0 N1
  have hn := n_dom H R0 e0
  have r1 : 0 ≤ R * N := by positivity
  have r2 : 0 ≤ R * e := by positivity
  have i1 : Integrable (fun w => ⟪u w, a⟫ * ⟪u w, b⟫ * ⟪u w, c⟫ + ⟪u w, a⟫ * ⟪n w, b⟫ * ⟪n w, c⟫ + ⟪n w, a⟫ * ⟪u w, b⟫ * ⟪n w, c⟫ +
      ⟪n w, a⟫ * ⟪n w, b⟫ * ⟪u w, c⟫) (noise J E) :=
    (((int_three mu mu mu r1 r1 hu hu hu a b c).add (int_three mu mn mn r1 r2 hu hn hn a b c)).add
      (int_three mn mu mn r2 r1 hn hu hn a b c)).add (int_three mn mn mu r2 r2 hn hn hu a b c)
  have i2 : Integrable (fun w => ⟪n w, a⟫ * ⟪n w, b⟫ * ⟪n w, c⟫ + ⟪n w, a⟫ * ⟪u w, b⟫ * ⟪u w, c⟫ + ⟪u w, a⟫ * ⟪n w, b⟫ * ⟪u w, c⟫ +
      ⟪u w, a⟫ * ⟪u w, b⟫ * ⟪n w, c⟫) (noise J E) :=
    (((int_three mn mn mn r2 r2 hn hn hn a b c).add (int_three mn mu mu r2 r1 hn hu hu a b c)).add
      (int_three mu mn mu r1 r2 hu hn hu a b c)).add (int_three mu mu mn r1 r1 hu hu hn a b c)
  have o : ∫ w, (⟪n w, a⟫ * ⟪n w, b⟫ * ⟪n w, c⟫ + ⟪n w, a⟫ * ⟪u w, b⟫ * ⟪u w, c⟫ + ⟪u w, a⟫ * ⟪n w, b⟫ * ⟪u w, c⟫ +
      ⟪u w, a⟫ * ⟪u w, b⟫ * ⟪n w, c⟫) ∂noise J E = 0 := odd_zero fun w => by
    rw [H.even, H.odd, inner_neg_left, inner_neg_left, inner_neg_left]; ring
  have k : ∀ w, ⟪u w + n w, a⟫ * ⟪u w + n w, b⟫ * ⟪u w + n w, c⟫ =
      (⟪u w, a⟫ * ⟪u w, b⟫ * ⟪u w, c⟫ + ⟪u w, a⟫ * ⟪n w, b⟫ * ⟪n w, c⟫ + ⟪n w, a⟫ * ⟪u w, b⟫ * ⟪n w, c⟫ + ⟪n w, a⟫ * ⟪n w, b⟫ * ⟪u w, c⟫) +
      (⟪n w, a⟫ * ⟪n w, b⟫ * ⟪n w, c⟫ + ⟪n w, a⟫ * ⟪u w, b⟫ * ⟪u w, c⟫ + ⟪u w, a⟫ * ⟪n w, b⟫ * ⟪u w, c⟫ + ⟪u w, a⟫ * ⟪u w, b⟫ * ⟪n w, c⟫) :=
    fun w => by rw [inner_add_left, inner_add_left, inner_add_left]; ring
  simp only [k]
  rw [integral_add i1 i2, o, add_zero]
  refine (dom (f := fun w => ⟪u w, a⟫ * ⟪u w, b⟫ * ⟪u w, c⟫ + ⟪u w, a⟫ * ⟪n w, b⟫ * ⟪n w, c⟫ + ⟪n w, a⟫ * ⟪u w, b⟫ * ⟪n w, c⟫ +
    ⟪n w, a⟫ * ⟪n w, b⟫ * ⟪u w, c⟫) (C := 4 * (R ^ 3 * (e ^ 4 * N ^ 3) * (‖a‖ * ‖b‖ * ‖c‖))) (by fun_prop) fun w => ?_).2.trans
    (le_of_eq (by ring))
  have q1 : 1 ≤ 1 + ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have p : ∀ x y v : E, ‖⟪x, a⟫ * ⟪y, b⟫ * ⟪v, c⟫‖ ≤ ‖x‖ * ‖y‖ * ‖v‖ * (‖a‖ * ‖b‖ * ‖c‖) := fun x y v => by
    rw [norm_mul, norm_mul]
    refine (mul_le_mul (mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity)) (norm_inner_le_norm _ _)
      (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have A0 : 0 ≤ ‖a‖ * ‖b‖ * ‖c‖ := by positivity
  have q2 : R ^ 3 * (e ^ 4 * N ^ 3) * (1 + ‖w‖ ^ 2) ^ 2 ≤ R ^ 3 * (e ^ 4 * N ^ 3) * (1 + ‖w‖ ^ 2) ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1 (by norm_num)) (by positivity)
  have uuu : ‖u w‖ * ‖u w‖ * ‖u w‖ ≤ R ^ 3 * (e ^ 4 * N ^ 3) * (1 + ‖w‖ ^ 2) ^ 3 := by
    refine (mul_le_mul (mul_le_mul (H.u1 w) (H.u1 w) (norm_nonneg _) (by positivity)) (H.u2 w) (norm_nonneg _) (by positivity)).trans ?_
    linarith
  have unn : ‖u w‖ * (‖n w‖ * ‖n w‖) ≤ R ^ 3 * (e ^ 4 * N ^ 3) * (1 + ‖w‖ ^ 2) ^ 3 := by
    refine (mul_le_mul (H.u1 w) (mul_le_mul (H.n1 w) (H.n1 w) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans ?_
    have h1 : R ^ 3 * e ^ 4 * (1 + ‖w‖ ^ 2) * (‖w‖ ^ 2 * N) ≤ R ^ 3 * e ^ 4 * (1 + ‖w‖ ^ 2) * ((1 + ‖w‖ ^ 2) * N ^ 3) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (le_self_pow₀ N1 (by norm_num)) (by linarith) (by linarith)) (by positivity)
    linarith
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (p _ _ _) (p _ _ _)))
    (p _ _ _))) (p _ _ _)).trans ?_)
  have h1 := mul_le_mul_of_nonneg_right uuu A0
  have h2 := mul_le_mul_of_nonneg_right unn A0
  linarith

end split

/-- **A kick with an even and an odd part satisfies all conditions of `KickM`**, with `q w = |w|` and `e₀ = 1`. -/
theorem kickM_of {r₁ r₂ : ℝ → ℝ → E × E → ((J → E) × (J → E)) × E → E} {s p : E → E} {G : E → E →L[ℝ] E} {R : ℝ} (R0 : 0 ≤ R)
    (m₁ : ∀ t e, Measurable fun q : (E × E) × (((J → E) × (J → E)) × E) => r₁ t e q.1 q.2)
    (m₂ : ∀ t e, Measurable fun q : (E × E) × (((J → E) × (J → E)) × E) => r₂ t e q.1 q.2)
    (h₁ : ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ 1 → ∀ z, ∃ u n m M, (∀ w, r₁ t e z w = u w + n w) ∧ Split u n e (√(1 + ‖z‖ ^ 2)) R m M)
    (h₂ : ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ 1 → ∀ z, ∃ u n, (∀ w, r₂ t e z w = u w + n w) ∧ Split u n e (√(1 + ‖z‖ ^ 2)) R
      (s (mid (e ^ 2) z) - t • p (mid (e ^ 2) z) - G (mid (e ^ 2) z) z.2) (G (mid (e ^ 2) z))) :
    ∃ q e₀ R l, KickM (noise J E) q r₁ r₂ s p G e₀ R l := by
  obtain ⟨l, l0, hl⟩ := exp_sq J E
  have Q0 : 0 ≤ Q3 J E := Q3_nonneg
  have N1 : ∀ z : E × E, 1 ≤ √(1 + ‖z‖ ^ 2) := fun z => one_le_sqrt.mpr (by nlinarith [norm_nonneg z])
  have a1 : 0 ≤ R * Q3 J E := by positivity
  have a2 : 0 ≤ R ^ 2 * Q3 J E := by positivity
  have a3 : 0 ≤ 4 * R ^ 3 * Q3 J E := by positivity
  obtain ⟨T, hT⟩ : ∃ T, T = R + R * Q3 J E + R ^ 2 * Q3 J E + 4 * R ^ 3 * Q3 J E := ⟨_, rfl⟩
  have size : ∀ {u n : ((J → E) × (J → E)) × E → E} {e N : ℝ} {m : E} {M : E →L[ℝ] E}, Split u n e N R m M → 0 < e → 1 ≤ N → ∀ w,
      ‖u w + n w‖ ≤ T * (e * ‖w‖ + e ^ 2 * (1 + ‖w‖ ^ 2) * N) := fun {u n e N m M} H e0 hN w => by
    have := norm_add_le (u w) (n w)
    have k : R * (e * ‖w‖ + e ^ 2 * (1 + ‖w‖ ^ 2) * N) ≤ T * (e * ‖w‖ + e ^ 2 * (1 + ‖w‖ ^ 2) * N) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [H.u1 w, H.n1 w]
  have cap : ∀ {u n : ((J → E) × (J → E)) × E → E} {e N : ℝ} {m : E} {M : E →L[ℝ] E}, Split u n e N R m M → 0 < e → 1 ≤ N → ∀ w,
      ‖u w + n w‖ ≤ T * (e * ‖w‖ + N) := fun {u n e N m M} H e0 hN w => by
    have := norm_add_le (u w) (n w)
    have k : R * (e * ‖w‖ + N) ≤ T * (e * ‖w‖ + N) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [H.u2 w, H.n1 w]
  refine ⟨fun w => ‖w‖, 1, T, l, inferInstance, one_pos, le_rfl, by linarith, l0, m₁, m₂, norm_meas, fun w => norm_nonneg w, hl,
    fun t ht e e0 e1 z w => ?_, fun t ht e e0 e1 z w => ?_, fun t ht e e0 e1 z w => ?_, fun t ht e e0 e1 z w => ?_, fun t ht e e0 e1 z => ?_,
    fun t ht e e0 e1 z => ?_, fun t ht e e0 e1 z a b => ?_, fun t ht e e0 e1 z a b c => ?_⟩
  · obtain ⟨u, n, m, M, k, H⟩ := h₁ t ht e e0 e1 z
    rw [k]; exact size H e0 (N1 z) w
  · obtain ⟨u, n, k, H⟩ := h₂ t ht e e0 e1 z
    rw [k]; exact size H e0 (N1 z) w
  · obtain ⟨u, n, m, M, k, H⟩ := h₁ t ht e e0 e1 z
    rw [k]; exact cap H e0 (N1 z) w
  · obtain ⟨u, n, k, H⟩ := h₂ t ht e e0 e1 z
    rw [k]; exact cap H e0 (N1 z) w
  · obtain ⟨u, n, m, M, k, H⟩ := h₁ t ht e e0 e1 z
    simp only [k]
    refine (mean_le H R0 e0 (N1 z)).trans ?_
    have := N1 z
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by linarith)
  · obtain ⟨u, n, k, H⟩ := h₂ t ht e e0 e1 z
    simp only [k]
    rw [mean_eq H R0 e0 (N1 z)]
    refine H.mean.trans ?_
    have := N1 z
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by linarith)
  · obtain ⟨u, n, k, H⟩ := h₂ t ht e e0 e1 z
    simp only [k]
    have h := sq_le H R0 e0 (N1 z) a b
    rw [sq_sqrt (by positivity)] at h
    refine h.trans ?_
    gcongr
    linarith
  · obtain ⟨u, n, k, H⟩ := h₂ t ht e e0 e1 z
    simp only [k]
    refine (cube_le H R0 e0 (N1 z) a b c).trans ?_
    gcongr
    linarith

end RTS.LamNormMom
