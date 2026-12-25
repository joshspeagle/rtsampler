import RTS.Optimality.BoundAttained.NearTargetsTaylor

/-!
# One step with random kicks: the means of the terms of the Taylor formula (paper: `thm:optimal`)

The kicks `r₁`, `r₂` satisfy `LamDefs.KickM`. This module computes the means of the five terms of `LamStepForm.tay` up to `O(e⁴)`. Write
`N = √(1 + |z|²)` (`nz`), `y` for the midpoint of the step and `g = s y - t p y - G y v` for the drift there.
* `mean_lin`: `E D r₂ = e² D g + O(e⁴ N)`, from `mean₂`;
* `mean_sq`: `E B(r₂, r₂) = 2 e² ∑ i, B (b i) (G y (b i)) + O(e⁴ N²)`, from `sq` for the vectors of an orthonormal basis `b`;
* `mean_pos`: `E D (v + r₁ / 2) = D v + O(e² N)`, from `mean₁`;
* `mean_cub`: the third derivative in the direction `r₂` has the mean `O(e⁴ N³)`, from `cube`;
* `mean_mix`: `E B(v + r₁ / 2, r₂) = O(e² N²)`, from `mean₂` and the sizes of the kicks.
`tay_mean` puts them together: the mean of the Taylor polynomial is `φ + e² gat`, the generator with the coefficients at the midpoint, up to `O(e⁴ N³)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.LamStepMean

open LamDefs LamTame LamStepForm DerivNorm
open CovaStep (hv lv)
open ChainStep (mid)

section size

variable {E : Type*} [NormedAddCommGroup E]

/-- The size of a state, `√(1 + |z|²)`. -/
noncomputable def nz (z : E × E) : ℝ := √(1 + ‖z‖ ^ 2)

theorem one_le_nz (z : E × E) : 1 ≤ nz z := one_le_sqrt.mpr (by linarith [sq_nonneg ‖z‖])

theorem nz_sq (z : E × E) : nz z ^ 2 = 1 + ‖z‖ ^ 2 := sq_sqrt (by positivity)

theorem norm_le_nz (z : E × E) : ‖z‖ ≤ nz z := le_sqrt_of_sq_le (by linarith)

/-- Finitely many terms of the same size. -/
theorem abs_sum_le {n : ℕ} {f : Fin n → ℝ} {c : ℝ} (h : ∀ i, |f i| ≤ c) : |∑ i, f i| ≤ n * c := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans (le_of_eq ?_))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end size

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {s p : E → E} {G : E → E →L[ℝ] E} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : Ω → ℝ} {r₁ r₂ : ℝ → ℝ → E × E → Ω → E}
  {e₀ R l t e : ℝ}

/-! ### Sizes and integrability -/

/-- The moments of the random numbers. -/
noncomputable def mom (P : Measure Ω) (q : Ω → ℝ) (k : ℕ) : ℝ := ∫ w, (1 + q w ^ 2) ^ k ∂P

theorem int_pow (K : KickM P q r₁ r₂ s p G e₀ R l) (k : ℕ) : Integrable (fun w => (1 + q w ^ 2) ^ k) P := by
  obtain ⟨C, C0, hC⟩ := pow_exp K.l0 k
  have m : Measurable fun w => (1 + q w ^ 2) ^ k := by have := K.mq; fun_prop
  refine ((W_int K).const_mul C).mono' m.aestronglyMeasurable (.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hC _ (sq_nonneg _)

theorem mom_nonneg (P : Measure Ω) (q : Ω → ℝ) (k : ℕ) : 0 ≤ mom P q k := integral_nonneg fun w => by positivity

/-- The kicks have the size `e`. -/
theorem size_le (K : KickM P q r₁ r₂ s p G e₀ R l) (ht : |t| ≤ 1) (e0 : 0 < e) (he : e ≤ e₀) (z : E × E) (w : Ω) :
    ‖r₁ t e z w‖ ≤ 2 * R * nz z * e * (1 + q w ^ 2) ∧ ‖r₂ t e z w‖ ≤ 2 * R * nz z * e * (1 + q w ^ 2) := by
  have R0 := K.R0
  have e1 := he.trans K.e1
  have n1 := one_le_nz z
  have q0 := K.qn w
  have a : e * q w + e ^ 2 * (1 + q w ^ 2) * nz z ≤ 2 * nz z * e * (1 + q w ^ 2) := by
    have h1 : q w ≤ nz z * (1 + q w ^ 2) :=
      (by nlinarith [sq_nonneg (q w - 1)] : q w ≤ 1 + q w ^ 2).trans (le_mul_of_one_le_left (by positivity) n1)
    have h2 : e ^ 2 ≤ e := by nlinarith
    have h3 : 0 ≤ (1 + q w ^ 2) * nz z := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 e0.le, mul_le_mul_of_nonneg_right h2 h3]
  have b := mul_le_mul_of_nonneg_left a R0
  exact ⟨((K.size₁ t ht e e0 he z w).trans b).trans (le_of_eq (by ring)), ((K.size₂ t ht e e0 he z w).trans b).trans (le_of_eq (by ring))⟩

theorem meas_one (K : KickM P q r₁ r₂ s p G e₀ R l) (t e : ℝ) (z : E × E) : Measurable (r₁ t e z) :=
  (K.m₁ t e).comp (measurable_prodMk_left (x := z))

theorem meas_two (K : KickM P q r₁ r₂ s p G e₀ R l) (t e : ℝ) (z : E × E) : Measurable (r₂ t e z) :=
  (K.m₂ t e).comp (measurable_prodMk_left (x := z))

/-- A random variable that is bounded by a power of `1 + q²` is integrable. -/
theorem int_of (K : KickM P q r₁ r₂ s p G e₀ R l) {F : Type*} [NormedAddCommGroup F] {f : Ω → F} (mf : AEStronglyMeasurable f P) (k : ℕ) (c : ℝ)
    (h : ∀ w, ‖f w‖ ≤ c * (1 + q w ^ 2) ^ k) : Integrable f P := ((int_pow K k).const_mul c).mono' mf (.of_forall h)

theorem int_one (K : KickM P q r₁ r₂ s p G e₀ R l) (ht : |t| ≤ 1) (e0 : 0 < e) (he : e ≤ e₀) (z : E × E) : Integrable (r₁ t e z) P :=
  int_of K (meas_one K t e z).aestronglyMeasurable 1 _ fun w => by rw [pow_one]; exact (size_le K ht e0 he z w).1

theorem int_two (K : KickM P q r₁ r₂ s p G e₀ R l) (ht : |t| ≤ 1) (e0 : 0 < e) (he : e ≤ e₀) (z : E × E) : Integrable (r₂ t e z) P :=
  int_of K (meas_two K t e z).aestronglyMeasurable 1 _ fun w => by rw [pow_one]; exact (size_le K ht e0 he z w).2

/-- One coordinate of the kick. -/
theorem coord_le (K : KickM P q r₁ r₂ s p G e₀ R l) (ht : |t| ≤ 1) (e0 : 0 < e) (he : e ≤ e₀) (z : E × E) (w : Ω) (a : E) :
    |⟪r₂ t e z w, a⟫| ≤ 2 * R * nz z * e * ‖a‖ * (1 + q w ^ 2) :=
  (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (size_le K ht e0 he z w).2 (norm_nonneg a)).trans (le_of_eq (by ring)))

theorem int_prod2 (K : KickM P q r₁ r₂ s p G e₀ R l) (ht : |t| ≤ 1) (e0 : 0 < e) (he : e ≤ e₀) (z : E × E) (a b : E) :
    Integrable (fun w => ⟪r₂ t e z w, a⟫ * ⟪r₂ t e z w, b⟫) P := by
  have m := meas_two K t e z
  refine int_of K (Measurable.aestronglyMeasurable (by fun_prop)) 2 (2 * R * nz z * e * ‖a‖ * (2 * R * nz z * e * ‖b‖)) fun w => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (coord_le K ht e0 he z w a) (coord_le K ht e0 he z w b) (abs_nonneg _) ((abs_nonneg _).trans (coord_le K ht e0 he z w a))).trans
    (le_of_eq (by ring))

theorem int_prod3 (K : KickM P q r₁ r₂ s p G e₀ R l) (ht : |t| ≤ 1) (e0 : 0 < e) (he : e ≤ e₀) (z : E × E) (a b c : E) :
    Integrable (fun w => ⟪r₂ t e z w, a⟫ * ⟪r₂ t e z w, b⟫ * ⟪r₂ t e z w, c⟫) P := by
  have m := meas_two K t e z
  refine int_of K (Measurable.aestronglyMeasurable (by fun_prop)) 3
    (2 * R * nz z * e * ‖a‖ * (2 * R * nz z * e * ‖b‖) * (2 * R * nz z * e * ‖c‖)) fun w => ?_
  have ka := coord_le K ht e0 he z w a
  have kb := coord_le K ht e0 he z w b
  have kc := coord_le K ht e0 he z w c
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact (mul_le_mul (mul_le_mul ka kb (abs_nonneg _) ((abs_nonneg _).trans ka)) kc (abs_nonneg _)
    (mul_nonneg ((abs_nonneg _).trans ka) ((abs_nonneg _).trans kb))).trans (le_of_eq (by ring))

/-! ### The means -/

/-- The mean of the kick, for a linear form. -/
theorem mean_lin (K : KickM P q r₁ r₂ s p G e₀ R l) (ht : |t| ≤ 1) (e0 : 0 < e) (he : e ≤ e₀) (z : E × E) (D : E →L[ℝ] ℝ) {k : ℝ} (k0 : 0 ≤ k)
    (hD : ∀ u, |D u| ≤ k * ‖u‖) : Integrable (fun w => D (r₂ t e z w)) P ∧
    |∫ w, D (r₂ t e z w) ∂P - e ^ 2 * D (s (mid (e ^ 2) z) - t • p (mid (e ^ 2) z) - G (mid (e ^ 2) z) z.2)| ≤ k * (R * e ^ 4 * nz z) := by
  have i := int_two K ht e0 he z
  refine ⟨D.integrable_comp i, ?_⟩
  rw [D.integral_comp_comm i, ← smul_eq_mul, ← map_smul, ← map_sub]
  exact (hD _).trans (mul_le_mul_of_nonneg_left (K.mean₂ t ht e e0 he z) k0)

/-- The mean of the first kick, for a linear form. -/
theorem mean_pos (K : KickM P q r₁ r₂ s p G e₀ R l) (ht : |t| ≤ 1) (e0 : 0 < e) (he : e ≤ e₀) (z : E × E) (D : E →L[ℝ] ℝ) {k : ℝ} (k0 : 0 ≤ k)
    (hD : ∀ u, |D u| ≤ k * ‖u‖) : Integrable (fun w => D (z.2 + (1 / 2 : ℝ) • r₁ t e z w)) P ∧
    |∫ w, D (z.2 + (1 / 2 : ℝ) • r₁ t e z w) ∂P - D z.2| ≤ k * (R * e ^ 2 * nz z) := by
  have := K.prob
  have i := int_one K ht e0 he z
  have j : Integrable (fun w => D z.2 + (1 / 2 : ℝ) * D (r₁ t e z w)) P := (integrable_const _).add ((D.integrable_comp i).const_mul _)
  have f : (fun w => D (z.2 + (1 / 2 : ℝ) • r₁ t e z w)) = fun w => D z.2 + (1 / 2 : ℝ) * D (r₁ t e z w) := funext fun w => by
    rw [map_add, map_smul, smul_eq_mul]
  rw [f]
  refine ⟨j, ?_⟩
  rw [integral_add (integrable_const _) ((D.integrable_comp i).const_mul _), integral_const, probReal_univ, one_smul, add_sub_cancel_left,
    integral_const_mul, D.integral_comp_comm i, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have a := (hD (∫ w, r₁ t e z w ∂P)).trans (mul_le_mul_of_nonneg_left (K.mean₁ t ht e e0 he z) k0)
  have b := abs_nonneg (D (∫ w, r₁ t e z w ∂P))
  change _ ≤ k * (R * e ^ 2 * nz z) at a
  linarith

/-- The second moments of the kick, for a bilinear form. -/
theorem mean_sq (K : KickM P q r₁ r₂ s p G e₀ R l) (ht : |t| ≤ 1) (e0 : 0 < e) (he : e ≤ e₀) (z : E × E) (B : E →L[ℝ] E →L[ℝ] ℝ) {k : ℝ}
    (k0 : 0 ≤ k) (hB : ∀ u w, |B u w| ≤ k * ‖u‖ * ‖w‖) : Integrable (fun w => B (r₂ t e z w) (r₂ t e z w)) P ∧
    |∫ w, B (r₂ t e z w) (r₂ t e z w) ∂P - 2 * e ^ 2 * ∑ i, B (bs E i) (G (mid (e ^ 2) z) (bs E i))| ≤
      (Module.finrank ℝ E) ^ 2 * (k * (R * e ^ 4 * nz z ^ 2)) := by
  have b1 : ∀ i, ‖bs E i‖ = 1 := (bs E).norm_eq_one
  have i2 := int_prod2 K ht e0 he z
  have i3 : ∀ i, Integrable (fun w => ∑ j, ⟪r₂ t e z w, bs E j⟫ * ⟪r₂ t e z w, bs E i⟫ * B (bs E i) (bs E j)) P := fun i =>
    integrable_finsetSum _ fun j _ => (i2 _ _).mul_const _
  have f : (fun w => B (r₂ t e z w) (r₂ t e z w)) = fun w => ∑ i, ∑ j, ⟪r₂ t e z w, bs E j⟫ * ⟪r₂ t e z w, bs E i⟫ * B (bs E i) (bs E j) :=
    funext fun w => bil_sum B _
  rw [f]
  refine ⟨integrable_finsetSum _ fun i _ => i3 i, ?_⟩
  rw [integral_finsetSum _ fun i _ => i3 i, tr_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le (c := Module.finrank ℝ E * (k * (R * e ^ 4 * nz z ^ 2))) fun i => ?_).trans (le_of_eq (by ring))
  rw [integral_finsetSum _ fun j _ => (i2 _ _).mul_const _, mul_sum, ← sum_sub_distrib]
  refine abs_sum_le fun j => ?_
  have a := K.sq t ht e e0 he z (bs E j) (bs E i)
  have b := hB (bs E i) (bs E j)
  rw [b1, b1, mul_one, mul_one] at a b
  rw [← nz_sq] at a
  rw [integral_mul_const, ← mul_assoc, ← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul b a (abs_nonneg _) k0

/-- The third moments of the kick, for the third derivative of a function. -/
theorem mean_cub (K : KickM P q r₁ r₂ s p G e₀ R l) (ht : |t| ≤ 1) (e0 : 0 < e) (he : e ≤ e₀) (z : E × E) {φ : E × E → ℝ}
    (h : ContDiff ℝ ∞ φ) : Integrable (fun w => cv φ z (r₂ t e z w)) P ∧
    |∫ w, cv φ z (r₂ t e z w) ∂P| ≤ (Module.finrank ℝ E) ^ 3 * (dn 4 φ z * (R * e ^ 4 * nz z ^ 3)) := by
  have b1 : ∀ i, ‖bs E i‖ = 1 := (bs E).norm_eq_one
  have i3 := int_prod3 K ht e0 he z
  have j1 : ∀ i j, Integrable (fun w => ∑ k, ⟪r₂ t e z w, bs E i⟫ * ⟪r₂ t e z w, bs E j⟫ * ⟪r₂ t e z w, bs E k⟫ *
      CurveTaylor.dir ((0 : E), bs E k) (CurveTaylor.dir (0, bs E j) (CurveTaylor.dir (0, bs E i) φ)) z) P := fun i j =>
    integrable_finsetSum _ fun k _ => (i3 _ _ _).mul_const _
  have j2 := fun i => integrable_finsetSum univ fun j _ => j1 i j
  simp only [cv_sum h z]
  refine ⟨integrable_finsetSum _ fun i _ => j2 i, ?_⟩
  rw [integral_finsetSum _ fun i _ => j2 i]
  refine (abs_sum_le (c := (Module.finrank ℝ E) ^ 2 * (dn 4 φ z * (R * e ^ 4 * nz z ^ 3))) fun i => ?_).trans (le_of_eq (by ring))
  rw [integral_finsetSum _ fun j _ => j1 i j]
  refine (abs_sum_le (c := Module.finrank ℝ E * (dn 4 φ z * (R * e ^ 4 * nz z ^ 3))) fun j => ?_).trans (le_of_eq (by ring))
  rw [integral_finsetSum _ fun k _ => (i3 _ _ _).mul_const _]
  refine abs_sum_le fun k => ?_
  have a := K.cube t ht e e0 he z (bs E i) (bs E j) (bs E k)
  rw [b1, b1, b1, mul_one, mul_one, mul_one] at a
  rw [integral_mul_const, abs_mul, mul_comm]
  exact mul_le_mul (tri_le h z (b1 k) (b1 j) (b1 i)) a (abs_nonneg _) (dn_nonneg _ _ _)

/-- The mixed term. The number `c` bounds the drift at the midpoint. -/
theorem mean_mix (K : KickM P q r₁ r₂ s p G e₀ R l) (ht : |t| ≤ 1) (e0 : 0 < e) (he : e ≤ e₀) (z : E × E) (B : E →L[ℝ] E →L[ℝ] ℝ) {k c : ℝ}
    (k0 : 0 ≤ k) (hB : ∀ u w, |B u w| ≤ k * ‖u‖ * ‖w‖)
    (hc : ‖s (mid (e ^ 2) z) - t • p (mid (e ^ 2) z) - G (mid (e ^ 2) z) z.2‖ ≤ c * nz z) :
    Integrable (fun w => B (z.2 + (1 / 2 : ℝ) • r₁ t e z w) (r₂ t e z w)) P ∧
    |∫ w, B (z.2 + (1 / 2 : ℝ) • r₁ t e z w) (r₂ t e z w) ∂P| ≤ k * ((c + R + 2 * R ^ 2 * mom P q 2) * e ^ 2 * nz z ^ 2) := by
  have R0 := K.R0
  have e1 := he.trans K.e1
  have n1 := one_le_nz z
  have m1 := meas_one K t e z
  have m2 := meas_two K t e z
  have i := int_two K ht e0 he z
  have b2 : ∀ w, |B (r₁ t e z w) (r₂ t e z w)| ≤ k * (4 * R ^ 2 * nz z ^ 2 * e ^ 2) * (1 + q w ^ 2) ^ 2 := fun w => by
    obtain ⟨a, b⟩ := size_le K ht e0 he z w
    refine (hB _ _).trans ?_
    calc k * ‖r₁ t e z w‖ * ‖r₂ t e z w‖ ≤ k * (2 * R * nz z * e * (1 + q w ^ 2)) * (2 * R * nz z * e * (1 + q w ^ 2)) := by gcongr
      _ = _ := by ring
  have cB : Continuous fun y : E × E => B y.1 y.2 := by fun_prop
  have i2 : Integrable (fun w => B (r₁ t e z w) (r₂ t e z w)) P :=
    int_of K (cB.measurable.comp (m1.prodMk m2)).aestronglyMeasurable 2 _ fun w => by rw [Real.norm_eq_abs]; exact b2 w
  have f : (fun w => B (z.2 + (1 / 2 : ℝ) • r₁ t e z w) (r₂ t e z w)) = fun w => B z.2 (r₂ t e z w) + (1 / 2 : ℝ) * B (r₁ t e z w) (r₂ t e z w) :=
    funext fun w => by rw [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  have i1 : Integrable (fun w => B z.2 (r₂ t e z w)) P := (B z.2).integrable_comp i
  rw [f]
  refine ⟨i1.add (i2.const_mul _), ?_⟩
  rw [integral_add i1 (i2.const_mul _), integral_const_mul, (B z.2).integral_comp_comm i]
  -- the mean of the kick
  have u : ‖∫ w, r₂ t e z w ∂P‖ ≤ (c + R) * e ^ 2 * nz z := by
    have a := K.mean₂ t ht e e0 he z
    change _ ≤ R * e ^ 4 * nz z at a
    have b := norm_le_norm_add_norm_sub' (∫ w, r₂ t e z w ∂P)
      (e ^ 2 • (s (mid (e ^ 2) z) - t • p (mid (e ^ 2) z) - G (mid (e ^ 2) z) z.2))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at b
    have d := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ e ^ 2)
    have h4 : R * e ^ 4 * nz z ≤ R * e ^ 2 * nz z := by
      have : e ^ 4 ≤ e ^ 2 := pow_le_pow_of_le_one e0.le e1 (by norm_num)
      gcongr
    linarith
  have v : ‖z.2‖ ≤ nz z := (norm_snd_le z).trans (norm_le_nz z)
  have a1 : |B z.2 (∫ w, r₂ t e z w ∂P)| ≤ k * ((c + R) * e ^ 2 * nz z ^ 2) := by
    refine (hB _ _).trans ?_
    calc k * ‖z.2‖ * ‖∫ w, r₂ t e z w ∂P‖ ≤ k * nz z * ((c + R) * e ^ 2 * nz z) := by gcongr
      _ = _ := by ring
  have a2 : |∫ w, B (r₁ t e z w) (r₂ t e z w) ∂P| ≤ k * (4 * R ^ 2 * nz z ^ 2 * e ^ 2) * mom P q 2 := by
    have := norm_integral_le_of_norm_le ((int_pow K 2).const_mul (k * (4 * R ^ 2 * nz z ^ 2 * e ^ 2)))
      (.of_forall fun w => (Real.norm_eq_abs _).trans_le (b2 w))
    rwa [Real.norm_eq_abs, integral_const_mul] at this
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc _ ≤ k * ((c + R) * e ^ 2 * nz z ^ 2) + 1 / 2 * (k * (4 * R ^ 2 * nz z ^ 2 * e ^ 2) * mom P q 2) := by gcongr
    _ = _ := by ring

end RTS.LamStepMean
