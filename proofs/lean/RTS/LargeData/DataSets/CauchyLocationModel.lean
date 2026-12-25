import RTS.LargeData.ReferencePath.AlgorithmLargeData
import RTS.Directional.StepRule.TwoHalvesDamping

/-!
# A data set with a loss that is not convex (paper: `thm:large-data`)

The model is a location parameter with Cauchy errors, `L_i(x) = log (1 + (x - a_i) ^ 2)`. Half of the data are `a_i = 1 / 2`, the other half are `a_i = -1 / 2`. The loss has
its mode at zero, where its curvature is `24 / 25` for each datum, and it is concave far away from the data. The data sets satisfy the assumptions `BigDefs.Data` with the same
constants for every number `N = 2 n` of data (`cauchy_data`), and `cauchy` applies the main theorem `BigAlgo.main` to them, for batches of four data, the step `1 / N`, the
friction `0.7`, a start at the mode and a standard normal velocity.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigDataEx

open GrowRuns BigDefs
open ChainStep (mid)
open BatchVar (pr)
open CutSharp (pp)

/-- The two values of the data. -/
noncomputable def val (b : Bool) : ℝ := if b then 1 / 2 else -(1 / 2)

/-- The loss of one datum. -/
noncomputable def loss (a x : ℝ) : ℝ := log (1 + (x - a) ^ 2)

/-- The derivative of the loss of one datum. -/
noncomputable def slope (a x : ℝ) : ℝ := 2 * (x - a) / (1 + (x - a) ^ 2)

theorem loss_deriv (a x : ℝ) : HasDerivAt (loss a) (slope a x) x := by
  have h : HasDerivAt (fun x => 1 + (x - a) ^ 2) (2 * (x - a)) x := by
    simpa using (((hasDerivAt_id x).sub_const a).pow 2).const_add 1
  exact h.log (by positivity)

theorem slope_cont (a : ℝ) : Continuous (slope a) := by
  unfold slope
  exact Continuous.div₀ (by fun_prop) (by fun_prop) fun x => by positivity

/-- The gradients of the losses. The datum `(k, b)` has the value `val b`. -/
noncomputable def grad (n : ℕ) (i : Fin n × Bool) (x : ℝ) : ℝ := slope (val i.2) x

theorem slope_lip (a x y : ℝ) : |slope a x - slope a y| ≤ 2 * |x - y| := by
  obtain ⟨u, hu⟩ : ∃ u, u = x - a := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = y - a := ⟨_, rfl⟩
  have e : slope a x - slope a y = 2 * (x - y) * ((1 - u * v) / ((1 + u ^ 2) * (1 + v ^ 2))) := by
    rw [slope, slope, ← hu, ← hv, show x - y = u - v by rw [hu, hv]; ring]
    field_simp; ring
  have b : |(1 - u * v) / ((1 + u ^ 2) * (1 + v ^ 2))| ≤ 1 := by
    rw [abs_div, abs_of_pos (show 0 < (1 + u ^ 2) * (1 + v ^ 2) by positivity), div_le_one (by positivity)]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u - v), sq_nonneg (u * v)], by nlinarith [sq_nonneg (u + v), sq_nonneg (u * v)]⟩
  rw [e, abs_mul, abs_mul, abs_two]
  exact mul_le_of_le_one_right (by positivity) b

/-- The sum of the two slopes differs from its linear part by a term of the third order. -/
theorem slope_sum {x : ℝ} (hx : |x| ≤ 1) : |slope (1 / 2) x + slope (-(1 / 2)) x - 48 / 25 * x| ≤ 4 * x ^ 2 := by
  have e : slope (1 / 2) x + slope (-(1 / 2)) x - 48 / 25 * x = 2 * x ^ 3 * (14 - 24 * x ^ 2) / (25 * ((1 + (x - 1 / 2) ^ 2) * (1 + (x + 1 / 2) ^ 2))) := by
    rw [slope, slope, sub_neg_eq_add]; field_simp; ring
  have d : (1 : ℝ) ≤ (1 + (x - 1 / 2) ^ 2) * (1 + (x + 1 / 2) ^ 2) := one_le_mul_of_one_le_of_one_le (by nlinarith [sq_nonneg (x - 1 / 2)]) (by nlinarith [sq_nonneg (x + 1 / 2)])
  have x2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x) hx
  have a : |2 * x ^ 3 * (14 - 24 * x ^ 2)| ≤ 48 * x ^ 2 := by
    have h1 : |14 - 24 * x ^ 2| ≤ 24 := abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg x]⟩
    have h2 : |2 * x ^ 3| ≤ 2 * x ^ 2 := by
      rw [abs_mul, abs_two, show x ^ 3 = x ^ 2 * x by ring, abs_mul, abs_of_nonneg (sq_nonneg x)]
      nlinarith [sq_nonneg x]
    calc _ = |2 * x ^ 3| * |14 - 24 * x ^ 2| := abs_mul _ _
      _ ≤ 2 * x ^ 2 * 24 := by gcongr
      _ = _ := by ring
  rw [e, abs_div, abs_of_pos (show 0 < 25 * ((1 + (x - 1 / 2) ^ 2) * (1 + (x + 1 / 2) ^ 2)) by positivity), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg x, mul_le_mul_of_nonneg_left d (sq_nonneg x)]

theorem sum_two (n : ℕ) (f : Bool → ℝ) : ∑ i : Fin n × Bool, f i.2 = n * (f true + f false) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem card_two (n : ℕ) : (Fintype.card (Fin n × Bool) : ℝ) = n * 2 := by simp

/-- **The data sets satisfy the assumptions**, with constants that do not depend on the number of data. -/
theorem cauchy_data (n : ℕ) : Data (grad n) 0 ((24 / 25 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 2 (24 / 25) (16 / 25) 1 where
  κ1 := by norm_num
  l0 := by norm_num
  ς0 := by norm_num
  r0 := one_pos
  cg i := slope_cont _
  mode := by
    refine (sum_two n fun b => slope (val b) 0).trans ?_
    simp only [val, slope, if_true, Bool.false_eq_true, if_false]; norm_num
  size i := by
    rcases i with ⟨k, _ | _⟩ <;> simp only [grad, val, slope, if_true, Bool.false_eq_true, if_false, Real.norm_eq_abs] <;> norm_num [abs_le]
  lip i x y _ _ := slope_lip _ x y
  lin x hx := by
    rw [sub_zero] at hx ⊢
    have h := slope_sum hx
    have e : ∑ i : Fin n × Bool, grad n i x - (Fintype.card (Fin n × Bool) : ℝ) • ((24 / 25 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x =
        n * (slope (1 / 2) x + slope (-(1 / 2)) x - 48 / 25 * x) := by
      rw [show ∑ i : Fin n × Bool, grad n i x = n * (slope (val true) x + slope (val false) x) from sum_two n fun b => slope (val b) x, card_two]
      simp only [val, if_true, Bool.false_eq_true, if_false, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), card_two, sq_abs]
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
    linarith
  symm x y := by simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_smul_right]
  low x := by simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, le_refl]
  top x := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 24 / 25)]
    nlinarith [abs_nonneg x]
  fisher x := by
    rw [show ∑ i : Fin n × Bool, ⟪grad n i 0, x⟫ ^ 2 = n * (⟪slope (val true) 0, x⟫ ^ 2 + ⟪slope (val false) 0, x⟫ ^ 2) from
      sum_two n fun b => ⟪slope (val b) 0, x⟫ ^ 2, card_two]
    simp only [val, slope, if_true, Bool.false_eq_true, if_false, Real.norm_eq_abs, sq_abs, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    refine le_of_eq ?_
    ring

/-- The loss of the data set is not convex: its derivative is smaller at `x = 4` than at `x = 1`. -/
theorem not_convex {n : ℕ} (n0 : 0 < n) : ∑ i : Fin n × Bool, grad n i 4 < ∑ i : Fin n × Bool, grad n i 1 := by
  rw [show ∑ i : Fin n × Bool, grad n i 4 = n * (slope (val true) 4 + slope (val false) 4) from sum_two n fun b => slope (val b) 4,
    show ∑ i : Fin n × Bool, grad n i 1 = n * (slope (val true) 1 + slope (val false) 1) from sum_two n fun b => slope (val b) 1]
  have : (0 : ℝ) < n := by exact_mod_cast n0
  refine mul_lt_mul_of_pos_left ?_ this
  simp only [val, slope, if_true, Bool.false_eq_true, if_false]
  norm_num

/-- The fourth moments of the start at the mode with a standard normal velocity. -/
theorem start_le {N h : ℝ} (N1 : 1 ≤ N) (h0 : 0 ≤ h) (hN : N * h ≤ 1) :
    ∫⁻ z, ENNReal.ofReal ((√N * ‖mid h z - 0‖) ^ 4 + ‖z.2‖ ^ 4) ∂((dirac (0 : ℝ)).prod (stdGaussian ℝ)) ≤ ENNReal.ofReal 6 := by
  have pt : ∀ v : ℝ, (√N * ‖mid h ((0 : ℝ), v) - 0‖) ^ 4 + ‖v‖ ^ 4 ≤ 2 * ‖v‖ ^ 4 := fun v => by
    have s : √N * h ≤ 1 := le_trans (mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩) h0) hN
    have e : √N * ‖mid h ((0 : ℝ), v) - 0‖ ≤ ‖v‖ := by
      rw [show mid h ((0 : ℝ), v) - 0 = (h / 2) • v by unfold mid; simp, norm_smul, norm_of_nonneg (by positivity)]
      nlinarith [norm_nonneg v, mul_nonneg (sqrt_nonneg N) h0]
    have := pow_le_pow_left₀ (by positivity) e 4
    linarith
  have m : Measurable fun z : ℝ × ℝ => ENNReal.ofReal ((√N * ‖mid h z - 0‖) ^ 4 + ‖z.2‖ ^ 4) := by unfold mid; fun_prop
  rw [lintegral_prod _ m.aemeasurable, lintegral_dirac]
  have i := (RadiusHmc.norm_int (E := ℝ) 4).const_mul 2
  refine (lintegral_mono fun v => ENNReal.ofReal_le_ofReal (pt v)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun v => by positivity), integral_const_mul, SphereMoments.norm_moments.2]
  refine ENNReal.ofReal_le_ofReal ?_
  norm_num

/-- **The main theorem for the data sets with Cauchy errors**: batches of four data, the step `1 / N` with `N = 2 n`, the friction `0.7`, and a start at the mode with a standard
normal velocity. The run of the algorithm stays close to the reference chain for `T N` steps. -/
theorem cauchy (T : ℝ) : ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ (ν : Measure ((Fin 2 → Fin n × Bool) × (Fin 2 → Fin n × Bool))) (_ : IsProbabilityMeasure ν),
    (∀ b, ν.real {b} = pp (pr (unif (Fin n × Bool))) b) ∧ ∀ ε, 0 < ε → ε ≤ 1 →
      (paths ((dirac 0).prod (stdGaussian ℝ)) ν).real {o | ∃ k : ℕ, k ≤ T * (n * 2) ∧ ε ≤ √(n * 2) * ‖(run (alg (grad n) (1 / (n * 2)) 0.7) o.1 o.2 k).1 -
        (run (ref (grad n) ((24 / 25 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 0 (1 / (n * 2)) 0.7) o.1 o.2 k).1‖} ≤ M / (n * 2 * ε ^ 4) := by
  obtain ⟨M, -, main⟩ := BigAlgo.main.{0} (E := ℝ) (J := Fin 2) (κ := 2) (l := 24 / 25) (ς := 16 / 25) (r := 1) (β₁ := 1) (γ₁ := 0.7) (T := T) (C₀ := 6)
    (by simp) one_pos
  refine ⟨M, fun n n1 => ?_⟩
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have cN : (0 : ℝ) < Fintype.card (Fin n × Bool) := by rw [card_two]; positivity
  have w0 : ∀ i, 0 ≤ unif (Fin n × Bool) i := BigDataBall.unif_nonneg
  obtain ⟨ν, hν, h⟩ := CutSharp.law_batch (μ := pp (pr (J := Fin 2) (unif (Fin n × Bool))))
    (fun b => mul_nonneg (BatchVar.pr_nonneg w0 _) (BatchVar.pr_nonneg w0 _)) (by
      have : ∑ β : Fin 2 → Fin n × Bool, pr (unif (Fin n × Bool)) β = 1 := BatchVar.pr_sum (BigDataBall.unif_sum (by exact_mod_cast cN))
      simp only [pp, Fintype.sum_prod_type, ← mul_sum, this, mul_one])
  refine ⟨ν, hν, h, fun ε ε0 ε1 => ?_⟩
  have e1 : (Fintype.card (Fin n × Bool) : ℝ) * (1 / (n * 2)) = 1 := by rw [card_two]; field_simp
  have res := main (by exact_mod_cast cN) (cauchy_data n) 0 (by simp) ν h (1 / (n * 2)) 0.7 e1.ge e1.le (by norm_num) le_rfl ((dirac 0).prod (stdGaussian ℝ))
    (start_le (by rw [card_two]; linarith) (by positivity) e1.le) ε ε0 ε1
  simp only [card_two] at res
  exact res.1

end RTS.BigDataEx
