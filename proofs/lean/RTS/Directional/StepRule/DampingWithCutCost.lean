import RTS.Directional.NoiseLimit.NoiseLimitCost

/-!
# Cost of the chain with a general symmetric damping (paper: `thm:step-rule`)

As `NoiseCost.cost`, for a damping `1 - X_b / 2` whose mean `X` need not equal the noise covariance. `t` and `t'` compare the two.
-/

open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.CutCost

open DampCov DampLimit NoiseLimit NoiseCost

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {B : Type*} [Fintype B]
variable {p : B → ℝ} {H : E →L[ℝ] E} {n : B → E} {m : E} {h q : ℝ}

/-- **Cost of linear averages.** Here `Zb b` is the damping matrix of batch `b` and `Z` its mean. -/
theorem cost {Zb : B → E →L[ℝ] E} {Z : E →L[ℝ] E} {ζ t t' : ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h)
    (hZ : ∀ e, ∑ b, p b • Zb b e = Z e) (sZ : ∀ b x y, ⟪Zb b x, y⟫ = ⟪x, Zb b y⟫)
    (hn : ∑ b, p b • n b = 0) (t1 : 1 ≤ t) (t0' : 0 ≤ t')
    (lo : ∀ e, ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 ≤ t * ⟪Z e, e⟫) (hi : ∀ e, ⟪Z e, e⟫ ≤ t' * ∑ b, p b * (h * ⟪e, n b⟫) ^ 2)
    (q0 : 0 < q) (Qq : ∀ x, ⟪Z x, x⟫ + h ^ 2 * ⟪H x, x⟫ ≤ q * ‖x‖ ^ 2) (ζ0 : 0 ≤ ζ) (hq : q + ζ < 4)
    (sp : ∀ e, ∑ b, p b * ‖Zb b e - Z e‖ ^ 2 ≤ ζ * ⟪Z e, e⟫) :
    ∃ J : E →L[ℝ] E, (∀ x, H (J x) = x) ∧ ∀ X : Measure (E × E), Fin2 m X → (∀ z, ∫ w, lin m z w ∂X = 0) →
      (∀ z, ∫ w, lin m z w ^ 2 ∂X ≤ ⟪z.1, J z.1⟫ + ‖z.2‖ ^ 2) → ∀ w, ∃ C, ∀ k : ℕ,
        k * ∑ b, p b * ⟪J w, n b⟫ ^ 2 - C * (√k + 1) ≤
          ∫ x, ⟪w, x.2⟫ ^ 2 ∂law p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) H n m h (X.prod (Measure.dirac 0)) k ∧
        ∫ x, ⟪w, x.2⟫ ^ 2 ∂law p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) H n m h (X.prod (Measure.dirac 0)) k ≤
          t * (1 - ζ / (4 - q))⁻¹ * t' * (k * ∑ b, p b * ⟪J w, n b⟫ ^ 2) + C * (√k + 1) := by
  have q4 : q < 4 := by linarith
  have Z0 : ∀ e, 0 ≤ ⟪Z e, e⟫ := fun e => by
    have a : 0 ≤ ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 := sum_nonneg fun b _ => mul_nonneg (p0 b) (sq_nonneg _)
    by_contra c
    have := lo e
    nlinarith [not_le.mp c]
  have N0 : ∀ e, 0 ≤ ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 := fun e => sum_nonneg fun b _ => mul_nonneg (p0 b) (sq_nonneg _)
  obtain ⟨J, V, S⟩ := mk (s := 0) (c := 1) p0 p1 sH posH h0 (by norm_num) hZ sZ Z0 q0 Qq q4
  refine ⟨J, S.HJ, fun X hX hm hs w => ?_⟩
  have r : 0 < 4 - q := by linarith
  have r1 : 0 < 1 - ζ / (4 - q) := by rw [sub_pos, div_lt_one r]; linarith
  have r2 : 1 - ζ / (4 - q) ≤ 1 := by have : 0 ≤ ζ / (4 - q) := by positivity
                                      linarith
  obtain ⟨a, ha⟩ : ∃ a, a = t * (1 - ζ / (4 - q))⁻¹ := ⟨_, rfl⟩
  have a1 : 1 ≤ a := by rw [ha]; exact one_le_mul_of_one_le_of_one_le t1 ((one_le_inv₀ r1).mpr r2)
  have ar : t + a * (ζ / (4 - q)) = a := by
    have : a * (1 - ζ / (4 - q)) = t := by rw [ha, mul_assoc, inv_mul_cancel₀ r1.ne', mul_one]
    linarith
  have r3 : 0 < 1 - q / 4 := by linarith
  have sd : ∀ e, ∑ b, p b * ‖(-(1 / 2) : ℝ) • (Zb b e - Z e)‖ ^ 2 / (1 - q / 4) ≤ ζ / (4 - q) * ⟪Z e, e⟫ := fun e => by
    have : ∑ b, p b * ‖(-(1 / 2) : ℝ) • (Zb b e - Z e)‖ ^ 2 / (1 - q / 4) = (∑ b, p b * ‖Zb b e - Z e‖ ^ 2) / (4 - q) := by
      rw [sum_div]
      refine sum_congr rfl fun b _ => ?_
      rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]; field_simp; ring
    rw [this, div_le_iff₀ r]
    refine (sp e).trans (le_of_eq ?_)
    field_simp
  have up : ∀ e, ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 + a * (chi p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b)
      (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Z) e / (1 - q / 4)) ≤
        a * (2 * ⟪e - (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Z) e, e⟫) := fun e => by
    have c1 : chi p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Z) e / (1 - q / 4) =
        ∑ b, p b * ‖(-(1 / 2) : ℝ) • (Zb b e - Z e)‖ ^ 2 / (1 - q / 4) := by
      rw [chi, sum_div]
      refine sum_congr rfl fun b _ => ?_
      have : (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) e - (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Z) e =
          (-(1 / 2) : ℝ) • (Zb b e - Z e) := by
        change e - (1 / 2 : ℝ) • Zb b e - (e - (1 / 2 : ℝ) • Z e) = _
        module
      rw [this]
    rw [dA, c1]
    have := mul_le_mul_of_nonneg_left (sd e) (by linarith : 0 ≤ a)
    calc _ ≤ t * ⟪Z e, e⟫ + a * (ζ / (4 - q) * ⟪Z e, e⟫) := by linarith [lo e]
      _ = (t + a * (ζ / (4 - q))) * ⟪Z e, e⟫ := by ring
      _ = _ := by rw [ar]
  have G0 := S.Gs_nonneg
  -- the start
  have i0 : Inv J V m a (X.prod (Measure.dirac (0 : E))) := by
    have := hX.1
    have mm : Measurable fun x : E × E => (x, (0 : E)) := by fun_prop
    have ef : ∀ z w x, fn m z w (x, (0 : E)) = lin m z x := fun z w x => by simp [fn]
    rw [Measure.prod_dirac]
    refine ⟨(Measure.isProbabilityMeasure_map_iff mm.aemeasurable).mpr inferInstance, fun z w => ?_, fun z w => ?_, fun z => ?_⟩
    · rw [memLp_map_measure_iff (fn_meas z w).aestronglyMeasurable mm.aemeasurable]
      exact (hX.2 z).ae_eq (Eventually.of_forall fun x => (ef z w x).symm)
    · rw [integral_map mm.aemeasurable (fn_meas z w).aestronglyMeasurable]; simp only [ef]; exact hm z
    · rw [integral_map mm.aemeasurable ((fn_meas z 0).pow_const 2).aestronglyMeasurable]; simp only [ef]
      have v := S.V_ge z.2
      have : ⟪z.1, J z.1⟫ + ‖z.2‖ ^ 2 ≤ Gs J V z := by unfold Gs; linarith
      have := hs z
      nlinarith [G0 z]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = law p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) H n m h (X.prod (Measure.dirac 0)) := ⟨_, rfl⟩
  have μs : ∀ k, μ (k + 1) = nxt p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) H n m h (μ k) := fun k => by
    rw [hμ]; exact Function.iterate_succ_apply' _ _ _
  have iv : ∀ k, Inv J V m a (μ k) := fun k => by
    induction k with
    | zero => rw [hμ]; exact i0
    | succ k ih => rw [μs]; exact inv_step S hn a1 up ih
  -- the martingale
  obtain ⟨z0, hz0⟩ : ∃ z0 : E × E, z0 = ((1 / (2 * h)) • Z (J w), J w - (1 / 4 : ℝ) • Z (J w)) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = J w := ⟨_, rfl⟩
  let M : ℕ → ℝ := fun k => ∫ x, fn m z0 (h • w) x ^ 2 ∂μ k
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 := ⟨_, rfl⟩
  have F0 : 0 ≤ F := by rw [hF]; exact N0 e
  have inc : ∀ k, F ≤ M (k + 1) - M k ∧ M (k + 1) - M k ≤ a * ⟪Z e, e⟫ := fun k => by
    have I := iv k
    have := I.pr
    let g : B → (E × E) × E → ℝ := fun b x => fn m (0, (-(1 / 2) : ℝ) • (Zb b e - Z e)) 0 x + h * ⟪e, n b⟫
    have hg : ∀ b, MemLp (g b) 2 (μ k) := fun b => (shift I _ _ _).1
    have hf := I.sq z0 (h • w)
    have st : ∀ b x, fn m z0 (h • w) (stp H m h (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) (n b) x) = fn m z0 (h • w) x + g b x :=
      fun b x => by rw [hz0, mart_step S sZ b w x, ← he]
    have s1 : M (k + 1) = ∑ b, p b * ∫ x, (fn m z0 (h • w) x + g b x) ^ 2 ∂μ k := by
      change ∫ x, fn m z0 (h • w) x ^ 2 ∂μ (k + 1) = _
      rw [μs, (int_nxt (n := n) (m := m) p0 ((fn_meas (m := m) z0 (h • w)).pow_const 2) (X := μ k) fun b => by
        simp only [st]; exact (hf.add (hg b)).integrable_sq).2]
      simp only [st]
    have fg : ∀ b, Integrable (fun x => fn m z0 (h • w) x * g b x) (μ k) := fun b => hf.integrable_mul (hg b)
    have s2 : ∀ b, ∫ x, (fn m z0 (h • w) x + g b x) ^ 2 ∂μ k = M k + ∫ x, g b x ^ 2 ∂μ k + 2 * ∫ x, fn m z0 (h • w) x * g b x ∂μ k := fun b => by
      have e : ∀ x, (fn m z0 (h • w) x + g b x) ^ 2 = (fn m z0 (h • w) x ^ 2 + g b x ^ 2) + 2 * (fn m z0 (h • w) x * g b x) := fun x => by ring
      have k1 : Integrable (fun x => fn m z0 (h • w) x ^ 2 + g b x ^ 2) (μ k) := hf.integrable_sq.add (hg b).integrable_sq
      simp only [e]
      rw [integral_add k1 ((fg b).const_mul _), integral_add hf.integrable_sq (hg b).integrable_sq, integral_const_mul]
    have g0 : ∀ x, ∑ b, p b * g b x = 0 := fun x => by
      have a2 : ∑ b, p b * fn m (0, (-(1 / 2) : ℝ) • (Zb b e - Z e)) 0 x = 0 := by
        have : ∀ b, p b * fn m (0, (-(1 / 2) : ℝ) • (Zb b e - Z e)) 0 x = (-(1 / 2) : ℝ) * ⟪p b • Zb b e - p b • Z e, x.1.2⟫ := fun b => by
          simp only [fn, lin, inner_zero_left, zero_add, add_zero, inner_smul_left, inner_sub_left, RCLike.conj_to_real]; ring
        simp only [this]
        rw [← mul_sum, ← sum_inner, sum_sub_distrib, hZ, ← sum_smul, p1, one_smul, sub_self, inner_zero_left, mul_zero]
      simp only [g, mul_add, sum_add_distrib]
      rw [a2, sum_n hn, add_zero]
    have s3 : ∑ b, p b * ∫ x, fn m z0 (h • w) x * g b x ∂μ k = 0 := by
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun b _ => (fg b).const_mul _]
      have : ∀ x, ∑ b, p b * (fn m z0 (h • w) x * g b x) = 0 := fun x => by
        have : ∑ b, p b * (fn m z0 (h • w) x * g b x) = fn m z0 (h • w) x * ∑ b, p b * g b x := by
          rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
        rw [this, g0, mul_zero]
      simp only [this, integral_zero]
    have s4 : ∀ b, ∫ x, g b x ^ 2 ∂μ k = ∫ x, fn m (0, (-(1 / 2) : ℝ) • (Zb b e - Z e)) 0 x ^ 2 ∂μ k + (h * ⟪e, n b⟫) ^ 2 := fun b =>
      (shift I _ _ _).2.2
    have s5 : M (k + 1) - M k = ∑ b, p b * ∫ x, fn m (0, (-(1 / 2) : ℝ) • (Zb b e - Z e)) 0 x ^ 2 ∂μ k + F := by
      rw [s1, hF]
      simp only [s2, s4, mul_add, sum_add_distrib]
      rw [← sum_mul, p1]
      have : ∑ b, p b * (2 * ∫ x, fn m z0 (h • w) x * g b x ∂μ k) = 2 * ∑ b, p b * ∫ x, fn m z0 (h • w) x * g b x ∂μ k := by
        rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
      rw [this, s3]; ring
    rw [s5]
    constructor
    · have : 0 ≤ ∑ b, p b * ∫ x, fn m (0, (-(1 / 2) : ℝ) • (Zb b e - Z e)) 0 x ^ 2 ∂μ k :=
        sum_nonneg fun b _ => mul_nonneg (p0 b) (integral_nonneg fun x => sq_nonneg _)
      linarith
    · have : ∑ b, p b * ∫ x, fn m (0, (-(1 / 2) : ℝ) • (Zb b e - Z e)) 0 x ^ 2 ∂μ k ≤
          a * ∑ b, p b * ‖(-(1 / 2) : ℝ) • (Zb b e - Z e)‖ ^ 2 / (1 - q / 4) := by
        rw [mul_sum]
        refine sum_le_sum fun b _ => ?_
        have b1 := I.bd (0, (-(1 / 2) : ℝ) • (Zb b e - Z e))
        have b2 : Gs J V (0, (-(1 / 2) : ℝ) • (Zb b e - Z e)) ≤ ‖(-(1 / 2) : ℝ) • (Zb b e - Z e)‖ ^ 2 / (1 - q / 4) := by
          rw [le_div_iff₀ r3, mul_comm, Gs]
          simp only [inner_zero_left, zero_add]; exact S.V_le _
        calc _ ≤ p b * (a * (‖(-(1 / 2) : ℝ) • (Zb b e - Z e)‖ ^ 2 / (1 - q / 4))) :=
              mul_le_mul_of_nonneg_left (b1.trans (mul_le_mul_of_nonneg_left b2 (by linarith))) (p0 b)
          _ = _ := by ring
      have := mul_le_mul_of_nonneg_left (sd e) (by linarith : 0 ≤ a)
      calc _ ≤ a * (ζ / (4 - q) * ⟪Z e, e⟫) + t * ⟪Z e, e⟫ := by rw [hF]; linarith [lo e]
        _ = (t + a * (ζ / (4 - q))) * ⟪Z e, e⟫ := by ring
        _ = _ := by rw [ar]
  -- the bounds on the martingale
  obtain ⟨c, hc⟩ : ∃ c, c = a * Gs J V z0 := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; exact mul_nonneg (by linarith) (G0 _)
  have ze := Z0 e
  have M0 : 0 ≤ M 0 ∧ M 0 ≤ c := by
    refine ⟨integral_nonneg fun x => sq_nonneg _, ?_⟩
    have mm : Measurable fun x : E × E => (x, (0 : E)) := by fun_prop
    have ef : ∀ z w x, fn m z w (x, (0 : E)) = lin m z x := fun z w x => by simp [fn]
    have : M 0 = ∫ x, fn m z0 0 x ^ 2 ∂μ 0 := by
      have := hX.1
      change ∫ x, fn m z0 (h • w) x ^ 2 ∂μ 0 = _
      rw [hμ]
      change ∫ x, fn m z0 (h • w) x ^ 2 ∂(X.prod (Measure.dirac 0)) = ∫ x, fn m z0 0 x ^ 2 ∂(X.prod (Measure.dirac 0))
      rw [Measure.prod_dirac, integral_map mm.aemeasurable ((fn_meas _ _).pow_const 2).aestronglyMeasurable,
        integral_map mm.aemeasurable ((fn_meas _ _).pow_const 2).aestronglyMeasurable]
      simp only [ef]
    rw [this, hc]; exact (iv 0).bd z0
  have Mk : ∀ k : ℕ, k * F ≤ M k ∧ M k ≤ a * (k * ⟪Z e, e⟫) + c := fun k => by
    induction k with
    | zero => simpa using M0
    | succ k ih => push_cast; constructor <;> linarith [(inc k).1, (inc k).2]
  have FF : F = h ^ 2 * ∑ b, p b * ⟪e, n b⟫ ^ 2 := by
    rw [hF, mul_sum]; exact sum_congr rfl fun b _ => by ring
  have h2 : 0 < h ^ 2 := pow_pos h0 2
  have aZ : 0 ≤ a * ⟪Z e, e⟫ := mul_nonneg (by linarith) ze
  refine ⟨(4 * c + 2 * (√(a * ⟪Z e, e⟫) * √c)) / h ^ 2, fun k => ?_⟩
  have I := iv k
  have key : |h ^ 2 * ∫ x, ⟪w, x.2⟫ ^ 2 ∂μ k - M k| ≤ c + 2 * (√(M k) * √c) := by
    have l := l2 (I.sq z0 (h • w)) (I.sq (-z0) 0)
    have e1 : ∀ x, fn m z0 (h • w) x + fn m (-z0) 0 x = h * ⟪w, x.2⟫ := fun x => by
      simp only [fn, lin, Prod.fst_neg, Prod.snd_neg, inner_neg_left, inner_zero_left, inner_smul_left, RCLike.conj_to_real]; ring
    have gn : Gs J V (-z0) = Gs J V z0 := by simp only [Gs, Prod.fst_neg, Prod.snd_neg, map_neg, inner_neg_neg]
    have b := I.bd (-z0)
    rw [gn, ← hc] at b
    simp only [e1, mul_pow, integral_const_mul] at l
    refine l.trans (add_le_add b ?_)
    have := mul_le_mul_of_nonneg_left (sqrt_le_sqrt b) (sqrt_nonneg (M k))
    linarith
  have sM : √(M k) ≤ √(a * ⟪Z e, e⟫) * √k + √c := by
    rw [← sqrt_mul aZ]
    refine (sqrt_le_sqrt (Mk k).2).trans ?_
    rw [show a * (k * ⟪Z e, e⟫) = a * ⟪Z e, e⟫ * k by ring]
    have y0 : 0 ≤ a * ⟪Z e, e⟫ * k := by positivity
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_sqrt y0, sq_sqrt c0, mul_nonneg (sqrt_nonneg (a * ⟪Z e, e⟫ * k)) (sqrt_nonneg c)]
  have cc : √c * √c = c := mul_self_sqrt c0
  have key2 : c + 2 * (√(M k) * √c) + c ≤ (4 * c + 2 * (√(a * ⟪Z e, e⟫) * √c)) * (√k + 1) := by
    have x1 := mul_le_mul_of_nonneg_right sM (sqrt_nonneg c)
    have x2 : 0 ≤ c * √k := by positivity
    have x3 : 0 ≤ √(a * ⟪Z e, e⟫) * √c := by positivity
    calc _ ≤ c + 2 * ((√(a * ⟪Z e, e⟫) * √k + √c) * √c) + c := by linarith
      _ = 2 * c + 2 * (√(a * ⟪Z e, e⟫) * √c) * √k + 2 * (√c * √c) := by ring
      _ ≤ _ := by rw [cc]; linarith
  rw [← hμ, ← he, ← ha, abs_le] at *
  obtain ⟨m1, m2⟩ := Mk k
  rw [div_mul_eq_mul_div]
  constructor
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h2]
    rw [FF] at m1
    linarith [key.1]
  · have m3 : a * (k * ⟪Z e, e⟫) ≤ a * t' * (k * F) := by
      have := mul_le_mul_of_nonneg_left (hi e) (by positivity : 0 ≤ a * k)
      rw [← hF] at this
      linarith
    rw [← sub_le_iff_le_add', le_div_iff₀ h2]
    rw [FF] at m3
    linarith [key.2]

end RTS.CutCost
