import RTS.Directional.NoiseLimit.NoiseLimitCost
import RTS.Directional.NoiseLimit.NoiseLimitMatrix

/-!
# The cost of a linear average in the form of the paper (paper: `thm:noise-limit`(ii))

`NoiseCost.cost` bounds the second moment of `∑ w·(y_k - m)` over the midpoints of a run. Every linear function of the state
and of this sum has mean zero (`mean_zero`), so the second moment is a variance, and `average` states the bounds for
`K Var(w·ȳ_K)` with the average `ȳ_K` of `K` midpoints. `spread` is the condition on the spread for batch covariances with
eigenvalues at most `ζ`, also for `ζ = 0`.
-/

open Real Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.NfxCost

open DampCov NoiseCost
open NoiseLimit (lin Fin2 mk spread_of_max)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {B : Type*} [Fintype B] {p : B → ℝ} {n : B → E} {m : E} {h q : ℝ} {H : E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
/-- `thm:noise-limit`, the sentence before part (i): if every batch covariance is positive semidefinite with eigenvalues at
most `ζ ≥ 0`, then `E (Z_b - Z)² ≤ ζ Z`. -/
theorem spread {Zb : B → E →L[ℝ] E} {Z : E →L[ℝ] E} {ζ : ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (ζ0 : 0 ≤ ζ)
    (hZ : ∀ e, ∑ b, p b • Zb b e = Z e) (sZ : ∀ b x y, ⟪Zb b x, y⟫ = ⟪x, Zb b y⟫) (Z0 : ∀ b x, 0 ≤ ⟪Zb b x, x⟫)
    (mx : ∀ b x, ⟪Zb b x, x⟫ ≤ ζ * ‖x‖ ^ 2) (e : E) : ∑ b, p b * ‖Zb b e - Z e‖ ^ 2 ≤ ζ * ⟪Z e, e⟫ := by
  refine le_of_forall_pos_le_add fun δ δ0 => ?_
  obtain ⟨t, ht⟩ : ∃ t, t = δ / (|⟪Z e, e⟫| + 1) := ⟨_, rfl⟩
  have a0 := abs_nonneg ⟪Z e, e⟫
  have t0 : 0 < t := by rw [ht]; positivity
  have k := spread_of_max p0 p1 (by linarith : 0 < ζ + t) hZ sZ Z0 (fun b x => (mx b x).trans (by
    have := mul_nonneg t0.le (sq_nonneg ‖x‖); linarith)) e
  have l : t * ⟪Z e, e⟫ ≤ δ := by
    calc t * ⟪Z e, e⟫ ≤ t * (|⟪Z e, e⟫| + 1) := by gcongr; linarith [le_abs_self ⟪Z e, e⟫]
      _ = δ := by rw [ht]; field_simp
  linarith

variable [MeasurableSpace E] [BorelSpace E]

/-- Without a refresh, every linear function of the state and of the sum of the midpoints keeps the mean zero. -/
theorem mean_zero {K : B → E →L[ℝ] E} {A J V : E →L[ℝ] E} (S : Step p K A H J V h 1 0 q) (hn : ∑ b, p b • n b = 0)
    {X : Measure (E × E)} (hX : Fin2 m X) (hm : ∀ z, ∫ w, lin m z w ∂X = 0) (k : ℕ) :
    IsProbabilityMeasure (law p K H n m h (X.prod (Measure.dirac 0)) k) ∧ ∀ z w,
      Integrable (fn m z w) (law p K H n m h (X.prod (Measure.dirac 0)) k) ∧
      ∫ x, fn m z w x ∂law p K H n m h (X.prod (Measure.dirac 0)) k = 0 := by
  induction k with
  | zero =>
    have := hX.1
    have mm : Measurable fun x : E × E => (x, (0 : E)) := by fun_prop
    have ef : ∀ z w x, fn m z w (x, (0 : E)) = lin m z x := fun z w x => by simp [fn]
    change IsProbabilityMeasure (X.prod (Measure.dirac (0 : E))) ∧ ∀ z w, Integrable (fn m z w) (X.prod (Measure.dirac 0)) ∧
      ∫ x, fn m z w x ∂X.prod (Measure.dirac 0) = 0
    rw [Measure.prod_dirac]
    refine ⟨(Measure.isProbabilityMeasure_map_iff mm.aemeasurable).mpr inferInstance, fun z w => ⟨?_, ?_⟩⟩
    · rw [integrable_map_measure (fn_meas z w).aestronglyMeasurable mm.aemeasurable]
      exact ((hX.2 z).integrable one_le_two).congr (.of_forall fun x => (ef z w x).symm)
    · rw [integral_map mm.aemeasurable (fn_meas z w).aestronglyMeasurable]; simp only [ef]; exact hm z
  | succ k ih =>
    obtain ⟨Y, hY⟩ : ∃ Y, Y = law p K H n m h (X.prod (Measure.dirac 0)) k := ⟨_, rfl⟩
    have s : law p K H n m h (X.prod (Measure.dirac 0)) (k + 1) = nxt p K H n m h Y := by
      rw [hY]; exact Function.iterate_succ_apply' _ _ _
    rw [← hY] at ih
    obtain ⟨pr, ih⟩ := ih
    have fin : ∀ b, IsProbabilityMeasure (Y.map (stp H m h (K b) (n b))) := fun b =>
      (Measure.isProbabilityMeasure_map_iff (stp_meas _ _).aemeasurable).mpr inferInstance
    rw [s]
    refine ⟨⟨?_⟩, fun z w => ?_⟩
    · simp only [nxt, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => S.p0 b, S.p1, ENNReal.ofReal_one]
    · have I := int_nxt (n := n) (K := K) (H := H) (h := h) (m := m) S.p0 (fn_meas (m := m) z w) (X := Y) fun b => by
        simp only [fn_step S]; exact (ih _ _).1.add (integrable_const _)
      refine ⟨I.1, I.2.trans ?_⟩
      have e : ∀ b, ∫ x, fn m z w (stp H m h (K b) (n b) x) ∂Y = h * ⟪ee h 1 z, n b⟫ := fun b => by
        simp only [fn_step S]
        rw [integral_add (ih _ _).1 (integrable_const _), (ih _ _).2]; simp
      simp only [e]
      exact sum_n hn _

/-- **`thm:noise-limit`, part (ii).** Damping `1 - Z_b / 2`, no other refresh, a start with mean `(m, 0)` and second moments
at most `diag(H⁻¹, 1)`. The average `m + x.2 / K` of `K` midpoints satisfies `S - C / √K ≤ K Var(w·ȳ_K) ≤ (1 - ζ / (4 - q))⁻¹
S + C / √K` with `S = wᵀ H⁻¹ Σ H⁻¹ w`, where `Σ = E (n nᵀ)` is the covariance of the score noise. -/
theorem average {Zb : B → E →L[ℝ] E} {Z : E →L[ℝ] E} {ζ : ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h)
    (hZ : ∀ e, ∑ b, p b • Zb b e = Z e) (sZ : ∀ b x y, ⟪Zb b x, y⟫ = ⟪x, Zb b y⟫)
    (hn : ∑ b, p b • n b = 0) (cov : ∀ e, ⟪Z e, e⟫ = ∑ b, p b * (h * ⟪e, n b⟫) ^ 2)
    (q0 : 0 < q) (Qq : ∀ x, ⟪Z x, x⟫ + h ^ 2 * ⟪H x, x⟫ ≤ q * ‖x‖ ^ 2) (ζ0 : 0 ≤ ζ) (hq : q + ζ < 4)
    (sp : ∀ e, ∑ b, p b * ‖Zb b e - Z e‖ ^ 2 ≤ ζ * ⟪Z e, e⟫) :
    ∃ J : E →L[ℝ] E, (∀ x, H (J x) = x) ∧ ∀ X : Measure (E × E), Fin2 m X → (∀ z, ∫ w, lin m z w ∂X = 0) →
      (∀ z, ∫ w, lin m z w ^ 2 ∂X ≤ ⟪z.1, J z.1⟫ + ‖z.2‖ ^ 2) → ∀ w, ∃ C, ∀ K : ℕ, 0 < K →
        ∑ b, p b * ⟪J w, n b⟫ ^ 2 - C / √K ≤
          K * Var[fun x : (E × E) × E => ⟪w, m + (1 / (K : ℝ)) • x.2⟫;
            law p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) H n m h (X.prod (Measure.dirac 0)) K] ∧
        K * Var[fun x : (E × E) × E => ⟪w, m + (1 / (K : ℝ)) • x.2⟫;
            law p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) H n m h (X.prod (Measure.dirac 0)) K] ≤
          (1 - ζ / (4 - q))⁻¹ * ∑ b, p b * ⟪J w, n b⟫ ^ 2 + C / √K := by
  obtain ⟨J, HJ, main⟩ := NoiseCost.cost (m := m) p0 p1 sH posH h0 hZ sZ hn cov q0 Qq ζ0 hq sp
  have Z0 : ∀ e, 0 ≤ ⟪Z e, e⟫ := fun e => by rw [cov]; exact sum_nonneg fun b _ => mul_nonneg (p0 b) (sq_nonneg _)
  obtain ⟨J', V, S⟩ := mk (s := 0) (c := 1) p0 p1 sH posH h0 (by norm_num) hZ sZ Z0 q0 Qq (by linarith)
  refine ⟨J, HJ, fun X hX hm hs w => ?_⟩
  obtain ⟨C, hC⟩ := main X hX hm hs w
  refine ⟨2 * |C|, fun K K0 => ?_⟩
  obtain ⟨c1, c2⟩ := hC K
  obtain ⟨pr, z0⟩ := mean_zero S hn hX hm K
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = law p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) H n m h
    (X.prod (Measure.dirac 0)) K := ⟨_, rfl⟩
  rw [← hμ] at c1 c2 pr z0 ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ b, p b * ⟪J w, n b⟫ ^ 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (1 - ζ / (4 - q))⁻¹ := ⟨_, rfl⟩
  rw [← hs, ← ha] at c2 ⊢
  rw [← hs] at c1
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have K1 : (1 : ℝ) ≤ √K := one_le_sqrt.mpr (by exact_mod_cast K0)
  have sK : √(K : ℝ) * √K = K := mul_self_sqrt K0'.le
  -- the variance is the second moment of the sum over `K²`
  have mz : ∫ x : (E × E) × E, ⟪w, x.2⟫ ∂μ = 0 := by
    have := (z0 0 w).2
    simpa [fn, lin] using this
  have me : Measurable fun x : (E × E) × E => ⟪w, x.2⟫ := by fun_prop
  have v : K * Var[fun x : (E × E) × E => ⟪w, m + (1 / (K : ℝ)) • x.2⟫; μ] = (∫ x, ⟪w, x.2⟫ ^ 2 ∂μ) / K := by
    have e : (fun x : (E × E) × E => ⟪w, m + (1 / (K : ℝ)) • x.2⟫) = fun x => ⟪w, m⟫ + 1 / (K : ℝ) * ⟪w, x.2⟫ := by
      funext x; rw [inner_add_right, inner_smul_right]
    rw [e, variance_const_add (me.const_mul _).aestronglyMeasurable, variance_const_mul,
      variance_of_integral_eq_zero me.aemeasurable mz]
    field_simp
  -- the error
  have er : C * (√K + 1) / K ≤ 2 * |C| / √K := by
    rw [div_le_div_iff₀ K0' (by linarith)]
    calc C * (√K + 1) * √K ≤ |C| * (√K + 1) * √K := by gcongr; exact le_abs_self C
      _ ≤ |C| * (√K + √K) * √K := by gcongr
      _ = 2 * |C| * (√K * √K) := by ring
      _ = _ := by rw [sK]
  rw [v]
  constructor
  · have : (K * s - C * (√K + 1)) / K ≤ (∫ x, ⟪w, x.2⟫ ^ 2 ∂μ) / K := by gcongr
    have e : (K * s - C * (√K + 1)) / K = s - C * (√K + 1) / K := by field_simp
    linarith
  · have : (∫ x, ⟪w, x.2⟫ ^ 2 ∂μ) / K ≤ (a * (K * s) + C * (√K + 1)) / K := by gcongr
    have e : (a * (K * s) + C * (√K + 1)) / K = a * s + C * (√K + 1) / K := by field_simp
    linarith

end RTS.NfxCost
