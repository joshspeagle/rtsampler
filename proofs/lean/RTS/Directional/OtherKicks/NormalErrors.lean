import RTS.Cost.CostLaw.EstimatedCovarianceExcess
import RTS.Directional.OtherKicks.SkewedNoise

/-!
# Kicks with normal errors (paper on the thermostat: `sec:relation`, online appendix: `prop:s-other-kicks`)

The errors `ε j` of the `B` data of a batch are independent with the law `κ = N(0, C)`. `Ẑ` is the single estimate and `n` the mean of the errors.
For normal errors `Ẑ` and `n` are independent (`RTS.MidpointOrder.mean_indep` in the archive). `Z = (h² / B) C` is the mean of `Ẑ`.

* `kick_form`: **the second moments of `M v + h N n`** for symmetric matrices `M` and `N` that are functions of `Ẑ` and a standard normal velocity
  `v`: `E (a · (M v + h N n))² = E |M a|² + E (N a · Z N a)`.
* `Zhat_mean_form`, `Zhat_cube`: the mean of `Ẑ`, and `E |Ẑ|³ ≤ 15 (h² tr C / (B - 1))³`.
* `mean_mul_sq_le`, `mean_norm_le`: `E X E X² ≤ E X³` for `X ≥ 0`, and `|Z| ≤ E |Ẑ|`.
-/

open MeasureTheory Measure ProbabilityTheory Finset
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RTS.OtherKicks

open MidpointOrder (Gs)
open ConstFrictionMoments (HI)
open OneDatum (tr)

/-- `E X E X² ≤ E X³` for a random number `X ≥ 0`. -/
theorem mean_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (mX : AEStronglyMeasurable X P)
    (X0 : ∀ ω, 0 ≤ X ω) (i3 : Integrable (fun ω => X ω ^ 3) P) : Integrable X P ∧ Integrable (fun ω => X ω ^ 2) P ∧
    (∫ ω, X ω ∂P) * ∫ ω, X ω ^ 2 ∂P ≤ ∫ ω, X ω ^ 3 ∂P := by
  have i1 : Integrable X P := ((integrable_const (1 : ℝ)).add i3).mono' mX (.of_forall fun ω => by
    have := X0 ω
    change ‖X ω‖ ≤ 1 + X ω ^ 3
    rw [Real.norm_of_nonneg this]
    nlinarith [sq_nonneg (X ω - 1), mul_nonneg this (sq_nonneg (X ω - 1))])
  have i2 : Integrable (fun ω => X ω ^ 2) P := ((integrable_const (1 : ℝ)).add i3).mono' (mX.pow 2) (.of_forall fun ω => by
    have := X0 ω
    change ‖X ω ^ 2‖ ≤ 1 + X ω ^ 3
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (X ω - 1), mul_nonneg this (sq_nonneg (X ω - 1))])
  refine ⟨i1, i2, ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ∫ ω, X ω ∂P := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; exact integral_nonneg X0
  have i : Integrable (fun ω => t * X ω ^ 2 + t ^ 2 * X ω - t ^ 3) P := ((i2.const_mul t).add (i1.const_mul (t ^ 2))).sub (integrable_const _)
  have m := integral_mono i i3 fun ω => by
    have := X0 ω
    change t * X ω ^ 2 + t ^ 2 * X ω - t ^ 3 ≤ X ω ^ 3
    nlinarith [mul_nonneg (add_nonneg this t0) (sq_nonneg (X ω - t))]
  have i12 : Integrable (fun ω => t * X ω ^ 2 + t ^ 2 * X ω) P := (i2.const_mul t).add (i1.const_mul (t ^ 2))
  rw [integral_sub i12 (integrable_const _), integral_add (i2.const_mul t) (i1.const_mul (t ^ 2)), integral_const_mul, integral_const_mul,
    ← ht] at m
  simp only [integral_const, probReal_univ, one_smul] at m
  rw [← ht]
  linarith [pow_succ t 2]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : Type*} [Fintype J]

/-- The norm of the estimate is at most its trace. -/
theorem Zhat_norm_le (hB : 2 ≤ Fintype.card J) (h : ℝ) (ε : J → E) :
    ‖Zhat h ε‖ ≤ h ^ 2 / (Fintype.card J * (Fintype.card J - 1)) * ∑ j, ‖ε j‖ ^ 2 := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hB
  have c : 0 ≤ h ^ 2 / ((Fintype.card J : ℝ) * (Fintype.card J - 1)) := div_nonneg (sq_nonneg h) (mul_nonneg (by linarith) (by linarith))
  rw [Zhat, norm_smul, Real.norm_of_nonneg c]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) c
  have e : ∀ j, ‖(innerSL ℝ (ε j - mean ε)).smulRight (ε j - mean ε)‖ = ‖ε j‖ ^ 2 - 2 * ⟪ε j, mean ε⟫ + ‖mean ε‖ ^ 2 := fun j => by
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, ← pow_two, norm_sub_sq_real]
  have s : ∑ j, ⟪ε j, mean ε⟫ = Fintype.card J * ‖mean ε‖ ^ 2 := by
    have : ∑ j, ε j = (Fintype.card J : ℝ) • mean ε := by rw [mean, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
    rw [← sum_inner, this, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [e]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, s, sum_const, card_univ, nsmul_eq_mul]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Fintype.card J) (sq_nonneg ‖mean ε‖)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq J] [Nonempty J] {κ : Measure E} {C S : E →L[ℝ] E}

/-- The mean of the estimate is `Z = (h² / B) C`. -/
theorem Zhat_mean_form (G : Gs κ C S) (hB : 2 ≤ Fintype.card J) (h : ℝ) (a f : E) :
    HI (batch J κ) (fun ε => ⟪Zhat h ε a, f⟫) ⟪(h ^ 2 / Fintype.card J : ℝ) • C a, f⟫ := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hB
  have n1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by linarith
  refine ((MidpointOrder.Ar_mean (J := J) G a f).mul (h ^ 2 / (Fintype.card J * (Fintype.card J - 1)))).congr (fun ε => ?_) ?_
  · rw [Zhat_apply, real_inner_smul_left]; rfl
  · rw [real_inner_smul_left]; field_simp

/-- **The third moment of the estimate** is of the order `h⁶`. -/
theorem Zhat_cube (G : Gs κ C S) (hB : 2 ≤ Fintype.card J) (h : ℝ) : Integrable (fun ε : J → E => ‖Zhat h ε‖ ^ 3) (batch J κ) ∧
    ∫ ε : J → E, ‖Zhat h ε‖ ^ 3 ∂batch J κ ≤ 15 * (h ^ 2 * tr C / (Fintype.card J - 1)) ^ 3 := by
  have := G.law.prob
  obtain ⟨i6, v6⟩ := G.norm6
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hB
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card J := ⟨_, rfl⟩
  rw [← hN] at N2
  have n1 : 0 < N - 1 := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = h ^ 2 / (N * (N - 1)) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; exact div_nonneg (sq_nonneg h) (by nlinarith)
  have I : Integrable (fun ε : J → E => c ^ 3 * (N ^ 2 * ∑ j, ‖ε j‖ ^ 6)) (batch J κ) :=
    ((integrable_finsetSum _ fun j _ => batch_integrable (f := fun e : E => ‖e‖ ^ 6) i6 j).const_mul _).const_mul _
  have b : ∀ ε : J → E, ‖Zhat h ε‖ ^ 3 ≤ c ^ 3 * (N ^ 2 * ∑ j, ‖ε j‖ ^ 6) := fun ε => by
    have a := Zhat_norm_le hB h ε
    rw [← hN, ← hc] at a
    have p := pow_sum_div_card_le_sum_pow (s := (univ : Finset J)) (f := fun j => ‖ε j‖ ^ 2) (fun j _ => sq_nonneg _) 2
    rw [card_univ, ← hN, div_le_iff₀ (by positivity)] at p
    have e : ∀ j, (‖ε j‖ ^ 2) ^ (2 + 1) = ‖ε j‖ ^ 6 := fun j => by ring
    simp only [e] at p
    calc ‖Zhat h ε‖ ^ 3 ≤ (c * ∑ j, ‖ε j‖ ^ 2) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) a 3
      _ = c ^ 3 * (∑ j, ‖ε j‖ ^ 2) ^ (2 + 1) := by ring
      _ ≤ c ^ 3 * (N ^ 2 * ∑ j, ‖ε j‖ ^ 6) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have J1 : Integrable (fun ε : J → E => ‖Zhat h ε‖ ^ 3) (batch J κ) :=
    I.mono' ((Zhat_continuous h).norm.pow 3).aestronglyMeasurable (.of_forall fun ε => by rw [Real.norm_of_nonneg (by positivity)]; exact b ε)
  refine ⟨J1, (integral_mono J1 I b).trans ?_⟩
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => batch_integrable (f := fun e : E => ‖e‖ ^ 6) i6 j]
  simp only [batch_integral (f := fun e : E => ‖e‖ ^ 6) i6.aestronglyMeasurable, sum_const, card_univ, nsmul_eq_mul, ← hN]
  calc c ^ 3 * (N ^ 2 * (N * ∫ x, ‖x‖ ^ 6 ∂κ)) ≤ c ^ 3 * (N ^ 2 * (N * (15 * tr C ^ 3))) := by gcongr
    _ = _ := by rw [hc]; field_simp

/-- The norm of the mean is at most the mean of the norm. -/
theorem mean_norm_le (G : Gs κ C S) (hB : 2 ≤ Fintype.card J) (h : ℝ) (i : Integrable (fun ε : J → E => ‖Zhat h ε‖) (batch J κ)) :
    ‖(h ^ 2 / Fintype.card J : ℝ) • C‖ ≤ ∫ ε : J → E, ‖Zhat h ε‖ ∂batch J κ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _) fun x => ?_
  obtain ⟨w, hw⟩ : ∃ w, w = ((h ^ 2 / Fintype.card J : ℝ) • C) x := ⟨_, rfl⟩
  rw [← hw]
  obtain ⟨i1, v1⟩ := Zhat_mean_form (J := J) G hB h x w
  have e : ‖w‖ * ‖w‖ ≤ (∫ ε : J → E, ‖Zhat h ε‖ ∂batch J κ) * ‖x‖ * ‖w‖ := by
    have a : ‖w‖ * ‖w‖ = ∫ ε : J → E, ⟪Zhat h ε x, w⟫ ∂batch J κ := by
      rw [v1, ← real_inner_self_eq_norm_mul_norm]
      exact congrArg (fun u : E => ⟪u, w⟫) hw
    rw [a, mul_assoc, ← integral_mul_const]
    refine integral_mono i1 (i.mul_const _) fun ε => ?_
    calc ⟪Zhat h ε x, w⟫ ≤ ‖Zhat h ε x‖ * ‖w‖ := real_inner_le_norm _ _
      _ ≤ ‖Zhat h ε‖ * ‖x‖ * ‖w‖ := mul_le_mul_of_nonneg_right ((Zhat h ε).le_opNorm x) (norm_nonneg _)
      _ = _ := by ring
  rcases (norm_nonneg w).eq_or_lt with z | z
  · rw [← z]; exact mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _)
  · exact le_of_mul_le_mul_right e z

/-! ### The second moments of a kick -/

/-- The noise `u · n`, for a bounded vector `u` that depends on the estimate only. The estimate and the mean are independent. -/
theorem noise_square (G : Gs κ C S) {u : (J → E) → E} (cu : Continuous u) {K : ℝ} (bu : ∀ ε, ‖u ε‖ ≤ K)
    (hu : ∀ p, u (MidpointOrder.sh p) = u p.1) : Integrable (fun ε => ⟪C (u ε), u ε⟫) (batch J κ) ∧
    HI (batch J κ) (fun ε => ⟪u ε, mean ε⟫ ^ 2) ((Fintype.card J : ℝ)⁻¹ * ∫ ε, ⟪C (u ε), u ε⟫ ∂batch J κ) := by
  have := G.law.prob
  have hn := MidpointOrder.cJ (J := J)
  have mu : Measurable u := cu.measurable
  have ma : Measurable (mean : (J → E) → E) := mean_continuous.measurable
  have K0 : 0 ≤ K := (norm_nonneg _).trans (bu 0)
  have av : ∀ ε : J → E, MidpointOrder.av ε = mean ε := fun _ => rfl
  have sq : Integrable (fun ε : J → E => ‖mean ε‖ ^ 2) (batch J κ) := MidpointOrder.av_sq_int G
  have iC : Integrable (fun ε => ⟪C (u ε), u ε⟫) (batch J κ) := by
    refine Integrable.of_bound (C := ‖C‖ * K * K) (by fun_prop) (.of_forall fun ε => ?_)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ((C.le_opNorm _).trans ?_) (bu ε) (norm_nonneg _) (by positivity))
    exact mul_le_mul_of_nonneg_left (bu ε) (norm_nonneg _)
  refine ⟨iC, ?_⟩
  have bd : ∀ ε ε' : J → E, ⟪u ε, mean ε'⟫ ^ 2 ≤ K ^ 2 * ‖mean ε'‖ ^ 2 := fun ε ε' => by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (bu ε) (norm_nonneg _))) 2
  have i1 : Integrable (fun ε => ⟪u ε, mean ε⟫ ^ 2) (batch J κ) := by
    refine (sq.const_mul (K ^ 2)).mono' (by fun_prop) (.of_forall fun ε => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact bd _ _
  refine ⟨i1, ?_⟩
  have law : ((batch J κ).prod (batch J κ)).map MidpointOrder.sh = batch J κ := MidpointOrder.law_shift G
  have e1 : ∫ ε, ⟪u ε, mean ε⟫ ^ 2 ∂batch J κ = ∫ p, ⟪u p.1, mean p.2⟫ ^ 2 ∂(batch J κ).prod (batch J κ) := by
    conv_lhs => rw [← law]
    rw [integral_map MidpointOrder.sh_meas.aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    beta_reduce
    rw [hu, ← av, MidpointOrder.av_sh, av]
  have i2 : Integrable (fun p : (J → E) × (J → E) => ⟪u p.1, mean p.2⟫ ^ 2) ((batch J κ).prod (batch J κ)) := by
    refine ((sq.comp_snd (batch J κ)).const_mul (K ^ 2)).mono' (by fun_prop) (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact bd _ _
  rw [e1, integral_prod _ i2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ε => ?_)
  have t := (MidpointOrder.HI_mean (J := J) G (g := fun x => ⟪x, u ε⟫ * ⟪x, u ε⟫) (by fun_prop) (G.two (u ε) (u ε))).mul (Fintype.card J : ℝ)⁻¹
  refine Eq.trans ?_ t.2
  refine integral_congr_ae (.of_forall fun ε' => ?_)
  change ⟪u ε, mean ε'⟫ ^ 2 = (Fintype.card J : ℝ)⁻¹ * (⟪√(Fintype.card J : ℝ) • mean ε', u ε⟫ * ⟪√(Fintype.card J : ℝ) • mean ε', u ε⟫)
  rw [real_inner_smul_left, mul_mul_mul_comm, Real.mul_self_sqrt hn.le, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul, real_inner_comm]; ring

/-- **The second moments of a kick `M v + h N n` with normal errors.** The matrices `M ε` and `N ε` are symmetric and depend on the estimate only, and
`v` is a standard normal velocity. -/
theorem kick_form (G : Gs κ C S) (h : ℝ) {M N : (J → E) → E →L[ℝ] E} (a : E) (cM : Continuous fun ε => M ε a) (cN : Continuous fun ε => N ε a)
    (sM : ∀ ε x y, ⟪M ε x, y⟫ = ⟪x, M ε y⟫) (sN : ∀ ε x y, ⟪N ε x, y⟫ = ⟪x, N ε y⟫) (iM : Integrable (fun ε => ‖M ε a‖ ^ 2) (batch J κ)) {K : ℝ}
    (bN : ∀ ε, ‖N ε a‖ ≤ K) (shN : ∀ p, N (MidpointOrder.sh p) a = N p.1 a) :
    ∫ p, ⟪a, M p.1 p.2 + h • N p.1 (mean p.1)⟫ ^ 2 ∂(batch J κ).prod (stdGaussian E) =
      ∫ ε, ‖M ε a‖ ^ 2 ∂batch J κ + ∫ ε, ⟪(h ^ 2 / Fintype.card J : ℝ) • C (N ε a), N ε a⟫ ∂batch J κ := by
  have := G.law.prob
  obtain ⟨-, i2, v2⟩ := noise_square (J := J) G cN bN shN
  have ma : Continuous (mean : (J → E) → E) := mean_continuous
  have g2 : ∀ u : E, HI (stdGaussian E) (fun ζ => ⟪u, ζ⟫ ^ 2) (‖u‖ ^ 2) := fun u =>
    (MidpointOrder.std_pow u 2).congr (fun ζ => by rw [real_inner_comm]) (by simp [ConstFrictionMoments.mom])
  have g1 : ∀ u : E, ∫ ζ, ⟪u, ζ⟫ ∂stdGaussian E = 0 := fun u =>
    ((MidpointOrder.std_pow u 1).congr (g := fun ζ => ⟪u, ζ⟫) (fun ζ => by rw [real_inner_comm, pow_one])
      (by simp [ConstFrictionMoments.mom] : ConstFrictionMoments.mom 1 0 (‖u‖ ^ 2) = 0)).2
  have gn : Integrable (fun ζ : E => ‖ζ‖ ^ 2) (stdGaussian E) := (IsGaussian.memLp_id (stdGaussian E) 2 (by norm_num)).integrable_norm_pow two_ne_zero
  let f₁ : (J → E) × E → ℝ := fun p => ⟪M p.1 a, p.2⟫
  let f₂ : (J → E) → ℝ := fun ε => h * ⟪N ε a, mean ε⟫
  have cf₁ : Continuous f₁ := by fun_prop
  have cf₂ : Continuous f₂ := by fun_prop
  have s₁ : Integrable (fun p => f₁ p ^ 2) ((batch J κ).prod (stdGaussian E)) := by
    refine (iM.mul_prod gn).mono' (cf₁.pow 2).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have s₂ : HI (batch J κ) (fun ε => f₂ ε ^ 2) (∫ ε, ⟪(h ^ 2 / Fintype.card J : ℝ) • C (N ε a), N ε a⟫ ∂batch J κ) :=
    (HI.mul ⟨i2, v2⟩ (h ^ 2)).congr (fun ε => by simp only [f₂]; ring) (by
      simp only [real_inner_smul_left]; rw [integral_const_mul]; ring)
  have l₁ : MemLp f₁ 2 ((batch J κ).prod (stdGaussian E)) := (memLp_two_iff_integrable_sq cf₁.aestronglyMeasurable).mpr s₁
  have l₂ : MemLp (fun p : (J → E) × E => f₂ p.1) 2 ((batch J κ).prod (stdGaussian E)) :=
    (memLp_two_iff_integrable_sq (cf₂.comp continuous_fst).aestronglyMeasurable).mpr (s₂.1.comp_fst (stdGaussian E))
  have ic : Integrable (fun p : (J → E) × E => f₂ p.1 * f₁ p) ((batch J κ).prod (stdGaussian E)) := l₂.integrable_mul l₁
  have e : ∀ p : (J → E) × E, ⟪a, M p.1 p.2 + h • N p.1 (mean p.1)⟫ ^ 2 = f₁ p ^ 2 + (2 * (f₂ p.1 * f₁ p) + f₂ p.1 ^ 2) := fun p => by
    have : ⟪a, M p.1 p.2 + h • N p.1 (mean p.1)⟫ = f₁ p + f₂ p.1 := by
      rw [inner_add_right, real_inner_smul_right, ← sM, ← sN]
    rw [this]; ring
  have i3 : Integrable (fun p : (J → E) × E => 2 * (f₂ p.1 * f₁ p) + f₂ p.1 ^ 2) ((batch J κ).prod (stdGaussian E)) :=
    (ic.const_mul 2).add (s₂.1.comp_fst (stdGaussian E))
  simp only [e]
  rw [integral_add s₁ i3, integral_add (ic.const_mul 2) (s₂.1.comp_fst (stdGaussian E)), integral_const_mul, integral_prod _ ic,
    integral_prod _ s₁, integral_fun_fst (fun ε => f₂ ε ^ 2), s₂.2]
  have z : ∀ ε, ∫ ζ, f₂ ε * f₁ (ε, ζ) ∂stdGaussian E = 0 := fun ε => by
    rw [integral_const_mul]; simp only [f₁]; rw [g1, mul_zero]
  have w : ∀ ε, ∫ ζ, f₁ (ε, ζ) ^ 2 ∂stdGaussian E = ‖M ε a‖ ^ 2 := fun ε => (g2 (M ε a)).2
  simp only [z, w]
  simp

end RTS.OtherKicks
