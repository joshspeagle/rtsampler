import RTS.Directional.OtherKicks.NormalErrors
import RTS.Directional.OtherKicks.KickExpansion

/-!
# The second moments of the velocity after the kicks of mCCAdL and NOGIN (paper on the thermostat: `sec:relation`, online appendix: `prop:s-other-kicks`)

The errors of the `B` data of a batch are independent with the law `κ = N(0, C)`, the velocity `v` is standard normal and independent of them, and
`Z = (h² / B) C` is the mean of the single estimate `Ẑ`. The three theorems give the quadratic form of the matrix `E[v⁺ v⁺ᵀ]` for every vector `a`.

* `simple_kick`: `v⁺ = (I - Ẑ/2) v + h n` has `I + Z²/4 + (E Ẑ² - Z²)/4`, exactly.
* `mccadl_kick`: `v⁺ = exp (-Ẑ/2) (v + h n)` has `I - Z²/2 + (E Ẑ² - Z²)/2` up to `(2/3) E |Ẑ|³`.
* `nogin_kick`: `v⁺ = (2 P - I) v + h P n` with `P = (I + Ẑ/4)⁻¹` has `I + (E Ẑ² - Z²)/2` up to `(3/8) E |Ẑ|³`.
* `third_order`: `E |Ẑ|³ ≤ 15 (h² tr C / (B - 1))³`, so the remainders are of the order `h⁶`.
* `kicks_standard`: the example `C = I`, which shows that the hypotheses can hold.
-/

open MeasureTheory Measure ProbabilityTheory Finset
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RTS.OtherKicks

open MidpointOrder (Gs)
open ConstFrictionMoments (HI)
open GaussOp (IsN)
open OneDatum (tr)

/-- Two integrands that differ by at most `R` have integrals that differ by at most the integral of `R`. -/
theorem integral_close {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A M R : Ω → ℝ} (iA : Integrable A P) (iM : Integrable M P)
    (iR : Integrable R P) (h : ∀ ω, |A ω - M ω| ≤ R ω) : |∫ ω, A ω ∂P - ∫ ω, M ω ∂P| ≤ ∫ ω, R ω ∂P := by
  rw [← integral_sub iA iM]
  exact abs_integral_le_integral_abs.trans (integral_mono (iA.sub iM).abs iR h)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : Type*} [Fintype J] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [DecidableEq J] [Nonempty J] {κ : Measure E} {C S : E →L[ℝ] E}

theorem Zhat_shift (h : ℝ) (p : (J → E) × (J → E)) : Zhat h (MidpointOrder.sh p) = Zhat h p.1 := MidpointOrder.Zh_sh h p

/-- What the proofs need from the first three moments of the estimate. -/
theorem moments (G : Gs κ C S) (hB : 2 ≤ Fintype.card J) (h : ℝ) (a : E) :
    Integrable (fun ε : J → E => ‖Zhat h ε‖ ^ 2) (batch J κ) ∧ Integrable (fun ε : J → E => ‖Zhat h ε‖ ^ 3) (batch J κ) ∧
    Integrable (fun ε : J → E => ‖Zhat h ε a‖ ^ 2) (batch J κ) ∧
    ‖(h ^ 2 / Fintype.card J : ℝ) • C‖ * ∫ ε : J → E, ‖Zhat h ε‖ ^ 2 ∂batch J κ ≤ ∫ ε : J → E, ‖Zhat h ε‖ ^ 3 ∂batch J κ := by
  have := G.law.prob
  have cZ := Zhat_continuous (J := J) (E := E) h
  obtain ⟨i3, -⟩ := Zhat_cube (J := J) G hB h
  obtain ⟨i1, i2, m⟩ := mean_mul_sq_le cZ.norm.aestronglyMeasurable (fun _ => norm_nonneg _) i3
  refine ⟨i2, i3, ?_, (mul_le_mul_of_nonneg_right (mean_norm_le G hB h i1) (integral_nonneg fun _ => sq_nonneg _)).trans m⟩
  refine (i2.mul_const (‖a‖ ^ 2)).mono' ((cZ.clm_apply continuous_const).norm.pow 2).aestronglyMeasurable (.of_forall fun ε => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((Zhat h ε).le_opNorm a) 2

/-- **The kick with the friction `I - Ẑ/2` on the old velocity alone**, for comparison: `E[v⁺ v⁺ᵀ] = I + Z²/4 + (E Ẑ² - Z²)/4`, without a
remainder. -/
theorem simple_kick (G : Gs κ C S) (hB : 2 ≤ Fintype.card J) (h : ℝ) (a : E) :
    ∫ p, ⟪a, p.2 - (1 / 2 : ℝ) • Zhat h p.1 p.2 + h • mean p.1⟫ ^ 2 ∂(batch J κ).prod (stdGaussian E) =
      ‖a‖ ^ 2 + 1 / 4 * ‖(h ^ 2 / Fintype.card J : ℝ) • C a‖ ^ 2 +
        1 / 4 * (∫ ε : J → E, ‖Zhat h ε a‖ ^ 2 ∂batch J κ - ‖(h ^ 2 / Fintype.card J : ℝ) • C a‖ ^ 2) := by
  have := G.law.prob
  have cZ := Zhat_continuous (J := J) (E := E) h
  obtain ⟨-, -, ia, -⟩ := moments (J := J) G hB h a
  obtain ⟨j1, v1⟩ := Zhat_mean_form (J := J) G hB h a a
  let M : (J → E) → E →L[ℝ] E := fun ε => 1 - (1 / 2 : ℝ) • Zhat h ε
  have Ma : ∀ ε, ‖M ε a‖ ^ 2 = ‖a‖ ^ 2 - ⟪Zhat h ε a, a⟫ + 1 / 4 * ‖Zhat h ε a‖ ^ 2 := fun ε => by
    change ‖a - (1 / 2 : ℝ) • Zhat h ε a‖ ^ 2 = _
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), real_inner_comm]; ring
  have i0 : Integrable (fun ε : J → E => ‖a‖ ^ 2 - ⟪Zhat h ε a, a⟫) (batch J κ) := (integrable_const _).sub j1
  have iM : Integrable (fun ε => ‖M ε a‖ ^ 2) (batch J κ) := by simp only [Ma]; exact i0.add (ia.const_mul _)
  have k := kick_form (J := J) G h (M := M) (N := fun _ => 1) a ((continuous_const.sub (cZ.const_smul (1 / 2 : ℝ))).clm_apply continuous_const)
    continuous_const (fun ε x y => by
      change ⟪x - (1 / 2 : ℝ) • Zhat h ε x, y⟫ = ⟪x, y - (1 / 2 : ℝ) • Zhat h ε y⟫
      rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, (Zhat_psd h ε).sym]) (fun _ _ _ => rfl) iM
    (K := ‖a‖) (fun _ => le_rfl) (fun _ => rfl)
  refine Eq.trans ?_ (k.trans ?_)
  · rfl
  · simp only [Ma]
    rw [integral_add i0 (ia.const_mul _), integral_sub (integrable_const _) j1, v1, integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    change _ + ⟪(h ^ 2 / Fintype.card J : ℝ) • C a, a⟫ = _
    ring

/-- The mean `Z` of the estimate is symmetric, and the means of `a · Ẑ f` are those of `Z`. -/
theorem mean_facts (G : Gs κ C S) (hB : 2 ≤ Fintype.card J) (h : ℝ) (a : E) : ∃ Z : E →L[ℝ] E, (h ^ 2 / Fintype.card J : ℝ) • C = Z ∧
    (∀ x, (h ^ 2 / Fintype.card J : ℝ) • C x = Z x) ∧ (∀ x y, ⟪Z x, y⟫ = ⟪x, Z y⟫) ∧
    ∀ f, HI (batch J κ) (fun ε => ⟪Zhat h ε a, f⟫) ⟪Z a, f⟫ :=
  ⟨(h ^ 2 / Fintype.card J : ℝ) • C, rfl, fun _ => rfl, fun x y => by
    change ⟪(h ^ 2 / Fintype.card J : ℝ) • C x, y⟫ = ⟪x, (h ^ 2 / Fintype.card J : ℝ) • C y⟫
    rw [real_inner_smul_left, real_inner_smul_right, G.symC], fun f => Zhat_mean_form (J := J) G hB h a f⟩

/-- The form of `Z` at a bounded continuous vector is integrable. -/
theorem form_integrable [IsProbabilityMeasure κ] (Z : E →L[ℝ] E) {u : (J → E) → E} (cu : Continuous u) {K : ℝ} (bu : ∀ ε, ‖u ε‖ ≤ K) :
    Integrable (fun ε => ⟪Z (u ε), u ε⟫) (batch J κ) := by
  have K0 : 0 ≤ K := (norm_nonneg _).trans (bu 0)
  refine Integrable.of_bound (C := ‖Z‖ * K * K) (by fun_prop) (.of_forall fun ε => (inner_le Z _ _).trans ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (bu ε) (norm_nonneg _)) (bu ε) (norm_nonneg _) (by positivity)

/-- **The kick of mCCAdL**, `v⁺ = exp (-Ẑ/2) (v + h n)`: with normal errors, `E[v⁺ v⁺ᵀ] = I - Z²/2 + (E Ẑ² - Z²)/2` up to a matrix whose norm is at
most `(2/3) E |Ẑ|³`. -/
theorem mccadl_kick (G : Gs κ C S) (hB : 2 ≤ Fintype.card J) (h : ℝ) (a : E) :
    |∫ p, ⟪a, NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h p.1) (p.2 + h • mean p.1)⟫ ^ 2 ∂(batch J κ).prod (stdGaussian E) -
      (‖a‖ ^ 2 - 1 / 2 * ‖(h ^ 2 / Fintype.card J : ℝ) • C a‖ ^ 2 +
        1 / 2 * (∫ ε : J → E, ‖Zhat h ε a‖ ^ 2 ∂batch J κ - ‖(h ^ 2 / Fintype.card J : ℝ) • C a‖ ^ 2))| ≤
      2 / 3 * (∫ ε : J → E, ‖Zhat h ε‖ ^ 3 ∂batch J κ) * ‖a‖ ^ 2 := by
  have := G.law.prob
  have cZ := Zhat_continuous (J := J) (E := E) h
  obtain ⟨i2, i3, ia, m⟩ := moments (J := J) G hB h a
  obtain ⟨Z, hZ, Za, Zs, mZ⟩ := mean_facts (J := J) G hB h a
  rw [hZ] at m
  rw [Za]
  obtain ⟨U, hU⟩ : ∃ U : (J → E) → E →L[ℝ] E, U = fun ε => NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε) := ⟨_, rfl⟩
  have Ue : ∀ ε, NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε) = U ε := fun ε => by rw [hU]
  have cU : Continuous fun ε => U ε a := by
    rw [hU]; exact (exp_cont.comp (cZ.const_smul (-(1 / 2) : ℝ))).clm_apply continuous_const
  have fU : ∀ ε, IsFn (Zhat h ε) (fun l => Real.exp (-(1 / 2) * l)) (U ε) := fun ε => by rw [hU]; exact isFn_exp (Zhat h ε) _
  have shU : ∀ p : (J → E) × (J → E), U (MidpointOrder.sh p) = U p.1 := fun p => by rw [hU]; simp only [Zhat_shift]
  have sU : ∀ ε x y, ⟪U ε x, y⟫ = ⟪x, U ε y⟫ := fun ε => (fU ε).sym (Zhat_psd h ε)
  have bU : ∀ ε, ‖U ε a‖ ≤ ‖a‖ := fun ε =>
    norm_le (Zhat_psd h ε) (fU ε) (G := 1) (g := fun _ => 1) (fun l x _ _ => (one_smul ℝ x).symm) (fun l l0 => by
      rw [abs_of_pos (Real.exp_pos _), abs_one]; exact Real.exp_le_one_iff.mpr (by linarith)) a
  have ex := fun ε : J → E => exp_expand (Zhat_psd h ε) Zs a
  simp only [Ue] at ex ⊢
  have iU : Integrable (fun ε => ‖U ε a‖ ^ 2) (batch J κ) := by
    refine Integrable.of_bound (C := ‖a‖ ^ 2) (cU.norm.pow 2).aestronglyMeasurable (.of_forall fun ε => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (bU ε) 2
  have iW := form_integrable (κ := κ) Z cU bU
  have k := kick_form (J := J) G h (M := U) (N := U) a cU cU sU sU iU bU fun p => by rw [shU]
  simp only [Za] at k
  have e : ∫ p, ⟪a, U p.1 (p.2 + h • mean p.1)⟫ ^ 2 ∂(batch J κ).prod (stdGaussian E) =
      ∫ ε, (‖U ε a‖ ^ 2 + ⟪Z (U ε a), U ε a⟫) ∂batch J κ := by
    rw [integral_add iU iW, ← k]
    simp only [map_add, map_smul]
  rw [e]
  -- the expansion for one batch and its mean
  have h2 : HI (batch J κ) (fun ε : J → E => ‖Zhat h ε a‖ ^ 2) (∫ ε : J → E, ‖Zhat h ε a‖ ^ 2 ∂batch J κ) := ⟨ia, rfl⟩
  have h0 : HI (batch J κ) (fun _ => ‖a‖ ^ 2 + ⟪Z a, a⟫) (‖a‖ ^ 2 + ⟪Z a, a⟫) := ⟨integrable_const _, by simp⟩
  have t : HI (batch J κ) (fun ε => ‖a‖ ^ 2 - ⟪Zhat h ε a, a⟫ + ⟪Z a, a⟫ + 1 / 2 * ‖Zhat h ε a‖ ^ 2 - ⟪Z a, Zhat h ε a⟫)
      (‖a‖ ^ 2 - 1 / 2 * ‖Z a‖ ^ 2 + 1 / 2 * (∫ ε : J → E, ‖Zhat h ε a‖ ^ 2 ∂batch J κ - ‖Z a‖ ^ 2)) :=
    ((((mZ a).mul (-1)).add (h2.mul (1 / 2))).add (((mZ (Z a)).mul (-1)).add h0)).congr
      (fun ε => by rw [real_inner_comm (Zhat h ε a) (Z a)]; ring) (by rw [real_inner_self_eq_norm_sq]; ring)
  have iR : Integrable (fun ε : J → E => (1 / 6 * ‖Zhat h ε‖ ^ 3 + 1 / 2 * (‖Z‖ * ‖Zhat h ε‖ ^ 2)) * ‖a‖ ^ 2) (batch J κ) :=
    ((i3.const_mul _).add ((i2.const_mul _).const_mul _)).mul_const _
  have c := integral_close (iU.add iW) t.1 iR ex
  rw [t.2] at c
  refine c.trans ?_
  rw [integral_mul_const, integral_add (i3.const_mul _) ((i2.const_mul _).const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- What the proof needs of the matrix `P = (I + Y/4)⁻¹` of NOGIN, for a positive semidefinite matrix `Y` that depends continuously on a
parameter. -/
theorem inverse_facts {X : Type*} [TopologicalSpace X] {Y : X → E →L[ℝ] E} (cY : Continuous Y) (hY : ∀ x, Psd (Y x)) :
    ∃ P : X → E →L[ℝ] E, (∀ x, Ring.inverse (1 + (1 / 4 : ℝ) • Y x) = P x) ∧ (∀ a, Continuous fun x => P x a) ∧
      (∀ x, IsFn (Y x) (fun l => (1 + 1 / 4 * l)⁻¹) (P x)) ∧ (∀ x u, P x u + (1 / 4 : ℝ) • Y x (P x u) = u) ∧ ∀ x a, ‖P x a‖ ≤ ‖a‖ := by
  have unit : ∀ x, IsUnit (1 + (1 / 4 : ℝ) • Y x) := fun x => by
    have := (hY x).isUnit (a := 1) (c := 1 / 4) one_pos (by norm_num)
    rwa [one_smul] at this
  have Pf : ∀ x, IsFn (Y x) (fun l => (1 + 1 / 4 * l)⁻¹) (Ring.inverse (1 + (1 / 4 : ℝ) • Y x)) := fun x => by
    have := isFn_inverse (hY x) (a := 1) (c := 1 / 4) one_pos (by norm_num)
    rwa [one_smul] at this
  have cP : Continuous fun x => Ring.inverse (1 + (1 / 4 : ℝ) • Y x) := continuous_iff_continuousAt.mpr fun x => by
    obtain ⟨u, hu⟩ := unit x
    have c := NormedRing.inverse_continuousAt u
    rw [hu] at c
    exact c.comp (f := fun x => 1 + (1 / 4 : ℝ) • Y x) (by fun_prop)
  refine ⟨fun x => Ring.inverse (1 + (1 / 4 : ℝ) • Y x), fun _ => rfl, fun a => cP.clm_apply continuous_const, Pf, fun x u => ?_, fun x a => ?_⟩
  · exact congrArg (fun T : E →L[ℝ] E => T u) (Ring.mul_inverse_cancel _ (unit x))
  · exact norm_le (hY x) (Pf x) (G := 1) (g := fun _ => 1) (fun l x _ _ => (one_smul ℝ x).symm) (fun l l0 => by
      rw [abs_of_nonneg (by positivity), abs_one]; exact inv_le_one_of_one_le₀ (by linarith)) a

/-- **The kick of NOGIN**, `v⁺ = (2 P - I) v + h P n` with `P = (I + Ẑ/4)⁻¹`: with normal errors, `E[v⁺ v⁺ᵀ] = I + (E Ẑ² - Z²)/2` up to a matrix
whose norm is at most `(3/8) E |Ẑ|³`. -/
theorem nogin_kick (G : Gs κ C S) (hB : 2 ≤ Fintype.card J) (h : ℝ) (a : E) :
    |∫ p, ⟪a, (2 : ℝ) • Ring.inverse (1 + (1 / 4 : ℝ) • Zhat h p.1) p.2 - p.2 + h • Ring.inverse (1 + (1 / 4 : ℝ) • Zhat h p.1) (mean p.1)⟫ ^ 2
        ∂(batch J κ).prod (stdGaussian E) -
      (‖a‖ ^ 2 + 1 / 2 * (∫ ε : J → E, ‖Zhat h ε a‖ ^ 2 ∂batch J κ - ‖(h ^ 2 / Fintype.card J : ℝ) • C a‖ ^ 2))| ≤
      3 / 8 * (∫ ε : J → E, ‖Zhat h ε‖ ^ 3 ∂batch J κ) * ‖a‖ ^ 2 := by
  have := G.law.prob
  obtain ⟨i2, i3, ia, m⟩ := moments (J := J) G hB h a
  obtain ⟨Z, hZ, Za, Zs, mZ⟩ := mean_facts (J := J) G hB h a
  rw [hZ] at m
  rw [Za]
  obtain ⟨P, eP, cP', Pf, hP, bP'⟩ := inverse_facts (Zhat_continuous (J := J) (E := E) h) (Zhat_psd h)
  have shP : ∀ p : (J → E) × (J → E), P (MidpointOrder.sh p) = P p.1 := fun p => by rw [← eP, ← eP, Zhat_shift]
  simp only [eP]
  have cP := cP' a
  have bP := fun ε => bP' ε a
  have sP : ∀ ε x y, ⟪P ε x, y⟫ = ⟪x, P ε y⟫ := fun ε => (Pf ε).sym (Zhat_psd h ε)
  obtain ⟨M, hM⟩ : ∃ M : (J → E) → E →L[ℝ] E, ∀ ε x, M ε x = (2 : ℝ) • P ε x - x := ⟨fun ε => (2 : ℝ) • P ε - 1, fun _ _ => rfl⟩
  have cM : Continuous fun ε => M ε a := by simp only [hM]; exact (cP.const_smul (2 : ℝ)).sub continuous_const
  have sM : ∀ ε x y, ⟪M ε x, y⟫ = ⟪x, M ε y⟫ := fun ε x y => by
    rw [hM, hM, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, sP]
  have iM : Integrable (fun ε => ‖M ε a‖ ^ 2) (batch J κ) := by
    refine Integrable.of_bound (C := (3 * ‖a‖) ^ 2) (cM.norm.pow 2).aestronglyMeasurable (.of_forall fun ε => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [hM]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [bP ε]
  have iW := form_integrable (κ := κ) Z cP bP
  have k := kick_form (J := J) G h (M := M) (N := P) a cM cP sM sP iM bP fun p => by rw [shP]
  simp only [Za] at k
  have ex := fun ε : J → E => inverse_expand (Zhat_psd h ε) Zs (hP ε) (Pf ε) a
  simp only [← hM] at ex ⊢
  rw [k, ← integral_add iM iW]
  -- the expansion for one batch and its mean
  have h2 : HI (batch J κ) (fun ε : J → E => ‖Zhat h ε a‖ ^ 2) (∫ ε : J → E, ‖Zhat h ε a‖ ^ 2 ∂batch J κ) := ⟨ia, rfl⟩
  have h0 : HI (batch J κ) (fun _ => ‖a‖ ^ 2 + ⟪Z a, a⟫) (‖a‖ ^ 2 + ⟪Z a, a⟫) := ⟨integrable_const _, by simp⟩
  have t : HI (batch J κ) (fun ε => ‖a‖ ^ 2 + ⟪Z a, a⟫ - ⟪Zhat h ε a, a⟫ - 1 / 2 * (⟪Z a, Zhat h ε a⟫ - ‖Zhat h ε a‖ ^ 2))
      (‖a‖ ^ 2 + 1 / 2 * (∫ ε : J → E, ‖Zhat h ε a‖ ^ 2 ∂batch J κ - ‖Z a‖ ^ 2)) :=
    ((((mZ a).mul (-1)).add (h2.mul (1 / 2))).add (((mZ (Z a)).mul (-1 / 2)).add h0)).congr
      (fun ε => by rw [real_inner_comm (Zhat h ε a) (Z a)]; ring) (by rw [real_inner_self_eq_norm_sq]; ring)
  have r : ∀ ε : J → E, 3 / 16 * ((‖Z‖ + ‖Zhat h ε‖) * ‖Zhat h ε‖ ^ 2) * ‖a‖ ^ 2 =
      3 / 16 * ‖a‖ ^ 2 * (‖Z‖ * ‖Zhat h ε‖ ^ 2) + 3 / 16 * ‖a‖ ^ 2 * ‖Zhat h ε‖ ^ 3 := fun ε => by ring
  simp only [r] at ex
  have iR : Integrable (fun ε : J → E => 3 / 16 * ‖a‖ ^ 2 * (‖Z‖ * ‖Zhat h ε‖ ^ 2) + 3 / 16 * ‖a‖ ^ 2 * ‖Zhat h ε‖ ^ 3) (batch J κ) :=
    ((i2.const_mul _).const_mul _).add (i3.const_mul _)
  have c := integral_close (iM.add iW) t.1 iR ex
  rw [t.2] at c
  refine c.trans ?_
  rw [integral_add ((i2.const_mul _).const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
  nlinarith [mul_le_mul_of_nonneg_left m (sq_nonneg ‖a‖)]

/-- **The remainders are of the order `h⁶`** at a fixed law of the errors and a fixed batch size. -/
theorem third_order (G : Gs κ C S) (hB : 2 ≤ Fintype.card J) (h : ℝ) :
    ∫ ε : J → E, ‖Zhat h ε‖ ^ 3 ∂batch J κ ≤ 15 * (tr C / (Fintype.card J - 1)) ^ 3 * h ^ 6 :=
  (Zhat_cube G hB h).2.trans_eq (by ring)

/-- Standard normal errors satisfy the hypotheses, with `C = I`. -/
theorem standard_errors : Gs (stdGaussian E) (1 : E →L[ℝ] E) 1 where
  law := GaussOp.isN_std.congr rfl fun t => (real_inner_self_eq_norm_sq t).symm
  sym _ _ := rfl
  sq _ := rfl

/-- **Example**: the kick of mCCAdL for standard normal errors and batches of four data. -/
theorem kicks_standard (h : ℝ) (a : E) :
    |∫ p, ⟪a, NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h p.1) (p.2 + h • mean p.1)⟫ ^ 2 ∂(batch (Fin 4) (stdGaussian E)).prod (stdGaussian E) -
      (‖a‖ ^ 2 - 1 / 2 * ‖(h ^ 2 / Fintype.card (Fin 4) : ℝ) • (1 : E →L[ℝ] E) a‖ ^ 2 +
        1 / 2 * (∫ ε : Fin 4 → E, ‖Zhat h ε a‖ ^ 2 ∂batch (Fin 4) (stdGaussian E) -
          ‖(h ^ 2 / Fintype.card (Fin 4) : ℝ) • (1 : E →L[ℝ] E) a‖ ^ 2))| ≤
      2 / 3 * (∫ ε : Fin 4 → E, ‖Zhat h ε‖ ^ 3 ∂batch (Fin 4) (stdGaussian E)) * ‖a‖ ^ 2 :=
  mccadl_kick standard_errors (by simp) h a

end RTS.OtherKicks
