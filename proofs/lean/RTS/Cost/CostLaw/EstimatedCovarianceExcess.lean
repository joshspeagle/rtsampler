import RTS.Bias.ReferenceSamplers.ConstantFrictionMoments
import RTS.Bias.ReferenceSamplers.OneDatumNoise
import RTS.Directional.Midpoint.NoiseAsRefresh

/-!
# The excess of the midpoint step with an estimated covariance (paper: text after `thm:midpoint`(iii))

The errors of the scores in a batch are independent `N(0, C)`. The batch noise is their mean and `Zh` is the unbiased estimate
of `Z = (h² / B) C` from the same batch, with `m = B - 1` degrees of freedom. `mean_indep` shows that the mean and the estimate
are independent, `wishart` that `E (Zh - Z)² = (Z² + Z tr Z) / m`, and `excess` that the covariance of the refreshed velocity
exceeds the identity by `(Z² + Z tr Z) / (2 m)` with an explicit third-order remainder.
-/

open MeasureTheory ProbabilityTheory Complex Finset
open scoped RealInnerProductSpace

namespace RTS.MidpointOrder

open ConstFrictionMoments (mom HI pow_gauss gauss_mom)
open GaussOp (IsN)
open OneDatum (tr tr_form)

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section moments

/-- Powers of a coordinate of a standard Gaussian vector. -/
theorem std_pow (u : E) (j : ℕ) : HI (stdGaussian E) (fun ζ => ⟪ζ, u⟫ ^ j) (mom j 0 (‖u‖ ^ 2)) := by
  rcases eq_or_ne u 0 with rfl | hu
  · have h0 : ∀ j, mom j 0 0 = (0 : ℝ) ^ j := fun j => by
      induction j using Nat.twoStepInduction with
      | zero => simp [mom]
      | one => simp [mom]
      | more j _ _ => simp [mom]
    have : ∀ ζ : E, ⟪ζ, (0 : E)⟫ ^ j = (0 : ℝ) ^ j := fun ζ => by rw [inner_zero_right]
    simp only [HI, this, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, h0]
    exact ⟨integrable_const _, by simp⟩
  · have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have he : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have i := pow_gauss he 0 ‖u‖ j
    have v := gauss_mom he 0 ‖u‖ j
    have e : ∀ ζ : E, (0 + ‖u‖ * ⟪ζ, ‖u‖⁻¹ • u⟫) ^ j = ⟪ζ, u⟫ ^ j := fun ζ => by
      rw [zero_add, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    simp only [e] at i v
    exact ⟨i, v⟩

theorem HI.sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {f : ι → α → ℝ} {v : ι → ℝ} (s : Finset ι)
    (h : ∀ i, HI μ (f i) (v i)) : HI μ (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, v i) :=
  ⟨integrable_finsetSum s fun i _ => (h i).1, by rw [integral_finsetSum s fun i _ => (h i).1]; exact sum_congr rfl fun i
      _ => (h i).2⟩

/-- A Gaussian law with a covariance matrix that is the square of `S`. -/
structure Gs (κ : Measure E) (C S : E →L[ℝ] E) : Prop where
  law : IsN κ 0 fun t => ⟪C t, t⟫
  sym : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫
  sq : ∀ x, S (S x) = C x

variable {κ : Measure E} {C S : E →L[ℝ] E}

theorem Gs.exists (hC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (pC : ∀ x, 0 ≤ ⟪C x, x⟫) (h : IsN κ 0 fun t => ⟪C t, t⟫) :
    ∃ S, Gs κ C S := by
  obtain ⟨S, h1, h2⟩ := GaussOp.exists_sqrt C hC pC
  exact ⟨S, h, h1, h2⟩

theorem Gs.form (G : Gs κ C S) (x y : E) : ⟪C x, y⟫ = ⟪S x, S y⟫ := by rw [← G.sq, G.sym]
theorem Gs.pos (G : Gs κ C S) (x : E) : 0 ≤ ⟪C x, x⟫ := by rw [G.form]; exact real_inner_self_nonneg
theorem Gs.symC (G : Gs κ C S) (x y : E) : ⟪C x, y⟫ = ⟪x, C y⟫ := by rw [G.form, G.sym, G.sq]
theorem Gs.eq (G : Gs κ C S) : κ = (stdGaussian E).map S := by
  have h := GaussOp.isN_std.affine S S G.sym (0 : E)
  simp only [add_zero, map_zero] at h
  exact G.law.ext (h.congr rfl fun t => by rw [G.form, real_inner_self_eq_norm_sq])

theorem Gs.pow (G : Gs κ C S) (u : E) (j : ℕ) : HI κ (fun ξ => ⟪ξ, u⟫ ^ j) (mom j 0 ⟪C u, u⟫) := by
  obtain ⟨i, v⟩ := std_pow (S u) j
  have e : ∀ ζ : E, ⟪ζ, S u⟫ ^ j = ⟪S ζ, u⟫ ^ j := fun ζ => by rw [G.sym]
  simp only [e] at i v
  rw [G.eq, G.form, real_inner_self_eq_norm_sq]
  constructor
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]; exact i
  · rw [integral_map (by fun_prop) (by fun_prop)]; exact v

theorem Gs.one (G : Gs κ C S) (u : E) : HI κ (fun ξ => ⟪ξ, u⟫) 0 :=
  (G.pow u 1).congr (fun ξ => pow_one _) (by simp [mom])

theorem Gs.two (G : Gs κ C S) (a b : E) : HI κ (fun ξ => ⟪ξ, a⟫ * ⟪ξ, b⟫) ⟪C a, b⟫ :=
  (((G.pow (a + b) 2).sub (G.pow (a - b) 2)).mul (1 / 4)).congr
    (fun ξ => by rw [inner_add_right, inner_sub_right]; ring) (by
      have := G.symC a b
      have h := real_inner_comm a (C b)
      simp [mom, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]; linarith)

theorem Gs.four (G : Gs κ C S) (a b : E) :
    HI κ (fun ξ => ⟪ξ, a⟫ ^ 2 * ⟪ξ, b⟫ ^ 2) (⟪C a, a⟫ * ⟪C b, b⟫ + 2 * ⟪C a, b⟫ ^ 2) :=
  (((((G.pow (a + b) 4).add (G.pow (a - b) 4)).sub ((G.pow a 4).mul 2)).sub ((G.pow b 4).mul 2)).mul (1 / 12)).congr
    (fun ξ => by rw [inner_add_right, inner_sub_right]; ring) (by
      have e : ⟪C b, a⟫ = ⟪C a, b⟫ := by rw [G.symC, real_inner_comm]
      have m4 : ∀ v : ℝ, mom 4 0 v = 3 * v ^ 2 := fun v => by simp [mom]; ring
      simp only [m4, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, e]; ring)

theorem norm_expand (ξ : E) : ‖ξ‖ ^ 2 = ∑ i, ⟪ξ, stdOrthonormalBasis ℝ E i⟫ ^ 2 := by
  rw [← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_left ξ]
  exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

theorem Gs.norm_two (G : Gs κ C S) : HI κ (fun ξ => ‖ξ‖ ^ 2) (tr C) :=
  (HI.sum univ fun i => G.two (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)).congr
    (fun ξ => by rw [norm_expand]; exact sum_congr rfl fun i _ => by ring) (tr_form C).symm

/-- The fourth moment of a Gaussian score. -/
theorem Gs.norm_four (G : Gs κ C S) (e : E) :
    HI κ (fun ξ => ‖ξ‖ ^ 2 * ⟪ξ, e⟫ ^ 2) (tr C * ⟪C e, e⟫ + 2 * ‖C e‖ ^ 2) :=
  (HI.sum univ fun i => G.four (stdOrthonormalBasis ℝ E i) e).congr
    (fun ξ => by rw [norm_expand, sum_mul]) (by
      rw [sum_add_distrib, ← sum_mul, ← tr_form, ← mul_sum, norm_expand (C e)]
      congr 2
      exact sum_congr rfl fun i _ => by rw [G.symC, real_inner_comm])

theorem Gs.tr_nonneg (G : Gs κ C S) : 0 ≤ tr C := by rw [tr_form]; exact sum_nonneg fun i _ => G.pos _

/-- Cauchy-Schwarz for the covariance form. -/
theorem Gs.cs (G : Gs κ C S) (a b : E) : ⟪C a, b⟫ ^ 2 ≤ ⟪C a, a⟫ * ⟪C b, b⟫ := by
  rw [G.form, G.form a a, G.form b b, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow]
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

theorem Gs.sq_le (G : Gs κ C S) (x : E) : ‖C x‖ ^ 2 ≤ tr C * ⟪C x, x⟫ := by
  rw [norm_expand, tr_form, sum_mul]
  exact sum_le_sum fun i _ => (G.cs x _).trans (le_of_eq (mul_comm _ _))

theorem Gs.norm_le (G : Gs κ C S) (x : E) : ‖C x‖ ≤ tr C * ‖x‖ := by
  rcases (norm_nonneg (C x)).eq_or_lt with h | h
  · rw [← h]; exact mul_nonneg G.tr_nonneg (norm_nonneg _)
  · have h1 := (G.sq_le x).trans (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) G.tr_nonneg)
    refine le_of_mul_le_mul_left ?_ h
    calc _ = ‖C x‖ ^ 2 := by ring
      _ ≤ _ := h1
      _ = _ := by ring

theorem Gs.norm4 (G : Gs κ C S) : Integrable (fun ξ => ‖ξ‖ ^ 4) κ ∧ ∫ ξ, ‖ξ‖ ^ 4 ∂κ ≤ 3 * tr C ^ 2 := by
  have h := (HI.sum univ fun i => G.norm_four (stdOrthonormalBasis ℝ E i)).congr (g := fun ξ => ‖ξ‖ ^ 4)
    (fun ξ => by rw [← mul_sum, ← norm_expand]; ring) rfl
  refine ⟨h.1, h.2.le.trans ?_⟩
  calc _ ≤ ∑ i, 3 * tr C * ⟪C (stdOrthonormalBasis ℝ E i), stdOrthonormalBasis ℝ E i⟫ :=
        sum_le_sum fun i _ => by linarith [G.sq_le (stdOrthonormalBasis ℝ E i)]
    _ = 3 * tr C * tr C := by rw [← mul_sum, ← tr_form]
    _ = _ := by ring

/-- Hölder's inequality for a cube, with weights. -/
theorem cube_le {ι : Type*} (s : Finset ι) {y c : ι → ℝ} (y0 : ∀ i, 0 ≤ y i) (c0 : ∀ i, 0 ≤ c i) (h : ∀ i, c i = 0 → y i = 0) :
    (∑ i ∈ s, y i) ^ 3 ≤ (∑ i ∈ s, c i) ^ 2 * ∑ i ∈ s, y i ^ 3 / c i ^ 2 := by
  have h1 := sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := y) (f := c) (g := fun i => y i ^ 2 / c i) (fun i _ => c0 i)
    (fun i _ => div_nonneg (sq_nonneg _) (c0 i)) fun i _ => by
      rcases eq_or_ne (c i) 0 with h0 | h0
      · rw [h i h0]; simp
      · exact le_of_eq (by field_simp)
  have h2 := sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := fun i => y i ^ 2 / c i) (f := y) (g := fun i => y i ^ 3 / c i ^ 2)
    (fun i _ => y0 i) (fun i _ => div_nonneg (pow_nonneg (y0 i) 3) (sq_nonneg _)) fun i _ => le_of_eq (by ring)
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ i ∈ s, y i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ i ∈ s, y i ^ 2 / c i := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = ∑ i ∈ s, y i ^ 3 / c i ^ 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ i ∈ s, c i := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; exact sum_nonneg fun i _ => y0 i
  have d0 : 0 ≤ d := by rw [hd]; exact sum_nonneg fun i _ => div_nonneg (pow_nonneg (y0 i) 3) (sq_nonneg _)
  rw [← ha, ← hT, ← hb] at h1
  rw [← hb, ← ha, ← hd] at h2
  rw [← ha, ← hT, ← hd]
  rcases a0.eq_or_lt with h0 | h0
  · rw [← h0]; have := mul_nonneg (sq_nonneg T) d0; simpa using this
  · have h3 : a ^ 2 * a ^ 2 ≤ (T * b) * (T * b) := mul_le_mul h1 h1 (sq_nonneg _) ((sq_nonneg a).trans h1)
    have h4 : T ^ 2 * b ^ 2 ≤ T ^ 2 * (a * d) := mul_le_mul_of_nonneg_left h2 (sq_nonneg T)
    refine le_of_mul_le_mul_left ?_ h0
    calc a * a ^ 3 = a ^ 2 * a ^ 2 := by ring
      _ ≤ _ := h3
      _ = T ^ 2 * b ^ 2 := by ring
      _ ≤ _ := h4
      _ = _ := by ring

theorem Gs.norm6 (G : Gs κ C S) : Integrable (fun ξ => ‖ξ‖ ^ 6) κ ∧ ∫ ξ, ‖ξ‖ ^ 6 ∂κ ≤ 15 * tr C ^ 3 := by
  obtain ⟨b, hb⟩ : ∃ b, b = stdOrthonormalBasis ℝ E := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : _ → ℝ, c = fun i => ⟪C (b i), b i⟫ := ⟨_, rfl⟩
  have c0 : ∀ i, 0 ≤ c i := fun i => by rw [hc]; exact G.pos _
  have hT : ∑ i, c i = tr C := by rw [hc, hb, tr_form]
  have ae : ∀ᵐ ξ ∂κ, ∀ i, c i = 0 → ⟪ξ, b i⟫ ^ 2 = 0 := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases h : c i = 0
    · obtain ⟨i2, v2⟩ := G.two (b i) (b i)
      have : ∫ ξ, ⟪ξ, b i⟫ * ⟪ξ, b i⟫ ∂κ = 0 := by rw [v2]; rw [hc] at h; exact h
      have := (integral_eq_zero_iff_of_nonneg (fun ξ => mul_self_nonneg _) i2).mp this
      filter_upwards [this] with ξ hξ _
      rw [pow_two]; exact hξ
    · exact .of_forall fun ξ h' => absurd h' h
  have H := (HI.sum univ fun i => (G.pow (b i) 6).mul (1 / c i ^ 2)).mul (tr C ^ 2)
  have pt : ∀ᵐ ξ ∂κ, ‖ξ‖ ^ 6 ≤ tr C ^ 2 * ∑ i, 1 / c i ^ 2 * ⟪ξ, b i⟫ ^ 6 := by
    filter_upwards [ae] with ξ hξ
    have := cube_le univ (y := fun i => ⟪ξ, b i⟫ ^ 2) (c := c) (fun i => sq_nonneg _) c0 hξ
    rw [hT, hb, ← norm_expand] at this
    calc _ = (‖ξ‖ ^ 2) ^ 3 := by ring
      _ ≤ _ := this
      _ = _ := by rw [hb]; congr 1; exact sum_congr rfl fun i _ => by ring
  have m6 : ∀ v : ℝ, mom 6 0 v = 15 * v ^ 3 := fun v => by simp [mom]; ring
  have := G.law.prob
  have ii : Integrable (fun ξ => ‖ξ‖ ^ 6) κ := H.1.mono' (by fun_prop) (by
    filter_upwards [pt] with ξ hξ
    rwa [Real.norm_of_nonneg (by positivity)])
  refine ⟨ii, (integral_mono_ae ii H.1 pt).trans (H.2.le.trans ?_)⟩
  have e : ∀ i, 1 / c i ^ 2 * mom 6 0 ⟪C (b i), b i⟫ = 15 * c i := fun i => by
    have : ⟪C (b i), b i⟫ = c i := by rw [hc]
    rw [m6, this]
    rcases eq_or_ne (c i) 0 with h | h
    · rw [h]; simp
    · field_simp
  simp only [e]
  rw [← mul_sum, hT]
  exact le_of_eq (by ring)

end moments

section laws

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] {κ : Measure E} {C S : E →L[ℝ] E}

/-- The noise of a batch with the errors `ξ`: their mean. -/
noncomputable def av (ξ : J → E) : E := BatchVar.av ξ id

theorem av_eq (ξ : J → E) : av ξ = (Fintype.card J : ℝ)⁻¹ • ∑ j, ξ j := by simp [av, BatchVar.av]

theorem cJ : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos

theorem sum_eq (ξ : J → E) : ∑ j, ξ j = (Fintype.card J : ℝ) • av ξ := by
  rw [av_eq, smul_smul, mul_inv_cancel₀ (cJ (J := J)).ne', one_smul]

theorem av_meas : Measurable (av : (J → E) → E) := by
  have : (av : (J → E) → E) = fun ξ => (Fintype.card J : ℝ)⁻¹ • ∑ j, ξ j := funext av_eq
  rw [this]; fun_prop

/-- The residuals of `ξ` with the mean of an independent copy. -/
noncomputable def sh (p : (J → E) × (J → E)) (j : J) : E := p.1 j - av p.1 + av p.2

theorem sh_meas : Measurable (sh : (J → E) × (J → E) → J → E) := by
  have := av_meas (J := J) (E := E)
  refine measurable_pi_iff.mpr fun j => ?_
  unfold sh; fun_prop

theorem av_sh (p : (J → E) × (J → E)) : av (sh p) = av p.2 := by
  have hn := (cJ (J := J)).ne'
  rw [av_eq]
  simp only [sh, sum_add_distrib, sum_sub_distrib, sum_const, card_univ]
  rw [sum_eq, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, sub_self, zero_add, smul_smul, inv_mul_cancel₀ hn, one_smul]

theorem res_sh (p : (J → E) × (J → E)) (j : J) : sh p j - av (sh p) = p.1 j - av p.1 := by rw [av_sh, sh]; abel

/-- The vector that represents one coordinate of a functional. -/
noncomputable def rep (L : StrongDual ℝ (J → E)) (j : J) : E :=
  (InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.single ℝ (fun _ => E) j))

theorem rep_apply (L : StrongDual ℝ (J → E)) (z : J → E) : L z = ∑ j, ⟪z j, rep L j⟫ := by
  have h : ∀ i, ⟪z i, rep L i⟫ = L (Pi.single i (z i)) := fun i => by
    rw [real_inner_comm, rep, InnerProductSpace.toDual_symm_apply]; rfl
  simp only [h, ← map_sum]
  rw [Finset.univ_sum_single]

theorem cf_pi (G : Gs κ C S) (r : J → E) :
    ∫ ξ, cexp ((∑ j, ⟪ξ j, r j⟫ : ℝ) * I) ∂(Measure.pi fun _ : J => κ) = cexp ((-(∑ j, ⟪C (r j), r j⟫) / 2 : ℝ)) := by
  have := G.law.prob
  have e : ∀ ξ : J → E, cexp ((∑ j, ⟪ξ j, r j⟫ : ℝ) * I) = ∏ j, cexp (⟪ξ j, r j⟫ * I) := fun ξ => by
    rw [← Complex.exp_sum]; push_cast; rw [Finset.sum_mul]
  simp only [e]
  rw [integral_fintype_prod_eq_prod (fun j (x : E) => cexp (⟪x, r j⟫ * I))]
  simp only [← charFun_apply, G.law.cf]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact sum_congr rfl fun j _ => by simp

/-- **Replacing the mean by an independent copy does not change the law of a batch.** -/
theorem law_shift (G : Gs κ C S) : ((Measure.pi fun _ : J => κ).prod (Measure.pi fun _ : J => κ)).map sh =
    Measure.pi fun _ : J => κ := by
  have := G.law.prob
  have pr : IsProbabilityMeasure (((Measure.pi fun _ : J => κ).prod (Measure.pi fun _ : J => κ)).map (sh (J := J) (E := E))) :=
    (Measure.isProbabilityMeasure_map_iff sh_meas.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have hn := (cJ (J := J)).ne'
  obtain ⟨r, hr⟩ : ∃ r, r = rep L := ⟨_, rfl⟩
  rw [charFunDual_apply, charFunDual_apply, integral_map sh_meas.aemeasurable (by fun_prop)]
  simp only [rep_apply, ← hr]
  have e : ∀ p : (J → E) × (J → E), cexp ((∑ j, ⟪sh p j, r j⟫ : ℝ) * I) =
      cexp ((∑ j, ⟪p.1 j, r j - av r⟫ : ℝ) * I) * cexp ((∑ j, ⟪p.2 j, av r⟫ : ℝ) * I) := fun p => by
    rw [← Complex.exp_add, ← add_mul, ← ofReal_add]
    congr 3
    have e1 : ∑ j, ⟪av p.1, r j⟫ = ∑ j, ⟪p.1 j, av r⟫ := by
      rw [← inner_sum, ← sum_inner, sum_eq, sum_eq, real_inner_smul_left, real_inner_smul_right]
    have e2 : ∑ j, ⟪av p.2, r j⟫ = ∑ j, ⟪p.2 j, av r⟫ := by
      rw [← inner_sum, ← sum_inner, sum_eq, sum_eq, real_inner_smul_left, real_inner_smul_right]
    simp only [sh, inner_add_left, inner_sub_left, inner_sub_right, sum_add_distrib, sum_sub_distrib, e1, e2]
  simp only [e]
  rw [integral_prod_mul (fun ξ : J → E => cexp ((∑ j, ⟪ξ j, r j - av r⟫ : ℝ) * I))
    (fun ξ : J → E => cexp ((∑ j, ⟪ξ j, av r⟫ : ℝ) * I)), cf_pi G, cf_pi G fun _ => av r, cf_pi G, ← Complex.exp_add,
        ← ofReal_add]
  congr 2
  have q : ∀ j, ⟪C (r j - av r), r j - av r⟫ = ⟪C (r j), r j⟫ - 2 * ⟪C (av r), r j⟫ + ⟪C (av r), av r⟫ := fun j => by
    have : ⟪C (r j), av r⟫ = ⟪C (av r), r j⟫ := by rw [G.symC, real_inner_comm]
    simp only [map_sub, inner_sub_left, inner_sub_right, this]; ring
  have s : ∑ j, ⟪C (av r), r j⟫ = Fintype.card J * ⟪C (av r), av r⟫ := by rw [← inner_sum, sum_eq, real_inner_smul_right]
  simp only [q, sum_add_distrib, sum_sub_distrib, ← mul_sum, s, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **The mean and the residuals of a batch are independent.** -/
theorem mean_indep (G : Gs κ C S) :
    (Measure.pi fun _ : J => κ).map (fun ξ => ((fun j => ξ j - av ξ), av ξ)) =
      ((Measure.pi fun _ : J => κ).map fun ξ j => ξ j - av ξ).prod ((Measure.pi fun _ : J => κ).map av) := by
  have := G.law.prob
  have ma := av_meas (J := J) (E := E)
  have mr : Measurable fun (ξ : J → E) j => ξ j - av ξ := measurable_pi_iff.mpr fun j => by fun_prop
  conv_lhs => rw [← law_shift (J := J) G]
  rw [Measure.map_map (mr.prodMk ma) sh_meas, Measure.map_prod_map _ _ mr ma]
  congr 1
  funext p
  exact Prod.ext (funext fun j => res_sh p j) (av_sh p)

/-- The mean of a batch of size `B` times `B^{1/2}` has the law of one error. -/
theorem law_mean (G : Gs κ C S) : (Measure.pi fun _ : J => κ).map (fun ξ => √(Fintype.card J : ℝ) • av ξ) = κ := by
  have := G.law.prob
  have hn := cJ (J := J)
  have ma := av_meas (J := J) (E := E)
  have m : Measurable fun ξ : J → E => √(Fintype.card J : ℝ) • av ξ := by fun_prop
  refine IsN.ext ⟨(Measure.isProbabilityMeasure_map_iff m.aemeasurable).mpr inferInstance, fun t => ?_⟩ G.law
  rw [charFun_apply, integral_map m.aemeasurable (by fun_prop)]
  have e : ∀ ξ : J → E, ⟪√(Fintype.card J : ℝ) • av ξ, t⟫ = ∑ j, ⟪ξ j, (√(Fintype.card J : ℝ) / Fintype.card J) • t⟫ :=
      fun ξ => by
    rw [← sum_inner, sum_eq, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
    field_simp
  simp only [e]
  rw [cf_pi G fun _ => (√(Fintype.card J : ℝ) / Fintype.card J) • t]
  congr 1
  have : (√(Fintype.card J : ℝ) / Fintype.card J) * (√(Fintype.card J : ℝ) / Fintype.card J) = 1 / Fintype.card J := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hn.le]; field_simp
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc _ _ ⟪C t, t⟫,
    this, inner_zero_left]
  push_cast
  field_simp
  simp

end laws

section wishart

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] {κ : Measure E} {C S : E →L[ℝ] E}

/-- A function of one error. -/
theorem HI_eval [IsProbabilityMeasure κ] {g : E → ℝ} {v : ℝ} (h : HI κ g v) (j : J) :
    HI (Measure.pi fun _ : J => κ) (fun ξ => g (ξ j)) v := by
  have m := measurePreserving_eval (fun _ : J => κ) j
  refine ⟨m.integrable_comp_of_integrable h.1, ?_⟩
  have := integral_map (μ := Measure.pi fun _ : J => κ) (φ := Function.eval j) (measurable_pi_apply j).aemeasurable
    (f := g) (by rw [m.map_eq]; exact h.1.aestronglyMeasurable)
  rw [m.map_eq] at this
  rw [← h.2, this]

/-- The square of a sum of independent terms with mean zero. -/
theorem HI_sq [IsProbabilityMeasure κ] {g : E → ℝ} {v : ℝ} (h1 : HI κ g 0) (h2 : HI κ (fun x => g x ^ 2) v) :
    HI (Measure.pi fun _ : J => κ) (fun ξ => (∑ j, g (ξ j)) ^ 2) (Fintype.card J * v) := by
  have L2 : MemLp g 2 κ := (memLp_two_iff_integrable_sq h1.1.aestronglyMeasurable).mpr h2.1
  have L : ∀ j : J, MemLp (fun ξ : J → E => g (ξ j)) 2 (Measure.pi fun _ : J => κ) := fun j =>
    L2.comp_measurePreserving (measurePreserving_eval (fun _ : J => κ) j)
  have Ls : MemLp (fun ξ : J → E => ∑ j, g (ξ j)) 2 (Measure.pi fun _ : J => κ) := memLp_finsetSum _ fun j _ => L j
  have ind : iIndepFun (fun (j : J) (ξ : J → E) => g (ξ j)) (Measure.pi fun _ : J => κ) :=
    iIndepFun_pi (X := fun _ : J => g) fun _ => h1.1.aestronglyMeasurable.aemeasurable
  have m0 : ∀ j : J, ∫ ξ : J → E, g (ξ j) ∂(Measure.pi fun _ : J => κ) = 0 := fun j => (HI_eval h1 j).2
  have ms : ∫ ξ : J → E, ∑ j, g (ξ j) ∂(Measure.pi fun _ : J => κ) = 0 := by
    rw [integral_finsetSum _ fun j _ => (HI_eval h1 j).1]; simp [m0]
  refine ⟨Ls.integrable_sq, ?_⟩
  have vs := IndepFun.variance_sum (s := univ) (X := fun (j : J) (ξ : J → E) => g (ξ j)) (fun j _ => L j)
    fun i _ j _ hij => ind.indepFun hij
  have e : (∑ j, fun ξ : J → E => g (ξ j)) = fun ξ => ∑ j, g (ξ j) := by ext ξ; simp
  rw [e, variance_eq_integral Ls.aemeasurable, ms] at vs
  simp only [sub_zero] at vs
  rw [vs]
  have : ∀ j : J, Var[fun ξ : J → E => g (ξ j); Measure.pi fun _ : J => κ] = v := fun j => by
    rw [variance_eq_integral (L j).aemeasurable, m0]
    simp only [sub_zero]
    exact (HI_eval h2 j).2
  simp [this]

/-- The variance of `⟪ξ, e⟫ ξ` for a Gaussian error. -/
noncomputable def VV (C : E →L[ℝ] E) (e : E) : ℝ := tr C * ⟪C e, e⟫ + ‖C e‖ ^ 2

noncomputable def bs (i : Fin (Module.finrank ℝ E)) : E := stdOrthonormalBasis ℝ E i

theorem norm_bs (x : E) : ‖x‖ ^ 2 = ∑ i, ⟪x, bs i⟫ ^ 2 := norm_expand x
theorem inner_bs (x y : E) : ⟪x, y⟫ = ∑ i, ⟪x, bs i⟫ * ⟪y, bs i⟫ := by
  rw [← (stdOrthonormalBasis ℝ E).sum_inner_mul_inner x y]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm y]; rfl

/-- One coordinate of the centered outer product. -/
theorem Gs.outer_one (G : Gs κ C S) (e f : E) : HI κ (fun ξ => ⟪⟪ξ, e⟫ • ξ - C e, f⟫) 0 := by
  have := G.law.prob
  have c : HI κ (fun _ => ⟪C e, f⟫) ⟪C e, f⟫ := ⟨integrable_const _, by simp⟩
  exact ((G.two e f).sub c).congr (fun ξ => by rw [inner_sub_left, real_inner_smul_left]) (sub_self _)

theorem Gs.outer_two (G : Gs κ C S) (e f : E) :
    HI κ (fun ξ => ⟪⟪ξ, e⟫ • ξ - C e, f⟫ ^ 2) (⟪C e, e⟫ * ⟪C f, f⟫ + ⟪C e, f⟫ ^ 2) := by
  have := G.law.prob
  have c : HI κ (fun _ => ⟪C e, f⟫ ^ 2) (⟪C e, f⟫ ^ 2) := ⟨integrable_const _, by simp⟩
  exact (((G.four e f).sub ((G.two e f).mul (2 * ⟪C e, f⟫))).add c).congr
    (fun ξ => by rw [inner_sub_left, real_inner_smul_left]; ring) (by ring)

theorem VV_sum (G : Gs κ C S) (e : E) : ∑ i, (⟪C e, e⟫ * ⟪C (bs i), bs i⟫ + ⟪C e, bs i⟫ ^ 2) = VV C e := by
  rw [sum_add_distrib, ← mul_sum, ← norm_bs, VV, tr_form, mul_comm]; rfl

/-- The scatter of the residuals, applied to `e`. -/
noncomputable def Ar (ξ : J → E) (e : E) : E := ∑ j, ⟪ξ j - av ξ, e⟫ • (ξ j - av ξ)

/-- The scatter about zero is the scatter of the residuals and the term of the mean. -/
theorem scatter_split (ξ : J → E) (e : E) :
    ∑ j, ⟪ξ j, e⟫ • ξ j = Ar ξ e + ⟪√(Fintype.card J : ℝ) • av ξ, e⟫ • (√(Fintype.card J : ℝ) • av ξ) := by
  have hn := cJ (J := J)
  have h1 : ∑ j, ⟪ξ j, e⟫ • av ξ = ((Fintype.card J : ℝ) * ⟪av ξ, e⟫) • av ξ := by
    rw [← sum_smul, ← sum_inner, sum_eq, real_inner_smul_left]
  have h2 : ∑ j, ⟪av ξ, e⟫ • ξ j = ((Fintype.card J : ℝ) * ⟪av ξ, e⟫) • av ξ := by
    rw [← smul_sum, sum_eq, smul_smul, mul_comm]
  have h3 : ∑ _j : J, ⟪av ξ, e⟫ • av ξ = ((Fintype.card J : ℝ) * ⟪av ξ, e⟫) • av ξ := by
    rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have h4 : ⟪√(Fintype.card J : ℝ) • av ξ, e⟫ • (√(Fintype.card J : ℝ) • av ξ) = ((Fintype.card J : ℝ) * ⟪av ξ, e⟫) • av ξ := by
    rw [real_inner_smul_left, smul_smul]; congr 1
    calc √(Fintype.card J : ℝ) * ⟪av ξ, e⟫ * √(Fintype.card J : ℝ) = √(Fintype.card J : ℝ) * √(Fintype.card J : ℝ) *
        ⟪av ξ, e⟫ := by ring
      _ = _ := by rw [Real.mul_self_sqrt hn.le]
  simp only [Ar, inner_sub_left, sub_smul, smul_sub, sum_sub_distrib, h1, h2, h3, h4]
  abel

theorem Ar_sh (p : (J → E) × (J → E)) (e : E) : Ar (sh p) e = Ar p.1 e := by simp only [Ar, res_sh]

theorem Ar_meas (e f : E) : Measurable fun ξ : J → E => ⟪Ar ξ e, f⟫ := by
  have := av_meas (J := J) (E := E)
  unfold Ar; fun_prop

/-- A function of the mean of a batch. -/
theorem HI_mean (G : Gs κ C S) {g : E → ℝ} (mg : Measurable g) {v : ℝ} (h : HI κ g v) :
    HI (Measure.pi fun _ : J => κ) (fun ξ => g (√(Fintype.card J : ℝ) • av ξ)) v := by
  have ma := av_meas (J := J) (E := E)
  have m : Measurable fun ξ : J → E => √(Fintype.card J : ℝ) • av ξ := by fun_prop
  have l := law_mean (J := J) G
  constructor
  · have := (integrable_map_measure (μ := Measure.pi fun _ : J => κ) (f := fun ξ : J → E => √(Fintype.card J : ℝ) • av ξ)
      (g := g) mg.aestronglyMeasurable m.aemeasurable).mp (by rw [l]; exact h.1)
    exact this
  · have := integral_map (μ := Measure.pi fun _ : J => κ) (φ := fun ξ : J → E => √(Fintype.card J : ℝ) • av ξ) m.aemeasurable
      (f := g) mg.aestronglyMeasurable
    rw [l, h.2] at this; exact this.symm

/-- The scatter of the residuals has mean `(B - 1) C`. -/
theorem Ar_mean (G : Gs κ C S) (e f : E) :
    HI (Measure.pi fun _ : J => κ) (fun ξ => ⟪Ar ξ e, f⟫) ((Fintype.card J - 1) * ⟪C e, f⟫) := by
  have := G.law.prob
  have h1 := HI.sum univ fun j : J => HI_eval (G.two e f) j
  have h2 := HI_mean (J := J) G (g := fun ξ => ⟪ξ, e⟫ * ⟪ξ, f⟫) (by fun_prop) (G.two e f)
  refine (h1.sub h2).congr (fun ξ => ?_) (by simp; ring)
  have := congrArg (fun x => ⟪x, f⟫) (scatter_split ξ e)
  simp only [sum_inner, inner_add_left, real_inner_smul_left (√(Fintype.card J : ℝ) • av ξ),
    real_inner_smul_left (ξ _)] at this
  linarith

/-- One coordinate of the scatter of the residuals. -/
theorem Ar_two (G : Gs κ C S) (e f : E) :
    HI (Measure.pi fun _ : J => κ) (fun ξ => (⟪Ar ξ e, f⟫ - (Fintype.card J - 1) * ⟪C e, f⟫) ^ 2)
      ((Fintype.card J - 1) * (⟪C e, e⟫ * ⟪C f, f⟫ + ⟪C e, f⟫ ^ 2)) := by
  have := G.law.prob
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card J := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = ⟪C e, e⟫ * ⟪C f, f⟫ + ⟪C e, f⟫ ^ 2 := ⟨_, rfl⟩
  -- `X` belongs to the residuals and `Y` to the mean
  obtain ⟨X, hX⟩ : ∃ X : (J → E) → ℝ, X = fun ξ => ⟪Ar ξ e, f⟫ - (n - 1) * ⟪C e, f⟫ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : (J → E) → ℝ, Y = fun ξ => ⟪⟪√(Fintype.card J : ℝ) • av ξ, e⟫ • (√(Fintype.card J : ℝ) • av ξ) -
      C e, f⟫ := ⟨_, rfl⟩
  have c : HI (Measure.pi fun _ : J => κ) (fun _ => (n - 1) * ⟪C e, f⟫) ((n - 1) * ⟪C e, f⟫) := ⟨integrable_const _, by simp⟩
  have X1 : HI (Measure.pi fun _ : J => κ) X 0 := by
    have := (Ar_mean (J := J) G e f).sub c
    rw [← hn] at this
    exact this.congr (fun ξ => by rw [hX]) (sub_self _)
  have Y1 : HI (Measure.pi fun _ : J => κ) Y 0 := by
    rw [hY]; exact HI_mean G (g := fun ξ => ⟪⟪ξ, e⟫ • ξ - C e, f⟫) (by fun_prop) (G.outer_one e f)
  have Y2 : HI (Measure.pi fun _ : J => κ) (fun ξ => Y ξ ^ 2) w := by
    rw [hY, hw]; exact HI_mean G (g := fun ξ => ⟪⟪ξ, e⟫ • ξ - C e, f⟫ ^ 2) (by fun_prop) (G.outer_two e f)
  have s : ∀ ξ : J → E, ∑ j, ⟪⟪ξ j, e⟫ • ξ j - C e, f⟫ = X ξ + Y ξ := fun ξ => by
    have := congrArg (fun x => ⟪x, f⟫) (scatter_split ξ e)
    simp only [sum_inner, inner_add_left] at this
    simp only [hX, hY, inner_sub_left, sum_sub_distrib, this, sum_const, card_univ, nsmul_eq_mul, ← hn]; ring
  have T2 : HI (Measure.pi fun _ : J => κ) (fun ξ => (X ξ + Y ξ) ^ 2) (n * w) := by
    have := HI_sq (J := J) (G.outer_one e f) (G.outer_two e f)
    rw [← hn, ← hw] at this
    exact this.congr (fun ξ => by rw [s]) rfl
  have mX : Measurable X := by rw [hX]; have := Ar_meas (J := J) e f; fun_prop
  have mY : Measurable Y := by rw [hY]; have := av_meas (J := J) (E := E); fun_prop
  have X2 : Integrable (fun ξ => X ξ ^ 2) (Measure.pi fun _ : J => κ) := by
    refine ((T2.1.const_mul 2).add (Y2.1.const_mul 2)).mono' (by fun_prop) (.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change X ξ ^ 2 ≤ 2 * (X ξ + Y ξ) ^ 2 + 2 * Y ξ ^ 2
    nlinarith [sq_nonneg (X ξ + 2 * Y ξ)]
  have LX : MemLp X 2 (Measure.pi fun _ : J => κ) := (memLp_two_iff_integrable_sq mX.aestronglyMeasurable).mpr X2
  have LY : MemLp Y 2 (Measure.pi fun _ : J => κ) := (memLp_two_iff_integrable_sq mY.aestronglyMeasurable).mpr Y2.1
  -- the shifted batch
  have Xs : ∀ p : (J → E) × (J → E), X (sh p) = X p.1 := fun p => by simp only [hX, Ar_sh]
  have Ys : ∀ p : (J → E) × (J → E), Y (sh p) = Y p.2 := fun p => by simp only [hY, av_sh]
  have key : ∫ p, (X p.1 + Y p.2) ^ 2 ∂((Measure.pi fun _ : J => κ).prod (Measure.pi fun _ : J => κ)) = n * w := by
    rw [← T2.2]
    conv_rhs => rw [← law_shift (J := J) G]
    rw [integral_map sh_meas.aemeasurable (by fun_prop)]
    simp only [Xs, Ys]
  have i1 : HI ((Measure.pi fun _ : J => κ).prod (Measure.pi fun _ : J => κ)) (fun p => X p.1 ^ 2)
      (∫ ξ, X ξ ^ 2 ∂(Measure.pi fun _ : J => κ)) := by
    refine ⟨X2.comp_fst _, ?_⟩
    have := integral_prod_mul (μ := Measure.pi fun _ : J => κ) (ν := Measure.pi fun _ : J => κ)
        (fun ξ => X ξ ^ 2) fun _ => (1 : ℝ)
    simpa using this
  have i2 : HI ((Measure.pi fun _ : J => κ).prod (Measure.pi fun _ : J => κ)) (fun p => Y p.2 ^ 2) w := by
    refine ⟨Y2.1.comp_snd _, ?_⟩
    have := integral_prod_mul (μ := Measure.pi fun _ : J => κ) (ν := Measure.pi fun _ : J => κ)
        (fun _ => (1 : ℝ)) fun ξ => Y ξ ^ 2
    simpa [Y2.2] using this
  have i3 : HI ((Measure.pi fun _ : J => κ).prod (Measure.pi fun _ : J => κ)) (fun p => X p.1 * Y p.2) 0 := by
    refine ⟨X1.1.mul_prod Y1.1, ?_⟩
    rw [integral_prod_mul X Y, X1.2, zero_mul]
  have tot := ((i1.add (i3.mul 2)).add i2).2
  have e2 : ∀ p : (J → E) × (J → E), X p.1 ^ 2 + 2 * (X p.1 * Y p.2) + Y p.2 ^ 2 = (X p.1 + Y p.2) ^ 2 := fun p => by ring
  simp only [e2] at tot
  rw [key] at tot
  have fin : ∫ ξ, X ξ ^ 2 ∂(Measure.pi fun _ : J => κ) = (n - 1) * w := by linarith
  rw [hX] at X2 fin
  rw [← hn, ← hw]
  exact ⟨X2, fin⟩

/-- **The spread of the batch covariance for Gaussian errors.** With `Z = (h² / B) C` and `m = B - 1`,
`E (Zh - Z)² = (Z² + Z tr Z) / m`. -/
theorem wishart (G : Gs κ C S) (hB : 2 ≤ Fintype.card J) (h : ℝ) (e : E) :
    HI (Measure.pi fun _ : J => κ) (fun ξ : J → E => ‖BatchVar.Zh ξ h id e - (h ^ 2 / Fintype.card J : ℝ) • C e‖ ^ 2)
      ((h ^ 2 / Fintype.card J) ^ 2 * (tr C * ⟪C e, e⟫ + ‖C e‖ ^ 2) / (Fintype.card J - 1)) := by
  have hn := cJ (J := J)
  have hm : (0 : ℝ) < Fintype.card J - 1 := by
    have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hB
    linarith
  have H := (HI.sum univ fun i => Ar_two (J := J) G e (bs i)).mul ((h ^ 2 / (Fintype.card J * (Fintype.card J - 1))) ^ 2)
  refine H.congr (fun ξ => ?_) ?_
  · have z : BatchVar.Zh ξ h id e - (h ^ 2 / Fintype.card J : ℝ) • C e =
        (h ^ 2 / (Fintype.card J * (Fintype.card J - 1))) • (Ar ξ e - ((Fintype.card J : ℝ) - 1) • C e) := by
      rw [BatchVar.Zh_apply, smul_sub, smul_smul]
      congr 2
      field_simp
    rw [z, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_bs (Ar ξ e - ((Fintype.card J : ℝ) - 1) • C e)]
    congr 1
    exact sum_congr rfl fun i _ => by rw [inner_sub_left, real_inner_smul_left]
  · rw [← mul_sum, VV_sum G, VV]; field_simp

end wishart

section excess

open MidpointLaw (Damp)

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] {κ : Measure E} {C S : E →L[ℝ] E}

theorem damp_norm {Z P : E →L[ℝ] E} (D : Damp Z P) (a : E) : ‖P a‖ ≤ ‖a‖ := by
  have h1 := D.inv' a
  have h2 := D.pos (P a)
  have h3 : ‖P a‖ ^ 2 ≤ ‖a‖ * ‖P a‖ := by
    refine le_trans ?_ (real_inner_le_norm a (P a))
    nth_rewrite 2 [← h1]
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; linarith
  rcases (norm_nonneg (P a)).eq_or_lt with z | z
  · rw [← z]; exact norm_nonneg a
  · nlinarith

theorem damp_eq {Z P : E →L[ℝ] E} (D : Damp Z P) : P = Ring.inverse (1 + (1 / 4 : ℝ) • Z) := by
  let u : (E →L[ℝ] E)ˣ := ⟨1 + (1 / 4 : ℝ) • Z, P, by ext x; exact D.inv' x, by ext x; exact D.inv x⟩
  exact (Ring.inverse_unit u).symm

theorem Zh_cont (h : ℝ) : Continuous fun ξ : J → E => BatchVar.Zh ξ h id := by
  refine continuous_clm_apply.mpr fun x => ?_
  simp only [BatchVar.Zh_apply, BatchVar.av]
  fun_prop

theorem damp_cont {h : ℝ} {Ph : (J → E) → E →L[ℝ] E} (D : ∀ ξ, Damp (BatchVar.Zh ξ h id) (Ph ξ)) : Continuous Ph := by
  rw [funext fun ξ => damp_eq (D ξ)]
  refine continuous_iff_continuousAt.mpr fun ξ => ?_
  let u : (E →L[ℝ] E)ˣ := ⟨1 + (1 / 4 : ℝ) • BatchVar.Zh ξ h id, Ph ξ, by ext x; exact (D ξ).inv' x, by ext x; exact (D ξ).inv x⟩
  have c : ContinuousAt (fun ξ : J → E => 1 + (1 / 4 : ℝ) • BatchVar.Zh ξ h id) ξ :=
    (continuous_const.add ((Zh_cont h).const_smul (1 / 4 : ℝ))).continuousAt
  exact ContinuousAt.comp (f := fun ξ : J → E => 1 + (1 / 4 : ℝ) • BatchVar.Zh ξ h id) (g := Ring.inverse)
    (NormedRing.inverse_continuousAt u) c

theorem Zh_sh (h : ℝ) (p : (J → E) × (J → E)) : BatchVar.Zh (sh p) h id = BatchVar.Zh p.1 h id := by
  ext x
  rw [BatchVar.Zh_apply, BatchVar.Zh_apply]
  have := fun j => res_sh p j
  simp only [av] at this
  simp only [id, this]

/-- The square of the length of the mean is integrable. -/
theorem av_sq_int (G : Gs κ C S) : Integrable (fun ξ : J → E => ‖av ξ‖ ^ 2) (Measure.pi fun _ : J => κ) := by
  have hn := cJ (J := J)
  have := (HI_mean (J := J) G (g := fun x => ‖x‖ ^ 2) (by fun_prop) G.norm_two).1.const_mul (Fintype.card J : ℝ)⁻¹
  refine this.congr (.of_forall fun ξ => ?_)
  change (Fintype.card J : ℝ)⁻¹ * ‖√(Fintype.card J : ℝ) • av ξ‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hn.le, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]

/-- The estimate is independent of the noise, so the noise enters through its covariance `Z`. -/
theorem noise_form (G : Gs κ C S) {h : ℝ} {Ph : (J → E) → E →L[ℝ] E} (D : ∀ ξ, Damp (BatchVar.Zh ξ h id) (Ph ξ)) (a : E) :
    Integrable (fun ξ => ⟪C (Ph ξ a), Ph ξ a⟫) (Measure.pi fun _ : J => κ) ∧
    HI (Measure.pi fun _ : J => κ) (fun ξ => ⟪Ph ξ a, av ξ⟫ ^ 2)
      ((Fintype.card J : ℝ)⁻¹ * ∫ ξ, ⟪C (Ph ξ a), Ph ξ a⟫ ∂(Measure.pi fun _ : J => κ)) := by
  have := G.law.prob
  have hn := cJ (J := J)
  have cP : Continuous fun ξ => Ph ξ a := (damp_cont D).clm_apply continuous_const
  have mP : Measurable fun ξ => Ph ξ a := cP.measurable
  have ma := av_meas (J := J) (E := E)
  have iC : Integrable (fun ξ => ⟪C (Ph ξ a), Ph ξ a⟫) (Measure.pi fun _ : J => κ) := by
    refine Integrable.of_bound (C := tr C * ‖a‖ * ‖a‖) (by fun_prop) (.of_forall fun ξ => ?_)
    have := G.tr_nonneg
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ((G.norm_le _).trans ?_) (damp_norm (D ξ) a) (norm_nonneg _)
        (by positivity))
    exact mul_le_mul_of_nonneg_left (damp_norm (D ξ) a) this
  refine ⟨iC, ?_⟩
  have bd : ∀ (u : E) (ξ : J → E), ‖u‖ ≤ ‖a‖ → ⟪u, av ξ⟫ ^ 2 ≤ ‖a‖ ^ 2 * ‖av ξ‖ ^ 2 := fun u ξ hu => by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))) 2
  have i1 : Integrable (fun ξ => ⟪Ph ξ a, av ξ⟫ ^ 2) (Measure.pi fun _ : J => κ) := by
    refine ((av_sq_int (J := J) G).const_mul (‖a‖ ^ 2)).mono' (by fun_prop) (.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact bd _ _ (damp_norm (D ξ) a)
  refine ⟨i1, ?_⟩
  have Ps : ∀ p : (J → E) × (J → E), Ph (sh p) = Ph p.1 := fun p => by rw [damp_eq (D _), damp_eq (D p.1), Zh_sh]
  have e1 : ∫ ξ, ⟪Ph ξ a, av ξ⟫ ^ 2 ∂(Measure.pi fun _ : J => κ) =
      ∫ p, ⟪Ph p.1 a, av p.2⟫ ^ 2 ∂((Measure.pi fun _ : J => κ).prod (Measure.pi fun _ : J => κ)) := by
    conv_lhs => rw [← law_shift (J := J) G]
    rw [integral_map sh_meas.aemeasurable (by fun_prop)]
    simp only [Ps, av_sh]
  have i2 : Integrable (fun p : (J → E) × (J → E) => ⟪Ph p.1 a, av p.2⟫ ^ 2)
      ((Measure.pi fun _ : J => κ).prod (Measure.pi fun _ : J => κ)) := by
    refine (((av_sq_int (J := J) G).comp_snd (Measure.pi fun _ : J => κ)).const_mul (‖a‖ ^ 2)).mono'
        (by fun_prop) (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact bd _ _ (damp_norm (D p.1) a)
  rw [e1, integral_prod _ i2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  have := (HI_mean (J := J) G (g := fun x => ⟪x, Ph ξ a⟫ * ⟪x, Ph ξ a⟫)
      (by fun_prop) (G.two (Ph ξ a) (Ph ξ a))).mul (Fintype.card J : ℝ)⁻¹
  refine Eq.trans ?_ this.2
  refine integral_congr_ae (.of_forall fun ξ' => ?_)
  change ⟪Ph ξ a, av ξ'⟫ ^ 2 = (Fintype.card J : ℝ)⁻¹ * (⟪√(Fintype.card J : ℝ) • av ξ', Ph ξ a⟫ *
      ⟪√(Fintype.card J : ℝ) • av ξ', Ph ξ a⟫)
  rw [real_inner_smul_left, mul_mul_mul_comm, Real.mul_self_sqrt hn.le, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul,
    real_inner_comm]; ring

/-- **The excess, exactly.** The covariance of the refreshed velocity is the identity plus the mean of `P (Z - Zh) P`. -/
theorem excess_exact (G : Gs κ C S) {h : ℝ} {Ph : (J → E) → E →L[ℝ] E} (D : ∀ ξ, Damp (BatchVar.Zh ξ h id) (Ph ξ)) (a : E) :
    ∫ z, ⟪a, ((2 : ℝ) • Ph z.1 z.2 - z.2) + h • Ph z.1 (av z.1)⟫ ^ 2 ∂((Measure.pi fun _ : J => κ).prod (stdGaussian E)) =
      ‖a‖ ^ 2 + ∫ ξ, ⟪(h ^ 2 / Fintype.card J : ℝ) • C (Ph ξ a) - BatchVar.Zh ξ h id (Ph ξ a),
          Ph ξ a⟫ ∂(Measure.pi fun _ : J => κ) := by
  have := G.law.prob
  have cP := damp_cont D
  have cPa : Continuous fun ξ => Ph ξ a := cP.clm_apply continuous_const
  have mP : Measurable fun ξ => Ph ξ a := cPa.measurable
  obtain ⟨i1, i2, v2⟩ := noise_form (J := J) G D a
  rw [MidpointLaw.estimated D (fun x => (cP.clm_apply continuous_const).measurable) av_meas (av_sq_int G) h a]
  congr 1
  have iZ : Integrable (fun ξ => ⟪BatchVar.Zh ξ h id (Ph ξ a), Ph ξ a⟫) (Measure.pi fun _ : J => κ) := by
    have c : Continuous fun ξ => ⟪BatchVar.Zh ξ h id (Ph ξ a), Ph ξ a⟫ := ((Zh_cont h).clm_apply cPa).inner cPa
    refine Integrable.of_bound (C := 4 * ‖a‖ * ‖a‖) c.aestronglyMeasurable (.of_forall fun ξ => ?_)
    have e : BatchVar.Zh ξ h id (Ph ξ a) = (4 : ℝ) • (a - Ph ξ a) := by
      rw [← eq_sub_of_add_eq' ((D ξ).inv' a), smul_smul]; norm_num
    have n1 : ⟪BatchVar.Zh ξ h id (Ph ξ a), Ph ξ a⟫ ≤ 4 * ‖a‖ * ‖a‖ := by
      rw [e, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]
      have := real_inner_le_norm a (Ph ξ a)
      have := mul_le_mul_of_nonneg_left (damp_norm (D ξ) a) (norm_nonneg a)
      nlinarith [sq_nonneg ‖Ph ξ a‖]
    rw [Real.norm_of_nonneg ((D ξ).pos _)]; exact n1
  have e1 : ∀ ξ : J → E, ⟪(h ^ 2 / Fintype.card J : ℝ) • C (Ph ξ a) - BatchVar.Zh ξ h id (Ph ξ a), Ph ξ a⟫ =
      h ^ 2 / Fintype.card J * ⟪C (Ph ξ a), Ph ξ a⟫ - ⟪BatchVar.Zh ξ h id (Ph ξ a), Ph ξ a⟫ := fun ξ => by
    rw [inner_sub_left, real_inner_smul_left]
  simp only [e1]
  rw [integral_sub (i2.const_mul _) iZ, integral_sub (i1.const_mul _) iZ, integral_const_mul, integral_const_mul, v2]
  ring

end excess

section third

variable {κ : Measure E} {C S : E →L[ℝ] E}

theorem Gs.pair (G : Gs κ C S) (a b c : E) :
    HI κ (fun ξ => ⟪ξ, a⟫ ^ 2 * (⟪ξ, b⟫ * ⟪ξ, c⟫)) (⟪C a, a⟫ * ⟪C b, c⟫ + 2 * (⟪C a, b⟫ * ⟪C a, c⟫)) :=
  (((G.four a (b + c)).sub (G.four a (b - c))).mul (1 / 4)).congr
    (fun ξ => by rw [inner_add_right, inner_sub_right]; ring) (by
      have e : ⟪C c, b⟫ = ⟪C b, c⟫ := by rw [G.symC, real_inner_comm]
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, e]; ring)

/-- The sixth moments of a Gaussian vector. -/
theorem Gs.six (G : Gs κ C S) (a b c : E) : HI κ (fun ξ => ⟪ξ, a⟫ ^ 2 * ⟪ξ, b⟫ ^ 2 * ⟪ξ, c⟫ ^ 2)
    (⟪C a, a⟫ * ⟪C b, b⟫ * ⟪C c, c⟫ + 2 * (⟪C a, a⟫ * ⟪C b, c⟫ ^ 2 + ⟪C b, b⟫ * ⟪C a, c⟫ ^ 2 + ⟪C c, c⟫ * ⟪C a, b⟫ ^ 2) +
      8 * (⟪C a, b⟫ * ⟪C b, c⟫ * ⟪C a, c⟫)) := by
  have p := fun u => G.pow u 6
  refine (((((((p (a + b + c)).add (p (a + b - c))).add (p (a - b + c))).add (p (a - b - c))).add
    ((((p a).add (p b)).add (p c)).mul 4)).sub
    ((((((p (a + b)).add (p (a - b))).add (p (a + c))).add (p (a - c))).add ((p (b + c)).add (p (b -
        c)))).mul 2)).mul (1 / 360)).congr
    (fun ξ => by simp only [inner_add_right, inner_sub_right]; ring) ?_
  have m6 : ∀ v : ℝ, mom 6 0 v = 15 * v ^ 3 := fun v => by simp [mom]; ring
  have e1 : ⟪C c, b⟫ = ⟪C b, c⟫ := by rw [G.symC, real_inner_comm]
  have e2 : ⟪C b, a⟫ = ⟪C a, b⟫ := by rw [G.symC, real_inner_comm]
  have e3 : ⟪C c, a⟫ = ⟪C a, c⟫ := by rw [G.symC, real_inner_comm]
  simp only [m6, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, e1, e2, e3]
  ring

/-- The mean of `‖ξ‖²` times the square of a coordinate of the centered outer product. -/
noncomputable def wv (C : E →L[ℝ] E) (b f : E) : ℝ :=
  ∑ g, (⟪C (bs g), bs g⟫ * ⟪C b, b⟫ * ⟪C f, f⟫ + 2 * (⟪C (bs g), bs g⟫ * ⟪C b, f⟫ ^ 2 + ⟪C b, b⟫ * ⟪C (bs g), f⟫ ^ 2 +
    ⟪C f, f⟫ * ⟪C (bs g), b⟫ ^ 2) + 8 * (⟪C (bs g), b⟫ * ⟪C b, f⟫ * ⟪C (bs g), f⟫)) -
  2 * ⟪C b, f⟫ * ∑ g, (⟪C (bs g), bs g⟫ * ⟪C b, f⟫ + 2 * (⟪C (bs g), b⟫ * ⟪C (bs g), f⟫)) + ⟪C b, f⟫ ^ 2 * tr C

theorem Gs.wy (G : Gs κ C S) (b f : E) : HI κ (fun ξ => ‖ξ‖ ^ 2 * ⟪⟪ξ, b⟫ • ξ - C b, f⟫ ^ 2) (wv C b f) := by
  refine (((HI.sum univ fun g => G.six (bs g) b f).sub ((HI.sum univ fun g => G.pair (bs g) b f).mul (2 * ⟪C b, f⟫))).add
    (G.norm_two.mul (⟪C b, f⟫ ^ 2))).congr (fun ξ => ?_) rfl
  rw [inner_sub_left, real_inner_smul_left, norm_bs ξ]
  have e1 : ∑ g, ⟪ξ, bs g⟫ ^ 2 * ⟪ξ, b⟫ ^ 2 * ⟪ξ, f⟫ ^ 2 = (∑ g, ⟪ξ, bs g⟫ ^ 2) * (⟪ξ, b⟫ ^ 2 * ⟪ξ, f⟫ ^ 2) := by
    rw [sum_mul]; exact sum_congr rfl fun g _ => by ring
  have e2 : ∑ g, ⟪ξ, bs g⟫ ^ 2 * (⟪ξ, b⟫ * ⟪ξ, f⟫) = (∑ g, ⟪ξ, bs g⟫ ^ 2) * (⟪ξ, b⟫ * ⟪ξ, f⟫) := by rw [sum_mul]
  rw [e1, e2]; ring

theorem tr_bs (C : E →L[ℝ] E) : tr C = ∑ i, ⟪C (bs i), bs i⟫ := tr_form C

theorem wv_sum (G : Gs κ C S) (b : E) : ∑ f, wv C b (bs f) ≤ 7 * tr C * VV C b := by
  obtain ⟨T, hT⟩ : ∃ T, T = tr C := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ⟪C b, b⟫ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = ‖C b‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T2, T2 = ∑ g, ‖C (bs g : E)‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ⟪C (C b), C b⟫ := ⟨_, rfl⟩
  have T0 : 0 ≤ T := hT ▸ G.tr_nonneg
  have q0 : 0 ≤ q := hq ▸ G.pos b
  have n0 : 0 ≤ n := by rw [hn]; positivity
  have s1 : ∑ f, ⟪C b, bs f⟫ ^ 2 = n := by rw [hn, norm_bs]
  have s2 : ∑ g, ⟪C (bs g), b⟫ ^ 2 = n := by
    rw [← s1]; exact sum_congr rfl fun g _ => by rw [G.symC, real_inner_comm]
  have s3 : ∀ g : Fin (Module.finrank ℝ E), ∑ f, ⟪C (bs g : E), bs f⟫ ^ 2 = ‖C (bs g : E)‖ ^ 2 := fun g => (norm_bs _).symm
  have s4 : ∑ g, ∑ f, ⟪C (bs g), b⟫ * ⟪C b, bs f⟫ * ⟪C (bs g), bs f⟫ = r := by
    have : ∀ g : Fin (Module.finrank ℝ E), ∑ f, ⟪C (bs g), b⟫ * ⟪C b, bs f⟫ * ⟪C (bs g), bs f⟫ = ⟪C b, bs g⟫ * ⟪C (C b),
        bs g⟫ := fun g => by
      have h1 : ⟪C (bs g), b⟫ = ⟪C b, bs g⟫ := by rw [G.symC, real_inner_comm]
      have h2 : ⟪C (C b), bs g⟫ = ∑ f, ⟪C b, bs f⟫ * ⟪C (bs g), bs f⟫ := by rw [← inner_bs, G.symC]
      rw [h1, h2, mul_sum]; exact sum_congr rfl fun f _ => by ring
    simp only [this]
    rw [← inner_bs, hr, real_inner_comm]
  have b2 : T2 ≤ T ^ 2 := by
    rw [hT2]
    calc _ ≤ ∑ g, T * ⟪C (bs g : E), bs g⟫ := sum_le_sum fun g _ => by rw [hT]; exact G.sq_le _
      _ = _ := by rw [← mul_sum, ← tr_bs, ← hT]; ring
  have b3 : r ≤ T * n := by
    rw [hr, hn]
    calc _ ≤ ‖C (C b)‖ * ‖C b‖ := real_inner_le_norm _ _
      _ ≤ T * ‖C b‖ * ‖C b‖ := mul_le_mul_of_nonneg_right (by rw [hT]; exact G.norm_le _) (norm_nonneg _)
      _ = _ := by ring
  have tot : ∑ f, wv C b (bs f) = T ^ 2 * q + 2 * q * T2 + 3 * T * n + 4 * r := by
    have e1 : ∑ f, ∑ g, ⟪C (bs g : E), bs g⟫ * ⟪C b, b⟫ * ⟪C (bs f), bs f⟫ = T ^ 2 * q := by
      simp only [← sum_mul, ← mul_sum, ← tr_bs, ← hT, ← hq]; ring
    have e2 : ∑ f, ∑ g, ⟪C (bs g : E), bs g⟫ * ⟪C b, bs f⟫ ^ 2 = T * n := by
      simp only [← sum_mul, ← mul_sum, ← tr_bs, ← hT, s1]
    have e3 : ∑ f, ∑ g, ⟪C b, b⟫ * ⟪C (bs g : E), bs f⟫ ^ 2 = q * T2 := by
      rw [sum_comm]; simp only [← mul_sum, s3, ← hT2, ← hq]
    have e4 : ∑ f, ∑ g, ⟪C (bs f : E), bs f⟫ * ⟪C (bs g), b⟫ ^ 2 = T * n := by
      simp only [← sum_mul, ← mul_sum, ← tr_bs, ← hT, s2]
    have e5 : ∑ f, ∑ g, ⟪C (bs g : E), b⟫ * ⟪C b, bs f⟫ * ⟪C (bs g), bs f⟫ = r := by rw [sum_comm]; exact s4
    have e6 : ∑ f, ⟪C b, bs f⟫ * ∑ g, ⟪C (bs g : E), bs g⟫ * ⟪C b, bs f⟫ = T * n := by
      simp only [← sum_mul, ← tr_bs, ← hT]
      rw [← s1, mul_sum]; exact sum_congr rfl fun f _ => by ring
    have e7 : ∑ f, ⟪C b, bs f⟫ * ∑ g, ⟪C (bs g : E), b⟫ * ⟪C (bs g), bs f⟫ = r := by
      rw [← e5]; exact sum_congr rfl fun f _ => by rw [mul_sum]; exact sum_congr rfl fun g _ => by ring
    have e8 : ∑ f, ⟪C b, bs f⟫ ^ 2 * tr C = T * n := by rw [← sum_mul, s1, ← hT, mul_comm]
    have x1 : ∀ f, wv C b (bs f) = ∑ g, ⟪C (bs g : E), bs g⟫ * ⟪C b, b⟫ * ⟪C (bs f), bs f⟫ +
        2 * ∑ g, ⟪C (bs g : E), bs g⟫ * ⟪C b, bs f⟫ ^ 2 + 2 * ∑ g, ⟪C b, b⟫ * ⟪C (bs g : E), bs f⟫ ^ 2 +
        2 * ∑ g, ⟪C (bs f : E), bs f⟫ * ⟪C (bs g), b⟫ ^ 2 + 8 * ∑ g, ⟪C (bs g : E), b⟫ * ⟪C b, bs f⟫ * ⟪C (bs g), bs f⟫ -
        2 * (⟪C b, bs f⟫ * ∑ g, ⟪C (bs g : E), bs g⟫ * ⟪C b, bs f⟫) -
        4 * (⟪C b, bs f⟫ * ∑ g, ⟪C (bs g : E), b⟫ * ⟪C (bs g), bs f⟫) + ⟪C b, bs f⟫ ^ 2 * tr C := fun f => by
      rw [wv]; simp only [sum_add_distrib, ← mul_sum]; ring
    simp only [x1, sum_add_distrib, sum_sub_distrib, ← mul_sum, e6, e7, e8]
    simp only [← mul_sum] at e1 e2 e3 e4 e5
    rw [e1, e2, e3, e4, e5]; ring
  rw [tot, VV, ← hT, ← hq, ← hn]
  nlinarith [mul_le_mul_of_nonneg_left b2 q0, mul_nonneg T0 (mul_nonneg T0 q0)]

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

/-- Products of functions of independent variables. -/
theorem HI_indep {α : Type*} [MeasurableSpace α] {μ : Measure α} {X Y : α → ℝ} {a b : ℝ} (h : IndepFun X Y μ)
    (hX : HI μ X a) (hY : HI μ Y b) : HI μ (fun z => X z * Y z) (a * b) :=
  ⟨h.integrable_mul hX.1 hY.1, by
    rw [h.integral_fun_mul_eq_mul_integral hX.1.aestronglyMeasurable hY.1.aestronglyMeasurable, hX.2, hY.2]⟩

/-- One error is independent of the sum over the others. -/
theorem indep_one [IsProbabilityMeasure κ] {g : E → ℝ} (mg : Measurable g) (j : J) :
    IndepFun (fun ξ : J → E => ξ j) (fun ξ => ∑ i ∈ univ.erase j, g (ξ i)) (Measure.pi fun _ : J => κ) := by
  have ind : iIndepFun (fun (i : J) (ξ : J → E) => ξ i) (Measure.pi fun _ : J => κ) :=
    iIndepFun_pi (X := fun _ : J => id) fun _ => aemeasurable_id
  have h := ind.indepFun_finset {j} (univ.erase j) (by simp) fun i => measurable_pi_apply i
  let φ : (↥({j} : Finset J) → E) → E := fun z => z ⟨j, mem_singleton_self j⟩
  let ψ : (↥(univ.erase j) → E) → ℝ := fun z => ∑ i, g (z i)
  have mφ : Measurable φ := measurable_pi_apply (⟨j, mem_singleton_self j⟩ : ↥({j} : Finset J))
  have mψ : Measurable ψ := Finset.measurable_fun_sum _ fun i _ => mg.comp (measurable_pi_apply i)
  have h2 := h.comp mφ mψ
  have e : (fun ξ : J → E => ∑ i ∈ univ.erase j, g (ξ i)) = ψ ∘ fun ξ i => ξ i :=
    funext fun ξ => (sum_coe_sort (univ.erase j) fun i => g (ξ i)).symm
  rw [e]
  exact h2

theorem HI_sum_erase [IsProbabilityMeasure κ] {g : E → ℝ} {v : ℝ} (h1 : HI κ g 0) (h2 : HI κ (fun x => g x ^ 2) v) (j : J) :
    HI (Measure.pi fun _ : J => κ) (fun ξ => ∑ i ∈ univ.erase j, g (ξ i)) 0 ∧
    HI (Measure.pi fun _ : J => κ) (fun ξ => (∑ i ∈ univ.erase j, g (ξ i)) ^ 2) ((Fintype.card J - 1) * v) := by
  have L2 : MemLp g 2 κ := (memLp_two_iff_integrable_sq h1.1.aestronglyMeasurable).mpr h2.1
  have L : ∀ j : J, MemLp (fun ξ : J → E => g (ξ j)) 2 (Measure.pi fun _ : J => κ) := fun j =>
    L2.comp_measurePreserving (measurePreserving_eval (fun _ : J => κ) j)
  have Ls : MemLp (fun ξ : J → E => ∑ i ∈ univ.erase j, g (ξ i)) 2 (Measure.pi fun _ : J => κ) := memLp_finsetSum _ fun j _ => L j
  have ind : iIndepFun (fun (j : J) (ξ : J → E) => g (ξ j)) (Measure.pi fun _ : J => κ) :=
    iIndepFun_pi (X := fun _ : J => g) fun _ => h1.1.aestronglyMeasurable.aemeasurable
  have m0 : ∀ j : J, ∫ ξ : J → E, g (ξ j) ∂(Measure.pi fun _ : J => κ) = 0 := fun j => (HI_eval h1 j).2
  have s0 : HI (Measure.pi fun _ : J => κ) (fun ξ => ∑ i ∈ univ.erase j, g (ξ i)) 0 :=
    (HI.sum (univ.erase j) fun i => HI_eval h1 i).congr (fun _ => rfl) (by simp)
  refine ⟨s0, Ls.integrable_sq, ?_⟩
  have vs := IndepFun.variance_sum (s := univ.erase j) (X := fun (j : J) (ξ : J → E) => g (ξ j)) (fun j _ => L j)
    fun i _ j _ hij => ind.indepFun hij
  have e : (∑ i ∈ univ.erase j, fun ξ : J → E => g (ξ i)) = fun ξ => ∑ i ∈ univ.erase j, g (ξ i) := by ext ξ; simp
  rw [e, variance_eq_integral Ls.aemeasurable, s0.2] at vs
  simp only [sub_zero] at vs
  rw [vs]
  have : ∀ j : J, Var[fun ξ : J → E => g (ξ j); Measure.pi fun _ : J => κ] = v := fun j => by
    rw [variance_eq_integral (L j).aemeasurable, m0]
    simp only [sub_zero]
    exact (HI_eval h2 j).2
  simp only [this, sum_const, card_erase_of_mem (mem_univ j), card_univ, nsmul_eq_mul]
  rw [Nat.cast_sub Fintype.card_pos]; simp

/-- A sum of `w` times the square of a sum of centered terms. -/
theorem HI_wg [IsProbabilityMeasure κ] {w g : E → ℝ} {a v c d : ℝ} (mw : Measurable w) (mg : Measurable g) (hw : HI κ w a)
    (h1 : HI κ g 0) (h2 : HI κ (fun x => g x ^ 2) v) (h3 : HI κ (fun x => w x * g x) c) (h4 : HI κ (fun x => w x * g x ^ 2) d) :
    HI (Measure.pi fun _ : J => κ) (fun ξ => (∑ j, w (ξ j)) * (∑ j, g (ξ j)) ^ 2)
      (Fintype.card J * (d + (Fintype.card J - 1) * (a * v))) := by
  have one : ∀ j : J, HI (Measure.pi fun _ : J => κ) (fun ξ => w (ξ j) * (∑ i, g (ξ i)) ^ 2) (d + (Fintype.card J -
      1) * (a * v)) := fun j => by
    obtain ⟨s1, s2⟩ := HI_sum_erase (J := J) h1 h2 j
    have ind := indep_one (κ := κ) mg j
    have i1 := HI_indep (ind.comp (φ := fun x => w x * g x) (ψ := id) (by fun_prop) measurable_id) (HI_eval h3 j) s1
    have i2 := HI_indep (ind.comp (φ := w) (ψ := fun x => x ^ 2) mw (by fun_prop)) (HI_eval hw j) s2
    refine (((HI_eval h4 j).add (i1.mul 2)).add i2).congr (fun ξ => ?_) (by ring)
    rw [← add_sum_erase univ (fun i => g (ξ i)) (mem_univ j)]
    change w (ξ j) * g (ξ j) ^ 2 + 2 * (w (ξ j) * g (ξ j) * ∑ i ∈ univ.erase j, g (ξ i)) +
      w (ξ j) * (∑ i ∈ univ.erase j, g (ξ i)) ^ 2 = _
    ring
  exact (HI.sum univ one).congr (fun ξ => by rw [sum_mul]) (by simp; ring)

/-- The total square of a batch, of its residuals and of its scaled mean. -/
noncomputable def tT (ξ : J → E) : ℝ := ∑ j, ‖ξ j‖ ^ 2
noncomputable def tA (ξ : J → E) : ℝ := ∑ j, ‖ξ j - av ξ‖ ^ 2
noncomputable def sm (ξ : J → E) : E := √(Fintype.card J : ℝ) • av ξ

theorem tT_split (ξ : J → E) : tT ξ = tA ξ + ‖sm ξ‖ ^ 2 := by
  have hn := cJ (J := J)
  have h1 : ∑ j, ⟪ξ j, av ξ⟫ = Fintype.card J * ‖av ξ‖ ^ 2 := by
    rw [← sum_inner, sum_eq, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [tT, tA, sm, norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hn.le, sum_const, card_univ, nsmul_eq_mul]
  ring

theorem tA_nonneg (ξ : J → E) : 0 ≤ tA ξ := sum_nonneg fun j _ => sq_nonneg _
theorem tA_le (ξ : J → E) : tA ξ ≤ tT ξ := by rw [tT_split]; linarith [sq_nonneg ‖sm ξ‖]
theorem tT_nonneg (ξ : J → E) : 0 ≤ tT ξ := (tA_nonneg ξ).trans (tA_le ξ)
theorem tA_sh (p : (J → E) × (J → E)) : tA (sh p) = tA p.1 := by simp only [tA, res_sh]
theorem sm_sh (p : (J → E) × (J → E)) : sm (sh p) = sm p.2 := by rw [sm, av_sh]; rfl
theorem sm_meas : Measurable (sm : (J → E) → E) := by have := av_meas (J := J) (E := E); unfold sm; fun_prop
theorem tA_meas : Measurable (tA : (J → E) → ℝ) := by have := av_meas (J := J) (E := E); unfold tA; fun_prop

theorem Ar_le (ξ : J → E) (b f : E) : |⟪Ar ξ b, f⟫| ≤ ‖b‖ * ‖f‖ * tA ξ := by
  rw [Ar, sum_inner, tA, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [real_inner_smul_left, abs_mul]
  calc _ ≤ (‖ξ j - av ξ‖ * ‖b‖) * (‖ξ j - av ξ‖ * ‖f‖) :=
        mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Functions that grow at most like the cube of the total square are integrable. -/
theorem int_dom (G : Gs κ C S) {F : (J → E) → ℝ} (mF : Measurable F) (c : ℝ) (h : ∀ ξ, |F ξ| ≤ c * (1 + tT ξ) ^ 3) :
    Integrable F (Measure.pi fun _ : J => κ) := by
  have := G.law.prob
  have n6 : HI κ (fun x => ‖x‖ ^ 6) (∫ x, ‖x‖ ^ 6 ∂κ) := ⟨G.norm6.1, rfl⟩
  have i := (HI.sum univ fun j : J => HI_eval n6 j).1
  have c0 : 0 ≤ c := by
    have := (abs_nonneg _).trans (h 0)
    have p : 0 < (1 + tT (0 : J → E)) ^ 3 := by have := tT_nonneg (0 : J → E); positivity
    exact nonneg_of_mul_nonneg_left this p
  refine (((integrable_const (1 : ℝ)).add (i.const_mul ((Fintype.card J : ℝ) ^ 2))).const_mul (4 * c)).mono'
    mF.aestronglyMeasurable (.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs]
  refine (h ξ).trans ?_
  have h1 := cube_le (univ : Finset J) (y := fun j => ‖ξ j‖ ^ 2) (c := fun _ => (1 : ℝ)) (fun j => sq_nonneg _)
      (fun _ => zero_le_one)
    fun j h => absurd h one_ne_zero
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, one_pow, div_one, ← pow_mul, Nat.reduceMul] at h1
  have h2 := tT_nonneg ξ
  have h3 : (1 + tT ξ) ^ 3 ≤ 4 * (1 + tT ξ ^ 3) := by nlinarith [mul_nonneg h2 (sq_nonneg (tT ξ - 1)), sq_nonneg (tT ξ - 1)]
  have h4 : tT ξ ^ 3 ≤ (Fintype.card J : ℝ) ^ 2 * ∑ j, ‖ξ j‖ ^ 6 := h1
  calc c * (1 + tT ξ) ^ 3 ≤ c * (4 * (1 + (Fintype.card J : ℝ) ^ 2 * ∑ j, ‖ξ j‖ ^ 6)) :=
        mul_le_mul_of_nonneg_left (h3.trans (by linarith)) c0
    _ = _ := by simp only [Pi.add_apply]; ring

/-- One coordinate of the centered scatter of the residuals and of the term of the mean. -/
noncomputable def xX (C : E →L[ℝ] E) (b f : E) (ξ : J → E) : ℝ := ⟪Ar ξ b, f⟫ - (Fintype.card J - 1) * ⟪C b, f⟫
noncomputable def yY (C : E →L[ℝ] E) (b f η : E) : ℝ := ⟪⟪η, b⟫ • η - C b, f⟫

theorem xy (ξ : J → E) (b f : E) : ∑ j, yY C b f (ξ j) = xX C b f ξ + yY C b f (sm ξ) := by
  have := congrArg (fun x => ⟪x, f⟫) (scatter_split ξ b)
  simp only [sum_inner, inner_add_left] at this
  simp only [xX, yY, sm, inner_sub_left, sum_sub_distrib, this, sum_const, card_univ, nsmul_eq_mul]; ring

theorem xX_meas (b f : E) : Measurable (xX (J := J) C b f) := by have := Ar_meas (J := J) b f; unfold xX; fun_prop
theorem yY_meas (b f : E) : Measurable (yY C b f) := by unfold yY; fun_prop

/-- **A third moment of the residuals.** -/
theorem tA_xX (G : Gs κ C S) (b f : E) : HI (Measure.pi fun _ : J => κ) (fun ξ => tA ξ * xX C b f ξ ^ 2)
    ((Fintype.card J - 1) * (wv C b f + (Fintype.card J - 2) * (tr C * (⟪C b, b⟫ * ⟪C f, f⟫ + ⟪C b, f⟫ ^ 2)))) := by
  have := G.law.prob
  have mx := xX_meas (J := J) (C := C) b f
  have my := yY_meas (C := C) b f
  have ms := sm_meas (J := J) (E := E)
  have mA := tA_meas (J := J) (E := E)
  obtain ⟨K, hK⟩ : ∃ K, K = ‖b‖ * ‖f‖ + |((Fintype.card J : ℝ) - 1) * ⟪C b, f⟫| := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have bx : ∀ ξ : J → E, |xX C b f ξ| ≤ K * (1 + tT ξ) := fun ξ => by
    have h1 := Ar_le ξ b f
    have h2 := tA_le ξ
    have h3 := tT_nonneg ξ
    have h4 : ‖b‖ * ‖f‖ * tA ξ ≤ ‖b‖ * ‖f‖ * tT ξ := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 := abs_nonneg (((Fintype.card J : ℝ) - 1) * ⟪C b, f⟫)
    have h6 : 0 ≤ ‖b‖ * ‖f‖ := by positivity
    refine (abs_sub _ _).trans ?_
    rw [hK]; nlinarith [mul_nonneg h5 h3]
  have i1 : Integrable (fun ξ : J → E => tA ξ * xX C b f ξ) (Measure.pi fun _ : J => κ) := by
    refine int_dom G (by fun_prop) K fun ξ => ?_
    have h1 := bx ξ; have h2 := tA_le ξ; have h3 := tT_nonneg ξ; have h4 := tA_nonneg ξ
    rw [abs_mul, abs_of_nonneg h4]
    calc _ ≤ tT ξ * (K * (1 + tT ξ)) := mul_le_mul h2 h1 (abs_nonneg _) h3
      _ ≤ K * (1 + tT ξ) ^ 3 := by
          nlinarith [mul_nonneg K0 h3, mul_nonneg K0 (mul_nonneg h3 h3), mul_nonneg K0 (mul_nonneg h3 (mul_nonneg h3 h3))]
  have i2 : Integrable (fun ξ : J → E => tA ξ * xX C b f ξ ^ 2) (Measure.pi fun _ : J => κ) := by
    refine int_dom G (by fun_prop) (K ^ 2) fun ξ => ?_
    have h1 := bx ξ; have h2 := tA_le ξ; have h3 := tT_nonneg ξ; have h4 := tA_nonneg ξ
    rw [abs_mul, abs_of_nonneg h4, abs_pow]
    calc _ ≤ (1 + tT ξ) * (K * (1 + tT ξ)) ^ 2 :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ (abs_nonneg _) h1 2) (by positivity) (by linarith)
      _ = _ := by ring
  have hy1 : HI κ (yY C b f) 0 := G.outer_one b f
  have hy2 : HI κ (fun x => yY C b f x ^ 2) (⟪C b, b⟫ * ⟪C f, f⟫ + ⟪C b, f⟫ ^ 2) := G.outer_two b f
  have hy4 : HI κ (fun x => ‖x‖ ^ 2 * yY C b f x ^ 2) (wv C b f) := G.wy b f
  have hy3 : HI κ (fun x => ‖x‖ ^ 2 * yY C b f x) (∫ x, ‖x‖ ^ 2 * yY C b f x ∂κ) := by
    refine ⟨(G.norm_two.1.add hy4.1).mono' (by fun_prop) (.of_forall fun x => ?_), rfl⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    change _ ≤ ‖x‖ ^ 2 + ‖x‖ ^ 2 * yY C b f x ^ 2
    have : |yY C b f x| ≤ 1 + yY C b f x ^ 2 := by
      rw [← sq_abs (yY C b f x)]
      nlinarith [sq_nonneg (|yY C b f x| - 1), abs_nonneg (yY C b f x)]
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ‖x‖)]
  have T := HI_wg (J := J) (w := fun x => ‖x‖ ^ 2) (by fun_prop) my G.norm_two hy1 hy2 hy3 hy4
  have X1 : HI (Measure.pi fun _ : J => κ) (xX C b f) 0 := by
    have c : HI (Measure.pi fun _ : J => κ) (fun _ => ((Fintype.card J : ℝ) - 1) * ⟪C b, f⟫) (((Fintype.card J : ℝ) -
        1) * ⟪C b, f⟫) :=
      ⟨integrable_const _, by simp⟩
    exact ((Ar_mean (J := J) G b f).sub c).congr (fun ξ => rfl) (sub_self _)
  have X2 : HI (Measure.pi fun _ : J => κ) (fun ξ => xX C b f ξ ^ 2) _ := Ar_two (J := J) G b f
  have A1 : HI (Measure.pi fun _ : J => κ) (tA : (J → E) → ℝ) ((Fintype.card J - 1) * tr C) := by
    refine ((HI.sum univ fun j : J => HI_eval G.norm_two j).sub (HI_mean (J := J) G (g :=
        fun x => ‖x‖ ^ 2) (by fun_prop) G.norm_two)).congr
      (fun ξ => ?_) (by simp; ring)
    have := tT_split ξ
    simp only [tT, sm] at this; linarith
  have B1 := HI_mean (J := J) G (g := fun x => ‖x‖ ^ 2) (by fun_prop) G.norm_two
  have Y1 := HI_mean (J := J) G (g := yY C b f) my hy1
  have Y2 := HI_mean (J := J) G (g := fun x => yY C b f x ^ 2) (by fun_prop) hy2
  have Y3 := HI_mean (J := J) G (g := fun x => ‖x‖ ^ 2 * yY C b f x) (by fun_prop) hy3
  have Y4 := HI_mean (J := J) G (g := fun x => ‖x‖ ^ 2 * yY C b f x ^ 2) (by fun_prop) hy4
  have pr : ∀ {F H : (J → E) → ℝ} {u v : ℝ}, HI (Measure.pi fun _ : J => κ) F u → HI (Measure.pi fun _ : J => κ) H v →
      HI ((Measure.pi fun _ : J => κ).prod (Measure.pi fun _ : J => κ)) (fun p => F p.1 * H p.2) (u * v) := fun {F H u v} hF hH =>
    ⟨hF.1.mul_prod hH.1, by rw [integral_prod_mul F H, hF.2, hH.2]⟩
  have o : HI (Measure.pi fun _ : J => κ) (fun _ : J → E => (1 : ℝ)) 1 := ⟨integrable_const _, by simp⟩
  have key : ∫ p, (tA p.1 + ‖sm p.2‖ ^ 2) * (xX C b f p.1 + yY C b f (sm p.2)) ^ 2
      ∂((Measure.pi fun _ : J => κ).prod (Measure.pi fun _ : J => κ)) = Fintype.card J * (wv C b f +
        (Fintype.card J - 1) * (tr C * (⟪C b, b⟫ * ⟪C f, f⟫ + ⟪C b, f⟫ ^ 2))) := by
    rw [← T.2]
    conv_rhs => rw [← law_shift (J := J) G]
    rw [integral_map sh_meas.aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    have e1 := tT_split (sh p)
    rw [tT, tA_sh, sm_sh] at e1
    have e2 := xy (C := C) (sh p) b f
    have e3 : xX C b f (sh p) = xX C b f p.1 := by simp only [xX, Ar_sh]
    rw [e3, sm_sh] at e2
    simp only [e1, e2]
  have D1 : HI (Measure.pi fun _ : J => κ) (fun ξ => tA ξ * xX C b f ξ ^ 2) (∫ ξ, tA ξ *
      xX C b f ξ ^ 2 ∂(Measure.pi fun _ : J => κ)) := ⟨i2, rfl⟩
  have D2 : HI (Measure.pi fun _ : J => κ) (fun ξ => tA ξ * xX C b f ξ) (∫ ξ, tA ξ * xX C b f ξ ∂(Measure.pi fun _ : J =>
      κ)) := ⟨i1, rfl⟩
  have tot := (((((pr D1 o).add ((pr D2 Y1).mul 2)).add (pr A1 Y2)).add (pr X2 B1)).add ((pr X1 Y3).mul 2)).add (pr o Y4)
  have tot2 := tot.2
  have e : ∀ p : (J → E) × (J → E), tA p.1 * xX C b f p.1 ^ 2 * 1 +
      2 * (tA p.1 * xX C b f p.1 * yY C b f (√(Fintype.card J : ℝ) • av p.2)) +
      tA p.1 * yY C b f (√(Fintype.card J : ℝ) • av p.2) ^ 2 + xX C b f p.1 ^ 2 * ‖√(Fintype.card J : ℝ) • av p.2‖ ^ 2 +
      2 * (xX C b f p.1 * (‖√(Fintype.card J : ℝ) • av p.2‖ ^ 2 * yY C b f (√(Fintype.card J : ℝ) • av p.2))) +
      1 * (‖√(Fintype.card J : ℝ) • av p.2‖ ^ 2 * yY C b f (√(Fintype.card J : ℝ) • av p.2) ^ 2) =
      (tA p.1 + ‖sm p.2‖ ^ 2) * (xX C b f p.1 + yY C b f (sm p.2)) ^ 2 := fun p => by simp only [sm]; ring
  simp only [e] at tot2
  rw [key] at tot2
  refine ⟨i2, ?_⟩
  linarith

end third

section price

open MidpointLaw (Damp)

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] {κ : Measure E} {C S : E →L[ℝ] E}

/-- The damping with the estimate, written around the damping with the true covariance. -/
theorem damp_diff {Z Zh P P₀ : E →L[ℝ] E} (D : Damp Zh P) (D₀ : Damp Z P₀) (a : E) :
    P a = P₀ a + (1 / 4 : ℝ) • P (Z (P₀ a) - Zh (P₀ a)) := by
  have h1 := D₀.inv' a
  have h2 := D.inv (P₀ a)
  have h3 : a = (P₀ a + (1 / 4 : ℝ) • Zh (P₀ a)) + (1 / 4 : ℝ) • (Z (P₀ a) - Zh (P₀ a)) := by
    conv_lhs => rw [← h1]
    module
  conv_lhs => rw [h3]
  rw [map_add, h2, map_smul]

/-- The quadratic form of the excess, between two expressions of second order. -/
theorem damp_form {Z Zh P P₀ : E →L[ℝ] E} (D : Damp Zh P) (D₀ : Damp Z P₀) (a : E) {l : ℝ} (l0 : 0 ≤ l)
    (hl : ∀ x, ⟪Z x, x⟫ ≤ l * ‖x‖ ^ 2) {u : E} (hu : u = Z (P₀ a) - Zh (P₀ a)) :
    ⟪u, P₀ a⟫ + 1 / 2 * ‖u‖ ^ 2 - 3 / 16 * ⟪Zh u, u⟫ ≤ ⟪Z (P a) - Zh (P a), P a⟫ ∧
    ⟪Z (P a) - Zh (P a), P a⟫ ≤ ⟪u, P₀ a⟫ + (1 / 2 + l / 16) * ‖u‖ ^ 2 := by
  have hP := damp_diff D D₀ a
  rw [← hu] at hP
  obtain ⟨v, hv⟩ : ∃ v, v = P u := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = P₀ a := ⟨_, rfl⟩
  have huv : v + (1 / 4 : ℝ) • Zh v = u := by rw [hv]; exact D.inv' u
  rw [← hv, ← hb] at hP
  rw [← hb] at hu ⊢
  have s1 : ∀ x y, ⟪Zh x, y⟫ = ⟪x, Zh y⟫ := D.sym
  have s2 : ∀ x y, ⟪Z x, y⟫ = ⟪x, Z y⟫ := D₀.sym
  have form : ⟪Z (P a) - Zh (P a), P a⟫ = ⟪u, b⟫ + 1 / 2 * ⟪u, v⟫ + 1 / 16 * (⟪Z v, v⟫ - ⟪Zh v, v⟫) := by
    have c : ⟪Z v - Zh v, b⟫ = ⟪u, v⟫ := by rw [hu, inner_sub_left, inner_sub_left, s1, s2, real_inner_comm,
        real_inner_comm (Zh b)]
    have e : Z (P a) - Zh (P a) = u + (1 / 4 : ℝ) • (Z v - Zh v) := by rw [hP, hu]; simp only [map_add, map_smul]; module
    rw [e, hP]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, c]
    rw [inner_sub_left]; ring
  have f1 : ⟪u, v⟫ = ‖v‖ ^ 2 + 1 / 4 * ⟪Zh v, v⟫ := by
    rw [← huv, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have f2 : ‖u‖ ^ 2 = ‖v‖ ^ 2 + 1 / 2 * ⟪Zh v, v⟫ + 1 / 16 * ‖Zh v‖ ^ 2 := by
    rw [← huv, norm_add_sq_real, norm_smul, real_inner_smul_right, real_inner_comm, mul_pow]; norm_num; ring
  have f3 : ⟪Zh u, u⟫ = ⟪Zh v, v⟫ + 1 / 2 * ‖Zh v‖ ^ 2 + 1 / 16 * ⟪Zh (Zh v), Zh v⟫ := by
    rw [← huv]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    rw [s1 (Zh v) v, real_inner_self_eq_norm_sq]; ring
  have p1 := D.pos v
  have p2 := D.pos (Zh v)
  have p3 := D₀.pos v
  have p4 := hl v
  have p5 := sq_nonneg ‖Zh v‖
  rw [form]
  constructor
  · rw [f1, f2, f3]; linarith
  · have p6 : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by rw [f2]; linarith
    have p7 := mul_le_mul_of_nonneg_left p6 l0
    have p8 : ⟪u, v⟫ ≤ ‖u‖ ^ 2 := by rw [f1, f2]; linarith
    linarith

theorem Ar_smul (ξ : J → E) (h : ℝ) (x : E) :
    BatchVar.Zh ξ h id x = (h ^ 2 / (Fintype.card J * (Fintype.card J - 1))) • Ar ξ x := by rw [BatchVar.Zh_apply]; rfl

theorem Ar_form (ξ : J → E) (x : E) : ⟪Ar ξ x, x⟫ ≤ tA ξ * ‖x‖ ^ 2 :=
  (le_abs_self _).trans ((Ar_le ξ x x).trans (le_of_eq (by ring)))

/-- The third moment of the scatter of the residuals. -/
theorem tA_X (G : Gs κ C S) (b : E) : HI (Measure.pi fun _ : J => κ) (fun ξ => tA ξ * ‖Ar ξ b - ((Fintype.card J : ℝ) -
    1) • C b‖ ^ 2)
    ((Fintype.card J - 1) * (∑ i, wv C b (bs i) + (Fintype.card J - 2) * (tr C * VV C b))) := by
  refine (HI.sum univ fun i => tA_xX (J := J) G b (bs i)).congr (fun ξ => ?_) ?_
  · rw [← mul_sum, norm_bs (Ar ξ b - ((Fintype.card J : ℝ) - 1) • C b)]
    congr 1
    exact sum_congr rfl fun i _ => by rw [xX, inner_sub_left, real_inner_smul_left]
  · rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, VV_sum G]

/-- The first-order term of the excess: `(Z² + Z tr Z) / (2 m)` as a quadratic form. -/
noncomputable def lead (Z : E →L[ℝ] E) (m : ℝ) (a : E) : ℝ := (‖Z a‖ ^ 2 + tr Z * ⟪Z a, a⟫) / (2 * m)

theorem lead_damp {Z P₀ : E →L[ℝ] E} (D₀ : Damp Z P₀) {m : ℝ} (hm : 0 < m) (hz : ∀ x, ‖Z x‖ ^ 2 ≤
    tr Z * ⟪Z x, x⟫) (z0 : 0 ≤ tr Z) (a : E) :
    (1 - tr Z / 2) * lead Z m a ≤ lead Z m (P₀ a) ∧ lead Z m (P₀ a) ≤ lead Z m a := by
  obtain ⟨b, hb⟩ : ∃ b, b = P₀ a := ⟨_, rfl⟩
  have h1 := D₀.inv' a
  rw [← hb] at h1 ⊢
  have s := D₀.sym
  have f1 : ‖Z a‖ ^ 2 = ‖Z b‖ ^ 2 + 1 / 2 * ⟪Z (Z b), Z b⟫ + 1 / 16 * ‖Z (Z b)‖ ^ 2 := by
    rw [← h1, map_add, map_smul, norm_add_sq_real, norm_smul, real_inner_smul_right, real_inner_comm, mul_pow]; norm_num; ring
  have f2 : ⟪Z a, a⟫ = ⟪Z b, b⟫ + 1 / 2 * ‖Z b‖ ^ 2 + 1 / 16 * ⟪Z (Z b), Z b⟫ := by
    rw [← h1]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    rw [s (Z b) b, real_inner_self_eq_norm_sq]; ring
  obtain ⟨z, hz'⟩ : ∃ z, z = tr Z := ⟨_, rfl⟩
  rw [← hz'] at z0 hz
  have p1 := hz b
  have p2 := hz (Z b)
  have p3 := D₀.pos b
  have p4 := D₀.pos (Z b)
  have p5 := sq_nonneg ‖Z b‖
  have p6 := sq_nonneg ‖Z (Z b)‖
  have p7 : ⟪Z (Z b), Z b⟫ ≤ z * ‖Z b‖ ^ 2 := by
    -- Cauchy-Schwarz with the bound on `Z (Z b)`
    have c1 := real_inner_le_norm (Z (Z b)) (Z b)
    rcases p4.eq_or_lt with h | h
    · rw [← h]; positivity
    · have c2 : ⟪Z (Z b), Z b⟫ ^ 2 ≤ (z * ⟪Z (Z b), Z b⟫) * ‖Z b‖ ^ 2 := by
        calc _ ≤ (‖Z (Z b)‖ * ‖Z b‖) ^ 2 := pow_le_pow_left₀ p4 c1 2
          _ = ‖Z (Z b)‖ ^ 2 * ‖Z b‖ ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right p2 p5
      refine le_of_mul_le_mul_left ?_ h
      linarith
  have m2 : 0 < 2 * m := by linarith
  have q1 : ‖Z b‖ ^ 2 ≤ ‖Z a‖ ^ 2 := by rw [f1]; linarith
  have q2 : ⟪Z b, b⟫ ≤ ⟪Z a, a⟫ := by rw [f2]; linarith
  have r1 : (1 - z / 2) * ‖Z a‖ ^ 2 ≤ ‖Z b‖ ^ 2 := by
    have h7 := mul_le_mul_of_nonneg_left q1 z0
    have h8 : z * ⟪Z (Z b), Z b⟫ ≤ 8 * (z * (‖Z a‖ ^ 2 - ‖Z b‖ ^ 2)) := by
      have : ⟪Z (Z b), Z b⟫ ≤ 8 * (‖Z a‖ ^ 2 - ‖Z b‖ ^ 2) := by rw [f1]; linarith
      calc _ ≤ z * (8 * (‖Z a‖ ^ 2 - ‖Z b‖ ^ 2)) := mul_le_mul_of_nonneg_left this z0
        _ = _ := by ring
    linarith
  have r2 : (1 - z / 2) * ⟪Z a, a⟫ ≤ ⟪Z b, b⟫ := by
    have h7 := mul_le_mul_of_nonneg_left q2 z0
    have h8 : z * ‖Z b‖ ^ 2 ≤ 8 * (z * (⟪Z a, a⟫ - ⟪Z b, b⟫)) := by
      have : ‖Z b‖ ^ 2 ≤ 8 * (⟪Z a, a⟫ - ⟪Z b, b⟫) := by rw [f2]; linarith
      calc _ ≤ z * (8 * (⟪Z a, a⟫ - ⟪Z b, b⟫)) := mul_le_mul_of_nonneg_left this z0
        _ = _ := by ring
    linarith
  unfold lead
  rw [← hz']
  constructor
  · rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ m2.le
    have := mul_le_mul_of_nonneg_left r2 z0
    linarith
  · refine div_le_div_of_nonneg_right ?_ m2.le
    have := mul_le_mul_of_nonneg_left q2 z0
    linarith

/-- The dampings of the estimates exist for every batch. -/
theorem damp_exists (hB : 2 ≤ Fintype.card J) (h : ℝ) : ∃ Ph : (J → E) → E →L[ℝ] E, ∀ ξ, Damp (BatchVar.Zh ξ h id) (Ph ξ) := by
  have : ∀ ξ : J → E, ∃ P, Damp (BatchVar.Zh ξ h id) P := fun ξ =>
    Damp.exists _ (BatchVar.Zh_sym h id) fun x => by
      have hB' : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hB
      rw [BatchVar.Zh_form]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))) (sum_nonneg fun j _ => sq_nonneg _)
  choose Ph hP using this
  exact ⟨Ph, hP⟩

/-- The estimate from one batch is unbiased. -/
theorem unbiased (G : Gs κ C S) (hB : 2 ≤ Fintype.card J) (h : ℝ) (e f : E) :
    HI (Measure.pi fun _ : J => κ) (fun ξ => ⟪BatchVar.Zh ξ h id e, f⟫) ⟪(h ^ 2 / Fintype.card J : ℝ) • C e, f⟫ := by
  have hn := cJ (J := J)
  have hm : (0 : ℝ) < Fintype.card J - 1 := by
    have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hB
    linarith
  refine ((Ar_mean (J := J) G e f).mul (h ^ 2 / (Fintype.card J * (Fintype.card J - 1)))).congr (fun ξ => ?_) ?_
  · rw [Ar_smul, real_inner_smul_left]
  · rw [real_inner_smul_left]; field_simp

/-- **The price of estimating the noise covariance from one batch.** The errors of the `B` scores are independent `N(0, C)`,
`Z = (h² / B) C` is the covariance of the kick noise, and the batch gives both the noise and the estimate `Zh`. The covariance
of the refreshed velocity exceeds the identity by `(Z² + Z tr Z) / (2 m)` with `m =
    B - 1`, up to a relative error of order `Z`. -/
theorem price (G : Gs κ C S) (hB : 2 ≤ Fintype.card J) (h : ℝ) {Ph : (J → E) → E →L[ℝ] E}
    (D : ∀ ξ, Damp (BatchVar.Zh ξ h id) (Ph ξ)) {Z : E →L[ℝ] E} (hZ : Z = (h ^ 2 / Fintype.card J : ℝ) • C)
    {l : ℝ} (l0 : 0 ≤ l) (hl : ∀ x, ⟪Z x, x⟫ ≤ l * ‖x‖ ^ 2) {m : ℝ} (hm : m = Fintype.card J - 1) (a : E) {ex : ℝ}
    (hex : ex = ∫ z, ⟪a, ((2 : ℝ) • Ph z.1 z.2 - z.2) + h • Ph z.1 (av z.1)⟫ ^ 2 ∂((Measure.pi fun _ : J =>
        κ).prod (stdGaussian E)) -
      ‖a‖ ^ 2) :
    (1 - (7 / 8 + 9 / (4 * m)) * tr Z) * lead Z m a ≤ ex ∧ ex ≤ (1 + l / 8) * lead Z m a := by
  have := G.law.prob
  have hn := cJ (J := J)
  have m0 : 1 ≤ m := by
    have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hB
    linarith
  have mp : 0 < m := by linarith
  have Za : ∀ x, Z x = (h ^ 2 / Fintype.card J : ℝ) • C x := fun x => by rw [hZ]; rfl
  have c0 : 0 ≤ h ^ 2 / Fintype.card J := by positivity
  have Zs : ∀ x y, ⟪Z x, y⟫ = ⟪x, Z y⟫ := fun x y => by rw [Za, Za, real_inner_smul_left, real_inner_smul_right, G.symC]
  have Zp : ∀ x, 0 ≤ ⟪Z x, x⟫ := fun x => by rw [Za, real_inner_smul_left]; exact mul_nonneg c0 (G.pos x)
  have Zt : tr Z = h ^ 2 / Fintype.card J * tr C := by rw [hZ, OneDatum.tr_smul]
  have z0 : 0 ≤ tr Z := by rw [Zt]; exact mul_nonneg c0 G.tr_nonneg
  have Zq : ∀ x, ‖Z x‖ ^ 2 ≤ tr Z * ⟪Z x, x⟫ := fun x => by
    rw [Zt, Za, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left]
    calc _ ≤ (h ^ 2 / Fintype.card J) ^ 2 * (tr C * ⟪C x, x⟫) := mul_le_mul_of_nonneg_left (G.sq_le x) (sq_nonneg _)
      _ = _ := by ring
  obtain ⟨P₀, D₀⟩ := Damp.exists Z Zs Zp
  obtain ⟨b, hb⟩ : ∃ b, b = P₀ a := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = h ^ 2 / (Fintype.card J * m) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have sm' : s * m = h ^ 2 / Fintype.card J := by rw [hs]; field_simp
  obtain ⟨u, hu⟩ : ∃ u : (J → E) → E, u = fun ξ => Z b - BatchVar.Zh ξ h id b := ⟨_, rfl⟩
  have uX : ∀ ξ, u ξ = (-s) • (Ar ξ b - ((Fintype.card J : ℝ) - 1) • C b) := fun ξ => by
    simp only [hu]
    rw [Za, Ar_smul, ← hm, ← hs, ← sm']; module
  obtain ⟨V, hV⟩ : ∃ V, V = 2 * lead Z m b := ⟨_, rfl⟩
  have eV : V = s ^ 2 * m * VV C b := by
    rw [hV, lead, VV, Zt, Za, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left, ← sm']
    field_simp; ring
  have V0 : 0 ≤ V := by
    rw [eV, VV]; have := G.tr_nonneg; have := G.pos b; positivity
  -- the three means
  have E1 : HI (Measure.pi fun _ : J => κ) (fun ξ => ⟪u ξ, b⟫) 0 := by
    have c : HI (Measure.pi fun _ : J => κ) (fun _ => ⟪Z b, b⟫) ⟪Z b, b⟫ := ⟨integrable_const _, by simp⟩
    exact (c.sub (unbiased (J := J) G hB h b b)).congr (fun ξ => by simp only [hu]; rw [inner_sub_left]) (by rw [Za, sub_self])
  have E2 : HI (Measure.pi fun _ : J => κ) (fun ξ => ‖u ξ‖ ^ 2) V := by
    refine (wishart (J := J) G hB h b).congr (fun ξ => ?_) ?_
    · simp only [hu]; rw [Za, norm_sub_rev]
    · rw [eV, VV, ← sm', ← hm]; field_simp
  have E3 : HI (Measure.pi fun _ : J => κ) (fun ξ => s * (tA ξ * ‖u ξ‖ ^ 2))
      (s ^ 3 * (m * (∑ i, wv C b (bs i) + (m - 1) * (tr C * VV C b)))) := by
    refine ((tA_X (J := J) G b).mul (s ^ 3)).congr (fun ξ => ?_) (by rw [hm]; ring)
    rw [uX, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have v3 : s ^ 3 * (m * (∑ i, wv C b (bs i) + (m - 1) * (tr C * VV C b))) ≤ (1 + 6 / m) * tr Z * V := by
    have w := wv_sum G b
    have e : (1 + 6 / m) * tr Z * V = s ^ 3 * (m * (7 * tr C * VV C b + (m - 1) * (tr C * VV C b))) := by
      rw [eV, Zt, ← sm']; field_simp; ring
    rw [e]
    have : 0 ≤ s ^ 3 := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) mp.le) this
  -- the bounds for each batch
  obtain ⟨F, hF⟩ : ∃ F : (J → E) → ℝ, F = fun ξ => ⟪(h ^ 2 / Fintype.card J : ℝ) • C (Ph ξ a) -
      BatchVar.Zh ξ h id (Ph ξ a), Ph ξ a⟫ :=
    ⟨_, rfl⟩
  have lo : ∀ ξ, ⟪u ξ, b⟫ + 1 / 2 * ‖u ξ‖ ^ 2 - 3 / 16 * (s * (tA ξ * ‖u ξ‖ ^ 2)) ≤ F ξ := fun ξ => by
    have h1 := (damp_form (D ξ) D₀ a l0 hl (u := u ξ) (by rw [hu, hb])).1
    have h2 : ⟪BatchVar.Zh ξ h id (u ξ), u ξ⟫ ≤ s * (tA ξ * ‖u ξ‖ ^ 2) := by
      rw [Ar_smul, real_inner_smul_left, ← hm, ← hs]; exact mul_le_mul_of_nonneg_left (Ar_form ξ _) s0
    rw [← hb, Za] at h1
    simp only [hF]; linarith
  have up : ∀ ξ, F ξ ≤ ⟪u ξ, b⟫ + (1 / 2 + l / 16) * ‖u ξ‖ ^ 2 := fun ξ => by
    have h1 := (damp_form (D ξ) D₀ a l0 hl (u := u ξ) (by rw [hu, hb])).2
    rw [← hb, Za] at h1
    simp only [hF]; exact h1
  have L := (E1.add (E2.mul (1 / 2))).sub (E3.mul (3 / 16))
  have U := E1.add (E2.mul (1 / 2 + l / 16))
  have cF : Continuous F := by
    have cPa : Continuous fun ξ => Ph ξ a := (damp_cont D).clm_apply continuous_const
    rw [hF]
    exact (((C.continuous.comp cPa).const_smul _).sub ((Zh_cont h).clm_apply cPa)).inner cPa
  have iF : Integrable F (Measure.pi fun _ : J => κ) := by
    refine (L.1.abs.add U.1.abs).mono' cF.aestronglyMeasurable (.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs]
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 := lo ξ
      have h2 := neg_abs_le (⟪u ξ, b⟫ + 1 / 2 * ‖u ξ‖ ^ 2 - 3 / 16 * (s * (tA ξ * ‖u ξ‖ ^ 2)))
      have h3 := abs_nonneg (⟪u ξ, b⟫ + (1 / 2 + l / 16) * ‖u ξ‖ ^ 2)
      simp only [Pi.add_apply]; linarith
    · have h1 := up ξ
      have h2 := le_abs_self (⟪u ξ, b⟫ + (1 / 2 + l / 16) * ‖u ξ‖ ^ 2)
      have h3 := abs_nonneg (⟪u ξ, b⟫ + 1 / 2 * ‖u ξ‖ ^ 2 - 3 / 16 * (s * (tA ξ * ‖u ξ‖ ^ 2)))
      simp only [Pi.add_apply]; linarith
  have exF : ex = ∫ ξ, F ξ ∂(Measure.pi fun _ : J => κ) := by rw [hex, excess_exact G D a, hF]; ring
  have b1 := integral_mono L.1 iF lo
  have b2 := integral_mono iF U.1 up
  rw [L.2, ← exF] at b1
  rw [U.2, ← exF] at b2
  obtain ⟨g1, g2⟩ := lead_damp D₀ mp Zq z0 a
  rw [← hb] at g1 g2
  have la : 0 ≤ lead Z m a := by
    unfold lead; exact div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg z0 (Zp a))) (by linarith)
  constructor
  · have k1 : (1 + 6 / m) * tr Z * V ≤ (1 + 6 / m) * tr Z * (2 * lead Z m a) := by
      refine mul_le_mul_of_nonneg_left (by rw [hV]; linarith) (mul_nonneg ?_ z0)
      positivity
    have k2 : (1 - (7 / 8 + 9 / (4 * m)) * tr Z) * lead Z m a =
        (1 - tr Z / 2) * lead Z m a - 3 / 16 * ((1 + 6 / m) * tr Z * (2 * lead Z m a)) := by field_simp; ring
    rw [k2]
    rw [hV] at b1
    linarith
  · have k3 : (1 + l / 8) * lead Z m b ≤ (1 + l / 8) * lead Z m a := mul_le_mul_of_nonneg_left g2 (by linarith)
    rw [hV] at b2
    linarith

/-- The hypotheses of `price` hold for every covariance and every batch size `B ≥ 2`. -/
theorem price_inst (hC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (pC : ∀ x, 0 ≤ ⟪C x, x⟫) (hB : 2 ≤ Fintype.card J) (h : ℝ) :
    ∃ (κ : Measure E) (S : E →L[ℝ] E) (Ph : (J → E) → E →L[ℝ] E), Gs κ C S ∧ ∀ ξ, Damp (BatchVar.Zh ξ h id) (Ph ξ) := by
  obtain ⟨S, h1, h2⟩ := GaussOp.exists_sqrt C hC pC
  obtain ⟨Ph, hP⟩ := damp_exists (E := E) hB h
  have g := GaussOp.isN_std.affine S S h1 (0 : E)
  simp only [add_zero, map_zero] at g
  refine ⟨_, S, Ph, ⟨g.congr rfl fun t => ?_, h1, h2⟩, hP⟩
  rw [← h2, h1, real_inner_self_eq_norm_sq]

end price

section finite

open BatchVar (Ex Cv)

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] {w : ι → ℝ} {ξ : ι → E}

/-- The errors `ξ x`, drawn with the probabilities `w x`, have the fourth moments of a Gaussian vector with the same covariance.
The mean of `‖ξ‖² ξ ξᵀ` is the only fourth moment that enters. -/
def Fourth (w : ι → ℝ) (ξ : ι → E) : Prop :=
  ∀ e, ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) = tr (Cv w ξ) * ⟪Cv w ξ e, e⟫ + 2 * ‖Cv w ξ e‖ ^ 2

theorem tr_Cv : tr (Cv w ξ) = BatchVar.tr w ξ := by
  rw [tr_form, BatchVar.tr]
  simp only [BatchVar.Cv_form]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [← mul_sum, norm_expand]

theorem Cv_sym (x y : E) : ⟪Cv w ξ x, y⟫ = ⟪x, Cv w ξ y⟫ := by
  rw [BatchVar.Cv_apply, BatchVar.Cv_apply, sum_inner, inner_sum]
  exact sum_congr rfl fun i _ => by
    simp only [real_inner_smul_left, real_inner_smul_right]; rw [real_inner_comm x]; ring

theorem Cv_pos (w0 : ∀ i, 0 ≤ w i) (x : E) : 0 ≤ ⟪Cv w ξ x, x⟫ := by
  rw [BatchVar.Cv_form]; exact sum_nonneg fun i _ => mul_nonneg (w0 i) (sq_nonneg _)

/-- A symmetric positive operator is bounded by its largest eigenvalue. -/
theorem sq_le_max {T : E →L[ℝ] E} (hs : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) (hp : ∀ x, 0 ≤ ⟪T x, x⟫) {l : ℝ} (hl : ∀ x, ⟪T x,
    x⟫ ≤ l * ‖x‖ ^ 2)
    (x : E) : ‖T x‖ ^ 2 ≤ l * ⟪T x, x⟫ := by
  obtain ⟨S, h1, h2⟩ := GaussOp.exists_sqrt T hs hp
  have e : ∀ y, ⟪T y, y⟫ = ‖S y‖ ^ 2 := fun y => by rw [← h2, h1, real_inner_self_eq_norm_sq]
  have h := hl (S x)
  rw [e, h2] at h
  rwa [e]

/-- **The spread of the batch covariance for scores with Gaussian fourth moments**, in the setting of `NoiseLimit.noise_limit`. -/
theorem spread_gauss (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (H : Fourth w ξ) (hB : 2 ≤
    Fintype.card J) (h : ℝ) {Z : E →L[ℝ] E}
    (hZ : Z = (h ^ 2 / Fintype.card J : ℝ) • Cv w ξ) (e : E) :
    Ex w (fun β : J → ι => ‖BatchVar.Zh ξ h β e - Z e‖ ^ 2) = (‖Z e‖ ^ 2 + tr Z * ⟪Z e, e⟫) / (Fintype.card J - 1) := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hB
  have n1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by linarith
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  have a : ∀ x, Z x = (h ^ 2 / Fintype.card J : ℝ) • Cv w ξ x := fun x => by rw [hZ]; rfl
  have s := BatchVar.spread w1 hξ hB h e
  simp only [a]
  rw [s, H e, ← tr_Cv, hZ, OneDatum.tr_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left]
  field_simp
  ring

/-- **The constant `ζ` for scores with Gaussian fourth moments**: `ζ = (λ_max(Z) + tr Z) / (B - 1)`. -/
theorem zeta_gauss (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (H : Fourth w ξ) (hB : 2 ≤
    Fintype.card J) (h : ℝ)
    {Z : E →L[ℝ] E} (hZ : Z = (h ^ 2 / Fintype.card J : ℝ) • Cv w ξ) {l : ℝ} (hl : ∀ x, ⟪Z x, x⟫ ≤ l * ‖x‖ ^ 2) (e : E) :
    Ex w (fun β : J → ι => ‖BatchVar.Zh ξ h β e - Z e‖ ^ 2) ≤ (l + tr Z) / (Fintype.card J - 1) * ⟪Z e, e⟫ := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hB
  have a : ∀ x, Z x = (h ^ 2 / Fintype.card J : ℝ) • Cv w ξ x := fun x => by rw [hZ]; rfl
  have c0 : 0 ≤ h ^ 2 / (Fintype.card J : ℝ) := by positivity
  have q := sq_le_max (T := Z) (fun x y => by rw [a, a, real_inner_smul_left, real_inner_smul_right, Cv_sym])
    (fun x => by rw [a, real_inner_smul_left]; exact mul_nonneg c0 (Cv_pos w0 x)) hl e
  rw [spread_gauss w1 hξ H hB h hZ, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- **The constant `κ` for scores with Gaussian fourth moments**: `κ = 1 + 2 λ_max(Σ₁) / tr Σ₁`. -/
theorem kappa_gauss (w0 : ∀ i, 0 ≤ w i) (H : Fourth w ξ) {l : ℝ} (hl : ∀ x, ⟪Cv w ξ x, x⟫ ≤
    l * ‖x‖ ^ 2) (ht : 0 < tr (Cv w ξ)) (e : E) :
    ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ (1 + 2 * l / tr (Cv w ξ)) * tr (Cv w ξ) * ⟪Cv w ξ e, e⟫ := by
  have q := sq_le_max (T := Cv w ξ) Cv_sym (Cv_pos w0) hl e
  rw [H e]
  have : (1 + 2 * l / tr (Cv w ξ)) * tr (Cv w ξ) = tr (Cv w ξ) + 2 * l := by field_simp
  rw [this]; linarith

/-- No smaller `κ` is possible when `l` is an eigenvalue. -/
theorem kappa_sharp (H : Fourth w ξ) {l κ : ℝ} {e : E} (he : e ≠ 0) (hl : 0 < l) (ev : Cv w ξ e = l • e) (ht : 0 < tr (Cv w ξ))
    (hk : ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr (Cv w ξ) * ⟪Cv w ξ e, e⟫) : 1 + 2 * l / tr (Cv w ξ) ≤ κ := by
  have hn : 0 < ‖e‖ ^ 2 := by positivity
  rw [H e, ev, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_self_eq_norm_sq] at hk
  have h1 : (tr (Cv w ξ) + 2 * l) * (l * ‖e‖ ^ 2) ≤ (κ * tr (Cv w ξ)) * (l * ‖e‖ ^ 2) := by linarith
  have h2 := le_of_mul_le_mul_right h1 (by positivity)
  refine le_of_mul_le_mul_right ?_ ht
  calc _ = tr (Cv w ξ) + 2 * l := by field_simp
    _ ≤ _ := h2

/-- The Gaussian case of the constant `κ`, for errors with a Gaussian law. -/
theorem kappa_law {κ : Measure E} {C S : E →L[ℝ] E} (G : Gs κ C S) {l : ℝ} (hl : ∀ x, ⟪C x, x⟫ ≤
    l * ‖x‖ ^ 2) (ht : 0 < tr C) (e : E) :
    ∫ ξ, ‖ξ‖ ^ 2 * ⟪ξ, e⟫ ^ 2 ∂κ ≤ (1 + 2 * l / tr C) * tr C * ⟪C e, e⟫ := by
  have q := sq_le_max (T := C) G.symC G.pos hl e
  rw [(G.norm_four e).2]
  have : (1 + 2 * l / tr C) * tr C = tr C + 2 * l := by field_simp
  rw [this]; linarith

/-- A finite set of errors with the fourth moments of a Gaussian: the values `-√3, 0, √3` with probabilities `1/6, 2/3, 1/6`. -/
theorem fourth_inst : ∃ (w : Fin 3 → ℝ) (ξ : Fin 3 → ℝ), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ x, w x • ξ x = 0 ∧
    Fourth w ξ ∧ tr (Cv w ξ) = 1 := by
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  refine ⟨![1 / 6, 2 / 3, 1 / 6], ![-√3, 0, √3], fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num,
    by simp [Fin.sum_univ_three], fun e => ?_, ?_⟩
  · have c : Cv ![1 / 6, 2 / 3, 1 / 6] ![-√3, 0, √3] e = e := by
      rw [BatchVar.Cv_apply]; simp [Fin.sum_univ_three]; linear_combination (e / 3) * h3
    have q : tr (Cv ![1 / 6, 2 / 3, 1 / 6] ![-√3, 0, √3]) = 1 := by
      rw [tr_Cv, BatchVar.tr]; simp [Fin.sum_univ_three]; norm_num
    rw [q, c]; simp [Fin.sum_univ_three]
    linear_combination (e ^ 2) * h3
  · rw [tr_Cv, BatchVar.tr]; simp [Fin.sum_univ_three]; norm_num

end finite

end RTS.MidpointOrder
