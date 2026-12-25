import RTS.Cost.CostLaw.EffectiveSampleCost
import RTS.Directional.GaussianNoise.GaussianByCovariance

/-!
# Effective dimension and control variates in linear regression (paper: `prop:deff`)

`L_j(x) = (⟪a_j, x⟫ - y_j)² / 2`, in units of the noise level of the datum, and a Gaussian prior of precision `Λ`. So
`H = Λ + Hd` with `Hd = ∑ j, a_j a_j'`. The leverage of a datum is `ℓ_j = a_j' H⁻¹ a_j`, and
`d_eff = ∑ j, ℓ_j = tr (H⁻¹ Hd) = D - tr (H⁻¹ Λ)`, which is at most `min N D`. A datum is drawn with probability `p j`. `plain`
is the covariance of the plain score of one datum, and `cv_le` bounds the covariance with a reference point. -/

open MeasureTheory Real Finset RTS.CostLaw
open scoped RealInnerProductSpace

namespace RTS.CostRegression

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- The precision of the data. -/
noncomputable def Hd (a : ι → E) : E →L[ℝ] E := ∑ j, (innerSL ℝ (a j)).smulRight (a j)

variable {a : ι → E} {Λ H J K : E →L[ℝ] E} {p : ι → ℝ}

theorem Hd_apply (e : E) : Hd a e = ∑ j, ⟪a j, e⟫ • a j := by simp [Hd, _root_.sum_apply]

theorem Hd_sym (x y : E) : ⟪Hd a x, y⟫ = ⟪x, Hd a y⟫ := by
  rw [Hd_apply, Hd_apply, sum_inner, inner_sum]
  exact sum_congr rfl fun j _ => by rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (a j) x]; ring

theorem Hd_form (e : E) : ⟪Hd a e, e⟫ = ∑ j, ⟪a j, e⟫ ^ 2 := by
  rw [Hd_apply, sum_inner]
  exact sum_congr rfl fun j _ => by rw [real_inner_smul_left]; ring

/-- The leverage of the datum `j`. -/
noncomputable def lev (J : E →L[ℝ] E) (a : ι → E) (j : ι) : ℝ := ⟪a j, J (a j)⟫

/-- The effective dimension. -/
noncomputable def deff (J : E →L[ℝ] E) (a : ι → E) : ℝ := ∑ j, lev J a j

/-! ### Leverages -/

section leverage

variable (hH : ∀ x, H x = Λ x + Hd a x) (HJ : ∀ x, H (J x) = x) (Λ0 : ∀ x, 0 ≤ ⟪Λ x, x⟫)
include hH HJ Λ0

theorem lev_nonneg (j : ι) : 0 ≤ lev J a j := by
  have h : lev J a j = ⟪Λ (J (a j)), J (a j)⟫ + ∑ i, ⟪a i, J (a j)⟫ ^ 2 := by
    rw [← Hd_form, ← inner_add_left, ← hH, HJ, lev]
  rw [h]; exact add_nonneg (Λ0 _) (sum_nonneg fun _ _ => sq_nonneg _)

/-- `prop:deff`(i): leverages are at most one. -/
theorem lev_le_one (j : ι) : lev J a j ≤ 1 := by
  have h : lev J a j = ⟪Λ (J (a j)), J (a j)⟫ + ∑ i, ⟪a i, J (a j)⟫ ^ 2 := by
    rw [← Hd_form, ← inner_add_left, ← hH, HJ, lev]
  have h1 : lev J a j ^ 2 ≤ ∑ i, ⟪a i, J (a j)⟫ ^ 2 := single_le_sum (f := fun i => ⟪a i, J (a j)⟫ ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ j)
  have h2 := Λ0 (J (a j))
  nlinarith [lev_nonneg hH HJ Λ0 j]

/-- `prop:deff`(i): the effective dimension is at most the number of data. -/
theorem deff_le_card : deff J a ≤ Fintype.card ι := by
  calc deff J a ≤ ∑ _j : ι, (1:ℝ) := sum_le_sum fun j _ => lev_le_one hH HJ Λ0 j
    _ = _ := by simp

end leverage

section trace

variable [FiniteDimensional ℝ E]

theorem trace_data (J : E →L[ℝ] E) (a : ι → E) : LinearMap.trace ℝ E (J ∘L Hd a : E →L[ℝ] E).toLinearMap = deff J a := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b, deff]
  have : ∀ i, ⟪b i, (J ∘L Hd a : E →L[ℝ] E).toLinearMap (b i)⟫ = ∑ j, ⟪a j, b i⟫ * ⟪b i, J (a j)⟫ := fun i => by
    change ⟪b i, J (Hd a (b i))⟫ = _
    rw [Hd_apply, map_sum, inner_sum]
    exact sum_congr rfl fun j _ => by rw [map_smul, real_inner_smul_right]
  simp only [this]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => b.sum_inner_mul_inner _ _

/-- `prop:deff`(i): `d_eff = D - tr (H⁻¹ Λ)`. -/
theorem deff_eq (hH : ∀ x, H x = Λ x + Hd a x) (JH : ∀ x, J (H x) = x) :
    deff J a = Module.finrank ℝ E - LinearMap.trace ℝ E (J ∘L Λ : E →L[ℝ] E).toLinearMap := by
  have h : (J ∘L Λ : E →L[ℝ] E).toLinearMap + (J ∘L Hd a : E →L[ℝ] E).toLinearMap = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    change J (Λ x) + J (Hd a x) = x
    rw [← map_add, ← hH, JH]
  have := congrArg (LinearMap.trace ℝ E) h
  rw [map_add, trace_data, LinearMap.trace_id] at this
  linarith

/-- `prop:deff`(i): the effective dimension is at most the number of parameters. -/
theorem deff_le_dim [MeasurableSpace E] [BorelSpace E] (hH : ∀ x, H x = Λ x + Hd a x) (HJ : ∀ x, H (J x) = x)
    (JH : ∀ x, J (H x) = x) (sJ : ∀ x y, ⟪J x, y⟫ = ⟪x, J y⟫)
    (J0 : ∀ x, 0 ≤ ⟪J x, x⟫) (Λ0 : ∀ x, 0 ≤ ⟪Λ x, x⟫) : deff J a ≤ Module.finrank ℝ E := by
  rw [deff_eq hH JH]
  obtain ⟨R, sR, hR⟩ := GaussOp.exists_sqrt J sJ J0
  have e : LinearMap.trace ℝ E (J ∘L Λ : E →L[ℝ] E).toLinearMap = LinearMap.trace ℝ E (R.toLinearMap *
      (Λ.toLinearMap * R.toLinearMap)) := by
    rw [LinearMap.trace_mul_comm, mul_assoc, LinearMap.trace_mul_comm]
    congr 1
    exact LinearMap.ext fun x => (hR (Λ x)).symm
  have h : 0 ≤ LinearMap.trace ℝ E (J ∘L Λ : E →L[ℝ] E).toLinearMap := by
    rw [e, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
    refine sum_nonneg fun i _ => ?_
    change 0 ≤ ⟪_, R (Λ (R _))⟫
    rw [← sR, real_inner_comm]; exact Λ0 _
  linarith

end trace

/-! ### The score of one datum -/

/-- The error of the curvature `p_j⁻¹ a_j a_j'` of the datum `j`, drawn with probability `p j`. -/
noncomputable def Er (a : ι → E) (p : ι → ℝ) (j : ι) : E →L[ℝ] E := (p j)⁻¹ • (innerSL ℝ (a j)).smulRight (a j) - Hd a

theorem Er_apply (j : ι) (e : E) : Er a p j e = ((p j)⁻¹ * ⟪a j, e⟫) • a j - Hd a e := by
  change (p j)⁻¹ • ⟪a j, e⟫ • a j - Hd a e = _
  rw [smul_smul]

theorem Er_sym (j : ι) (x y : E) : ⟪Er a p j x, y⟫ = ⟪x, Er a p j y⟫ := by
  rw [Er_apply, Er_apply, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, Hd_sym,
      real_inner_comm (a j) x]; ring

theorem Er_mean (p0 : ∀ j, 0 < p j) (p1 : ∑ j, p j = 1) (e : E) : ∑ j, p j • Er a p j e = 0 := by
  have : ∀ j, p j • Er a p j e = ⟪a j, e⟫ • a j - p j • Hd a e := fun j => by
    rw [Er_apply, smul_sub, smul_smul]
    congr 2
    field_simp [(p0 j).ne']
  simp only [this]
  rw [sum_sub_distrib, ← sum_smul, p1, one_smul, ← Hd_apply, sub_self]

/-- The score error of the datum `j` at the center. `t i` is the change of the prediction `⟪a_i, x⟫` from the reference point of
the datum `i` to the center. -/
noncomputable def off (a : ι → E) (p t : ι → ℝ) (j : ι) : E := ((p j)⁻¹ * t j) • a j - ∑ i, t i • a i

theorem off_mean (p0 : ∀ j, 0 < p j) (p1 : ∑ j, p j = 1) (t : ι → ℝ) : ∑ j, p j • off a p t j = 0 := by
  have : ∀ j, p j • off a p t j = t j • a j - p j • ∑ i, t i • a i := fun j => by
    rw [off, smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ (p0 j).ne', one_mul]
  rw [sum_congr rfl fun j _ => this j, sum_sub_distrib, ← sum_smul, p1, one_smul, sub_self]

/-- The second moment of the coordinate `e` of the score error of one datum with a reference point for every datum. The position
has the covariance `K`. -/
noncomputable def cvForm (a : ι → E) (p : ι → ℝ) (K : E →L[ℝ] E) (t : ι → ℝ) (e : E) : ℝ :=
  ∑ j, p j * (⟪K (Er a p j e), Er a p j e⟫ + ⟪off a p t j, e⟫ ^ 2)

/-- The score error of the datum `j` at `x`, with the stored scores `(⟪a_i, r_i⟫ - y_i) a_i` at the reference points `r_i`, is
`-Er j (x - m) - off j`. One common reference point is the special case of a constant `r`. -/
theorem cv_error (y : ι → ℝ) (r : ι → E) (m x : E) (j : ι) :
    -(∑ i, (⟪a i, r i⟫ - y i) • a i) - (p j)⁻¹ • ((⟪a j, x⟫ - y j) • a j - (⟪a j, r j⟫ - y j) • a j) -
        -(∑ i, (⟪a i, x⟫ - y i) • a i) =
      -Er a p j (x - m) - off a p (fun i => ⟪a i, m - r i⟫) j := by
  have h1 : ∑ i, (⟪a i, x⟫ - y i) • a i - ∑ i, (⟪a i, r i⟫ - y i) • a i = Hd a (x - m) + ∑ i, ⟪a i, m - r i⟫ • a i := by
    rw [Hd_apply, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← sub_smul, ← add_smul, inner_sub_right, inner_sub_right]; congr 1; ring
  have h2 : (p j)⁻¹ • ((⟪a j, x⟫ - y j) • a j - (⟪a j, r j⟫ - y j) • a j) =
      ((p j)⁻¹ * ⟪a j, x - m⟫) • a j + ((p j)⁻¹ * ⟪a j, m - r j⟫) • a j := by
    rw [← sub_smul, smul_smul, ← add_smul, inner_sub_right, inner_sub_right]; congr 1; ring
  rw [h2, Er_apply, off]
  have h3 : ∑ i, (⟪a i, x⟫ - y i) • a i = Hd a (x - m) + ∑ i, ⟪a i, m - r i⟫ • a i + ∑ i, (⟪a i, r i⟫ - y i) • a i := by
    rw [← h1]; abel
  rw [h3]; abel

/-- `cvForm` is the mean over the position of the second moment of the score error. -/
theorem cv_mean {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {x : Ω → E} {m : E}
    (x1 : ∀ u, Integrable (fun ω => ⟪x ω - m, u⟫) Q) (x2 : ∀ u, Integrable (fun ω => ⟪x ω - m, u⟫ ^ 2) Q)
    (hm : ∀ u, ∫ ω, ⟪x ω - m, u⟫ ∂Q = 0) (hK : ∀ u, ∫ ω, ⟪x ω - m, u⟫ ^ 2 ∂Q = ⟪K u, u⟫) (t : ι → ℝ) (e : E) :
    ∫ ω, ∑ j, p j * ⟪-Er a p j (x ω - m) - off a p t j, e⟫ ^ 2 ∂Q = cvForm a p K t e := by
  have h : ∀ j ω, p j * ⟪-Er a p j (x ω - m) - off a p t j, e⟫ ^ 2 = p j * (⟪x ω - m, Er a p j e⟫ ^ 2 + ⟪off a p t j, e⟫ ^ 2) +
      2 * p j * ⟪off a p t j, e⟫ * ⟪x ω - m, Er a p j e⟫ := fun j ω => by
    rw [inner_sub_left, inner_neg_left, Er_sym]; ring
  simp only [h]
  have i1 : ∀ j, Integrable (fun ω => p j * (⟪x ω - m, Er a p j e⟫ ^ 2 + ⟪off a p t j, e⟫ ^ 2)) Q := fun j =>
    ((x2 _).add (integrable_const _)).const_mul _
  have i2 : ∀ j, Integrable (fun ω => 2 * p j * ⟪off a p t j, e⟫ * ⟪x ω - m, Er a p j e⟫) Q := fun j => (x1 _).const_mul _
  have i3 : ∀ j, Integrable (fun ω => p j * (⟪x ω - m, Er a p j e⟫ ^ 2 + ⟪off a p t j, e⟫ ^ 2) +
      2 * p j * ⟪off a p t j, e⟫ * ⟪x ω - m, Er a p j e⟫) Q := fun j => (i1 j).add (i2 j)
  rw [integral_finsetSum _ fun j _ => i3 j, cvForm]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_add (i1 j) (i2 j), integral_const_mul, integral_const_mul, hm, integral_add (x2 _) (integrable_const _), hK]
  simp

/-- The exact value of `cvForm`. -/
theorem cv_eq (p0 : ∀ j, 0 < p j) (p1 : ∑ j, p j = 1) (sK : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫) (t : ι → ℝ) (e : E) :
    cvForm a p K t e = ∑ j, (p j)⁻¹ * ((lev K a j + t j ^ 2) * ⟪a j, e⟫ ^ 2) - ⟪K (Hd a e), Hd a e⟫ -
        (∑ i, t i * ⟪a i, e⟫) ^ 2 := by
  obtain ⟨g, hg⟩ : ∃ g, g = Hd a e := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ i, t i * ⟪a i, e⟫ := ⟨_, rfl⟩
  have o : ∀ j, ⟪off a p t j, e⟫ = (p j)⁻¹ * t j * ⟪a j, e⟫ - q := fun j => by
    rw [off, inner_sub_left, real_inner_smul_left, sum_inner, hq]
    congr 1
    exact sum_congr rfl fun i _ => real_inner_smul_left _ _ _
  have h : ∀ j, p j * (⟪K (Er a p j e), Er a p j e⟫ + ⟪off a p t j, e⟫ ^ 2) = (p j)⁻¹ * ((lev K a j + t j ^ 2) * ⟪a j, e⟫ ^ 2) -
      2 * (⟪⟪a j, e⟫ • a j, K g⟫ + q * (t j * ⟪a j, e⟫)) + p j * (⟪K g, g⟫ + q ^ 2) := fun j => by
    have pj := (p0 j).ne'
    rw [o, Er_apply, ← hg, lev]
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [sK (a j) g, sK g (a j), sK (a j) (a j), ← sK g (a j), real_inner_comm (a j) (K g)]
    field_simp
    ring
  rw [cvForm, sum_congr rfl fun j _ => h j, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_add_distrib, ← sum_mul, p1,
      ← mul_sum, ← hq,
    ← sum_inner, ← Hd_apply, ← hg, ← sK g g]
  ring

/-- `prop:deff`(ii): with reference points the score error of one datum has at most `c` times the precision of the data, if the
probabilities `p j` are at least `1 / c` times the leverage plus the squared change of the prediction at the reference point. -/
theorem cv_le (p0 : ∀ j, 0 < p j) (p1 : ∑ j, p j = 1) (sK : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫) (K0 : ∀ x, 0 ≤ ⟪K x, x⟫) {t : ι → ℝ}
    {c : ℝ}
    (hc : ∀ j, lev K a j + t j ^ 2 ≤ c * p j) (e : E) : cvForm a p K t e ≤ c * ⟪Hd a e, e⟫ := by
  rw [cv_eq p0 p1 sK, Hd_form, mul_sum]
  have : ∑ j, (p j)⁻¹ * ((lev K a j + t j ^ 2) * ⟪a j, e⟫ ^ 2) ≤ ∑ j, c * ⟪a j, e⟫ ^ 2 := sum_le_sum fun j _ => by
    calc _ ≤ (p j)⁻¹ * (c * p j * ⟪a j, e⟫ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)) (inv_nonneg.mpr (p0 j).le)
      _ = _ := by have := (p0 j).ne'; field_simp
  linarith [K0 (Hd a e), sq_nonneg (∑ i, t i * ⟪a i, e⟫)]

/-! ### Choices of the probabilities -/

/-- `prop:deff`(iii): with `p j` proportional to `ℓ_j + t_j²`, for the leverages `ℓ_j` of `K`, the factor is
`∑ j, (ℓ_j + t_j²)`. -/
theorem choose_sum {u : ι → ℝ} (u0 : ∀ j, 0 < u j) [Nonempty ι] :
    (∀ j, 0 < u j / ∑ i, u i) ∧ ∑ j, u j / ∑ i, u i = 1 ∧ ∀ j, u j ≤ (∑ i, u i) * (u j / ∑ i, u i) := by
  have s0 : 0 < ∑ i, u i := sum_pos (fun j _ => u0 j) univ_nonempty
  refine ⟨fun j => div_pos (u0 j) s0, by rw [← sum_div, div_self s0.ne'], fun j => le_of_eq ?_⟩
  field_simp

/-- Leverages with respect to `K ≤ κ J`. -/
theorem lev_mono {κ : ℝ} (hK : ∀ x, ⟪K x, x⟫ ≤ κ * ⟪J x, x⟫) (j : ι) : lev K a j ≤ κ * lev J a j := by
  unfold lev; rw [real_inner_comm, real_inner_comm (J (a j))]; exact hK _

/-- `prop:deff`(iii): with `p j = ℓ_j / d_eff` the factor is `(κ + τ) d_eff`, if `K ≤ κ H⁻¹` and `t_j² ≤ τ ℓ_j`. -/
theorem choose_lev [Nonempty ι] (l0 : ∀ j, 0 < lev J a j) {κ τ : ℝ} (hK : ∀ x, ⟪K x, x⟫ ≤ κ * ⟪J x, x⟫) {t : ι → ℝ}
    (ht : ∀ j, t j ^ 2 ≤ τ * lev J a j) (j : ι) : lev K a j + t j ^ 2 ≤ ((κ + τ) * deff J a) * (lev J a j / deff J a) := by
  have s0 : 0 < deff J a := sum_pos (fun j _ => l0 j) univ_nonempty
  have : ((κ + τ) * deff J a) * (lev J a j / deff J a) = (κ + τ) * lev J a j := by field_simp
  rw [this, add_mul]; exact add_le_add (lev_mono hK j) (ht j)

/-- `prop:deff`(iii): with uniform draws the factor is `N` times the largest `ℓ_j + t_j²`. -/
theorem choose_uniform {κ M : ℝ} (hK : ∀ x, ⟪K x, x⟫ ≤ κ * ⟪J x, x⟫) {t : ι → ℝ} (hM : ∀ j, κ * lev J a j + t j ^ 2 ≤ M)
    (hN : 0 < Fintype.card ι) (j : ι) : lev K a j + t j ^ 2 ≤ (Fintype.card ι * M) * (Fintype.card ι : ℝ)⁻¹ := by
  have N0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (Fintype.card ι * M) * (Fintype.card ι : ℝ)⁻¹ = M := by field_simp
  rw [this]; linarith [lev_mono (a := a) hK j, hM j]

/-- The squared change of a prediction is at most the leverage times the squared distance in the metric of `H`. -/
theorem shift_le (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (H0 : ∀ x, 0 ≤ ⟪H x, x⟫) (HJ : ∀ x, H (J x) = x) (δ : E) (j : ι) :
    ⟪a j, δ⟫ ^ 2 ≤ ⟪H δ, δ⟫ * lev J a j := by
  have q : ∀ s : ℝ, 0 ≤ lev J a j * (s * s) + (2 * ⟪a j, δ⟫) * s + ⟪H δ, δ⟫ := fun s => by
    have := H0 (s • J (a j) + δ)
    have e : ⟪H (s • J (a j) + δ), s • J (a j) + δ⟫ = lev J a j * (s * s) + (2 * ⟪a j, δ⟫) * s + ⟪H δ, δ⟫ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [sH δ (J (a j)), HJ, real_inner_comm (a j) δ, lev]; ring
    rwa [e] at this
  have d := discrim_le_zero q
  rw [discrim] at d; nlinarith

/-- `prop:deff`(iv): the reference points are drawn from the target, so that `t_j` has the second moment `ℓ_j`. With
`p j = ℓ_j / d_eff` the mean of the second moment of the score error is at most `(κ + 1) d_eff` times the precision of the data.
-/
theorem draw {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] [Nonempty ι] {t : Ω → ι → ℝ}
    (l0 : ∀ j, 0 < lev J a j) (sK : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫) (K0 : ∀ x, 0 ≤ ⟪K x, x⟫) {κ : ℝ}
        (hK : ∀ x, ⟪K x, x⟫ ≤ κ * ⟪J x, x⟫)
    (t2 : ∀ i j, Integrable (fun ω => t ω i * t ω j) Q) (ht : ∀ j, ∫ ω, t ω j ^ 2 ∂Q = lev J a j) (e : E) :
    ∫ ω, cvForm a (fun j => lev J a j / deff J a) K (t ω) e ∂Q ≤ ((κ + 1) * deff J a) * ⟪Hd a e, e⟫ := by
  obtain ⟨p, hp⟩ : ∃ p : ι → ℝ, p = fun j => lev J a j / deff J a := ⟨_, rfl⟩
  obtain ⟨p0, p1, -⟩ := choose_sum l0
  change ∀ j, 0 < lev J a j / deff J a at p0
  change ∑ j, lev J a j / deff J a = 1 at p1
  have p0' : ∀ j, 0 < p j := fun j => by rw [hp]; exact p0 j
  have p1' : ∑ j, p j = 1 := by rw [hp]; exact p1
  rw [← hp]
  have t2' : ∀ j, Integrable (fun ω => t ω j ^ 2) Q := fun j => by simpa only [sq] using t2 j j
  have i1 : ∀ j, Integrable (fun ω => (p j)⁻¹ * ((lev K a j + t ω j ^ 2) * ⟪a j, e⟫ ^ 2)) Q := fun j =>
    (((integrable_const _).add (t2' j)).mul_const _).const_mul _
  have i2 : Integrable (fun ω => (∑ i, t ω i * ⟪a i, e⟫) ^ 2) Q := by
    have : ∀ ω, (∑ i, t ω i * ⟪a i, e⟫) ^ 2 = ∑ i, ∑ j, ⟪a i, e⟫ * ⟪a j, e⟫ * (t ω i * t ω j) := fun ω => by
      rw [sq, sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [this]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (t2 i j).const_mul _
  have i3 : Integrable (fun ω => ∑ j, (p j)⁻¹ * ((lev K a j + t ω j ^ 2) * ⟪a j, e⟫ ^ 2)) Q := integrable_finsetSum _ fun j _ =>
      i1 j
  have i4 : Integrable (fun ω => ∑ j, (p j)⁻¹ * ((lev K a j + t ω j ^ 2) * ⟪a j, e⟫ ^ 2) - ⟪K (Hd a e), Hd a e⟫) Q :=
      i3.sub (integrable_const _)
  simp only [cv_eq (a := a) p0' p1' sK]
  rw [integral_sub i4 i2, integral_sub i3 (integrable_const _), integral_finsetSum _ fun j _ => i1 j]
  have v : ∀ j, ∫ ω, (p j)⁻¹ * ((lev K a j + t ω j ^ 2) * ⟪a j, e⟫ ^ 2) ∂Q = (p j)⁻¹ *
      ((lev K a j + lev J a j) * ⟪a j, e⟫ ^ 2) := fun j => by
    rw [integral_const_mul, integral_mul_const, integral_add (integrable_const _) (t2' j), ht]; simp
  have w : ∑ j, (p j)⁻¹ * ((lev K a j + lev J a j) * ⟪a j, e⟫ ^ 2) ≤ ∑ j, ((κ + 1) * deff J a) * ⟪a j, e⟫ ^ 2 :=
      sum_le_sum fun j _ => by
    have hl := choose_lev (τ := 1) (t := fun j => √(lev J a j)) l0 hK (fun j => by rw [sq_sqrt (l0 j).le, one_mul]) j
    rw [sq_sqrt (l0 j).le] at hl
    have hl' : lev K a j + lev J a j ≤ ((κ + 1) * deff J a) * p j := by rw [hp]; exact hl
    calc _ ≤ (p j)⁻¹ * (((κ + 1) * deff J a) * p j * ⟪a j, e⟫ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl' (sq_nonneg _)) (inv_nonneg.mpr (p0' j).le)
      _ = _ := by have := (p0' j).ne'; field_simp
  have z : 0 ≤ ∫ ω, (∑ i, t ω i * ⟪a i, e⟫) ^ 2 ∂Q := integral_nonneg fun ω => sq_nonneg _
  rw [sum_congr rfl fun j _ => v j, Hd_form, mul_sum]
  have : ∫ _ω : Ω, ⟪K (Hd a e), Hd a e⟫ ∂Q = ⟪K (Hd a e), Hd a e⟫ := by simp
  rw [this]
  linarith [K0 (Hd a e)]

/-- `prop:deff`(v): the plain score of one datum, in a model that fits. The residuals `⟪a_j, x⟫ - y_j` of a posterior draw `x`
are then uncorrelated with mean zero and variance one, and uniform draws have the mean covariance `(N - 1) Hd`. -/
theorem plain {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {r : ι → Ω → ℝ} [DecidableEq ι]
    (r2 : ∀ i j, Integrable (fun ω => r i ω * r j ω) Q) (hr : ∀ i j, ∫ ω, r i ω * r j ω ∂Q = if i = j then 1 else 0)
    (hN : 0 < Fintype.card ι) (e : E) :
    ∫ ω, ∑ j : ι, (Fintype.card ι : ℝ)⁻¹ * ⟪∑ i, r i ω • a i - (Fintype.card ι : ℝ) • r j ω • a j, e⟫ ^ 2 ∂Q =
      (Fintype.card ι - 1) * ⟪Hd a e, e⟫ := by
  have N0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨N, hn⟩ : ∃ N : ℝ, N = Fintype.card ι := ⟨_, rfl⟩
  rw [← hn] at N0 ⊢
  have h : ∀ ω, ∑ j : ι, N⁻¹ * ⟪∑ i, r i ω • a i - N • r j ω • a j, e⟫ ^ 2 =
      N * ∑ j, ⟪a j, e⟫ ^ 2 * (r j ω * r j ω) - ∑ i, ∑ j, ⟪a i, e⟫ * ⟪a j, e⟫ * (r i ω * r j ω) := fun ω => by
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, r i ω * ⟪a i, e⟫ := ⟨_, rfl⟩
    have h1 : ∀ j, ⟪∑ i, r i ω • a i - N • r j ω • a j, e⟫ = S - N * (r j ω * ⟪a j, e⟫) := fun j => by
      rw [inner_sub_left, sum_inner, real_inner_smul_left, real_inner_smul_left, hS]
      simp only [real_inner_smul_left]
    have h2 : ∑ i, ∑ j, ⟪a i, e⟫ * ⟪a j, e⟫ * (r i ω * r j ω) = S ^ 2 := by
      rw [sq, hS, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have h3 : ∀ j, N⁻¹ * (S - N * (r j ω * ⟪a j, e⟫)) ^ 2 = N⁻¹ * S ^ 2 - 2 * S * (r j ω * ⟪a j, e⟫) + N *
        (⟪a j, e⟫ ^ 2 * (r j ω * r j ω)) :=
      fun j => by field_simp; ring
    simp only [h1, h3, h2, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← hS]
    rw [sum_const, card_univ, nsmul_eq_mul, ← hn]
    field_simp; ring
  simp only [h]
  have i1 : ∀ j, Integrable (fun ω => ⟪a j, e⟫ ^ 2 * (r j ω * r j ω)) Q := fun j => (r2 j j).const_mul _
  have i2 : ∀ i j, Integrable (fun ω => ⟪a i, e⟫ * ⟪a j, e⟫ * (r i ω * r j ω)) Q := fun i j => (r2 i j).const_mul _
  rw [integral_sub ((integrable_finsetSum _ fun j _ => i1 j).const_mul _) (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => i2 i j),
    integral_const_mul, integral_finsetSum _ fun j _ => i1 j, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        i2 i j]
  simp only [integral_finsetSum _ fun j _ => i2 _ j, integral_const_mul, hr, if_true, mul_one, mul_ite, mul_zero, sum_ite_eq,
      mem_univ]
  rw [Hd_form, sub_mul, one_mul]
  congr 1
  exact sum_congr rfl fun j _ => (sq _).symm

end RTS.CostRegression
