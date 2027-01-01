import RTS.Directional.OtherKicks.PublishedKicks
import RTS.Directional.OtherKicks.SpreadAnyErrors

/-!
# The second moments of the velocity after three kicks, for errors with any law (online appendix: `prop:s-other-kicks`)

The errors of the `n = |J| ≥ 2` data of a batch are independent with a common law `ν` that has mean zero and the covariance matrix `C`
(`Errors ν C`, with finite fourth moments). The velocity `v` is standard normal and independent of them. `Ẑ` is the single estimate, `W = h n̄`
is the noise of the kick, and `Z = (h² / n) C` is the mean of `Ẑ` and the covariance of `W`. Three quadratic forms of a vector `a` enter:

* `‖Z a‖²`;
* `pairPart`, the form of `(Z² + (tr Z) Z) / (n - 1)`;
* `fourthPart`, the form of `(h⁴ / n³) (E[|ε|² ε εᵀ] - (tr C) C - 2 C²)`, which is zero for normal errors (`fourthPart_normal`).

The estimate has `E |Ẑ a|² = ‖Z a‖² + pairPart + fourthPart` (`estimate_square`), and `E (W · a)(W · Ẑ a) = ‖Z a‖² + fourthPart`
(`estimate_noise`), because `W` and `Ẑ` are computed from the same errors. The second moments of the velocity after the kick are

* `simple_kick`: `I + Z²/4 + (pairPart + fourthPart)/4` for `v⁺ = (I - Ẑ/2) v + W`, exactly;
* `mccadl_kick`: `I - Z²/2 + (pairPart - fourthPart)/2 + O(h⁶)` for `v⁺ = exp (-Ẑ/2) (v + W)`;
* `nogin_kick`: `I + pairPart/2 + O(h⁶)` for `v⁺ = (2 P - I) v + P W` with `P = (I + Ẑ/4)⁻¹`.

The two expansions need finite sixth moments.
-/

open MeasureTheory Measure ProbabilityTheory Finset
open scoped RealInnerProductSpace

namespace RTS.KicksAny

open OtherKicks SpreadAnyErrors
open MidpointOrder (Gs)
open ConstFrictionMoments (HI)
open OneDatum (tr)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : Type*} [Fintype J] [DecidableEq J] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} {C S : E →L[ℝ] E}

/-- The form of `(Z² + (tr Z) Z) / (n - 1)` with `Z = (h² / n) C`. -/
noncomputable def pairPart (C : E →L[ℝ] E) (n h : ℝ) (a : E) : ℝ := h ^ 4 / (n ^ 2 * (n - 1)) * (‖C a‖ ^ 2 + tr C * ⟪a, C a⟫)

/-- The form of `(h⁴ / n³) (E[|ε|² ε εᵀ] - (tr C) C - 2 C²)`. -/
noncomputable def fourthPart (ν : Measure E) (C : E →L[ℝ] E) (n h : ℝ) (a : E) : ℝ :=
  h ^ 4 / n ^ 3 * (∫ x, ‖x‖ ^ 2 * ⟪x, a⟫ ^ 2 ∂ν - tr C * ⟪a, C a⟫ - 2 * ‖C a‖ ^ 2)

theorem card_facts (hB : 2 ≤ Fintype.card J) : (Fintype.card J : ℝ) ≠ 0 ∧ (Fintype.card J : ℝ) - 1 ≠ 0 := by
  have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hB
  constructor <;> linarith

/-! ### The means of the products -/

/-- The second moment of the estimate. -/
theorem estimate_square (hν : Errors ν C) (hB : 2 ≤ Fintype.card J) (h : ℝ) (a : E) :
    HI (batch J ν) (fun ε => ‖Zhat h ε a‖ ^ 2)
      (‖(h ^ 2 / Fintype.card J : ℝ) • C a‖ ^ 2 + pairPart C (Fintype.card J) h a + fourthPart ν C (Fintype.card J) h a) := by
  obtain ⟨n0, n1⟩ := card_facts hB
  refine (hν.second_moment hB h a).congr (fun _ => rfl) ?_
  unfold pairPart fourthPart
  generalize ∫ x, ‖x‖ ^ 2 * ⟪x, a⟫ ^ 2 ∂ν = q
  field_simp
  ring

/-- The noise of the kick in terms of the two parts of the estimate. -/
theorem noise_split (hB : 2 ≤ Fintype.card J) (h : ℝ) (ε : J → E) (a c : E) : (h ^ 2 * ⟪mean ε, a⟫) • mean ε - (h ^ 2 / Fintype.card J : ℝ) • c =
    (h ^ 2 / Fintype.card J ^ 2 : ℝ) • ∑ j, Y c a (ε j) + (h ^ 2 / Fintype.card J ^ 2 : ℝ) • W a ε := by
  obtain ⟨n0, -⟩ := card_facts hB
  have e : ∑ i, ∑ j, ⟪ε j, a⟫ • ε i = ∑ j, Y c a (ε j) + W a ε + (Fintype.card J : ℝ) • c := by
    have s : ∀ i, ∑ j, ⟪ε j, a⟫ • ε i = ∑ j, (if i = j then 0 else ⟪ε j, a⟫ • ε i) + ⟪ε i, a⟫ • ε i := fun i => by
      have k : ∀ j, ⟪ε j, a⟫ • ε i = (if i = j then 0 else ⟪ε j, a⟫ • ε i) + if i = j then ⟪ε j, a⟫ • ε i else 0 := fun j => by
        split_ifs <;> simp
      rw [sum_congr rfl fun j _ => k j, sum_add_distrib, sum_ite_eq, if_pos (mem_univ i)]
    simp only [s, sum_add_distrib, W, Y, sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
    abel
  have m : (h ^ 2 * ⟪mean ε, a⟫) • mean ε = (h ^ 2 / Fintype.card J ^ 2 : ℝ) • ∑ i, ∑ j, ⟪ε j, a⟫ • ε i := by
    have k : ∑ i, ∑ j, ⟪ε j, a⟫ • ε i = (∑ j, ⟪ε j, a⟫) • ∑ i, ε i := by
      rw [smul_sum]; exact sum_congr rfl fun i _ => (sum_smul).symm
    rw [k, mean, real_inner_smul_left, sum_inner, smul_smul, smul_smul]
    congr 1; field_simp
  rw [m, e, smul_add, smul_add, smul_smul, show (h ^ 2 / Fintype.card J ^ 2 : ℝ) * Fintype.card J = h ^ 2 / Fintype.card J by field_simp]
  abel

theorem const_mean [IsProbabilityMeasure ν] (x : ℝ) : HI (batch J ν) (fun _ => x) x := ⟨integrable_const _, by simp⟩

/-- The two parts of the estimate have mean zero. -/
theorem parts_zero (hν : Errors ν C) (a z : E) : HI (batch J ν) (fun ε => ⟪z, ∑ j, Y (C a) a (ε j)⟫) 0 ∧ HI (batch J ν) (fun ε => ⟪z, W a ε⟫) 0 := by
  have := hν.prob
  have m0 : ∀ i j : J, HI (batch J ν) (fun ε => ⟪z, if i = j then 0 else ⟪ε j, a⟫ • ε i⟫) 0 := fun i j => by
    by_cases ij : i = j
    · exact HI.congr (f := fun _ => (0 : ℝ)) (v := 0) ⟨integrable_const _, by simp⟩ (fun ε => by simp [ij]) rfl
    · have I : Integrable (fun ε : J → E => ⟪z, ⟪ε j, a⟫ • ε i⟫) (batch J ν) := ((hν.memLp_product a i j).integrable one_le_two).const_inner z
      refine (once ⟨hν.integrable, hν.mean⟩ i I (fun ε => ⟪ε j, a⟫ • z) fun ε x => ?_).congr (fun ε => by simp [ij]) rfl
      simp only [Function.update_self, Function.update_of_ne (Ne.symm ij)]
      rw [real_inner_smul_right, real_inner_smul_left]
  have mW : HI (batch J ν) (fun ε => ⟪z, W a ε⟫) 0 :=
    (MidpointOrder.HI.sum univ fun i => MidpointOrder.HI.sum univ fun j => m0 i j).congr (fun ε => by simp only [W, inner_sum]) (by simp)
  have mY : HI (batch J ν) (fun ε => ⟪z, ∑ j, Y (C a) a (ε j)⟫) 0 := by
    refine (MidpointOrder.HI.sum univ fun j : J => single (f := fun x => ⟪z, Y (C a) a x⟫) (v := 0) ⟨(hν.Y_mean a).1.const_inner z, ?_⟩ j).congr
      (fun ε => by rw [inner_sum]) (by simp)
    rw [integral_inner (hν.Y_mean a).1, (hν.Y_mean a).2, inner_zero_right]
  exact ⟨mY, mW⟩

/-- The means of the estimate and of the square of the noise. -/
theorem first_means (hν : Errors ν C) (hB : 2 ≤ Fintype.card J) (h : ℝ) (a : E) :
    HI (batch J ν) (fun ε => ⟪Zhat h ε a, a⟫) ⟪(h ^ 2 / Fintype.card J : ℝ) • C a, a⟫ ∧
    HI (batch J ν) (fun ε => (h * ⟪a, mean ε⟫) ^ 2) ⟪(h ^ 2 / Fintype.card J : ℝ) • C a, a⟫ := by
  have := hν.prob
  obtain ⟨mY, mW⟩ := parts_zero (J := J) hν a a
  have c : HI (batch J ν) (fun _ => ⟪(h ^ 2 / Fintype.card J : ℝ) • C a, a⟫) ⟪(h ^ 2 / Fintype.card J : ℝ) • C a, a⟫ :=
    ⟨integrable_const _, by simp⟩
  constructor
  · refine (c.add ((mY.mul (h ^ 2 / Fintype.card J ^ 2)).add (mW.mul (-(h ^ 2 / (Fintype.card J ^ 2 * (Fintype.card J - 1))))))).congr
      (fun ε => ?_) (by ring)
    rw [← sub_add_cancel (Zhat h ε a) ((h ^ 2 / Fintype.card J : ℝ) • C a), split hB h ε a (C a), inner_add_left, inner_sub_left,
      real_inner_smul_left (∑ j, Y (C a) a (ε j)), real_inner_smul_left (W a ε), real_inner_comm a (∑ j, Y (C a) a (ε j)),
      real_inner_comm a (W a ε)]
    ring
  · refine (c.add ((mY.mul (h ^ 2 / Fintype.card J ^ 2)).add (mW.mul (h ^ 2 / Fintype.card J ^ 2)))).congr (fun ε => ?_) (by ring)
    have k := congrArg (fun x => ⟪x, a⟫) (noise_split hB h ε a (C a))
    simp only [inner_sub_left, inner_add_left] at k
    rw [real_inner_smul_left (mean ε), real_inner_smul_left (∑ j, Y (C a) a (ε j)), real_inner_smul_left (W a ε)] at k
    rw [real_inner_comm (mean ε) a, real_inner_comm (∑ j, Y (C a) a (ε j)) a, real_inner_comm (W a ε) a]
    linarith

theorem mean_square (hν : Errors ν C) : Integrable (fun ε : J → E => ‖mean ε‖ ^ 2) (batch J ν) := by
  have := hν.prob
  have l : ∀ j : J, MemLp (fun ε : J → E => ε j) 2 (batch J ν) := fun j =>
    (memLp_two_iff_integrable_sq_norm (measurable_pi_apply j).aestronglyMeasurable).mpr (batch_integrable (f := fun x : E => ‖x‖ ^ 2) hν.total.1 j)
  have k : MemLp (mean : (J → E) → E) 2 (batch J ν) := (memLp_finsetSum _ fun j _ => l j).const_smul ((Fintype.card J : ℝ)⁻¹)
  exact k.integrable_norm_pow two_ne_zero

/-- The square of the noise along a bounded continuous vector is integrable. -/
theorem noise_integrable (hν : Errors ν C) (h : ℝ) {u : (J → E) → E} (cu : Continuous u) {K : ℝ} (bu : ∀ ε, ‖u ε‖ ≤ K) :
    Integrable (fun ε => (h * ⟪u ε, mean ε⟫) ^ 2) (batch J ν) := by
  have cm : Continuous (mean : (J → E) → E) := mean_continuous
  refine ((mean_square (J := J) hν).const_mul ((h * K) ^ 2)).mono' (by fun_prop) (.of_forall fun ε => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (bu ε) (norm_nonneg _))) 2

/-- **The estimate and the noise of the kick are correlated.** -/
theorem estimate_noise (hν : Errors ν C) (hB : 2 ≤ Fintype.card J) (h : ℝ) (a : E) :
    HI (batch J ν) (fun ε => h ^ 2 * ⟪mean ε, a⟫ * ⟪mean ε, Zhat h ε a⟫)
      (‖(h ^ 2 / Fintype.card J : ℝ) • C a‖ ^ 2 + fourthPart ν C (Fintype.card J) h a) := by
  obtain ⟨n0, n1⟩ := card_facts hB
  have := hν.prob
  obtain ⟨z, hz⟩ : ∃ z, z = (h ^ 2 / Fintype.card J : ℝ) • C a := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = h ^ 2 / Fintype.card J ^ 2 := ⟨_, rfl⟩
  have one : HI (batch J ν) (fun _ => (1 : ℝ)) 1 := ⟨integrable_const _, by simp⟩
  obtain ⟨mY, mW⟩ := parts_zero (J := J) hν a z
  refine (((one.mul (‖z‖ ^ 2)).add ((mY.mul (2 * t)).add (mW.mul (t * (1 - 1 / (Fintype.card J - 1)))))).add
    (((hν.squares a).mul (t ^ 2)).add (((hν.cross a).mul (t ^ 2 * (1 - 1 / (Fintype.card J - 1)))).add
      ((hν.pairs a).mul (-(t ^ 2 / (Fintype.card J - 1))))))).congr (fun ε => ?_) ?_
  · have e1 : (h ^ 2 * ⟪mean ε, a⟫) • mean ε = z + (t • ∑ j, Y (C a) a (ε j) + t • W a ε) := by
      rw [hz, ht, ← noise_split hB h ε a (C a)]; abel
    have e2 : Zhat h ε a = z + (t • ∑ j, Y (C a) a (ε j) - (t / (Fintype.card J - 1)) • W a ε) := by
      rw [hz, ht, div_div, ← split hB h ε a (C a)]; abel
    rw [← real_inner_smul_left (mean ε), e1, e2]
    simp only [inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs]
    rw [real_inner_comm z (∑ j, Y (C a) a (ε j)), real_inner_comm z (W a ε), real_inner_comm (∑ j, Y (C a) a (ε j)) (W a ε)]
    ring
  · rw [ht, fourthPart, ← hz, real_inner_comm a (C a)]
    generalize ∫ x, ‖x‖ ^ 2 * ⟪x, a⟫ ^ 2 ∂ν = q
    field_simp
    ring

/-- For normal errors the part of the fourth moments is zero. -/
theorem fourthPart_normal (G : Gs ν C S) (h : ℝ) (a : E) : fourthPart ν C (Fintype.card J) h a = 0 := by
  have k := (G.norm_four a).2
  rw [fourthPart]
  rw [show ∫ x, ‖x‖ ^ 2 * ⟪x, a⟫ ^ 2 ∂ν = tr C * ⟪a, C a⟫ + 2 * ‖C a‖ ^ 2 from ?_]
  · ring
  · rw [real_inner_comm (C a) a]; exact k

/-! ### The second moments of the velocity -/

/-- **The second moments of the velocity after a kick** `v⁺ = M v + h N n̄`, where the symmetric matrices `M` and `N` depend on the errors of the
batch and the velocity is standard normal and independent of them. -/
theorem kick_any [IsProbabilityMeasure ν] (h : ℝ) {M N : (J → E) → E →L[ℝ] E} (a : E) (cM : Continuous fun ε => M ε a)
    (cN : Continuous fun ε => N ε a) (sM : ∀ ε x y, ⟪M ε x, y⟫ = ⟪x, M ε y⟫) (sN : ∀ ε x y, ⟪N ε x, y⟫ = ⟪x, N ε y⟫)
    (iM : Integrable (fun ε => ‖M ε a‖ ^ 2) (batch J ν)) (iN : Integrable (fun ε => (h * ⟪N ε a, mean ε⟫) ^ 2) (batch J ν)) :
    ∫ p, ⟪a, M p.1 p.2 + h • N p.1 (mean p.1)⟫ ^ 2 ∂(batch J ν).prod (stdGaussian E) =
      ∫ ε, (‖M ε a‖ ^ 2 + (h * ⟪N ε a, mean ε⟫) ^ 2) ∂batch J ν := by
  have ma : Continuous (mean : (J → E) → E) := mean_continuous
  have g2 : ∀ u : E, HI (stdGaussian E) (fun ζ => ⟪u, ζ⟫ ^ 2) (‖u‖ ^ 2) := fun u =>
    (MidpointOrder.std_pow u 2).congr (fun ζ => by rw [real_inner_comm]) (by simp [ConstFrictionMoments.mom])
  have g1 : ∀ u : E, HI (stdGaussian E) (fun ζ => ⟪u, ζ⟫) 0 := fun u =>
    (MidpointOrder.std_pow u 1).congr (g := fun ζ => ⟪u, ζ⟫) (fun ζ => by rw [real_inner_comm, pow_one]) (by simp [ConstFrictionMoments.mom])
  have gn : Integrable (fun ζ : E => ‖ζ‖ ^ 2) (stdGaussian E) := (IsGaussian.memLp_id (stdGaussian E) 2 (by norm_num)).integrable_norm_pow two_ne_zero
  let f₁ : (J → E) × E → ℝ := fun p => ⟪M p.1 a, p.2⟫
  let f₂ : (J → E) → ℝ := fun ε => h * ⟪N ε a, mean ε⟫
  have cf₁ : Continuous f₁ := by fun_prop
  have cf₂ : Continuous f₂ := by fun_prop
  have s₁ : Integrable (fun p => f₁ p ^ 2) ((batch J ν).prod (stdGaussian E)) := by
    refine (iM.mul_prod gn).mono' (cf₁.pow 2).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have l₁ : MemLp f₁ 2 ((batch J ν).prod (stdGaussian E)) := (memLp_two_iff_integrable_sq cf₁.aestronglyMeasurable).mpr s₁
  have l₂ : MemLp f₂ 2 (batch J ν) := (memLp_two_iff_integrable_sq cf₂.aestronglyMeasurable).mpr iN
  have e : ∀ p : (J → E) × E, ⟪a, M p.1 p.2 + h • N p.1 (mean p.1)⟫ ^ 2 = (f₁ p + f₂ p.1) ^ 2 := fun p => by
    rw [inner_add_right, real_inner_smul_right, ← sM, ← sN]
  simp only [e]
  have i : Integrable (fun p : (J → E) × E => (f₁ p + f₂ p.1) ^ 2) ((batch J ν).prod (stdGaussian E)) := (l₁.add (l₂.comp_fst _)).integrable_sq
  rw [integral_prod _ i]
  refine integral_congr_ae (.of_forall fun ε => ?_)
  have k := ((g2 (M ε a)).add (((g1 (M ε a)).mul (2 * f₂ ε)).add
    (⟨integrable_const (f₂ ε ^ 2), by simp⟩ : HI (stdGaussian E) (fun _ => f₂ ε ^ 2) (f₂ ε ^ 2)))).congr
    (g := fun ζ => (f₁ (ε, ζ) + f₂ ε) ^ 2) (w := ‖M ε a‖ ^ 2 + f₂ ε ^ 2) (fun ζ => by simp only [f₁]; ring) (by ring)
  exact k.2

/-- **The kick with the friction `I - Ẑ/2` on the old velocity alone**: `E[v⁺ v⁺ᵀ] = I + Z²/4 + (E Ẑ² - Z²)/4` without a remainder, for errors
with any law with mean zero and finite fourth moments. -/
theorem simple_kick (hν : Errors ν C) (hB : 2 ≤ Fintype.card J) (h : ℝ) (a : E) :
    ∫ p, ⟪a, p.2 - (1 / 2 : ℝ) • Zhat h p.1 p.2 + h • mean p.1⟫ ^ 2 ∂(batch J ν).prod (stdGaussian E) =
      ‖a‖ ^ 2 + 1 / 4 * ‖(h ^ 2 / Fintype.card J : ℝ) • C a‖ ^ 2 +
        1 / 4 * (pairPart C (Fintype.card J) h a + fourthPart ν C (Fintype.card J) h a) := by
  have := hν.prob
  have cZ := Zhat_continuous (J := J) (E := E) h
  obtain ⟨m1, m2⟩ := first_means (J := J) hν hB h a
  have m3 := estimate_square (J := J) hν hB h a
  let M : (J → E) → E →L[ℝ] E := fun ε => 1 - (1 / 2 : ℝ) • Zhat h ε
  have hM : HI (batch J ν) (fun ε => ‖M ε a‖ ^ 2) (‖a‖ ^ 2 - ⟪(h ^ 2 / Fintype.card J : ℝ) • C a, a⟫ + 1 / 4 *
      (‖(h ^ 2 / Fintype.card J : ℝ) • C a‖ ^ 2 + pairPart C (Fintype.card J) h a + fourthPart ν C (Fintype.card J) h a)) := by
    refine (((const_mean (J := J) (ν := ν) (‖a‖ ^ 2)).sub m1).add (m3.mul (1 / 4))).congr (fun ε => ?_) rfl
    symm
    change ‖a - (1 / 2 : ℝ) • Zhat h ε a‖ ^ 2 = _
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), real_inner_comm]; ring
  have k := kick_any (J := J) (ν := ν) h (M := M) (N := fun _ => 1) a ((continuous_const.sub (cZ.const_smul (1 / 2 : ℝ))).clm_apply continuous_const)
    continuous_const (fun ε x y => by
      change ⟪x - (1 / 2 : ℝ) • Zhat h ε x, y⟫ = ⟪x, y - (1 / 2 : ℝ) • Zhat h ε y⟫
      rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, (Zhat_psd h ε).sym]) (fun _ _ _ => rfl) hM.1 m2.1
  exact Eq.trans rfl (k.trans ((hM.add m2).2.trans (by ring)))

/-! ### The size of the remainders -/

/-- The products of three factors in the remainders are integrable if the errors have finite sixth moments. -/
theorem sixth (hB : 2 ≤ Fintype.card J) [IsProbabilityMeasure ν] (h6 : Integrable (fun x : E => ‖x‖ ^ 6) ν) :
    Integrable (fun ε : J → E => ‖Zhat 1 ε‖ ^ 3) (batch J ν) ∧ Integrable (fun ε : J → E => ‖mean ε‖ ^ 2 * ‖Zhat 1 ε‖ ^ 2) (batch J ν) := by
  obtain ⟨n0, n1⟩ := card_facts hB
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card J := ⟨_, rfl⟩
  have n2 : 2 ≤ n := by rw [hn]; exact_mod_cast hB
  let T : (J → E) → ℝ := fun ε => ∑ j, ‖ε j‖ ^ 2
  have T0 : ∀ ε, 0 ≤ T ε := fun ε => sum_nonneg fun j _ => sq_nonneg _
  have mean_le : ∀ ε, ‖mean ε‖ ^ 2 ≤ T ε := fun ε => by
    have k1 : (∑ j, ‖ε j‖) ^ 2 ≤ n * T ε := by
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset J)) (f := fun j => ‖ε j‖)
      rwa [card_univ, ← hn] at this
    have k2 : ‖mean ε‖ ≤ n⁻¹ * ∑ j, ‖ε j‖ := by
      rw [mean, norm_smul, norm_inv, ← hn, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    calc _ ≤ (n⁻¹ * ∑ j, ‖ε j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) k2 2
      _ = n⁻¹ ^ 2 * (∑ j, ‖ε j‖) ^ 2 := by ring
      _ ≤ n⁻¹ ^ 2 * (n * T ε) := by gcongr
      _ = n⁻¹ * T ε := by field_simp
      _ ≤ 1 * T ε := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by linarith)) (T0 ε)
      _ = T ε := one_mul _
  obtain ⟨K, K0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : J → E, ‖Zhat 1 ε‖ ≤ K * T ε := by
    refine ⟨‖(1 ^ 2 / (Fintype.card J * (Fintype.card J - 1)) : ℝ)‖ * (4 * n), by positivity, fun ε => ?_⟩
    have one : ∀ j, ‖(innerSL ℝ (ε j - mean ε)).smulRight (ε j - mean ε)‖ ≤ 4 * T ε := fun j => by
      rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
      have a := norm_sub_le (ε j) (mean ε)
      have b : ‖ε j‖ ^ 2 ≤ T ε := single_le_sum (f := fun j => ‖ε j‖ ^ 2) (fun j _ => sq_nonneg _) (mem_univ j)
      nlinarith [mean_le ε, norm_nonneg (ε j - mean ε), sq_nonneg (‖ε j‖ - ‖mean ε‖)]
    rw [Zhat, norm_smul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((sum_le_sum fun j _ => one j).trans (le_of_eq ?_))) (norm_nonneg _)
    rw [sum_const, card_univ, nsmul_eq_mul, ← hn]; ring
  have iT : Integrable (fun ε => T ε ^ 3) (batch J ν) := by
    refine ((integrable_finsetSum univ fun j _ => batch_integrable (f := fun x : E => ‖x‖ ^ 6) h6 j).const_mul (n ^ 2)).mono'
      (by fun_prop) (.of_forall fun ε => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (T0 ε) 3)]
    have k := pow_sum_div_card_le_sum_pow (s := (univ : Finset J)) (f := fun j => ‖ε j‖ ^ 2) (fun j _ => sq_nonneg _) 2
    rw [card_univ, ← hn, div_le_iff₀ (by positivity)] at k
    simp only [← pow_mul] at k
    norm_num at k
    linarith
  have cZ := Zhat_continuous (J := J) (E := E) 1
  have cm : Continuous (mean : (J → E) → E) := mean_continuous
  refine ⟨(iT.const_mul (K ^ 3)).mono' (cZ.norm.pow 3).aestronglyMeasurable (.of_forall fun ε => ?_),
    (iT.const_mul (K ^ 2)).mono' ((cm.norm.pow 2).mul (cZ.norm.pow 2)).aestronglyMeasurable (.of_forall fun ε => ?_)⟩
  · rw [Real.norm_of_nonneg (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hK ε) 3
  · rw [Real.norm_of_nonneg (by positivity)]
    calc _ ≤ T ε * (K * T ε) ^ 2 := by gcongr; exacts [mean_le ε, hK ε]
      _ = _ := by ring

/-! ### The two expansions -/

/-- The square of `x · w` is the form of a matrix of rank one. -/
theorem rank_one (w : E) : ∃ R : E →L[ℝ] E, (∀ x, R x = ⟪w, x⟫ • w) ∧ (∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) ∧ ‖R‖ = ‖w‖ ^ 2 := by
  refine ⟨(innerSL ℝ w).smulRight w, fun x => rfl, fun x y => ?_, by rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, sq]⟩
  change ⟪⟪w, x⟫ • w, y⟫ = ⟪x, ⟪w, y⟫ • w⟫
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm w x]; ring

/-- The scale of the products of three factors. -/
theorem scales (h : ℝ) (ε : J → E) : ‖Zhat h ε‖ ^ 3 = h ^ 6 * ‖Zhat 1 ε‖ ^ 3 ∧
    ‖h • mean ε‖ ^ 2 * ‖Zhat h ε‖ ^ 2 = h ^ 6 * (‖mean ε‖ ^ 2 * ‖Zhat 1 ε‖ ^ 2) := by
  rw [Zhat_scale h, norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg h), mul_pow, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
  constructor <;> ring

/-- **The kick of mCCAdL**, `v⁺ = exp (-Ẑ/2) (v + h n̄)`: for errors with any law with mean zero and finite sixth moments,
`E[v⁺ v⁺ᵀ] = I - Z²/2 + (pairPart - fourthPart)/2 + O(h⁶)`. The constant depends only on the law of the errors and on the batch size. -/
theorem mccadl_kick (hν : Errors ν C) (h6 : Integrable (fun x : E => ‖x‖ ^ 6) ν) (hB : 2 ≤ Fintype.card J) : ∃ c : ℝ, ∀ (h : ℝ) (a : E),
    |∫ p, ⟪a, NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h p.1) (p.2 + h • mean p.1)⟫ ^ 2 ∂(batch J ν).prod (stdGaussian E) -
      (‖a‖ ^ 2 - 1 / 2 * ‖(h ^ 2 / Fintype.card J : ℝ) • C a‖ ^ 2 +
        1 / 2 * (pairPart C (Fintype.card J) h a - fourthPart ν C (Fintype.card J) h a))| ≤ c * h ^ 6 * ‖a‖ ^ 2 := by
  have := hν.prob
  obtain ⟨i3, i4⟩ := sixth (J := J) hB h6
  refine ⟨∫ ε : J → E, (1 / 6 * ‖Zhat 1 ε‖ ^ 3 + 1 / 2 * (‖mean ε‖ ^ 2 * ‖Zhat 1 ε‖ ^ 2)) ∂batch J ν, fun h a => ?_⟩
  have cZ := Zhat_continuous (J := J) (E := E) h
  obtain ⟨m1, m2⟩ := first_means (J := J) hν hB h a
  have m3 := estimate_square (J := J) hν hB h a
  have m4 := estimate_noise (J := J) hν hB h a
  obtain ⟨U, hU⟩ : ∃ U : (J → E) → E →L[ℝ] E, U = fun ε => NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε) := ⟨_, rfl⟩
  have Ue : ∀ ε, NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε) = U ε := fun ε => by rw [hU]
  have cU : Continuous fun ε => U ε a := by
    rw [hU]; exact (exp_cont.comp (cZ.const_smul (-(1 / 2) : ℝ))).clm_apply continuous_const
  have fU : ∀ ε, IsFn (Zhat h ε) (fun l => Real.exp (-(1 / 2) * l)) (U ε) := fun ε => by rw [hU]; exact isFn_exp (Zhat h ε) _
  have bU : ∀ ε, ‖U ε a‖ ≤ ‖a‖ := fun ε =>
    norm_le (Zhat_psd h ε) (fU ε) (G := 1) (g := fun _ => 1) (fun l x _ _ => (one_smul ℝ x).symm) (fun l l0 => by
      rw [abs_of_pos (Real.exp_pos _), abs_one]; exact Real.exp_le_one_iff.mpr (by linarith)) a
  have iU : Integrable (fun ε => ‖U ε a‖ ^ 2) (batch J ν) := by
    refine Integrable.of_bound (C := ‖a‖ ^ 2) (cU.norm.pow 2).aestronglyMeasurable (.of_forall fun ε => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (bU ε) 2
  have iW := noise_integrable (J := J) hν h cU bU
  have k := kick_any (J := J) (ν := ν) h (M := U) (N := U) a cU cU (fun ε => (fU ε).sym (Zhat_psd h ε)) (fun ε => (fU ε).sym (Zhat_psd h ε)) iU iW
  have t : HI (batch J ν) (fun ε => ‖a‖ ^ 2 - ⟪Zhat h ε a, a⟫ + (h * ⟪a, mean ε⟫) ^ 2 + 1 / 2 * ‖Zhat h ε a‖ ^ 2 -
      h ^ 2 * ⟪mean ε, a⟫ * ⟪mean ε, Zhat h ε a⟫) (‖a‖ ^ 2 - 1 / 2 * ‖(h ^ 2 / Fintype.card J : ℝ) • C a‖ ^ 2 +
        1 / 2 * (pairPart C (Fintype.card J) h a - fourthPart ν C (Fintype.card J) h a)) :=
    ((((const_mean (J := J) (ν := ν) (‖a‖ ^ 2)).sub m1).add m2).add (m3.mul (1 / 2))).sub m4 |>.congr
      (fun ε => by ring) (by ring)
  have ex : ∀ ε : J → E, |(‖U ε a‖ ^ 2 + (h * ⟪U ε a, mean ε⟫) ^ 2) - (‖a‖ ^ 2 - ⟪Zhat h ε a, a⟫ + (h * ⟪a, mean ε⟫) ^ 2 +
      1 / 2 * ‖Zhat h ε a‖ ^ 2 - h ^ 2 * ⟪mean ε, a⟫ * ⟪mean ε, Zhat h ε a⟫)| ≤
      (1 / 6 * ‖Zhat 1 ε‖ ^ 3 + 1 / 2 * (‖mean ε‖ ^ 2 * ‖Zhat 1 ε‖ ^ 2)) * (h ^ 6 * ‖a‖ ^ 2) := fun ε => by
    obtain ⟨Rk, r1, r2, r3⟩ := rank_one (h • mean ε)
    obtain ⟨q1, q2⟩ := scales h ε
    have e := exp_expand (Zhat_psd h ε) r2 a
    rw [Ue, r3, q1, q2] at e
    simp only [r1, real_inner_smul_left, real_inner_comm _ (mean ε)] at e
    refine (le_of_eq (congrArg _ ?_)).trans (e.trans (le_of_eq (by ring)))
    rw [real_inner_comm (mean ε) a, real_inner_comm (mean ε) (U ε a), real_inner_comm (mean ε) (Zhat h ε a)]; ring
  have iR := ((i3.const_mul (1 / 6)).add (i4.const_mul (1 / 2))).mul_const (h ^ 6 * ‖a‖ ^ 2)
  have c := integral_close (iU.add iW) t.1 iR ex
  rw [t.2, integral_mul_const] at c
  have e : ∫ p, ⟪a, NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h p.1) (p.2 + h • mean p.1)⟫ ^ 2 ∂(batch J ν).prod (stdGaussian E) =
      ∫ ε, (‖U ε a‖ ^ 2 + (h * ⟪U ε a, mean ε⟫) ^ 2) ∂batch J ν := by
    rw [← k]; simp only [Ue, map_add, map_smul]
  rw [e]
  exact c.trans (le_of_eq (by simp only [Pi.add_apply]; ring))

/-- **The kick of NOGIN**, `v⁺ = (2 P - I) v + h P n̄` with `P = (I + Ẑ/4)⁻¹`: for errors with any law with mean zero and finite sixth moments,
`E[v⁺ v⁺ᵀ] = I + pairPart/2 + O(h⁶)`. The fourth moments of the errors cancel. -/
theorem nogin_kick (hν : Errors ν C) (h6 : Integrable (fun x : E => ‖x‖ ^ 6) ν) (hB : 2 ≤ Fintype.card J) : ∃ c : ℝ, ∀ (h : ℝ) (a : E),
    |∫ p, ⟪a, (2 : ℝ) • Ring.inverse (1 + (1 / 4 : ℝ) • Zhat h p.1) p.2 - p.2 + h • Ring.inverse (1 + (1 / 4 : ℝ) • Zhat h p.1) (mean p.1)⟫ ^ 2
        ∂(batch J ν).prod (stdGaussian E) - (‖a‖ ^ 2 + 1 / 2 * pairPart C (Fintype.card J) h a)| ≤ c * h ^ 6 * ‖a‖ ^ 2 := by
  have := hν.prob
  obtain ⟨i3, i4⟩ := sixth (J := J) hB h6
  refine ⟨∫ ε : J → E, (3 / 16 * ‖Zhat 1 ε‖ ^ 3 + 3 / 16 * (‖mean ε‖ ^ 2 * ‖Zhat 1 ε‖ ^ 2)) ∂batch J ν, fun h a => ?_⟩
  obtain ⟨m1, m2⟩ := first_means (J := J) hν hB h a
  have m3 := estimate_square (J := J) hν hB h a
  have m4 := estimate_noise (J := J) hν hB h a
  obtain ⟨P, eP, cP', Pf, hP, bP'⟩ := inverse_facts (Zhat_continuous (J := J) (E := E) h) (Zhat_psd h)
  simp only [eP]
  have cP := cP' a
  have bP := fun ε => bP' ε a
  have sP : ∀ ε x y, ⟪P ε x, y⟫ = ⟪x, P ε y⟫ := fun ε => (Pf ε).sym (Zhat_psd h ε)
  obtain ⟨M, hM⟩ : ∃ M : (J → E) → E →L[ℝ] E, ∀ ε x, M ε x = (2 : ℝ) • P ε x - x := ⟨fun ε => (2 : ℝ) • P ε - 1, fun _ _ => rfl⟩
  have cM : Continuous fun ε => M ε a := by simp only [hM]; exact (cP.const_smul (2 : ℝ)).sub continuous_const
  have sM : ∀ ε x y, ⟪M ε x, y⟫ = ⟪x, M ε y⟫ := fun ε x y => by
    rw [hM, hM, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, sP]
  have iM : Integrable (fun ε => ‖M ε a‖ ^ 2) (batch J ν) := by
    refine Integrable.of_bound (C := (3 * ‖a‖) ^ 2) (cM.norm.pow 2).aestronglyMeasurable (.of_forall fun ε => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [hM]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [bP ε]
  have iW := noise_integrable (J := J) hν h cP bP
  have k := kick_any (J := J) (ν := ν) h (M := M) (N := P) a cM cP sM sP iM iW
  have t : HI (batch J ν) (fun ε => ‖a‖ ^ 2 + (h * ⟪a, mean ε⟫) ^ 2 - ⟪Zhat h ε a, a⟫ -
      1 / 2 * (h ^ 2 * ⟪mean ε, a⟫ * ⟪mean ε, Zhat h ε a⟫ - ‖Zhat h ε a‖ ^ 2)) (‖a‖ ^ 2 + 1 / 2 * pairPart C (Fintype.card J) h a) :=
    ((((const_mean (J := J) (ν := ν) (‖a‖ ^ 2)).sub m1).add m2).add ((m3.sub m4).mul (1 / 2))).congr
      (fun ε => by ring) (by ring)
  have ex : ∀ ε : J → E, |(‖M ε a‖ ^ 2 + (h * ⟪P ε a, mean ε⟫) ^ 2) - (‖a‖ ^ 2 + (h * ⟪a, mean ε⟫) ^ 2 - ⟪Zhat h ε a, a⟫ -
      1 / 2 * (h ^ 2 * ⟪mean ε, a⟫ * ⟪mean ε, Zhat h ε a⟫ - ‖Zhat h ε a‖ ^ 2))| ≤
      (3 / 16 * ‖Zhat 1 ε‖ ^ 3 + 3 / 16 * (‖mean ε‖ ^ 2 * ‖Zhat 1 ε‖ ^ 2)) * (h ^ 6 * ‖a‖ ^ 2) := fun ε => by
    obtain ⟨Rk, r1, r2, r3⟩ := rank_one (h • mean ε)
    obtain ⟨q1, q2⟩ := scales h ε
    have e := inverse_expand (Zhat_psd h ε) r2 (hP ε) (Pf ε) a
    rw [← hM, r3, add_mul, q2, ← pow_succ', q1] at e
    simp only [r1, real_inner_smul_left, real_inner_comm _ (mean ε)] at e
    refine (le_of_eq (congrArg _ ?_)).trans (e.trans (le_of_eq (by ring)))
    rw [real_inner_comm (mean ε) a, real_inner_comm (mean ε) (P ε a), real_inner_comm (mean ε) (Zhat h ε a)]; ring
  have iR := ((i3.const_mul (3 / 16)).add (i4.const_mul (3 / 16))).mul_const (h ^ 6 * ‖a‖ ^ 2)
  have c := integral_close (iM.add iW) t.1 iR ex
  rw [t.2, integral_mul_const] at c
  have e : ∫ p, ⟪a, (2 : ℝ) • P p.1 p.2 - p.2 + h • P p.1 (mean p.1)⟫ ^ 2 ∂(batch J ν).prod (stdGaussian E) =
      ∫ ε, (‖M ε a‖ ^ 2 + (h * ⟪P ε a, mean ε⟫) ^ 2) ∂batch J ν := by
    rw [← k]; simp only [hM]
  rw [e]
  exact c.trans (le_of_eq (by simp only [Pi.add_apply]; ring))

end RTS.KicksAny
