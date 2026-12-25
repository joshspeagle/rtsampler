import RTS.Accuracy.BiasSize.IndependentDrawsField

/-!
# The field of the noise term for Algorithm 2 (paper: `prop:bias-size`)

`X_in`: for batches of `B = 2 N` independent draws the field is `X = Σ₁ s / (4 B) - T₃[v v - I] / (3 B²)`.
`X_fiber`: its second moment over the velocity is `|Σ₁ s|² / (16 B²) + 2 |T₃|² / (9 B⁴)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.ExplAlgo

open BatchVar ExplNoise ExplGrad ExplThird KineticRefresh StepExpansion GaussIBP
open CutSharp (nv Rb pp)

section tensor
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E}

/-- The third moment of the errors, contracted with one vector. -/
noncomputable def Tk (w : ι → ℝ) (ξ : ι → E) (u : E) : E →L[ℝ] E :=
  ∑ i, (w i * ⟪ξ i, u⟫) • (innerSL ℝ (ξ i)).smulRight (ξ i)

omit [FiniteDimensional ℝ E] in
theorem Tk_in (u a c : E) : ⟪Tk w ξ u a, c⟫ = ∑ i, w i * (⟪ξ i, u⟫ * ⟪ξ i, a⟫ * ⟪ξ i, c⟫) := by
  rw [Tk, _root_.sum_apply, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [_root_.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_left, inner_smul_left,
    conj_trivial, conj_trivial]; ring

omit [FiniteDimensional ℝ E] in
theorem Tk_sym (u a c : E) : ⟪Tk w ξ u a, c⟫ = ⟪a, Tk w ξ u c⟫ := by
  rw [real_inner_comm (Tk w ξ u c) a, Tk_in, Tk_in]; exact sum_congr rfl fun i _ => by ring

omit [FiniteDimensional ℝ E] in
theorem Tk_form (u v : E) : ⟪v, Tk w ξ u v⟫ = tri w ξ v u := by
  rw [← Tk_sym, Tk_in, tri]; exact sum_congr rfl fun i _ => by ring

/-- The squared norm `|T₃|²` of the third moment of the errors: the sum of the squares of its entries. -/
noncomputable def T3 (w : ι → ℝ) (ξ : ι → E) : ℝ :=
  ∑ a, ∑ b, ∑ c, (∑ i, w i * (⟪ξ i, stdOrthonormalBasis ℝ E a⟫ * ⟪ξ i, stdOrthonormalBasis ℝ E b⟫ *
    ⟪ξ i, stdOrthonormalBasis ℝ E c⟫)) ^ 2

theorem normsq_sum (y : E) : ‖y‖ ^ 2 = ∑ k, ⟪y, stdOrthonormalBasis ℝ E k⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← (stdOrthonormalBasis ℝ E).sum_inner_mul_inner]
  exact sum_congr rfl fun k _ => by rw [real_inner_comm y (stdOrthonormalBasis ℝ E k), pow_two]

theorem Tk_norm : ∑ k, ∑ i, ‖Tk w ξ (stdOrthonormalBasis ℝ E k) (stdOrthonormalBasis ℝ E i)‖ ^ 2 = T3 w ξ := by
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [normsq_sum]; exact sum_congr rfl fun c _ => by rw [Tk_in]

theorem T3_nonneg : 0 ≤ T3 w ξ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- `|T₃|` is at most the third absolute moment of the errors. -/
theorem T3_le (w0 : ∀ i, 0 ≤ w i) : T3 w ξ ≤ (∑ i, w i * ‖ξ i‖ ^ 3) ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  have p : ∀ i j, ∑ k, ⟪ξ i, b k⟫ * ⟪ξ j, b k⟫ = ⟪ξ i, ξ j⟫ := fun i j => by
    rw [← b.sum_inner_mul_inner (ξ i) (ξ j)]; exact sum_congr rfl fun k _ => by rw [real_inner_comm (ξ j) (b k)]
  have e : T3 w ξ = ∑ i, ∑ j, w i * w j * ⟪ξ i, ξ j⟫ ^ 3 := by
    have s : ∀ a c d, (∑ i, w i * (⟪ξ i, b a⟫ * ⟪ξ i, b c⟫ * ⟪ξ i, b d⟫)) ^ 2 = ∑ i, ∑ j, w i * w j *
        ((⟪ξ i, b a⟫ * ⟪ξ j, b a⟫) * ((⟪ξ i, b c⟫ * ⟪ξ j, b c⟫) * (⟪ξ i, b d⟫ * ⟪ξ j, b d⟫))) := fun a c d => by
      rw [pow_two, sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    change ∑ a, ∑ c, ∑ d, (∑ i, w i * (⟪ξ i, b a⟫ * ⟪ξ i, b c⟫ * ⟪ξ i, b d⟫)) ^ 2 = _
    simp only [s]
    have c1 : ∀ a c, ∑ d, ∑ i, ∑ j, w i * w j *
        ((⟪ξ i, b a⟫ * ⟪ξ j, b a⟫) * ((⟪ξ i, b c⟫ * ⟪ξ j, b c⟫) * (⟪ξ i, b d⟫ * ⟪ξ j, b d⟫))) =
        ∑ i, ∑ j, w i * w j * ((⟪ξ i, b a⟫ * ⟪ξ j, b a⟫) * ((⟪ξ i, b c⟫ * ⟪ξ j, b c⟫) * ⟪ξ i, ξ j⟫)) := fun a c => by
      rw [Finset.sum_comm]; refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]; refine sum_congr rfl fun j _ => ?_
      rw [← mul_sum, ← mul_sum, ← mul_sum, p]
    have c2 : ∀ a, ∑ c, ∑ i, ∑ j, w i * w j * ((⟪ξ i, b a⟫ * ⟪ξ j, b a⟫) * ((⟪ξ i, b c⟫ * ⟪ξ j, b c⟫) * ⟪ξ i, ξ j⟫)) =
        ∑ i, ∑ j, w i * w j * ((⟪ξ i, b a⟫ * ⟪ξ j, b a⟫) * (⟪ξ i, ξ j⟫ * ⟪ξ i, ξ j⟫)) := fun a => by
      rw [Finset.sum_comm]; refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]; refine sum_congr rfl fun j _ => ?_
      rw [← mul_sum, ← mul_sum, ← sum_mul, p]
    simp only [c1, c2]
    rw [Finset.sum_comm]; refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]; refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, ← sum_mul, p]; ring
  rw [e, pow_two, sum_mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h1 : ⟪ξ i, ξ j⟫ ^ 3 ≤ (‖ξ i‖ * ‖ξ j‖) ^ 3 :=
    (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 3)
  calc _ ≤ w i * w j * (‖ξ i‖ * ‖ξ j‖) ^ 3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (w0 i) (w0 j))
    _ = _ := by ring

theorem qf_smul (c : ℝ) (A : E →L[ℝ] E) (v : E) : qf (c • A) v = c * qf A v := by
  simp only [qf, trc, _root_.smul_apply, inner_smul_right, ← mul_sum]; ring

theorem qf_Tk (u v : E) : qf (Tk w ξ u) v = tri w ξ v u - ∑ k, tri w ξ (stdOrthonormalBasis ℝ E k) u := by
  rw [qf, trc, Tk_form]; simp only [Tk_form]

end tensor

section field
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J] {w : ι → ℝ} {ξ : ι → E → E} {s : E → E}
  [MeasurableSpace (J → ι)] {ν : Measure ((J → ι) × (J → ι))}

/-- **The field of the noise term** for two halves of `N` independent draws. -/
theorem X_in (w1 : ∑ i, w i = 1) (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr w) b) (x v u : E) :
    ⟪X s (fun b x => nv (av fun i => ξ i x) b)
        (fun (b : (J → ι) × (J → ι)) x => (1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2)) ν (x, v), u⟫ =
      ⟪(4 * (2 * Fintype.card J : ℝ))⁻¹ • Cv w (fun i => ξ i x) (s x), u⟫ +
        qf (-(3 * (2 * Fintype.card J : ℝ) ^ 2)⁻¹ • Tk w (fun i => ξ i x) u) v := by
  let e := stdOrthonormalBasis ℝ E
  let ζ : ι → E := fun i => ξ i x
  let n : (J → ι) × (J → ι) → E := nv (av ζ)
  let Sb : (J → ι) × (J → ι) → E →L[ℝ] E := fun b => (1 / 2 : ℝ) • (Rb ζ 1 b.1 + Rb ζ 1 b.2)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * Fintype.card J := ⟨_, rfl⟩
  have B0 : B ≠ 0 := by
    have : 0 < Fintype.card J := by omega
    have : (0 : ℝ) < Fintype.card J := by exact_mod_cast this
    rw [hB]; positivity
  have h1 : ∀ a, ∑ b, pp (pr w) b * (⟪n b, a⟫ ^ 2 * ⟪n b, u⟫) = tri w ζ a u / B ^ 2 := fun a => by
    rw [hB]; exact batch_three w1 (m0 x) (by omega) a u
  have h2 : ∀ a, ∑ b, pp (pr w) b * (⟪a, Sb b a⟫ * ⟪n b, u⟫) = tri w ζ a u / B ^ 2 := fun a => by
    rw [hB]; exact halves_three w1 (m0 x) hN a u
  have h3 : ∑ b, pp (pr w) b * ⟪Sb b (s x), u⟫ = ⟪Cv w ζ (s x), u⟫ / B := by
    rw [hB]; exact halves_mean w1 (m0 x) hN (s x) u
  have h4 : ∑ b, pp (pr w) b * (‖n b‖ ^ 2 * ⟪n b, u⟫) = ∑ k, tri w ζ (e k) u / B ^ 2 := by
    simp only [← h1]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [normsq_sum, sum_mul, mul_sum]
  have h5 : ∑ b, pp (pr w) b * (trc (Sb b) * ⟪n b, u⟫) = ∑ k, tri w ζ (e k) u / B ^ 2 := by
    simp only [← h2]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [trc, sum_mul, mul_sum]
  have pt : ∀ b, ⟪ν.real {b} • Xb s (fun b x => nv (av fun i => ξ i x) b) (fun (b : (J → ι) × (J → ι)) x =>
      (1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2)) b (x, v), u⟫ =
      1 / 4 * (pp (pr w) b * ⟪Sb b (s x), u⟫) + 1 / 6 * (pp (pr w) b * (⟪n b, v⟫ ^ 2 * ⟪n b, u⟫)) -
      1 / 6 * (pp (pr w) b * (‖n b‖ ^ 2 * ⟪n b, u⟫)) - 1 / 2 * (pp (pr w) b * (⟪v, Sb b v⟫ * ⟪n b, u⟫)) +
      1 / 2 * (pp (pr w) b * (trc (Sb b) * ⟪n b, u⟫)) := fun b => by
    rw [inner_smul_left, conj_trivial, hν, Xb, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial,
      conj_trivial]
    change pp (pr w) b * (1 / 4 * ⟪Sb b (s x), u⟫ + (1 / 6 * (⟪n b, v⟫ ^ 2 - ‖n b‖ ^ 2) -
      1 / 2 * (⟪v, Sb b v⟫ - trc (Sb b))) * ⟪n b, u⟫) = _
    ring
  rw [X, sum_inner]
  simp only [pt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [h1, h2, h3, h4, h5, qf_smul, qf_Tk, inner_smul_left, conj_trivial, ← hB, ← sum_div]
  change 1 / 4 * (⟪Cv w ζ (s x), u⟫ / B) + 1 / 6 * (tri w ζ v u / B ^ 2) - 1 / 6 * ((∑ k, tri w ζ (e k) u) / B ^ 2) -
    1 / 2 * (tri w ζ v u / B ^ 2) + 1 / 2 * ((∑ k, tri w ζ (e k) u) / B ^ 2) =
    (4 * B)⁻¹ * ⟪Cv w ζ (s x), u⟫ + -(3 * B ^ 2)⁻¹ * (tri w ζ v u - ∑ k, tri w ζ (e k) u)
  field_simp; ring

variable [MeasurableSpace E] [BorelSpace E] {V : E × E → ℝ} {Cv' : ℝ}

/-- **The second moment over the velocity** of the field of the noise term. -/
theorem X_fiber (Q : Quad V Cv') (w1 : ∑ i, w i = 1) (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr w) b) (x : E) :
    ∫ v, ‖X s (fun b x => nv (av fun i => ξ i x) b) (fun (b : (J → ι) × (J → ι)) x =>
        (1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2)) ν (x, v)‖ ^ 2 ∂stdGaussian E =
      ‖Cv w (fun i => ξ i x) (s x)‖ ^ 2 / (16 * (2 * Fintype.card J : ℝ) ^ 2) +
        2 * T3 w (fun i => ξ i x) / (9 * (2 * Fintype.card J : ℝ) ^ 4) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * Fintype.card J := ⟨_, rfl⟩
  have B0 : B ≠ 0 := by
    have : 0 < Fintype.card J := by omega
    have : (0 : ℝ) < Fintype.card J := by exact_mod_cast this
    rw [hB]; positivity
  rw [quad_moment Q ((4 * (2 * Fintype.card J : ℝ))⁻¹ • Cv w (fun i => ξ i x) (s x))
    (fun k => -(3 * (2 * Fintype.card J : ℝ) ^ 2)⁻¹ • Tk w (fun i => ξ i x) (stdOrthonormalBasis ℝ E k))
    (fun v k => X_in w1 m0 hN hν x v _)
    (fun k u v => by rw [_root_.smul_apply, _root_.smul_apply, inner_smul_left, inner_smul_right, Tk_sym, conj_trivial])]
  simp only [_root_.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_sum, Tk_norm, ← hB]
  field_simp; ring

end field

end RTS.ExplAlgo
