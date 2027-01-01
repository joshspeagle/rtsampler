import RTS.LargeData.WarmUp.HeatAboveCap
import RTS.Directional.StepRule.StepRuleInterval
import RTS.Paper.Thermostat.AnyErrors

/-!
# The numbers `E λ̄` and `E max {λ₁ - 3/2, 0}` for errors with any law

Nothing in this file is needed to read the statements. The largest eigenvalue of an integrable random matrix is integrable
(`largestEigenvalue_integrable`). The mean of `λ̄` bounds the mean of the estimate from one half (`mean_le_meanEigenvalue`), and the mean
excess of `λ₁` over the cap bounds what the cap removes (`halfCov_cut_mean`). All eigenvalues are proportional to `h²` (`meanEigenvalue_scale`).
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

section eigen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The largest eigenvalue changes by at most the norm of the change of the matrix. -/
theorem largestEigenvalue_lip {A B : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (sB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫) :
    largestEigenvalue A ≤ largestEigenvalue B + ‖A - B‖ := by
  rcases isEmpty_or_nonempty (Fin (Module.finrank ℝ E)) with e | e
  · simp [largestEigenvalue, Real.iSup_of_isEmpty]
  refine ciSup_le fun i => ?_
  have n1 : ‖AlgoTwo.eb A i‖ = 1 := (AlgoTwo.eb A).orthonormal.1 i
  have a : ⟪(A - B) (AlgoTwo.eb A i), AlgoTwo.eb A i⟫ ≤ ‖A - B‖ := by
    refine (real_inner_le_norm _ _).trans ?_
    have := (A - B).le_opNorm (AlgoTwo.eb A i)
    rw [n1, mul_one] at this ⊢; exact this
  have b := CutSharp.lmax_le sB (AlgoTwo.eb A i)
  rw [n1, one_pow, mul_one] at b
  change ⟪A (AlgoTwo.eb A i) - B (AlgoTwo.eb A i), AlgoTwo.eb A i⟫ ≤ _ at a
  rw [inner_sub_left] at a
  change AlgoTwo.ev A i ≤ CutSharp.lmax B + _
  rw [AlgoTwo.ev_form sA]; linarith

/-- The largest eigenvalue of a random matrix is integrable if the matrix is. -/
theorem largestEigenvalue_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → E →L[ℝ] E} (hA : Integrable A P)
    (sA : ∀ ω x y, ⟪A ω x, y⟫ = ⟪x, A ω y⟫) (nA : ∀ ω x, 0 ≤ ⟪A ω x, x⟫) : Integrable (fun ω => largestEigenvalue (A ω)) P := by
  have c : LipschitzOnWith 1 (largestEigenvalue (E := E)) {A | ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫} :=
      LipschitzOnWith.of_dist_le_mul fun A hA B hB => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
    have a := largestEigenvalue_lip hA hB
    have b := largestEigenvalue_lip hB hA
    rw [norm_sub_rev] at b
    constructor <;> linarith
  obtain ⟨f, hf, e⟩ := c.extend_real
  refine hA.norm.mono' ((hf.continuous.comp_aestronglyMeasurable hA.aestronglyMeasurable).congr (.of_forall fun ω => (e (sA ω)).symm))
    (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ largestEigenvalue (A ω) from CutSharp.lmax_nonneg (sA ω) (nA ω))]
  have k := largestEigenvalue_lip (B := 0) (sA ω) fun x y => by simp
  have z : largestEigenvalue (0 : E →L[ℝ] E) = 0 := by
    have : ∀ i, eigenvalue (0 : E →L[ℝ] E) i = 0 := fun i => by
      change AlgoTwo.ev (0 : E →L[ℝ] E) i = 0
      rw [AlgoTwo.ev_form fun x y => by simp]; simp
    simp [largestEigenvalue, this]
  rwa [z, zero_add, sub_zero] at k

/-- The capped matrices are integrable, and the cap removes at most the mean excess of the largest eigenvalue. -/
theorem cut_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → E →L[ℝ] E} (hA : Integrable A P)
    (mC : AEStronglyMeasurable (fun ω => cut (A ω)) P) (sA : ∀ ω x y, ⟪A ω x, y⟫ = ⟪x, A ω y⟫) (nA : ∀ ω x, 0 ≤ ⟪A ω x, x⟫) (x : E) :
    ∫ ω, ⟪cut (A ω) x, x⟫ ∂P ≤ ∫ ω, ⟪A ω x, x⟫ ∂P ∧
      ∫ ω, ⟪A ω x, x⟫ ∂P ≤ ∫ ω, ⟪cut (A ω) x, x⟫ ∂P + (∫ ω, max (largestEigenvalue (A ω) - 3 / 2) 0 ∂P) * ‖x‖ ^ 2 := by
  have iC : Integrable (fun ω => cut (A ω)) P := Integrable.of_bound mC (3 / 2) (.of_forall fun ω => AnyError.cap_norm (sA ω) (nA ω))
  have i1 := (iC.apply_continuousLinearMap x).inner_const (𝕜 := ℝ) x
  have i2 := (hA.apply_continuousLinearMap x).inner_const (𝕜 := ℝ) x
  have iE : Integrable (fun ω => max (largestEigenvalue (A ω) - 3 / 2) 0) P :=
    ((largestEigenvalue_integrable hA sA nA).sub (integrable_const (3 / 2))).pos_part
  refine ⟨integral_mono i1 i2 fun ω => CutSharp.cutm_le_self (sA ω) x, ?_⟩
  rw [← integral_mul_const, ← integral_add i1 (iE.mul_const _)]
  refine integral_mono i2 (i1.add (iE.mul_const _)) fun ω => CutSharp.excess (sA ω) (le_max_right _ _) (fun y => ?_) x
  refine (CutSharp.lmax_le (sA ω) y).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have := le_max_left (largestEigenvalue (A ω) - 3 / 2) 0
  change largestEigenvalue (A ω) ≤ _
  linarith

end eigen

section scale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {J ι : Type*} [Fintype J]

omit [FiniteDimensional ℝ E] in
theorem halfCov_scale (h : ℝ) (g : J → E) : halfCov h g = h ^ 2 • halfCov 1 g := by
  rw [halfCov, halfCov, smul_smul]; congr 1; ring

omit [FiniteDimensional ℝ E] in
theorem inner_half_add (A B : E →L[ℝ] E) (x y : E) : ⟪((1 / 2 : ℝ) • (A + B)) x, y⟫ = 1 / 2 * (⟪A x, y⟫ + ⟪B x, y⟫) := by
  change ⟪(1 / 2 : ℝ) • (A x + B x), y⟫ = _
  rw [real_inner_smul_left, inner_add_left]

omit [FiniteDimensional ℝ E] in
/-- The mean of the estimates from the two halves is symmetric and not negative. -/
theorem meanCov_form (h : ℝ) (ζ : ι → E) (b : (J → ι) × (J → ι)) :
    (∀ x y, ⟪((1 / 2 : ℝ) • (halfCov h (fun j => ζ (b.1 j)) + halfCov h fun j => ζ (b.2 j))) x, y⟫ =
      ⟪x, ((1 / 2 : ℝ) • (halfCov h (fun j => ζ (b.1 j)) + halfCov h fun j => ζ (b.2 j))) y⟫) ∧
    ∀ x, 0 ≤ ⟪((1 / 2 : ℝ) • (halfCov h (fun j => ζ (b.1 j)) + halfCov h fun j => ζ (b.2 j))) x, x⟫ := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · rw [inner_half_add, halfCov_sym, halfCov_sym, ← inner_add_right, ← real_inner_smul_right]; rfl
  · rw [inner_half_add]; linarith [halfCov_nonneg h (fun j => ζ (b.1 j)) x, halfCov_nonneg h (fun j => ζ (b.2 j)) x]

theorem meanEigenvalue_scale (h : ℝ) (ζ : ι → E) (b : (J → ι) × (J → ι)) : meanEigenvalue h ζ b = h ^ 2 * meanEigenvalue 1 ζ b := by
  rw [meanEigenvalue, meanEigenvalue, halfCov_scale h, halfCov_scale h fun j => ζ (b.2 j), ← smul_add, smul_comm,
    largestEigenvalue_smul (meanCov_form 1 ζ b).1 (meanCov_form 1 ζ b).2 (sq_nonneg h)]

theorem meanEigenvalue_nonneg (h : ℝ) (ζ : ι → E) (b : (J → ι) × (J → ι)) : 0 ≤ meanEigenvalue h ζ b :=
  CutSharp.lmax_nonneg (meanCov_form h ζ b).1 (meanCov_form h ζ b).2

/-- The refresh pays for `h² M` at every small step `h`. -/
theorem small_step (M : ℝ) {c r γ : ℝ} (c0 : 0 < c) (r0 : 0 < r) (hγ : 0 < γ) :
    ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → h ^ 2 * M ≤ c ∧ h ^ 2 * M ≤ r * tanh (γ * h / 2) := by
  have t0 : 0 < tanh (γ / 2) := SafeStep.tanh_pos (by positivity)
  obtain ⟨K, hK⟩ : ∃ K, K = |M| + 1 := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  have KM : M ≤ K := by rw [hK]; linarith [le_abs_self M]
  refine ⟨min 1 (min c (r * tanh (γ / 2)) / K), by positivity, fun h h0 le => ?_⟩
  have h1 : h ≤ 1 := le.trans (min_le_left _ _)
  have e := (le_div_iff₀ K0).mp (le.trans (min_le_right _ _))
  have e1 : h * K ≤ c := e.trans (min_le_left _ _)
  have e2 : h * K ≤ r * tanh (γ / 2) := e.trans (min_le_right _ _)
  have k : h ^ 2 * M ≤ h * (h * K) := by linarith [mul_le_mul_of_nonneg_left KM (sq_nonneg h)]
  refine ⟨k.trans ?_, k.trans ?_⟩
  · nlinarith [mul_pos h0 K0]
  · have t := AlgoRuleStep.tanh_scale h0.le h1 (by positivity : 0 ≤ γ / 2)
    rw [show h * (γ / 2) = γ * h / 2 by ring] at t
    linarith [mul_le_mul_of_nonneg_left e2 h0.le, mul_le_mul_of_nonneg_left t r0.le]

end scale

section means

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J ι : Type*} [Fintype J] [MeasurableSpace ι] {p : Measure ι} [IsProbabilityMeasure p] {ζ : ι → E}

/-- The mean of the estimate from the first half is at most the mean of `λ̄`. -/
theorem mean_le_meanEigenvalue (hζ : MemLp ζ 2 p) (h : ℝ) (x : E) :
    ∫ β : J → ι, ⟪halfCov h (fun j => ζ (β j)) x, x⟫ ∂(Measure.pi fun _ : J => p) ≤ (∫ b, meanEigenvalue h ζ b ∂batchLaw J p) * ‖x‖ ^ 2 :=
        by
  have i := halfCov_integrable (J := J) hζ h
  have ix := (i.apply_continuousLinearMap x).inner_const (𝕜 := ℝ) x
  have iG : Integrable (fun b : (J → ι) × (J → ι) => (1 / 2 : ℝ) • (halfCov h (fun j => ζ (b.1 j)) + halfCov h fun j => ζ (b.2 j)))
    (batchLaw J p) := ((i.comp_fst _).add (i.comp_snd _)).smul (1 / 2 : ℝ)
  have iL := largestEigenvalue_integrable iG (fun b => (meanCov_form h ζ b).1) fun b => (meanCov_form h ζ b).2
  have k := integral_mono ((iG.apply_continuousLinearMap x).inner_const (𝕜 := ℝ) x) (iL.mul_const (‖x‖ ^ 2)) fun b =>
    CutSharp.lmax_le (meanCov_form h ζ b).1 x
  rw [integral_mul_const] at k
  refine Eq.trans_le ?_ k
  simp only [inner_half_add]
  rw [batchLaw, integral_const_mul, integral_add (ix.comp_fst _) (ix.comp_snd _),
    integral_fun_fst (fun β : J → ι => ⟪halfCov h (fun j => ζ (β j)) x, x⟫),
    integral_fun_snd (fun β : J → ι => ⟪halfCov h (fun j => ζ (β j)) x, x⟫)]
  simp only [probReal_univ, one_smul]; ring

/-- The capped estimate is at most `3/2`, and so is its mean. -/
theorem cut_mean_le (mζ : Measurable ζ) (h : ℝ) (x : E) :
    ∫ β : J → ι, ⟪cut (halfCov h fun j => ζ (β j)) x, x⟫ ∂(Measure.pi fun _ : J => p) ≤ 3 / 2 * ‖x‖ ^ 2 := by
  have i := ((cut_integrable (J := J) (p := p) mζ h).apply_continuousLinearMap x).inner_const (𝕜 := ℝ) x
  refine (integral_mono i (integrable_const (3 / 2 * ‖x‖ ^ 2)) fun β => ?_).trans (by simp)
  refine (real_inner_le_norm _ _).trans ?_
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (((cut _).le_opNorm x).trans (mul_le_mul_of_nonneg_right
    (AnyError.cap_norm (halfCov_sym h _) (halfCov_nonneg h _)) (norm_nonneg _))) (norm_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The mean excess over the cap as a mean over one half. -/
theorem excess_first (h : ℝ) : ∫ b, excess h (fun j => ζ (b.1 j)) ∂batchLaw J p =
    ∫ β : J → ι, max (largestEigenvalue (halfCov h fun j => ζ (β j)) - 3 / 2) 0 ∂(Measure.pi fun _ : J => p) := by
  rw [batchLaw, integral_fun_fst (fun β : J → ι => excess h fun j => ζ (β j))]; simp [excess]

/-- **The capped estimate from one half**: its mean is at most the mean of `λ̄`, and the cap removes at most the mean excess. -/
theorem halfCov_cut_mean (mζ : Measurable ζ) (hζ : MemLp ζ 2 p) (h : ℝ) (x : E) :
    ∫ β : J → ι, ⟪cut (halfCov h fun j => ζ (β j)) x, x⟫ ∂(Measure.pi fun _ : J => p) ≤ (∫ b, meanEigenvalue h ζ b ∂batchLaw J p) * ‖x‖ ^ 2 ∧
    ∫ β : J → ι, ⟪halfCov h (fun j => ζ (β j)) x, x⟫ ∂(Measure.pi fun _ : J => p) ≤
      ∫ β : J → ι, ⟪cut (halfCov h fun j => ζ (β j)) x, x⟫ ∂(Measure.pi fun _ : J => p) +
        (∫ b, excess h (fun j => ζ (b.1 j)) ∂batchLaw J p) * ‖x‖ ^ 2 := by
  obtain ⟨a, b⟩ := cut_mean (halfCov_integrable (J := J) hζ h) (cut_measurable mζ h).aestronglyMeasurable (fun β => halfCov_sym h _)
    (fun β => halfCov_nonneg h _) x
  exact ⟨a.trans (mean_le_meanEigenvalue hζ h x), by rwa [excess_first]⟩

end means

end RTS.Paper.Thermostat
