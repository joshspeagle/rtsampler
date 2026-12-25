import RTS.Paper.Thermostat.Lemmas

/-!
# The two halves of a batch (`prop:halves`, Proposition 3) and the damping matrix

The paper:

> **Proposition 3 (Two halves measure the error).** Let `X₁` and `X₂` be independent random symmetric matrices with the same distribution,
> the mean `Z` and finite second moments. Then
>
> `E[(I - (1/4) (X₁ + X₂))²] = (I - (1/2) Z)² + (1/16) E[(X₁ - X₂)²]`.

and in `sec:algorithm`, after the eigenvalues above the cap `3/2` have been replaced by `3/2`:

> All eigenvalues of the damping matrix in (14) then lie between `1/4` and `1` (Online Appendix 1), so that the friction never reverses and
> never lengthens a velocity.

**Where to look.** `halves` is the proposition. `halves_of_batch` shows that the estimates of the algorithm satisfy its assumptions.
`friction_eigenvalues` is the sentence on the eigenvalues.

**Notation.** A matrix is a linear map `E →L[ℝ] E` on a Euclidean space `E`, and `1` is the identity matrix. The random matrices are
functions on a probability space `Ω` with the distribution `P`. `MemLp X 2 P` says that the second moments are finite. For symmetric
matrices `A ≤ B` is the usual order, `u · A u ≤ u · B u` for all `u`.

**Differences from the paper.** The proposition holds without the symmetry of the matrices, so Lean does not assume it.
-/

open MeasureTheory ProbabilityTheory Finset Real
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The proposition -/

/-- **Proposition 3** (`prop:halves`). -/
theorem halves {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ : Ω → E →L[ℝ] E} {Z : E →L[ℝ] E}
    (independent : IndepFun X₁ X₂ P) (same_law : IdentDistrib X₁ X₂ P P) (finite : MemLp X₁ 2 P) (mean : ∫ ω, X₁ ω ∂P = Z) :
    ∫ ω, (1 - (1 / 4 : ℝ) • (X₁ ω + X₂ ω)) ^ 2 ∂P =
      (1 - (1 / 2 : ℝ) • Z) ^ 2 + (1 / 16 : ℝ) • ∫ ω, (X₁ ω - X₂ ω) ^ 2 ∂P := by
  have m2 : MemLp X₂ 2 P := (same_law.memLp_iff).mp finite
  have mean₂ : ∫ ω, X₂ ω ∂P = Z := by rw [← same_law.integral_eq, mean]
  have i1 : Integrable X₁ P := finite.integrable one_le_two
  have i2 : Integrable X₂ P := m2.integrable one_le_two
  -- The mean of a product of the two matrices is `Z²`, because they are independent.
  have e12 : ∫ ω, X₁ ω * X₂ ω ∂P = Z * Z := by
    have := independent.integral_bilin i1 i2 (ContinuousLinearMap.mul ℝ (E →L[ℝ] E))
    simpa only [ContinuousLinearMap.mul_apply', mean, mean₂] using this
  have e21 : ∫ ω, X₂ ω * X₁ ω ∂P = Z * Z := by
    have := independent.symm.integral_bilin i2 i1 (ContinuousLinearMap.mul ℝ (E →L[ℝ] E))
    simpa only [ContinuousLinearMap.mul_apply', mean, mean₂] using this
  have j12 : Integrable (fun ω => X₁ ω * X₂ ω) P := independent.integrable_bilin i1 i2 (ContinuousLinearMap.mul ℝ (E →L[ℝ] E))
  have j21 : Integrable (fun ω => X₂ ω * X₁ ω) P := independent.symm.integrable_bilin i2 i1 (ContinuousLinearMap.mul ℝ (E →L[ℝ] E))
  have jd : Integrable (fun ω => (X₁ ω - X₂ ω) ^ 2) P := by
    have d := finite.sub m2
    refine (d.integrable_norm_pow two_ne_zero).mono' ?_ (.of_forall fun ω => norm_pow_le' _ two_pos)
    have := d.aestronglyMeasurable
    simp only [pow_two]
    exact this.mul this
  -- `(X₁ + X₂)² = (X₁ - X₂)² + 2 (X₁ X₂ + X₂ X₁)`
  have pt : ∀ ω, (1 - (1 / 4 : ℝ) • (X₁ ω + X₂ ω)) ^ 2 = 1 - (1 / 2 : ℝ) • X₁ ω - (1 / 2 : ℝ) • X₂ ω +
      (1 / 16 : ℝ) • (X₁ ω - X₂ ω) ^ 2 + (1 / 8 : ℝ) • (X₁ ω * X₂ ω) + (1 / 8 : ℝ) • (X₂ ω * X₁ ω) := fun ω => by
    simp only [pow_two, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub,
      smul_smul]
    module
  simp only [pt]
  have c0 : Integrable (fun _ : Ω => (1 : E →L[ℝ] E)) P := integrable_const _
  have s1 : Integrable (fun ω => (1 / 2 : ℝ) • X₁ ω) P := i1.smul (1 / 2 : ℝ)
  have s2 : Integrable (fun ω => (1 / 2 : ℝ) • X₂ ω) P := i2.smul (1 / 2 : ℝ)
  have s3 : Integrable (fun ω => (1 / 16 : ℝ) • (X₁ ω - X₂ ω) ^ 2) P := jd.smul (1 / 16 : ℝ)
  have s4 : Integrable (fun ω => (1 / 8 : ℝ) • (X₁ ω * X₂ ω)) P := j12.smul (1 / 8 : ℝ)
  have s5 : Integrable (fun ω => (1 / 8 : ℝ) • (X₂ ω * X₁ ω)) P := j21.smul (1 / 8 : ℝ)
  have t1 : Integrable (fun ω => 1 - (1 / 2 : ℝ) • X₁ ω) P := c0.sub s1
  have t2 : Integrable (fun ω => 1 - (1 / 2 : ℝ) • X₁ ω - (1 / 2 : ℝ) • X₂ ω) P := t1.sub s2
  have t3 : Integrable (fun ω => 1 - (1 / 2 : ℝ) • X₁ ω - (1 / 2 : ℝ) • X₂ ω + (1 / 16 : ℝ) • (X₁ ω - X₂ ω) ^ 2) P := t2.add s3
  have t4 : Integrable (fun ω => 1 - (1 / 2 : ℝ) • X₁ ω - (1 / 2 : ℝ) • X₂ ω + (1 / 16 : ℝ) • (X₁ ω - X₂ ω) ^ 2 +
    (1 / 8 : ℝ) • (X₁ ω * X₂ ω)) P := t3.add s4
  rw [integral_add t4 s5, integral_add t3 s4, integral_add t2 s3, integral_sub t1 s2, integral_sub c0 s1]
  simp only [integral_smul, integral_const, probReal_univ, one_smul, mean, mean₂, e12, e21]
  simp only [pow_two, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  module

/-! ### The estimates of the algorithm satisfy the assumptions -/

section Batch

variable {J ι : Type*} [Fintype J] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The mean of a function of the first half of a batch is a finite sum. -/
theorem integral_first {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [DecidableEq J] (p : Measure ι)
    [IsProbabilityMeasure p] (f : (J → ι) → F) :
    ∫ b, f b.1 ∂batchLaw J p = ∑ β, BatchVar.pr (fun i => p.real {i}) β • f β := by
  have e : ∫ b, f b.1 ∂batchLaw J p = ∫ β, f β ∂Measure.pi fun _ : J => p := by
    rw [batchLaw, integral_fun_fst]; simp
  rw [e, integral_fintype (Integrable.of_finite)]
  refine sum_congr rfl fun β _ => ?_
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]; rfl

/-- **The two estimates from one batch** satisfy the assumptions of the proposition, at every position and for every distribution of the
gradients: they are independent, they have the same distribution, their second moments are finite, and their mean is
`Z = (h² / B) Σ₁`, where `Σ₁` is the covariance matrix of one estimate. This is the statement after (13) in the paper. -/
theorem halves_of_batch (hB : 2 ≤ Fintype.card J) (p : Measure ι) [IsProbabilityMeasure p] (g : ι → E) (h : ℝ) :
    IndepFun (fun b : (J → ι) × (J → ι) => halfCov h fun j => g (b.1 j)) (fun b => halfCov h fun j => g (b.2 j)) (batchLaw J p) ∧
    IdentDistrib (fun b : (J → ι) × (J → ι) => halfCov h fun j => g (b.1 j)) (fun b => halfCov h fun j => g (b.2 j))
      (batchLaw J p) (batchLaw J p) ∧
    MemLp (fun b : (J → ι) × (J → ι) => halfCov h fun j => g (b.1 j)) 2 (batchLaw J p) ∧
    ∫ b : (J → ι) × (J → ι), (halfCov h fun j => g (b.1 j)) ∂batchLaw J p = (h ^ 2 / (2 * Fintype.card J)) • covMatrix p g := by
  classical
  borelize E
  have mf : Measurable fun β : J → ι => halfCov h fun j => g (β j) := measurable_of_finite _
  refine ⟨indepFun_prod mf mf, ⟨(mf.comp measurable_fst).aemeasurable, (mf.comp measurable_snd).aemeasurable, ?_⟩, .of_discrete, ?_⟩
  · change (batchLaw J p).map ((fun β : J → ι => halfCov h fun j => g (β j)) ∘ Prod.fst) =
      (batchLaw J p).map ((fun β : J → ι => halfCov h fun j => g (β j)) ∘ Prod.snd)
    rw [← Measure.map_map mf measurable_fst, ← Measure.map_map mf measurable_snd, batchLaw, Measure.map_fst_prod,
      Measure.map_snd_prod]
  · obtain ⟨w, hw⟩ : ∃ w : ι → ℝ, w = fun i => p.real {i} := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = ∫ k, g k ∂p := ⟨_, rfl⟩
    have w0 : ∀ i, 0 ≤ w i := fun i => by rw [hw]; exact measureReal_nonneg
    have w1 : ∑ i, w i = 1 := by
      have := integral_fintype (μ := p) (f := fun _ : ι => (1 : ℝ)) (Integrable.of_finite)
      simp [hw]
    have hw' : ∀ i, p.real {i} = w i := fun i => by rw [hw]
    have mean0 : ∑ i, w i • (g i - m) = 0 := by
      rw [hm, integral_fintype (Integrable.of_finite)]
      simp only [hw', smul_sub, sum_sub_distrib, ← sum_smul, w1, one_smul, sub_self]
    have T := CutSharp.half_batch (h := h) w0 w1 mean0 hB
    have e : ∀ β : J → ι, (halfCov h fun j => g (β j)) = CutSharp.Rb (fun i => g i - m) h β := fun β => by
      have := AlgoTwo.est_batch (ξ := fun i => g i - m) (h := h) hB m β
      simp only [add_sub_cancel] at this
      rw [halfCov_eq, CutSharp.hest, this]; rfl
    have cv : covMatrix p g = BatchVar.Cv w fun i => g i - m := by
      rw [covMatrix, ← hm, integral_fintype (Integrable.of_finite), hw]; rfl
    rw [integral_first p fun β => halfCov h fun j => g (β j), cv, ← hw]
    simp only [e]
    refine ext_of_form (fun x y => ?_) (fun x y => ?_) fun x => ?_
    · simp only [sum_apply, _root_.smul_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, T.sym]
    · change ⟪(h ^ 2 / (2 * Fintype.card J)) • BatchVar.Cv w (fun i => g i - m) x, y⟫ =
        ⟪x, (h ^ 2 / (2 * Fintype.card J)) • BatchVar.Cv w (fun i => g i - m) y⟫
      rw [real_inner_smul_left, real_inner_smul_right, BatchVar.Cv_apply, BatchVar.Cv_apply, sum_inner, inner_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_comm x]; ring
    · refine Eq.trans ?_ (CutSharp.half_cov w0 w1 mean0 hB x)
      simp only [sum_apply, _root_.smul_apply, sum_inner, real_inner_smul_left]

end Batch

/-! ### The eigenvalues of the damping matrix -/

omit [FiniteDimensional ℝ E] in
theorem damping_sym {X₁ X₂ : E →L[ℝ] E} (s₁ : ∀ x y, ⟪X₁ x, y⟫ = ⟪x, X₁ y⟫) (s₂ : ∀ x y, ⟪X₂ x, y⟫ = ⟪x, X₂ y⟫) (x y : E) :
    ⟪damping X₁ X₂ x, y⟫ = ⟪x, damping X₁ X₂ y⟫ := by
  simp only [damping_apply, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, map_sub, s₁, s₂]
  ring

omit [FiniteDimensional ℝ E] in
theorem damping_form {X₁ X₂ : E →L[ℝ] E} (s₁ : ∀ x y, ⟪X₁ x, y⟫ = ⟪x, X₁ y⟫) (s₂ : ∀ x y, ⟪X₂ x, y⟫ = ⟪x, X₂ y⟫) (v : E) :
    ⟪damping X₁ X₂ v, v⟫ = ‖v‖ ^ 2 - 1 / 4 * (⟪X₁ v, v⟫ + ⟪X₂ v, v⟫) - 1 / 32 * ‖X₁ v - X₂ v‖ ^ 2 := by
  have k : ⟪X₁ (X₁ v - X₂ v) - X₂ (X₁ v - X₂ v), v⟫ = ‖X₁ v - X₂ v‖ ^ 2 := by
    rw [inner_sub_left, s₁, s₂, ← inner_sub_right, real_inner_self_eq_norm_sq]
  rw [damping_apply, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, k, inner_add_left,
    real_inner_self_eq_norm_sq]

omit [FiniteDimensional ℝ E] in
/-- **The damping matrix of two matrices between `0` and `3/2` lies between `1/4` and `1`.** The proof uses
`(X₁ - X₂)² + (X₁ + X₂)² = 2 (X₁² + X₂²) ≤ 3 (X₁ + X₂)`. -/
theorem friction_bounds {X₁ X₂ : E →L[ℝ] E} (a₁ : 0 ≤ X₁) (b₁ : X₁ ≤ (3 / 2 : ℝ) • 1) (a₂ : 0 ≤ X₂) (b₂ : X₂ ≤ (3 / 2 : ℝ) • 1) :
    (1 / 4 : ℝ) • 1 ≤ damping X₁ X₂ ∧ damping X₁ X₂ ≤ 1 := by
  have one : ∀ (c : ℝ) (x : E), (c • (1 : E →L[ℝ] E)) x = c • x := fun c x => rfl
  have pos : ∀ {X : E →L[ℝ] E}, 0 ≤ X → ∀ x, 0 ≤ ⟪X x, x⟫ := fun a x => by
    have := form_of_le a x
    rw [real_inner_comm]; simpa using this
  have top : ∀ {X : E →L[ℝ] E}, X ≤ (3 / 2 : ℝ) • 1 → ∀ x, ⟪X x, x⟫ ≤ 3 / 2 * ‖x‖ ^ 2 := fun b x => by
    have := form_of_le b x
    rwa [one, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm] at this
  have s₁ := sym_of_nonneg a₁
  have s₂ := sym_of_nonneg a₂
  have sc : ∀ (c : ℝ) (x y : E), ⟪(c • (1 : E →L[ℝ] E)) x, y⟫ = ⟪x, (c • (1 : E →L[ℝ] E)) y⟫ := fun c x y => by
    rw [one, one, real_inner_smul_left, real_inner_smul_right]
  constructor
  · refine le_of_form (sc _) (damping_sym s₁ s₂) fun v => ?_
    rw [one, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm, damping_form s₁ s₂]
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have n : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.mpr hv; positivity
    have q₁ := DampCov.cs s₁ (pos a₁) (top b₁) (by norm_num) v
    have q₂ := DampCov.cs s₂ (pos a₂) (top b₂) (by norm_num) v
    have p₁ := pos a₁ v
    have p₂ := pos a₂ v
    have t₁ := top b₁ v
    have t₂ := top b₂ v
    have par : ‖X₁ v - X₂ v‖ ^ 2 + ‖X₁ v + X₂ v‖ ^ 2 = 2 * ‖X₁ v‖ ^ 2 + 2 * ‖X₂ v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    have cs : (⟪X₁ v, v⟫ + ⟪X₂ v, v⟫) ^ 2 ≤ ‖X₁ v + X₂ v‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [← inner_add_left, ← mul_pow, ← sq_abs ⟪X₁ v + X₂ v, v⟫]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    obtain ⟨s, hs⟩ : ∃ s, s = ⟪X₁ v, v⟫ + ⟪X₂ v, v⟫ := ⟨_, rfl⟩
    rw [← hs] at cs ⊢
    have s3 : s ≤ 3 * ‖v‖ ^ 2 := by rw [hs]; linarith
    have key : 0 ≤ (24 * ‖v‖ ^ 2 - 11 * s + ‖X₁ v + X₂ v‖ ^ 2) * ‖v‖ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr s3) (by linarith : 0 ≤ 8 * ‖v‖ ^ 2 - s)]
    have := nonneg_of_mul_nonneg_left key n
    linarith
  · refine le_of_form (damping_sym s₁ s₂) (fun x y => rfl) fun v => ?_
    rw [real_inner_comm, damping_form s₁ s₂]
    change _ ≤ ⟪v, v⟫
    rw [real_inner_self_eq_norm_sq]
    linarith [pos a₁ v, pos a₂ v, sq_nonneg ‖X₁ v - X₂ v‖]

section

variable {J : Type*} [Fintype J]

omit [FiniteDimensional ℝ E] in
theorem halfCov_sym (h : ℝ) (g : J → E) (x y : E) : ⟪halfCov h g x, y⟫ = ⟪x, halfCov h g y⟫ := by
  rw [halfCov_eq]
  change ⟪(1 / 2 : ℝ) • AlgoTwo.est h g x, y⟫ = ⟪x, (1 / 2 : ℝ) • AlgoTwo.est h g y⟫
  rw [real_inner_smul_left, real_inner_smul_right, AlgoTwo.est_sym]

omit [FiniteDimensional ℝ E] in
theorem halfCov_nonneg (h : ℝ) (g : J → E) (x : E) : 0 ≤ ⟪halfCov h g x, x⟫ := by
  rw [halfCov_eq]
  change 0 ≤ ⟪(1 / 2 : ℝ) • AlgoTwo.est h g x, x⟫
  rw [real_inner_smul_left]
  exact mul_nonneg (by norm_num) (AlgoTwo.est_nonneg h g x)

/-- The eigenvalues of `X̂` lie between `0` and `3/2`. -/
theorem cut_bounds {X : E →L[ℝ] E} (sX : ∀ x y, ⟪X x, y⟫ = ⟪x, X y⟫) (X0 : ∀ x, 0 ≤ ⟪X x, x⟫) :
    0 ≤ cut X ∧ cut X ≤ (3 / 2 : ℝ) • 1 := by
  have s : ∀ x y, ⟪cut X x, y⟫ = ⟪x, cut X y⟫ := CutRule.diag_sym _ _
  have ev0 : ∀ i, 0 ≤ min (AlgoTwo.ev X i) (3 / 2) := fun i => le_min (AlgoTwo.ev_nonneg sX X0 i) (by norm_num)
  constructor
  · refine le_of_form (fun x y => by simp) s fun x => ?_
    have : 0 ≤ ⟪cut X x, x⟫ := by
      rw [cut_eq, CutSharp.cutm, CutRule.diag_form]; exact sum_nonneg fun i _ => mul_nonneg (ev0 i) (sq_nonneg _)
    rw [real_inner_comm] at this; simpa using this
  · refine le_of_form s (fun x y => ?_) fun x => ?_
    · change ⟪(3 / 2 : ℝ) • x, y⟫ = ⟪x, (3 / 2 : ℝ) • y⟫
      rw [real_inner_smul_left, real_inner_smul_right]
    · have : ⟪cut X x, x⟫ ≤ 3 / 2 * ‖x‖ ^ 2 := CutRule.diag_le _ (fun i => min_le_right _ _) x
      change _ ≤ ⟪x, (3 / 2 : ℝ) • x⟫
      rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]

/-- **The damping matrix `K` of the algorithm**, for every batch and every step size. All its eigenvalues lie between `1/4` and `1`. It
never reverses a velocity, because `v · K v ≥ |v|²/4`, and it never lengthens one. -/
theorem friction_eigenvalues (h : ℝ) (g₁ g₂ : J → E) {K : E →L[ℝ] E}
    (hK : K = damping (cut (halfCov h g₁)) (cut (halfCov h g₂))) :
    (∀ (l : ℝ) (e : E), e ≠ 0 → K e = l • e → 1 / 4 ≤ l ∧ l ≤ 1) ∧ ∀ v, 1 / 4 * ‖v‖ ^ 2 ≤ ⟪v, K v⟫ ∧ ‖K v‖ ≤ ‖v‖ := by
  obtain ⟨a₁, b₁⟩ := cut_bounds (halfCov_sym h g₁) (halfCov_nonneg h g₁)
  obtain ⟨a₂, b₂⟩ := cut_bounds (halfCov_sym h g₂) (halfCov_nonneg h g₂)
  obtain ⟨lo, hi⟩ := friction_bounds a₁ b₁ a₂ b₂
  rw [← hK] at lo hi
  have low : ∀ v, 1 / 4 * ‖v‖ ^ 2 ≤ ⟪v, K v⟫ := fun v => by
    have : ⟪v, (1 / 4 : ℝ) • v⟫ ≤ ⟪v, K v⟫ := form_of_le lo v
    rwa [real_inner_smul_right, real_inner_self_eq_norm_sq] at this
  have high : ∀ v, ⟪v, K v⟫ ≤ ‖v‖ ^ 2 := fun v => by
    have : ⟪v, K v⟫ ≤ ⟪v, v⟫ := form_of_le hi v
    rwa [real_inner_self_eq_norm_sq] at this
  refine ⟨fun l e e0 he => ?_, fun v => ⟨low v, ?_⟩⟩
  · have n : 0 < ‖e‖ ^ 2 := by have := norm_pos_iff.mpr e0; positivity
    have a := low e
    have b := high e
    rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq] at a b
    exact ⟨le_of_mul_le_mul_right a n, le_of_mul_le_mul_right (by linarith) n⟩
  · have sK : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫ := by rw [hK]; exact damping_sym (sym_of_nonneg a₁) (sym_of_nonneg a₂)
    have c := DampCov.cs sK (fun x => by rw [real_inner_comm]; linarith [low x, sq_nonneg ‖x‖])
      (fun x => by rw [real_inner_comm, one_mul]; exact high x) one_pos v
    rw [one_mul, real_inner_comm] at c
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (c.trans (high v))

end

end RTS.Paper.Thermostat
