import RTS.Accuracy.Blocks.BlockAverages

/-!
# Two groups of parameters with their own data (an example for `cor:blocks`)

The parameters in the block `K` have the data points `ι₁`, the other parameters have the data points `ι₂`, and the prior is Gaussian with
precision `lam`. The posterior is a product, but the batches are drawn from all data points, so the errors of the scores couple the two
groups. `groups`: for log-concave likelihoods with bounded scores in the block, Algorithm 2 satisfies `BlockExplicit` with the constant
`max (√2 / γ) (1 / √lam)`, whatever the number of the other parameters and their data. The likelihood of the other group only needs bounded
scores, so its posterior may have several modes. `logistic_groups` is the case of logistic regression in both groups.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.BlkEx

open StepExpansion ExplAlgo BatchVar TavgCor CutSharp HypoGrad HypoSize BlkGeom BlkSize BlkAvg
open LogisticBias (err full one loss)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section one_group
variable {ι : Type*} [Fintype ι]

/-- **Bounded scores and a Gaussian prior** satisfy the hypotheses on the other factor, also if the posterior has several modes. -/
theorem pot_bounded {l : ι → E → ℝ} {r : ι → E → E} (hl : ∀ i, ContDiff ℝ ∞ (l i)) (hr : ∀ i, BD (r i))
    (gr : ∀ i x w, fderiv ℝ (l i) x w = -⟪r i x, w⟫) {lam : ℝ} (l0 : 0 < lam) :
    Pot (fun x => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) (full r lam) := by
  have bR : BD fun x => ∑ i, r i x := BD.sum (s := univ) fun i _ => hr i
  obtain ⟨C, C0, hC⟩ := bR.bound
  refine ⟨(full_grad hl gr lam).1, (full_grad hl gr lam).2, LogisticBias.force bR lam, lam / 2, C ^ 2 / (2 * lam), by positivity,
    fun x => ?_⟩
  have a : ⟪x, ∑ i, r i x⟫ ≤ ‖x‖ * C := (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))
  rw [full, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have b : ‖x‖ * C ≤ lam / 2 * ‖x‖ ^ 2 + C ^ 2 / (2 * lam) := by
    have : lam / 2 * ‖x‖ ^ 2 + C ^ 2 / (2 * lam) - ‖x‖ * C = (lam * ‖x‖ - C) ^ 2 / (2 * lam) := by field_simp; ring
    have : 0 ≤ (lam * ‖x‖ - C) ^ 2 / (2 * lam) := by positivity
    linarith
  linarith

end one_group

variable {K : Submodule ℝ E} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

omit [Fintype ι₁] [Fintype ι₂] in
/-- The scores of the data points of both groups on the whole space. -/
noncomputable def two (r₁ : ι₁ → K → K) (r₂ : ι₂ → Kᗮ → Kᗮ) : ι₁ ⊕ ι₂ → E → E
  | .inl i => fun x => (r₁ i (K.orthogonalProjectionOnto x) : E)
  | .inr j => fun x => (r₂ j (Kᗮ.orthogonalProjectionOnto x) : E)

/-- The full score is the score of the product. -/
theorem full_two (r₁ : ι₁ → K → K) (r₂ : ι₂ → Kᗮ → Kᗮ) (lam : ℝ) (x : E) :
    full (two r₁ r₂) lam x = AnisoCollapse.score K (full r₁ lam) (full r₂ lam) x := by
  have e : lam • x = lam • (K.orthogonalProjectionOnto x : E) + lam • (Kᗮ.orthogonalProjectionOnto x : E) := by
    rw [← smul_add]; congr 1; exact (Submodule.starProjection_add_starProjection_orthogonal x).symm
  rw [full, Fintype.sum_sum_type, e]
  simp only [two, AnisoCollapse.score, full, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul]
  abel

omit [Fintype ι₁] [Fintype ι₂] in
theorem bd_two {r₁ : ι₁ → K → K} {r₂ : ι₂ → Kᗮ → Kᗮ} (h1 : ∀ i, BD (r₁ i)) (h2 : ∀ j, BD (r₂ j)) : ∀ i, BD (two r₁ r₂ i) := by
  have c : ∀ (V : Submodule ℝ E) {g : V → V}, BD g → BD fun x : E => ((g (V.orthogonalProjectionOnto x) : V) : E) := fun V g h => by
    refine BD.clm (f := fun x : E => g (V.orthogonalProjectionOnto x)) ⟨h.1.comp V.orthogonalProjectionOnto.contDiff, fun k => ?_⟩ V.subtypeL
    obtain ⟨C, hC⟩ := h.2 k
    exact ⟨C, fun x => (it_lift _ V.orthogonalProjectionOnto_norm_le h.1 k x).trans (hC _)⟩
  rintro (i | j)
  · exact c K (h1 i)
  · exact c Kᗮ (h2 j)

variable [MeasurableSpace E] [BorelSpace E] {J : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace (J → ι₁ ⊕ ι₂)]
  [MeasurableSingletonClass ((J → ι₁ ⊕ ι₂) × (J → ι₁ ⊕ ι₂))] {γ κ lam : ℝ}

/-- **Two groups of parameters with their own data.** The batches are drawn from all data points with equal probabilities. The score that
Algorithm 2 computes from the data point `i` is `n (two r₁ r₂ i x) - lam x` with the number `n` of all data points. The constant contains
the friction and the precision of the prior only. -/
theorem groups [Nonempty (ι₁ ⊕ ι₂)] {l₁ : ι₁ → K → ℝ} {r₁ : ι₁ → K → K} (hl₁ : ∀ i, ContDiff ℝ ∞ (l₁ i)) (hr₁ : ∀ i, BD (r₁ i))
    (gr₁ : ∀ i x w, fderiv ℝ (l₁ i) x w = -⟪r₁ i x, w⟫) (cc₁ : ∀ i x w, 0 ≤ -⟪fderiv ℝ (r₁ i) x w, w⟫)
    {l₂ : ι₂ → Kᗮ → ℝ} {r₂ : ι₂ → Kᗮ → Kᗮ} (hl₂ : ∀ j, ContDiff ℝ ∞ (l₂ j)) (hr₂ : ∀ j, BD (r₂ j))
    (gr₂ : ∀ j x w, fderiv ℝ (l₂ j) x w = -⟪r₂ j x, w⟫) (l0 : 0 < lam) (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) :
    ∃ (ν : Measure ((J → ι₁ ⊕ ι₂) × (J → ι₁ ⊕ ι₂))) (_ : IsProbabilityMeasure ν),
      (∀ b, ν.real {b} = pp (pr fun _ : ι₁ ⊕ ι₂ => (Fintype.card (ι₁ ⊕ ι₂) : ℝ)⁻¹) b) ∧
      (∀ i x, AnisoCollapse.score K (full r₁ lam) (full r₂ lam) x + err (two r₁ r₂) i x =
        (Fintype.card (ι₁ ⊕ ι₂) : ℝ) • two r₁ r₂ i x - lam • x) ∧
      BlockExplicit.{w} (J := J) K ν κ γ (fun _ => (Fintype.card (ι₁ ⊕ ι₂) : ℝ)⁻¹)
        (join K (fun x => ∑ i, l₁ i x + lam / 2 * ‖x‖ ^ 2) fun x => ∑ j, l₂ j x + lam / 2 * ‖x‖ ^ 2)
        (AnisoCollapse.score K (full r₁ lam) (full r₂ lam)) (err (two r₁ r₂))
        (fun x => ∑ i, l₁ i x + lam / 2 * ‖x‖ ^ 2) (full r₁ lam) (max (√2 / γ) (1 / √lam)) := by
  have N0 : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have w0 : ∀ _ : ι₁ ⊕ ι₂, 0 ≤ (Fintype.card (ι₁ ⊕ ι₂) : ℝ)⁻¹ := fun _ => by positivity
  have w1 : ∑ _ : ι₁ ⊕ ι₂, (Fintype.card (ι₁ ⊕ ι₂) : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ N0]
  have hr := bd_two hr₁ hr₂
  have bP : BD fun x => ∑ i, two r₁ r₂ i x := BD.sum fun i _ => hr i
  have bξ : ∀ i, BD (err (two r₁ r₂) i) := fun i => ((hr i).smul _).sub bP
  have mz : ∀ x, ∑ i, (Fintype.card (ι₁ ⊕ ι₂) : ℝ)⁻¹ • err (two r₁ r₂) i x = 0 := fun x => by
    simp only [err, ← smul_sum, smul_sub, sum_sub_distrib, sum_const, card_univ]
    rw [smul_smul, inv_mul_cancel₀ N0, one_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ N0, one_smul, sub_self]
  have pp0 : ∀ b : (J → ι₁ ⊕ ι₂) × (J → ι₁ ⊕ ι₂), 0 ≤ pp (pr fun _ : ι₁ ⊕ ι₂ => (Fintype.card (ι₁ ⊕ ι₂) : ℝ)⁻¹) b := fun b =>
    mul_nonneg (prod_nonneg fun j _ => w0 (b.1 j)) (prod_nonneg fun j _ => w0 (b.2 j))
  have pr1 : ∑ β : J → ι₁ ⊕ ι₂, pr (fun _ : ι₁ ⊕ ι₂ => (Fintype.card (ι₁ ⊕ ι₂) : ℝ)⁻¹) β = 1 := pr_sum w1
  have pp1 : ∑ b : (J → ι₁ ⊕ ι₂) × (J → ι₁ ⊕ ι₂), pp (pr fun _ : ι₁ ⊕ ι₂ => (Fintype.card (ι₁ ⊕ ι₂) : ℝ)⁻¹) b = 1 := by
    simp only [pp, Fintype.sum_prod_type, ← mul_sum, pr1, mul_one]
  obtain ⟨ν, hν, h⟩ := law_batch pp0 pp1
  refine ⟨ν, hν, h, fun i x => ?_, ?_⟩
  · rw [← full_two, ← LogisticBias.one_eq]; rfl
  · rw [← Cg_low l0 γ0]
    exact block_explicit_target (concave_target hl₁ hr₁ gr₁ cc₁ l0) (pot_bounded hl₂ hr₂ gr₂ l0) γ0 κ0 hN w0 w1 bξ mz h

/-- **Logistic regression in both groups.** The time per independent draw for a function of the first group is at most
`max (4 / γ) (2 γ / lam)` by `TavgCor.tau_low`, whatever the data and the number of the other parameters. -/
theorem logistic_groups [Nonempty (ι₁ ⊕ ι₂)] (a₁ : ι₁ → K) (y₁ : ι₁ → ℝ) (a₂ : ι₂ → Kᗮ) (y₂ : ι₂ → ℝ) (l0 : 0 < lam) (γ0 : 0 < γ)
    (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) :
    ∃ (ν : Measure ((J → ι₁ ⊕ ι₂) × (J → ι₁ ⊕ ι₂))) (_ : IsProbabilityMeasure ν),
      BlockExplicit.{w} (J := J) K ν κ γ (fun _ => (Fintype.card (ι₁ ⊕ ι₂) : ℝ)⁻¹)
        (join K (fun x => ∑ i, log (1 + exp (-(y₁ i * ⟪a₁ i, x⟫))) + lam / 2 * ‖x‖ ^ 2)
          fun x => ∑ j, log (1 + exp (-(y₂ j * ⟪a₂ j, x⟫))) + lam / 2 * ‖x‖ ^ 2)
        (AnisoCollapse.score K (full (fun i => LogisticBias.score (a₁ i) (y₁ i)) lam) (full (fun j => LogisticBias.score (a₂ j) (y₂ j)) lam))
        (err (two (fun i => LogisticBias.score (a₁ i) (y₁ i)) fun j => LogisticBias.score (a₂ j) (y₂ j)))
        (fun x => ∑ i, log (1 + exp (-(y₁ i * ⟪a₁ i, x⟫))) + lam / 2 * ‖x‖ ^ 2) (full (fun i => LogisticBias.score (a₁ i) (y₁ i)) lam)
        (max (√2 / γ) (1 / √lam)) := by
  obtain ⟨ν, hν, -, -, h⟩ := groups.{w} (K := K) (J := J) (l₁ := fun i => loss (a₁ i) (y₁ i)) (l₂ := fun j => loss (a₂ j) (y₂ j))
    (fun i => LogisticBias.loss_smooth _ _) (fun i => LogisticBias.score_bd _ _) (fun i => LogisticBias.loss_grad _ _)
    (fun i x w => logistic_concave _ _ x w) (fun i => LogisticBias.loss_smooth _ _) (fun i => LogisticBias.score_bd _ _)
    (fun i => LogisticBias.loss_grad _ _) l0 γ0 κ0 hN
  exact ⟨ν, hν, h⟩

end RTS.BlkEx
