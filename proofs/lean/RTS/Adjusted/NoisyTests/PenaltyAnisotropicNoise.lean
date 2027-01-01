import RTS.Adjusted.NoisyTests.PenaltyEveryProposal

/-!
# Penalty tests under anisotropic gradient noise (paper: `prop:f-batch-tests`, part (ii), for noise of any covariance)

The per-datum score noise has the covariance `σ₁² C` with `C = diag c` in its principal axes and `tr C = D`. A batch of size `B` then estimates
the log ratio of a move `Δ` with variance at least `σ₁² ∑ⱼ cⱼ Δⱼ² / B`. The bound of `prop:f-batch-tests`(ii) holds with the same constant for the
direction that moves least among those that carry noise. Rank-deficient noise (`N < D`) is the case where some `cⱼ` vanish.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.TextCleanPenalty

open TestChain AnyProposal

variable {D : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin D)

/-- The squared length of a move in the metric of the noise. -/
noncomputable def len (c : Fin D → ℝ) (z : Eu × Eu) : ℝ := ∑ j, c j * (z.2 j - z.1 j) ^ 2

theorem len_nonneg {c : Fin D → ℝ} (c0 : ∀ j, 0 ≤ c j) (z : Eu × Eu) : 0 ≤ len c z :=
  Finset.sum_nonneg fun j _ => mul_nonneg (c0 j) (sq_nonneg _)

theorem len_swap (c : Fin D → ℝ) (z : Eu × Eu) : len c z.swap = len c z := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Prod.fst_swap, Prod.snd_swap]; ring

/-- Isotropic noise is the case `c = 1`. -/
theorem len_one (z : Eu × Eu) : len (fun _ => 1) z = ‖z.2 - z.1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ => by rw [one_mul, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

@[fun_prop] theorem measurable_len (c : Fin D → ℝ) : Measurable (len c) := by unfold len; fun_prop

variable {q : Kernel (EuclideanSpace ℝ (Fin D)) (EuclideanSpace ℝ (Fin D))} [IsMarkovKernel q]
  {A : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) → ℝ≥0∞} {hA : Measurable A}
  {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]

theorem sum_weighted {c : Fin D → ℝ} (c0 : ∀ j, 0 ≤ c j) (A1 : ∀ z, A z ≤ 1) :
    ∑ j, ENNReal.ofReal (c j) * ejump (mh q A hA) μ j = ∫⁻ z, ENNReal.ofReal (len c z) * A z ∂(μ ⊗ₘ q) := by
  unfold ejump
  have e : ∀ j, ENNReal.ofReal (c j) * ∫⁻ z, ENNReal.ofReal ((z.2 j - z.1 j) ^ 2) ∂(μ ⊗ₘ mh q A hA) =
      ∫⁻ z, ENNReal.ofReal (c j * (z.2 j - z.1 j) ^ 2) ∂(μ ⊗ₘ mh q A hA) := fun j => by
    rw [← lintegral_const_mul _ (by fun_prop)]
    exact lintegral_congr fun z => (ENNReal.ofReal_mul (c0 j)).symm
  simp only [e]
  rw [← lintegral_finsetSum _ fun j _ => by fun_prop]
  have s : ∀ z : Eu × Eu, ∑ j, ENNReal.ofReal (c j * (z.2 j - z.1 j) ^ 2) = ENNReal.ofReal (len c z) := fun z =>
    (ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (c0 j) (sq_nonneg _)).symm
  simp only [s]
  rw [lintegral_step A1 (g := fun z : Eu × Eu => ENNReal.ofReal (len c z)) (by fun_prop)]
  refine lintegral_congr fun z => ?_
  have z0 : len c (z.1, z.1) = 0 := Finset.sum_eq_zero fun j _ => by simp
  simp [z0, mul_comm]

/-- Weights with sum `D`: the direction that moves least among those with a positive weight has at most a share `1/D` of the weighted sum. -/
theorem share {c : Fin D → ℝ} (c0 : ∀ j, 0 ≤ c j) (cD : ∑ j, c j = D) {J : Fin D → ℝ≥0∞} {i : Fin D} (hmin : ∀ j, c j ≠ 0 → J i ≤ J j) :
    (D : ℝ≥0∞) * J i ≤ ∑ j, ENNReal.ofReal (c j) * J j := by
  rw [← ENNReal.ofReal_natCast, ← cD, ENNReal.ofReal_sum_of_nonneg fun j _ => c0 j, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : c j = 0
  · simp [h]
  · exact mul_le_mul' le_rfl (hmin j h)

/-- `prop:f-batch-tests`(ii) for the penalty test with noise of covariance `σ₁² diag c` with `∑ⱼ cⱼ = D`,
for every proposal kernel `q` and every target `μ` on `ℝ^D`. -/
theorem penalty {T : Set (Eu × Eu)}
    (hT : MeasurableSet T) (hTs : ∀ z, z.swap ∈ T ↔ z ∈ T) {Λ : Eu × Eu → ℝ}
    (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) {s : Eu × Eu → ℝ≥0} (hs : Measurable s)
    (hsw : ∀ z, s z.swap = s z) {B : Eu × Eu → ℝ} (mB : Measurable B) (B0 : ∀ z, 0 ≤ B z) (iB : Integrable B (μ ⊗ₘ q))
    {σ2 : ℝ} (σ0 : 0 < σ2) {c : Fin D → ℝ} (c0 : ∀ j, 0 ≤ c j) (cD : ∑ j, c j = D)
    (hn : ∀ z, σ2 * len c z ≤ (s z : ℝ) ^ 2 * B z) :
    ∃ w κ : ℝ, 0 < w ∧ 4 * Tuning.Phi (-w / 2) = w * Tuning.phi (w / 2) ∧ κ = 2 * w ^ 2 * Tuning.Phi (-w / 2) ∧ 0 < κ ∧
    (mh q _ (measurable_pen hT hs hΛ.measW)).IsReversible μ ∧
    ∀ i, (∀ j, c j ≠ 0 → ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i ≤ ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ j) →
    ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i ≤ ENNReal.ofReal (κ * (∫ z, B z ∂(μ ⊗ₘ q)) / (D * σ2)) ∧
    (Var[fun x : Eu => x i; μ] = 1 → ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu}
      (_ : ReversibleChain.Chain Q ℱ (mh q _ (measurable_pen hT hs hΛ.measW)) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      0 < (ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i).toReal ∧
      (4 - (ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i).toReal) * (D * σ2) / κ ≤ avar * (∫ z, B z ∂(μ ⊗ₘ q)) ∧
        4 / κ * (D * σ2) - (∫ z, B z ∂(μ ⊗ₘ q)) ≤
          (4 - (ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i).toReal) * (D * σ2) / κ) := by
  obtain ⟨w, w0, hw, κ0, hκ⟩ := Penalty.kappa
  have hr := reversible_on (hA := measurable_pen hT hs hΛ.measW) hT hΛ (pen_le_one s)
    (fun z hz => Set.indicator_of_notMem hz _) (pen_balance hTs hΛ.odd hsw)
  have := isMarkov_mh (q := q) (hA := measurable_pen hT hs hΛ.measW) (pen_le_one s)
  refine ⟨w, _, w0, hw, rfl, κ0, hr, fun i hmin => ?_⟩
  have D0 : 0 < (D : ℝ) := by exact_mod_cast i.pos
  have tot := total_le hT hΛ hs hsw (fun _ => le_rfl) (by fun_prop) (len_swap c) mB B0 iB σ0 hn hκ
  rw [← sum_weighted (hA := measurable_pen hT hs hΛ.measW) c0 (pen_le_one s)] at tot
  have b1 := least_le D0 σ0 κ0.le (by rw [ENNReal.ofReal_natCast]; exact share c0 cD hmin) tot
  exact ⟨b1, fun hv Ω m0 Q _ ℱ x C avar hl => cost_one hr (by positivity) κ0 (integral_nonneg B0) b1 hv C hl⟩

/-- The noise of a mini-batch in a model with `N ≤ D` data: `k` directions with the weight `D/k` and all others silent. -/
theorem weights_low_rank {k : ℕ} (hk : 0 < k) (I : Finset (Fin D)) (hI : I.card = k) :
    (∀ j, 0 ≤ (if j ∈ I then (D : ℝ) / k else 0)) ∧ ∑ j, (if j ∈ I then (D : ℝ) / k else 0) = D := by
  refine ⟨fun j => by split_ifs <;> positivity, ?_⟩
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hI, nsmul_eq_mul]
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

end RTS.TextCleanPenalty
