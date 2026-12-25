import RTS.Adjusted.NoisyTests.PenaltyEveryProposal

/-!
# Penalty tests under anisotropic gradient noise
(paper: `tab:synthesis`, row of the penalty test, last column)

The per-datum score noise has the covariance `σ₁² C` with `C = diag c` in its principal axes and `tr C = D`. A batch of size `B` then estimates
the log ratio of a move `Δ` with variance at least `σ₁² ∑ⱼ cⱼ Δⱼ² / B`. The bound of `prop:penalty` holds with the same constant for the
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

/-- `prop:penalty` for noise of covariance `σ₁² diag c` with `∑ⱼ cⱼ = D`, for every proposal kernel `q` and every target `μ` on `ℝ^D`. -/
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
  obtain ⟨w, w0, hw, hκ⟩ := Penalty.kappa
  have κ0 : 0 < 2 * w ^ 2 * Tuning.Phi (-w / 2) := by
    have : 0 < Tuning.phi (w / 2) := Tuning.phi_pos _
    have : 0 < Tuning.Phi (-w / 2) := by nlinarith [mul_pos w0 this]
    positivity
  set κ := 2 * w ^ 2 * Tuning.Phi (-w / 2) with hκdef
  have hr := reversible (hA := measurable_pen hT hs hΛ.measW) hT hΛ (pen_le_one s)
    (fun z hz => Set.indicator_of_notMem hz _) (pen_balance hTs hΛ.odd hsw)
  refine ⟨w, κ, w0, hw, rfl, κ0, hr, fun i hmin => ?_⟩
  set EB := ∫ z, B z ∂(μ ⊗ₘ q) with hEB
  have E0 : 0 ≤ EB := integral_nonneg B0
  have D0 : 0 < (D : ℝ) := by exact_mod_cast i.pos
  have := isMarkov_mh (q := q) (hA := measurable_pen hT hs hΛ.measW) (pen_le_one s)
  have hi : (mh q _ (measurable_pen hT hs hΛ.measW)).Invariant μ := hr.invariant
  -- the weighted total jump
  have tot : ENNReal.ofReal σ2 * ∑ j, ENNReal.ofReal (c j) * ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ j ≤
      ENNReal.ofReal κ * ENNReal.ofReal EB := by
    rw [sum_weighted c0 (pen_le_one s), hEB, ofReal_integral_eq_lintegral_ofReal iB (.of_forall B0)]
    have t := Penalty.total_jump_le hΛ hs hsw (r2 := fun z => ENNReal.ofReal (len c z)) (by fun_prop)
      (fun z => by rw [len_swap]) (B := fun z => ENNReal.ofReal (B z)) (by fun_prop)
      (σ2 := ENNReal.ofReal σ2) (by simpa using σ0) ENNReal.ofReal_ne_top
      (fun z => by
        rw [← ENNReal.ofReal_mul σ0.le, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (s z).coe_nonneg,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hn z)) hκ
    refine le_trans (le_of_eq ?_) (t.trans (mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)))
    rw [← lintegral_off hT fun z hz => by rw [pen, Set.indicator_of_notMem hz, mul_zero]]
    congr 1
    refine setLIntegral_congr_fun hT fun z hz => ?_
    simp only [pen, Set.indicator_of_mem hz]
  have b1 : ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i ≤ ENNReal.ofReal (κ * EB / (D * σ2)) := by
    have h : ENNReal.ofReal (D * σ2) * ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i ≤ ENNReal.ofReal (κ * EB) := by
      rw [ENNReal.ofReal_mul D0.le, ENNReal.ofReal_natCast, ENNReal.ofReal_mul κ0.le]
      calc _ = ENNReal.ofReal σ2 * (D * ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i) := by ring
        _ ≤ _ := (mul_le_mul' le_rfl (share c0 cD hmin)).trans tot
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
      (.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h
  -- the cost: apply the isotropic step to the bound on the jump of direction `i`
  refine ⟨b1, fun hv Ω m0 Q _ ℱ x C avar hA' => ?_⟩
  have hx : MemLp (fun x : Eu => x i) 2 μ := by
    by_contra h
    rw [variance_of_not_memLp (by fun_prop) h] at hv
    exact zero_ne_one hv
  have eJ : (ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i).toReal = jump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i := by
    rw [ejump, jump, integral_eq_lintegral_of_nonneg_ae (.of_forall fun z => sq_nonneg _) (by fun_prop)]
  have b2 : jump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i ≤ κ * EB / (D * σ2) := by
    rw [← eJ]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) b1
  rw [eJ]
  obtain ⟨Jp, h1⟩ := ReversibleChain.ess C hi hr hx (by rw [hv]; exact one_pos)
    (J := jump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i) rfl hA'
  rw [hv, one_mul, mul_one] at h1
  have J4 : jump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i ≤ 4 := by
    rw [jump, ReversibleChain.sq_jump hi hx, ReversibleChain.norm_cen, hv]
    have := abs_real_inner_le_norm (ReversibleChain.cen hx) (ReversibleChain.op hi (ReversibleChain.cen hx))
    have n1 := ReversibleChain.norm_op hi (ReversibleChain.cen hx)
    have n2 := ReversibleChain.norm_cen hx
    rw [hv] at n2
    have n3 : ‖ReversibleChain.cen hx‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg (ReversibleChain.cen hx)), n2, Real.sqrt_one]
    rw [n3, one_mul] at this
    rw [n3] at n1
    linarith [neg_abs_le ⟪ReversibleChain.cen hx, ReversibleChain.op hi (ReversibleChain.cen hx)⟫]
  obtain ⟨c1, c2⟩ := Penalty.cost_ge Jp J4 κ0 (by positivity : (0:ℝ) < D * σ2) b2
  exact ⟨Jp, c1.trans (mul_le_mul_of_nonneg_right h1 E0), c2⟩

/-- The noise of a mini-batch in a model with `N ≤ D` data: `k` directions with the weight `D/k` and all others silent. -/
theorem weights_low_rank {k : ℕ} (hk : 0 < k) (I : Finset (Fin D)) (hI : I.card = k) :
    (∀ j, 0 ≤ (if j ∈ I then (D : ℝ) / k else 0)) ∧ ∑ j, (if j ∈ I then (D : ℝ) / k else 0) = D := by
  refine ⟨fun j => by split_ifs <;> positivity, ?_⟩
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hI, nsmul_eq_mul]
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

end RTS.TextCleanPenalty
