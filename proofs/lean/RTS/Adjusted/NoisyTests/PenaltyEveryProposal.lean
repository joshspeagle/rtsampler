import RTS.Adjusted.NoisyTests.NoisyTestChain
import RTS.Basics.Metropolis.ProposalLogRatio

/-!
# Noisy accept tests for every proposal kernel and every target
(paper: `prop:penalty`, `prop:any-rule`)

`T` is a swap-invariant set of proposed pairs on which the log ratio `Λ` exists (`LogRatio.exists_logRatio`
supplies both for every `μ` and `q`). Proposals outside `T` are rejected. The target needs no moments and the
batch size `B` need not be symmetric.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.AnyProposal

open TestChain

variable {X : Type*} [MeasurableSpace X]

theorem lintegral_off {ν : Measure X} {T : Set X} (hT : MeasurableSet T) {f : X → ℝ≥0∞} (h : ∀ z, z ∉ T → f z = 0) :
    ∫⁻ z, f z ∂ν.restrict T = ∫⁻ z, f z ∂ν := by
  rw [← lintegral_indicator hT]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ T
  · rw [Set.indicator_of_mem hz]
  · rw [Set.indicator_of_notMem hz, h z hz]

variable {q : Kernel X X} [IsMarkovKernel q] {A : X × X → ℝ≥0∞} {hA : Measurable A} {μ : Measure X} [IsProbabilityMeasure μ]
  {T : Set (X × X)} {Λ : X × X → ℝ}

/-- Detailed balance on `T` and rejection outside `T` make the chain reversible. -/
theorem reversible (hT : MeasurableSet T) (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) (A1 : ∀ z, A z ≤ 1)
    (A0 : ∀ z, z ∉ T → A z = 0) (hdb : ∀ z, A z.swap * ENNReal.ofReal (exp (-Λ z)) = A z) : (mh q A hA).IsReversible μ := by
  have := isMarkov_mh (q := q) (hA := hA) A1
  have key : ∀ S R, MeasurableSet S → MeasurableSet R → ∫⁻ x in S, mh q A hA x R ∂μ =
      ∫⁻ z, (A z * (S.indicator 1 z.1 * R.indicator 1 z.2) + (1 - A z) * (S.indicator 1 z.1 * R.indicator 1 z.1)) ∂(μ ⊗ₘ q) :=
    fun S R hS hR => by
      have hg : Measurable fun z : X × X => (S.indicator 1 z.1 * R.indicator 1 z.2 : ℝ≥0∞) :=
        ((measurable_one.indicator hS).comp measurable_fst).mul ((measurable_one.indicator hR).comp measurable_snd)
      rw [← lintegral_step (hA := hA) A1 hg, Measure.lintegral_compProd hg, ← lintegral_indicator hS]
      refine lintegral_congr fun x => ?_
      have := lintegral_const_mul (μ := mh q A hA x) (S.indicator 1 x) (measurable_one.indicator hR (β := ℝ≥0∞))
      refine Eq.trans ?_ this.symm
      rw [lintegral_indicator_one hR]
      by_cases h : x ∈ S <;> simp [h]
  intro S R hS hR
  have mI : ∀ {S : Set X}, MeasurableSet S → Measurable (S.indicator (1 : X → ℝ≥0∞)) := fun h => measurable_one.indicator h
  have m1 : ∀ {S R : Set X}, MeasurableSet S → MeasurableSet R →
      Measurable fun z : X × X => A z * (S.indicator 1 z.1 * R.indicator 1 z.2) := fun hS hR =>
    hA.mul (((mI hS).comp measurable_fst).mul ((mI hR).comp measurable_snd))
  have o1 : ∀ {S R : Set X}, ∀ z : X × X, z ∉ T → A z * (S.indicator 1 z.1 * R.indicator 1 z.2) = 0 := fun z hz => by
    rw [A0 z hz, zero_mul]
  rw [key S R hS hR, key R S hR hS, lintegral_add_left (m1 hS hR), lintegral_add_left (m1 hR hS)]
  congr 1
  · have e1 := lintegral_off (ν := μ ⊗ₘ q) hT (f := fun z : X × X => A z * (S.indicator 1 z.1 * R.indicator 1 z.2)) o1
    have e2 := lintegral_off (ν := μ ⊗ₘ q) hT (f := fun z : X × X => A z * (R.indicator 1 z.1 * S.indicator 1 z.2)) o1
    rw [← e1, ← e2, ← hΛ.cov _ (m1 hS hR)]
    refine lintegral_congr fun z => ?_
    rw [Prod.fst_swap, Prod.snd_swap, ← hdb z]; ring
  · refine lintegral_congr fun z => ?_
    rw [mul_comm (S.indicator (1 : X → ℝ≥0∞) z.1)]

/-! ### Squared jumps -/

variable {D : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin D)

/-- Expected squared jump of coordinate `i` per iteration, which may be infinite. -/
noncomputable def ejump (P : Kernel Eu Eu) (μ : Measure Eu) (i : Fin D) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((z.2 i - z.1 i) ^ 2) ∂(μ ⊗ₘ P)

theorem sum_ejump {q : Kernel Eu Eu} [IsMarkovKernel q] {A : Eu × Eu → ℝ≥0∞} {hA : Measurable A} {μ : Measure Eu}
    [IsProbabilityMeasure μ] (A1 : ∀ z, A z ≤ 1) :
    ∑ i, ejump (mh q A hA) μ i = ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) * A z ∂(μ ⊗ₘ q) := by
  unfold ejump
  rw [← lintegral_finsetSum _ fun i _ => by fun_prop]
  simp only [← ofReal_norm_sq]
  rw [lintegral_step A1 (g := fun z : Eu × Eu => ENNReal.ofReal (‖z.2 - z.1‖ ^ 2)) (by fun_prop)]
  refine lintegral_congr fun z => ?_
  simp [mul_comm]

/-- The cost step shared by `prop:penalty` and `prop:any-rule`. -/
theorem cost {q : Kernel Eu Eu} [IsMarkovKernel q] {A : Eu × Eu → ℝ≥0∞} {hA : Measurable A} {μ : Measure Eu}
    [IsProbabilityMeasure μ] (A1 : ∀ z, A z ≤ 1) (hr : (mh q A hA).IsReversible μ)
    {σ2 κ EB : ℝ} (σ0 : 0 < σ2) (κ0 : 0 < κ) (B0 : 0 ≤ EB)
    (hT : ENNReal.ofReal σ2 * ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) * A z ∂(μ ⊗ₘ q) ≤ ENNReal.ofReal κ * ENNReal.ofReal EB)
    {i : Fin D} (hmin : ∀ j, ejump (mh q A hA) μ i ≤ ejump (mh q A hA) μ j) :
    ejump (mh q A hA) μ i ≤ ENNReal.ofReal (κ * EB / (D * σ2)) ∧
    (Var[fun x : Eu => x i; μ] = 1 → ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu} (_ : ReversibleChain.Chain Q ℱ (mh q A hA) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      0 < (ejump (mh q A hA) μ i).toReal ∧
      (4 - (ejump (mh q A hA) μ i).toReal) * (D * σ2) / κ ≤ avar * EB ∧
        4 / κ * (D * σ2) - EB ≤ (4 - (ejump (mh q A hA) μ i).toReal) * (D * σ2) / κ) := by
  have := isMarkov_mh (q := q) (hA := hA) A1
  have hi : (mh q A hA).Invariant μ := hr.invariant
  have D0 : 0 < (D : ℝ) := by exact_mod_cast i.pos
  have b1 : ejump (mh q A hA) μ i ≤ ENNReal.ofReal (κ * EB / (D * σ2)) := by
    rw [← sum_ejump (hA := hA) A1] at hT
    have s := Finset.card_nsmul_le_sum Finset.univ (ejump (mh q A hA) μ) _ fun j _ => hmin j
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
    have h : ENNReal.ofReal (D * σ2) * ejump (mh q A hA) μ i ≤ ENNReal.ofReal (κ * EB) := by
      rw [ENNReal.ofReal_mul D0.le, ENNReal.ofReal_natCast, ENNReal.ofReal_mul κ0.le]
      calc _ = ENNReal.ofReal σ2 * (D * ejump (mh q A hA) μ i) := by ring
        _ ≤ _ := (mul_le_mul' le_rfl s).trans hT
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
      (.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h
  refine ⟨b1, fun hv Ω m0 Q _ ℱ x C avar hA' => ?_⟩
  have hx : MemLp (fun x : Eu => x i) 2 μ := by
    by_contra h
    rw [variance_of_not_memLp (by fun_prop) h] at hv
    exact zero_ne_one hv
  have L1 : MemLp (fun z : Eu × Eu => z.2 i - z.1 i) 2 (μ ⊗ₘ mh q A hA) :=
    (hx.comp_measurePreserving (ReversibleChain.mp_snd hi)).sub (hx.comp_measurePreserving ReversibleChain.mp_fst)
  have eJ : (ejump (mh q A hA) μ i).toReal = jump (mh q A hA) μ i := by
    rw [ejump, jump, integral_eq_lintegral_of_nonneg_ae (.of_forall fun z => sq_nonneg _) (by fun_prop)]
  have b2 : jump (mh q A hA) μ i ≤ κ * EB / (D * σ2) := by
    rw [← eJ]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) b1
  rw [eJ]
  obtain ⟨Jp, h1⟩ := ReversibleChain.ess C hi hr hx (by rw [hv]; exact one_pos) (J := jump (mh q A hA) μ i) rfl hA'
  rw [hv, one_mul, mul_one] at h1
  have J4 : jump (mh q A hA) μ i ≤ 4 := by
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
  exact ⟨Jp, c1.trans (mul_le_mul_of_nonneg_right h1 B0), c2⟩

/-! ### The penalty test -/

/-- Acceptance probability of the penalty test with noise level `s`, zero where the reverse proposal is impossible. -/
noncomputable def pen (T : Set (X × X)) (s : X × X → ℝ≥0) (Λ : X × X → ℝ) : X × X → ℝ≥0∞ :=
  T.indicator fun z => Penalty.accN (s z) (Λ z)

theorem measurable_pen (hT : MeasurableSet T) {s : X × X → ℝ≥0} (hs : Measurable s) (mΛ : Measurable Λ) : Measurable (pen T s Λ) :=
  (Penalty.measurable_accN.comp (hs.coe_nnreal_real.prodMk mΛ)).indicator hT

theorem pen_le_one (s : X × X → ℝ≥0) (z : X × X) : pen T s Λ z ≤ 1 :=
  Set.indicator_le' (fun z _ => accN_le_one _ _) (fun _ _ => zero_le_one) z

theorem pen_balance (hsw : ∀ z, z.swap ∈ T ↔ z ∈ T) (odd : ∀ z : X × X, Λ z.swap = -Λ z) {s : X × X → ℝ≥0}
    (hs : ∀ z, s z.swap = s z) (z : X × X) : pen T s Λ z.swap * ENNReal.ofReal (exp (-Λ z)) = pen T s Λ z := by
  by_cases hz : z ∈ T
  · rw [pen, Set.indicator_of_mem hz, Set.indicator_of_mem ((hsw z).mpr hz), hs, odd]; exact accN_balance _ _
  · rw [pen, Set.indicator_of_notMem hz, Set.indicator_of_notMem fun h => hz ((hsw z).mp h), zero_mul]

/-- `prop:penalty` for every proposal kernel `q` and every target `μ` on `ℝ^D`. -/
theorem penalty {q : Kernel Eu Eu} [IsMarkovKernel q] {μ : Measure Eu} [IsProbabilityMeasure μ] {T : Set (Eu × Eu)}
    (hT : MeasurableSet T) (hTs : ∀ z, z.swap ∈ T ↔ z ∈ T) {Λ : Eu × Eu → ℝ}
    (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) {s : Eu × Eu → ℝ≥0} (hs : Measurable s)
    (hsw : ∀ z, s z.swap = s z) {B : Eu × Eu → ℝ} (mB : Measurable B) (B0 : ∀ z, 0 ≤ B z) (iB : Integrable B (μ ⊗ₘ q))
    {σ2 : ℝ} (σ0 : 0 < σ2) (hn : ∀ z, σ2 * ‖z.2 - z.1‖ ^ 2 ≤ (s z : ℝ) ^ 2 * B z) :
    ∃ w κ : ℝ, 0 < w ∧ 4 * Tuning.Phi (-w / 2) = w * Tuning.phi (w / 2) ∧ κ = 2 * w ^ 2 * Tuning.Phi (-w / 2) ∧ 0 < κ ∧
    (mh q _ (measurable_pen hT hs hΛ.measW)).IsReversible μ ∧
    ∀ i, (∀ j, ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i ≤ ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ j) →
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
  have hr := reversible (hA := measurable_pen hT hs hΛ.measW) hT hΛ (pen_le_one s)
    (fun z hz => Set.indicator_of_notMem hz _) (pen_balance hTs hΛ.odd hsw)
  refine ⟨w, _, w0, hw, rfl, κ0, hr, fun i hmin => ?_⟩
  refine cost (pen_le_one s) hr σ0 κ0 (integral_nonneg B0) ?_ hmin
  rw [ofReal_integral_eq_lintegral_ofReal iB (.of_forall B0)]
  have t := Penalty.total_jump_le hΛ hs hsw (r2 := fun z => ENNReal.ofReal (‖z.2 - z.1‖ ^ 2)) (by fun_prop)
    (fun z => by rw [Prod.fst_swap, Prod.snd_swap, norm_sub_rev]) (B := fun z => ENNReal.ofReal (B z)) (by fun_prop)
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

/-! ### Any rule -/

theorem acc_eq (a : ℝ → ℝ) (v : ℝ≥0) (w : ℝ) (ha : Measurable a) : AnyRule.acc a v w = ∫ ξ, a (w + √v * ξ) ∂gaussianReal 0 1 := by
  have e : gaussianReal w v = (gaussianReal 0 1).map fun ξ => w + √v * ξ := by
    have c : (fun ξ : ℝ => w + √(v : ℝ) * ξ) = (fun y : ℝ => w + y) ∘ fun y : ℝ => √(v : ℝ) * y := rfl
    have m1 : Measurable fun y : ℝ => w + y := by fun_prop
    have m2 : Measurable fun y : ℝ => √(v : ℝ) * y := by fun_prop
    rw [c, ← Measure.map_map m1 m2, gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt v.coe_nonneg]
  rw [AnyRule.acc, e, integral_map (φ := fun ξ : ℝ => w + √(v : ℝ) * ξ) (by fun_prop) ha.aestronglyMeasurable]

theorem measurable_acc {a : ℝ≥0 → ℝ → ℝ} (ha : Measurable (Function.uncurry a)) :
    Measurable fun p : ℝ≥0 × ℝ => AnyRule.acc (a p.1) p.1 p.2 := by
  have h1 : ∀ v, Measurable (a v) := fun v => ha.comp measurable_prodMk_left
  simp only [acc_eq _ _ _ (h1 _)]
  have h3 : Measurable fun z : (ℝ≥0 × ℝ) × ℝ => (z.1.1, z.1.2 + √(z.1.1 : ℝ) * z.2) := by fun_prop
  have h2 : Measurable fun z : (ℝ≥0 × ℝ) × ℝ => a z.1.1 (z.1.2 + √(z.1.1 : ℝ) * z.2) := ha.comp h3
  exact (h2.stronglyMeasurable.integral_prod_right' (ν := gaussianReal 0 1)).measurable

/-- Acceptance probability of the rule `a`, which may depend on the noise variance. -/
noncomputable def rul (T : Set (X × X)) (a : ℝ≥0 → ℝ → ℝ) (v : X × X → ℝ≥0) (Λ : X × X → ℝ) : X × X → ℝ≥0∞ :=
  T.indicator fun z => ENNReal.ofReal (AnyRule.acc (a (v z)) (v z) (Λ z))

theorem measurable_rul (hT : MeasurableSet T) {a : ℝ≥0 → ℝ → ℝ} (ha : Measurable (Function.uncurry a)) {v : X × X → ℝ≥0}
    (hv : Measurable v) (mΛ : Measurable Λ) : Measurable (rul T a v Λ) :=
  ((measurable_acc ha).comp (hv.prodMk mΛ)).ennreal_ofReal.indicator hT

/-- `prop:any-rule` for every proposal kernel `q` and every target `μ` on `ℝ^D`. -/
theorem any_rule {q : Kernel Eu Eu} [IsMarkovKernel q] {μ : Measure Eu} [IsProbabilityMeasure μ] {T : Set (Eu × Eu)}
    (hT : MeasurableSet T) (hTs : ∀ z, z.swap ∈ T ↔ z ∈ T) {Λ : Eu × Eu → ℝ}
    (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) {v : Eu × Eu → ℝ≥0} (hv : Measurable v)
    (hvw : ∀ z, v z.swap = v z) {B : Eu × Eu → ℝ} (mB : Measurable B) (B0 : ∀ z, 0 ≤ B z) (iB : Integrable B (μ ⊗ₘ q))
    {σ2 : ℝ} (σ0 : 0 < σ2) (hn : ∀ z, σ2 * ‖z.2 - z.1‖ ^ 2 ≤ (v z : ℝ) * B z)
    {a : ℝ≥0 → ℝ → ℝ} (ha : Measurable (Function.uncurry a)) (a0 : ∀ s y, 0 ≤ a s y) (a1 : ∀ s y, a s y ≤ 1)
    (hdb : ∀ s, s ≠ 0 → ∀ w, AnyRule.acc (a s) s w = exp (-w) * AnyRule.acc (a s) s (-w)) {i : Fin D}
    (hmin : ∀ j, ejump (mh q _ (measurable_rul hT ha hv hΛ.measW)) μ i ≤ ejump (mh q _ (measurable_rul hT ha hv hΛ.measW)) μ j) :
    (mh q _ (measurable_rul hT ha hv hΛ.measW)).IsReversible μ ∧
    ejump (mh q _ (measurable_rul hT ha hv hΛ.measW)) μ i ≤ ENNReal.ofReal (8 / exp 1 * (∫ z, B z ∂(μ ⊗ₘ q)) / (D * σ2)) ∧
    (Var[fun x : Eu => x i; μ] = 1 → ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu}
      (_ : ReversibleChain.Chain Q ℱ (mh q _ (measurable_rul hT ha hv hΛ.measW)) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      exp 1 / 2 * (D * σ2) - (∫ z, B z ∂(μ ⊗ₘ q)) ≤ avar * (∫ z, B z ∂(μ ⊗ₘ q))) := by
  have h1 : ∀ v, Measurable (a v) := fun v => ha.comp measurable_prodMk_left
  have n1 : ∀ z, AnyRule.acc (a (v z)) (v z) (Λ z) ≤ 1 := fun z => by
    have := integral_mono (AnyRule.integrable_rule (h1 (v z)) (a0 _) (a1 _) (Λ z) (v z)) (integrable_const (1:ℝ)) (a1 _)
    simpa [AnyRule.acc] using this
  have r1 : ∀ z, rul T a v Λ z ≤ 1 := fun z =>
    Set.indicator_le' (fun z _ => ENNReal.ofReal_le_one.mpr (n1 z)) (fun _ _ => zero_le_one) z
  have κ0 : 0 < 8 / exp 1 := by positivity
  have bal : ∀ z, rul T a v Λ z.swap * ENNReal.ofReal (exp (-Λ z)) = rul T a v Λ z := fun z => by
    by_cases hz : z ∈ T
    · rw [rul, Set.indicator_of_mem hz, Set.indicator_of_mem ((hTs z).mpr hz), hvw, hΛ.odd]
      rcases eq_or_ne (v z) 0 with e | e
      · have h0 := hn z
        rw [e, NNReal.coe_zero, zero_mul] at h0
        have h2 : ‖z.2 - z.1‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖z.2 - z.1‖]) (sq_nonneg _)
        have h3 : z.2 = z.1 := sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2))
        have h4 : Λ z = 0 := by
          have := hΛ.odd z
          rw [show z.swap = z from Prod.ext h3 h3.symm] at this; linarith
        rw [h4]; simp
      · have h0 : 0 ≤ AnyRule.acc (a (v z)) (v z) (-Λ z) := integral_nonneg (a0 _)
        rw [← ENNReal.ofReal_mul h0, hdb _ e (Λ z), mul_comm]
    · rw [rul, Set.indicator_of_notMem hz, Set.indicator_of_notMem fun h => hz ((hTs z).mp h), zero_mul]
  have hr := reversible (hA := measurable_rul hT ha hv hΛ.measW) hT hΛ r1 (fun z hz => Set.indicator_of_notMem hz _) bal
  have t := AnyRule.total_jump_le hΛ hv hvw (r2 := fun z => ENNReal.ofReal (‖z.2 - z.1‖ ^ 2)) (by fun_prop)
    (fun z => by rw [Prod.fst_swap, Prod.snd_swap, norm_sub_rev]) (B := fun z => ENNReal.ofReal (B z)) (by fun_prop)
    (σ2 := ENNReal.ofReal σ2) (by simpa using σ0) ENNReal.ofReal_ne_top
    (fun z => by
      rw [← ENNReal.ofReal_mul σ0.le, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hn z)) h1 a0 a1 hdb ((measurable_acc ha).comp (hv.prodMk hΛ.measW))
  have t' : ENNReal.ofReal σ2 * ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) * rul T a v Λ z ∂(μ ⊗ₘ q) ≤
      ENNReal.ofReal (8 / exp 1) * ENNReal.ofReal (∫ z, B z ∂(μ ⊗ₘ q)) := by
    rw [ofReal_integral_eq_lintegral_ofReal iB (.of_forall B0)]
    refine le_trans (le_of_eq ?_) (t.trans (mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)))
    rw [← lintegral_off hT fun z hz => by rw [rul, Set.indicator_of_notMem hz, mul_zero]]
    congr 1
    refine setLIntegral_congr_fun hT fun z hz => ?_
    simp only [rul, Set.indicator_of_mem hz]
  obtain ⟨c0, c⟩ := cost (hA := measurable_rul hT ha hv hΛ.measW) r1 hr σ0 κ0 (integral_nonneg B0) t' hmin
  refine ⟨hr, c0, fun hv1 Ω m0 Q _ ℱ x C avar hl => ?_⟩
  obtain ⟨-, c1, c2⟩ := c hv1 C hl
  have : 4 / (8 / exp 1) = exp 1 / 2 := by field_simp; norm_num
  rw [this] at c2
  exact c2.trans c1

end RTS.AnyProposal
