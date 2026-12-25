import RTS.Basics.MarkovChains.ReversibleChains
import RTS.Adjusted.NoisyTests.AnyNoisyRule

/-!
# Chains with a noisy accept test (paper: `prop:penalty`, `prop:any-rule`)

`mh q A` proposes `x'` from `q x` and accepts it with probability `A (x, x')`. For the penalty test and
for every rule on one Gaussian estimate of the log ratio that satisfies detailed balance, the chain is
reversible and its cost per effective sample has the stated lower bound.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.TestChain

variable {X : Type*} [MeasurableSpace X]

/-- Accept (`z.2`) with probability `A z`, else stay at `z.1`. -/
noncomputable def choice (A : X × X → ℝ≥0∞) (hA : Measurable A) : Kernel (X × X) X where
  toFun z := A z • Measure.dirac z.2 + (1 - A z) • Measure.dirac z.1
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    exact (hA.mul ((measurable_one.indicator hs).comp measurable_snd)).add
      ((measurable_const.sub hA).mul ((measurable_one.indicator hs).comp measurable_fst))

theorem lintegral_choice {A : X × X → ℝ≥0∞} (hA : Measurable A) (z : X × X) {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂choice A hA z = A z * g z.2 + (1 - A z) * g z.1 := by
  change ∫⁻ y, g y ∂(A z • Measure.dirac z.2 + (1 - A z) • Measure.dirac z.1) = _
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hg, lintegral_dirac' _ hg]
  rfl

theorem isMarkov_choice {A : X × X → ℝ≥0∞} (hA : Measurable A) (A1 : ∀ z, A z ≤ 1) : IsMarkovKernel (choice A hA) :=
  ⟨fun z => ⟨by
    have := lintegral_choice hA z (g := fun _ => 1) measurable_const
    rw [lintegral_one] at this
    rw [this, mul_one, mul_one, add_tsub_cancel_of_le (A1 z)]⟩⟩

/-- The Metropolis-Hastings kernel with proposal `q` and acceptance probability `A`. -/
noncomputable def mh (q : Kernel X X) (A : X × X → ℝ≥0∞) (hA : Measurable A) : Kernel X X := (q ⊗ₖ choice A hA).snd

variable {q : Kernel X X} [IsMarkovKernel q] {A : X × X → ℝ≥0∞} {hA : Measurable A}

theorem isMarkov_mh (A1 : ∀ z, A z ≤ 1) : IsMarkovKernel (mh q A hA) := by
  have := isMarkov_choice hA A1
  unfold mh; infer_instance

theorem lintegral_mh (A1 : ∀ z, A z ≤ 1) (x : X) {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂mh q A hA x = ∫⁻ y, (A (x, y) * g y + (1 - A (x, y)) * g x) ∂q x := by
  have := isMarkov_choice hA A1
  rw [mh, Kernel.lintegral_snd _ _ hg, Kernel.lintegral_compProd _ _ _ (f := fun z : X × X => g z.2) (hg.comp measurable_snd)]
  exact lintegral_congr fun y => lintegral_choice hA (x, y) hg

variable {μ : Measure X} [IsProbabilityMeasure μ] {Λ : X × X → ℝ}

/-- Averages over a stationary step of the chain. -/
theorem lintegral_step (A1 : ∀ z, A z ≤ 1) {g : X × X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂(μ ⊗ₘ mh q A hA) = ∫⁻ z, (A z * g z + (1 - A z) * g (z.1, z.1)) ∂(μ ⊗ₘ q) := by
  have := isMarkov_mh (q := q) (hA := hA) A1
  rw [Measure.lintegral_compProd hg, Measure.lintegral_compProd (by fun_prop)]
  refine lintegral_congr fun x => ?_
  exact lintegral_mh A1 x (g := fun y => g (x, y)) (by fun_prop)

/-- Detailed balance: the condition `A(x', x) e^{-Λ} = A(x, x')` makes the chain reversible. -/
theorem reversible (hΛ : FlipSymmetric (μ ⊗ₘ q) Prod.swap Λ) (A1 : ∀ z, A z ≤ 1)
    (hdb : ∀ z, A z.swap * ENNReal.ofReal (exp (-Λ z)) = A z) : (mh q A hA).IsReversible μ := by
  have := isMarkov_mh (q := q) (hA := hA) A1
  have key : ∀ S T, MeasurableSet S → MeasurableSet T → ∫⁻ x in S, mh q A hA x T ∂μ =
      ∫⁻ z, (A z * (S.indicator 1 z.1 * T.indicator 1 z.2) + (1 - A z) * (S.indicator 1 z.1 * T.indicator 1 z.1)) ∂(μ ⊗ₘ q) :=
    fun S T hS hT => by
      have hg : Measurable fun z : X × X => (S.indicator 1 z.1 * T.indicator 1 z.2 : ℝ≥0∞) :=
        ((measurable_one.indicator hS).comp measurable_fst).mul ((measurable_one.indicator hT).comp measurable_snd)
      rw [← lintegral_step (hA := hA) A1 hg, Measure.lintegral_compProd hg, ← lintegral_indicator hS]
      refine lintegral_congr fun x => ?_
      have := lintegral_const_mul (μ := mh q A hA x) (S.indicator 1 x) (measurable_one.indicator hT (β := ℝ≥0∞))
      refine Eq.trans ?_ this.symm
      rw [lintegral_indicator_one hT]
      by_cases h : x ∈ S <;> simp [h]
  intro S T hS hT
  have mI : ∀ {S : Set X}, MeasurableSet S → Measurable (S.indicator (1 : X → ℝ≥0∞)) := fun h => measurable_one.indicator h
  have m1 : ∀ {S T : Set X}, MeasurableSet S → MeasurableSet T →
      Measurable fun z : X × X => A z * (S.indicator 1 z.1 * T.indicator 1 z.2) := fun hS hT =>
    hA.mul (((mI hS).comp measurable_fst).mul ((mI hT).comp measurable_snd))
  rw [key S T hS hT, key T S hT hS, lintegral_add_left (m1 hS hT), lintegral_add_left (m1 hT hS)]
  congr 1
  · rw [← hΛ.cov _ (m1 hS hT)]
    refine lintegral_congr fun z => ?_
    rw [Prod.fst_swap, Prod.snd_swap, ← hdb z]; ring
  · refine lintegral_congr fun z => ?_
    rw [mul_comm (S.indicator (1 : X → ℝ≥0∞) z.1)]

/-! ### Squared jumps in `ℝ^D` -/

variable {D : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin D)

/-- Expected squared jump of coordinate `i` per iteration. -/
noncomputable def jump (P : Kernel Eu Eu) (μ : Measure Eu) (i : Fin D) : ℝ := ∫ z, (z.2 i - z.1 i) ^ 2 ∂(μ ⊗ₘ P)

theorem ofReal_norm_sq (z : Eu × Eu) : ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) = ∑ i, ENNReal.ofReal ((z.2 i - z.1 i) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]; rfl

/-- The jumps of all coordinates add up to the squared distance of the accepted moves. -/
theorem sum_jump {q : Kernel Eu Eu} [IsMarkovKernel q] {A : Eu × Eu → ℝ≥0∞} {hA : Measurable A} {μ : Measure Eu}
    [IsProbabilityMeasure μ] (A1 : ∀ z, A z ≤ 1) (hi : (mh q A hA).Invariant μ) (hx : ∀ i, MemLp (fun x : Eu => x i) 2 μ) :
    ENNReal.ofReal (∑ i, jump (mh q A hA) μ i) = ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) * A z ∂(μ ⊗ₘ q) := by
  have := isMarkov_mh (q := q) (hA := hA) A1
  have L1 : ∀ i, MemLp (fun z : Eu × Eu => z.2 i - z.1 i) 2 (μ ⊗ₘ mh q A hA) := fun i =>
    ((hx i).comp_measurePreserving (ReversibleChain.mp_snd hi)).sub ((hx i).comp_measurePreserving ReversibleChain.mp_fst)
  rw [ENNReal.ofReal_sum_of_nonneg (f := fun i => jump (mh q A hA) μ i) fun i _ => integral_nonneg fun z => sq_nonneg _]
  have e : ∀ i, ENNReal.ofReal (jump (mh q A hA) μ i) = ∫⁻ z, ENNReal.ofReal ((z.2 i - z.1 i) ^ 2) ∂(μ ⊗ₘ mh q A hA) :=
    fun i => ofReal_integral_eq_lintegral_ofReal (L1 i).integrable_sq (.of_forall fun z => sq_nonneg _)
  simp only [e]
  rw [← lintegral_finsetSum _ fun i _ => by fun_prop]
  simp only [← ofReal_norm_sq]
  rw [lintegral_step A1 (g := fun z : Eu × Eu => ENNReal.ofReal (‖z.2 - z.1‖ ^ 2)) (by fun_prop)]
  refine lintegral_congr fun z => ?_
  simp [mul_comm]

/-- The cost step shared by `prop:penalty` and `prop:any-rule`. `EB` is the mean number of datum-gradients
per iteration. An effective sample of coordinate `i` (variance one) takes `avar` iterations. -/
theorem cost {q : Kernel Eu Eu} [IsMarkovKernel q] {A : Eu × Eu → ℝ≥0∞} {hA : Measurable A} {μ : Measure Eu}
    [IsProbabilityMeasure μ] {Λ : Eu × Eu → ℝ} (hΛ : FlipSymmetric (μ ⊗ₘ q) Prod.swap Λ) (A1 : ∀ z, A z ≤ 1)
    (hdb : ∀ z, A z.swap * ENNReal.ofReal (exp (-Λ z)) = A z) (hx : ∀ i, MemLp (fun x : Eu => x i) 2 μ)
    {σ2 κ EB : ℝ} (σ0 : 0 < σ2) (κ0 : 0 < κ) (B0 : 0 ≤ EB)
    (hT : ENNReal.ofReal σ2 * ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) * A z ∂(μ ⊗ₘ q) ≤ ENNReal.ofReal κ * ENNReal.ofReal EB)
    {i : Fin D} (hmin : ∀ j, jump (mh q A hA) μ i ≤ jump (mh q A hA) μ j) :
    jump (mh q A hA) μ i ≤ κ * EB / (D * σ2) ∧
    (Var[fun x : Eu => x i; μ] = 1 → ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu} (_ : ReversibleChain.Chain Q ℱ (mh q A hA) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      (4 - jump (mh q A hA) μ i) * (D * σ2) / κ ≤ avar * EB ∧
        4 / κ * (D * σ2) - EB ≤ (4 - jump (mh q A hA) μ i) * (D * σ2) / κ) := by
  have := isMarkov_mh (q := q) (hA := hA) A1
  have hr := reversible (hA := hA) hΛ A1 hdb
  have hi : (mh q A hA).Invariant μ := hr.invariant
  have D0 : 0 < (D : ℝ) := by exact_mod_cast i.pos
  have J0 : ∀ j, 0 ≤ jump (mh q A hA) μ j := fun j => integral_nonneg fun z => sq_nonneg _
  have b1 : jump (mh q A hA) μ i ≤ κ * EB / (D * σ2) := by
    rw [← sum_jump (hA := hA) A1 hi hx, ← ENNReal.ofReal_mul σ0.le, ← ENNReal.ofReal_mul κ0.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hT
    have s := Finset.card_nsmul_le_sum Finset.univ (jump (mh q A hA) μ) _ fun j _ => hmin j
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  refine ⟨b1, fun hv Ω m0 Q _ ℱ x C avar hA' => ?_⟩
  obtain ⟨Jp, h1⟩ := ReversibleChain.ess C hi hr (hx i) (by rw [hv]; exact one_pos) (J := jump (mh q A hA) μ i) rfl hA'
  rw [hv, one_mul, mul_one] at h1
  have J4 : jump (mh q A hA) μ i ≤ 4 := by
    rw [jump, ReversibleChain.sq_jump hi (hx i), ReversibleChain.norm_cen, hv]
    have := abs_real_inner_le_norm (ReversibleChain.cen (hx i)) (ReversibleChain.op hi (ReversibleChain.cen (hx i)))
    have n1 := ReversibleChain.norm_op hi (ReversibleChain.cen (hx i))
    have n2 := ReversibleChain.norm_cen (hx i)
    rw [hv] at n2
    have n3 : ‖ReversibleChain.cen (hx i)‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg (ReversibleChain.cen (hx i))), n2, Real.sqrt_one]
    rw [n3, one_mul] at this
    rw [n3] at n1
    linarith [neg_abs_le ⟪ReversibleChain.cen (hx i), ReversibleChain.op hi (ReversibleChain.cen (hx i))⟫]
  obtain ⟨c1, c2⟩ := Penalty.cost_ge Jp J4 κ0 (by positivity : (0:ℝ) < D * σ2) b1
  exact ⟨c1.trans (mul_le_mul_of_nonneg_right h1 B0), c2⟩

/-! ### The two rules -/

/-- Detailed balance of the penalty test. -/
theorem accN_balance (s : ℝ≥0) (w : ℝ) : Penalty.accN s (-w) * ENNReal.ofReal (exp (-w)) = Penalty.accN s w := by
  have pt : ∀ y, Penalty.m (-w + y) * ENNReal.ofReal (exp (-w)) = Penalty.m (w + -y) * ENNReal.ofReal (exp (-y)) := fun y => by
    rw [Penalty.m, Penalty.m, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [min_mul_of_nonneg _ _ (exp_pos _).le, min_mul_of_nonneg _ _ (exp_pos _).le, one_mul, one_mul, ← exp_add, ← exp_add,
      min_comm]
    congr 2 <;> ring
  rcases eq_or_ne s 0 with rfl | hs
  · have := pt 0
    simp only [Penalty.accN, NNReal.coe_zero, zero_mul, add_zero, lintegral_const, measure_univ, mul_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    simpa using this
  · rw [Penalty.accN_eq, Penalty.accN_eq, ← lintegral_mul_const _ (by fun_prop)]
    simp only [pt]
    exact Acceptance.fluct_gaussian hs (fun y => Penalty.m (w + y)) (by fun_prop)

theorem accN_le_one (s w : ℝ) : Penalty.accN s w ≤ 1 := by
  refine (lintegral_mono fun ξ => ?_).trans (by simp : ∫⁻ _, (1:ℝ≥0∞) ∂gaussianReal 0 1 ≤ 1)
  exact ENNReal.ofReal_le_one.mpr (min_le_left _ _)

/-- `prop:penalty` for the chain itself. The penalty test sees the log ratio `Λ` with Gaussian noise of
standard deviation `s z`, at a cost of `B z` datum-gradients with `σ₁² |x' - x|² ≤ s² B`. -/
theorem penalty {q : Kernel Eu Eu} [IsMarkovKernel q] {μ : Measure Eu} [IsProbabilityMeasure μ] {Λ : Eu × Eu → ℝ}
    (hΛ : FlipSymmetric (μ ⊗ₘ q) Prod.swap Λ) (hx : ∀ i, MemLp (fun x : Eu => x i) 2 μ) {s : Eu × Eu → ℝ≥0}
    (hs : Measurable s) (hsw : ∀ z, s z.swap = s z) {B : Eu × Eu → ℝ} (mB : Measurable B) (B0 : ∀ z, 0 ≤ B z)
    (iB : Integrable B (μ ⊗ₘ q)) {σ2 : ℝ} (σ0 : 0 < σ2) (hn : ∀ z, σ2 * ‖z.2 - z.1‖ ^ 2 ≤ (s z : ℝ) ^ 2 * B z)
    (hA : Measurable fun z => Penalty.accN (s z) (Λ z)) :
    ∃ w κ : ℝ, 0 < w ∧ 4 * Tuning.Phi (-w / 2) = w * Tuning.phi (w / 2) ∧ κ = 2 * w ^ 2 * Tuning.Phi (-w / 2) ∧ 0 < κ ∧
    ∀ i, (∀ j, jump (mh q _ hA) μ i ≤ jump (mh q _ hA) μ j) →
    jump (mh q _ hA) μ i ≤ κ * (∫ z, B z ∂(μ ⊗ₘ q)) / (D * σ2) ∧
    (Var[fun x : Eu => x i; μ] = 1 → ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu} (_ : ReversibleChain.Chain Q ℱ (mh q _ hA) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      (4 - jump (mh q _ hA) μ i) * (D * σ2) / κ ≤ avar * (∫ z, B z ∂(μ ⊗ₘ q)) ∧
        4 / κ * (D * σ2) - (∫ z, B z ∂(μ ⊗ₘ q)) ≤ (4 - jump (mh q _ hA) μ i) * (D * σ2) / κ) := by
  obtain ⟨w, w0, hw, hκ⟩ := Penalty.kappa
  have κ0 : 0 < 2 * w ^ 2 * Tuning.Phi (-w / 2) := by
    have : 0 < Tuning.phi (w / 2) := Tuning.phi_pos _
    have : 0 < Tuning.Phi (-w / 2) := by nlinarith [mul_pos w0 this]
    positivity
  refine ⟨w, _, w0, hw, rfl, κ0, fun i hmin => ?_⟩
  refine cost hΛ (fun z => accN_le_one _ _) (fun z => ?_) hx σ0 κ0 (integral_nonneg B0) ?_ hmin
  · rw [hsw, hΛ.odd]; exact accN_balance _ _
  · rw [ofReal_integral_eq_lintegral_ofReal iB (.of_forall B0)]
    refine Penalty.total_jump_le hΛ hs hsw (r2 := fun z => ENNReal.ofReal (‖z.2 - z.1‖ ^ 2)) (by fun_prop)
      (fun z => by rw [Prod.fst_swap, Prod.snd_swap, norm_sub_rev]) (by fun_prop) (by simpa using σ0) ENNReal.ofReal_ne_top
      (fun z => ?_) hκ
    rw [← ENNReal.ofReal_mul σ0.le, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (s z).coe_nonneg,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hn z)

/-- `prop:any-rule` for the chain itself: the rule `a` may depend on the noise variance `v` and must satisfy
detailed balance at every log ratio when `v > 0`. The constant is `4 / (8/e) = e/2`. -/
theorem any_rule {q : Kernel Eu Eu} [IsMarkovKernel q] {μ : Measure Eu} [IsProbabilityMeasure μ] {Λ : Eu × Eu → ℝ}
    (hΛ : FlipSymmetric (μ ⊗ₘ q) Prod.swap Λ) (hx : ∀ i, MemLp (fun x : Eu => x i) 2 μ) {v : Eu × Eu → ℝ≥0}
    (hv : Measurable v) (hvw : ∀ z, v z.swap = v z) {B : Eu × Eu → ℝ} (mB : Measurable B) (B0 : ∀ z, 0 ≤ B z)
    (iB : Integrable B (μ ⊗ₘ q)) {σ2 : ℝ} (σ0 : 0 < σ2) (hn : ∀ z, σ2 * ‖z.2 - z.1‖ ^ 2 ≤ (v z : ℝ) * B z)
    {a : ℝ≥0 → ℝ → ℝ} (ha : ∀ s, Measurable (a s)) (a0 : ∀ s y, 0 ≤ a s y) (a1 : ∀ s y, a s y ≤ 1)
    (hdb : ∀ s, s ≠ 0 → ∀ w, AnyRule.acc (a s) s w = exp (-w) * AnyRule.acc (a s) s (-w))
    (hA : Measurable fun z => ENNReal.ofReal (AnyRule.acc (a (v z)) (v z) (Λ z))) {i : Fin D}
    (hmin : ∀ j, jump (mh q _ hA) μ i ≤ jump (mh q _ hA) μ j) :
    jump (mh q _ hA) μ i ≤ 8 / exp 1 * (∫ z, B z ∂(μ ⊗ₘ q)) / (D * σ2) ∧
    (Var[fun x : Eu => x i; μ] = 1 → ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu} (_ : ReversibleChain.Chain Q ℱ (mh q _ hA) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      exp 1 / 2 * (D * σ2) - (∫ z, B z ∂(μ ⊗ₘ q)) ≤ avar * (∫ z, B z ∂(μ ⊗ₘ q))) := by
  have n0 : ∀ z, 0 ≤ AnyRule.acc (a (v z)) (v z) (Λ z) := fun z => integral_nonneg (a0 _)
  have n1 : ∀ z, AnyRule.acc (a (v z)) (v z) (Λ z) ≤ 1 := fun z => by
    have := integral_mono (AnyRule.integrable_rule (ha (v z)) (a0 _) (a1 _) (Λ z) (v z)) (integrable_const (1:ℝ)) (a1 _)
    simpa [AnyRule.acc] using this
  have hm : Measurable fun z => AnyRule.acc (a (v z)) (v z) (Λ z) := by
    have e : (fun z => AnyRule.acc (a (v z)) (v z) (Λ z)) =
        fun z => (ENNReal.ofReal (AnyRule.acc (a (v z)) (v z) (Λ z))).toReal := by
      funext z; exact (ENNReal.toReal_ofReal (n0 z)).symm
    rw [e]; exact hA.ennreal_toReal
  have κ0 : 0 < 8 / exp 1 := by positivity
  have T := cost (hA := hA) (EB := ∫ z, B z ∂(μ ⊗ₘ q)) hΛ (fun z => ENNReal.ofReal_le_one.mpr (n1 z)) (fun z => ?_) hx σ0 κ0 (integral_nonneg B0) ?_ hmin
  · refine ⟨T.1, fun h1 Ω m0 Q _ ℱ x C avar hl => ?_⟩
    obtain ⟨c1, c2⟩ := T.2 h1 C hl
    have : 4 / (8 / exp 1) = exp 1 / 2 := by field_simp; norm_num
    rw [this] at c2
    exact c2.trans c1
  · rw [hvw, hΛ.odd]
    rcases eq_or_ne (v z) 0 with e | e
    · -- no noise forces `x' = x`, where the log ratio vanishes
      have h0 := hn z
      rw [e, NNReal.coe_zero, zero_mul] at h0
      have h1 : ‖z.2 - z.1‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖z.2 - z.1‖]) (sq_nonneg _)
      have h2 : z.2 = z.1 := sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1))
      have h3 : Λ z = 0 := by
        have := hΛ.odd z
        rw [show z.swap = z from Prod.ext h2 h2.symm] at this; linarith
      rw [h3]; simp
    · have h0 : 0 ≤ AnyRule.acc (a (v z)) (v z) (-Λ z) := integral_nonneg (a0 _)
      rw [← ENNReal.ofReal_mul h0, hdb _ e (Λ z), mul_comm]
  · rw [ofReal_integral_eq_lintegral_ofReal iB (.of_forall B0)]
    refine AnyRule.total_jump_le hΛ hv hvw (r2 := fun z => ENNReal.ofReal (‖z.2 - z.1‖ ^ 2)) (by fun_prop)
      (fun z => by rw [Prod.fst_swap, Prod.snd_swap, norm_sub_rev]) (by fun_prop) (by simpa using σ0) ENNReal.ofReal_ne_top
      (fun z => ?_) ha a0 a1 hdb hm
    rw [← ENNReal.ofReal_mul σ0.le, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hn z)

end RTS.TestChain
