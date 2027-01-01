import RTS.Basics.MarkovChains.ReversibleChains
import RTS.Adjusted.NoisyTests.AnyNoisyRule

/-!
# Chains with an accept test (paper: `prop:s-batch-test`)

`mh q A` proposes `x'` from `q x` and accepts it with probability `A (x, x')`. Detailed balance makes the chain reversible
(`reversible_on`, and `reversible` if every move has a log ratio). The penalty test satisfies it (`accN_balance`).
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

theorem mh_congr {q : Kernel X X} {A A' : X × X → ℝ≥0∞} {hA : Measurable A} {hA' : Measurable A'} (h : A = A') :
    mh q A hA = mh q A' hA' := by subst h; rfl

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

theorem lintegral_off {ν : Measure X} {T : Set X} (hT : MeasurableSet T) {f : X → ℝ≥0∞} (h : ∀ z, z ∉ T → f z = 0) :
    ∫⁻ z, f z ∂ν.restrict T = ∫⁻ z, f z ∂ν := by
  rw [← lintegral_indicator hT]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ T
  · rw [Set.indicator_of_mem hz]
  · rw [Set.indicator_of_notMem hz, h z hz]

/-- Detailed balance on `T` and rejection outside `T` make the chain reversible. -/
theorem reversible_on {T : Set (X × X)} (hT : MeasurableSet T) (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) (A1 : ∀ z, A z ≤ 1)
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

/-- Detailed balance: the condition `A(x', x) e^{-Λ} = A(x, x')` makes the chain reversible. -/
theorem reversible (hΛ : FlipSymmetric (μ ⊗ₘ q) Prod.swap Λ) (A1 : ∀ z, A z ≤ 1)
    (hdb : ∀ z, A z.swap * ENNReal.ofReal (exp (-Λ z)) = A z) : (mh q A hA).IsReversible μ :=
  reversible_on .univ (by rwa [Measure.restrict_univ]) A1 (fun z h => absurd (Set.mem_univ z) h) hdb

/-! ### Squared jumps in `ℝ^D` -/

variable {D : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin D)

/-- Expected squared jump of coordinate `i` per iteration. -/
noncomputable def jump (P : Kernel Eu Eu) (μ : Measure Eu) (i : Fin D) : ℝ := ∫ z, (z.2 i - z.1 i) ^ 2 ∂(μ ⊗ₘ P)

/-- The mean squared jump of a function along a stationary step is at most four times its variance. -/
theorem sq_jump_le {P : Kernel X X} [IsMarkovKernel P] {π' : Measure X} [IsProbabilityMeasure π'] (h : P.Invariant π') {f : X → ℝ}
    (hf : MemLp f 2 π') : ∫ z, (f z.2 - f z.1) ^ 2 ∂(π' ⊗ₘ P) ≤ 4 * Var[f; π'] := by
  rw [ReversibleChain.sq_jump h hf, ← ReversibleChain.norm_cen hf]
  have h1 := abs_real_inner_le_norm (ReversibleChain.cen hf) (ReversibleChain.op h (ReversibleChain.cen hf))
  have h2 := mul_le_mul_of_nonneg_left (ReversibleChain.norm_op h (ReversibleChain.cen hf)) (norm_nonneg (ReversibleChain.cen hf))
  nlinarith [neg_abs_le ⟪ReversibleChain.cen hf, ReversibleChain.op h (ReversibleChain.cen hf)⟫]

theorem ofReal_norm_sq (z : Eu × Eu) : ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) = ∑ i, ENNReal.ofReal ((z.2 i - z.1 i) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]; rfl

/-! ### The penalty test -/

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

end RTS.TestChain
