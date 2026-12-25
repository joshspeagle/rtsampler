import RTS.Accuracy.ErrorOfAverages.AverageErrorLowerOrder
import RTS.Accuracy.TwoSided.TwoSidedValue
import RTS.Accuracy.ErrorOfAverages.AverageStatements

/-!
# The error of averages between two bounds with the same leading term (paper: `thm:averages`, `prop:two-sided`)

`thm:averages` bounds the error `e_k(f)` of an average over `T = k h` from above. Here the difference between the error and its leading
term is bounded in both directions, so the leading term cannot be improved:
`|e_k(f) - (2 γ E |∇_v φ|² / T)^(1/2)| ≤ h² |b| + C (1 / T + h / √T + h³)`.
* `LowSide`, `averages_low`, `low_space`: the lower bound for the targets of `thm:minibatch`, with `DuoChain.kit_low`.
* `TwoSided`, `space_two`: the two-sided statement on the whole space for every batch of `thm:minibatch`.
* `algo_two`: Algorithm 2 with bounded smooth score errors satisfies `TwoSided`, and its runs are chains with this kernel.
* `error_value`: `(2 γ V(f) / T)^(1/2) ≤ e_k(f) + h² |b| + C (1 / T + h / √T + h³)` with the number `V(f)` of `DuoValue`, which does not
  depend on the friction.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.DuoLower

open StepLyap ChainLyap ChainStep StepSplitting SplitStep KineticRefresh StepExpansion StepBias ChainDecay ChainBounds
  ChainPoisson ChainGenerator Schedules StationaryLaw TargetLaw BiasFormula MinibatchBias DerivNorm MinibatchTheorem
  MinibatchInstances ExplGrad TavgExpand TavgChain TavgPack TavgMain
open CutSharp (BatchP small small_eq small_pK noiseP)
open NfxBias (One Order2 everyS)
open ReversibleChain (Chain)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section statement

variable {β : Type*} [Fintype β] [MeasurableSpace β]

/-- **The statement of the lower bound.** `N` measures growth, `pr` is the target, and `Pk s n ν Kh γ h` is the kernel of one step. The
leading term is at most the error of the average, up to the bias `h² |b|` and terms of lower order, for a stationary start and for every
start law `p₀` with an exponential moment. -/
def LowSide (N : E × E → ℝ) (Γ : Set E) (pr : Measure E) (s : E → E) (n : β → E → E) (Sh : β → E → E →L[ℝ] E)
    (ν : Measure β) (Kh : ℝ → β → E → E →L[ℝ] E) (γ : ℝ) : Prop :=
  ∃ h₂, 0 < h₂ ∧ ∀ f : E → ℝ, Test N Γ (fun z : E × E => f z.1) → ∀ φ, Test N Γ φ →
    (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂pr) → ∀ b,
    b = -∫ z, T0 s γ φ z ∂pr.prod (stdGaussian E) - ∫ z, noiseTerm s n Sh ν φ z ∂pr.prod (stdGaussian E) →
    (∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
      (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (μ : Measure (E × E)), IsProbabilityMeasure μ →
      Stat Γ (Pk s n ν Kh γ h) μ → Chain Q ℱ (Pk s n ν Kh γ h) μ x → ∀ k : ℕ, 0 < k →
      √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) / (k * h)) ≤
        √(∫ o, ((∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂pr) ^ 2 ∂Q) + h ^ 2 * |b| +
          C * (1 / (k * h) + h / √(k * h) + h ^ 3)) ∧
    ∀ θ, 0 < θ → ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω)
      [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (p₀ : Measure (E × E)),
      Chain Q ℱ (Pk s n ν Kh γ h) p₀ x → ∀ B₀ : ℝ, 1 ≤ B₀ →
      ∫⁻ z, ENNReal.ofReal (exp (θ * N z)) ∂p₀ ≤ ENNReal.ofReal B₀ → ∀ k : ℕ, 0 < k →
      √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) / (k * h)) ≤
        √(∫ o, ((∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂pr) ^ 2 ∂Q) + h ^ 2 * |b| +
          C * B₀ * (1 / (k * h) + h / √(k * h) + h ^ 3)

/-- **The two-sided statement on the whole space.** The error of the average differs from its leading term by at most the bias `h² |b|` and
terms of lower order, for a stationary start and for every start `z₀`. The coefficient `b` is that of `thm:minibatch`. -/
def TwoSided (pr : Measure E) (s : E → E) (n : β → E → E) (Sh : β → E → E →L[ℝ] E) (ν : Measure β)
    (Kh : ℝ → β → E → E →L[ℝ] E) (γ : ℝ) : Prop :=
  ∃ h₂, 0 < h₂ ∧ (∀ h, 0 < h → h ≤ h₂ → One {0} (Pk s n ν Kh γ h)) ∧
    ∀ f : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1) → ∀ φ, Test (fun z : E × E => ‖z‖ ^ 2) {0} φ →
      (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂pr) → ∃ b,
      b = -∫ z, T0 s γ φ z ∂pr.prod (stdGaussian E) - ∫ z, noiseTerm s n Sh ν φ z ∂pr.prod (stdGaussian E) ∧
      Order2 {0} pr (Pk s n ν Kh γ) h₂ f b ∧
      (∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
        (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (μ : Measure (E × E)), IsProbabilityMeasure μ →
        Stat {0} (Pk s n ν Kh γ h) μ → Chain Q ℱ (Pk s n ν Kh γ h) μ x → ∀ k : ℕ, 0 < k →
        |√(∫ o, ((∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂pr) ^ 2 ∂Q) -
            √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) / (k * h))| ≤
          h ^ 2 * |b| + C * (1 / (k * h) + h / √(k * h) + h ^ 3)) ∧
      ∀ θ, 0 < θ → ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω)
        [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (z₀ : E × E),
        Chain Q ℱ (Pk s n ν Kh γ h) (dirac z₀) x → ∀ k : ℕ, 0 < k →
        |√(∫ o, ((∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂pr) ^ 2 ∂Q) -
            √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) / (k * h))| ≤
          h ^ 2 * |b| + C * exp (θ * ‖z₀‖ ^ 2) * (1 / (k * h) + h / √(k * h) + h ^ 3)

end statement

section kit

variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {Γ : Set E} {r : E → E}
  {m : Measure E} {U : E → ℝ} {s : E → E} {γ : ℝ} {n : β → E → E}
  {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν] {Kh : ℝ → β → E → E →L[ℝ] E} {M : ℕ → ℝ} {h₀ R : ℝ}

/-- **The lower bound** for a target as in `MinibatchInstances.Good`. -/
theorem averages_low {N : E × E → ℝ} (G : Good N Γ r m U s γ) (B : BatchP Γ n Sh ν Kh M h₀ R) :
    LowSide.{w} N Γ (m.tilted fun x => -U x) s n Sh ν Kh γ := by
  obtain ⟨g, W, S, a, κ, K, L, C, c, T, hc, q1, q2⟩ := G
  obtain ⟨h₂, X, -, P, F2⟩ := TavgSpace.kit T B
  have pp := P.prob
  have γ0 := T.conf.γ0
  have V0 := Vq_nonneg T.conf
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
  have Qd := quad_of_sys Y
  have e : ∀ h, 0 < h → h ≤ min h₂ h₀ → Pk s n ν (small h₀ Kh) γ h = Pk s n ν Kh γ h := fun h k1 k2 => by
    have : kF s n (small h₀ Kh) h = kF s n Kh h := by unfold kF; rw [small_eq k1 (k2.trans (min_le_right _ _))]
    unfold Pk kK; rw [this]
  refine ⟨min h₂ h₀, lt_min X.h0 B.h0, fun f hf φ t q b hb => ?_⟩
  have t' := test_swap hc q2 t
  have hf' := test_swap hc q2 hf
  have O := F2 f hf' φ t' q
  rw [← hb] at O
  obtain ⟨D, D0, hD⟩ := O
  have tG := TavgSpace.grad_test V0 t'
  have eG : ∀ z, gen s γ (fun y => φ y ^ 2) z - 2 * φ z * gen s γ φ z = 2 * γ * ‖gv φ z‖ ^ 2 := fun z => by
    rw [gen_sq Qd t'.1 s γ z, gv_norm]; simp only [CurveTaylor.dir]; ring
  have hb2 : ∀ h, 0 < h → h ≤ h₂ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (Pk s n ν (small h₀ Kh) γ h) μ →
      |∫ z, gen s γ φ z ∂μ - h ^ 2 * b| ≤ D * h ^ 3 := fun h k1 k2 μ hμ sμ => by
    obtain ⟨i, j⟩ := hD h k1 k2 μ hμ sμ
    simp only [q]
    rw [integral_sub i (integrable_const _), integral_const, probReal_univ, one_smul, sub_sub]
    exact j
  -- the average of `gen φ` is the centred average of `f`
  have av : ∀ {Ω : Type w} (x : ℕ → Ω → E × E) (k : ℕ), 0 < k → (fun o => (∑ i ∈ range k, gen s γ φ (x (i + 1) o)) / k) =
      fun o => (∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂(m.tilted fun x => -U x) := fun {Ω} x k hk => by
    funext o
    have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    simp only [q]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ k0]
  refine ⟨?_, fun θ θ0 => ?_⟩
  · obtain ⟨C, C0, H⟩ := DuoChain.kit_low_stat.{w} X (b := b) (D := D) γ0 t' tG (fun z => sq_nonneg _) eG hb2
    refine ⟨C, C0, fun h k1 k2 {Ω m0} Q _ ℱ x μ hμ sμ hC k hk => ?_⟩
    rw [← e h k1 k2] at sμ hC
    have := H h k1 (k2.trans (min_le_left _ _)) Q ℱ x μ hμ sμ hC k hk
    rw [av x k hk] at this
    exact this
  · have θc : 0 < θ / c := by positivity
    obtain ⟨C, C0, H⟩ := DuoChain.kit_low.{w} X (b := b) (D := D) γ0 t' tG (fun z => sq_nonneg _) eG hb2 θc
    refine ⟨C * exp θ, by positivity, fun h k1 k2 {Ω m0} Q _ ℱ x p₀ hC B₀ B1 hB k hk => ?_⟩
    rw [← e h k1 k2] at hC
    have e1 : 1 ≤ exp θ := one_le_exp θ0.le
    have st : ∫⁻ z, ENNReal.ofReal (exp (θ / c * Vq a W z)) ∂p₀ ≤ ENNReal.ofReal (exp θ * B₀) := by
      rw [ENNReal.ofReal_mul (exp_pos _).le]
      refine le_trans ?_ (mul_le_mul_right hB _)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun z => ?_
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
      calc θ / c * Vq a W z ≤ θ / c * (c * (1 + N z)) := mul_le_mul_of_nonneg_left (q1 z) θc.le
        _ = θ / c * c * (1 + N z) := by ring
        _ = θ + θ * N z := by rw [div_mul_cancel₀ _ hc.ne']; ring
    have := H h k1 (k2.trans (min_le_left _ _)) Q ℱ x p₀ hC (exp θ * B₀) (by nlinarith) st k hk
    rw [av x k hk] at this
    rw [← mul_assoc C] at this
    exact this

end kit

section space

variable {U : E → ℝ} {s : E → E} {γ : ℝ} {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {n : β → E → E}
  {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν] {Kh : ℝ → β → E → E →L[ℝ] E}
  {M : ℕ → ℝ} {h₀ R : ℝ} {S : ℕ → ℝ}

/-- The lower bound on the whole space. -/
theorem low_space (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) {α ζ : ℝ}
    (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (B : BatchP ({0} : Set E) n Sh ν Kh M h₀ R) :
    LowSide.{w} (fun z : E × E => ‖z‖ ^ 2) {0} (volume.tilted fun x => -U x) s n Sh ν Kh γ := by
  obtain ⟨c, G⟩ := good_space hγ hU gr hs α0 inw
  have := averages_low.{w} G B
  rwa [tilt_const] at this

/-- **The two-sided theorem on the whole space**, for every batch of `thm:minibatch` and at every friction. -/
theorem space_two (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) {α ζ : ℝ}
    (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (B : BatchP ({0} : Set E) n Sh ν Kh M h₀ R) :
    TwoSided.{w} (volume.tilted fun x => -U x) s n Sh ν Kh γ := by
  obtain ⟨h₂, h20, O, A⟩ := TavgSpace.space.{w} hγ hU gr hs α0 inw B
  obtain ⟨h₃, h30, L⟩ := low_space.{w} hγ hU gr hs α0 inw B
  have l2 : min (min h₂ h₃) 1 ≤ h₂ := (min_le_left _ _).trans (min_le_left _ _)
  have l3 : min (min h₂ h₃) 1 ≤ h₃ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨min (min h₂ h₃) 1, by positivity, fun h k0 k1 => O h k0 (k1.trans l2), fun f hf φ t e => ?_⟩
  obtain ⟨b, hb, O2, ⟨C, C0, H⟩, D⟩ := (A f hf).2 φ t e
  obtain ⟨⟨C', C'0, H'⟩, D'⟩ := L f hf φ t e b hb
  refine ⟨b, hb, O2.mono l2, ?_, fun θ θ0 => ?_⟩
  · obtain ⟨q, hq⟩ : ∃ q, q = √(∫ z, φ z ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) := ⟨_, rfl⟩
    have q0 : 0 ≤ q := by rw [hq]; exact sqrt_nonneg _
    refine ⟨2 * q + C + C', by positivity, fun h k0 k1 {Ω m0} Q _ ℱ x μ hμ sμ hc k hk => ?_⟩
    have u := (H h k0 (k1.trans l2) Q ℱ x μ hμ sμ hc k hk).2
    have l := H' h k0 (k1.trans l3) Q ℱ x μ hμ sμ hc k hk
    have T0 : (0 : ℝ) < k * h := by have : (0 : ℝ) < k := by exact_mod_cast hk
                                    positivity
    have x1 : 0 ≤ h / √(k * h) + h ^ 3 := by positivity
    have x2 : h / (k * h : ℝ) ≤ 1 / (k * h) := div_le_div_of_nonneg_right (k1.trans (min_le_right _ _)) T0.le
    have x3 : 0 ≤ 1 / (k * h : ℝ) := by positivity
    rw [← hq] at u
    have y1 : 2 / (k * h : ℝ) * q ≤ 2 * q * (1 / (k * h) + h / √(k * h) + h ^ 3) := by
      rw [show 2 / (k * h : ℝ) * q = 2 * q * (1 / (k * h)) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have y2 : C * (h / √(k * h) + h / (k * h) + h ^ 3) ≤ C * (1 / (k * h) + h / √(k * h) + h ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith) C0
    have y3 : 0 ≤ C * (1 / (k * h) + h / √(k * h) + h ^ 3) := mul_nonneg C0 (by linarith)
    have y4 : 0 ≤ C' * (1 / (k * h) + h / √(k * h) + h ^ 3) := mul_nonneg C'0 (by linarith)
    have y5 : 0 ≤ 2 * q * (1 / (k * h) + h / √(k * h) + h ^ 3) := mul_nonneg (by positivity) (by linarith)
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨C, C0, H⟩ := D θ θ0
    obtain ⟨C', C'0, H'⟩ := D' θ θ0
    refine ⟨C + C', by positivity, fun h k0 k1 {Ω m0} Q _ ℱ x z₀ hc k hk => ?_⟩
    have mo : ∫⁻ z, ENNReal.ofReal (exp (θ * ‖z‖ ^ 2)) ∂(dirac z₀) ≤ ENNReal.ofReal (exp (θ * ‖z₀‖ ^ 2)) := by
      rw [lintegral_dirac' _ (by fun_prop)]
    have B1 : 1 ≤ exp (θ * ‖z₀‖ ^ 2) := one_le_exp (by positivity)
    have u := (H h k0 (k1.trans l2) Q ℱ x (dirac z₀) hc _ B1 mo k hk).2
    have l := H' h k0 (k1.trans l3) Q ℱ x (dirac z₀) hc _ B1 mo k hk
    have x1 : 0 ≤ exp (θ * ‖z₀‖ ^ 2) * (1 / (k * h : ℝ) + h / √(k * h) + h ^ 3) := by positivity
    have y1 := mul_nonneg C0 x1
    have y2 := mul_nonneg C'0 x1
    rw [abs_le]
    constructor <;> linarith

/-- **No friction beats `V(f)`.** The error of an average over the time `T` is at least `(2 γ V(f) / T)^(1/2)`, up to the bias and terms of
lower order. The number `V(f)` depends on the target and on `f` alone. -/
theorem error_value {η lam : ℝ} (T : HypoSize.Target U s η lam) (hγ : 0 < γ) (B : BatchP ({0} : Set E) n Sh ν Kh M h₀ R) :
    ∃ h₂, 0 < h₂ ∧ ∀ f : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1) → ∃ b,
      Order2 {0} (volume.tilted fun x => -U x) (Pk s n ν Kh γ) h₂ f b ∧ ∀ θ, 0 < θ → ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ →
        ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0)
          (x : ℕ → Ω → E × E) (z₀ : E × E), Chain Q ℱ (Pk s n ν Kh γ h) (dirac z₀) x → ∀ k : ℕ, 0 < k →
        √(2 * γ * DuoValue.value U f / (k * h)) ≤
          √(∫ o, ((∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂Q) + h ^ 2 * |b| +
            C * exp (θ * ‖z₀‖ ^ 2) * (1 / (k * h) + h / √(k * h) + h ^ 3) := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  obtain ⟨h₂, h20, -, A⟩ := space_two.{w} hγ T.smooth T.grad hs α0 inw B
  obtain ⟨h₃, h30, O, F⟩ := TavgSpace.space.{w} hγ T.smooth T.grad hs α0 inw B
  refine ⟨h₂, h20, fun f hf => ?_⟩
  obtain ⟨⟨φ, t, e, -⟩, -⟩ := F f hf
  obtain ⟨b, -, O2, -, H⟩ := A f hf φ t e
  refine ⟨b, O2, fun θ θ0 => ?_⟩
  obtain ⟨C, C0, K⟩ := H θ θ0
  refine ⟨C, C0, fun h k0 k1 {Ω m0} Q _ ℱ x z₀ hc k hk => ?_⟩
  have a := (abs_le.mp (K h k0 k1 Q ℱ x z₀ hc k hk)).1
  have v := DuoValue.value_low T t e hf
  have T0 : (0 : ℝ) ≤ k * h := by positivity
  have w := sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ 2 * γ)) T0)
  linarith

end space

section algorithm

open TavgAlgo CutSharp AlgoTwo BatchVar GrowData GrowKernel GrowRuns

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]
  [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
  {κ γ : ℝ} {s : E → E} {ξ : ι → E → E}

/-- **Algorithm 2.** The hypotheses are those of `TavgAlgo.algo2`. The two-sided statement holds for the kernel of the algorithm, and every
run of the algorithm with a small step is a chain with this kernel. -/
theorem algo_two {w' : ι → ℝ} {U : E → ℝ} {S : ℕ → ℝ} {α ζ : ℝ} (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w' i) (w1 : ∑ i, w' i = 1) (hξ : ∀ i, BD (ξ i)) (mz : ∀ x, ∑ i, w' i • ξ i x = 0)
    (hν : ∀ b, ν.real {b} = pp (pr w') b) :
    TwoSided.{w} (volume.tilted fun x => -U x) s (nB (J := J) ξ) (SB ξ) ν (KB κ fun _ => ξ) γ ∧
      ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
        (ℱ : Filtration ℕ m0) (p₀ : Measure (E × E)) (u : ℕ → Ω → ((J → ι) × (J → ι)) × E) (z : ℕ → Ω → E × E),
        Run Q ℱ (fun i y => s y + ξ i y) ν h γ κ p₀ u z → Chain Q ℱ (Pk s (nB ξ) ν (KB κ fun _ => ξ) γ h) p₀ z := by
  obtain ⟨M, h₀, R, B⟩ := batch_ok (Γ := ({0} : Set E)) (S := fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a)
      (v := fun a x => av (fun i => ξ i x) a)
    (fun x => half_batch (h := 1) w0 w1 (mz x) hN) κ0 (fun a => bd_av hξ a) (fun a => bd_Rb hξ a)
    (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero])
        (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) hν
  exact ⟨space_two.{w} hγ hU gr hs α0 inw B, h₀, B.h0, fun h k0 k1 {Ω m0} Q _ ℱ p₀ u z hR =>
    hR.chain hN (msr B hs.smooth.continuous k0 k1)⟩

end algorithm

end RTS.DuoLower
