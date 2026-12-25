import RTS.Models.Posteriors.PosteriorAlgorithm
import RTS.Accuracy.ErrorOfAverages.AverageErrorLowerOrder

/-!
# Two-sided error of averages on general models (paper: `thm:models`(ii))

`MdlRunAve.Averages` bounds the error of an average from above. `Two` bounds the difference between this error and its leading term
`(2 γ E|∇_v φ|² / T)^(1/2)` in both directions, as in `thm:averages`(ii).
* `Low`, `low`: the leading term is at most the error of the average, up to the bias and terms of lower order (from `DuoChain.kit_low`).
* `two`: both directions together.
* `WorksTwo`: the statement `MdlRunMain.Works` together with `Two`, with one `h₁` and one kernel. `models` proves it for Algorithm 2 with
  the check `|x|² + |v|² ≤ K log (1 / h) ^ (3 / 2)`, `models_check` and `models_level` for other checks, and `posterior` for every
  posterior in `MdlNetRun.Post`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MdlRunTwo

open MdlDefs StepExpansion StepBias ChainGenerator RandomStep BatchVar CutSharp GrowData GrowRuns ExplGrad BiasFormula MdlRunLevel
  MdlRunRegion MdlRunChain MdlRunWeight MdlRunDrift MdlRunFall MdlRunKit MdlRunAve MdlRunAlg MdlRunBatch MdlRunSame MdlRunMain MdlRunRadius
open MinibatchInstances (Solvable test_swap)
open TavgSpace (grad_test)
open NfxBias (Order2)
open ReversibleChain (Chain)

/-- The law of the random numbers of a run: independent draws from `ρ`. -/
local notation "draws" => CostSequential.draws

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The lower bound.** The leading term is at most the error of the average, up to the bias `h² |b|` and terms of lower order, for a
stationary start and for every start with `∫ exp (θ N) ≤ B₀`. -/
def Low (N : E × E → ℝ) (pr : Measure E) (γ : ℝ) (k : ℝ → Kernel (E × E) (E × E)) (h₁ : ℝ) (f : E → ℝ) (φ : E × E → ℝ)
    (b : ℝ) : Prop :=
  (∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
    (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (μ : Measure (E × E)), IsProbabilityMeasure μ →
    Stat {0} (k h) μ → Chain Q ℱ (k h) μ x → ∀ n : ℕ, 0 < n →
    √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) / (n * h)) ≤
      √(∫ o, ((∑ i ∈ range n, f (x (i + 1) o).1) / n - ∫ y, f y ∂pr) ^ 2 ∂Q) + h ^ 2 * |b| +
        C * (1 / (n * h) + h / √(n * h) + h ^ 3)) ∧
  ∀ θ, 0 < θ → ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω)
    [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (p₀ : Measure (E × E)),
    Chain Q ℱ (k h) p₀ x → ∀ B₀ : ℝ, 1 ≤ B₀ →
    ∫⁻ z, ENNReal.ofReal (exp (θ * N z)) ∂p₀ ≤ ENNReal.ofReal B₀ → ∀ n : ℕ, 0 < n →
    √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) / (n * h)) ≤
      √(∫ o, ((∑ i ∈ range n, f (x (i + 1) o).1) / n - ∫ y, f y ∂pr) ^ 2 ∂Q) + h ^ 2 * |b| +
        C * B₀ * (1 / (n * h) + h / √(n * h) + h ^ 3)

/-- **The two-sided bound.** With `T = n h`, the error of the average of `f` over `n` steps differs from `(2 γ E|∇_v φ|² / T)^(1/2)` by at
most `h² |b| + C (1 / T + h / √T + h³)` for a stationary start, and by at most `h² |b| + C e^{θ N(z₀)} (1 / T + h / √T + h³)` for the
start `z₀`, for every `θ > 0`. -/
def Two (N : E × E → ℝ) (pr : Measure E) (γ : ℝ) (k : ℝ → Kernel (E × E) (E × E)) (h₁ : ℝ) (f : E → ℝ) (φ : E × E → ℝ)
    (b : ℝ) : Prop :=
  (∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
    (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (μ : Measure (E × E)), IsProbabilityMeasure μ →
    Stat {0} (k h) μ → Chain Q ℱ (k h) μ x → ∀ n : ℕ, 0 < n →
    |√(∫ o, ((∑ i ∈ range n, f (x (i + 1) o).1) / n - ∫ y, f y ∂pr) ^ 2 ∂Q) -
        √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) / (n * h))| ≤
      h ^ 2 * |b| + C * (1 / (n * h) + h / √(n * h) + h ^ 3)) ∧
  ∀ θ, 0 < θ → ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω)
    [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (z₀ : E × E),
    Chain Q ℱ (k h) (dirac z₀) x → ∀ n : ℕ, 0 < n →
    |√(∫ o, ((∑ i ∈ range n, f (x (i + 1) o).1) / n - ∫ y, f y ∂pr) ^ 2 ∂Q) -
        √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) / (n * h))| ≤
      h ^ 2 * |b| + C * exp (θ * N z₀) * (1 / (n * h) + h / √(n * h) + h ^ 3)

section combine

variable {N : E × E → ℝ} {pr : Measure E} {γ : ℝ} {k : ℝ → Kernel (E × E) (E × E)} {h₁ h₂ : ℝ} {f : E → ℝ} {φ : E × E → ℝ} {b : ℝ}

theorem ave_mono (H : Averages.{w} N pr γ k h₂ f φ b) (l : h₁ ≤ h₂) : Averages.{w} N pr γ k h₁ f φ b := by
  obtain ⟨⟨C, C0, A⟩, B⟩ := H
  refine ⟨⟨C, C0, fun h k0 k1 => A h k0 (k1.trans l)⟩, fun θ θ0 => ?_⟩
  obtain ⟨C, C0, A⟩ := B θ θ0
  exact ⟨C, C0, fun h k0 k1 => A h k0 (k1.trans l)⟩

theorem low_mono (H : Low.{w} N pr γ k h₂ f φ b) (l : h₁ ≤ h₂) : Low.{w} N pr γ k h₁ f φ b := by
  obtain ⟨⟨C, C0, A⟩, B⟩ := H
  refine ⟨⟨C, C0, fun h k0 k1 => A h k0 (k1.trans l)⟩, fun θ θ0 => ?_⟩
  obtain ⟨C, C0, A⟩ := B θ θ0
  exact ⟨C, C0, fun h k0 k1 => A h k0 (k1.trans l)⟩

/-- Both directions together. -/
theorem two (A : Averages.{w} N pr γ k h₁ f φ b) (L : Low.{w} N pr γ k h₁ f φ b) (l1 : h₁ ≤ 1) (N0 : ∀ z, 0 ≤ N z) (mN : Measurable N) :
    Two.{w} N pr γ k h₁ f φ b := by
  obtain ⟨⟨C, C0, H⟩, D⟩ := A
  obtain ⟨⟨C', C'0, H'⟩, D'⟩ := L
  refine ⟨?_, fun θ θ0 => ?_⟩
  · obtain ⟨q, hq⟩ : ∃ q, q = √(∫ z, φ z ^ 2 ∂pr.prod (stdGaussian E)) := ⟨_, rfl⟩
    have q0 : 0 ≤ q := by rw [hq]; exact sqrt_nonneg _
    refine ⟨2 * q + C + C', by positivity, fun h k0 k1 {Ω m0} Q _ ℱ x μ hμ sμ hc n hn => ?_⟩
    have u := (H h k0 k1 Q ℱ x μ hμ sμ hc n hn).2
    have l := H' h k0 k1 Q ℱ x μ hμ sμ hc n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have T0 : (0 : ℝ) < n * h := by positivity
    have x1 : 0 ≤ h / √(n * h) + h ^ 3 := by positivity
    have x2 : h / (n * h : ℝ) ≤ 1 / (n * h) := div_le_div_of_nonneg_right (k1.trans l1) T0.le
    have x3 : 0 ≤ 1 / (n * h : ℝ) := by positivity
    rw [← hq] at u
    have y1 : 2 / (n * h : ℝ) * q ≤ 2 * q * (1 / (n * h) + h / √(n * h) + h ^ 3) := by
      rw [show 2 / (n * h : ℝ) * q = 2 * q * (1 / (n * h)) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have y2 : C * (h / √(n * h) + h / (n * h) + h ^ 3) ≤ C * (1 / (n * h) + h / √(n * h) + h ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith) C0
    have y3 : 0 ≤ C * (1 / (n * h) + h / √(n * h) + h ^ 3) := mul_nonneg C0 (by linarith)
    have y4 : 0 ≤ C' * (1 / (n * h) + h / √(n * h) + h ^ 3) := mul_nonneg C'0 (by linarith)
    have y5 : 0 ≤ 2 * q * (1 / (n * h) + h / √(n * h) + h ^ 3) := mul_nonneg (by positivity) (by linarith)
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨C, C0, H⟩ := D θ θ0
    obtain ⟨C', C'0, H'⟩ := D' θ θ0
    refine ⟨C + C', by positivity, fun h k0 k1 {Ω m0} Q _ ℱ x z₀ hc n hn => ?_⟩
    have mo : ∫⁻ z, ENNReal.ofReal (exp (θ * N z)) ∂(dirac z₀) ≤ ENNReal.ofReal (exp (θ * N z₀)) := by
      rw [lintegral_dirac' _ (by fun_prop)]
    have B1 : 1 ≤ exp (θ * N z₀) := one_le_exp (mul_nonneg θ0.le (N0 z₀))
    have u := (H h k0 k1 Q ℱ x (dirac z₀) hc _ B1 mo n hn).2
    have l := H' h k0 k1 Q ℱ x (dirac z₀) hc _ B1 mo n hn
    have x1 : 0 ≤ exp (θ * N z₀) * (1 / (n * h : ℝ) + h / √(n * h) + h ^ 3) := by positivity
    have y1 := mul_nonneg C0 x1
    have y2 := mul_nonneg C'0 x1
    rw [abs_le]
    constructor <;> linarith

end combine

section chain

variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  {L M : E → ℝ} {F s : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν]
  {Kh : ℝ → β → E → E →L[ℝ] E} {A : E → ℝ} {κ : ℝ} {γ ℓ C α a ε h₀ : ℝ} {l : ℝ → ℝ} {z₀ : E × E}

/-- **The lower bound for the chain with the check.** The hypotheses are those of `MdlRunAve.averages`. -/
theorem low (D : Data L M F s n S ν Kh A κ) (W : Wgt L F γ ℓ C α a) (g : 0 < γ) (e1 : ε ≤ 1 / 100) (e2 : ε * Big E γ ℓ α a ≤ 1)
    (X : Lev L M F s n S Kh A l z₀ ε h₀) (X' : Lev L M F s n S Kh A l z₀ (1 / 100) h₀)
    (hS : Solvable (Nm L) {0} (volume.tilted fun x => -L x) s γ) {f : E → ℝ} {φ : E × E → ℝ} (t : Test (Nm L) {0} φ)
    (q : ∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂volume.tilted fun x => -L x) {b : ℝ}
    (O : Order2 {0} (volume.tilted fun x => -L x) (Pr s n ν Kh D.sM.continuous l z₀ γ) h₀ f b) :
    Low.{w} (Nm L) (volume.tilted fun x => -L x) γ (Pr s n ν Kh D.sM.continuous l z₀ γ) h₀ f φ b := by
  have K := kit D W g e1 e2 X X' hS
  obtain ⟨V0, q1, q2⟩ := Vh_two W D.model.one
  have t' := test_swap (by norm_num : (0 : ℝ) < 4) q2 t
  obtain ⟨M, M0, hM⟩ := O
  have tG := grad_test V0 t'
  have eG : ∀ z, gen s γ (fun y => φ y ^ 2) z - 2 * φ z * gen s γ φ z = 2 * γ * ‖gv φ z‖ ^ 2 := fun z => by
    rw [gen_sq V0 t'.1 s γ z, gv_norm]; simp only [CurveTaylor.dir]; ring
  have hb2 : ∀ h, 0 < h → h ≤ h₀ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ →
      Stat {0} (Pr s n ν Kh D.sM.continuous l z₀ γ h) μ → |∫ z, gen s γ φ z ∂μ - h ^ 2 * b| ≤ M * h ^ 3 :=
    fun h k1 k2 μ hμ sμ => by
      obtain ⟨i, j⟩ := hM h k1 k2 μ hμ sμ
      simp only [q]
      rw [integral_sub i (integrable_const _), integral_const, probReal_univ, one_smul, sub_sub]
      exact j
  -- the average of `gen φ` is the centred average of `f`
  have av : ∀ {Ω : Type w} (x : ℕ → Ω → E × E) (k : ℕ), 0 < k → (fun o => (∑ i ∈ range k, gen s γ φ (x (i + 1) o)) / k) =
      fun o => (∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂volume.tilted fun x => -L x := fun {Ω} x k hk => by
    funext o
    have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    simp only [q]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ k0]
  refine ⟨?_, fun θ θ0 => ?_⟩
  · obtain ⟨C, C0, H⟩ := DuoChain.kit_low_stat.{w} K (b := b) (D := M) g t' tG (fun z => sq_nonneg _) eG hb2
    refine ⟨C, C0, fun h k1 k2 {Ω m0} Q _ ℱ x μ hμ sμ hC k hk => ?_⟩
    have := H h k1 k2 Q ℱ x μ hμ sμ hC k hk
    rw [av x k hk] at this
    exact this
  · have θc : 0 < θ / 4 := by positivity
    obtain ⟨C, C0, H⟩ := DuoChain.kit_low.{w} K (b := b) (D := M) g t' tG (fun z => sq_nonneg _) eG hb2 θc
    refine ⟨C * exp θ, by positivity, fun h k1 k2 {Ω m0} Q _ ℱ x p₀ hC B₀ B1 hB k hk => ?_⟩
    have e1 : 1 ≤ exp θ := one_le_exp θ0.le
    have st : ∫⁻ z, ENNReal.ofReal (exp (θ / 4 * Vh L F a z)) ∂p₀ ≤ ENNReal.ofReal (exp θ * B₀) := by
      rw [ENNReal.ofReal_mul (exp_pos _).le]
      refine le_trans ?_ (mul_le_mul_right hB _)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun z => ?_
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
      calc θ / 4 * Vh L F a z ≤ θ / 4 * (4 * (1 + Nm L z)) := mul_le_mul_of_nonneg_left (q1 z) θc.le
        _ = θ + θ * Nm L z := by ring
    have := H h k1 k2 Q ℱ x p₀ hC (exp θ * B₀) (by nlinarith) st k hk
    rw [av x k hk] at this
    rw [← mul_assoc C] at this
    exact this

end chain

section statement

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]

/-- **The statement of the theorem with two-sided averages.** There are `h₁ > 0` and the kernel `k` of the algorithm with the check such
that everything in `MdlRunMain.Works` holds, and the averages along runs satisfy the two-sided bound `Two`. The first part repeats
`MdlRunMain.Works` for this `h₁` and this `k`. -/
def WorksTwo (L M : E → ℝ) (w : ι → ℝ) (g : ι → E → E) (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν] (γ κ : ℝ)
    (l : ℝ → ℝ) (z₀ : E × E) : Prop :=
  ∃ (h₁ : ℝ) (k : ℝ → Kernel (E × E) (E × E)), 0 < h₁ ∧
    (∀ h z, k h z = (ν.prod (stdGaussian E)).map (checked M l z₀ h γ κ g z)) ∧
    (∃ B, 0 ≤ B ∧ ∀ h, 0 < h → h ≤ h₁ → ∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧ Stat {0} (k h) μ ∧
      (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Stat {0} (k h) μ' → μ' = μ) ∧
      ∫⁻ z, ENNReal.ofReal (exp (1 / 128 * Nm L z)) ∂μ ≤ ENNReal.ofReal B) ∧
    (∀ q : ℕ, ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat {0} (k h) μ →
      μ.real {z | l h < Nm M z} ≤ C * h ^ q) ∧
    (∀ f : E → ℝ, Test (Nm L) {0} (fun z : E × E => f z.1) →
      (∃ φ, Test (Nm L) {0} φ ∧ (∀ z, gen (ms w g) γ φ z = f z.1 - ∫ x, f x ∂volume.tilted fun x => -L x) ∧
        ∫ z, φ z ∂(volume.tilted fun x => -L x).prod (stdGaussian E) = 0) ∧
      ∀ φ, Test (Nm L) {0} φ → (∀ z, gen (ms w g) γ φ z = f z.1 - ∫ x, f x ∂volume.tilted fun x => -L x) →
        Order2 {0} (volume.tilted fun x => -L x) k h₁ f (coeff L w g ν γ φ) ∧
          Averages.{w} (Nm L) (volume.tilted fun x => -L x) γ k h₁ f φ (coeff L w g ν γ φ) ∧
          Two.{w} (Nm L) (volume.tilted fun x => -L x) γ k h₁ f φ (coeff L w g ν γ φ)) ∧
    ∀ (q : ℕ) (θ : ℝ), 0 < θ → ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ (z : E × E) (n : ℕ),
      (draws (ν.prod (stdGaussian E))).real
        {u | ∃ k ≤ n, run (move h γ κ g) z u k ≠ run (checked M l z₀ h γ κ g) z u k} ≤ C * n * h ^ q * exp (θ * Nm L z)

/-- The statement contains the one with upper bounds. -/
theorem WorksTwo.works {L M : E → ℝ} {w : ι → ℝ} {g : ι → E → E} {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] {γ κ : ℝ}
    {l : ℝ → ℝ} {z₀ : E × E} (H : WorksTwo.{w} L M w g ν γ κ l z₀) : Works.{w} L M w g ν γ κ l z₀ := by
  obtain ⟨h₁, k, h0, hk, one, rare, ave, same⟩ := H
  exact ⟨h₁, k, h0, hk, one, rare, fun f hf => ⟨(ave f hf).1, fun φ t e => ⟨((ave f hf).2 φ t e).1, ((ave f hf).2 φ t e).2.1⟩⟩, same⟩

variable [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
  {L M : E → ℝ} {F : E → E} {w : ι → ℝ} {g : ι → E → E} {κ γ : ℝ} {l : ℝ → ℝ}

/-- The lower bound for the algorithm, with the kernel written out. -/
theorem low_algo (P : Split L F w g) (U : Gauge L M) (κ0 : 0 < κ) (γ0 : 0 < γ) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr w) b)
    (T : Check L M F (ms w g) (nB (J := J) (er w g)) (SB (er w g)) (fun x => ∑ i, ‖er w g i x‖ ^ 2) l) (z₀ : E × E)
    {k : ℝ → Kernel (E × E) (E × E)} (hk : ∀ h z, k h z = (ν.prod (stdGaussian E)).map (checked M l z₀ h γ κ g z)) :
    ∃ h₁, 0 < h₁ ∧ ∀ f : E → ℝ, Test (Nm L) {0} (fun z : E × E => f z.1) → ∀ φ, Test (Nm L) {0} φ →
      (∀ z, gen (ms w g) γ φ z = f z.1 - ∫ x, f x ∂volume.tilted fun x => -L x) →
        Low.{w} (Nm L) (volume.tilted fun x => -L x) γ k h₁ f φ (coeff L w g ν γ φ) := by
  have hS := MdlCutAll.solvable P.model P.mean γ0
  have D := data P U hN hν κ0
  obtain ⟨ℓ, C₀, α, a, W⟩ := wgt P.model γ0
  have B0 : 0 < Big E γ ℓ α a := by
    have a0 := W.a0
    have l0 := W.l0
    have α0 := W.α0
    have d0 : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    have C10 : 0 ≤ Cst γ ℓ a := by unfold Cst; positivity
    unfold Big; positivity
  obtain ⟨ε, ε0, e1, e2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 100 ∧ ε * Big E γ ℓ α a ≤ 1 :=
    ⟨min (1 / 100) (1 / Big E γ ℓ α a), by positivity, min_le_left _ _, (le_div_iff₀ B0).mp (min_le_right _ _)⟩
  obtain ⟨h₂, X₂⟩ := lev D T z₀ ε0
  obtain ⟨h₃, X₃⟩ := lev D T z₀ (by norm_num : (0 : ℝ) < 1 / 100)
  have p := lt_min X₂.h0 X₃.h0
  have X := X₂.mono p (min_le_left _ _)
  have X' := X₃.mono p (min_le_right _ _)
  have ek : k = Pr (ms w g) (nB (er w g)) ν (KB κ fun _ => er w g) U.smooth.continuous l z₀ γ :=
    funext fun h => Kernel.ext fun z => by rw [hk, trans2 P U.smooth.continuous hN l z₀ h γ κ z]
  refine ⟨min h₂ h₃, p, fun f hf φ t e => ?_⟩
  have O := order2 D W γ0 e1 e2 X X' P.cm hS hf t e
  rw [ek]
  exact low D W γ0 e1 e2 X X' hS t e O

/-- **The theorem for any check, with two-sided averages.** The hypotheses are those of `MdlRun.models_check`. -/
theorem models_check (P : Split L F w g) (U : Gauge L M) (κ0 : 0 < κ) (γ0 : 0 < γ) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr w) b)
    (T : Check L M F (ms w g) (nB (J := J) (er w g)) (SB (er w g)) (fun x => ∑ i, ‖er w g i x‖ ^ 2) l) (z₀ : E × E) :
    WorksTwo.{w} L M w g ν γ κ l z₀ := by
  obtain ⟨h₁, k, h0, hk, ⟨B, B0, one⟩, rare, ave, same⟩ := MdlRun.models_check.{w} P U κ0 γ0 hN hν T z₀
  obtain ⟨h₂, h20, H⟩ := low_algo.{w} P U κ0 γ0 hN hν T z₀ hk
  have l1 : min (min h₁ h₂) 1 ≤ h₁ := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : min (min h₁ h₂) 1 ≤ h₂ := (min_le_left _ _).trans (min_le_right _ _)
  have N0 : ∀ z, 0 ≤ Nm L z := MdlCutLaw.Nm_nonneg P.model.one
  have mN : Measurable (Nm L) := (vel_Nm' P.model.smooth.continuous).measurable
  refine ⟨min (min h₁ h₂) 1, k, by positivity, hk, ⟨B, B0, fun h a b => one h a (b.trans l1)⟩, fun q => ?_, fun f hf => ⟨(ave f hf).1,
    fun φ t e => ?_⟩, fun q θ θ0 => ?_⟩
  · obtain ⟨C, C0, R⟩ := rare q
    exact ⟨C, C0, fun h a b => R h a (b.trans l1)⟩
  · obtain ⟨O, A⟩ := (ave f hf).2 φ t e
    exact ⟨O.mono l1, ave_mono A l1, two (ave_mono A l1) (low_mono (H f hf φ t e) l2) (min_le_right _ _) N0 mN⟩
  · obtain ⟨C, C0, R⟩ := same q θ θ0
    exact ⟨C, C0, fun h a b => R h a (b.trans l1)⟩

/-- **Algorithm 2 on general models, with two-sided averages.** The hypotheses are those of `MdlRun.models`: the potential `L` is a model
that grows at least quadratically, its score is the mean of the scores `g i` with the weights `w i`, and the `g i` and their first
derivatives are at most `G e^{G |x|}`. The algorithm goes back to `z₀` before a step from a state with
`|x|² + |v|² > K log (1 / h) ^ (3 / 2)`. -/
theorem models (P : Split L F w g) {c C G : ℝ} (c0 : 0 < c) (low : ∀ x, c * ‖x‖ ^ 2 - C ≤ L x) (G0 : 0 ≤ G)
    (b0 : ∀ i x, ‖g i x‖ ≤ G * exp (G * ‖x‖)) (b1 : ∀ i x, ‖fderiv ℝ (g i) x‖ ≤ G * exp (G * ‖x‖)) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr w) b) (γ0 : 0 < γ) (κ0 : 0 < κ) {K : ℝ} (K0 : 0 < K) (z₀ : E × E) :
    WorksTwo.{w} L (fun x => ‖x‖ ^ 2) w g ν γ κ (radius K) z₀ := by
  obtain ⟨D, D0, hD⟩ := size_le (J := J) P hN G0 b0 b1
  exact models_check P (gauge_sq c0 P.model.one low) κ0 γ0 hN hν
    (check_radius D0 hD (radius_top K0) (radius_small K)) z₀

/-- **A check with the potential**, for every model. -/
theorem models_level (P : Split L F w g) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (γ0 : 0 < γ)
    (κ0 : 0 < κ) : ∃ l : ℝ → ℝ, Tendsto (fun h => l h / log (1 / h)) (𝓝[>] 0) atTop ∧
      ∀ z₀ : E × E, WorksTwo.{w} L L w g ν γ κ l z₀ := by
  obtain ⟨l, T⟩ := check_self (data P (Gauge.self P.model) hN hν κ0)
  exact ⟨l, T.top, fun z₀ => models_check P (Gauge.self P.model) κ0 γ0 hN hν T z₀⟩

end statement

section instances

open DerivNorm MdlNetBase MdlRunGrow MdlNetRun

variable {S : Type*} [Fintype S] {F : E → E} {c : ℝ} {ℓ : S → E → ℝ} {R : E → ℝ} {J : Type*} [Fintype J] [DecidableEq J]
  [MeasurableSpace (J → S)] [MeasurableSingletonClass ((J → S) × (J → S))] {ν : Measure ((J → S) × (J → S))} [IsProbabilityMeasure ν]

/-- **The theorem for every posterior of `prop:models`.** The structure `MdlNetRun.Post` is proved there for generalized linear models,
networks, hierarchical models and unknown noise levels. The datum `s` is drawn with the probability `p s > 0`. -/
theorem posterior {p : S → ℝ} (P : Post F c ℓ R) (p0 : ∀ s, 0 < p s) (p1 : ∑ s, p s = 1) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr p) b) {γ κ K : ℝ} (γ0 : 0 < γ) (κ0 : 0 < κ) (K0 : 0 < K) (z₀ : E × E) :
    WorksTwo.{w} (pot c ℓ R) (fun x => ‖x‖ ^ 2) p (score R ℓ p) ν γ κ (radius K) z₀ := by
  obtain ⟨ρ, C, ρ0, low⟩ := P.low
  have H := split P.model (c := c) (fun x => rfl) P.slow p0 p1
  have eg : ∀ s, Ge (score R ℓ p s) := fun s => P.prior.score P.loss p s
  choose A A0 hA using fun s => (eg s).2 1
  have A1 : ∀ s, A s ≤ ∑ s, A s := fun s => single_le_sum (fun i _ => A0 i) (mem_univ s)
  have B : ∀ s x, dn 1 (score R ℓ p s) x ≤ (∑ s, A s) * exp ((∑ s, A s) * ‖x‖) := fun s x =>
    ((le_abs_self _).trans (hA s x)).trans (mul_le_mul (A1 s) (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (A1 s) (norm_nonneg x)))
      (exp_pos _).le (sum_nonneg fun s _ => A0 s))
  refine models (G := ∑ s, A s) H ρ0 (C := C) (fun x => by linarith [low x]) (sum_nonneg fun s _ => A0 s) (fun s x => ?_)
    (fun s x => ?_) hN hν γ0 κ0 K0 z₀
  · refine le_trans (le_of_eq ?_) ((le_dn (zero_le_one) (score R ℓ p s) x).trans (B s x))
    rw [norm_iteratedFDeriv_zero]
  · refine le_trans (le_of_eq ?_) ((le_dn le_rfl (score R ℓ p s) x).trans (B s x))
    rw [norm_iteratedFDeriv_one]

end instances

end RTS.MdlRunTwo
