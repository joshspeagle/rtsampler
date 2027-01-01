import RTS.Accuracy.ErrorOfAverages.AverageErrorAnyStart
import RTS.Bias.ReferenceSamplers.StrongNoiseDirection

/-!
# The error of averages of the mini-batch chain (paper: `thm:averages`)

`Averages` is the statement for a target and a batch as in `thm:minibatch`: with one solution `φ` of the Poisson equation, the
bias coefficient `b` of `thm:minibatch`, and `T = k h`, the average of `f` over the first `k` positions of a chain differs from
`E f` in `L²` by at most

* `(2 γ E|∇_v φ|² / T)^(1/2) + (2 / T) (E φ²)^(1/2) + h² |b| + C (h / √T + h / T + h³)` for a stationary start,
* `(2 γ E|∇_v φ|² / T)^(1/2) + h² |b| + C B₀ (1 / T + h / √T + h³)` for a start with `∫ exp (θ N) ≤ B₀`, for every `θ > 0`.

`Full` is the condition that a nonnegative continuous function with the symmetry of the target and with mean zero vanishes. It holds
on the whole space (`full_space`).
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.TavgSpace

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

/-- **The statement of the theorem.** `N` measures growth, `pr` is the target, and `Pk s n ν Kh γ h` is the kernel of one step.
The chain `x` is any Markov chain with this kernel, on any probability space and with any filtration. -/
def Averages (N : E × E → ℝ) (Γ : Set E) (pr : Measure E) (s : E → E) (n : β → E → E) (Sh : β → E → E →L[ℝ] E)
    (ν : Measure β) (Kh : ℝ → β → E → E →L[ℝ] E) (γ : ℝ) : Prop :=
  ∃ h₂, 0 < h₂ ∧ (∀ h, 0 < h → h ≤ h₂ → One Γ (Pk s n ν Kh γ h)) ∧
    ∀ f : E → ℝ, Test N Γ (fun z : E × E => f z.1) →
      (∃ φ, Test N Γ φ ∧ (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂pr) ∧ ∫ z, φ z ∂pr.prod (stdGaussian E) = 0) ∧
      ∀ φ, Test N Γ φ → (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂pr) →
        ∃ b, b = -∫ z, T0 s γ φ z ∂pr.prod (stdGaussian E) - ∫ z, noiseTerm s n Sh ν φ z ∂pr.prod (stdGaussian E) ∧
          Order2 Γ pr (Pk s n ν Kh γ) h₂ f b ∧
          (∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
            (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (μ : Measure (E × E)), IsProbabilityMeasure μ →
            Stat Γ (Pk s n ν Kh γ h) μ → Chain Q ℱ (Pk s n ν Kh γ h) μ x → ∀ k : ℕ, 0 < k →
            MemLp (fun o => (∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂pr) 2 Q ∧
            √(∫ o, ((∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂pr) ^ 2 ∂Q) ≤
              √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) / (k * h)) +
                2 / (k * h) * √(∫ z, φ z ^ 2 ∂pr.prod (stdGaussian E)) + h ^ 2 * |b| +
                C * (h / √(k * h) + h / (k * h) + h ^ 3)) ∧
          ∀ θ, 0 < θ → ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω)
            [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (p₀ : Measure (E × E)),
            Chain Q ℱ (Pk s n ν Kh γ h) p₀ x → ∀ B₀ : ℝ, 1 ≤ B₀ →
            ∫⁻ z, ENNReal.ofReal (exp (θ * N z)) ∂p₀ ≤ ENNReal.ofReal B₀ → ∀ k : ℕ, 0 < k →
            MemLp (fun o => (∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂pr) 2 Q ∧
            √(∫ o, ((∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂pr) ^ 2 ∂Q) ≤
              √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) / (k * h)) + h ^ 2 * |b| +
                C * B₀ * (1 / (k * h) + h / √(k * h) + h ^ 3)

/-- A nonnegative continuous function with the symmetry `Γ` and mean zero vanishes. -/
def Full (Γ : Set E) (ρ : Measure (E × E)) : Prop :=
  ∀ q : E × E → ℝ, Continuous q → (∀ z, 0 ≤ q z) → ChainDecay.Inv Γ q → Integrable q ρ → ∫ z, q z ∂ρ = 0 → ∀ z, q z = 0

end statement

section kit

variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {Γ : Set E} {r : E → E}
  {m : Measure E} {U : E → ℝ} {s g : E → E} {W : E → ℝ} {S : ℕ → ℝ} {γ a κ K L C : ℝ} {n : β → E → E}
  {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν] {Kh : ℝ → β → E → E →L[ℝ] E} {M : ℕ → ℝ} {h₀ R : ℝ}

/-- The mini-batch chain satisfies the conditions of `Kit`, and its stationary means have the expansion of `thm:minibatch`. -/
theorem kit (T : Space Γ r m U s g W S γ a κ K L C) (B : BatchP Γ n Sh ν Kh M h₀ R) :
    ∃ h₂, Kit (Vq a W) Γ ((m.tilted fun x => -U x).prod (stdGaussian E)) (Pk s n ν (small h₀ Kh) γ) (gen s γ) h₂ ∧
      (∀ h, 0 < h → h ≤ h₂ → One Γ (Pk s n ν (small h₀ Kh) γ h)) ∧ Prd (Vq a W) Γ s (m.tilted fun x => -U x) ∧
      ∀ f : E → ℝ, Test (Vq a W) Γ (fun z : E × E => f z.1) → ∀ φ, Test (Vq a W) Γ φ →
        (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂m.tilted fun x => -U x) →
        Order2 Γ (m.tilted fun x => -U x) (Pk s n ν (small h₀ Kh) γ) h₂ f
          (-∫ z, T0 s γ φ z ∂(m.tilted fun x => -U x).prod (stdGaussian E) -
              ∫ z, noiseTerm s n Sh ν φ z ∂(m.tilted fun x => -U x).prod (stdGaussian E)) := by
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
  obtain ⟨R', l, N, Li, hl⟩ := noiseP T B
  have hh : 0 < min h₀ 1 := lt_min B.h0 one_pos
  obtain ⟨h₁, θ, A, h10, h11, θ0, A0, F⟩ := law T.conf N hh (min_le_right _ _) Li hl (small_pK B) T.pV T.recur T.red
  obtain ⟨θ', θ'0, iV⟩ := T.iV
  have Q := quad_of_sys Y
  have P : Prd (Vq a W) Γ s (m.tilted fun x => -U x) := prd Q T.base T.smooth T.grad T.pU T.iU (scs T) θ'0 iV
  have pp := P.prob
  obtain ⟨h₃, h30, O1, O2⟩ := everyS T B
  obtain ⟨κ₂, K₂, θ₂, h₄, κ20, -, K20, θ20, h40, h41, -, D⟩ := lyap_Pk T.conf N hh Li.l0 hl
  obtain ⟨mk, A₂, A₃, X⟩ := Pk_expands Q T.conf.γ0 (min_le_right _ _) N
  have V0 := Vq_nonneg T.conf
  have hρ : Ref (Vq a W) Γ s γ ((m.tilted fun x => -U x).prod (stdGaussian E)) :=
    ⟨inferInstance, P.int, fun φ h => int_gen Q P N h γ⟩
  refine ⟨min h₁ (min h₃ h₄), ⟨lt_min h10 (lt_min h30 h40), ((min_le_right _ _).trans (min_le_right _ _)).trans h41, V0,
    Vq_cont T.conf, T.pV, mk, fun h f mf hf => inv_P N (small_pK B) γ h mf hf,
    ⟨A₂, A₃, expands_mono X ((min_le_left _ _).trans h11)⟩, fun g hg => solve Y hρ hg,
    ⟨θ, A, θ0, A0, fun h k0 k1 => ?_⟩, ⟨θ₂, θ20, fun t t0 t1 => ?_⟩⟩, fun h k0 k1 => ?_, P, fun f hf φ t e => ?_⟩
  · have := F h k0 (k1.trans (min_le_left _ _))
    exact ⟨this.1, fun μ hμ sμ => (this.2.2 μ hμ sμ).1⟩
  · obtain ⟨c, D', c0, c1, D0, ed⟩ := exp_drift κ20 K20 t0
    refine ⟨c, D', c0, c1, D0.le, fun h k0 k1 z => ?_⟩
    have k2 := (k1.trans (min_le_right _ _)).trans (min_le_right _ _)
    exact (D h k0 k2 t t0.le t1 z).trans (ENNReal.ofReal_le_ofReal (ed h k0 (k2.trans h41) _ (V0 z)))
  · exact O1 h k0 ((k1.trans (min_le_right _ _)).trans (min_le_left _ _))
  · exact (O2 f hf φ t e).1.mono ((min_le_right _ _).trans (min_le_left _ _))

omit [MeasurableSpace E] [BorelSpace E] in
theorem grad_test {V : E × E → ℝ} (V0 : ∀ z, 0 ≤ V z) {φ : E × E → ℝ} (h : Test V Γ φ) : Test V Γ fun z => ‖gv φ z‖ ^ 2 := by
  refine ⟨SC_normsq V0 (SC_gv V0 h.1), fun g hg z => ?_⟩
  simp only [gv_norm]
  exact sum_congr rfl fun i _ => by rw [show fderiv ℝ φ (z + (g, 0)) (0, stdOrthonormalBasis ℝ E i) = _ from
    (test_dir V0 h (0, stdOrthonormalBasis ℝ E i)).2 g hg z]; rfl

end kit

section instances

variable {U : E → ℝ} {s : E → E} {γ : ℝ} {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {n : β → E → E}
  {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν] {Kh : ℝ → β → E → E →L[ℝ] E}
  {M : ℕ → ℝ} {h₀ R : ℝ} {S : ℕ → ℝ}

theorem open_gauss : IsOpenPosMeasure (stdGaussian E) := ⟨fun _ hU hne => (TextDirFar.open_pos hU hne).ne'⟩

/-- A target with a positive density on the whole space. -/
theorem full_space {Γ : Set E} (iU : Integrable fun x => exp (-U x)) :
    Full Γ ((volume.tilted fun x => -U x).prod (stdGaussian E)) := fun q cq q0 _ iq h0 z => by
  have o1 : IsOpenPosMeasure (volume.tilted fun x => -U x) := (absolutelyContinuous_tilted iU).isOpenPosMeasure
  have o2 : IsOpenPosMeasure (stdGaussian E) := open_gauss
  have ae := (integral_eq_zero_iff_of_nonneg q0 iq).mp h0
  exact congrFun (Measure.eq_of_ae_eq ae cq continuous_const) z

end instances

end RTS.TavgSpace
