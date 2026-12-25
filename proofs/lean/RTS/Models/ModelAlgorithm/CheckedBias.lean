import RTS.Models.ModelAlgorithm.CheckedStationaryLaw
import RTS.Models.ModelAlgorithm.BiasAnyPoisson
import RTS.Accuracy.ErrorOfAverages.MiniBatchAverages

/-!
# Bias of the second chain, and the conditions for its averages (paper: `thm:models`)

`kit` shows that the second chain satisfies the conditions `TavgMain.Kit` of the theorem on averages, with the weight of
`MdlRunWeight`. `order2` is the expansion of its stationary means, with the coefficient of `thm:minibatch`. Both assume that the
Poisson equation can be solved (`MinibatchInstances.Solvable`), which `MdlCutAll.solvable` proves for every model.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MdlRunKit

open MdlDefs StepExpansion StepBias RandomStep KineticRefresh RefreshExpansion StepSplitting SplitStep ChainStep ChainGenerator
  StationaryLaw BiasFormula MdlRunVel MdlRunAlg MdlRunLevel MdlRunReset MdlRunRegion MdlRunChain MdlRunExpand MdlRunWeight MdlRunDrift
  MdlRunFall MdlRunLaw
open MinibatchInstances (Solvable test_swap slow_swap)
open MinibatchBias (T0)
open GrowKernel (Msr)
open TavgMain (Kit)
open NfxBias (Order2)

section swap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {Γ : Set E}

/-- Expansions with respect to two weights that bound each other. -/
theorem expands_swap {V V' : E × E → ℝ} {c h₀ : ℝ} (hc : 0 < c) (a : ∀ z, V z ≤ c * (1 + V' z)) (b : ∀ z, V' z ≤ c * (1 + V z))
    {k : ℝ → Kernel (E × E) (E × E)} {p₁ p₂ p₃ : (E × E → ℝ) → E × E → ℝ} (X : Expands V Γ h₀ k p₁ p₂ p₃) :
    Expands V' Γ h₀ k p₁ p₂ p₃ := by
  have up : ∀ θ : ℝ, 0 < θ → ∀ z, exp (θ / c * V z) ≤ exp θ * exp (θ * V' z) := fun θ hθ z => by
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    calc θ / c * V z ≤ θ / c * (c * (1 + V' z)) := mul_le_mul_of_nonneg_left (a z) (by positivity)
      _ = _ := by field_simp
  refine ⟨fun θ hθ => ?_, fun φ hφ => test_swap hc a (X.test₁ φ (test_swap hc b hφ)),
    fun φ hφ => test_swap hc a (X.test₂ φ (test_swap hc b hφ)), fun φ hφ => test_swap hc a (X.test₃ φ (test_swap hc b hφ)),
    fun φ hφ θ hθ => ?_⟩
  · obtain ⟨η, A, η0, A0, H⟩ := X.tame (θ / c) (by positivity)
    refine ⟨η / c, exp η * (A * exp θ), by positivity, by positivity, fun h h0 h1 z => ?_⟩
    calc _ ≤ ∫⁻ y, ENNReal.ofReal (exp η) * ENNReal.ofReal (exp (η * V y)) ∂k h z := by
          refine lintegral_mono fun y => ?_
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
          refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
          calc η / c * V' y ≤ η / c * (c * (1 + V y)) := mul_le_mul_of_nonneg_left (b y) (by positivity)
            _ = _ := by field_simp
      _ ≤ ENNReal.ofReal (exp η) * ENNReal.ofReal (A * exp (θ / c * V z)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr; exact H h h0 h1 z
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ exp η * (A * (exp θ * exp (θ * V' z))) := by gcongr; exact up θ hθ z
            _ = _ := by ring
  · obtain ⟨A, A0, H⟩ := X.rem φ (test_swap hc b hφ) (θ / c) (by positivity)
    refine ⟨A * exp θ, by positivity, fun h h0 h1 z => (H h h0 h1 z).trans ?_⟩
    calc _ ≤ A * h ^ 4 * (exp θ * exp (θ * V' z)) := by gcongr; exact up θ hθ z
      _ = _ := by ring

end swap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  {L M : E → ℝ} {F s : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν]
  {Kh : ℝ → β → E → E →L[ℝ] E} {A : E → ℝ} {κ : ℝ} {γ ℓ C α a ε h₀ : ℝ} {l : ℝ → ℝ} {z₀ : E × E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem zero_pt {g : E} (hg : g ∈ ({0} : Set E)) (z : E × E) : z + (g, (0 : E)) = z := by
  rw [Set.mem_singleton_iff.mp hg]; exact add_zero z

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The weight and `L(x) + |v|²` measure the same growth. -/
theorem Vh_two (W : Wgt L F γ ℓ C α a) (one : ∀ x, 1 ≤ L x) : (∀ z, 0 ≤ Vh L F a z) ∧
    (∀ z, Vh L F a z ≤ 4 * (1 + Nm L z)) ∧ ∀ z, Nm L z ≤ 4 * (1 + Vh L F a z) := by
  have N0 := MdlCutLaw.Nm_nonneg one
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩
  all_goals have a1 := W.two one z; have a2 := N0 z; linarith [a1.1, a1.2]

/-- The second chain satisfies the conditions of the theorem on averages. -/
theorem kit (D : Data L M F s n S ν Kh A κ) (W : Wgt L F γ ℓ C α a) (g : 0 < γ) (e1 : ε ≤ 1 / 100) (e2 : ε * Big E γ ℓ α a ≤ 1)
    (X : Lev L M F s n S Kh A l z₀ ε h₀) (X' : Lev L M F s n S Kh A l z₀ (1 / 100) h₀)
    (hS : Solvable (Nm L) {0} (volume.tilted fun x => -L x) s γ) :
    Kit (Vh L F a) {0} ((volume.tilted fun x => -L x).prod (stdGaussian E)) (Pr s n ν Kh D.sM.continuous l z₀ γ)
      (gen s γ) h₀ := by
  have cM := D.sM.continuous
  obtain ⟨V0, q1, q2⟩ := Vh_two W D.model.one
  obtain ⟨A₂, A₃, Y⟩ := Pr_expands (γ := γ) D X' g
  refine ⟨X.h0, X.h1, V0, W.cont D.model.smooth.continuous, fun g hg z => by rw [zero_pt hg], fun h => Pr_markov D.msr cM γ h,
    fun h f _ _ g hg z => by rw [zero_pt hg],
    ⟨A₂, A₃, expands_swap (by norm_num) q2 q1 Y⟩, fun g hg => ?_, ?_, ⟨1 / 32, by norm_num, fun θ θ0 θ1 => ?_⟩⟩
  · obtain ⟨φ, t, e⟩ := hS g (test_swap (by norm_num) q1 hg)
    exact ⟨φ, test_swap (by norm_num) q2 t, e⟩
  · obtain ⟨B, η, B', B0, -, -, H⟩ := law D W g e1 e2 X X'
    refine ⟨1 / 256, B, by norm_num, B0, fun h h0 h1 => ?_⟩
    obtain ⟨μ, p, st, uq, m, -⟩ := H h h0 h1
    refine ⟨⟨μ, p, st⟩, fun μ' p' s' => ?_⟩
    rw [uq μ' p' s']
    refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)).trans m
    have := (W.two D.model.one z).2
    linarith
  · obtain ⟨K, K0, H⟩ := drift D W g e1 e2 X θ0 θ1
    exact ⟨θ, K, θ0, by linarith, K0, H⟩

/-- **The bias of the second chain.** The stationary mean of `f(x)` is `E f + h² b + O(h³)`, with the coefficient of `thm:minibatch`. -/
theorem order2 (D : Data L M F s n S ν Kh A κ) (W : Wgt L F γ ℓ C α a) (g : 0 < γ) (e1 : ε ≤ 1 / 100) (e2 : ε * Big E γ ℓ α a ≤ 1)
    (X : Lev L M F s n S Kh A l z₀ ε h₀) (X' : Lev L M F s n S Kh A l z₀ (1 / 100) h₀) (cs : Continuous s)
    (hS : Solvable (Nm L) {0} (volume.tilted fun x => -L x) s γ) {f : E → ℝ} (hf : Test (Nm L) {0} fun z : E × E => f z.1)
    {φ : E × E → ℝ} (t : Test (Nm L) {0} φ) (e : ∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂volume.tilted fun x => -L x) :
    Order2 {0} (volume.tilted fun x => -L x) (Pr s n ν Kh D.sM.continuous l z₀ γ) h₀ f
      (-∫ z, T0 s γ φ z ∂(volume.tilted fun x => -L x).prod (stdGaussian E) -
        ∫ z, noiseTerm s n S ν φ z ∂(volume.tilted fun x => -L x).prod (stdGaussian E)) := by
  have cM := D.sM.continuous
  have Q := vel D
  have P := prd D.model D.grad cs
  have pp := P.prob
  have mV := Q.cont.measurable
  have mk : ∀ h, IsMarkovKernel (Qr s n ν Kh cM l z₀ γ h) := fun h => Qr_markov D.msr cM γ h
  have ef : ∫ y : E × E, f y.1 ∂(volume.tilted fun x => -L x).prod (stdGaussian E) = ∫ x, f x ∂volume.tilted fun x => -L x := by
    rw [integral_fun_fst]; simp
  obtain ⟨B, η, B', B0, η0, B'0, H⟩ := law D W g e1 e2 X X'
  obtain ⟨K, K0, hK⟩ := MdlRunBias.bias mV P.int X.h1 hS (Qr_expands D X' g) (fun φ hφ => second_mean Q P D.alg γ hφ) η0 B'0 hf t
    fun z => by rw [e, ef]
  refine ⟨K, K0, fun h h0 h1 μ p st => ?_⟩
  obtain ⟨μ₁, p₁, st₁, uq, m₁, μ', p', s', m', pos⟩ := H h h0 h1
  rw [uq μ p st]
  have b := hK h h0 h1 μ' p' s' m'
  have em : μ'.map Prod.fst = μ₁.map Prod.fst := Measure.ext_of_lintegral _ fun g mg => by
    rw [lintegral_map mg measurable_fst, lintegral_map mg measurable_fst]; exact pos g mg
  have mf : Measurable f := by
    have : f = fun x => (fun z : E × E => f z.1) (x, 0) := rfl
    rw [this]; exact hf.1.1.continuous.measurable.comp (by fun_prop)
  have I : ∫ z, f z.1 ∂μ₁ = ∫ z, f z.1 ∂μ' := by
    rw [← integral_map (φ := Prod.fst) measurable_fst.aemeasurable mf.aestronglyMeasurable, ← em,
      integral_map measurable_fst.aemeasurable mf.aestronglyMeasurable]
  refine ⟨slow_int hf.1.1.continuous.measurable mV hf.1.slow' (by norm_num) ENNReal.ofReal_ne_top m₁, ?_⟩
  rw [I]
  rw [third_mean Q P D.alg γ t, ef] at b
  refine le_trans (le_of_eq ?_) b
  congr 1
  simp only [T0]; ring

end RTS.MdlRunKit
