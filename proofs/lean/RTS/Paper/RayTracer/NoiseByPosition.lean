import RTS.Paper.RayTracer.PositionLimit
import RTS.Bias.ReferenceSamplers.ConstantFrictionUniform

/-!
# State-dependent noise (`prop:position`, Proposition 10)

The paper:

> **Proposition 10 (State-dependent noise).** Let the gradient errors depend on the position, with `ζ ~ N(0, I)` drawn independently at each step.
>
> (i) Let `log π` be twice continuously differentiable, and let the errors be `h^{-1/2} G(x) ζ` with a locally Lipschitz `D × D` matrix `G(x)`. As `h → 0` at
> fixed `D`, the unrefreshed ray tracer converges from every start in finite-dimensional distributions to a diffusion. This diffusion leaves `ρ` invariant if
> and only if the noise is isotropic at every position, `G(x) G(x)ᵀ = g(x)² I`, where the amplitude `g(x)` may vary with `x`.
>
> (ii) Let `π = N(0, I)`, and let the errors be `σ(x) ζ`, where `σ(x)² = σ̄² φ_β(x₁)` with slope `0 < β ≤ 1` and `φ_β(z) = c_β exp(max{-2, min{2, β z - ½
> β²}})`, where `c_β` normalizes `E_π φ_β(x₁) = 1`. Run SGHMC with average-calibrated friction `γ = σ̄² h/2` and zero added noise. For fixed `γ` and all
> sufficiently small `h`, stationary distributions exist and every stationary distribution satisfies `E(x₁³ - 3 x₁) = (4 γ²/(2 γ² + 1)) β + O(β³ + h)`. (29)

**Where to look.** `diffusionOperator` in `PositionLimit.lean` describes the diffusion in part (i), `noisyAt` is a score with errors of the size `σ(x)`,
`noiseProfile` is `φ_β` (`T_β`), `sghmcAt` is the step of SGHMC, and `noise_by_position` at the end is the proposition. Convergence in finite-dimensional
distributions is defined in `Process.lean`. The Online Supplement states part (ii) for every function with the conditions `Profile`
(`prop:s-profile`), and this is `noise_by_position_general`.

**Notation.** `equilibrium L` is the distribution in Proposition 1(i). A coordinate `x₁` is `⟪a, x⟫` with a vector `a` of length one. `gaussianReal 0 1` is the
standard normal distribution on the real numbers, and `σ₀` stands for `σ̄`.

**Differences from the paper.**
* "A diffusion" is written out: a Markov process whose means change at the rate that a differential operator of the second order gives. This operator contains
  the velocity, the turn toward the score, and the second derivatives along the turns toward the columns of `G(x)`.
* The process is the same for every start, and the chain converges for every distribution of the start on the states with the speed `√D`.
* "Isotropic" is written as `G(x) G(x)ᵀ = a I` with a real number `a` for every `x`. Such a number is at least zero, and `g(x)` is its square root.
* The constant `c_β` is written as one over the mean of the exponential function. `noiseProfile_mean` says that `T_β(x₁)` then has the mean one.
* `O(β³ + h)` is a bound `C (β³ + h)` for all `h ≤ h₀`. The numbers `C` and `h₀` depend on `γ` and `D`, and they do not depend on `β` and `h`. In the general
  version they also depend on the number `A` of the conditions.

**The conditions can hold.** The matrix `G(x)` of `field_example` satisfies the conditions of the part (i). The conditions of the part (ii) are conditions on
numbers, for example `σ₀ = √(2 γ/h)`, and the function `T_β` satisfies the general conditions `Profile` (`noiseProfile_conditions`).
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.Paper.RayTracer

set_option linter.unusedSectionVars false

/-! ### Definitions for the statement -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The score with errors that depend on the position**, `ŝ(y) = s(y) + σ(y) ζ`. -/
def noisyAt (s : E → E) (σ : E → ℝ) (ζ y : E) : E := s y + σ y • ζ

/-- **The function** `T_β(z) = c_β exp(max{-2, min{2, β z - ½ β²}})` of the part (ii). The constant `c_β` is one over the mean of the exponential function under
`N(0, 1)`, so that `T_β(x₁)` has the mean one. -/
noncomputable def noiseProfile (β z : ℝ) : ℝ :=
  (∫ y, exp (max (-2) (min 2 (β * y - β ^ 2 / 2))) ∂gaussianReal 0 1)⁻¹ * exp (max (-2) (min 2 (β * z - β ^ 2 / 2)))

/-- **A step of SGHMC** for `N(0, I)` with the friction `γ` and without added noise, from `z = (x, v)`: `x' = x + h v` and `v' = (1 - γ h) v + h ŝ(x')`. -/
noncomputable def sghmcAt (h γ : ℝ) (σ : E → ℝ) (z : State E) (ζ : E) : State E :=
  (z.1 + h • z.2, (1 - γ * h) • z.2 + h • noisyAt (fun y => -y) σ ζ (z.1 + h • z.2))

/-- **General conditions on a function `T_β`** in place of `noiseProfile β`, for the statement of the Online Supplement: it is continuous with values between
zero and `A`, it has the mean one under `N(0, 1)`, and it is close to `1 + β z + (β²/2)(z² - 1) + (β³/6)(z³ - 3 z)`. -/
structure Profile (A β : ℝ) (T : ℝ → ℝ) : Prop where
  continuous : Continuous T
  nonneg : ∀ z, 0 ≤ T z
  le : ∀ z, T z ≤ A
  mean : ∫ z, T z ∂gaussianReal 0 1 = 1
  near : ∀ z, |T z - 1 - β * z - β ^ 2 / 2 * (z ^ 2 - 1) - β ^ 3 / 6 * (z ^ 3 - 3 * z)| ≤ A * β ^ 4 * (1 + |z|) ^ A

end Definitions

/-! ### SGHMC, and the statement of the Online Supplement -/

section Skewness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Stationary distributions of SGHMC in the archive, which has the states `(x, v) = (z 0, z 1)`. -/
theorem sghmcAt_iff {h γ : ℝ} {σ : E → ℝ} (hσ : Measurable σ) (μ : Measure (State E)) : Stationary (sghmcAt h γ σ) (stdGaussian E) μ ↔
    ∃ μ' : Measure (Fin 2 → E), IsProbabilityMeasure μ' ∧ ConstFrictionChain.next h γ 0 σ μ' = μ' ∧ μ = μ'.map fun z => (z 0, z 1) := by
  let J : (Fin 2 → E) ≃ᵐ E × E := MeasurableEquiv.finTwoArrow
  have mF : Measurable fun q : State E × E => sghmcAt h γ σ q.1 q.2 := by
    have m1 : Measurable fun q : State E × E => q.1.1 + h • q.1.2 := by fun_prop
    have m2 : Measurable fun q : State E × E => σ (q.1.1 + h • q.1.2) := hσ.comp m1
    exact m1.prodMk (((by fun_prop : Measurable fun q : State E × E => (1 - γ * h) • q.1.2)).add
      ((m1.neg.add (m2.smul measurable_snd)).const_smul h))
  have mC := ConstFrictionChain.chain_meas (h := h) (Γ := γ) (Q₀ := 0) hσ
  have m0 : Measurable fun w : Fin 2 → E => w 0 := measurable_pi_apply 0
  have draw : (Measure.pi fun _ : Fin 2 => stdGaussian E).map (fun w => w 0) = stdGaussian E :=
    (measurePreserving_eval (fun _ : Fin 2 => stdGaussian E) 0).map_eq
  have key : ∀ μ' : Measure (Fin 2 → E), IsProbabilityMeasure μ' →
      ((μ'.map J).prod (stdGaussian E)).map (fun q => sghmcAt h γ σ q.1 q.2) = (ConstFrictionChain.next h γ 0 σ μ').map J := fun μ' _ => by
    nth_rewrite 1 [← draw]
    rw [Measure.map_prod_map _ _ J.measurable m0, Measure.map_map mF (J.measurable.prodMap m0), ConstFrictionChain.next, ConstFrictionChain.push,
      Measure.map_map J.measurable mC]
    congr 1
    funext q
    refine Prod.ext rfl ?_
    change (1 - γ * h) • q.1 1 + h • (-(q.1 0 + h • q.1 1) + σ (q.1 0 + h • q.1 1) • q.2 0) =
      (1 - γ * h) • q.1 1 + h • (-(q.1 0 + h • q.1 1) + σ (q.1 0 + h • q.1 1) • q.2 0) + √0 • q.2 1
    rw [sqrt_zero, zero_smul, add_zero]
  constructor
  · rintro ⟨p, st⟩
    have back : (μ.map J.symm).map J = μ := by rw [Measure.map_map J.measurable J.symm.measurable]; simp
    have p' : IsProbabilityMeasure (μ.map J.symm) := (Measure.isProbabilityMeasure_map_iff J.symm.measurable.aemeasurable).mpr p
    refine ⟨μ.map J.symm, p', ?_, back.symm⟩
    have k := key _ p'
    rw [back, st] at k
    have k2 := congrArg (Measure.map J.symm) k
    rw [Measure.map_map J.symm.measurable J.measurable] at k2
    simp only [MeasurableEquiv.symm_comp_self, Measure.map_id] at k2
    exact k2.symm
  · rintro ⟨μ', p', st, rfl⟩
    refine ⟨(Measure.isProbabilityMeasure_map_iff J.measurable.aemeasurable).mpr p', ?_⟩
    have k := key μ' p'
    rw [st] at k
    exact k

/-- A single function `T_β` with the conditions `Profile` is a member of a family with the conditions of the archive, and the constants of this family depend only
on `A`. The other members are exponential functions with the exponent cut at `± 1`. -/
theorem family (A : ℝ) : ∃ (M A' : ℝ) (n : ℕ), 1 ≤ M ∧ ∀ (β : ℝ) (T : ℝ → ℝ), 0 < β → β ≤ 1 → Profile A β T →
    ∃ F : ℝ → ℝ → ℝ, ConstFriction.Profile F M A' n ∧ F β = T := by
  obtain ⟨Ac, P⟩ := ConstFriction.clipped (b := 1) one_pos
  refine ⟨max A (exp (2 * 1)), max |A| |Ac|, max ⌈A⌉₊ 7, P.one.trans (le_max_right _ _), fun β T β0 β1 H =>
    ⟨fun b => if b = β then T else ConstFriction.Tc 1 b, ?_, by simp⟩⟩
  refine ⟨P.one.trans (le_max_right _ _), fun b b0 b1 => ?_, fun b b0 b1 y => ?_, fun b b0 b1 y => ?_, fun b b0 b1 y => ?_, fun b b0 b1 => ?_⟩
  · by_cases e : b = β
    · simp only [e, ↓reduceIte]; exact H.continuous
    · simp only [e, ↓reduceIte]; exact P.cont b b0 b1
  · by_cases e : b = β
    · simp only [e, ↓reduceIte]; exact H.nonneg y
    · simp only [e, ↓reduceIte]; exact P.nonneg b b0 b1 y
  · by_cases e : b = β
    · simp only [e, ↓reduceIte]; exact (H.le y).trans (le_max_left _ _)
    · simp only [e, ↓reduceIte]; exact (P.le b b0 b1 y).trans (le_max_right _ _)
  · have y1 : 1 ≤ 1 + |y| := le_add_of_nonneg_right (abs_nonneg y)
    have b4 : 0 ≤ b ^ 4 := by positivity
    by_cases e : b = β
    · simp only [e, ↓reduceIte]
      have k1 : (1 + |y|) ^ A ≤ (1 + |y|) ^ (max ⌈A⌉₊ 7) := by
        rw [← rpow_natCast]
        exact rpow_le_rpow_of_exponent_le y1 ((Nat.le_ceil A).trans (by exact_mod_cast le_max_left _ _))
      have k2 : T y - ConstFrictionMoments.T3 β y = T y - 1 - β * y - β ^ 2 / 2 * (y ^ 2 - 1) - β ^ 3 / 6 * (y ^ 3 - 3 * y) := by
        rw [ConstFrictionMoments.T3]; ring
      rw [k2]
      calc _ ≤ A * β ^ 4 * (1 + |y|) ^ A := H.near y
        _ ≤ |A| * β ^ 4 * (1 + |y|) ^ A := by gcongr; exact le_abs_self A
        _ ≤ max |A| |Ac| * β ^ 4 * (1 + |y|) ^ (max ⌈A⌉₊ 7) := by gcongr; exact le_max_left _ _
    · simp only [e, ↓reduceIte]
      calc _ ≤ Ac * b ^ 4 * (1 + |y|) ^ 7 := P.near b b0 b1 y
        _ ≤ |Ac| * b ^ 4 * (1 + |y|) ^ 7 := by gcongr; exact le_abs_self Ac
        _ ≤ max |A| |Ac| * b ^ 4 * (1 + |y|) ^ (max ⌈A⌉₊ 7) := by
            gcongr
            · exact le_max_right _ _
            · exact le_max_right _ _
  · by_cases e : b = β
    · simp only [e, ↓reduceIte]; exact H.mean
    · simp only [e, ↓reduceIte]; exact P.mean b b0 b1

/-- **The part (ii) for every function `T_β` with the conditions `Profile`**, a statement of the Online Supplement (`prop:s-profile`). Let SGHMC run on
`N(0, I)` with the errors `σ(x)² = σ₀² T(x₁)` and the friction `γ = σ₀² h/2`. For all small `h` there are stationary distributions, and each of them is
skewed. -/
theorem noise_by_position_general {A γ : ℝ} (hγ : 0 < γ) : ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ (β : ℝ) (T : ℝ → ℝ), 0 < β → β ≤ 1 → Profile A β T →
    ∀ h σ₀ : ℝ, 0 < h → h ≤ h₀ → noiseFriction σ₀ h = γ → ∀ a : E, ‖a‖ = 1 →
      (∃ μ, Stationary (sghmcAt h γ fun x => √(σ₀ ^ 2 * T ⟪a, x⟫)) (stdGaussian E) μ) ∧
      ∀ μ, Stationary (sghmcAt h γ fun x => √(σ₀ ^ 2 * T ⟪a, x⟫)) (stdGaussian E) μ →
        Integrable (fun z => ⟪a, z.1⟫ ^ 3 - 3 * ⟪a, z.1⟫) μ ∧
        |∫ z, (⟪a, z.1⟫ ^ 3 - 3 * ⟪a, z.1⟫) ∂μ - 4 * γ ^ 2 / (2 * γ ^ 2 + 1) * β| ≤ C * (β ^ 3 + h) := by
  obtain ⟨M, A', n, hM, fam⟩ := family A
  obtain ⟨C, h₀, -, h00, -, H⟩ := RevWCf.const_friction_unif (A := A') (n := n) hM E hγ
  refine ⟨C, h₀, h00, fun β T β0 β1 P h σ₀ h0 hh e a ha => ?_⟩
  obtain ⟨F, hF, eF⟩ := fam β T β0 β1 P
  have e' : 1 * (σ₀ ^ 2 * h / 2) = γ := by rw [one_mul]; exact e
  obtain ⟨ex, all⟩ := H F hF β 1 h (σ₀ ^ 2) β0 β1 le_rfl h0 hh e' a ha
  have q0 : 2 * (γ - σ₀ ^ 2 * h / 2) * h = 0 := by rw [show σ₀ ^ 2 * h / 2 = γ from e]; ring
  rw [q0, eF] at ex all
  have mσ : Measurable fun x : E => √(σ₀ ^ 2 * T ⟪a, x⟫) := by
    have mT : Measurable fun x : E => T ⟪a, x⟫ := P.continuous.measurable.comp (by fun_prop)
    exact (mT.const_mul _).sqrt
  refine ⟨?_, fun μ hμ => ?_⟩
  · obtain ⟨μ', p', st⟩ := ex
    exact ⟨_, (sghmcAt_iff mσ _).mpr ⟨μ', p', st, rfl⟩⟩
  · obtain ⟨μ', p', st, rfl⟩ := (sghmcAt_iff mσ μ).mp hμ
    obtain ⟨i1, -, b, -⟩ := all μ' p' st
    have mJ : Measurable fun z : Fin 2 → E => (z 0, z 1) := by fun_prop
    have mG : Measurable fun z : State E => ⟪a, z.1⟫ ^ 3 - 3 * ⟪a, z.1⟫ := by fun_prop
    refine ⟨(integrable_map_measure mG.aestronglyMeasurable mJ.aemeasurable).mpr i1, ?_⟩
    rw [integral_map mJ.aemeasurable mG.aestronglyMeasurable]
    simpa only [div_one, one_mul, ConstFriction.He3] using b

end Skewness

/-! ### The function `T_β` of the paper, and an example for the part (i) -/

section Examples

/-- The function `T_β` in the notation of the archive, where the bound is any number `b`. -/
theorem noiseProfile_eq (β : ℝ) : noiseProfile β = ConstFriction.Tc 2 β := by
  funext z
  rw [ConstFriction.Tc, div_eq_inv_mul]
  rfl

/-- **The function `T_β` satisfies the general conditions**, with one number `A` for all `β`. -/
theorem noiseProfile_conditions : ∃ A, ∀ β, 0 < β → β ≤ 1 → Profile A β (noiseProfile β) := by
  obtain ⟨A, P⟩ := ConstFriction.clipped two_pos
  obtain ⟨M, hM⟩ : ∃ M, M = max 7 (max (exp (2 * 2)) A) := ⟨_, rfl⟩
  have m1 : 7 ≤ M := hM ▸ le_max_left _ _
  have m2 : exp (2 * 2) ≤ M := hM ▸ (le_max_left _ _).trans (le_max_right _ _)
  have m3 : A ≤ M := hM ▸ (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M, fun β b0 b1 => ?_⟩
  rw [noiseProfile_eq]
  refine ⟨P.cont β b0 b1, P.nonneg β b0 b1, fun z => (P.le β b0 b1 z).trans m2, P.mean β b0 b1, fun z => ?_⟩
  have w : 1 ≤ 1 + |z| := by linarith [abs_nonneg z]
  have e : ConstFriction.Tc 2 β z - 1 - β * z - β ^ 2 / 2 * (z ^ 2 - 1) - β ^ 3 / 6 * (z ^ 3 - 3 * z) =
      ConstFriction.Tc 2 β z - ConstFrictionMoments.T3 β z := by unfold ConstFrictionMoments.T3; ring
  rw [e]
  have p : (1 + |z|) ^ 7 ≤ (1 + |z|) ^ M := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le w (by exact_mod_cast m1)
  have M0 : 0 ≤ M := by linarith
  exact (P.near β b0 b1 z).trans (mul_le_mul (mul_le_mul_of_nonneg_right m3 (by positivity)) p (by positivity) (by positivity))

/-- **The constant `c_β` gives `T_β(x₁)` the mean one** under `π = N(0, I)`. -/
theorem noiseProfile_mean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {β : ℝ}
    (b0 : 0 < β) (b1 : β ≤ 1) {a : E} (ha : ‖a‖ = 1) : ∫ x, noiseProfile β ⟪a, x⟫ ∂stdGaussian E = 1 := by
  obtain ⟨A, P⟩ := noiseProfile_conditions
  rw [← (P β b0 b1).mean, ← NoiseMoments.law_inner ha, integral_map (by fun_prop) (P β b0 b1).continuous.aestronglyMeasurable]

/-- **The conditions of the part (i) can hold**, for example for `N(0, I)` and `G(x) = min (1, |x|) I`, and this noise is isotropic at every position. -/
theorem field_example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ContDiff ℝ 2 (fun x : E => ‖x‖ ^ 2 / 2) ∧ Integrable (fun x : E => exp (-(‖x‖ ^ 2 / 2))) ∧
      LocallyLipschitz (fun x : E => min 1 ‖x‖ • ContinuousLinearMap.id ℝ E) ∧
      ∀ x : E, ∃ a : ℝ, (min 1 ‖x‖ • ContinuousLinearMap.id ℝ E) ∘L ContinuousLinearMap.adjoint (min 1 ‖x‖ • ContinuousLinearMap.id ℝ E) =
        a • ContinuousLinearMap.id ℝ E :=
  ⟨regular_normal.smooth.of_le (by norm_num), regular_normal.integrable, BiasNoise.ll_smul_id (lipschitzWith_one_norm.const_min 1).locallyLipschitz,
    fun _ => ⟨_, AnisoIso.cov_smul_id _⟩⟩

end Examples

/-! ### The proposition -/

section Theorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Proposition 10 (State-dependent noise).** -/
theorem noise_by_position (hD : 2 ≤ Module.finrank ℝ E) :
    -- (i) Let `log π` be twice continuously differentiable, and let the errors be `h^{-1/2} G(y) ζ` with a locally Lipschitz continuous matrix `G(y)`.
    (∀ (L : E → ℝ) (G : E → E →L[ℝ] E), ContDiff ℝ 2 L → Integrable (fun x => exp (-L x)) → LocallyLipschitz G →
      -- There is a process `P` on the states with the speed `√D`,
      ∃ P : ℝ≥0 → Kernel (State E) (State E), MarkovProcess P ∧
        (∀ (t : ℝ≥0) (z : State E), ‖z.2‖ = √(dim E) → ∀ᵐ y ∂P t z, ‖y.2‖ = √(dim E)) ∧
        -- to which the chain converges for every start with this speed.
        (∀ (start : Measure (State E)) [IsProbabilityMeasure start], (∀ᵐ z ∂start, ‖z.2‖ = √(dim E)) →
          ConvergesTo (fun h => pass h 0 fun ζ y => score L y + (√h)⁻¹ • G y ζ) (normalDraws E) start P) ∧
        -- It leaves the distribution in Proposition 1(i) invariant if and only if `G(x) G(x)ᵀ` is a multiple of the identity at every `x`.
        ((∀ t, (P t).Invariant (equilibrium L)) ↔
          ∀ x, ∃ a : ℝ, G x ∘L ContinuousLinearMap.adjoint (G x) = a • ContinuousLinearMap.id ℝ E) ∧
        -- The process is the diffusion with the operator `diffusionOperator`.
        ∀ f : State E → ℝ, ContDiff ℝ 3 f → HasCompactSupport f → ∀ (t : ℝ≥0) (z : State E), ‖z.2‖ = √(dim E) →
          ∫ y, f y ∂P t z - f z = ∫ r in (0 : ℝ)..t, ∫ y, diffusionOperator (score L) G f y ∂P r.toNNReal z) ∧
    -- (ii) Let SGHMC run on `N(0, I)` with the errors `σ(x)² = σ₀² T_β(x₁)` and the friction `γ = σ₀² h/2`.
    ∀ γ : ℝ, 0 < γ → ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ β : ℝ, 0 < β → β ≤ 1 → ∀ h σ₀ : ℝ, 0 < h → h ≤ h₀ → noiseFriction σ₀ h = γ → ∀ a : E, ‖a‖ = 1 →
      -- There are stationary distributions,
      (∃ μ, Stationary (sghmcAt h γ fun x => √(σ₀ ^ 2 * noiseProfile β ⟪a, x⟫)) (stdGaussian E) μ) ∧
      -- and under each of them `E(x₁³ - 3 x₁)` is `(4 γ²/(2 γ² + 1)) β` up to an error of at most `C (β³ + h)`.
      ∀ μ, Stationary (sghmcAt h γ fun x => √(σ₀ ^ 2 * noiseProfile β ⟪a, x⟫)) (stdGaussian E) μ →
        Integrable (fun z => ⟪a, z.1⟫ ^ 3 - 3 * ⟪a, z.1⟫) μ ∧
        |∫ z, (⟪a, z.1⟫ ^ 3 - 3 * ⟪a, z.1⟫) ∂μ - 4 * γ ^ 2 / (2 * γ ^ 2 + 1) * β| ≤ C * (β ^ 3 + h) := by
  obtain ⟨A, P⟩ := noiseProfile_conditions
  refine ⟨fun _ _ cL iL hG => diffusion_limit hD cL iL hG, fun γ hγ => ?_⟩
  obtain ⟨C, h₀, h00, H⟩ := noise_by_position_general (E := E) (A := A) hγ
  exact ⟨C, h₀, h00, fun β b0 b1 => H β _ b0 b1 (P β b0 b1)⟩

end Theorem

end RTS.Paper.RayTracer
