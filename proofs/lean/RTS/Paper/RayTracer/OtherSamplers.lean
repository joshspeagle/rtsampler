import RTS.Paper.RayTracer.Lemmas
import RTS.Bias.ReferenceSamplers.NoisyUla
import RTS.Bias.ReferenceSamplers.NoisyHmcSmallStep
import RTS.Bias.ReferenceSamplers.SghmcStationaryLaw

/-!
# Other samplers (`prop:others`, Proposition 3)

The paper:

> The first is the unadjusted Langevin algorithm, which makes the steps `x' = x + ½ h² ŝ(x) + h ξ` with a new `ξ ~ N(0, I)` […]. The second
> is HMC with leapfrog steps and a new velocity after every quarter turn. The third is stochastic gradient HMC (SGHMC) with a fixed
> friction `γ`, which adds the random pushes that balance this friction as if the scores were exact.
>
> **Proposition 3 (Other samplers).** Let `π = N(0, I)`, and let the errors in (5) be standard normal. The noise raises the stationary
> variance of every coordinate by
> `σ² h²/4` (Langevin), `(π/4) σ² h` (HMC), `σ² h/(2 γ)` (SGHMC) (11)
> to leading order in `h`, for the three samplers above, where HMC is refreshed after every quarter turn and SGHMC has the friction `γ`.

**Where to look.** `langevinStep`, `hmcTrajectory` and `sghmcStep` are the three samplers, `StationaryVariance` says what the stationary
variance is, and `other_samplers` is the proposition.

**Notation.** The score of the standard normal distribution is `-y`, and `normalScore σ ζ y = -y + σ ζ` is the score with an error. A
coordinate is `⟪e, x⟫` with a vector `e` of length one. The trajectories of HMC have `K` steps with `K h = π/2`, a quarter turn.

**Differences from the paper.**
* "To leading order in `h`" is written out with a bound: the raise differs from its leading term by at most `C h²` times this term, for all
  `h ≤ h₀`, all `σ` and all dimensions.
* The proposition also says that every one of the chains has exactly one stationary distribution.
* The steps of HMC and SGHMC are written out. The leapfrog step is the step (2) of the ray tracer with the velocity `v' = v + h ŝ(y)`. A step
  of SGHMC is `x' = x + h v`, `v' = (1 - γ h) v + h ŝ(x') + √(2 γ h) ξ`.

**The conditions can hold.** They are conditions on numbers, and they are true for `h = π/(2 K)` with a large `K`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace RTS.Paper.RayTracer

set_option linter.unusedSectionVars false

/-! ### Definitions for the statement -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The score of the standard normal distribution with an error, `ŝ(y) = -y + σ ζ`. -/
def normalScore (σ : ℝ) (ζ y : E) : E := noisy (fun y => -y) σ ζ y

/-- **A step of the unadjusted Langevin algorithm**, `x' = x + ½ h² ŝ(x) + h ξ`. The random numbers are `ω = (ζ, ξ)`. -/
noncomputable def langevinStep (h σ : ℝ) (x : E) (ω : E × E) : E := x + (h ^ 2 / 2) • normalScore σ ω.1 x + h • ω.2

/-- **A leapfrog step** from `z = (x, v)`: `y = x + (h/2) v`, `v' = v + h ŝ(y)`, `x' = y + (h/2) v'`. -/
noncomputable def leapfrogStep (h σ : ℝ) (z : State E) (ζ : E) : State E :=
  (mid h z + (h / 2) • (z.2 + h • normalScore σ ζ (mid h z)), z.2 + h • normalScore σ ζ (mid h z))

/-- **A trajectory of HMC**: a new velocity `ξ = ω.1` and `K` leapfrog steps, whose errors are `ω.2 0, ω.2 1, …`. -/
noncomputable def hmcTrajectory (h σ : ℝ) (K : ℕ) (x : E) (ω : E × (ℕ → E)) : E := (path (leapfrogStep h σ) (x, ω.1) ω.2 K).1

/-- **A step of SGHMC** from `z = (x, v)`: `x' = x + h v`, `v' = (1 - γ h) v + h ŝ(x') + √(2 γ h) ξ`. The random numbers are
`ω = (ζ, ξ)`. -/
noncomputable def sghmcStep (h γ σ : ℝ) (z : State E) (ω : E × E) : State E :=
  (z.1 + h • z.2, (1 - γ * h) • z.2 + h • normalScore σ ω.1 (z.1 + h • z.2) + √(2 * γ * h) • ω.2)

/-- **The stationary variance of every coordinate is `V`**: the chain with the step `F`, whose random numbers have the distribution `ρ`, has
exactly one stationary distribution, and under this distribution every coordinate `⟪e, x⟫` of the position `x` has the variance `V`. The
position in the state `z` is `position z`. -/
def StationaryVariance {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] (F : S → Ω → S) (ρ : Measure Ω) (position : S → E)
    (V : ℝ) : Prop :=
  (∃! μ, Stationary F ρ μ) ∧ ∀ μ, Stationary F ρ μ → ∀ e : E, ‖e‖ = 1 → Var[fun z => ⟪e, position z⟫; μ] = V

end Definitions

/-! ### The three chains in the archive -/

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The variance of a coordinate under `N(0, V I)`. -/
theorem variance_gauss {V : ℝ} (hV : 0 ≤ V) {e : E} (he : ‖e‖ = 1) : Var[fun x => ⟪e, x⟫; Reference.gauss E √V] = V := by
  have m : Measurable fun x : E => ⟪e, x⟫ := by fun_prop
  rw [Reference.gauss, variance_map m.aemeasurable (by fun_prop)]
  have : (fun x : E => ⟪e, x⟫) ∘ (fun x => √V • x) = fun x => √V * ⟪e, x⟫ := funext fun x => by simp [inner_smul_right]
  have h := variance_dual_stdGaussian (E := E) (innerSL ℝ e)
  rw [innerSL_apply_norm, he, one_pow] at h
  rw [this, variance_const_mul, sq_sqrt hV]
  exact (congrArg (V * ·) h).trans (mul_one V)

/-- A chain on the positions whose only stationary distribution is `N(0, V I)`. -/
theorem stationaryVariance_of {Ω : Type*} [MeasurableSpace Ω] {F : E → Ω → E} {ρ : Measure Ω} {V : ℝ} (hV : 0 ≤ V)
    (H : ∀ μ : Measure E, IsProbabilityMeasure μ → ((μ.prod ρ).map (fun q => F q.1 q.2) = μ ↔ μ = Reference.gauss E √V)) :
    StationaryVariance F ρ (fun x => x) V := by
  have key : ∀ μ, Stationary F ρ μ ↔ μ = Reference.gauss E √V := fun μ =>
    ⟨fun h => (H μ h.prob).mp h.step, fun h => by
      have : IsProbabilityMeasure μ := by rw [h]; infer_instance
      exact ⟨this, (H μ this).mpr h⟩⟩
  exact ⟨⟨_, (key _).mpr rfl, fun y hy => (key y).mp hy⟩, fun μ hμ e he => by rw [(key μ).mp hμ, variance_gauss hV he]⟩

theorem langevin_variance {h : ℝ} (h0 : 0 < h) (h2 : h < 2) (σ : ℝ) :
    StationaryVariance (langevinStep h σ) (normalDraws E) (fun x => x) ((4 + σ ^ 2 * h ^ 2) / (4 - h ^ 2)) := by
  have p : 0 < 4 - h ^ 2 := by nlinarith
  refine stationaryVariance_of (by positivity) fun μ hμ => ?_
  rw [← UlaNoise.stationary_iff h0 h2 σ μ]
  rfl

theorem leap_path (h σ : ℝ) (x v : E) (ζ : ℕ → E) (n : ℕ) : path (leapfrogStep h σ) (x, v) ζ n = Reference.leap h σ x v ζ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [path, ih]; rfl

/-- The chain of the ends of the HMC trajectories. -/
theorem hmc_law (h σ : ℝ) (K : ℕ) (μ : Measure E) [IsProbabilityMeasure μ] :
    (μ.prod ((stdGaussian E).prod (Measure.infinitePi fun _ : ℕ => stdGaussian E))).map (fun q => hmcTrajectory h σ K q.1 q.2) =
      Reference.hmcStep h σ K μ := by
  have ext_meas : Measurable fun (η : Fin K → E) (k : ℕ) => if hk : k < K then η ⟨k, hk⟩ else 0 := by
    refine measurable_pi_iff.mpr fun k => ?_
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  have ms : Measurable fun q : State E × E => leapfrogStep h σ q.1 q.2 := by
    unfold leapfrogStep mid normalScore noisy; fun_prop
  have mG : Measurable fun w : E × (E × (Fin K → E)) =>
      (Reference.leap h σ w.1 w.2.1 (fun k => if hk : k < K then w.2.2 ⟨k, hk⟩ else 0) K).1 := by
    simp only [← leap_path]
    exact ((path_meas ms K).comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (ext_meas.comp (measurable_snd.comp measurable_snd)))).fst
  have r := draws_fin (stdGaussian E) (g := id) measurable_id K
  rw [Measure.map_id] at r
  have mr : Measurable fun (ω : ℕ → E) (i : Fin K) => id (ω i) := by fun_prop
  have e : μ.prod ((stdGaussian E).prod (Measure.pi fun _ : Fin K => stdGaussian E)) =
      (μ.prod ((stdGaussian E).prod (Measure.infinitePi fun _ : ℕ => stdGaussian E))).map
        (Prod.map id (Prod.map id fun ω (i : Fin K) => id (ω i))) := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap mr), ← Measure.map_prod_map _ _ measurable_id mr, r,
      Measure.map_id, Measure.map_id]
  rw [Reference.hmcStep, e, Measure.map_map mG (measurable_id.prodMap (measurable_id.prodMap mr))]
  congr 1
  funext q
  simp only [hmcTrajectory, Function.comp_apply, Prod.map, id, ← leap_path]
  exact congrArg Prod.fst (path_congr _ _ fun k hk => by simp [hk])

/-- SGHMC in the archive has the states `(x, v) = (z 0, z 1)`. -/
theorem sghmc_variance {h γ : ℝ} (h0 : 0 < h) (hγ : 0 < γ) (hs : h ^ 2 + 2 * γ * h < 4) (σ : ℝ) :
    StationaryVariance (sghmcStep h γ σ) (normalDraws E) (Prod.fst : State E → E)
      ((h ^ 2 * σ ^ 2 + 2 * γ * h) * (2 - γ * h) / (γ * h * (4 - 2 * γ * h - h ^ 2))) := by
  let J : (Fin 2 → E) ≃ᵐ E × E := MeasurableEquiv.finTwoArrow
  have hQ : 0 ≤ 2 * γ * h := by positivity
  have mu : Measurable fun q : (Fin 2 → E) × (Fin 2 → E) => Sghmc.update h γ σ (2 * γ * h) q.1 q.2 := by
    refine measurable_pi_iff.mpr fun i => ?_
    fin_cases i
    · change Measurable fun q : (Fin 2 → E) × (Fin 2 → E) => q.1 0 + h • q.1 1
      fun_prop
    · change Measurable fun q : (Fin 2 → E) × (Fin 2 → E) =>
        (1 - γ * h) • q.1 1 + h • (-(q.1 0 + h • q.1 1) + σ • q.2 0) + √(2 * γ * h) • q.2 1
      fun_prop
  have mF : Measurable fun q : State E × (E × E) => sghmcStep h γ σ q.1 q.2 := by
    unfold sghmcStep normalScore noisy; fun_prop
  have draws : (Measure.pi fun _ : Fin 2 => stdGaussian E).map J = normalDraws E := by
    exact (measurePreserving_finTwoArrow (stdGaussian E)).map_eq
  -- One step of the paper is one step of the archive.
  have key : ∀ μ' : Measure (Fin 2 → E), IsProbabilityMeasure μ' →
      ((μ'.map J).prod (normalDraws E)).map (fun q => sghmcStep h γ σ q.1 q.2) = (Sghmc.law h γ σ (2 * γ * h) μ').map J := fun μ' _ => by
    rw [← draws, Measure.map_prod_map _ _ J.measurable J.measurable, Measure.map_map mF (J.measurable.prodMap J.measurable), Sghmc.law,
      Measure.map_map J.measurable mu]
    rfl
  have iff : ∀ μ, Stationary (sghmcStep h γ σ) (normalDraws E) μ ↔ μ = (LinearLaw.block E (Sghmc.root h γ σ (2 * γ * h))).map J := by
    intro μ
    constructor
    · rintro ⟨p, st⟩
      have p' : IsProbabilityMeasure (μ.map J.symm) := (Measure.isProbabilityMeasure_map_iff J.symm.measurable.aemeasurable).mpr p
      have back : (μ.map J.symm).map J = μ := by rw [Measure.map_map J.measurable J.symm.measurable]; simp
      have k := key _ p'
      rw [back, st] at k
      have k2 := congrArg (Measure.map J.symm) k
      rw [Measure.map_map J.symm.measurable J.measurable] at k2
      simp only [MeasurableEquiv.symm_comp_self, Measure.map_id] at k2
      rw [← (Sghmc.stationary_iff h0 hγ hQ hs _).mp k2.symm, back]
    · rintro rfl
      have p' : IsProbabilityMeasure (LinearLaw.block E (Sghmc.root h γ σ (2 * γ * h))) := inferInstance
      exact ⟨(Measure.isProbabilityMeasure_map_iff J.measurable.aemeasurable).mpr p', by
        rw [key _ p', (Sghmc.stationary_iff h0 hγ hQ hs _).mpr rfl]⟩
  refine ⟨⟨_, (iff _).mpr rfl, fun y hy => (iff y).mp hy⟩, fun μ hμ e he => ?_⟩
  have p1 : 0 < 4 - 2 * γ * h - h ^ 2 := by linarith
  have p2 : 0 < 2 - γ * h := by nlinarith [sq_nonneg h]
  have m : Measurable fun x : E => ⟪e, x⟫ := by fun_prop
  have k := Sghmc.kick_law (E := E) (σ := σ) h0 hγ hQ hs
  rw [(iff μ).mp hμ, variance_map (by fun_prop) J.measurable.aemeasurable]
  have e1 : (fun z : State E => ⟪e, z.1⟫) ∘ J = (fun x : E => ⟪e, x⟫) ∘ fun z : Fin 2 → E => z 0 := rfl
  rw [e1, ← variance_map m.aemeasurable (measurable_pi_apply 0).aemeasurable, k, variance_gauss (by positivity) he]

end Bridge

/-! ### The theorem -/

section Theorem

/-- **Proposition 3 (Other samplers).** -/
theorem other_samplers {γ : ℝ} (hγ : 0 < γ) : ∃ C h₀ : ℝ, 0 < h₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h σ : ℝ),
      0 < h → h ≤ h₀ →
      -- the unadjusted Langevin algorithm
      (∃ V₀ V : ℝ, StationaryVariance (langevinStep h 0) (normalDraws E) (fun x => x) V₀ ∧
        StationaryVariance (langevinStep h σ) (normalDraws E) (fun x => x) V ∧
        |V - V₀ - σ ^ 2 * h ^ 2 / 4| ≤ C * h ^ 2 * (σ ^ 2 * h ^ 2 / 4)) ∧
      -- HMC with a new velocity after every quarter turn
      (∀ K : ℕ, K * h = π / 2 →
        ∃ V₀ V : ℝ, StationaryVariance (hmcTrajectory h 0 K) ((stdGaussian E).prod (Measure.infinitePi fun _ => stdGaussian E)) (fun x => x) V₀ ∧
        StationaryVariance (hmcTrajectory h σ K) ((stdGaussian E).prod (Measure.infinitePi fun _ => stdGaussian E)) (fun x => x) V ∧
        |V - V₀ - π / 4 * σ ^ 2 * h| ≤ C * h ^ 2 * (π / 4 * σ ^ 2 * h)) ∧
      -- SGHMC with the friction `γ`
      (∃ V₀ V : ℝ, StationaryVariance (sghmcStep h γ 0) (normalDraws E) (Prod.fst : State E → E) V₀ ∧
        StationaryVariance (sghmcStep h γ σ) (normalDraws E) (Prod.fst : State E → E) V ∧
        |V - V₀ - σ ^ 2 * h / (2 * γ)| ≤ C * h ^ 2 * (σ ^ 2 * h / (2 * γ))) := by
  obtain ⟨C, h₁, C0, h10, h11, H⟩ := HmcSmallStep.small_step (ϑ := π / 2) (by positivity) (by simp)
  have HH : HmcSmallStep.HH (π / 2) = π / 4 := by rw [HmcSmallStep.HH]; simp [mul_div_cancel₀]
  have pi3 := pi_gt_three
  refine ⟨2 * (C + 1), min h₁ (min (1 / (2 * (C + 1))) (1 / γ)), by positivity, fun E _ _ _ _ _ h σ h0 hh => ?_⟩
  have a1 : h ≤ h₁ := hh.trans (min_le_left _ _)
  have a2 : h ≤ 1 / (2 * (C + 1)) := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have a3 : h ≤ 1 / γ := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h1 : h ≤ 1 := a1.trans h11
  have hC : (C + 1) * h ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at a2; linarith
  have hg : γ * h ≤ 1 := by rw [le_div_iff₀ hγ] at a3; linarith
  have q1 : h ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  refine ⟨⟨_, _, langevin_variance h0 (by linarith) 0, langevin_variance h0 (by linarith) σ, ?_⟩, fun K hK => ?_, ?_⟩
  · have p : 0 < 4 - h ^ 2 := by linarith
    have e : (4 + σ ^ 2 * h ^ 2) / (4 - h ^ 2) - (4 + 0 ^ 2 * h ^ 2) / (4 - h ^ 2) - σ ^ 2 * h ^ 2 / 4 =
        h ^ 2 / (4 - h ^ 2) * (σ ^ 2 * h ^ 2 / 4) := by field_simp; ring
    rw [e, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ p]
    nlinarith [sq_nonneg h, mul_nonneg C0 (sq_nonneg h)]
  · -- HMC
    have var : ∀ σ : ℝ, ∃ V, |V - 1 + h ^ 2 / 4 - π / 4 * σ ^ 2 * h| ≤ C * σ ^ 2 * h ^ 3 ∧
        StationaryVariance (hmcTrajectory h σ K) ((stdGaussian E).prod (Measure.infinitePi fun _ => stdGaussian E)) (fun x => x) V := by
      intro σ
      obtain ⟨b, hb, Hb⟩ := H K h σ h0 a1 hK
      rw [HH] at hb
      have b0 : 0 ≤ 1 + b := by
        have l := (abs_le.mp hb).1
        have s0 : 0 ≤ σ ^ 2 * h := by positivity
        have : C * σ ^ 2 * h ^ 3 ≤ 1 / 2 * (σ ^ 2 * h) := by
          have : C * h ^ 2 ≤ 1 / 2 := by nlinarith
          calc C * σ ^ 2 * h ^ 3 = C * h ^ 2 * (σ ^ 2 * h) := by ring
            _ ≤ 1 / 2 * (σ ^ 2 * h) := mul_le_mul_of_nonneg_right this s0
        nlinarith
      refine ⟨1 + b, by rwa [show 1 + b - 1 + h ^ 2 / 4 - π / 4 * σ ^ 2 * h = b + h ^ 2 / 4 - π / 4 * σ ^ 2 * h by ring],
        stationaryVariance_of b0 fun μ hμ => ?_⟩
      rw [hmc_law]
      exact Hb E μ
    obtain ⟨V₀, e0, s0⟩ := var 0
    obtain ⟨V, e, s⟩ := var σ
    refine ⟨V₀, V, s0, s, ?_⟩
    have z : V₀ - 1 + h ^ 2 / 4 = 0 := by simpa using e0
    have r : V - V₀ - π / 4 * σ ^ 2 * h = V - 1 + h ^ 2 / 4 - π / 4 * σ ^ 2 * h := by linarith
    rw [r]
    refine e.trans ?_
    have s0 : 0 ≤ σ ^ 2 * h ^ 3 := by positivity
    have : C ≤ 2 * (C + 1) * (π / 4) := by nlinarith
    calc C * σ ^ 2 * h ^ 3 = C * (σ ^ 2 * h ^ 3) := by ring
      _ ≤ 2 * (C + 1) * (π / 4) * (σ ^ 2 * h ^ 3) := mul_le_mul_of_nonneg_right this s0
      _ = 2 * (C + 1) * h ^ 2 * (π / 4 * σ ^ 2 * h) := by ring
  · have p1 : 0 < 4 - 2 * γ * h - h ^ 2 := by nlinarith
    have hs : h ^ 2 + 2 * γ * h < 4 := by linarith
    refine ⟨_, _, sghmc_variance h0 hγ hs 0, sghmc_variance h0 hγ hs σ, ?_⟩
    have e : (h ^ 2 * σ ^ 2 + 2 * γ * h) * (2 - γ * h) / (γ * h * (4 - 2 * γ * h - h ^ 2)) -
        (h ^ 2 * 0 ^ 2 + 2 * γ * h) * (2 - γ * h) / (γ * h * (4 - 2 * γ * h - h ^ 2)) - σ ^ 2 * h / (2 * γ) =
        h ^ 2 / (4 - 2 * γ * h - h ^ 2) * (σ ^ 2 * h / (2 * γ)) := by
      have a := (mul_pos (mul_pos hγ h0) p1).ne'
      have b : 2 * γ ≠ 0 := by positivity
      rw [div_sub_div_same, div_sub_div _ _ a b, div_mul_div_comm, div_eq_div_iff (mul_ne_zero a b) (mul_ne_zero p1.ne' b)]
      ring
    rw [e, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ p1]
    nlinarith [sq_nonneg h, mul_nonneg C0 (sq_nonneg h)]

end Theorem

end RTS.Paper.RayTracer
