import RTS.Paper.RayTracer.Lemmas
import RTS.Bias.ReferenceSamplers.NoisyUla
import RTS.Bias.ReferenceSamplers.NoisyHmcSmallStep
import RTS.Bias.ReferenceSamplers.SghmcStationaryLaw

/-!
# Variable-norm samplers (`prop:others`, Proposition 3)

The paper:

> The three samplers are the unadjusted Langevin algorithm `x' = x + ½ h² ŝ(x) + h ξ`, leapfrog HMC refreshed every quarter turn, and SGHMC with fixed
> friction `γ` whose injected noise balances `γ` without subtracting `σ²`.
>
> **Proposition 3 (Variable-norm samplers).** Let `π = N(0, I)` with standard Gaussian gradient errors in (7). Each of the three samplers has exactly one
> stationary distribution, under which `x ~ N(0, V I)`. For `h ≤ 1` the noise increases the variance `V` by `σ² h²/4` (Langevin), `(π/4) σ² h` (HMC), `σ² h/(2
> γ)` (SGHMC), (13) each up to a factor between `1` and `1 + h²`, where HMC refreshes every quarter turn and SGHMC has friction `γ` with `h² + 2 γ h ≤ 3`.

**Where to look.** `langevinStep`, `hmcTrajectory` and `sghmcStep` are the three samplers, `StationaryNormal` says what the stationary
law is, and `other_samplers` is the proposition.

**Notation.** The score of the standard normal distribution is `-y`, and `normalScore σ ζ y = -y + σ ζ` is the score with an error. The trajectories of HMC
have `K` steps, and `K h = π/2` is a quarter turn.

**Differences from the paper.**
* The increase is given exactly or with a better bound, for `h < 2` (Langevin), `h ≤ 1` (HMC) and `h² + 2 γ h < 4` (SGHMC). It is `σ² h²/(4 - h²)`, `(π/4) σ² h (1 + r)`
  with `0 ≤ r ≤ h²`, and `(σ² h/(2 γ)) (1 + h²/(4 - h² - 2 γ h))`. The factors of the paper follow, because `4 - h² ≥ 3` and `4 - h² - 2 γ h ≥ 1`.
* The whole variance is given: `4/(4 - h²)` for the Langevin algorithm, `1 - h²/4` for HMC and `1 + h²/(4 - h² - 2 γ h)` for SGHMC are the values without noise.
* HMC is included for every number `K` of steps with `sin Θ ≠ 0`, where `Θ = 2 K arcsin(h/2)`. This is `thm:s-others`(ii).
* The steps of HMC and SGHMC are written out. The leapfrog step is the step (4) of the ray tracer with the velocity `v' = v + h ŝ(y)`. A step
  of SGHMC is `x' = x + h v`, `v' = (1 - γ h) v + h ŝ(x') + √(2 γ h) ξ`.

**The conditions can hold.** They are conditions on numbers, and they are true for `h = π/(2 K)` with `K ≥ 2` and `γ = 1`.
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

/-- **Exactly one stationary law, with normal positions of the variance `V` in every coordinate**: the chain with the step `F`, whose random numbers have the
distribution `ρ`, has exactly one stationary distribution, and the position has the distribution `N(0, V I)` under it. This is the distribution of `√V ζ` with a
standard normal vector `ζ`, so the coordinates are independent. The position in the state `z` is `position z`. -/
def StationaryNormal [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] (F : S → Ω → S)
    (ρ : Measure Ω) (position : S → E) (V : ℝ) : Prop :=
  0 ≤ V ∧ ∃ μ, (∀ μ', Stationary F ρ μ' ↔ μ' = μ) ∧ μ.map position = (stdGaussian E).map fun ζ => √V • ζ

/-- **The factor of `σ²` for HMC**: with `Θ = 2 K arcsin(h/2)` and `χ = √(1 - h²/4)` it is `(K h² - (h/χ) sin Θ cos Θ)/(2 sin² Θ)`. -/
noncomputable def hmcFactor (K : ℕ) (h : ℝ) : ℝ :=
  (K * h ^ 2 - h / √(1 - h ^ 2 / 4) * sin (K * (2 * arcsin (h / 2))) * cos (K * (2 * arcsin (h / 2)))) / (2 * sin (K * (2 * arcsin (h / 2))) ^ 2)

end Definitions

/-! ### The three chains in the archive -/

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A chain on the positions whose only stationary distribution is `N(0, V I)`. -/
theorem stationaryNormal_of {Ω : Type*} [MeasurableSpace Ω] {F : E → Ω → E} {ρ : Measure Ω} {V : ℝ} (hV : 0 ≤ V)
    (H : ∀ μ : Measure E, IsProbabilityMeasure μ → ((μ.prod ρ).map (fun q => F q.1 q.2) = μ ↔ μ = Reference.gauss E √V)) :
    StationaryNormal F ρ (fun x => x) V := by
  refine ⟨hV, Reference.gauss E √V, fun μ => ⟨fun h => (H μ h.prob).mp h.step, fun h => ?_⟩, Measure.map_id⟩
  have : IsProbabilityMeasure μ := by rw [h]; infer_instance
  exact ⟨this, (H μ this).mpr h⟩

theorem langevin_law {h : ℝ} (h0 : 0 < h) (h2 : h < 2) (σ : ℝ) :
    StationaryNormal (langevinStep h σ) (normalDraws E) (fun x => x) ((4 + σ ^ 2 * h ^ 2) / (4 - h ^ 2)) := by
  have p : 0 < 4 - h ^ 2 := by nlinarith
  refine stationaryNormal_of (by positivity) fun μ hμ => ?_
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
theorem sghmc_law {h γ : ℝ} (h0 : 0 < h) (hγ : 0 < γ) (hs : h ^ 2 + 2 * γ * h < 4) (σ : ℝ) :
    StationaryNormal (sghmcStep h γ σ) (normalDraws E) (Prod.fst : State E → E)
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
  have p1 : 0 < 4 - 2 * γ * h - h ^ 2 := by linarith
  have p2 : 0 < 2 - γ * h := by nlinarith [sq_nonneg h]
  refine ⟨by positivity, _, iff, ?_⟩
  rw [Measure.map_map measurable_fst J.measurable]
  exact Sghmc.kick_law (E := E) (σ := σ) h0 hγ hQ hs

/-- The factor of HMC is `h²` times a sum of squares, divided by `sin² Θ`. -/
theorem hmcFactor_nonneg {h : ℝ} (h0 : 0 < h) (h2 : h < 2) {K : ℕ} (hs : sin (K * (2 * arcsin (h / 2))) ≠ 0) : 0 ≤ hmcFactor K h := by
  obtain ⟨p1, p2, p3⟩ := Reference.hmc_angle h0 h2
  have k := Reference.sum_sin_sq (2 * arcsin (h / 2)) K
  have hsin : sin (2 * arcsin (h / 2)) = h * √(1 - h ^ 2 / 4) := by
    rw [show 2 * arcsin (h / 2) = 2 * (2 * arcsin (h / 2) / 2) by ring, sin_two_mul, p1, p2]; ring
  rw [hsin, sin_two_mul, mul_assoc 2 (sin _)] at k
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ k ∈ Finset.range K, sin ((K - k - 1 / 2 : ℝ) * (2 * arcsin (h / 2))) ^ 2 := ⟨_, rfl⟩
  have S0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← hS] at k
  have e : K * h ^ 2 - h / √(1 - h ^ 2 / 4) * (sin (K * (2 * arcsin (h / 2))) * cos (K * (2 * arcsin (h / 2)))) = 2 * h ^ 2 * S := by
    generalize sin (K * (2 * arcsin (h / 2))) * cos (K * (2 * arcsin (h / 2))) = a at k ⊢
    generalize √(1 - h ^ 2 / 4) = χ at p3 k ⊢
    have n := p3.ne'
    have k' : a = χ * h * (K - 2 * S) := by linarith
    rw [k']
    field_simp; ring
  rw [hmcFactor, mul_assoc (h / _), e]
  positivity

/-- **The factor of HMC for a quarter turn** is `(π/4) h` up to the relative error `h²`. -/
theorem quarter_turn {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) {K : ℕ} (hK : K * h = π / 2) :
    sin (K * (2 * arcsin (h / 2))) ≠ 0 ∧ π / 4 * h ≤ hmcFactor K h ∧ hmcFactor K h ≤ π / 4 * h * (1 + h ^ 2) := by
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have p3 := pi_gt_three
  have p4 := pi_lt_d2
  obtain ⟨t, ht⟩ : ∃ t, t = h ^ 2 := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have t1 : t ≤ 1 := by rw [ht]; exact pow_le_one₀ h0.le h1
  obtain ⟨a1, a2⟩ := HmcSmallStep.arcsin_near (by positivity : 0 ≤ h / 2) (by linarith)
  -- The angle exceeds a quarter turn by a small `e`.
  obtain ⟨e, he⟩ : ∃ e, e = K * (2 * arcsin (h / 2)) - π / 2 := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by have := mul_le_mul_of_nonneg_left a1 K0; rw [he, ← hK]; linarith
  have e1 : e ≤ π / 8 * t := by
    have k := mul_le_mul_of_nonneg_left a2 K0
    have k2 : (K : ℝ) * (h / 2 + (h / 2) ^ 3) = π / 4 + π / 16 * t := by
      rw [ht, show (K : ℝ) * (h / 2 + (h / 2) ^ 3) = K * h * (1 / 2 + h ^ 2 / 8) by ring, hK]; ring
    rw [he]; linarith
  have eT : K * (2 * arcsin (h / 2)) = e + π / 2 := by rw [he]; ring
  rw [hmcFactor, eT, sin_add_pi_div_two, cos_add_pi_div_two]
  have s0 : 0 ≤ sin e := sin_nonneg_of_nonneg_of_le_pi e0 (by nlinarith)
  have s1 : sin e ≤ π / 8 * t := (sin_le e0).trans e1
  have c0 : 0 < cos e := cos_pos_of_mem_Ioo ⟨by linarith, by nlinarith⟩
  have c1 : cos e ≤ 1 := cos_le_one e
  have cs := sin_sq_add_cos_sq e
  have w := HmcSmallStep.chi_near h0 h1
  obtain ⟨w', hw⟩ : ∃ w, w = 1 / √(1 - h ^ 2 / 4) := ⟨_, rfl⟩
  have w0 : 0 ≤ w' := by rw [hw]; positivity
  have w1 : w' ≤ 1 + t := by rw [← hw, ← ht] at w; linarith [(abs_le.mp w).2]
  generalize sin e = S at *
  generalize cos e = c at *
  have r : (K * h ^ 2 - h / √(1 - h ^ 2 / 4) * c * -S) / (2 * c ^ 2) = h / 2 * ((π / 2 + w' * (S * c)) / c ^ 2) := by
    rw [hw, ← hK]; field_simp; ring
  have c2 : 0 < c ^ 2 := by positivity
  have Sc : 0 ≤ S * c := mul_nonneg s0 c0.le
  refine ⟨c0.ne', ?_, ?_⟩
  · rw [r, show π / 4 * h = h / 2 * (π / 2) by ring]
    refine mul_le_mul_of_nonneg_left ((le_div_iff₀ c2).mpr ?_) (by positivity)
    nlinarith [mul_nonneg w0 Sc, sq_nonneg S]
  · rw [r, show π / 4 * h * (1 + h ^ 2) = h / 2 * (π / 2 * (1 + t)) by rw [ht]; ring]
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ c2).mpr ?_) (by positivity)
    have g1 : w' * (S * c) ≤ (1 + t) * (π / 8 * t) :=
      mul_le_mul w1 ((mul_le_of_le_one_right s0 c1).trans s1) Sc (by linarith)
    have g2 : S ^ 2 ≤ (π / 8 * t) ^ 2 := pow_le_pow_left₀ s0 s1 2
    have g3 : (π / 8) ^ 2 ≤ 1 / 5 := by nlinarith
    have g4 : S ^ 2 ≤ t / 5 := g2.trans (by rw [mul_pow]; nlinarith [mul_nonneg t0.le (sub_nonneg.mpr t1)])
    have g5 : c ^ 2 = 1 - S ^ 2 := by linarith
    have g6 : (1 + t) * S ^ 2 ≤ 2 * (t / 5) := mul_le_mul (by linarith) g4 (sq_nonneg S) (by norm_num)
    rw [g5]
    have g7 : (1 + t) * (π / 8 * t) ≤ 2 * (π / 8 * t) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have g8 := mul_le_mul_of_nonneg_left g6 (by positivity : 0 ≤ π / 2)
    nlinarith [mul_pos pi_pos t0]

end Bridge

/-! ### The proposition -/

section Theorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Proposition 3 (Variable-norm samplers).** Each chain has exactly one stationary distribution, and the position is normal under it. The term with `σ²` is
the increase of the variance by the noise. -/
theorem other_samplers {h : ℝ} (h0 : 0 < h) (σ : ℝ) :
    -- the unadjusted Langevin algorithm
    (h < 2 → StationaryNormal (langevinStep h σ) (normalDraws E) (fun x => x) (4 / (4 - h ^ 2) + σ ^ 2 * h ^ 2 / (4 - h ^ 2))) ∧
    -- HMC with `K` steps between two refreshes
    (∀ K : ℕ, h < 2 → sin (K * (2 * arcsin (h / 2))) ≠ 0 →
      StationaryNormal (hmcTrajectory h σ K) ((stdGaussian E).prod (Measure.infinitePi fun _ => stdGaussian E)) (fun x => x)
        (1 - h ^ 2 / 4 + σ ^ 2 * hmcFactor K h)) ∧
    -- For a quarter turn the factor of `σ²` is `(π/4) h` up to the relative error `h²`.
    (∀ K : ℕ, h ≤ 1 → K * h = π / 2 →
      sin (K * (2 * arcsin (h / 2))) ≠ 0 ∧ π / 4 * h ≤ hmcFactor K h ∧ hmcFactor K h ≤ π / 4 * h * (1 + h ^ 2)) ∧
    -- SGHMC with the friction `γ`
    ∀ γ : ℝ, 0 < γ → h ^ 2 + 2 * γ * h < 4 → StationaryNormal (sghmcStep h γ σ) (normalDraws E) (Prod.fst : State E → E)
      ((1 + σ ^ 2 * h / (2 * γ)) * (1 + h ^ 2 / (4 - h ^ 2 - 2 * γ * h))) := by
  refine ⟨fun h2 => ?_, fun K h2 hs => ?_, fun K h1 hK => quarter_turn h0 h1 hK, fun γ hγ hs => ?_⟩
  · rw [← add_div]; exact langevin_law h0 h2 σ
  · obtain ⟨p1, p2, p3⟩ := Reference.hmc_angle h0 h2
    have H := fun (μ : Measure E) (_ : IsProbabilityMeasure μ) => Reference.hmc_stationary_iff h0 p1 p2 p3 σ K hs rfl μ
    have e : 1 - h ^ 2 / 4 + σ ^ 2 * hmcFactor K h = 1 + (-h ^ 2 / 4 + σ ^ 2 * hmcFactor K h) := by ring
    rw [e]
    refine stationaryNormal_of ?_ fun μ hμ => by rw [hmc_law]; exact H μ hμ
    nlinarith [mul_nonneg (sq_nonneg σ) (hmcFactor_nonneg h0 h2 hs)]
  · have p1 : 0 < 4 - 2 * γ * h - h ^ 2 := by linarith
    have e : (1 + σ ^ 2 * h / (2 * γ)) * (1 + h ^ 2 / (4 - h ^ 2 - 2 * γ * h)) =
        (h ^ 2 * σ ^ 2 + 2 * γ * h) * (2 - γ * h) / (γ * h * (4 - 2 * γ * h - h ^ 2)) := by
      rw [show 4 - h ^ 2 - 2 * γ * h = 4 - 2 * γ * h - h ^ 2 by ring]
      have g : 2 * γ ≠ 0 := by positivity
      rw [one_add_div p1.ne', one_add_div g, div_mul_div_comm, div_eq_div_iff (mul_ne_zero g p1.ne') (mul_pos (mul_pos hγ h0) p1).ne']
      ring
    rw [e]; exact sghmc_law h0 hγ hs σ

end Theorem

end RTS.Paper.RayTracer
