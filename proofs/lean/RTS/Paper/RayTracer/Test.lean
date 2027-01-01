import RTS.Paper.RayTracer.Lemmas
import RTS.Adjusted.GeneralAcceptance.AcceptanceFromPotential
import RTS.Langevin.GeneralTargets.LipschitzScoreSize

/-!
# Metropolis adjustment with full gradients (`thm:test`, Theorem 11)

The paper (`ΔE` is `W` and `z_h` is `Z` in Lean):

> Across a trajectory of `K` steps from `(x₀, v₀)` to `(x_K, v_K)` with per-step normalizers `z_{h,1}, …, z_{h,K}` from (5), define the energy-volume
> discrepancy `ΔE = L(x_K) - L(x₀) + (D - 1) ∑_{k=1}^K log z_{h,k}`. (30) Accepting `(x_K, v_K)` with probability `min{1, e^{-ΔE}}` (and reverting to `(x₀,
> -v₀)` upon rejection) yields an exact Metropolis-adjusted transition.
>
> **Theorem 11 (Metropolis adjustment with full gradients).** Consider `K`-step trajectories of (4) paired with the Metropolis-Hastings acceptance probability
> `min{1, e^{-ΔE}}` using (30).
>
> (i) Whenever `π > 0`, the joint distribution `ρ` of Proposition 1(i) is strictly invariant for every `h > 0` and `K ≥ 1`, and the chain satisfies detailed
> balance up to a velocity reversal `R(x, v) = (x, -v)`. If `z ~ ρ` moves to `z'`, then `(z, z')` and `(R z', R z)` have the same distribution. This remains
> true under score errors of arbitrary size and distribution, provided the trajectory's random noise sequence is state-independent and has a
> time-reversal-invariant joint law.
>
> (ii) Suppose the scores are exact, `L` has three continuous derivatives, and the Hessian satisfies `‖∇²L(x)‖ ≤ M` in operator norm and `‖∇²L(x) - ∇²L(x')‖_F
> ≤ M_F |x - x'|` in Frobenius norm for all `x, x' ∈ ℝ^D`. Starting from `ρ` with step size `h = ℓ M^{-1/2} D^{-1/4}` (`0 < ℓ ≤ 1/9`) and trajectory duration
> `ϑ = K h`, the rejection probability is bounded by `(D/(4 (D - 1))) (5 + M_F M^{-3/2}) √M ϑ ℓ²`. (31)

**Where to look.** `energyError` is `ΔE`, `testedTrajectory` is a trajectory with the test, and `test` is the theorem.

**Notation.** `s b y` is the score that the step with the random input `b` uses at the position `y`. The function `s` is arbitrary, so the
errors can have any size and distribution. `Ξ` is the distribution of the random inputs `b 0, b 1, …` of a trajectory. The test accepts if
a uniform random number `U` from `[0, 1]` is at most `min{1, e^{-W}}`. `equilibrium L` is the distribution in Proposition 1(i): `x ~ π` and
an independent uniform direction.

**Differences from the paper.**
* In (i) the target only has to be measurable and integrable. The density `π ∝ e^{-L}` is positive because `L` has real values.
* In (ii) the bound holds for the trajectories of `1, 2, …, K` steps at once, tested with the same uniform number `U`. So it also holds for a random number of at most
  `K` steps. The probability that at least one of them is rejected is written as the mean over the start of the largest number `1 - min{1, e^{-W_k}}` with `k ≤ K`, where
  `W_k` is the energy error after `k` steps. A uniform number `U` rejects at least one of the trajectories exactly if `U > min{1, e^{-W_k}}` for some `k`.
* In (ii) the bound `M` has to be positive, because the step contains `M^{-1/2}`.

`independent_reversed` and `test_example` show that the conditions can hold.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

namespace RTS.Paper.RayTracer

set_option linter.unusedSectionVars false

/-! ### Definitions for the statement -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*}

/-- The states `z 0, z 1, …` of a trajectory of steps (4) from `z` with the random inputs `b 0, b 1, …`. -/
noncomputable def states (h : ℝ) (s : B → E → E) (z : State E) (b : ℕ → B) : ℕ → State E := path (fun z b => step h (s b) z) z b

/-- **The energy error** (30), `W = L(x_K) - L(x₀) + (D - 1) ∑_k log Z_k`. -/
noncomputable def energyError (L : E → ℝ) (h : ℝ) (s : B → E → E) (K : ℕ) (z : State E) (b : ℕ → B) : ℝ :=
  L (states h s z b K).1 - L z.1 +
    (dim E - 1) * ∑ k ∈ Finset.range K, log (Z h (states h s z b k).2 (s (b k) (mid h (states h s z b k))))

/-- **A trajectory of `K` steps with the test.** The random numbers are `ω = (b, U)`. -/
noncomputable def testedTrajectory (L : E → ℝ) (h : ℝ) (s : B → E → E) (K : ℕ) (z : State E) (ω : (ℕ → B) × unitInterval) : State E :=
  if (ω.2 : ℝ) ≤ min 1 (exp (-energyError L h s K z ω.1)) then states h s z ω.1 K else (z.1, -z.2)

/-- The Frobenius norm of a linear map. -/
noncomputable def frobenius [FiniteDimensional ℝ E] (A : E →L[ℝ] E) : ℝ := √(∑ i, ‖A (stdOrthonormalBasis ℝ E i)‖ ^ 2)

/-- The state with the reversed velocity. -/
def reversed (z : State E) : State E := (z.1, -z.2)

/-- **Detailed balance up to a reversal of the velocity.** For a start `z₀` with the distribution `μ` and the next state `z₁` the pairs `(z₀, z₁)` and
`(reversed z₁, reversed z₀)` have the same distribution. The random numbers of a move have the distribution `P`. -/
def BalancedUpToFlip [MeasurableSpace E] {Ω : Type*} [MeasurableSpace Ω] (move : State E → Ω → State E) (P : Measure Ω) (μ : Measure (State E)) : Prop :=
  (μ.prod P).map (fun q => (reversed (move q.1 q.2), reversed q.1)) = (μ.prod P).map fun q => (q.1, move q.1 q.2)

end Definitions

/-! ### From the archive to these definitions -/

section Bridge

open Sampler (Phase KK DKD Sub moves tot energy unif cod rho)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*}

/-- The states of a trajectory in the units of the archive. -/
theorem states_eq (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (s : B → E → E) (w : Phase E) (b : ℕ → B) (k : ℕ) :
    states h s (ofUnit w) b k =
      ofUnit (Sampler.run (fun b y => (dim E - 1)⁻¹ • s b y) (moves (DKD (h * √(dim E))) fun i : Fin k => b i) w) := by
  induction k with
  | zero => simp [states, path, moves, Sampler.run]
  | succ k ih =>
    rw [states, path, ← states, ih, moves_last (DKD (h * √(dim E))) b k, Sampler.run_append,
      step_eq hD h0 (s (b k)) _ (fun b y => (dim E - 1)⁻¹ • s b y) (b k) fun _ => rfl]

/-- The sum of the logarithms in the units of the archive. -/
theorem logs_eq (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (s : B → E → E) (w : Phase E) (b : ℕ → B) (k : ℕ) :
    ∑ j ∈ Finset.range k, log (Z h (states h s (ofUnit w) b j).2 (s (b j) (mid h (states h s (ofUnit w) b j)))) =
      tot (fun b y => (dim E - 1)⁻¹ • s b y) (moves (DKD (h * √(dim E))) fun i : Fin k => b i) w := by
  induction k with
  | zero => simp [moves, tot]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, moves_last (DKD (h * √(dim E))) b k, Sampler.tot_append, states_eq hD h0]
    congr 1
    set z := Sampler.run (fun b y => (dim E - 1)⁻¹ • s b y) (moves (DKD (h * √(dim E))) fun i : Fin k => b i) w
    have m : mid h (ofUnit z) = z.1 + (h * √(dim E) / 2) • (z.2 : E) := by
      simp only [mid, ofUnit, smul_smul]; congr 2; ring
    have t := (turn_eq hD h0 z.2 (s (b k) (mid h (ofUnit z)))).2
    rw [show (ofUnit z).2 = √(dim E) • (z.2 : E) from rfl, t, m]
    simp [DKD, tot, Sampler.lz, Sampler.act]

/-- The energy error in the units of the archive. -/
theorem energyError_eq (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (L : E → ℝ) (s : B → E → E) (K : ℕ) (w : Phase E) (b : ℕ → B) :
    energyError L h s K (ofUnit w) b =
      energy L (fun b y => (dim E - 1)⁻¹ • s b y) (moves (DKD (h * √(dim E))) fun i : Fin K => b i) w := by
  rw [energyError, logs_eq hD h0, states_eq hD h0, energy, cod_eq hD]
  rfl

theorem energy_normalized [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (L : E → ℝ) (g : B → E → E) (l : List (Sub × B)) :
    energy (normalized L) g l = energy L g l := by
  funext z
  simp only [energy, normalized]; ring

/-- A uniform random number is at most `p` with the probability `p`. -/
theorem lintegral_coin {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (a c : ℝ≥0∞) :
    ∫⁻ U : unitInterval, (if (U : ℝ) ≤ p then a else c) = ENNReal.ofReal p * a + (1 - ENNReal.ofReal p) * c := by
  let q : unitInterval := ⟨p, p0, p1⟩
  have e : (fun U : unitInterval => if (U : ℝ) ≤ p then a else c) = fun U => (Set.Iic q).indicator (fun _ => a) U +
      (Set.Iic q)ᶜ.indicator (fun _ => c) U := by
    funext U
    by_cases h : (U : ℝ) ≤ p
    · have m : U ∈ Set.Iic q := h
      rw [ite_eq_left h, Set.indicator_of_mem m, Set.indicator_of_notMem (show U ∉ (Set.Iic q)ᶜ from fun h' => h' m), add_zero]
    · have m : U ∉ Set.Iic q := h
      rw [ite_eq_right h, Set.indicator_of_notMem m, Set.indicator_of_mem (show U ∈ (Set.Iic q)ᶜ from m), zero_add]
  have v : (volume : Measure unitInterval) (Set.Iic q) = ENNReal.ofReal p := unitInterval.volume_Iic q
  rw [e, lintegral_add_left (measurable_const.indicator measurableSet_Iic), lintegral_indicator_const measurableSet_Iic,
    lintegral_indicator_const measurableSet_Iic.compl, prob_compl_eq_one_sub measurableSet_Iic, v, mul_comm a, mul_comm c]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace B]

theorem states_meas (h : ℝ) {s : B → E → E} (hs : Measurable fun p : B × E => s p.1 p.2) (k : ℕ) :
    Measurable fun q : State E × (ℕ → B) => states h s q.1 q.2 k := path_meas (step_meas h hs) k

theorem energyError_meas {L : E → ℝ} (mL : Measurable L) (h : ℝ) {s : B → E → E} (hs : Measurable fun p : B × E => s p.1 p.2) (K : ℕ) :
    Measurable fun q : State E × (ℕ → B) => energyError L h s K q.1 q.2 := by
  unfold energyError
  refine ((mL.comp (states_meas h hs K).fst).sub (mL.comp (measurable_fst.comp measurable_fst))).add
    ((Finset.measurable_sum _ fun k _ => ?_).const_mul _)
  have m1 := states_meas h hs k
  have m2 : Measurable fun q : State E × (ℕ → B) => mid h (states h s q.1 q.2 k) := (mid_meas h).comp m1
  have m3 : Measurable fun q : State E × (ℕ → B) => s (q.2 k) (mid h (states h s q.1 q.2 k)) :=
    hs.comp (((measurable_pi_apply k).comp measurable_snd).prodMk m2)
  have := (Z_meas h).comp (m1.snd.prodMk m3)
  exact measurable_log.comp this

/-- The largest rejection probability of the trajectories with at most `K` steps depends measurably on the start. -/
theorem prefixes_meas {L : E → ℝ} (mL : Measurable L) (ms : Measurable (score L)) (h : ℝ) (K : ℕ) :
    Measurable fun z => ⨆ k : Fin (K + 1), (1 - min 1 (exp (-energyError L h (fun _ : Unit => score L) k z fun _ => ()))) := by
  have hs : Measurable fun p : Unit × E => (fun _ : Unit => score L) p.1 p.2 := ms.comp measurable_snd
  have m : ∀ k : ℕ, Measurable fun z : State E => min 1 (exp (-energyError L h (fun _ : Unit => score L) k z fun _ => ())) := fun k =>
    measurable_const.min ((energyError_meas mL h hs k).comp ((measurable_id (α := State E)).prodMk measurable_const)).neg.exp
  exact Measurable.iSup fun k => (m k).const_sub 1

theorem testedTrajectory_meas {L : E → ℝ} (mL : Measurable L) (h : ℝ) {s : B → E → E} (hs : Measurable fun p : B × E => s p.1 p.2)
    (K : ℕ) : Measurable fun q : State E × ((ℕ → B) × unitInterval) => testedTrajectory L h s K q.1 q.2 := by
  have m : Measurable fun q : State E × ((ℕ → B) × unitInterval) => (q.1, q.2.1) := by fun_prop
  have mW : Measurable fun q : State E × ((ℕ → B) × unitInterval) => min 1 (exp (-energyError L h s K q.1 q.2.1)) :=
    measurable_const.min ((energyError_meas mL h hs K).comp m).neg.exp
  have mU : Measurable fun q : State E × ((ℕ → B) × unitInterval) => (q.2.2 : ℝ) := by fun_prop
  unfold testedTrajectory
  exact Measurable.ite (measurableSet_le mU mW) ((states_meas h hs K).comp m) (by fun_prop)

section Units

variable {W X A A' : Type*} [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace A'] {J : W → X} {ρ : Measure W} [IsProbabilityMeasure ρ]
  {Ξ : Measure A} [IsProbabilityMeasure Ξ] {r : A → A'} {Ψ : A' → W → W} {R : W → W} {ι : A' → A'} {V : A' → W → ℝ} {T : X → A × unitInterval → X}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace B] in
/-- The mean of a function of the start and of the next state in both units. `Ψ b w` is the end of the trajectory of the archive with the inputs `b`, `V b w` is its
energy error, `R` reverses the velocity, `J` is the change of units, and `T` is the tested trajectory of the paper. -/
theorem test_mean (mJ : Measurable J) (mr : Measurable r) (P : Paired ρ (Ξ.map r) Ψ R ι V) (mT : Measurable fun q : X × (A × unitInterval) => T q.1 q.2)
    (hT : ∀ (w : W) (a : A) (U : unitInterval), T (J w) (a, U) = if (U : ℝ) ≤ min 1 (exp (-V (r a) w)) then J (Ψ (r a) w) else J (R w))
    {F : X × X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F (q.1, T q.1 q.2) ∂(ρ.map J).prod (Ξ.prod (volume : Measure unitInterval)) =
      ∫⁻ p, (acc (fun p : W × A' => V p.2 p.1) p * F (J p.1, J (Ψ p.2 p.1)) + (1 - acc (fun p : W × A' => V p.2 p.1) p) * F (J p.1, J (R p.1)))
        ∂ρ.prod (Ξ.map r) := by
  have pr : IsProbabilityMeasure (Ξ.map r) := (Measure.isProbabilityMeasure_map_iff mr.aemeasurable).mpr inferInstance
  let a : W × A' → ℝ≥0∞ := acc fun p : W × A' => V p.2 p.1
  have ma : Measurable a := measurable_const.min P.measW.neg.exp.ennreal_ofReal
  have mR := P.flipρ.measurable
  have mΨ := P.measΨ
  have mG : Measurable fun p : W × A' => a p * F (J p.1, J (Ψ p.2 p.1)) + (1 - a p) * F (J p.1, J (R p.1)) :=
    (ma.mul (hF.comp ((mJ.comp measurable_fst).prodMk (mJ.comp mΨ)))).add
      ((measurable_const.sub ma).mul (hF.comp ((mJ.comp measurable_fst).prodMk (mJ.comp (mR.comp measurable_fst)))))
  have one : ∀ (w : W) (b : A), ∫⁻ U : unitInterval, F (J w, T (J w) (b, U)) =
      a (w, r b) * F (J w, J (Ψ (r b) w)) + (1 - a (w, r b)) * F (J w, J (R w)) := fun w b => by
    have e : ∀ U : unitInterval, F (J w, T (J w) (b, U)) =
        if (U : ℝ) ≤ min 1 (exp (-V (r b) w)) then F (J w, J (Ψ (r b) w)) else F (J w, J (R w)) := fun U => by rw [hT]; exact apply_ite (fun y => F (J w, y)) _ _ _
    have e' : a (w, r b) = ENNReal.ofReal (min 1 (exp (-V (r b) w))) := by rw [ENNReal.ofReal_min, ENNReal.ofReal_one]; rfl
    simp only [e]
    rw [lintegral_coin (le_min zero_le_one (exp_pos _).le) (min_le_left _ _), e']
  have mF : Measurable fun q : X × (A × unitInterval) => F (q.1, T q.1 q.2) := hF.comp (measurable_fst.prodMk mT)
  have m2 : ∀ w, Measurable fun ω : A × unitInterval => F (J w, T (J w) ω) := fun w => mF.comp ((measurable_const (a := J w)).prodMk measurable_id)
  rw [lintegral_prod _ mF.aemeasurable, lintegral_map mF.lintegral_prod_right' mJ, lintegral_prod _ mG.aemeasurable]
  refine lintegral_congr fun w => ?_
  rw [lintegral_prod _ (m2 w).aemeasurable]
  exact (lintegral_congr fun b => one w b).trans (lintegral_map (mG.comp ((measurable_const (a := w)).prodMk measurable_id)) mr).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace B] in
/-- **A test keeps a distribution and satisfies detailed balance up to the reversal of the velocity**, which is `R` in one unit and `R'` in the other one. -/
theorem test_units (mJ : Measurable J) (mr : Measurable r) (P : Paired ρ (Ξ.map r) Ψ R ι V) (mT : Measurable fun q : X × (A × unitInterval) => T q.1 q.2)
    (hT : ∀ (w : W) (a : A) (U : unitInterval), T (J w) (a, U) = if (U : ℝ) ≤ min 1 (exp (-V (r a) w)) then J (Ψ (r a) w) else J (R w))
    {R' : X → X} (mR' : Measurable R') (hR : ∀ w, J (R w) = R' (J w)) :
    ((ρ.map J).prod (Ξ.prod (volume : Measure unitInterval))).map (fun q => T q.1 q.2) = ρ.map J ∧
      ((ρ.map J).prod (Ξ.prod (volume : Measure unitInterval))).map (fun q => (R' (T q.1 q.2), R' q.1)) =
        ((ρ.map J).prod (Ξ.prod (volume : Measure unitInterval))).map fun q => (q.1, T q.1 q.2) := by
  have pr : IsProbabilityMeasure (Ξ.map r) := (Measure.isProbabilityMeasure_map_iff mr.aemeasurable).mpr inferInstance
  constructor
  · refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf mT, lintegral_map hf mJ]
    exact (test_mean mJ mr P mT hT (F := fun p => f p.2) (by fun_prop)).trans (batch_chain_invariant P (hf.comp mJ))
  · refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [lintegral_map hF (by fun_prop), lintegral_map hF (by fun_prop)]
    refine (test_mean mJ mr P mT hT (F := fun p => F (R' p.2, R' p.1)) (by fun_prop)).trans (Eq.trans ?_ (test_mean mJ mr P mT hT hF).symm)
    have := batch_chain_skew P (H := fun p => F (J p.1, J p.2)) (by fun_prop)
    simp only [hR] at this
    simp only [hR]
    exact this.symm

end Units

/-- One tested trajectory in the units of the archive. -/
theorem testedTrajectory_eq (hD : 2 ≤ Module.finrank ℝ E) (L : E → ℝ) (s : B → E → E) {h : ℝ} (h0 : 0 < h) (K : ℕ) (w : Phase E) (b : ℕ → B)
    (U : unitInterval) : testedTrajectory L h s K (ofUnit w) (b, U) =
      if (U : ℝ) ≤ min 1 (exp (-energy (normalized L) (fun b y => (dim E - 1)⁻¹ • s b y) (moves (DKD (h * √(dim E))) fun k : Fin K => b k) w)) then
        ofUnit (Sampler.run (fun b y => (dim E - 1)⁻¹ • s b y) (moves (DKD (h * √(dim E))) fun k : Fin K => b k) w)
      else ofUnit (Sampler.flip w) := by
  have fl : ofUnit (Sampler.flip w) = ((ofUnit w).1, -(ofUnit w).2) := by simp [ofUnit, Sampler.flip]
  rw [testedTrajectory, energyError_eq hD h0, states_eq hD h0, energy_normalized, fl]

/-- **The part (i).** -/
theorem test_invariant (hD : 2 ≤ Module.finrank ℝ E) {L : E → ℝ} (mL : Measurable L) (iL : Integrable fun x => exp (-L x))
    {s : B → E → E} (hs : Measurable fun p : B × E => s p.1 p.2) {h : ℝ} (h0 : 0 < h) (K : ℕ) (Ξ : Measure (ℕ → B)) [IsProbabilityMeasure Ξ]
    (hΞ : Ξ.map (fun b (k : Fin K) => b (Fin.rev k)) = Ξ.map fun b (k : Fin K) => b k) :
    Stationary (testedTrajectory L h s K) (Ξ.prod (volume : Measure unitInterval)) (equilibrium L) ∧
      BalancedUpToFlip (testedTrajectory L h s K) (Ξ.prod (volume : Measure unitInterval)) (equilibrium L) := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have pT : IsProbabilityMeasure (target L) := isProbabilityMeasure_tilted iL
  have pd : IsProbabilityMeasure ((volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-normalized L x))) := by
    rw [density_normalized iL]; exact pT
  have pr : IsProbabilityMeasure (rho (normalized L)) := by unfold Sampler.rho; infer_instance
  have pr' : IsProbabilityMeasure (rho fun x => L x + log (∫ y, exp (-L y))) := pr
  have hg : Measurable fun p : E × B => (fun b y => (dim E - 1)⁻¹ • s b y) p.2 p.1 := by
    have := (hs.comp measurable_swap).const_smul (dim E - 1)⁻¹
    exact this
  -- The random inputs of the `K` steps.
  have mr : Measurable fun (b : ℕ → B) (k : Fin K) => b k := by fun_prop
  have rev : MeasurePreserving (fun ω : Fin K → B => ω ∘ Fin.rev) (Ξ.map fun b (k : Fin K) => b k) (Ξ.map fun b (k : Fin K) => b k) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_map (by fun_prop) mr]
    exact hΞ
  have P := Sampler.paired (g := fun (b : B) (y : E) => (dim E - 1)⁻¹ • s b y) hg (mL.add_const (log (∫ x, exp (-L x)))) (T := DKD (h * √(dim E))) rfl rev
  have key := test_units (Ξ := Ξ) ofUnit_meas mr P (testedTrajectory_meas mL h hs K) (fun w b U => testedTrajectory_eq hD L s h0 K w b U)
    (R' := reversed) (by unfold reversed; fun_prop) fun w => by simp [reversed, ofUnit, Sampler.flip]
  rw [BalancedUpToFlip, equilibrium_normalized iL]
  exact ⟨⟨(Measure.isProbabilityMeasure_map_iff ofUnit_meas.aemeasurable).mpr pr, key.1⟩, key.2⟩

/-- The energy error with exact scores in the notation of the archive. -/
theorem energyError_exact (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (L : E → ℝ) (K : ℕ) (w : Phase E) :
    energyError L h (fun _ : Unit => score L) K (ofUnit w) (fun _ => ()) = AccDefs.en L (fun x => -gradient L x) (√(dim E) * h) K w := by
  have f : (fun (_ : Unit) (y : E) => (dim E - 1)⁻¹ • score L y) = AccDefs.fld fun x => -gradient L x := by
    funext _ y
    rw [AccDefs.fld, cod_eq hD]; rfl
  rw [energyError_eq hD h0, f, mul_comm h]
  rfl

/-- The mean of the largest rejection probability is that of the archive. -/
theorem rejection_rate (hD : 2 ≤ Module.finrank ℝ E) {L : E → ℝ} (mL : Measurable L) (ms : Measurable (score L)) {h : ℝ} (h0 : 0 < h) (K : ℕ) :
    ∫ z, ⨆ k : Fin (K + 1), (1 - min 1 (exp (-energyError L h (fun _ : Unit => score L) k z fun _ => ()))) ∂equilibrium L =
      ∫ w, ⨆ k : Fin (K + 1), (1 - min 1 (exp (-AccDefs.en L (fun x => -gradient L x) (√(dim E) * h) k w))) ∂AccDefs.stat L := by
  have eq : equilibrium L = ((target L).prod (unif E)).map ofUnit := by rw [equilibrium, uniformVelocity_eq, prod_ofUnit]
  have mG : Measurable fun z => ⨆ k : Fin (K + 1), (1 - min 1 (exp (-energyError L h (fun _ : Unit => score L) k z fun _ => ()))) := prefixes_meas mL ms h K
  rw [eq, integral_map ofUnit_meas.aemeasurable mG.aestronglyMeasurable]
  simp only [energyError_exact hD h0]
  rfl

/-- **The part (ii).** -/
theorem rejection (hD : 2 ≤ Module.finrank ℝ E) {L : E → ℝ} (C3 : ContDiff ℝ 3 L) (iL : Integrable fun x => exp (-L x)) {M MF : ℝ}
    (M0 : 0 < M) (MF0 : 0 ≤ MF) (hM : ∀ x, ‖fderiv ℝ (gradient L) x‖ ≤ M)
    (hF : ∀ x x', frobenius (fderiv ℝ (gradient L) x - fderiv ℝ (gradient L) x') ≤ MF * ‖x - x'‖) {ℓ ϑ h : ℝ} {K : ℕ} (l0 : 0 < ℓ)
    (l1 : ℓ ≤ 1 / 9) (hh : h = ℓ * M ^ (-(1 / 2) : ℝ) * dim E ^ (-(1 / 4) : ℝ)) (hϑ : ϑ = K * h) :
    ∫ z, ⨆ k : Fin (K + 1), (1 - min 1 (exp (-energyError L h (fun _ : Unit => score L) k z fun _ => ()))) ∂equilibrium L ≤
      1 / 4 * (dim E / (dim E - 1)) * (5 + MF * M ^ (-(3 / 2) : ℝ)) * √M * ϑ * ℓ ^ 2 := by
  have d0 : 0 < dim E := dim_pos hD
  have m0 : 0 < M ^ (-(1 / 2) : ℝ) := rpow_pos_of_pos M0 _
  have q0 : 0 < dim E ^ (-(1 / 4) : ℝ) := rpow_pos_of_pos d0 _
  have h0 : 0 < h := by rw [hh]; positivity
  -- The archive measures the duration in the unit `M^{-1/2}`.
  have hK : (K : ℝ) ≤ √M * ϑ * dim E ^ (1 / 4 : ℝ) / ℓ := by
    have m1 : √M * M ^ (-(1 / 2) : ℝ) = 1 := by rw [Real.sqrt_eq_rpow, ← rpow_add M0]; norm_num
    have q1 : dim E ^ (-(1 / 4) : ℝ) * dim E ^ (1 / 4 : ℝ) = 1 := by rw [← rpow_add d0]; norm_num
    rw [le_div_iff₀ l0, hϑ, hh]
    refine le_of_eq ?_
    calc (K : ℝ) * ℓ = √M * M ^ (-(1 / 2) : ℝ) * (K * ℓ) * (dim E ^ (-(1 / 4) : ℝ) * dim E ^ (1 / 4 : ℝ)) := by rw [m1, q1, one_mul, mul_one]
      _ = _ := by ring
  have cs : Continuous (score L) := by
    have : ContDiff ℝ 2 (gradient L) := (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (C3.fderiv_right (m := 2) (by norm_num))
    exact this.continuous.neg
  rw [rejection_rate hD C3.continuous.measurable cs.measurable h0]
  exact (AccMain.length_all (AccMainClass.of_potential C3 iL M0 MF0 hM hF) hD l0 l1 (by rw [hh]; exact AccMainClass.arc_eq d0) hK).trans (le_of_eq (by ring))

end Bridge

/-! ### The theorem -/

section Theorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {B : Type*} [MeasurableSpace B]

/-- **Theorem 11 (Metropolis adjustment with full gradients).** -/
theorem test (hD : 2 ≤ Module.finrank ℝ E) {L : E → ℝ} (integrable : Integrable fun x => exp (-L x)) :
    -- (i) The distribution `x ~ π` with a uniform direction is invariant, and the chain is reversible up to a reversal of the velocity, for scores with any errors
    -- and for every `h` and `K`,
    (Measurable L → ∀ s : B → E → E, (Measurable fun p : B × E => s p.1 p.2) → ∀ (h : ℝ) (K : ℕ), 0 < h →
      -- if the inputs of the `K` steps have the same distribution in the reversed order.
      ∀ (Ξ : Measure (ℕ → B)) [IsProbabilityMeasure Ξ], Ξ.map (fun b (k : Fin K) => b (Fin.rev k)) = Ξ.map (fun b (k : Fin K) => b k) →
        Stationary (testedTrajectory L h s K) (Ξ.prod (volume : Measure unitInterval)) (equilibrium L) ∧
          BalancedUpToFlip (testedTrajectory L h s K) (Ξ.prod (volume : Measure unitInterval)) (equilibrium L)) ∧
    -- (ii) The scores are exact, and the duration of the longest trajectory is `ϑ = K h`. The left side is the probability that at least one of the
    -- trajectories of `1, …, K` steps from the same start is rejected, with one uniform number for all tests.
    (ContDiff ℝ 3 L → ∀ M MF : ℝ, 0 < M → 0 ≤ MF → (∀ x, ‖fderiv ℝ (gradient L) x‖ ≤ M) →
      (∀ x x', frobenius (fderiv ℝ (gradient L) x - fderiv ℝ (gradient L) x') ≤ MF * ‖x - x'‖) →
      ∀ (ℓ ϑ h : ℝ) (K : ℕ), 0 < ℓ → ℓ ≤ 1 / 9 → h = ℓ * M ^ (-(1 / 2) : ℝ) * dim E ^ (-(1 / 4) : ℝ) → ϑ = K * h →
        ∫ z, ⨆ k : Fin (K + 1), (1 - min 1 (exp (-energyError L h (fun _ : Unit => score L) k z fun _ => ()))) ∂equilibrium L ≤
          1 / 4 * (dim E / (dim E - 1)) * (5 + MF * M ^ (-(3 / 2) : ℝ)) * √M * ϑ * ℓ ^ 2) :=
  ⟨fun mL _ hs _ K h0 Ξ _ hΞ => test_invariant hD mL integrable hs h0 K Ξ hΞ,
    fun C3 _ _ M0 MF0 hM hF _ _ _ _ l0 l1 hh hϑ => rejection hD C3 integrable M0 MF0 hM hF l0 l1 hh hϑ⟩

/-- **Independent inputs with one distribution `P`**, for example a new batch in every step, have the same distribution in the reversed order. -/
theorem independent_reversed (P : Measure B) [IsProbabilityMeasure P] (K : ℕ) :
    (Measure.infinitePi fun _ : ℕ => P).map (fun b (k : Fin K) => b (Fin.rev k)) =
      (Measure.infinitePi fun _ : ℕ => P).map fun b (k : Fin K) => b k := by
  have r := draws_fin P (g := id) measurable_id K
  rw [Measure.map_id] at r
  have m : Measurable fun (b : ℕ → B) (k : Fin K) => id (b k) := by fun_prop
  have e := (Sampler.iid_rev K P).map_eq
  rw [← r, Measure.map_map (by fun_prop) m] at e
  exact e

/-- **The conditions of the part (ii) can hold.** The standard normal target has the constants `M = 1` and `M_F = 0`, so a trajectory with
the step `h = ℓ D^{-1/4}` and the duration `ϑ = K h` is rejected with a probability of at most
`5 D/(D - 1) ϑ ℓ²/4`, and so are the shorter ones. -/
theorem test_example (hD : 2 ≤ Module.finrank ℝ E) {ℓ ϑ h : ℝ} {K : ℕ} (l0 : 0 < ℓ) (l1 : ℓ ≤ 1 / 9)
    (hh : h = ℓ * dim E ^ (-(1 / 4) : ℝ)) (hϑ : ϑ = K * h) :
    ∫ z, ⨆ k : Fin (K + 1), (1 - min 1 (exp (-energyError (fun x : E => ‖x‖ ^ 2 / 2) h (fun _ : Unit => score fun x : E => ‖x‖ ^ 2 / 2) k z fun _ => ())))
      ∂equilibrium (fun x : E => ‖x‖ ^ 2 / 2) ≤ 5 / 4 * (dim E / (dim E - 1)) * ϑ * ℓ ^ 2 := by
  have g : gradient (fun x : E => ‖x‖ ^ 2 / 2) = fun x => x := by
    funext x
    have := congrFun (score_normal (E := E)) x
    rw [score] at this
    exact neg_injective this
  have f : ∀ x : E, fderiv ℝ (gradient fun x : E => ‖x‖ ^ 2 / 2) x = ContinuousLinearMap.id ℝ E := fun x => by rw [g, fderiv_fun_id]
  have t := (test (B := Unit) hD GelScore.gauss_tar.int).2 ((contDiff_norm_sq ℝ).div_const 2) 1 0 one_pos le_rfl
    (fun x => by rw [f]; exact ContinuousLinearMap.norm_id_le) (fun x x' => by rw [f, f, sub_self]; simp [frobenius]) ℓ ϑ h K l0 l1
    (by rw [Real.one_rpow, mul_one]; exact hh) hϑ
  refine t.trans (le_of_eq ?_)
  rw [Real.sqrt_one]
  ring

end Theorem

end RTS.Paper.RayTracer
