import RTS.Paper.RayTracer.Test
import RTS.Adjusted.OffShell.AdjustedChainFromMode
import RTS.Adjusted.OffShell.FollowLimitUntilRejection
import RTS.Adjusted.OffShell.UntestedReachShell

/-!
# A start at the mode (`prop:s-start`, a statement of the Online Supplement)

The paper shows in the figure on the Metropolis test that a chain with the test can remain where its first trajectory from the mode has put it. The Online
Supplement states this for the standard normal target in its section on a start at the mode:

> **Proposition (A start at the mode).** Let `π = N(0, I)` with `D ≥ 2`, let the scores be exact, start every trajectory with a
> full refresh, and let the chain start at `x = 0`.
>
> (i) With Metropolis adjustment, the first trajectory ends at distance `K h √D` from the mode and is always accepted.
>
> (ii) For every `ϑ > 1` there are `c, δ > 0` such that for all `D ≥ 2`, `h ≤ δ`, `K` with `|K h - ϑ| ≤ δ`, and `n`, the
> adjusted chain stays at this point during the next `n` trajectories with probability at least `1 - 3 n exp (-c D h²)`.
>
> (iii) Let `0 < ϑ ≤ π/√2`, `D → ∞`, `h → 0` and `K h → ϑ`. Without Metropolis adjustment, there is for every `ε > 0` a number
> `n₀` such that for every `n ≥ n₀` the position after `n` trajectories satisfies `| |x|/√D - 1 | ≤ ε` with probability
> converging to one.

**Where to look.** `refreshed` is a trajectory without the test, `refreshedTested` is a trajectory with the test, and `start_at_mode` is the
statement. The states, the energy error and the test are those of Theorem 11 (file `Test.lean`).

**Notation.** The exact score of `N(0, I)` is `-y`, and `L(x) = |x|²/2`. `path F z ω n` is the state after `n` trajectories from the state `z`
with the random numbers `ω 0, ω 1, …`. A random number is the vector `ξ ~ N(0, I)` of the full refresh, and with the test also the uniform
random number `U`. `(Measure.infinitePi fun _ => ρ).real A` is the probability of the event `A` for independent random numbers with the
distribution `ρ`.

**Differences from the text.**
* The limits in part (iii) are written out: for every `p > 0` there are bounds for `D`, `h` and `K h` for which the probability
  is at least `1 - p`.
* The velocity before the first refresh is any vector of length `√D`. The refresh replaces it.

**The conditions can hold.** They are conditions on numbers. In every dimension `D ≥ 2`, `h = ϑ/K` with a large `K` satisfies
those of part (ii), and `D = n⁴`, `h = 1/n` and `K = ⌊ϑ n⌋` with a large `n` satisfy those of parts (ii) and (iii).
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

namespace RTS.Paper.RayTracer

set_option linter.unusedSectionVars false

/-! ### Definitions for the statement -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A trajectory of `K` steps for `N(0, I)` with exact scores**, after a full refresh with the vector `ξ`. -/
noncomputable def refreshed (h : ℝ) (K : ℕ) (z : State E) (ξ : E) : State E :=
  states h (fun _ : Unit => fun y => -y) (fullRefresh z ξ) (fun _ => ()) K

/-- **The same trajectory with the test.** The random numbers are `ω = (ξ, U)`. -/
noncomputable def refreshedTested (h : ℝ) (K : ℕ) (z : State E) (ω : E × unitInterval) : State E :=
  testedTrajectory (fun x => ‖x‖ ^ 2 / 2) h (fun _ : Unit => fun y => -y) K (fullRefresh z ω.1) (fun _ => (), ω.2)

end Definitions

/-! ### From the archive to these definitions -/

section Bridge

open Sampler (Phase DKD moves run unif cod energy)
open FlowSteps (st scale)
open ShelSign (steps)
open ShadowThm (scr)
open ShadowDensity (fld)
open GaussianStart (L0)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The list of the moves of `K` steps in the archive. -/
noncomputable def word (K : ℕ) (η : ℝ) : List Sampler.Sub := (steps (fun _ : Unit => DKD 1) fun _ : Fin K => ()).map (scale η)

theorem word_moves (K : ℕ) (η : ℝ) (b : ℕ → Unit) : (word K η).map (fun m => (m, ())) = moves (DKD η) fun i : Fin K => b i := by
  rw [word, ShelSign.steps_scale, MixtWord.mw, List.map_flatMap]
  simp only [← FlowSteps.DKD_scale]
  rfl

theorem field_eq (hD : 2 ≤ Module.finrank ℝ E) :
    (fun (_ : Unit) (y : E) => (dim E - 1)⁻¹ • (fun y : E => -y) y) = fun _ => fld (scr (L0 : E → ℝ)) := by
  funext _ y
  rw [ShadowDensity.fld, ShadowGauss.scr_L0, cod_eq hD]

theorem states_word (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (K : ℕ) (w : Phase E) :
    states h (fun _ : Unit => fun y => -y) (ofUnit w) (fun _ => ()) K =
      ofUnit (st (fld (scr (L0 : E → ℝ))) (word K (h * √(dim E))) w) := by
  rw [states_eq hD h0 (fun _ : Unit => fun y => -y), field_eq hD, FlowSteps.st, word_moves K _ fun _ => ()]

theorem energy_word (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (K : ℕ) (w : Phase E) :
    energyError (fun x : E => ‖x‖ ^ 2 / 2) h (fun _ : Unit => fun y => -y) K (ofUnit w) (fun _ => ()) =
      MixtWord.en (L0 : E → ℝ) (word K (h * √(dim E))) w := by
  rw [energyError_eq hD h0 _ (fun _ : Unit => fun y => -y), field_eq hD, ← word_moves K _ fun _ => ()]
  change _ = energy (L0 : E → ℝ) (fun _ : Unit => fld (scr (L0 : E → ℝ))) ((word K (h * √(dim E))).map fun m => (m, ())) w
  simp only [Sampler.energy, GaussianStart.L0]
  ring

variable [MeasurableSpace E] [BorelSpace E]

/-- A full refresh gives a state with the speed `√D`. -/
theorem fullRefresh_unit (hD : 2 ≤ Module.finrank ℝ E) {z : State E} (hz : ‖z.2‖ = √(dim E)) (ξ : E) :
    ∃ u : Dir E, fullRefresh z ξ = ofUnit (z.1, u) := by
  have sp : ‖(fullRefresh z ξ).2‖ = √(dim E) := by
    rw [fullRefresh, rescale]
    split_ifs with h
    · exact hz
    · rw [norm_smul, norm_div, norm_norm, Real.norm_of_nonneg (sqrt_nonneg _), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]
  obtain ⟨w, hw⟩ := range_ofUnit hD sp
  refine ⟨w.2, ?_⟩
  have h1 : w.1 = z.1 := congrArg Prod.fst hw
  rw [← hw, ← h1]

theorem hcod (hD : 2 ≤ Module.finrank ℝ E) : 0 < (cod E : ℝ) := by
  rw [cod_eq hD]; have := one_lt_dim hD; linarith

theorem refreshed_speed (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (K : ℕ) {z : State E} (hz : ‖z.2‖ = √(dim E)) (ω : E × unitInterval) :
    ‖(refreshedTested h K z ω).2‖ = √(dim E) := by
  obtain ⟨u, hu⟩ := fullRefresh_unit hD hz ω.1
  rw [refreshedTested, testedTrajectory, hu]
  split_ifs
  · rw [states_word hD h0]; exact speed_ofUnit _
  · rw [norm_neg]; exact speed_ofUnit _

/-- **The first trajectory** is straight, and its energy error is zero. -/
theorem first_trajectory (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (K : ℕ) {z : State E} (hx : z.1 = 0) (hz : ‖z.2‖ = √(dim E))
    (ω : E × unitInterval) : refreshedTested h K z ω = refreshed h K z ω.1 ∧ ‖(refreshedTested h K z ω).1‖ = K * h * √(dim E) := by
  obtain ⟨u, hu⟩ := fullRefresh_unit hD hz ω.1
  rw [hx] at hu
  obtain ⟨e, s⟩ := ShelMode.from_mode (l := fun _ : Unit => DKD 1) (hcod hD) (fun _ => ShelSign.comp_DKD) (fun _ : Fin K => ())
    (h * √(dim E)) u
  have W : energyError (fun x : E => ‖x‖ ^ 2 / 2) h (fun _ : Unit => fun y => -y) K (fullRefresh z ω.1) (fun _ => ()) = 0 := by
    rw [hu, energy_word hD h0]; exact e
  have E1 : refreshedTested h K z ω = refreshed h K z ω.1 := by
    rw [refreshedTested, testedTrajectory, refreshed]
    simp only [W, neg_zero, exp_zero, min_self]
    exact ite_eq_left ω.2.2.2
  refine ⟨E1, ?_⟩
  rw [E1, refreshed, hu, states_word hD h0]
  change ‖(st (fld (scr (L0 : E → ℝ))) (word K (h * √(dim E))) (0, u)).1‖ = _
  have s' : st (fld (scr (L0 : E → ℝ))) (word K (h * √(dim E))) (0, u) = ((K * (h * √(dim E))) • (u : E), u) := s
  rw [s', norm_smul, Sampler.norm_dir, mul_one, Real.norm_of_nonneg (by positivity), mul_assoc]

theorem states_meas_neg (h : ℝ) (K : ℕ) : Measurable fun z : State E => states h (fun _ : Unit => fun y => -y) z (fun _ => ()) K := by
  have hs : Measurable fun p : Unit × E => (fun _ : Unit => fun y : E => -y) p.1 p.2 := measurable_snd.neg
  have M := states_meas (s := fun _ : Unit => fun y : E => -y) h hs K
  have c : Measurable fun z : State E => (z, fun _ : ℕ => ()) := measurable_id.prodMk measurable_const
  exact (M.comp c :)

theorem energyError_meas_neg (h : ℝ) (K : ℕ) :
    Measurable fun z : State E => energyError (fun x : E => ‖x‖ ^ 2 / 2) h (fun _ : Unit => fun y => -y) K z fun _ => () := by
  have hs : Measurable fun p : Unit × E => (fun _ : Unit => fun y : E => -y) p.1 p.2 := measurable_snd.neg
  have mL : Measurable fun x : E => ‖x‖ ^ 2 / 2 := (measurable_norm.pow_const 2).div_const 2
  have M := energyError_meas (s := fun _ : Unit => fun y : E => -y) mL h hs K
  have c : Measurable fun z : State E => (z, fun _ : ℕ => ()) := measurable_id.prodMk measurable_const
  exact (M.comp c :)

theorem refreshed_meas (h : ℝ) (K : ℕ) : Measurable fun q : State E × E => refreshed h K q.1 q.2 :=
  (states_meas_neg h K).comp fullRefresh_meas

theorem refreshedTested_meas (h : ℝ) (K : ℕ) : Measurable fun q : State E × (E × unitInterval) => refreshedTested h K q.1 q.2 := by
  have hs : Measurable fun p : Unit × E => (fun _ : Unit => fun y : E => -y) p.1 p.2 := measurable_snd.neg
  have mL : Measurable fun x : E => ‖x‖ ^ 2 / 2 := (measurable_norm.pow_const 2).div_const 2
  have m1 : Measurable fun q : State E × (E × unitInterval) => fullRefresh q.1 q.2.1 :=
    fullRefresh_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have m2 : Measurable fun q : State E × (E × unitInterval) => ((fun _ : ℕ => ()), q.2.2) :=
    measurable_const.prodMk (measurable_snd.comp measurable_snd)
  have M := testedTrajectory_meas (s := fun _ : Unit => fun y : E => -y) mL h hs K
  have c : Measurable fun q : State E × (E × unitInterval) => (fullRefresh q.1 q.2.1, ((fun _ : ℕ => ()), q.2.2)) := m1.prodMk m2
  exact (M.comp c :)

/-- The mean over the vector of a full refresh is the mean over a uniform direction. -/
theorem lintegral_refresh (hD : 2 ≤ Module.finrank ℝ E) (z : State E) {G : State E → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ξ, G (fullRefresh z ξ) ∂stdGaussian E = ∫⁻ u, G (ofUnit (z.1, u)) ∂unif E := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have m : Measurable fun ξ : E => rescale z.2 ξ :=
    (fullRefresh_meas (E := E)).snd.comp ((measurable_const (a := z)).prodMk measurable_id)
  have mv : Measurable fun v : E => G (z.1, v) := hG.comp (measurable_const.prodMk measurable_id)
  have mu : Measurable fun u : Dir E => √(dim E) • (u : E) := by fun_prop
  calc ∫⁻ ξ, G (fullRefresh z ξ) ∂stdGaussian E = ∫⁻ v, G (z.1, v) ∂(stdGaussian E).map fun ξ => rescale z.2 ξ := (lintegral_map mv m).symm
    _ = ∫⁻ v, G (z.1, v) ∂(unif E).map fun u : Dir E => √(dim E) • (u : E) := by rw [fullRefresh_law hD, uniformVelocity_eq]
    _ = ∫⁻ u, G (ofUnit (z.1, u)) ∂unif E := lintegral_map mv mu

/-- **The probability that a tested trajectory leaves its start** is at most the acceptance rate of the archive. -/
theorem leaves (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (K : ℕ) (z : State E) :
    ((stdGaussian E).prod (volume : Measure unitInterval)) {ω | (refreshedTested h K z ω).1 ≠ z.1} ≤
      ∫⁻ u, ENNReal.ofReal (min 1 (exp (-MixtWord.en (L0 : E → ℝ) (word K (h * √(dim E))) (z.1, u)))) ∂unif E := by
  let a : State E → ℝ := fun y => min 1 (exp (-energyError (fun x : E => ‖x‖ ^ 2 / 2) h (fun _ : Unit => fun y => -y) K y fun _ => ()))
  have ma : Measurable a := measurable_const.min (energyError_meas_neg h K).neg.exp
  have a0 : ∀ y, 0 ≤ a y := fun y => le_min zero_le_one (exp_pos _).le
  have mr : Measurable fun ξ : E => fullRefresh z ξ := fullRefresh_meas.comp ((measurable_const (a := z)).prodMk measurable_id)
  have mS : MeasurableSet {ω : E × unitInterval | (ω.2 : ℝ) ≤ a (fullRefresh z ω.1)} :=
    measurableSet_le (by fun_prop) ((ma.comp mr).comp measurable_fst)
  have sub : {ω : E × unitInterval | (refreshedTested h K z ω).1 ≠ z.1} ⊆ {ω | (ω.2 : ℝ) ≤ a (fullRefresh z ω.1)} := fun ω hω => by
    by_contra no
    refine hω ?_
    rw [refreshedTested, testedTrajectory]
    have no' : ¬ (ω.2 : ℝ) ≤ min 1 (exp (-energyError (fun x : E => ‖x‖ ^ 2 / 2) h (fun _ : Unit => fun y => -y) K (fullRefresh z ω.1)
      fun _ => ())) := no
    simp only [ite_eq_right no']
    rfl
  refine (measure_mono sub).trans (le_of_eq ?_)
  rw [Measure.prod_apply mS]
  have one : ∀ ξ : E, (volume : Measure unitInterval) (Prod.mk ξ ⁻¹' {ω : E × unitInterval | (ω.2 : ℝ) ≤ a (fullRefresh z ω.1)}) =
      ENNReal.ofReal (a (fullRefresh z ξ)) := fun ξ => by
    have := lintegral_coin (a0 (fullRefresh z ξ)) (min_le_left _ _) 1 0
    rw [mul_one, mul_zero, add_zero] at this
    rw [← this, ← lintegral_indicator_one ((measurable_prodMk_left (x := ξ)) mS)]
    refine lintegral_congr fun U => ?_
    by_cases hU : (U : ℝ) ≤ a (fullRefresh z ξ)
    · rw [ite_eq_left hU, Set.indicator_of_mem (show U ∈ _ from hU)]; rfl
    · rw [ite_eq_right hU, Set.indicator_of_notMem (show U ∉ _ from hU)]
  simp only [one]
  rw [lintegral_refresh hD z (G := fun y => ENNReal.ofReal (a y)) ma.ennreal_ofReal]
  refine lintegral_congr fun u => ?_
  simp only [a]
  rw [energy_word hD h0]

/-- **A chain that rarely leaves its place.** The first step brings the chain to the distance `r`. If the chain leaves a
position at the distance `r` with a probability of at most `q`, it leaves the first position during `n` further steps with a
probability of at most `n q`. -/
theorem rarely_leaves {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {F : State E → Ω → State E}
    (mF : Measurable fun q : State E × Ω => F q.1 q.2) (z : State E) {r : ℝ} (first : ∀ w, ‖(F z w).1‖ = r) {q : ℝ≥0∞}
    (hq : ∀ s : State E, ‖s.1‖ = r → ρ {w | (F s w).1 ≠ s.1} ≤ q) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ρ) {ω | ∀ k ≤ n, (path F z ω (k + 1)).1 = (path F z ω 1).1}ᶜ ≤ n * q := by
  induction n with
  | zero => simp
  | succ n ih =>
    let B : Set (State E × Ω) := {p | ‖p.1.1‖ = r ∧ (F p.1 p.2).1 ≠ p.1.1}
    have mB : MeasurableSet B :=
      (measurableSet_eq_fun (by fun_prop) measurable_const).inter (measurableSet_eq_fun mF.fst (by fun_prop)).compl
    have mp : Measurable[CostSequential.past Ω (n + 1)] fun ω : ℕ → Ω => path F z ω (n + 1) := by
      simp only [path_eq]; exact GrowRuns.run_meas mF z (n + 1)
    have mp' : Measurable fun ω : ℕ → Ω => path F z ω (n + 1) := mp.mono (CostSequential.past_le _) le_rfl
    have sub : {ω : ℕ → Ω | ∀ k ≤ n + 1, (path F z ω (k + 1)).1 = (path F z ω 1).1}ᶜ ⊆
        {ω | ∀ k ≤ n, (path F z ω (k + 1)).1 = (path F z ω 1).1}ᶜ ∪
          (fun ω => (path F z ω (n + 1), ω (n + 1))) ⁻¹' B := fun ω hω => by
      by_cases H : ∀ k ≤ n, (path F z ω (k + 1)).1 = (path F z ω 1).1
      · have e := H n le_rfl
        refine Or.inr ⟨?_, fun h => hω fun k hk => ?_⟩
        · change ‖(path F z ω (n + 1)).1‖ = r
          rw [e]; exact first _
        · rcases Nat.le_succ_iff.mp hk with h' | rfl
          · exact H k h'
          · exact Eq.trans h e
      · exact Or.inl H
    have pr : (Measure.infinitePi fun _ : ℕ => ρ) ((fun ω => (path F z ω (n + 1), ω (n + 1))) ⁻¹' B) ≤ q := by
      have law := CostSequential.law_pair (ν := ρ) mp
      rw [← Measure.map_apply (mp'.prodMk (measurable_pi_apply _)) mB]
      change ((CostSequential.draws ρ).map _) B ≤ q
      have pm : IsProbabilityMeasure ((CostSequential.draws ρ).map fun ω : ℕ → Ω => path F z ω (n + 1)) :=
        (Measure.isProbabilityMeasure_map_iff mp'.aemeasurable).mpr inferInstance
      rw [law, Measure.prod_apply mB]
      calc ∫⁻ s, ρ (Prod.mk s ⁻¹' B) ∂(CostSequential.draws ρ).map (fun ω : ℕ → Ω => path F z ω (n + 1))
          ≤ ∫⁻ _, q ∂(CostSequential.draws ρ).map (fun ω : ℕ → Ω => path F z ω (n + 1)) := lintegral_mono fun s => by
            by_cases hs : ‖s.1‖ = r
            · exact (measure_mono (show Prod.mk s ⁻¹' B ⊆ {w | (F s w).1 ≠ s.1} from fun w hw => hw.2)).trans (hq s hs)
            · have : Prod.mk s ⁻¹' B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw => hs hw.1
              rw [this, measure_empty]; exact zero_le
        _ = q := by simp
    calc _ ≤ n * q + q :=
          (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add ih pr))
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * q := by push_cast; ring

/-- **A function of the state that is a Markov chain itself.** If `f (F z w)` has the distribution `κ (f z)` for every `z`, then `f` of the state after `n`
steps has the distribution `κ^n (f z)`. -/
theorem marginal {S Ω X : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace X] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {F : S → Ω → S} (mF : Measurable fun q : S × Ω => F q.1 q.2) {f : S → X} (mf : Measurable f) {κ : Kernel X X}
    (H : ∀ z, ρ.map (fun w => f (F z w)) = κ (f z)) (z : S) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ρ).map (fun ω => f (path F z ω n)) = (κ ^ n) (f z) := by
  induction n with
  | zero =>
    rw [pow_zero]
    change (Measure.infinitePi fun _ : ℕ => ρ).map (fun _ => f z) = Kernel.id (f z)
    rw [Measure.map_const, measure_univ, one_smul, Kernel.id_apply]
  | succ n ih =>
    have mp : Measurable[CostSequential.past Ω n] fun ω : ℕ → Ω => path F z ω n := by
      simp only [path_eq]; exact GrowRuns.run_meas mF z n
    have mp' : Measurable fun ω : ℕ → Ω => path F z ω n := mp.mono (CostSequential.past_le _) le_rfl
    have law := CostSequential.law_pair (ν := ρ) mp
    have law : (Measure.infinitePi fun _ : ℕ => ρ).map (fun ω => (path F z ω n, ω n)) =
      ((Measure.infinitePi fun _ : ℕ => ρ).map fun ω => path F z ω n).prod ρ := law
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have mG : Measurable fun q : S × Ω => g (f (F q.1 q.2)) := hg.comp (mf.comp mF)
    calc ∫⁻ x, g x ∂(Measure.infinitePi fun _ : ℕ => ρ).map (fun ω => f (path F z ω (n + 1)))
        = ∫⁻ ω, g (f (F (path F z ω n) (ω n))) ∂Measure.infinitePi fun _ : ℕ => ρ :=
          lintegral_map hg (mf.comp (mF.comp (mp'.prodMk (measurable_pi_apply n))))
      _ = ∫⁻ q, g (f (F q.1 q.2)) ∂(Measure.infinitePi fun _ : ℕ => ρ).map (fun ω => (path F z ω n, ω n)) :=
          (lintegral_map mG (mp'.prodMk (measurable_pi_apply n))).symm
      _ = ∫⁻ s, ∫⁻ w, g (f (F s w)) ∂ρ ∂(Measure.infinitePi fun _ : ℕ => ρ).map (fun ω => path F z ω n) := by
          rw [law, lintegral_prod _ mG.aemeasurable]
      _ = ∫⁻ s, ∫⁻ x, g x ∂κ (f s) ∂(Measure.infinitePi fun _ : ℕ => ρ).map (fun ω => path F z ω n) := by
          refine lintegral_congr fun s => ?_
          have m : Measurable fun w : Ω => f (F s w) := mf.comp (mF.comp (measurable_const.prodMk measurable_id))
          rw [← H s]
          exact (lintegral_map hg m).symm
      _ = ∫⁻ x, ∫⁻ y, g y ∂κ x ∂(Measure.infinitePi fun _ : ℕ => ρ).map (fun ω => f (path F z ω n)) := by
          have m1 : Measurable fun ω : ℕ → Ω => f (path F z ω n) := mf.comp mp'
          have m2 : Measurable fun s : S => ∫⁻ y, g y ∂κ (f s) := hg.lintegral_kernel.comp mf
          exact (lintegral_map m2 mp').trans (lintegral_map hg.lintegral_kernel m1).symm
      _ = ∫⁻ y, g y ∂(κ ^ (n + 1)) (f z) := by
          rw [ih, pow_succ']
          exact (Kernel.lintegral_comp κ (κ ^ n) (f z) hg).symm

theorem real_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Set Ω} {p : ℝ} (hp : 0 ≤ p)
    (h : 1 - ENNReal.ofReal p ≤ P A) : 1 - p ≤ P.real A := by
  rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), ENNReal.ofReal_sub _ hp, ENNReal.ofReal_one]
  exact h

end Bridge

section Limits

open Sampler (DKD unif)
open GaussianStart (L0)

/-- **Part (ii), the chain with the test.** -/
theorem stuck {ϑ : ℝ} (h1 : 1 < ϑ) : ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      2 ≤ Module.finrank ℝ E → ∀ (h : ℝ) (K : ℕ), 0 < h → h ≤ δ → |K * h - ϑ| ≤ δ →
        ∀ z : State E, z.1 = 0 → ‖z.2‖ = √(dim E) → ∀ n : ℕ, 1 - 3 * n * exp (-(c * dim E * h ^ 2)) ≤
          (Measure.infinitePi fun _ : ℕ => (stdGaussian E).prod (volume : Measure unitInterval)).real
            {ω | ∀ k ≤ n, (path (refreshedTested h K) z ω (k + 1)).1 = (path (refreshedTested h K) z ω 1).1} := by
  have ϑ0 : 0 < ϑ := zero_lt_one.trans h1
  have b0 : 0 < ShadowWord.beta (DKD 1) := by rw [ShadowWord.const_DKD.2]; norm_num
  have κ0 := ShelMode.sign_mode ϑ0 (Or.inl ⟨b0, h1⟩)
  obtain ⟨d, d0, D₀, D2, A⟩ := ShelNext.reject_rate (l := fun _ : Unit => DKD 1) (fun _ => ShelSign.comp_DKD) (fun _ => rfl) ϑ0
    (half_pos κ0) (half_lt_self κ0)
  obtain ⟨c, hc⟩ : ∃ c, c = min (ShadowWord.beta (DKD 1) * (ϑ ^ 2 - ShelFlow.mt ϑ ϑ) / 2) (1 / (D₀ * d ^ 2)) := ⟨_, rfl⟩
  have D1 : (0 : ℝ) < D₀ := by exact_mod_cast (by omega : 0 < D₀)
  refine ⟨c, by rw [hc]; positivity, d, d0, fun E _ _ _ _ _ hD h K h0 hd hK z hx hz n => ?_⟩
  have r0 : √(dim E) ≠ 0 := (root_pos hD).ne'
  have dD : 0 < dim E := by have := one_lt_dim hD; linarith
  obtain ⟨p, hp⟩ : ∃ p, p = 3 * exp (-(c * dim E * h ^ 2)) := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; positivity
  have q := rarely_leaves (ρ := (stdGaussian E).prod (volume : Measure unitInterval)) (refreshedTested_meas h K) z
    (fun w => (first_trajectory hD h0 K hx hz w).2) (q := ENNReal.ofReal p) (fun s hs => by
      rcases lt_or_ge (Module.finrank ℝ E) D₀ with small | large
      -- in a small dimension the bound is at least one
      · refine prob_le_one.trans (ENNReal.one_le_ofReal.mpr ?_)
        have a : dim E ≤ D₀ := by rw [dim]; exact_mod_cast small.le
        have b : c * dim E * h ^ 2 ≤ 1 := by
          calc c * dim E * h ^ 2 ≤ 1 / (D₀ * d ^ 2) * D₀ * d ^ 2 := by gcongr; rw [hc]; exact min_le_right _ _
            _ = 1 := by field_simp
        have e : exp (-1) ≤ exp (-(c * dim E * h ^ 2)) := exp_le_exp.mpr (by linarith)
        rw [hp]; linarith [exp_neg_one_gt_d9]
      refine (leaves hD h0 K s).trans ((A E large K (fun _ => ()) s.1 (h * √(dim E)) (by positivity) ?_ ?_ ?_).trans ?_)
      · rwa [mul_div_assoc, div_self r0, mul_one]
      · rwa [hs, mul_div_assoc, div_self r0, mul_one]
      · rwa [← mul_assoc, mul_div_assoc, div_self r0, mul_one]
      · rw [hp, mul_pow, sq_sqrt dD.le, mul_comm (h ^ 2), ← mul_assoc]
        gcongr
        rw [hc]; exact min_le_left _ _) n
  have mA : MeasurableSet {ω : ℕ → E × unitInterval |
      ∀ k ≤ n, (path (refreshedTested h K) z ω (k + 1)).1 = (path (refreshedTested h K) z ω 1).1} := by
    have m : ∀ k, Measurable fun ω : ℕ → E × unitInterval => (path (refreshedTested h K) z ω k).1 := fun k =>
      ((path_meas (refreshedTested_meas h K) k).comp ((measurable_const (a := z)).prodMk measurable_id)).fst
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurableSet_eq_fun (m _) (m _)
  have e : 3 * n * exp (-(c * dim E * h ^ 2)) = n * p := by rw [hp]; ring
  rw [e]
  refine real_of_le (by positivity) ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← compl_compl {ω | _}, prob_compl_eq_one_sub mA.compl]
  exact tsub_le_tsub_left q 1

/-- **Part (iii), the chain without the test.** -/
theorem free_chain {ϑ : ℝ} (h0 : 0 < ϑ) (h2 : ϑ ≤ π / √2) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ p : ℝ, 0 < p →
    ∃ δ : ℝ, 0 < δ ∧ ∃ D₀ : ℕ,
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (h : ℝ) (K : ℕ), 0 < h → h ≤ δ → |K * h - ϑ| ≤ δ →
        ∀ z : State E, z.1 = 0 → 1 - p ≤ (Measure.infinitePi fun _ : ℕ => stdGaussian E).real
          {ω | |‖(path (refreshed h K) z ω n).1‖ / √(dim E) - 1| ≤ ε} := by
  have hϑ : ϑ * √2 ≤ π := (le_div_iff₀ (by positivity)).mp h2
  obtain ⟨n₀, H⟩ := ShelWarm.warm_mode (Measure.dirac ()) (l := fun _ : Unit => DKD 1) (fun _ => ShelSign.comp_DKD) h0 hϑ hε
  refine ⟨n₀, fun n hn p hp => ?_⟩
  obtain ⟨d, d0, D₀, D2, A⟩ := H n hn hp
  refine ⟨d, d0, D₀, fun E _ _ _ _ _ hD h K hh hd hK z hx => real_of_le hp.le ?_⟩
  have hD2 : 2 ≤ Module.finrank ℝ E := D2.trans hD
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have r0 : √(dim E) ≠ 0 := (root_pos hD2).ne'
  have B := A E hD K (h * √(dim E)) (mul_pos hh (root_pos hD2)) (by rwa [mul_div_assoc, div_self r0, mul_one])
    (by rwa [← mul_assoc, mul_div_assoc, div_self r0, mul_one])
  have mS : MeasurableSet {y : E | |‖y‖ / √(dim E) - 1| ≤ ε} := measurableSet_le (by fun_prop) measurable_const
  -- The position after a trajectory has the distribution of the archive.
  have law : ∀ s : State E, (stdGaussian E).map (fun ξ => (refreshed h K s ξ).1) =
      ShelWarm.free (fun _ : Unit => DKD 1) K (Measure.pi fun _ : Fin K => (Measure.dirac () : Measure Unit)) (h * √(dim E)) s.1 := fun s => by
    have m1 : Measurable fun ξ : E => (refreshed h K s ξ).1 :=
      ((refreshed_meas h K).comp ((measurable_const (a := s)).prodMk measurable_id)).fst
    refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply m1 hS, ShelWarm.free_apply _ _ _ hD2 _ _ hS]
    have mG : Measurable fun y : State E => (S.indicator 1 (states h (fun _ : Unit => fun y => -y) y (fun _ => ()) K).1 : ℝ≥0∞) :=
      (measurable_one.indicator hS).comp (states_meas_neg h K).fst
    have l1 : (stdGaussian E) ((fun ξ => (refreshed h K s ξ).1) ⁻¹' S) =
        ∫⁻ ξ, (S.indicator 1 (states h (fun _ : Unit => fun y => -y) (fullRefresh s ξ) (fun _ => ()) K).1 : ℝ≥0∞) ∂stdGaussian E := by
      rw [← lintegral_indicator_one (m1 hS)]; rfl
    rw [l1, lintegral_refresh hD2 s mG]
    simp only [states_word hD2 hh]
    let G : Dir E → E := fun u => (FlowSteps.st (ShadowDensity.fld (ShadowThm.scr (L0 : E → ℝ))) (word K (h * √(dim E))) (s.1, u)).1
    have mg : Measurable G := by
      have : G = fun u : Dir E => (states h (fun _ : Unit => fun y => -y) (ofUnit (s.1, u)) (fun _ => ()) K).1 := by
        funext u; rw [states_word hD2 hh]; rfl
      rw [this]
      exact (((states_meas_neg h K).comp ofUnit_meas).comp ((measurable_const (a := s.1)).prodMk measurable_id)).fst
    have set : {q : Dir E × (Fin K → Unit) | (FlowSteps.st (ShadowDensity.fld (ShadowThm.scr (L0 : E → ℝ)))
        ((ShelSign.steps (fun _ : Unit => DKD 1) q.2).map (FlowSteps.scale (h * √(dim E)))) (s.1, q.1)).1 ∈ S} = (G ⁻¹' S) ×ˢ Set.univ := by
      ext q; simp [G, word]
    rw [set, Measure.prod_prod, measure_univ, mul_one, ← lintegral_indicator_one (mg hS)]
    rfl
  have M := marginal (ρ := stdGaussian E) (refreshed_meas h K) (f := Prod.fst) measurable_fst law z n
  have m3 : Measurable fun ω : ℕ → E => (path (refreshed h K) z ω n).1 :=
    ((path_meas (refreshed_meas h K) n).comp ((measurable_const (a := z)).prodMk measurable_id)).fst
  rw [hx] at M
  rw [← M, Measure.map_apply m3 mS] at B
  exact B

end Limits

/-! ### The proposition -/

/-- **A start at the mode** (`prop:s-start` of the Online Supplement). -/
theorem start_at_mode :
    -- (i) With the test, the first trajectory from the mode is accepted for all random numbers and ends at the
    -- distance `K h √D`.
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E], 2 ≤ Module.finrank ℝ E →
      ∀ (h : ℝ) (K : ℕ), 0 < h → ∀ z : State E, z.1 = 0 → ‖z.2‖ = √(dim E) → ∀ ω : E × unitInterval,
        refreshedTested h K z ω = refreshed h K z ω.1 ∧ ‖(refreshedTested h K z ω).1‖ = K * h * √(dim E)) ∧
    -- (ii) For `ϑ > 1` the chain stays at this point during all of `n` further trajectories with probability at least
    -- `1 - 3 n exp (-c D h²)`.
    (∀ ϑ : ℝ, 1 < ϑ → ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
        2 ≤ Module.finrank ℝ E → ∀ (h : ℝ) (K : ℕ), 0 < h → h ≤ δ → |K * h - ϑ| ≤ δ →
          ∀ z : State E, z.1 = 0 → ‖z.2‖ = √(dim E) → ∀ n : ℕ, 1 - 3 * n * exp (-(c * dim E * h ^ 2)) ≤
            (Measure.infinitePi fun _ : ℕ => (stdGaussian E).prod (volume : Measure unitInterval)).real
              {ω | ∀ k ≤ n, (path (refreshedTested h K) z ω (k + 1)).1 = (path (refreshedTested h K) z ω 1).1}) ∧
    -- (iii) Without Metropolis adjustment and for `ϑ ≤ π/√2`, the position after `n ≥ n₀` trajectories is close to the
    -- distance `√D`.
    (∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ π / √2 → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ p : ℝ, 0 < p → ∃ δ : ℝ, 0 < δ ∧ ∃ D₀ : ℕ,
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
        D₀ ≤ Module.finrank ℝ E → ∀ (h : ℝ) (K : ℕ), 0 < h → h ≤ δ → |K * h - ϑ| ≤ δ →
          ∀ z : State E, z.1 = 0 → 1 - p ≤ (Measure.infinitePi fun _ : ℕ => stdGaussian E).real
            {ω | |‖(path (refreshed h K) z ω n).1‖ / √(dim E) - 1| ≤ ε}) :=
  ⟨fun E _ _ _ hD _ K h0 _ hx hz ω => by
      let _ : MeasurableSpace E := borel E
      have : BorelSpace E := ⟨rfl⟩
      exact first_trajectory hD h0 K hx hz ω,
    fun _ h1 => stuck h1, fun _ h0 h2 _ hε => free_chain h0 h2 hε⟩

end RTS.Paper.RayTracer
