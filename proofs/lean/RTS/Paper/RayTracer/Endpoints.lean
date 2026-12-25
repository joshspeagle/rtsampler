import RTS.Paper.RayTracer.Lemmas
import RTS.Concentration.FullRefreshes.CycleLangevinStatements
import RTS.Concentration.FullRefreshes.RefreshAutocorrelations
import RTS.Langevin.GaussianLangevin.OptimalDamping

/-!
# The positions at full refreshes

This file contains steps of the proofs in `FullRefreshes.lean` and `RefreshCorrelations.lean`. A trajectory of Algorithm 1 that starts with a full refresh
depends on the old state only through the position. So the positions at the refreshes are a chain of their own, which is the chain of the archive. In the limit
`D → ∞` and then `h → 0` the coordinate `x₁` at the end of a trajectory of the duration `ϑ₀(γ_n)` has the distribution `N(0, 1)` for every start, and the values at
the refreshes are independent.

This file has no definition that a statement of the paper uses.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal BoundedContinuousFunction

namespace RTS.Paper.RayTracer

open Sampler (Phase unif)
open CoordPath (seqL cons)
open CoordCycleChain (cycK cycN)
open CoordRefreshLimit (pos recK)
open CoordRecord (recLaw)
open CoordRefreshHigh (HighDimR ChainsR)
open CoordDrift (stepK)
open StepMoments (NL)

set_option linter.unusedSectionVars false

/-! ### Two chains with the same observed steps -/

section General

variable {S Ω X Ω' : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Ω']

/-- The states of a chain in the notation of the archive. -/
theorem path_run (F : S → Ω → S) (z : S) (ω : ℕ → Ω) (k : ℕ) : path F z ω k = CoordPath.run (fun p : S × Ω => F p.1 p.2) z ω k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [path, ih]; rfl

theorem run_cons (Φ : S × Ω → S) (s : S) (w : Ω) (ω : ℕ → Ω) (m : ℕ) :
    CoordPath.run Φ s (cons (w, ω)) (m + 1) = CoordPath.run Φ (Φ (s, w)) ω m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Φ (CoordPath.run Φ s (cons (w, ω)) (m + 1), ω m) = Φ (CoordPath.run Φ (Φ (s, w)) ω m, ω m)
    rw [ih]

/-- The observed states of a chain, split after the first step. -/
theorem first_step {Φ : S × Ω → S} {N : Measure Ω} [IsProbabilityMeasure N] (mΦ : Measurable Φ) {b : S → X} (mb : Measurable b) {n : ℕ}
    {G : (Fin (n + 1) → X) → ℝ≥0∞} (mG : Measurable G) (s : S) :
    ∫⁻ ω, G (fun m => b (CoordPath.run Φ s ω (m + 1))) ∂seqL N =
      ∫⁻ w, ∫⁻ ω, G (Fin.cons (α := fun _ => X) (b (Φ (s, w))) fun m : Fin n => b (CoordPath.run Φ (Φ (s, w)) ω (m + 1))) ∂seqL N ∂N := by
  have m1 : Measurable fun ω : ℕ → Ω => G (fun m : Fin (n + 1) => b (CoordPath.run Φ s ω (m + 1))) :=
    mG.comp (measurable_pi_iff.mpr fun m => mb.comp ((CoordPath.measurable_run mΦ (m + 1)).comp (measurable_const.prodMk measurable_id)))
  have e : ∀ (w : Ω) (ω : ℕ → Ω), (fun m : Fin (n + 1) => b (CoordPath.run Φ s (cons (w, ω)) (m + 1))) =
      Fin.cons (α := fun _ => X) (b (Φ (s, w))) fun m : Fin n => b (CoordPath.run Φ (Φ (s, w)) ω (m + 1)) := fun w ω => by
    funext m
    refine Fin.cases ?_ (fun m => ?_) m
    · rfl
    · rw [Fin.cons_succ, Fin.val_succ, run_cons]
  calc ∫⁻ ω, G (fun m => b (CoordPath.run Φ s ω (m + 1))) ∂seqL N
      = ∫⁻ ω, G (fun m => b (CoordPath.run Φ s ω (m + 1))) ∂(N.prod (seqL N)).map cons := by rw [CoordPath.cons_law]
    _ = ∫⁻ q, G (fun m => b (CoordPath.run Φ s (cons q) (m + 1))) ∂N.prod (seqL N) := lintegral_map m1 CoordPath.measurable_cons
    _ = ∫⁻ w, ∫⁻ ω, G (fun m => b (CoordPath.run Φ s (cons (w, ω)) (m + 1))) ∂seqL N ∂N :=
        lintegral_prod _ (m1.comp CoordPath.measurable_cons).aemeasurable
    _ = _ := lintegral_congr fun w => lintegral_congr fun ω => congrArg G (e w ω)

/-- **Two chains with the same observed steps.** If the distribution of the observed value `a` after a step from `s` is the distribution of the next state of
a second chain from `a s`, the observed values of the first chain have the distribution of the second chain. -/
theorem records_eq {F : S × Ω → S} {F' : X × Ω' → X} {N : Measure Ω} [IsProbabilityMeasure N] {N' : Measure Ω'} [IsProbabilityMeasure N']
    (mF : Measurable F) (mF' : Measurable F') {a : S → X} (ma : Measurable a)
    (H : ∀ s, N.map (fun w => a (F (s, w))) = N'.map fun w => F' (a s, w)) (n : ℕ) :
    ∀ G : (Fin n → X) → ℝ≥0∞, Measurable G → ∀ s, ∫⁻ ω, G (fun m => a (CoordPath.run F s ω (m + 1))) ∂seqL N =
      ∫⁻ ω, G (fun m => CoordPath.run F' (a s) ω (m + 1)) ∂seqL N' := by
  induction n with
  | zero =>
    intro G _ s
    have e : ∀ f : Fin 0 → X, G f = G fun i => i.elim0 := fun f => congrArg G (funext fun i => i.elim0)
    calc ∫⁻ ω, G (fun m : Fin 0 => a (CoordPath.run F s ω (m + 1))) ∂seqL N = ∫⁻ _ω, G (fun i : Fin 0 => i.elim0) ∂seqL N :=
          lintegral_congr fun ω => e _
      _ = ∫⁻ _ω, G (fun i : Fin 0 => i.elim0) ∂seqL N' := by rw [lintegral_const, lintegral_const, measure_univ, measure_univ]
      _ = ∫⁻ ω, G (fun m : Fin 0 => CoordPath.run F' (a s) ω (m + 1)) ∂seqL N' := (lintegral_congr fun ω => e _).symm
  | succ n ih =>
    intro G mG s
    obtain ⟨K, hK⟩ : ∃ K : X → ℝ≥0∞, K = fun y => ∫⁻ ω, G (Fin.cons (α := fun _ => X) y fun m : Fin n => CoordPath.run F' y ω (m + 1)) ∂seqL N' :=
      ⟨_, rfl⟩
    have mK : Measurable K := by
      rw [hK]
      refine Measurable.lintegral_prod_right' (f := fun q : X × (ℕ → Ω') =>
        G (Fin.cons (α := fun _ => X) q.1 fun m : Fin n => CoordPath.run F' q.1 q.2 (m + 1))) (mG.comp (measurable_pi_iff.mpr fun m => ?_))
      refine Fin.cases ?_ (fun m => ?_) m
      · exact measurable_fst
      · exact CoordPath.measurable_run mF' (m + 1)
    have m1 : Measurable fun w : Ω => a (F (s, w)) := ma.comp (mF.comp (measurable_const.prodMk measurable_id))
    have m2 : Measurable fun w : Ω' => F' (a s, w) := mF'.comp (measurable_const.prodMk measurable_id)
    calc ∫⁻ ω, G (fun m => a (CoordPath.run F s ω (m + 1))) ∂seqL N
        = ∫⁻ w, ∫⁻ ω, G (Fin.cons (α := fun _ => X) (a (F (s, w))) fun m : Fin n => a (CoordPath.run F (F (s, w)) ω (m + 1))) ∂seqL N ∂N :=
          first_step mF ma mG s
      _ = ∫⁻ w, K (a (F (s, w))) ∂N := lintegral_congr fun w => by
          have mc : Measurable fun t : Fin n → X => G (Fin.cons (α := fun _ => X) (a (F (s, w))) t) := by
            refine mG.comp (measurable_pi_iff.mpr fun m => ?_)
            refine Fin.cases ?_ (fun m => ?_) m
            · exact measurable_const
            · exact measurable_pi_apply m
          rw [hK]
          exact ih (fun t => G (Fin.cons (α := fun _ => X) (a (F (s, w))) t)) mc (F (s, w))
      _ = ∫⁻ y, K y ∂N.map (fun w => a (F (s, w))) := (lintegral_map mK m1).symm
      _ = ∫⁻ y, K y ∂N'.map (fun w => F' (a s, w)) := by rw [H]
      _ = ∫⁻ w, K (F' (a s, w)) ∂N' := lintegral_map mK m2
      _ = ∫⁻ ω, G (fun m => CoordPath.run F' (a s) ω (m + 1)) ∂seqL N' := by
          rw [hK]
          exact (first_step (b := fun x => x) mF' measurable_id mG (a s)).symm

/-- An integral over the image of a product distribution. -/
theorem lintegral_image {Y : Type*} [MeasurableSpace Y] {μ : Measure S} {N : Measure Ω} [SFinite N] {F : S × Ω → Y} (mF : Measurable F) {G : Y → ℝ≥0∞}
    (mG : Measurable G) : ∫⁻ y, G y ∂(μ.prod N).map F = ∫⁻ s, ∫⁻ w, G (F (s, w)) ∂N ∂μ := by
  rw [lintegral_map mG mF]
  exact lintegral_prod _ (mG.comp mF).aemeasurable

/-- The same with a random start. -/
theorem records_law {F : S × Ω → S} {F' : X × Ω' → X} {N : Measure Ω} [IsProbabilityMeasure N] {N' : Measure Ω'} [IsProbabilityMeasure N']
    (mF : Measurable F) (mF' : Measurable F') {a : S → X} (ma : Measurable a)
    (H : ∀ s, N.map (fun w => a (F (s, w))) = N'.map fun w => F' (a s, w)) (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    (μ.prod (seqL N)).map (fun p (m : Fin n) => a (CoordPath.run F p.1 p.2 (m + 1))) =
      ((μ.map a).prod (seqL N')).map fun p (m : Fin n) => CoordPath.run F' p.1 p.2 (m + 1) := by
  have : IsProbabilityMeasure (μ.map a) := (Measure.isProbabilityMeasure_map_iff ma.aemeasurable).mpr inferInstance
  have m1 : Measurable fun (p : S × (ℕ → Ω)) (m : Fin n) => a (CoordPath.run F p.1 p.2 (m + 1)) :=
    measurable_pi_iff.mpr fun m => ma.comp (CoordPath.measurable_run mF (m + 1))
  have m2 : Measurable fun (p : X × (ℕ → Ω')) (m : Fin n) => CoordPath.run F' p.1 p.2 (m + 1) :=
    measurable_pi_iff.mpr fun m => CoordPath.measurable_run mF' (m + 1)
  refine Measure.ext_of_lintegral _ fun G mG => ?_
  have m3 : Measurable fun x : X => ∫⁻ ω, G (fun m : Fin n => CoordPath.run F' x ω (m + 1)) ∂seqL N' :=
    Measurable.lintegral_prod_right' (f := fun p : X × (ℕ → Ω') => G (fun m : Fin n => CoordPath.run F' p.1 p.2 (m + 1))) (mG.comp m2)
  exact (lintegral_image m1 mG).trans ((lintegral_congr fun s => records_eq mF mF' ma H n G mG s).trans
    ((lintegral_map m3 ma).symm.trans (lintegral_image m2 mG).symm))

/-- If the distribution of the observed value after a step does not depend on the state, the observed values are independent. -/
theorem independent_records {F : S × Ω → S} {N : Measure Ω} [IsProbabilityMeasure N] (mF : Measurable F) {a : S → X} (ma : Measurable a)
    {g : Measure X} [IsProbabilityMeasure g] (H : ∀ s, N.map (fun w => a (F (s, w))) = g) (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    (μ.prod (seqL N)).map (fun p (m : Fin n) => a (CoordPath.run F p.1 p.2 (m + 1))) = Measure.pi fun _ : Fin n => g := by
  have : IsProbabilityMeasure (μ.map a) := (Measure.isProbabilityMeasure_map_iff ma.aemeasurable).mpr inferInstance
  have h := records_law (F' := fun p : X × X => p.2) (N' := g) mF measurable_snd ma (fun s => by rw [H s]; exact (Measure.map_id (μ := g)).symm) μ n
  rw [h]
  have m1 : Measurable fun (ω : ℕ → X) (m : Fin n) => ω m := measurable_pi_iff.mpr fun m => measurable_pi_apply (m : ℕ)
  have e : (fun (p : X × (ℕ → X)) (m : Fin n) => CoordPath.run (fun p : X × X => p.2) p.1 p.2 (m + 1)) = (fun (ω : ℕ → X) (m : Fin n) => ω m) ∘ Prod.snd := rfl
  rw [e, ← Measure.map_map m1 measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  have d := draws_fin g measurable_id n
  rw [Measure.map_id] at d
  exact d

end General

/-! ### The limit of the archive at the first zero -/

section Limit

open CoordBrownian (Good)
open CoordLangevinCycle (Gc gc inB)

/-- **At the first zero of the autocorrelation the next position does not depend on the last one.** -/
theorem next_law {γ ϑ : ℝ} (hγ : 0 < γ) (h0 : 0 ≤ ϑ) (z : Langevin.C γ ϑ = 0) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : Good B P) {c : Fin 1 → ℝ} (hc : c 0 ^ 2 = 2 * γ) (x : Fin 1 → ℝ) :
    (inB (Measure.dirac ()) P 1).map (fun q => Gc γ c B (fun _ : Unit => ϑ) (x, q) 0) = gaussianReal 0 1 := by
  have m := CoordRecords.measurable_end (c := c) (ang := fun _ : Unit => ϑ) hB hγ measurable_const x 0
  have : IsProbabilityMeasure ((inB (Measure.dirac ()) P 1).map fun q => Gc γ c B (fun _ : Unit => ϑ) (x, q) 0) :=
    (Measure.isProbabilityMeasure_map_iff m.aemeasurable).mpr inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have I : Integrable (fun q => f (Gc γ c B (fun _ : Unit => ϑ) (x, q) 0)) (inB (Measure.dirac ()) P 1) :=
    (integrable_map_measure f.continuous.aestronglyMeasurable m.aemeasurable).mp (f.integrable _)
  rw [integral_map m.aemeasurable f.continuous.aestronglyMeasurable,
    CoordRecords.next hB hγ measurable_const (fun _ => h0) hc x f.continuous.measurable I, Schemes.T]
  simp [z]

/-- The values of the coordinate at the ends of the trajectories from the records of the archive. -/
def endValues {n m : ℕ} (y : Fin (n + 1) → (Fin 1 → ℝ) × (Fin 1 → Fin m → Fin 2 → ℝ)) (i : Fin (n + 1)) : ℝ := (y i).1 0

theorem endValues_cont {n m : ℕ} : Continuous (endValues (n := n) (m := m)) := by unfold endValues; fun_prop

/-- The ends of the trajectories of the limit process are independent. -/
theorem limit_ends {γ ϑ : ℝ} (hγ : 0 < γ) (h0 : 0 ≤ ϑ) (z : Langevin.C γ ϑ = 0) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : Good B P) {c : Fin 1 → ℝ} (hc : c 0 ^ 2 = 2 * γ) {m : ℕ} (τ : Fin m → ℝ) (ν : Measure (Fin 1 → ℝ)) [IsProbabilityMeasure ν] (n : ℕ) :
    (((recLaw (Gc γ c B fun _ : Unit => ϑ) id (gc γ c B (fun _ : Unit => ϑ) τ) (inB (Measure.dirac ()) P 1) ν n).map endValues :
      ProbabilityMeasure (Fin (n + 1) → ℝ)) : Measure (Fin (n + 1) → ℝ)) = Measure.pi fun _ => gaussianReal 0 1 := by
  have mG := CoordLangevinCycle.measurable_Gc (c := c) (ang := fun _ : Unit => ϑ) hB hγ measurable_const
  have mg := CoordLangevinCycle.measurable_gc (c := c) (ang := fun _ : Unit => ϑ) (τ := τ) hB hγ measurable_const
  have h := independent_records (N := inB (Measure.dirac ()) P 1) mG (a := fun y : Fin 1 → ℝ => y 0) (measurable_pi_apply 0)
    (fun x => next_law hγ h0 z hB hc x) ν (n + 1)
  rw [← h]
  exact Measure.map_map endValues_cont.measurable (CoordRecord.measurable_rec mG measurable_id mg n)

end Limit

/-! ### The chain of the positions of the paper -/

section Positions

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The position in the units of the archive. -/
noncomputable def unitPosition (z : State E) : E := (√(dim E))⁻¹ • z.1

theorem unitPosition_meas : Measurable (unitPosition (E := E)) := by unfold unitPosition; fun_prop

/-- An integral over the vector `ξ` of a full refresh is an integral over the uniform direction. -/
theorem lintegral_fullRefresh (hD : 2 ≤ Module.finrank ℝ E) (z : State E) {G : State E → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ξ, G (fullRefresh z ξ) ∂stdGaussian E = ∫⁻ u, G (ofUnit (z.1, u)) ∂unif E := by
  have m : Measurable fun ξ : E => rescale z.2 ξ := ((fullRefresh_meas (E := E)).snd.comp ((measurable_const (a := z)).prodMk measurable_id) :)
  have mv : Measurable fun v : E => G (z.1, v) := hG.comp (measurable_const.prodMk measurable_id)
  have mu : Measurable fun u : Dir E => √(dim E) • (u : E) := by fun_prop
  calc ∫⁻ ξ, G (fullRefresh z ξ) ∂stdGaussian E = ∫⁻ v, G (z.1, v) ∂(stdGaussian E).map fun ξ => rescale z.2 ξ := (lintegral_map mv m).symm
    _ = ∫⁻ v, G (z.1, v) ∂(unif E).map fun u : Dir E => √(dim E) • (u : E) := by rw [fullRefresh_law hD, uniformVelocity_eq]
    _ = ∫⁻ u, G (ofUnit (z.1, u)) ∂unif E := lintegral_map mv mu

/-- The states of the chain without refreshes in the units of the archive. -/
theorem path_scaled (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (σ : ℝ) (z : Phase E) (ω : ℕ → E × E) (k : ℕ) :
    path (pass h 0 (noisy (fun y => -y) σ)) (ofScaled z) ω k =
      ofScaled (CoordPath.run (stepK h σ √(dim E) (dim E / (dim E - 1)) 0 (1 : E →L[ℝ] E)) z ω k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have p := pass_scaled hD h0 0 σ id (CoordPath.run (stepK h σ √(dim E) (dim E / (dim E - 1)) 0 (1 : E →L[ℝ] E)) z ω k) (ω k)
    rw [mul_zero, zero_mul, zero_div, Real.sqrt_zero] at p
    rw [path, ih]
    exact p

/-- The state after a trajectory of `K` steps, as a function of the position before the refresh, the new direction and the random numbers of the steps. -/
noncomputable def after (h σ : ℝ) (K : ℕ) (p : E × (Dir E × (ℕ → E × E))) : State E :=
  ofScaled (CoordPath.run (stepK h σ √(dim E) (dim E / (dim E - 1)) 0 (1 : E →L[ℝ] E)) (p.1, p.2.1) p.2.2 K)

theorem after_meas (h σ : ℝ) (K : ℕ) : Measurable (after (E := E) h σ K) := by
  have m : Measurable fun p : E × (Dir E × (ℕ → E × E)) => ((p.1, p.2.1), p.2.2) := by fun_prop
  exact ofScaled_meas.comp ((CoordPath.measurable_run CoordDrift.measurable_stepK K).comp m)

theorem unitPosition_after (hD : 2 ≤ Module.finrank ℝ E) (h σ : ℝ) (K : ℕ) (X : E) (w : Dir E × (ℕ → E × E)) :
    unitPosition (after h σ K (X, w)) = cycK h σ √(dim E) (dim E / (dim E - 1)) (1 : E →L[ℝ] E) (fun _ : Unit => K) (X, ((), w)) := by
  rw [unitPosition, after, ofScaled, smul_smul, inv_mul_cancel₀ (root_pos hD).ne', one_smul]
  rfl

/-- **One trajectory from the state `z`**, with a uniform direction in place of the vector of the full refresh. -/
theorem lintegral_trajectory (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (σ : ℝ) (K : ℕ) (z : State E) {G : State E → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ ω, G (trajectory true h 0 (noisy (fun y => -y) σ) K z ω) ∂trajectoryDraws E =
      ∫⁻ w, G (after h σ K (unitPosition z, w)) ∂(unif E).prod (seqL (NL E)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have mP := pass_meas (E := E) h 0 (noisy_meas (s := fun y : E => -y) measurable_neg σ)
  have mT := trajectory_meas true h 0 (noisy_meas (s := fun y : E => -y) measurable_neg σ) K
  have c : Measurable fun ω : E × (ℕ → E × E) => (z, ω) := measurable_const.prodMk measurable_id
  have mT' : Measurable fun ω : E × (ℕ → E × E) => trajectory true h 0 (noisy (fun y => -y) σ) K z ω := (mT.comp c :)
  have p0 : Measurable fun q : State E × (ℕ → E × E) => G (path (pass h 0 (noisy (fun y => -y) σ)) q.1 q.2 K) := mG.comp (path_meas mP K)
  have p1 : Measurable fun z' : State E => ∫⁻ ω, G (path (pass h 0 (noisy (fun y => -y) σ)) z' ω K) ∂Measure.infinitePi fun _ : ℕ => normalDraws E :=
    p0.lintegral_prod_right'
  have e : ∀ (u : Dir E) (ω : ℕ → E × E), path (pass h 0 (noisy (fun y => -y) σ)) (ofUnit (z.1, u)) ω K = after h σ K (unitPosition z, (u, ω)) := fun u ω => by
    have a : ofUnit (z.1, u) = ofScaled (unitPosition z, u) := by
      rw [ofUnit, ofScaled, unitPosition, smul_smul, mul_inv_cancel₀ (root_pos hD).ne', one_smul]
    rw [a, path_scaled hD h0 σ]
    rfl
  have c1 : Measurable fun w : Dir E × (ℕ → E × E) => G (after h σ K (unitPosition z, w)) :=
    mG.comp ((after_meas h σ K).comp ((measurable_const (a := unitPosition z)).prodMk measurable_id) :)
  calc ∫⁻ ω, G (trajectory true h 0 (noisy (fun y => -y) σ) K z ω) ∂trajectoryDraws E
      = ∫⁻ ξ, ∫⁻ ω, G (path (pass h 0 (noisy (fun y => -y) σ)) (fullRefresh z ξ) ω K) ∂(Measure.infinitePi fun _ : ℕ => normalDraws E)
          ∂stdGaussian E := lintegral_prod _ (mG.comp mT').aemeasurable
    _ = ∫⁻ u, ∫⁻ ω, G (path (pass h 0 (noisy (fun y => -y) σ)) (ofUnit (z.1, u)) ω K) ∂(Measure.infinitePi fun _ : ℕ => normalDraws E) ∂unif E :=
        lintegral_fullRefresh hD z p1
    _ = ∫⁻ u, ∫⁻ ω, G (after h σ K (unitPosition z, (u, ω))) ∂seqL (NL E) ∂unif E := by simp only [e]; rfl
    _ = ∫⁻ w, G (after h σ K (unitPosition z, w)) ∂(unif E).prod (seqL (NL E)) := (lintegral_prod _ c1.aemeasurable).symm

/-- The state after a trajectory from a random start depends only on the distribution of the position. -/
theorem lintegral_next (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (σ : ℝ) (K : ℕ) (μ : Measure (State E)) [IsProbabilityMeasure μ]
    {G : State E → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ z, G z ∂(μ.prod (trajectoryDraws E)).map (fun q => trajectory true h 0 (noisy (fun y => -y) σ) K q.1 q.2) =
      ∫⁻ X, ∫⁻ w, G (after h σ K (X, w)) ∂(unif E).prod (seqL (NL E)) ∂μ.map unitPosition := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have mT := trajectory_meas true h 0 (noisy_meas (s := fun y : E => -y) measurable_neg σ) K
  have m3 : Measurable fun X : E => ∫⁻ w, G (after h σ K (X, w)) ∂(unif E).prod (seqL (NL E)) :=
    Measurable.lintegral_prod_right' (f := fun p => G (after h σ K p)) (mG.comp (after_meas h σ K))
  exact (lintegral_image mT mG).trans ((lintegral_congr fun z => lintegral_trajectory hD h0 σ K z mG).trans (lintegral_map m3 unitPosition_meas).symm)

/-- An integral over the random numbers of one trajectory of the archive. -/
theorem lintegral_cycle (hD : 2 ≤ Module.finrank ℝ E) (h σ : ℝ) (K : ℕ) (X : E) {G : E → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ w, G (cycK h σ √(dim E) (dim E / (dim E - 1)) (1 : E →L[ℝ] E) (fun _ : Unit => K) (X, w)) ∂cycN (Measure.dirac ()) E =
      ∫⁻ w, G (unitPosition (after h σ K (X, w))) ∂(unif E).prod (seqL (NL E)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have mc := CoordRefreshLimit.measurable_cyc (h := h) (σ := σ) (d := √(dim E)) (κ := dim E / (dim E - 1)) (K := (1 : E →L[ℝ] E))
    (k := fun _ : Unit => K) measurable_const
  have mc' : Measurable fun w : Unit × (Dir E × (ℕ → E × E)) =>
      G (cycK h σ √(dim E) (dim E / (dim E - 1)) (1 : E →L[ℝ] E) (fun _ : Unit => K) (X, w)) :=
    mG.comp (mc.comp ((measurable_const (a := X)).prodMk measurable_id) :)
  simp only [unitPosition_after hD]
  rw [cycN, lintegral_prod _ mc'.aemeasurable, lintegral_dirac]

/-- An integral over the next position of the chain of the archive. -/
theorem lintegral_law (hD : 2 ≤ Module.finrank ℝ E) (h σ : ℝ) (K : ℕ) (ν : Measure E) {G : E → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ x, G x ∂CoordPath.law (cycK h σ √(dim E) (dim E / (dim E - 1)) (1 : E →L[ℝ] E) fun _ : Unit => K) (cycN (Measure.dirac ()) E) ν =
      ∫⁻ X, ∫⁻ w, G (unitPosition (after h σ K (X, w))) ∂(unif E).prod (seqL (NL E)) ∂ν := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have mc := CoordRefreshLimit.measurable_cyc (h := h) (σ := σ) (d := √(dim E)) (κ := dim E / (dim E - 1)) (K := (1 : E →L[ℝ] E))
    (k := fun _ : Unit => K) measurable_const
  exact (lintegral_image mc mG).trans (lintegral_congr fun X => lintegral_cycle hD h σ K X mG)

/-- **One trajectory seen in the positions** is a step of the chain of the archive. -/
theorem trajectory_cycle (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (σ : ℝ) (K : ℕ) (z : State E) :
    (trajectoryDraws E).map (fun ω => unitPosition (trajectory true h 0 (noisy (fun y => -y) σ) K z ω)) =
      (cycN (Measure.dirac ()) E).map fun w =>
        cycK h σ √(dim E) (dim E / (dim E - 1)) (1 : E →L[ℝ] E) (fun _ : Unit => K) (unitPosition z, w) := by
  have mT := trajectory_meas true h 0 (noisy_meas (s := fun y : E => -y) measurable_neg σ) K
  have c : Measurable fun ω : E × (ℕ → E × E) => (z, ω) := measurable_const.prodMk measurable_id
  have mT' : Measurable fun ω : E × (ℕ → E × E) => unitPosition (trajectory true h 0 (noisy (fun y => -y) σ) K z ω) :=
    unitPosition_meas.comp (mT.comp c :)
  have mc := CoordRefreshLimit.measurable_cyc (h := h) (σ := σ) (d := √(dim E)) (κ := dim E / (dim E - 1)) (K := (1 : E →L[ℝ] E))
    (k := fun _ : Unit => K) measurable_const
  have mc' : Measurable fun w : Unit × (Dir E × (ℕ → E × E)) =>
      cycK h σ √(dim E) (dim E / (dim E - 1)) (1 : E →L[ℝ] E) (fun _ : Unit => K) (unitPosition z, w) :=
    (mc.comp ((measurable_const (a := unitPosition z)).prodMk measurable_id) :)
  refine Measure.ext_of_lintegral _ fun G mG => ?_
  rw [lintegral_map mG mT', lintegral_map mG mc', lintegral_cycle hD h σ K _ mG]
  exact lintegral_trajectory hD h0 σ K z (mG.comp unitPosition_meas)

/-- **Stationary distributions** of the trajectories give stationary distributions of the positions. -/
theorem positions_stationary (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (σ : ℝ) (K : ℕ) {μ : Measure (State E)}
    (st : Stationary (trajectory true h 0 (noisy (fun y => -y) σ) K) (trajectoryDraws E) μ) :
    CoordPath.Stat (cycK h σ √(dim E) (dim E / (dim E - 1)) (1 : E →L[ℝ] E) fun _ : Unit => K) (cycN (Measure.dirac ()) E) (μ.map unitPosition) := by
  have := st.prob
  have key : CoordPath.law (cycK h σ √(dim E) (dim E / (dim E - 1)) (1 : E →L[ℝ] E) fun _ : Unit => K) (cycN (Measure.dirac ()) E)
      (μ.map unitPosition) = μ.map unitPosition := by
    refine Measure.ext_of_lintegral _ fun G mG => ?_
    have a := lintegral_next hD h0 σ K μ (mG.comp unitPosition_meas)
    rw [st.step] at a
    exact (lintegral_law hD h σ K _ mG).trans (a.symm.trans (lintegral_map mG unitPosition_meas).symm)
  exact key

/-- **A stationary distribution of the positions gives a stationary distribution of the trajectories.** -/
theorem exists_stationary (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (σ : ℝ) (K : ℕ) {ν : Measure E} [IsProbabilityMeasure ν]
    (st : CoordPath.Stat (cycK h σ √(dim E) (dim E / (dim E - 1)) (1 : E →L[ℝ] E) fun _ : Unit => K) (cycN (Measure.dirac ()) E) ν) :
    ∃ μ, StationaryLaw (trajectory true h 0 (noisy (fun y => -y) σ) K) (trajectoryDraws E) μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have mT := trajectory_meas true h 0 (noisy_meas (s := fun y : E => -y) measurable_neg σ) K
  have mJ : Measurable fun X : E => ((√(dim E) • X, 0) : State E) := by fun_prop
  -- the start has the velocity zero, and a trajectory gives the stationary distribution
  obtain ⟨μ₀, e₀⟩ : ∃ μ₀ : Measure (State E), μ₀ = ν.map fun X => (√(dim E) • X, 0) := ⟨_, rfl⟩
  have p₀ : IsProbabilityMeasure μ₀ := by rw [e₀]; exact (Measure.isProbabilityMeasure_map_iff mJ.aemeasurable).mpr inferInstance
  obtain ⟨μ, e₁⟩ : ∃ μ : Measure (State E), μ = (μ₀.prod (trajectoryDraws E)).map fun q => trajectory true h 0 (noisy (fun y => -y) σ) K q.1 q.2 := ⟨_, rfl⟩
  have p₁ : IsProbabilityMeasure μ := by rw [e₁]; exact (Measure.isProbabilityMeasure_map_iff mT.aemeasurable).mpr inferInstance
  -- both distributions have the same positions
  have a₀ : μ₀.map unitPosition = ν := by
    rw [e₀, Measure.map_map unitPosition_meas mJ]
    have : unitPosition ∘ (fun X : E => ((√(dim E) • X, 0) : State E)) = id := by
      funext X; simp only [Function.comp, unitPosition, smul_smul, inv_mul_cancel₀ (root_pos hD).ne', one_smul, id]
    rw [this, Measure.map_id]
  have st' : CoordPath.law (cycK h σ √(dim E) (dim E / (dim E - 1)) (1 : E →L[ℝ] E) fun _ : Unit => K) (cycN (Measure.dirac ()) E) ν = ν := st
  have a₁ : μ.map unitPosition = ν := by
    refine Measure.ext_of_lintegral _ fun G mG => ?_
    have b := lintegral_next hD h0 σ K μ₀ (mG.comp unitPosition_meas)
    rw [a₀, ← e₁] at b
    have s := lintegral_law hD h σ K ν mG
    rw [st'] at s
    exact (lintegral_map mG unitPosition_meas).trans (b.trans s.symm)
  refine ⟨μ, ⟨p₁, ?_⟩, ?_⟩
  · refine Measure.ext_of_lintegral _ fun G mG => ?_
    have l := lintegral_next hD h0 σ K μ mG
    have r := lintegral_next hD h0 σ K μ₀ mG
    rw [a₁] at l
    rw [a₀, ← e₁] at r
    exact l.trans r.symm
  · have ms : MeasurableSet {z : State E | ‖z.2‖ = √(dim E)} := measurableSet_eq_fun (by fun_prop) measurable_const
    have z : ∀ (X : E) (w : Dir E × (ℕ → E × E)), ({z : State E | ‖z.2‖ = √(dim E)}ᶜ).indicator (1 : State E → ℝ≥0∞) (after h σ K (X, w)) = 0 := fun X w =>
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (speed_ofScaled _)) _
    have k := lintegral_next hD h0 σ K μ₀ (G := ({z : State E | ‖z.2‖ = √(dim E)}ᶜ).indicator 1) (measurable_one.indicator ms.compl)
    rw [← e₁, lintegral_indicator_one ms.compl] at k
    simp only [z, lintegral_zero] at k
    exact ae_iff.mpr k

/-- The values of `x₁ = ⟪e, x⟫` after the trajectories `1, …, n + 1` in the records of the archive. -/
theorem values_law (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (σ : ℝ) (K : ℕ) (e : E) (μ : Measure (State E)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure (μ.map (unitPosition (E := E)))] [Nontrivial E] (n : ℕ) :
    (runLaw μ (trajectoryDraws E)).map (fun q (m : Fin (n + 1)) => ⟪e, (path (trajectory true h 0 (noisy (fun y => -y) σ) K) q.1 q.2 (m + 1)).1⟫) =
      (((recLaw (cycK h σ √(dim E) (dim E / (dim E - 1)) (1 : E →L[ℝ] E) fun _ : Unit => K) (pos √(dim E) fun _ : Fin 1 => e)
        (recK h σ √(dim E) (dim E / (dim E - 1)) (1 : E →L[ℝ] E) (fun _ : Unit => K) (fun _ : Fin 1 => e) (Fin.elim0 : Fin 0 → ℕ))
        (cycN (Measure.dirac ()) E) (μ.map unitPosition) n).map endValues :
          ProbabilityMeasure (Fin (n + 1) → ℝ)) : Measure (Fin (n + 1) → ℝ)) := by
  have mT := trajectory_meas true h 0 (noisy_meas (s := fun y : E => -y) measurable_neg σ) K
  have mc := CoordRefreshLimit.measurable_cyc (h := h) (σ := σ) (d := √(dim E)) (κ := dim E / (dim E - 1)) (K := (1 : E →L[ℝ] E))
    (k := fun _ : Unit => K) measurable_const
  have mr := CoordRefreshLimit.measurable_recK (h := h) (σ := σ) (d := √(dim E)) (κ := dim E / (dim E - 1)) (K := (1 : E →L[ℝ] E))
    (k := fun _ : Unit => K) measurable_const (fun _ : Fin 1 => e) (Fin.elim0 : Fin 0 → ℕ)
  have r := records_law (F := fun p : State E × (E × (ℕ → E × E)) => trajectory true h 0 (noisy (fun y => -y) σ) K p.1 p.2) mT mc unitPosition_meas
    (trajectory_cycle hD h0 σ K) μ (n + 1)
  have mv : Measurable fun (y : Fin (n + 1) → E) (m : Fin (n + 1)) => √(dim E) * ⟪e, y m⟫ := by fun_prop
  have m1 : Measurable fun (p : State E × (ℕ → E × (ℕ → E × E))) (m : Fin (n + 1)) =>
      unitPosition (CoordPath.run (fun p : State E × (E × (ℕ → E × E)) => trajectory true h 0 (noisy (fun y => -y) σ) K p.1 p.2) p.1 p.2 (m + 1)) :=
    measurable_pi_iff.mpr fun m => unitPosition_meas.comp (CoordPath.measurable_run mT (m + 1))
  have m2 : Measurable fun (p : E × (ℕ → Unit × (Dir E × (ℕ → E × E)))) (m : Fin (n + 1)) =>
      CoordPath.run (cycK h σ √(dim E) (dim E / (dim E - 1)) (1 : E →L[ℝ] E) fun _ : Unit => K) p.1 p.2 (m + 1) :=
    measurable_pi_iff.mpr fun m => CoordPath.measurable_run mc (m + 1)
  have r' := congrArg (Measure.map fun (y : Fin (n + 1) → E) (m : Fin (n + 1)) => √(dim E) * ⟪e, y m⟫) r
  rw [Measure.map_map mv m1, Measure.map_map mv m2] at r'
  have e1 : (fun (q : State E × (ℕ → E × (ℕ → E × E))) (m : Fin (n + 1)) =>
      ⟪e, (path (trajectory true h 0 (noisy (fun y => -y) σ) K) q.1 q.2 (m + 1)).1⟫) = (fun (y : Fin (n + 1) → E) (m : Fin (n + 1)) => √(dim E) * ⟪e, y m⟫) ∘
      fun (p : State E × (ℕ → E × (ℕ → E × E))) (m : Fin (n + 1)) =>
        unitPosition (CoordPath.run (fun p : State E × (E × (ℕ → E × E)) => trajectory true h 0 (noisy (fun y => -y) σ) K p.1 p.2) p.1 p.2 (m + 1)) := by
    funext q m
    simp only [Function.comp, unitPosition, ← path_run (trajectory true h 0 (noisy (fun y : E => -y) σ) K), real_inner_smul_right]
    rw [← mul_assoc, mul_inv_cancel₀ (root_pos hD).ne', one_mul]
  have mp : Measurable (pos √(dim E) fun _ : Fin 1 => e) := CoordRefreshLimit.measurable_pos _
  have L := Measure.map_map (μ := (μ.map (unitPosition (E := E))).prod (seqL (cycN (Measure.dirac ()) E))) endValues_cont.measurable
    (CoordRecord.measurable_rec mc mp mr n)
  rw [e1, runLaw]
  exact r'.trans L.symm

end Positions

/-! ### The limits -/

instance runLaw_prob {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] (start : Measure S) [IsProbabilityMeasure start] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] : IsProbabilityMeasure (runLaw start ρ) := by unfold runLaw; infer_instance

/-- **The limit `D → ∞` at a fixed step** for the values of `x₁` at the ends of the trajectories. -/
theorem refreshed_high {h σ : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (K : ℕ) {n : ℕ} {ρ : ProbabilityMeasure (Fin (n + 1) → (Fin 1 → ℝ) × (Fin 1 → Fin 0 → Fin 2 → ℝ))}
    (H : HighDimR h σ (fun _ : Unit => K) (Measure.dirac ()) (fun _ : Fin 1 => 1) (Fin.elim0 : Fin 0 → ℕ) n ρ) {E : ℕ → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)]
    [∀ i, BorelSpace (E i)] {e : ∀ i, E i} (he : ∀ i, ‖e i‖ = 1) {μ : ∀ i, Measure (State (E i))} [∀ i, IsProbabilityMeasure (μ i)]
    (hE : Tendsto (fun i => Module.finrank ℝ (E i)) atTop atTop)
    (st : ∀ i, StationaryLaw (trajectory true h 0 (noisy (fun y => -y) σ) K) (trajectoryDraws (E i)) (μ i)) :
    TendstoInDistribution (fun i q (m : Fin (n + 1)) => ⟪e i, (path (trajectory true h 0 (noisy (fun y => -y) σ) K) q.1 q.2 (m + 1)).1⟫) atTop
      (fun y : Fin (n + 1) → ℝ => y) (fun i => runLaw (μ i) (trajectoryDraws (E i)))
      ((ρ.map endValues : ProbabilityMeasure (Fin (n + 1) → ℝ)) : Measure (Fin (n + 1) → ℝ)) := by
  have mV : ∀ i, Measurable fun (q : State (E i) × (ℕ → E i × (ℕ → E i × E i))) (m : Fin (n + 1)) =>
      ⟪e i, (path (trajectory true h 0 (noisy (fun y => -y) σ) K) q.1 q.2 (m + 1)).1⟫ := fun i => by
    refine measurable_pi_iff.mpr fun m => ?_
    have := (path_meas (trajectory_meas true h 0 (noisy_meas (s := fun y : E i => -y) measurable_neg σ) K) (m + 1)).fst
    exact this.const_inner
  refine ⟨fun i => (mV i).aemeasurable, aemeasurable_id, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hE.eventually_ge_atTop 16)
  rw [← tendsto_add_atTop_iff_nat N]
  have D16 : ∀ i, 16 ≤ Module.finrank ℝ (E (i + N)) := fun i => hN _ (Nat.le_add_left N i)
  have D2 : ∀ i, 2 ≤ Module.finrank ℝ (E (i + N)) := fun i => le_trans (by norm_num) (D16 i)
  have nt : ∀ i, Nontrivial (E (i + N)) := fun i => Module.nontrivial_of_finrank_pos (R := ℝ) (lt_of_lt_of_le (by norm_num) (D16 i))
  have pr : ∀ i, IsProbabilityMeasure ((μ (i + N)).map (unitPosition (E := E (i + N)))) := fun i =>
    (Measure.isProbabilityMeasure_map_iff unitPosition_meas.aemeasurable).mpr inferInstance
  have dl : Tendsto (fun i => √(dim (E (i + N)))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (hE.comp (tendsto_add_atTop_nat N)))
  have ch : ChainsR h σ 1 (fun _ : Unit => K) (Measure.dirac ()) (fun i => E (i + N)) (fun i => √(dim (E (i + N))))
      (fun i => dim (E (i + N)) / (dim (E (i + N)) - 1)) (fun i => (1 : E (i + N) →L[ℝ] E (i + N))) fun i => (μ (i + N)).map unitPosition := by
    refine ⟨fun i => ?_, fun _ => CoordNoise.nrm_one, dl, fun i => positions_stationary (D2 i) h0 σ K (st (i + N)).toStationary⟩
    have p := par_of (E := E (i + N)) (D16 i) h0 hσ (γr := 0) le_rfl (T := 0) (by ring)
    simpa using p
  have orth : ∀ i, Orthonormal ℝ fun _ : Fin 1 => e (i + N) := fun i => ⟨fun _ => he _, fun a b hab => absurd (Subsingleton.elim a b) hab⟩
  have L := H 1 (fun i => E (i + N)) (fun i => √(dim (E (i + N)))) _ _ _ ch (fun i _ => e (i + N)) (fun i _ => e (i + N)) orth orth (fun _ _ => 1)
    (fun i j => by rw [one_smul]; exact congrFun (congrArg DFunLike.coe (ContinuousLinearMap.adjoint_id (𝕜 := ℝ) (E := E (i + N)))) _)
    fun _ => tendsto_const_nhds
  refine ((ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ L endValues_cont).congr fun i => Subtype.ext ?_).trans_eq ?_
  · exact (values_law (D2 i) h0 σ K (e (i + N)) (μ (i + N)) n).symm
  · congr 1
    exact Subtype.ext Measure.map_id.symm

end RTS.Paper.RayTracer
