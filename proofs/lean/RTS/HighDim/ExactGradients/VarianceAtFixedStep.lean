import RTS.Paper.RayTracer.Endpoints
import RTS.Paper.RayTracer.RefreshUnique
import RTS.HighDim.ExactGradients.TemperingHighDim
import RTS.HighDim.ExactGradients.MarginalsTotalVariation

/-!
# The variance on a standard normal target at a fixed step

Paper on constant-speed samplers, Online Appendix 2, Theorem "Variance at a fixed step" (`thm:f-normal`).

The target is `N(0, I)`, the scores have the errors `σ ζ` with `σ ≤ σb`, and `σ = 0` is included. Trajectories of `K` steps of Algorithm 1 with `a ≤ K h ≤ b < π/√2` begin with a
full refresh. `nextPosition` is the position at the end of a trajectory, and `Stationary (nextPosition h σ K) (trajectoryDraws E) ν` says that `ν` is a stationary distribution of
the positions at the trajectory ends.

* `variance_at_fixed_step`: the theorem. Part (i) is the equation for the variance `R` with its solution and its series, and part (ii) has the existence of a stationary
  distribution that is invariant under rotations, the convergence of `|x|²/D` to `R` in mean, and the normal limit of finitely many coordinates.
* `stationary_radius`: the convergence in mean with the rate `D^{-1/2}`, in every large dimension.
* `conditions_hold`: the conditions on `h` and `K` can hold.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.FixedStepVariance

open Paper.RayTracer (trajectory noisy trajectoryDraws Stationary dim lintegral_image trajectory_cycle trajectory_law trajectory_meas noisy_meas unitPosition par_of root_pos
  positions_stationary ofUnit normalDraws)
open Sampler (Phase Sub act run moves DKD unif)
open CoordCycleChain (cycK cycN obsC)
open RadialChain (ends pull)
open RadiusChain (ray)
open RadiusSeries (EE PP3 xR)
open LyapunovStep (a1 a2)
open RadiusStep (FF)
open CoordProb (Small)

set_option linter.unusedSectionVars false

/-! ### The positions at the trajectory ends -/

section Positions

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The position at the end of a trajectory** of `K` steps of Algorithm 1 that starts at the position `x`. The trajectory begins with a full refresh. The old velocity has no
influence, and we take the velocity zero. -/
noncomputable def nextPosition (h σ : ℝ) (K : ℕ) (x : E) (ω : E × (ℕ → E × E)) : E := (trajectory true h 0 (noisy (fun y => -y) σ) K (x, 0) ω).1

theorem next_meas (h σ : ℝ) (K : ℕ) : Measurable fun q : E × (E × (ℕ → E × E)) => nextPosition h σ K q.1 q.2 := by
  have m := trajectory_meas true h 0 (noisy_meas (s := fun y : E => -y) measurable_neg σ) K
  have c : Measurable fun q : E × (E × (ℕ → E × E)) => ((q.1, (0 : E)), q.2) := by fun_prop
  exact (m.comp c).fst

/-- The position in the units of the archive, and back. -/
noncomputable def down (x : E) : E := (√(dim E))⁻¹ • x

noncomputable def up (x : E) : E := √(dim E) • x

theorem down_meas : Measurable (down : E → E) := measurable_const_smul _

theorem up_meas : Measurable (up : E → E) := measurable_const_smul _

theorem down_up (hD : 2 ≤ Module.finrank ℝ E) : down ∘ (up : E → E) = id := by
  funext x; simp only [Function.comp, down, up, smul_smul, inv_mul_cancel₀ (root_pos hD).ne', one_smul, id]

theorem up_down (hD : 2 ≤ Module.finrank ℝ E) : up ∘ (down : E → E) = id := by
  funext x; simp only [Function.comp, down, up, smul_smul, mul_inv_cancel₀ (root_pos hD).ne', one_smul, id]

/-- The chain of the positions is the chain of the archive in other units. -/
theorem law_scaled (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (σ : ℝ) (K : ℕ) (ν : Measure E) [IsProbabilityMeasure ν] :
    CoordPath.law (cycK h σ √(dim E) (dim E / (dim E - 1)) (1 : E →L[ℝ] E) fun _ : Unit => K) (cycN (Measure.dirac ()) E) (ν.map down) =
      ((ν.prod (trajectoryDraws E)).map fun q => nextPosition h σ K q.1 q.2).map down := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have mc := CoordRefreshLimit.measurable_cyc (h := h) (σ := σ) (d := √(dim E)) (κ := dim E / (dim E - 1)) (K := (1 : E →L[ℝ] E))
    (k := fun _ : Unit => K) measurable_const
  have mT := next_meas (E := E) h σ K
  have pr : IsProbabilityMeasure (trajectoryDraws E) := by unfold trajectoryDraws; infer_instance
  refine Measure.ext_of_lintegral _ fun G mG => ?_
  have mG' : Measurable fun y : E => G (down y) := mG.comp down_meas
  have m3 : Measurable fun X : E => ∫⁻ w, G (cycK h σ √(dim E) (dim E / (dim E - 1)) (1 : E →L[ℝ] E) (fun _ : Unit => K) (X, w))
      ∂cycN (Measure.dirac ()) E := (mG.comp mc).lintegral_prod_right'
  rw [lintegral_map mG down_meas, lintegral_image mT mG']
  refine (lintegral_image (μ := ν.map down) (N := cycN (Measure.dirac ()) E) mc mG).trans ?_
  rw [lintegral_map m3 down_meas]
  refine lintegral_congr fun x => ?_
  have m4 : Measurable fun w : Unit × (Dir E × (ℕ → E × E)) =>
      cycK h σ √(dim E) (dim E / (dim E - 1)) (1 : E →L[ℝ] E) (fun _ : Unit => K) (unitPosition (x, (0 : E)), w) :=
    (mc.comp ((measurable_const (a := unitPosition (x, (0 : E)))).prodMk measurable_id) :)
  have m5 : Measurable fun ω : E × (ℕ → E × E) => down (nextPosition h σ K x ω) :=
    down_meas.comp (mT.comp ((measurable_const (a := x)).prodMk measurable_id) :)
  calc ∫⁻ w, G (cycK h σ √(dim E) (dim E / (dim E - 1)) (1 : E →L[ℝ] E) (fun _ : Unit => K) (down x, w)) ∂cycN (Measure.dirac ()) E
      = ∫⁻ y, G y ∂(cycN (Measure.dirac ()) E).map fun w =>
          cycK h σ √(dim E) (dim E / (dim E - 1)) (1 : E →L[ℝ] E) (fun _ : Unit => K) (unitPosition (x, (0 : E)), w) := (lintegral_map mG m4).symm
    _ = ∫⁻ y, G y ∂(trajectoryDraws E).map fun ω => down (nextPosition h σ K x ω) :=
        congrArg (fun ρ : Measure E => ∫⁻ y, G y ∂ρ) (trajectory_cycle hD h0 σ K (x, (0 : E))).symm
    _ = ∫⁻ ω, G (down (nextPosition h σ K x ω)) ∂trajectoryDraws E := lintegral_map mG m5

theorem to_archive (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) {σ : ℝ} {K : ℕ} {ν : Measure E}
    (st : Stationary (nextPosition h σ K) (trajectoryDraws E) ν) :
    CoordPath.Stat (cycK h σ √(dim E) (dim E / (dim E - 1)) (1 : E →L[ℝ] E) fun _ : Unit => K) (cycN (Measure.dirac ()) E) (ν.map down) := by
  have := st.prob
  have a := law_scaled hD h0 σ K ν
  rw [st.step] at a
  exact a

theorem of_archive (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) {σ : ℝ} {K : ℕ} {ν : Measure E} [IsProbabilityMeasure ν]
    (st : CoordPath.Stat (cycK h σ √(dim E) (dim E / (dim E - 1)) (1 : E →L[ℝ] E) fun _ : Unit => K) (cycN (Measure.dirac ()) E) ν) :
    Stationary (nextPosition h σ K) (trajectoryDraws E) (ν.map up) := by
  have p : IsProbabilityMeasure (ν.map (up : E → E)) := (Measure.isProbabilityMeasure_map_iff up_meas.aemeasurable).mpr inferInstance
  have e : (ν.map (up : E → E)).map down = ν := by rw [Measure.map_map down_meas up_meas, down_up hD, Measure.map_id]
  have a := law_scaled hD h0 σ K (ν.map up)
  have st' : CoordPath.law (cycK h σ √(dim E) (dim E / (dim E - 1)) (1 : E →L[ℝ] E) fun _ : Unit => K) (cycN (Measure.dirac ()) E) ν = ν := st
  rw [e, st'] at a
  refine ⟨p, ?_⟩
  have b := congrArg (Measure.map (up : E → E)) a
  rw [Measure.map_map up_meas down_meas, up_down hD, Measure.map_id] at b
  exact b.symm

/-- **The states and the positions.** If `μ` is a stationary distribution of the states of Algorithm 1, the positions have a stationary distribution in the sense of this file. -/
theorem positions_of_states (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) {σ : ℝ} {K : ℕ} {μ : Measure (E × E)}
    (st : Stationary (trajectory true h 0 (noisy (fun y : E => -y) σ) K) (trajectoryDraws E) μ) :
    Stationary (nextPosition h σ K) (trajectoryDraws E) (μ.map Prod.fst) := by
  have := st.prob
  have mu : Measurable (unitPosition : E × E → E) := down_meas.comp measurable_fst
  have p : IsProbabilityMeasure (μ.map (unitPosition : E × E → E)) := (Measure.isProbabilityMeasure_map_iff mu.aemeasurable).mpr inferInstance
  have a := of_archive hD h0 (positions_stationary hD h0 σ K st)
  have e : up ∘ (unitPosition : E × E → E) = Prod.fst := by
    funext z; exact congrFun (up_down hD) z.1
  rwa [Measure.map_map up_meas mu, e] at a

/-! ### Exact scores -/

/-- If the score does not depend on the batch, neither does the trajectory. -/
theorem run_unit {B : Type*} {g : B → E → E} {g' : E → E} (e : ∀ b, g b = g') (l : List (Sub × B)) (z : Phase E) :
    run g l z = run (fun _ : Unit => g') (l.map fun m => (m.1, ())) z := by
  induction l generalizing z with
  | nil => rfl
  | cons m l ih =>
    have a : act g m z = act (fun _ : Unit => g') (m.1, ()) z := by
      obtain ⟨s, b⟩ := m
      cases s with
      | drift a => rfl
      | kick a => simp only [act, e b]
    rw [List.map_cons, run, run, ih, a]

theorem moves_unit {B : Type*} (T : List Sub) {K : ℕ} (ω : Fin K → B) : (moves T ω).map (fun m => (m.1, ())) = moves T fun _ : Fin K => () := by
  have e : List.ofFn (fun _ : Fin K => ()) = (List.ofFn ω).map fun _ => () := by rw [List.map_ofFn]
  rw [moves, moves, e, List.map_flatMap, List.flatMap_map]
  simp only [List.map_map, Function.comp_def]

/-- With exact scores the positions are the chain of `RadiusChain.ray`. -/
theorem exact_law (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (K : ℕ) (ν : Measure E) [IsProbabilityMeasure ν] :
    (ν.prod (trajectoryDraws E)).map (fun q => nextPosition h 0 K q.1 q.2) = ν.bind (ends (ray E (√(Module.finrank ℝ E) * h) K)) := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have mr : Measurable (ray E (√(Module.finrank ℝ E) * h) K) := RadiusChain.ray_measurable _ K
  have pr : IsProbabilityMeasure (trajectoryDraws E) := by unfold trajectoryDraws; infer_instance
  refine Measure.ext_of_lintegral _ fun G mG => ?_
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) mG.aemeasurable]
  refine (lintegral_image (next_meas h 0 K) mG).trans (lintegral_congr fun x => ?_)
  rw [RadiusExact.lint_ends mr mG]
  have t := trajectory_law hD h0 (noisy_meas (s := fun y : E => -y) measurable_neg 0) (stdGaussian E) x 0 K
  have g : ∀ b : E, (fun y : E => (dim E - 1)⁻¹ • noisy (fun y => -y) 0 b y) = pull (1 / ((Module.finrank ℝ E : ℝ) - 1)) := fun b => by
    funext y; rw [noisy, zero_smul, add_zero, smul_neg, pull, neg_smul, one_div]
  have e : ∀ p : Dir E × (Fin K → E), run (fun b y => (dim E - 1)⁻¹ • noisy (fun y : E => -y) 0 b y) (moves (DKD (h * √(dim E))) p.2) (x, p.1) =
      ray E (√(Module.finrank ℝ E) * h) K (x, p.1) := fun p => by
    rw [run_unit (g' := pull (1 / ((Module.finrank ℝ E : ℝ) - 1))) g, moves_unit, mul_comm h]; rfl
  simp only [e] at t
  have mω : Measurable fun ω : E × (ℕ → E × E) => trajectory true h 0 (noisy (fun y : E => -y) 0) K (x, 0) ω :=
    ((trajectory_meas true h 0 (noisy_meas (s := fun y : E => -y) measurable_neg 0) K).comp ((measurable_const (a := (x, (0 : E)))).prodMk measurable_id) :)
  have mx : Measurable fun u : Dir E => (x, u) := measurable_const.prodMk measurable_id
  have m1 : Measurable fun p : Dir E × (Fin K → E) => ofUnit (ray E (√(Module.finrank ℝ E) * h) K (x, p.1)) :=
    Paper.RayTracer.ofUnit_meas.comp (mr.comp (mx.comp measurable_fst))
  have mG1 : Measurable fun z : E × E => G z.1 := mG.comp measurable_fst
  have m2 : Measurable fun u : Dir E => G (ray E (√(Module.finrank ℝ E) * h) K (x, u)).1 := mG.comp (mr.comp mx).fst
  calc ∫⁻ ω, G (nextPosition h 0 K x ω) ∂trajectoryDraws E
      = ∫⁻ z, G z.1 ∂(trajectoryDraws E).map fun ω => trajectory true h 0 (noisy (fun y : E => -y) 0) K (x, 0) ω := (lintegral_map mG1 mω).symm
    _ = ∫⁻ z, G z.1 ∂((unif E).prod (Measure.pi fun _ : Fin K => stdGaussian E)).map fun p => ofUnit (ray E (√(Module.finrank ℝ E) * h) K (x, p.1)) :=
        congrArg (fun ρ : Measure (E × E) => ∫⁻ z, G z.1 ∂ρ) t
    _ = ∫⁻ p, G (ray E (√(Module.finrank ℝ E) * h) K (x, p.1)).1 ∂(unif E).prod (Measure.pi fun _ : Fin K => stdGaussian E) := lintegral_map mG1 m1
    _ = ∫⁻ u, G (ray E (√(Module.finrank ℝ E) * h) K (x, u)).1 ∂unif E := by
        rw [lintegral_prod (fun p : Dir E × (Fin K → E) => G (ray E (√(Module.finrank ℝ E) * h) K (x, p.1)).1) (m2.comp measurable_fst).aemeasurable]
        simp only [lintegral_const, measure_univ, mul_one]

theorem exact_iff (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (K : ℕ) (ν : Measure E) [IsProbabilityMeasure ν] :
    Stationary (nextPosition h 0 K) (trajectoryDraws E) ν ↔ (ends (ray E (√(Module.finrank ℝ E) * h) K)).Invariant ν := by
  constructor
  · intro st; exact (exact_law hD h0 K ν).symm.trans st.step
  · intro st; exact ⟨inferInstance, (exact_law hD h0 K ν).trans st⟩

end Positions

/-! ### One dimension -/

/-- Large dimensions have a large root. -/
theorem large_root (x : ℝ) : ∃ N : ℕ, ∀ D : ℕ, N ≤ D → x ≤ √(D : ℝ) := by
  refine ⟨⌈x ^ 2⌉₊, fun D hD => le_sqrt_of_sq_le ((Nat.le_ceil _).trans ?_)⟩
  exact_mod_cast hD

/-- **The squared radius in one dimension.** For `h ≤ h₀` the number `R` near one solves the equation of the theorem. In every large dimension there is a stationary distribution that
is invariant under rotations, and `|x|²/D` differs from `R` by at most `C D^{-1/2}` in mean under every stationary distribution. -/
theorem stationary_radius {a b σb : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b * √2 < π) :
    ∃ h₀, 0 < h₀ ∧ h₀ ≤ 1 / 8 ∧ ∀ (h σ : ℝ) (K : ℕ), 0 < h → h ≤ h₀ → 0 ≤ σ → σ ≤ σb → a ≤ K * h → K * h ≤ b →
      ∃ R, |R - 1| ≤ 1 / 4 ∧ EE (h ^ 2) (σ ^ 2 * h ^ 2) R = 0 ∧ ∃ C, 0 ≤ C ∧ ∃ D₀ : ℕ, 16 ≤ D₀ ∧
        ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
          D₀ ≤ Module.finrank ℝ E →
          (∃ ν : Measure E, Stationary (nextPosition h σ K) (trajectoryDraws E) ν ∧ ∀ g : E ≃ₗᵢ[ℝ] E, ν.map g = ν) ∧
          ∀ ν : Measure E, Stationary (nextPosition h σ K) (trajectoryDraws E) ν →
            ∫⁻ x, ENNReal.ofReal |‖x‖ ^ 2 / dim E - R| ∂ν ≤ ENNReal.ofReal (C * (1 / √(dim E))) := by
  obtain ⟨h1, h10, h11, H1⟩ := RadiusTemper.half ha hab hb (sq_nonneg σb)
  obtain ⟨h2, h20, h28, H2⟩ := RadiusHyp.concentration ha hab hb
  obtain ⟨h4, h40, D4, H4⟩ := RadiusMean.exists_stationary ha hab hb
  refine ⟨min (min h1 h2) (min h4 (a / 22)), by positivity, (min_le_left _ _).trans ((min_le_right _ _).trans h28),
    fun h σ K h0 hh s0 sb k0 k1 => ?_⟩
  have hh1 : h ≤ h1 := hh.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hh2 : h ≤ h2 := hh.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hh4 : h ≤ h4 := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh5 : h ≤ a / 22 := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
  rcases s0.eq_or_lt with rfl | σ0
  · -- exact scores
    obtain ⟨δ, ⟨d0, hd⟩, -⟩ := LimitOrbit.exists_unique_rapidity h0
    obtain ⟨Rc1, fixc⟩ := RadiusExact.Rc_fix h0 (by linarith) d0 hd
    obtain ⟨C, C0, D2, h480, HC⟩ := H2 1
    refine ⟨δ / sinh δ, Rc1, ?_, C, C0, max D2 D4, (by omega : 16 ≤ D2).trans (le_max_left _ _), fun E _ _ _ _ _ hD => ⟨?_, fun ν st => ?_⟩⟩
    · rw [zero_pow two_ne_zero, zero_mul]; exact RadiusExact.fix_EE h0 Rc1 fixc
    · have hD2 : 2 ≤ Module.finrank ℝ E := by have := (le_max_left _ _).trans hD; omega
      obtain ⟨μ, p, inv, rot⟩ := H4 E ((le_max_right _ _).trans hD) h K h0 hh4 k0 k1
      exact ⟨μ, (exact_iff hD2 h0 K μ).mpr inv, rot⟩
    · have hD2 : 2 ≤ Module.finrank ℝ E := by have := (le_max_left _ _).trans hD; omega
      have := st.prob
      have q := HC E ((le_max_left _ _).trans hD) h K h0 hh2 k0 k1 ν ((exact_iff hD2 h0 K ν).mp st) δ d0 hd
      simpa only [pow_one] using q
  · -- scores with errors
    have sv : σ ^ 2 ≤ σb ^ 2 := by gcongr
    have k22 : ∀ _ : Unit, 22 ≤ K := fun _ => by
      have h3 : (22 : ℝ) * h ≤ K * h := by linarith
      exact_mod_cast le_of_mul_le_mul_right h3 h0
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := Nat.exists_eq_succ_of_ne_zero (by have := k22 (); omega)
    obtain ⟨R, R1, fix, hf⟩ := H1 h σ (k + 1) h0 hh1 sv k0 k1
    obtain ⟨Cp, Cp0, D1, HR⟩ := CoordCycleChain.rate h0 σ0 (fun _ : Unit => k + 1) k22 hf 1 one_ne_zero
    obtain ⟨D3, HE⟩ := CoordCycleConc.exists_stationary h0 σ0 1
    obtain ⟨N, hN⟩ := large_root (max D1 D3)
    refine ⟨R, R1, ?_, Cp, Cp0, max 16 N, le_max_left _ _, fun E _ _ _ _ _ hD => ?_⟩
    · have b1 := abs_le.mp R1
      have m : (0 : ℝ) < R - 0 ^ 2 := by norm_num; linarith [b1.1]
      rw [RadiusStep.FF_eq h0 (sq_nonneg σ) (by simp; linarith [b1.1])] at fix
      exact (RadiusSeries.fixed_iff h0 (LyapunovStep.ZZ_pos h0 (by positivity) m).ne').mp (congrArg Prod.fst fix)
    have h16 : 16 ≤ Module.finrank ℝ E := (le_max_left _ _).trans hD
    have hD2 : 2 ≤ Module.finrank ℝ E := by omega
    have big := hN _ ((le_max_right _ _).trans hD)
    have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    have P : StepDrift.Par E h σ 0 √(dim E) (dim E / (dim E - 1)) 0 := by
      have p := par_of (E := E) h16 h0 σ0 (γr := 0) le_rfl (T := 0) (by ring)
      simpa using p
    refine ⟨?_, fun ν st => ?_⟩
    · obtain ⟨ν, p, st⟩ := HE E √(dim E) (dim E / (dim E - 1)) 1 P CoordNoise.nrm_one ((le_max_right _ _).trans big) Unit (fun _ => k + 1) (Measure.dirac ()) k22
      refine ⟨ν.map up, of_archive hD2 h0 st, fun g => ?_⟩
      have d1 : 1 < dim E := by exact_mod_cast (by omega : 1 < Module.finrank ℝ E)
      have τ0 : dim E / (dim E - 1) * h * (σ / √(dim E)) ≠ 0 := by
        have : 0 < dim E - 1 := by linarith
        have : 0 < dim E := by linarith
        positivity
      have r := Paper.RayTracer.RefreshUnique.rotation_invariant hD2 h0 τ0 k st g
      have mg : Measurable (g : E → E) := g.continuous.measurable
      have c : (g : E → E) ∘ (up : E → E) = up ∘ (g : E → E) := by funext x; simp only [Function.comp, up, map_smul]
      rw [Measure.map_map mg up_meas, c, ← Measure.map_map up_meas mg, r]
    · have := st.prob
      have p : IsProbabilityMeasure (ν.map (down : E → E)) := (Measure.isProbabilityMeasure_map_iff down_meas.aemeasurable).mpr inferInstance
      have q := HR E √(dim E) (dim E / (dim E - 1)) 1 P CoordNoise.nrm_one ((le_max_left _ _).trans big) (Measure.dirac ()) (ν.map down) p (to_archive hD2 h0 st)
      have e : ∀ X : E, dist (obsC X) (R, 0) = |‖X‖ ^ 2 - R| := fun X => by rw [Prod.dist_eq]; simp [obsC, Real.dist_eq]
      simp only [e, pow_one] at q
      have m : Measurable fun X : E => ENNReal.ofReal |‖X‖ ^ 2 - R| := by fun_prop
      rw [lintegral_map m down_meas] at q
      have n : ∀ x : E, ‖down x‖ ^ 2 = ‖x‖ ^ 2 / dim E := fun x => by
        rw [down, norm_smul, mul_pow, norm_inv, norm_of_nonneg (sqrt_nonneg _), inv_pow, sq_sqrt (Nat.cast_nonneg _)]; ring
      simpa only [n] using q

/-! ### The theorem -/

/-- **The equation for the variance** `R`: `a₁(δ²) R + (β/2) a₂(δ²) = cosh δ - (α/2) a₁(δ²)` with `δ² = α (R + α/4) + β`, `a₁(q) = sinh √q/√q` and `a₂(q) = (cosh √q - 1)/q`. -/
def Equation (α β R : ℝ) : Prop :=
  a1 (α * (R + α / 4) + β) * R + β / 2 * a2 (α * (R + α / 4) + β) = cosh √(α * (R + α / 4) + β) - α / 2 * a1 (α * (R + α / 4) + β)

theorem equation_iff (α β R : ℝ) : Equation α β R ↔ EE α β R = 0 := by
  unfold Equation EE xR
  constructor <;> intro h <;> linarith

/-- The series of the variance through the second order. -/
noncomputable def series (α β : ℝ) : ℝ := 1 - α / 6 + β / 12 + α ^ 2 / 180 + α * β / 240 - β ^ 2 / 720

theorem series_near {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) : |PP3 α β - series α β| ≤ (α + β) ^ 3 := by
  have e : PP3 α β - series α β = α ^ 3 / 3780 - β * α ^ 2 / 60480 - β ^ 2 * α / 4032 + β ^ 3 / 30240 := by unfold PP3 series; ring
  have a := pow_nonneg hα 3
  have b := mul_nonneg hβ (sq_nonneg α)
  have c := mul_nonneg (sq_nonneg β) hα
  have d := pow_nonneg hβ 3
  have f : (α + β) ^ 3 = α ^ 3 + 3 * (β * α ^ 2) + 3 * (β ^ 2 * α) + β ^ 3 := by ring
  rw [e, f, abs_le]
  constructor <;> linarith

/-- Convergence in mean gives convergence in probability. -/
theorem small_of_mean {E : ℕ → Type} [∀ i, MeasurableSpace (E i)] {ν : ∀ i, Measure (E i)} {f : ∀ i, E i → ℝ} (mf : ∀ i, Measurable (f i))
    (h : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |f i x| ∂ν i) atTop (𝓝 0)) : Small atTop ν f := by
  intro ε ε0
  have e0 := (ENNReal.ofReal_pos.mpr ε0).ne'
  have b : ∀ i, ν i {x | ε ≤ ‖f i x‖} ≤ (∫⁻ x, ENNReal.ofReal |f i x| ∂ν i) / ENNReal.ofReal ε := fun i =>
    (measure_mono fun x hx => ENNReal.ofReal_le_ofReal hx).trans
      (meas_ge_le_lintegral_div (f := fun x => ENNReal.ofReal |f i x|) (mf i).abs.ennreal_ofReal.aemeasurable e0 ENNReal.ofReal_ne_top)
  have t := ENNReal.Tendsto.div_const h (Or.inr e0)
  rw [ENNReal.zero_div] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => zero_le) b

/-- Convergence in mean and invariance under rotations give normal coordinates. -/
theorem normal_coordinates {R : ℝ} (R0 : 0 < R) {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] {ν : ∀ i, Measure (E i)}
    (pr : ∀ i, IsProbabilityMeasure (ν i))
    (dimE : Tendsto (fun i => Module.finrank ℝ (E i)) atTop atTop)
    (mean : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |‖x‖ ^ 2 / dim (E i) - R| ∂ν i) atTop (𝓝 0))
    (rot : ∀ (i : ℕ) (g : E i ≃ₗᵢ[ℝ] E i), (ν i).map g = ν i) {k : ℕ} {e : ∀ i, Fin k → E i} (he : ∀ i, Orthonormal ℝ (e i)) :
    Tendsto (fun i => tvDist ((ν i).map fun x => (WithLp.toLp 2 fun j => ⟪e i j, x⟫ : EuclideanSpace ℝ (Fin k)))
      ((stdGaussian (EuclideanSpace ℝ (Fin k))).map fun t => √R • t)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (dimE.eventually_ge_atTop 1)
  rw [← tendsto_add_atTop_iff_nat N]
  have nt : ∀ i, Nontrivial (E (i + N)) := fun i => Module.nontrivial_of_finrank_pos (R := ℝ) (hN _ (Nat.le_add_left N i))
  have c : RadiusLimit.Conc (fun i => ν (i + N)) R :=
    ⟨(tendsto_natCast_atTop_atTop.comp dimE).comp (tendsto_add_atTop_nat N), small_of_mean (fun i => by fun_prop)
        (mean.comp (tendsto_add_atTop_nat N))⟩
  exact RadiusMarginal.marginal c R0 (fun i => rot (i + N)) (f := fun i => e (i + N)) fun i => he (i + N)

/-- **Variance at a fixed step** (`thm:f-normal`). The target is `N(0, I)`, the scores have the errors `σ ζ` with `0 ≤ σ ≤ σb`, and trajectories of `K` steps with
`a ≤ K h ≤ b < π/√2` begin with a full refresh. -/
theorem variance_at_fixed_step {a b σb : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π / √2) :
    ∃ h₀, 0 < h₀ ∧ ∃ C, 0 ≤ C ∧ ∀ (h σ : ℝ) (K : ℕ), 0 < h → h ≤ h₀ → 0 ≤ σ → σ ≤ σb → a ≤ K * h → K * h ≤ b →
      -- (i) The equation has exactly one solution `R` within `1/4` of one, and it has the printed series.
      ∃ R, (|R - 1| ≤ 1 / 4 ∧ Equation (h ^ 2) (σ ^ 2 * h ^ 2) R) ∧
        (∀ R', |R' - 1| ≤ 1 / 4 → Equation (h ^ 2) (σ ^ 2 * h ^ 2) R' → R' = R) ∧
        |R - series (h ^ 2) (σ ^ 2 * h ^ 2)| ≤ C * (h ^ 2 + σ ^ 2 * h ^ 2) ^ 3 ∧
        -- (ii) In high dimensions the positions at the trajectory ends have a stationary distribution that is invariant under rotations.
        (∃ D₀ : ℕ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
          D₀ ≤ Module.finrank ℝ E → ∃ ν : Measure E, Stationary (nextPosition h σ K) (trajectoryDraws E) ν ∧ ∀ g : E ≃ₗᵢ[ℝ] E, ν.map g = ν) ∧
        ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
          [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (ν : ∀ i, Measure (E i)),
          Tendsto (fun i => Module.finrank ℝ (E i)) atTop atTop → (∀ i, Stationary (nextPosition h σ K) (trajectoryDraws (E i)) (ν i)) →
          -- As `D → ∞`, `|x|²/D` converges to `R` in mean, for every choice of stationary distributions `ν i`.
          Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |‖x‖ ^ 2 / dim (E i) - R| ∂ν i) atTop (𝓝 0) ∧
          -- If they are invariant under rotations, the joint distribution of `k` coordinates converges to `N(0, R I)` in total variation.
          ((∀ (i : ℕ) (g : E i ≃ₗᵢ[ℝ] E i), (ν i).map g = ν i) → ∀ (k : ℕ) (e : ∀ i, Fin k → E i), (∀ i, Orthonormal ℝ (e i)) →
            Tendsto (fun i => tvDist ((ν i).map fun x => (WithLp.toLp 2 fun j => ⟪e i j, x⟫ : EuclideanSpace ℝ (Fin k)))
              ((stdGaussian (EuclideanSpace ℝ (Fin k))).map fun t => √R • t)) atTop (𝓝 0)) := by
  have hb' : b * √2 < π := (lt_div_iff₀ (by positivity)).mp hb
  obtain ⟨h1, h10, h18, H⟩ := stationary_radius (σb := σb) ha hab hb'
  obtain ⟨r₀, r0, r1, C, C0, S⟩ := RadiusSeries.radius
  have w : 0 < 1 + σb ^ 2 := by positivity
  refine ⟨min h1 (r₀ / (1 + σb ^ 2)), by positivity, C + 1, by positivity, fun h σ K h0 hh s0 sb k0 k1 => ?_⟩
  have hh1 : h ≤ h1 := hh.trans (min_le_left _ _)
  have hh2 : h * (1 + σb ^ 2) ≤ r₀ := (le_div_iff₀ w).mp (hh.trans (min_le_right _ _))
  have h1' : h ≤ 1 := by linarith
  have t0 : 0 < h ^ 2 := by positivity
  have q0 : 0 ≤ σ ^ 2 * h ^ 2 := by positivity
  have sv : σ ^ 2 ≤ σb ^ 2 := by gcongr
  have small : h ^ 2 + σ ^ 2 * h ^ 2 ≤ r₀ := by
    calc h ^ 2 + σ ^ 2 * h ^ 2 = h * h * (1 + σ ^ 2) := by ring
      _ ≤ 1 * h * (1 + σb ^ 2) := by gcongr
      _ = h * (1 + σb ^ 2) := by ring
      _ ≤ r₀ := hh2
  obtain ⟨R', k1', k2', k3', k4'⟩ := S (h ^ 2) (σ ^ 2 * h ^ 2) t0 q0 small
  obtain ⟨R, R1, eq, C₁, C₁0, D₀, D16, HD⟩ := H h σ K h0 hh1 s0 sb k0 k1
  obtain rfl := k4' R R1 eq
  refine ⟨R, ⟨R1, (equation_iff _ _ _).mpr eq⟩, fun Q hQ eQ => k4' Q hQ ((equation_iff _ _ _).mp eQ), ?_, ⟨D₀, fun E _ _ _ _ _ hD => (HD E hD).1⟩, ?_⟩
  · -- the series
    obtain ⟨x, hx⟩ : ∃ x, x = h ^ 2 + σ ^ 2 * h ^ 2 := ⟨_, rfl⟩
    have x0 : 0 ≤ x := by rw [hx]; positivity
    have x1 : x ≤ 1 := by rw [hx]; linarith
    have n := series_near t0.le q0
    rw [← hx] at k3' n ⊢
    calc |R - series (h ^ 2) (σ ^ 2 * h ^ 2)|
        ≤ |R - PP3 (h ^ 2) (σ ^ 2 * h ^ 2)| + |PP3 (h ^ 2) (σ ^ 2 * h ^ 2) - series (h ^ 2) (σ ^ 2 * h ^ 2)| := abs_sub_le _ _ _
      _ ≤ C * x ^ 4 + x ^ 3 := add_le_add k3' n
      _ ≤ C * x ^ 3 + x ^ 3 := by
          have := pow_le_pow_of_le_one x0 x1 (by norm_num : 3 ≤ 4)
          gcongr
      _ = (C + 1) * x ^ 3 := by ring
  intro E _ _ _ _ _ ν dimE st
  have dl : Tendsto (fun i => √(dim (E i))) atTop atTop := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp dimE)
  have mean : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |‖x‖ ^ 2 / dim (E i) - R| ∂ν i) atTop (𝓝 0) := by
    have t : Tendsto (fun i => ENNReal.ofReal (C₁ * (1 / √(dim (E i))))) atTop (𝓝 0) := by
      have t1 := (dl.const_div_atTop 1).const_mul C₁
      rw [mul_zero] at t1
      simpa using ENNReal.tendsto_ofReal t1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t (.of_forall fun _ => zero_le) ?_
    filter_upwards [dimE.eventually_ge_atTop D₀] with i hi
    exact (HD (E i) hi).2 (ν i) (st i)
  have R0 : 0 < R := by linarith [(abs_le.mp R1).1]
  exact ⟨mean, fun rot k e he => normal_coordinates R0 (fun i => (st i).prob) dimE mean rot he⟩

/-- **The conditions can hold**: for every `h₀ > 0` there are a step `h ≤ h₀` and a number of steps `K` with `a ≤ K h ≤ b`. -/
theorem conditions_hold {a b h₀ : ℝ} (ha : 0 < a) (hab : a ≤ b) (h0 : 0 < h₀) : ∃ (h : ℝ) (K : ℕ), 0 < h ∧ h ≤ h₀ ∧ a ≤ K * h ∧ K * h ≤ b := by
  have k0 : 0 < ⌈a / h₀⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have k1 : (0 : ℝ) < (⌈a / h₀⌉₊ : ℝ) := by exact_mod_cast k0
  have e : (⌈a / h₀⌉₊ : ℝ) * (a / ⌈a / h₀⌉₊) = a := by field_simp
  refine ⟨a / ⌈a / h₀⌉₊, ⌈a / h₀⌉₊, by positivity, ?_, e.ge, e.trans_le hab⟩
  rw [div_le_iff₀ k1, mul_comm, ← div_le_iff₀ h0]
  exact Nat.le_ceil _

end RTS.FixedStepVariance
