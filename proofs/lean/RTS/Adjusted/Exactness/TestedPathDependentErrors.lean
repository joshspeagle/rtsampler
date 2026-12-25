import RTS.Paper.RayTracer.Test
import RTS.Adjusted.Exactness.ReversalOfSteps
import RTS.Adjusted.Exactness.MeanOverDependentInputs
import RTS.Basics.LinearChains.StationaryChainLimits

/-!
# Trajectories with refreshes inside, one test and dependent errors (paper on constant-speed samplers, online appendix, `prop:f-warm`(i))

A trajectory consists of steps and of full or partial refreshes in an order that reads the same in both directions, with one test at the
end. The random inputs of the steps do not depend on the state and have the same distribution in the reversed order of the steps. They may
depend on each other. Then the joint distribution `ρ` of a position from `π` and an independent uniform direction is invariant.

The proof fixes the inputs of all steps first. The operator of one step with a fixed input and the operator of a refresh are equal to their
adjoints up to the reversal of the velocity. So the adjoint of a list of operations belongs to the reversed list, in which the inputs stand
in the reversed order. This list has the operations of the first one, and the mean over the inputs does the rest.

* `Operation`, `ride`, `testedRide`: the algorithm in the units of the paper.
* `pieces`, `pieces_reverse`: the operations as kernels, and the reversed list.
* `partial_law`: the partial refresh with a normal vector is the refresh of the archive.
* `invariant_with_refreshes`: the statement of the paper.
* `shared_error`: an example in which two steps share one error.
-/

open MeasureTheory Measure ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RTS.DependentErrors

open TestedPath DependentInputs
open CoordPath (seqL cons measurable_cons cons_law)

/-! ### The algorithm in the units of the paper -/

section Algorithm

open Paper.RayTracer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*}

/-- The operations in a trajectory: a step, a full refresh, or a partial refresh with the friction `γr`. -/
inductive Operation
  | step
  | full
  | part (γr : ℝ)

/-- The number of steps in a list of operations. -/
def steps : List Operation → ℕ
  | [] => 0
  | .step :: l => steps l + 1
  | .full :: l => steps l
  | .part _ :: l => steps l

/-- **A trajectory with refreshes inside.** The operations of the list change the state `y.1` one after the other, and `y.2` is the sum of the
energy errors of the steps. The steps use the random inputs `b 0, b 1, …`, and the refreshes use the normal vectors `ζ 0, ζ 1, …`. -/
noncomputable def ride (L : E → ℝ) (h : ℝ) (s : B → E → E) : List Operation → State E × ℝ → (ℕ → B) → (ℕ → E) → State E × ℝ
  | [], y, _, _ => y
  | .step :: l, y, b, ζ => ride L h s l (step h (s (b 0)) y.1, y.2 + energyError L h s 1 y.1 b) (fun k => b (k + 1)) ζ
  | .full :: l, y, b, ζ => ride L h s l (fullRefresh y.1 (ζ 0), y.2) b fun j => ζ (j + 1)
  | .part γr :: l, y, b, ζ => ride L h s l (refresh γr h y.1 (ζ 0), y.2) b fun j => ζ (j + 1)

/-- **One test at the end.** The sampler accepts the end of the trajectory with the probability `min{1, e^{-W}}`, where `W` is the sum of the
energy errors of the steps. After a rejection it returns to the start and reverses the velocity. The random numbers are `ω = ((b, ζ), U)`. -/
noncomputable def testedRide (L : E → ℝ) (h : ℝ) (s : B → E → E) (l : List Operation) (z : State E)
    (ω : ((ℕ → B) × (ℕ → E)) × unitInterval) : State E :=
  if (ω.2 : ℝ) ≤ min 1 (exp (-(ride L h s l (z, 0) ω.1.1 ω.1.2).2)) then (ride L h s l (z, 0) ω.1.1 ω.1.2).1 else (z.1, -z.2)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace B]

theorem ride_meas {L : E → ℝ} (mL : Measurable L) (h : ℝ) {s : B → E → E} (hs : Measurable fun p : B × E => s p.1 p.2) (l : List Operation) :
    Measurable fun q : (State E × ℝ) × ((ℕ → B) × (ℕ → E)) => ride L h s l q.1 q.2.1 q.2.2 := by
  induction l with
  | nil => exact measurable_fst
  | cons o l ih =>
    have z0 : Measurable fun q : (State E × ℝ) × ((ℕ → B) × (ℕ → E)) => (q.1.1, q.2.2 0) := by fun_prop
    have w0 : Measurable fun q : (State E × ℝ) × ((ℕ → B) × (ℕ → E)) => q.1.2 := by fun_prop
    have t0 : Measurable fun q : (State E × ℝ) × ((ℕ → B) × (ℕ → E)) => (q.2.1, fun j => q.2.2 (j + 1)) := by fun_prop
    cases o with
    | step =>
      have m1 : Measurable fun q : (State E × ℝ) × ((ℕ → B) × (ℕ → E)) => (q.1.1, q.2.1 0) := by fun_prop
      have m2 : Measurable fun q : (State E × ℝ) × ((ℕ → B) × (ℕ → E)) => (q.1.1, q.2.1) := by fun_prop
      have m3 : Measurable fun q : (State E × ℝ) × ((ℕ → B) × (ℕ → E)) => (fun k => q.2.1 (k + 1), q.2.2) := by fun_prop
      exact ih.comp ((((step_meas h hs).comp m1).prodMk (w0.add ((energyError_meas mL h hs 1).comp m2))).prodMk m3)
    | full => exact ih.comp (((fullRefresh_meas.comp z0).prodMk w0).prodMk t0)
    | part γr => exact ih.comp ((((refresh_meas γr h).comp z0).prodMk w0).prodMk t0)

theorem testedRide_meas {L : E → ℝ} (mL : Measurable L) (h : ℝ) {s : B → E → E} (hs : Measurable fun p : B × E => s p.1 p.2)
    (l : List Operation) : Measurable fun q : State E × (((ℕ → B) × (ℕ → E)) × unitInterval) => testedRide L h s l q.1 q.2 := by
  have m : Measurable fun q : State E × (((ℕ → B) × (ℕ → E)) × unitInterval) => ride L h s l (q.1, 0) q.2.1.1 q.2.1.2 :=
    (ride_meas mL h hs l).comp (by fun_prop : Measurable fun q : State E × (((ℕ → B) × (ℕ → E)) × unitInterval) => ((q.1, (0 : ℝ)), q.2.1))
  have mU : Measurable fun q : State E × (((ℕ → B) × (ℕ → E)) × unitInterval) => (q.2.2 : ℝ) := by fun_prop
  unfold testedRide
  exact Measurable.ite (measurableSet_le mU (measurable_const.min m.snd.neg.exp)) m.fst (by fun_prop)

end Algorithm

/-! ### The refreshes and the step as kernels -/

section Kernels

open Sampler Refreshes ExactChain Paper.RayTracer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {B : Type*} [MeasurableSpace B] {L : E → ℝ} {g : B → E → E}

/-- One step with the input `b`: the state moves, and the energy error of the step is added to the second component. -/
noncomputable def stepK (L : E → ℝ) (g : B → E → E) (a : ℝ) (b : B) : Kernel (Phase E × ℝ) (Phase E × ℝ) :=
  batchK (dirac fun _ : Fin 1 => b) (fun ω => Sampler.run g (moves (DKD a) ω)) fun ω => energy L g (moves (DKD a) ω)

theorem paired_one [IsProbabilityMeasure (rho L)] (hg : Measurable fun p : E × B => g p.2 p.1) (hL : Measurable L) (a : ℝ) (b : B) :
    Paired (rho L) (dirac fun _ : Fin 1 => b) (fun ω => Sampler.run g (moves (DKD a) ω)) Sampler.flip (fun ω => ω ∘ Fin.rev)
      fun ω => energy L g (moves (DKD a) ω) := by
  have r : (fun ω : Fin 1 → B => ω ∘ Fin.rev) = id := by funext ω i; simp [Subsingleton.elim (Fin.rev i) i]
  exact paired hg hL (T := DKD a) (by simp [DKD]) (by rw [r]; exact MeasurePreserving.id _)

theorem moves_one (a : ℝ) (b : B) : moves (DKD a) (fun _ : Fin 1 => b) = (DKD a).map fun m => (m, b) := by
  rw [moves, List.ofFn_succ, List.ofFn_zero]; simp

theorem lintegral_stepK [IsProbabilityMeasure (rho L)] (hg : Measurable fun p : E × B => g p.2 p.1) (hL : Measurable L) (a : ℝ) (b : B)
    {G : Phase E × ℝ → ℝ≥0∞} (hG : Measurable G) (y : Phase E × ℝ) : ∫⁻ y', G y' ∂stepK L g a b y =
      G (Sampler.run g ((DKD a).map fun m => (m, b)) y.1, y.2 + energy L g ((DKD a).map fun m => (m, b)) y.1) := by
  have h := paired_one hg hL a b
  have m : Measurable fun ω : Fin 1 → B => G (Sampler.run g (moves (DKD a) ω) y.1, y.2 + energy L g (moves (DKD a) ω) y.1) :=
    hG.comp ((h.measΨ.comp (measurable_prodMk_left (x := y.1))).prodMk ((h.measW.comp (measurable_prodMk_left (x := y.1))).const_add _))
  rw [stepK, lintegral_batchK h.measΨ h.measW hG, lintegral_dirac' _ m, moves_one]

variable [Nontrivial E]

theorem nrm_eq (u : Dir E) (v : E) : NoisyStep.nrm u v = ProductStart.dir u v := by
  by_cases h : v = 0 <;> simp [NoisyStep.nrm, ProductStart.dir, h]

/-- **The partial refresh with a normal vector** is the partial refresh of the archive: the direction of `u + ν ξ` for a standard normal
vector `ξ` has the distribution `partialO E ν u`. -/
theorem partial_law {ν : ℝ} (hν : ν ≠ 0) (u : Dir E) :
    (stdGaussian E).map (fun ξ : E => ProductStart.dir u ((u : E) + ν • ξ)) = partialO E ν u := by
  have mv : Measurable fun ξ : E => (u : E) + ν • ξ := by fun_prop
  have md : Measurable fun ξ : E => ProductStart.dir u ((u : E) + ν • ξ) := (ProductStart.dir_meas u).comp mv
  have mu : Measurable fun y : E => gd E ν u y := (measurable_gd ν).comp measurable_prodMk_left
  let c : ℝ≥0∞ := ENNReal.ofReal ((2 * π) ^ (-(Module.finrank ℝ E / 2 : ℝ))) * ENNReal.ofReal |(ν ^ Module.finrank ℝ E)⁻¹|
  -- Both sides are a constant times the same integral.
  have key : ∀ f : Dir E → ℝ≥0∞, Measurable f →
      ∫⁻ ξ, f (ProductStart.dir u ((u : E) + ν • ξ)) ∂stdGaussian E = c * ∫⁻ y : E, gd E ν u y * f (toDir y) := fun f hf => by
    have mF : Measurable fun y : E => gd E ν u y * f (ProductStart.dir u y) := mu.mul (hf.comp (ProductStart.dir_meas u))
    have mL : Measurable fun x : E => ENNReal.ofReal (exp (-GaussianStart.L0 x)) := (GaussianStart.measurable_L0.neg.exp).ennreal_ofReal
    have dens : ∀ ξ : E, ENNReal.ofReal (exp (-GaussianStart.L0 ξ)) =
        ENNReal.ofReal ((2 * π) ^ (-(Module.finrank ℝ E / 2 : ℝ))) * gd E ν u ((u : E) + ν • ξ) := fun ξ => by
      rw [GaussianStart.exp_L0, ENNReal.ofReal_mul (by positivity), gd, add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      congr 3
      field_simp
    have sc : ∫⁻ ξ : E, gd E ν u ((u : E) + ν • ξ) * f (ProductStart.dir u ((u : E) + ν • ξ)) =
        ENNReal.ofReal |(ν ^ Module.finrank ℝ E)⁻¹| * ∫⁻ y : E, gd E ν u y * f (ProductStart.dir u y) := by
      have mT : Measurable fun x : E => gd E ν u ((u : E) + x) * f (ProductStart.dir u ((u : E) + x)) := mF.comp (measurable_const_add (u : E))
      have h := Measure.map_addHaar_smul (volume : Measure E) hν
      calc ∫⁻ ξ : E, gd E ν u ((u : E) + ν • ξ) * f (ProductStart.dir u ((u : E) + ν • ξ))
          = ∫⁻ x, gd E ν u ((u : E) + x) * f (ProductStart.dir u ((u : E) + x)) ∂(volume : Measure E).map (fun x => ν • x) :=
            (lintegral_map mT (measurable_const_smul ν)).symm
        _ = ENNReal.ofReal |(ν ^ Module.finrank ℝ E)⁻¹| * ∫⁻ x : E, gd E ν u ((u : E) + x) * f (ProductStart.dir u ((u : E) + x)) := by
            rw [h, lintegral_smul_measure, smul_eq_mul]
        _ = _ := by rw [lintegral_add_left_eq_self (fun y : E => gd E ν u y * f (ProductStart.dir u y)) (u : E)]
    have same : ∫⁻ y : E, gd E ν u y * f (ProductStart.dir u y) = ∫⁻ y : E, gd E ν u y * f (toDir y) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_ne_zero (E := E)] with y hy
      have n0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have e : y = ‖y‖ • (ProductStart.dir u y : E) := by rw [ProductStart.dir_of u hy, smul_smul, mul_inv_cancel₀ n0.ne', one_smul]
      have t : toDir y = ProductStart.dir u y := by conv_lhs => rw [e]
                                                    exact toDir_smul _ n0
      rw [t]
    rw [← GaussianStart.withDensity_L0]
    refine (lintegral_withDensity_eq_lintegral_mul volume mL (hf.comp md)).trans ?_
    simp only [Pi.mul_apply, Function.comp_apply, dens, mul_assoc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, sc, same, mul_assoc]
  -- The constant follows from `f = 1`.
  have one : c = gc E ν := by
    have h1 := key (fun _ => 1) measurable_const
    simp only [lintegral_const, measure_univ, mul_one] at h1
    rw [ENNReal.eq_inv_of_mul_eq_one_left h1.symm, ENNReal.eq_inv_of_mul_eq_one_left (gc_mul hν u)]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf md, key f hf, one, lintegral_partialO ν hf]

/-- The mean over the normal vector of a refresh is the kernel of the refresh. -/
theorem refresh_mean {O : Kernel (Dir E) (Dir E)} [IsMarkovKernel O] {r : Dir E → E → Dir E} (mr : ∀ u, Measurable (r u))
    (hO : ∀ u, (stdGaussian E).map (r u) = O u) {F : Phase E × ℝ → ℝ≥0∞} (hF : Measurable F) (y : Phase E × ℝ) :
    ∫⁻ ξ, F ((y.1.1, r y.1.2 ξ), y.2) ∂stdGaussian E = ∫⁻ y', F y' ∂refreshK (lift O) y := by
  have : IsMarkovKernel (lift O) := by unfold lift; infer_instance
  have m1 : Measurable fun z : Phase E => F (z, y.2) := hF.comp measurable_prodMk_right
  have m2 : Measurable fun v : Dir E => F ((y.1.1, v), y.2) := m1.comp measurable_prodMk_left
  rw [lintegral_refreshK (lift O) hF y, lintegral_lift O m1 y.1, ← hO, lintegral_map m2 (mr _)]

/-- **The operations of a list as kernels.** Step `k` has the input `b k`. -/
noncomputable def pieces (L : E → ℝ) (g : B → E → E) (h : ℝ) : List Operation → (ℕ → B) → List (Kernel (Phase E × ℝ) (Phase E × ℝ))
  | [], _ => []
  | .step :: l, b => stepK L g (h * √(dim E)) (b 0) :: pieces L g h l fun k => b (k + 1)
  | .full :: l, b => refreshK (lift (Kernel.const (Dir E) (unif E))) :: pieces L g h l b
  | .part γr :: l, b => refreshK (lift (partialO E √(2 * γr * h / dim E))) :: pieces L g h l b

variable {h : ℝ}

theorem pieces_append (l l' : List Operation) (b : ℕ → B) :
    pieces L g h (l ++ l') b = pieces L g h l b ++ pieces L g h l' fun k => b (steps l + k) := by
  induction l generalizing b with
  | nil => simp [pieces, steps]
  | cons o l ih =>
    cases o with
    | step =>
      have e : (fun k => b (steps l + k + 1)) = fun k => b (steps l + 1 + k) := funext fun k => by rw [Nat.add_right_comm]
      simp only [List.cons_append, pieces, ih, steps, e]
    | full => simp only [List.cons_append, pieces, ih, steps]
    | part γr => simp only [List.cons_append, pieces, ih, steps]

/-- The kernels depend only on the inputs of the steps in the list. -/
theorem pieces_congr (l : List Operation) {b b' : ℕ → B} (e : ∀ k < steps l, b k = b' k) : pieces L g h l b = pieces L g h l b' := by
  induction l generalizing b b' with
  | nil => rfl
  | cons o l ih =>
    cases o with
    | step => simp only [pieces]; rw [e 0 (by simp [steps]), ih fun k hk => e (k + 1) (by simp only [steps]; omega)]
    | full => simp only [pieces]; rw [ih e]
    | part γr => simp only [pieces]; rw [ih e]

theorem steps_append (l l' : List Operation) : steps (l ++ l') = steps l + steps l' := by
  induction l with
  | nil => simp [steps]
  | cons o l ih => cases o <;> simp only [List.cons_append, steps, ih]; omega

theorem steps_reverse (l : List Operation) : steps l.reverse = steps l := by
  induction l with
  | nil => rfl
  | cons o l ih => cases o <;> simp [List.reverse_cons, steps_append, steps, ih]

/-- **The reversed list** has the operations in the reversed order, and the inputs of its steps stand in the reversed order. -/
theorem pieces_reverse (l : List Operation) (b : ℕ → B) : (pieces L g h l b).reverse = pieces L g h l.reverse (turned (steps l) b) := by
  induction l generalizing b with
  | nil => rfl
  | cons o l ih =>
    cases o with
    | step =>
      have e1 : pieces L g h l.reverse (turned (steps l) fun k => b (k + 1)) = pieces L g h l.reverse (turned (steps l + 1) b) :=
        pieces_congr _ fun k hk => by
          rw [steps_reverse] at hk
          have h1 : turned (steps l) (fun k => b (k + 1)) k = b (steps l - 1 - k + 1) := ite_eq_left hk
          have h2 : turned (steps l + 1) b k = b (steps l + 1 - 1 - k) := ite_eq_left (by omega)
          rw [h1, h2]; congr 1; omega
      have e2 : turned (steps l + 1) b (steps l + 0) = b 0 := by
        rw [turned, ite_eq_left (by omega)]; congr 1; omega
      simp only [pieces, List.reverse_cons, pieces_append, ih, steps_reverse, steps, e1, e2]
    | full => simp only [pieces, List.reverse_cons, pieces_append, ih, steps]
    | part γr => simp only [pieces, List.reverse_cons, pieces_append, ih, steps]

theorem root_ne (hD : 2 ≤ Module.finrank ℝ E) (h0 : 0 < h) {γr : ℝ} (hγ : 0 < γr) : √(2 * γr * h / dim E) ≠ 0 :=
  (sqrt_pos.mpr (div_pos (by positivity) (dim_pos hD))).ne'

/-- Every operation is equal to its adjoint up to the reversal of the velocity. -/
theorem pieces_segment [IsProbabilityMeasure (rho L)] (hD : 2 ≤ Module.finrank ℝ E) (h0 : 0 < h)
    (hg : Measurable fun p : E × B => g p.2 p.1) (hL : Measurable L) (l : List Operation) (hl : ∀ γr, Operation.part γr ∈ l → 0 < γr)
    (b : ℕ → B) : ∀ κ ∈ pieces L g h l b, Segment (rho L) Sampler.flip κ := by
  induction l generalizing b with
  | nil => intro κ hκ; simp [pieces] at hκ
  | cons o l ih =>
    have ih' := fun b => ih (fun γr m => hl γr (List.mem_cons_of_mem _ m)) b
    intro κ hκ
    cases o with
    | step =>
      rcases List.mem_cons.mp hκ with rfl | m
      · exact segment_step (paired_one hg hL _ _)
      · exact ih' _ κ m
    | full =>
      rcases List.mem_cons.mp hκ with rfl | m
      · exact segment_lift full_isRefresh
      · exact ih' _ κ m
    | part γr =>
      have n := root_ne hD h0 (hl γr List.mem_cons_self)
      have := isMarkov_partialO (E := E) n
      rcases List.mem_cons.mp hκ with rfl | m
      · exact segment_lift (partial_isRefresh n)
      · exact ih' _ κ m

theorem run_refresh_meas {A : Type*} [MeasurableSpace A] {O : Kernel (Dir E) (Dir E)} [IsMarkovKernel O] {F : A → Phase E × ℝ → ℝ≥0∞}
    (hF : Measurable fun p : A × (Phase E × ℝ) => F p.1 p.2) :
    Measurable fun p : A × (Phase E × ℝ) => ∫⁻ y', F p.1 y' ∂refreshK (lift O) p.2 := by
  have : IsMarkovKernel (lift O) := by unfold lift; infer_instance
  have : IsMarkovKernel (refreshK (lift O)) := by unfold refreshK; infer_instance
  have ms : Measurable (Prod.snd : A × (Phase E × ℝ) → Phase E × ℝ) := measurable_snd
  have : IsMarkovKernel ((refreshK (lift O)).comap _ ms) := Kernel.IsMarkovKernel.comap _ ms
  exact Measurable.lintegral_kernel_prod_right' (κ := (refreshK (lift O)).comap _ ms)
    (f := fun q : (A × (Phase E × ℝ)) × (Phase E × ℝ) => F q.1.1 q.2)
    (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

/-- The mean over the refreshes is a measurable function of the inputs and of the state. -/
theorem run_pieces_meas [IsProbabilityMeasure (rho L)] (hD : 2 ≤ Module.finrank ℝ E) (h0 : 0 < h)
    (hg : Measurable fun p : E × B => g p.2 p.1) (hL : Measurable L) {A : Type*} [MeasurableSpace A] (l : List Operation)
    (hl : ∀ γr, Operation.part γr ∈ l → 0 < γr) {c : A → ℕ → B} (hc : ∀ k, Measurable fun a => c a k) {G : Phase E × ℝ → ℝ≥0∞}
    (hG : Measurable G) : Measurable fun p : A × (Phase E × ℝ) => RTS.run (pieces L g h l (c p.1)) G p.2 := by
  induction l generalizing c with
  | nil => exact hG.comp measurable_snd
  | cons o l ih =>
    have ih' := fun {c : A → ℕ → B} (hc : ∀ k, Measurable fun a => c a k) => ih (fun γr m => hl γr (List.mem_cons_of_mem _ m)) hc
    cases o with
    | step =>
      have i := ih' (c := fun a k => c a (k + 1)) fun k => hc (k + 1)
      obtain ⟨a1, a2⟩ := measurable_moves hg (DKD (h * √(dim E))) 1
      have m0 : Measurable fun p : A × (Phase E × ℝ) => (p.2.1, fun _ : Fin 1 => c p.1 0) :=
        (measurable_fst.comp measurable_snd).prodMk (measurable_pi_iff.mpr fun _ => (hc 0).comp measurable_fst)
      have a3 : Measurable fun p : Phase E × (Fin 1 → B) => energy L g (moves (DKD (h * √(dim E))) p.2) p.1 :=
        ((hL.comp (measurable_fst.comp a1)).sub (hL.comp (measurable_fst.comp measurable_fst))).add (a2.const_mul _)
      have e : (fun p : A × (Phase E × ℝ) => RTS.run (pieces L g h (.step :: l) (c p.1)) G p.2) = fun p : A × (Phase E × ℝ) =>
          RTS.run (pieces L g h l fun k => c p.1 (k + 1)) G (Sampler.run g (moves (DKD (h * √(dim E))) fun _ : Fin 1 => c p.1 0) p.2.1,
            p.2.2 + energy L g (moves (DKD (h * √(dim E))) fun _ : Fin 1 => c p.1 0) p.2.1) := by
        funext p
        rw [moves_one]
        exact lintegral_stepK hg hL _ _ (measurable_run _ hG) p.2
      rw [e]
      exact i.comp (measurable_fst.prodMk ((a1.comp m0).prodMk ((measurable_snd.comp measurable_snd).add (a3.comp m0))))
    | full => exact run_refresh_meas (F := fun a => RTS.run (pieces L g h l (c a)) G) (ih' hc)
    | part γr =>
      have := isMarkov_partialO (E := E) (root_ne hD h0 (hl γr List.mem_cons_self))
      exact run_refresh_meas (F := fun a => RTS.run (pieces L g h l (c a)) G) (ih' hc)

/-- **The reversed order of the inputs.** The accepted shares of a list that reads the same in both directions and of its reversed list have
the same mean. -/
theorem back_reversed [IsProbabilityMeasure (rho L)] (hD : 2 ≤ Module.finrank ℝ E) (h0 : 0 < h)
    (hg : Measurable fun p : E × B => g p.2 p.1) (hL : Measurable L) {l : List Operation} (palindrome : l.reverse = l)
    (hl : ∀ γr, Operation.part γr ∈ l → 0 < γr) {Ξ : Measure (ℕ → B)} [IsProbabilityMeasure Ξ]
    (hΞ : Ξ.map (fun b (k : Fin (steps l)) => b (Fin.rev k)) = Ξ.map fun b (k : Fin (steps l)) => b k) {F : Phase E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ b, back (rho L) Sampler.flip F (pieces L g h l b).reverse ∂Ξ = ∫⁻ b, back (rho L) Sampler.flip F (pieces L g h l b) ∂Ξ := by
  have e : ∀ b, (pieces L g h l b).reverse = pieces L g h l (turned (steps l) b) := fun b => by rw [pieces_reverse, palindrome]
  have m : Measurable fun b => back (rho L) Sampler.flip F (pieces L g h l b) :=
    share_meas (run_pieces_meas hD h0 hg hL l hl (fun k => measurable_pi_apply k) measurable_neg01) (flip_rho (L := L)).measurable hF
  have d : ∀ b b' : ℕ → B, (∀ k < steps l, b k = b' k) → back (rho L) Sampler.flip F (pieces L g h l b) =
      back (rho L) Sampler.flip F (pieces L g h l b') := fun b b' h' => by rw [pieces_congr l h']
  simp only [e]
  exact reversed_inputs hΞ m d

end Kernels

/-! ### The theorem -/

section Theorem

open Sampler Refreshes ExactChain Paper.RayTracer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {B : Type*} [MeasurableSpace B]

/-- The first vector of a sequence of independent normal vectors, and the rest. -/
theorem split_first {H : (ℕ → E) → ℝ≥0∞} (mH : Measurable H) :
    ∫⁻ ζ, H ζ ∂seqL (stdGaussian E) = ∫⁻ ξ, ∫⁻ ζ, H (cons (ξ, ζ)) ∂seqL (stdGaussian E) ∂stdGaussian E := by
  conv_lhs => rw [← cons_law (N := stdGaussian E), lintegral_map mH measurable_cons]
  exact lintegral_prod _ (mH.comp measurable_cons).aemeasurable

/-- The field of the archive that belongs to the estimate `s` of the score. -/
noncomputable def field (s : B → E → E) (b : B) (y : E) : E := (dim E - 1)⁻¹ • s b y

theorem field_meas {s : B → E → E} (hs : Measurable fun p : B × E => s p.1 p.2) : Measurable fun p : E × B => field s p.2 p.1 :=
  (hs.comp measurable_swap).const_smul (dim E - 1)⁻¹

/-- **The mean over the refreshes for fixed inputs of the steps** is the product of the kernels of the operations. -/
theorem ride_mean [Nontrivial E] (hD : 2 ≤ Module.finrank ℝ E) {L : E → ℝ} (mL : Measurable L) [IsProbabilityMeasure (rho (normalized L))]
    {s : B → E → E} (hs : Measurable fun p : B × E => s p.1 p.2) {h : ℝ} (h0 : 0 < h) (l : List Operation)
    (hl : ∀ γr, Operation.part γr ∈ l → 0 < γr) {G : State E × ℝ → ℝ≥0∞} (hG : Measurable G) (y : Phase E × ℝ) (b : ℕ → B) :
    ∫⁻ ζ, G (ride L h s l (ofUnit y.1, y.2) b ζ) ∂seqL (stdGaussian E) =
      RTS.run (pieces (normalized L) (field s) h l b) (fun y => G (ofUnit y.1, y.2)) y := by
  have mN : Measurable (normalized L) := mL.add_const _
  have mJ : Measurable fun y : Phase E × ℝ => (ofUnit y.1, y.2) := (ofUnit_meas.comp measurable_fst).prodMk measurable_snd
  have hG' : Measurable fun y : Phase E × ℝ => G (ofUnit y.1, y.2) := hG.comp mJ
  induction l generalizing y b with
  | nil => simp [ride, pieces, RTS.run]
  | cons o l ih =>
    have ih' := fun y b => ih (fun γr m => hl γr (List.mem_cons_of_mem _ m)) y b
    -- A refresh with the direction `r u ξ` and the kernel `O`.
    have refr : ∀ (r₀ : State E → E → State E) (r : Dir E → E → Dir E) (O : Kernel (Dir E) (Dir E)), IsMarkovKernel O → (∀ u, Measurable (r u)) →
        (Measurable fun q : State E × E => r₀ q.1 q.2) → (∀ (z : Phase E) (ξ : E), r₀ (ofUnit z) ξ = ofUnit (z.1, r z.2 ξ)) →
        (∀ u, (stdGaussian E).map (r u) = O u) →
        ∫⁻ ζ, G (ride L h s l (r₀ (ofUnit y.1) (ζ 0), y.2) b fun j => ζ (j + 1)) ∂seqL (stdGaussian E) =
          ∫⁻ y', RTS.run (pieces (normalized L) (field s) h l b) (fun y => G (ofUnit y.1, y.2)) y' ∂refreshK (lift O) y := by
      intro r₀ r O mO mr mr₀ hr hO
      have m1 : Measurable fun ζ : ℕ → E => ((r₀ (ofUnit y.1) (ζ 0), y.2), (b, fun j => ζ (j + 1))) :=
        ((mr₀.comp (measurable_const.prodMk (measurable_pi_apply 0))).prodMk measurable_const).prodMk (measurable_const.prodMk (by fun_prop))
      rw [split_first (H := fun ζ : ℕ → E => G (ride L h s l (r₀ (ofUnit y.1) (ζ 0), y.2) b fun j => ζ (j + 1)))
        (hG.comp ((ride_meas mL h hs l).comp m1)), ← refresh_mean mr hO (measurable_run _ hG') y]
      refine lintegral_congr fun ξ => ?_
      rw [← ih' ((y.1.1, r y.1.2 ξ), y.2) b]
      refine lintegral_congr fun ζ => ?_
      change G (ride L h s l (r₀ (ofUnit y.1) ξ, y.2) b ζ) = _
      rw [hr]
    cases o with
    | step =>
      have e : ∀ ζ, ride L h s (.step :: l) (ofUnit y.1, y.2) b ζ =
          ride L h s l (ofUnit (Sampler.run (field s) ((DKD (h * √(dim E))).map fun m => (m, b 0)) y.1),
            y.2 + energy (normalized L) (field s) ((DKD (h * √(dim E))).map fun m => (m, b 0)) y.1) (fun k => b (k + 1)) ζ := fun ζ => by
        have e1 := step_eq hD h0 (s (b 0)) y.1 (field s) (b 0) fun _ => rfl
        have e2 := energyError_eq hD h0 L s 1 y.1 b
        have e3 : (fun i : Fin 1 => b i) = fun _ => b 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
        rw [e3, moves_one, ← energy_normalized] at e2
        rw [ride, e1, e2]; rfl
      simp only [e]
      rw [ih' (Sampler.run (field s) ((DKD (h * √(dim E))).map fun m => (m, b 0)) y.1,
        y.2 + energy (normalized L) (field s) ((DKD (h * √(dim E))).map fun m => (m, b 0)) y.1) fun k => b (k + 1)]
      exact (lintegral_stepK (field_meas hs) mN _ _ (measurable_run _ hG') y).symm
    | full =>
      refine refr fullRefresh (fun u ξ => ProductStart.dir u ξ) (Kernel.const (Dir E) (unif E)) inferInstance ProductStart.dir_meas
        fullRefresh_meas (fun z ξ => ?_) fun u => by rw [ProductStart.dir_law, Kernel.const_apply]
      refine Prod.ext rfl ?_
      change rescale (√(dim E) • (z.2 : E)) ξ = √(dim E) • (ProductStart.dir z.2 ξ : E)
      by_cases w : ξ = 0
      · rw [w, rescale, ite_eq_left rfl]; simp [ProductStart.dir]
      · rw [rescale, ite_eq_right w, ProductStart.dir_of _ w, smul_smul, div_eq_mul_inv]
    | part γr =>
      have n := root_ne hD h0 (hl γr List.mem_cons_self)
      refine refr (refresh γr h) (fun u ξ => ProductStart.dir u ((u : E) + √(2 * γr * h / dim E) • ξ)) (partialO E √(2 * γr * h / dim E))
        (isMarkov_partialO n) (fun u => (ProductStart.dir_meas u).comp (by fun_prop)) (refresh_meas γr h) (fun z ξ => ?_) fun u => partial_law n u
      refine Prod.ext rfl ?_
      change rescale (√(dim E) • (z.2 : E)) (√(dim E) • (z.2 : E) + √(2 * γr * h) • ξ) = _
      rw [rescale_eq hD, nrm_eq]; rfl

/-- The mean of `f` after one tested trajectory from the state `p.1` with the inputs `p.2` of the steps, over the refreshes and the test. -/
noncomputable def meanAfter (L : E → ℝ) (h : ℝ) (s : B → E → E) (l : List Operation) (f : State E → ℝ≥0∞) (p : State E × (ℕ → B)) : ℝ≥0∞ :=
  ∫⁻ ζ, (∫⁻ U : unitInterval, f (testedRide L h s l p.1 ((p.2, ζ), U))) ∂seqL (stdGaussian E)

theorem meanAfter_meas {L : E → ℝ} (mL : Measurable L) (h : ℝ) {s : B → E → E} (hs : Measurable fun p : B × E => s p.1 p.2)
    (l : List Operation) {f : State E → ℝ≥0∞} (hf : Measurable f) : Measurable (meanAfter L h s l f) := by
  have m : Measurable fun q : ((State E × (ℕ → B)) × (ℕ → E)) × unitInterval => (q.1.1.1, ((q.1.1.2, q.1.2), q.2)) := by fun_prop
  exact ((hf.comp ((testedRide_meas mL h hs l).comp m)).lintegral_prod_right').lintegral_prod_right'

/-- The mean over all random numbers of a trajectory. -/
theorem mean_all {L : E → ℝ} (mL : Measurable L) (h : ℝ) {s : B → E → E} (hs : Measurable fun p : B × E => s p.1 p.2)
    (l : List Operation) {f : State E → ℝ≥0∞} (hf : Measurable f) (Ξ : Measure (ℕ → B)) [IsProbabilityMeasure Ξ] (x : State E) :
    ∫⁻ ω, f (testedRide L h s l x ω) ∂(Ξ.prod (seqL (stdGaussian E))).prod (volume : Measure unitInterval) = ∫⁻ b, meanAfter L h s l f (x, b) ∂Ξ := by
  have c : Measurable fun ω : ((ℕ → B) × (ℕ → E)) × unitInterval => (x, ω) := measurable_prodMk_left
  have M : Measurable fun q : State E × (((ℕ → B) × (ℕ → E)) × unitInterval) => f (testedRide L h s l q.1 q.2) :=
    (hf.comp (testedRide_meas mL h hs l) :)
  have m : Measurable fun ω : ((ℕ → B) × (ℕ → E)) × unitInterval => f (testedRide L h s l x ω) := (M.comp c :)
  have m' : Measurable fun q : (ℕ → B) × (ℕ → E) => ∫⁻ U : unitInterval, f (testedRide L h s l x (q, U)) := m.lintegral_prod_right'
  simp only [meanAfter]
  exact (lintegral_prod (fun ω => f (testedRide L h s l x ω)) m.aemeasurable).trans
    (lintegral_prod (fun q => ∫⁻ U : unitInterval, f (testedRide L h s l x (q, U))) m'.aemeasurable)

/-- **One tested trajectory with fixed inputs of the steps**: the mean over the refreshes and over the test is the tested kernel of the list. -/
theorem fixed_inputs [Nontrivial E] (hD : 2 ≤ Module.finrank ℝ E) {L : E → ℝ} (mL : Measurable L) [IsProbabilityMeasure (rho (normalized L))]
    {s : B → E → E} (hs : Measurable fun p : B × E => s p.1 p.2) {h : ℝ} (h0 : 0 < h) (l : List Operation)
    (hl : ∀ γr, Operation.part γr ∈ l → 0 < γr) {f : State E → ℝ≥0∞} (hf : Measurable f) (w : Phase E) (b : ℕ → B) :
    meanAfter L h s l f (ofUnit w, b) =
      ∫⁻ z', f (ofUnit z') ∂tested (pieces (normalized L) (field s) h l b) (flip_rho (L := normalized L)).measurable w := by
  have seg := pieces_segment (L := normalized L) hD h0 (field_meas hs) (mL.add_const _) l hl
  have fl : ofUnit (Sampler.flip w) = ((ofUnit w).1, -(ofUnit w).2) := by simp [ofUnit, Sampler.flip]
  let G : State E × ℝ → ℝ≥0∞ := fun y =>
    min 1 (ENNReal.ofReal (exp (-y.2))) * f y.1 + (1 - min 1 (ENNReal.ofReal (exp (-y.2)))) * f (ofUnit (Sampler.flip w))
  have mG : Measurable G := by
    have h1 : Measurable fun y : State E × ℝ => min 1 (ENNReal.ofReal (exp (-y.2))) := by fun_prop
    exact (h1.mul (hf.comp measurable_fst)).add ((measurable_const.sub h1).mul_const _)
  have inner : ∀ ζ, ∫⁻ U : unitInterval, f (testedRide L h s l (ofUnit w) ((b, ζ), U)) = G (ride L h s l (ofUnit w, 0) b ζ) := fun ζ => by
    have e : ∀ U : unitInterval, f (testedRide L h s l (ofUnit w) ((b, ζ), U)) =
        if (U : ℝ) ≤ min 1 (exp (-(ride L h s l (ofUnit w, 0) b ζ).2)) then f (ride L h s l (ofUnit w, 0) b ζ).1
          else f (ofUnit (Sampler.flip w)) := fun U => by rw [fl]; exact apply_ite f _ _ _
    simp only [e]
    rw [lintegral_coin (le_min zero_le_one (exp_pos _).le) (min_le_left _ _), ENNReal.ofReal_min, ENNReal.ofReal_one]
  have mG' : Measurable fun y : Phase E × ℝ => G (ofUnit y.1, y.2) := mG.comp ((ofUnit_meas.comp measurable_fst).prodMk measurable_snd)
  calc meanAfter L h s l f (ofUnit w, b) = ∫⁻ ζ, G (ride L h s l (ofUnit w, 0) b ζ) ∂seqL (stdGaussian E) := lintegral_congr inner
    _ = RTS.run (pieces (normalized L) (field s) h l b) (fun y => G (ofUnit y.1, y.2)) (w, 0) := ride_mean hD mL hs h0 l hl mG (w, 0) b
    _ = ∫⁻ y, G (ofUnit y.1, y.2) ∂runK (pieces (normalized L) (field s) h l b) (w, 0) := run_eq _ mG' _
    _ = _ := (lintegral_tested _ (fun κ m => (seg b κ m).markov) _ (hf.comp ofUnit_meas) w).symm

set_option maxHeartbeats 800000 in
/-- **`prop:f-warm`(i): trajectories with refreshes inside and one test.** The operations are steps and full or partial refreshes in an order
that reads the same in both directions. The scores may have errors of any size and distribution. The random inputs `b 0, b 1, …` of the steps
do not depend on the state, and the inputs of the steps of one trajectory have the same distribution in the reversed order. Then the joint
distribution of a position from `π ∝ e^{-L}` and an independent uniform direction is invariant. -/
theorem invariant_with_refreshes (hD : 2 ≤ Module.finrank ℝ E) {L : E → ℝ} (mL : Measurable L) (iL : Integrable fun x => exp (-L x))
    {s : B → E → E} (hs : Measurable fun p : B × E => s p.1 p.2) {h : ℝ} (h0 : 0 < h) {l : List Operation} (palindrome : l.reverse = l)
    (hl : ∀ γr, Operation.part γr ∈ l → 0 < γr) (Ξ : Measure (ℕ → B)) [IsProbabilityMeasure Ξ]
    (hΞ : Ξ.map (fun b (k : Fin (steps l)) => b (Fin.rev k)) = Ξ.map fun b (k : Fin (steps l)) => b k) :
    Stationary (testedRide L h s l) ((Ξ.prod (Measure.infinitePi fun _ : ℕ => stdGaussian E)).prod (volume : Measure unitInterval))
      (equilibrium L) := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have pT : IsProbabilityMeasure (target L) := isProbabilityMeasure_tilted iL
  have pd : IsProbabilityMeasure ((volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-normalized L x))) := by
    rw [density_normalized iL]; exact pT
  have pr : IsProbabilityMeasure (rho (normalized L)) := by unfold Sampler.rho; infer_instance
  have mN : Measurable (normalized L) := mL.add_const _
  have hg := field_meas hs
  have mT := testedRide_meas mL h hs l
  have seg := pieces_segment (L := normalized L) hD h0 hg mN l hl
  rw [equilibrium_normalized iL]
  refine ⟨(Measure.isProbabilityMeasure_map_iff ofUnit_meas.aemeasurable).mpr pr, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  change ∫⁻ x, f x ∂(((rho (normalized L)).map ofUnit).prod ((Ξ.prod (seqL (stdGaussian E))).prod volume)).map
    (fun q => testedRide L h s l q.1 q.2) = _
  have mφ := meanAfter_meas mL h hs l hf
  have mφ' : Measurable fun p : Phase E × (ℕ → B) => meanAfter L h s l f (ofUnit p.1, p.2) :=
    mφ.comp ((ofUnit_meas.comp measurable_fst).prodMk measurable_snd)
  have mean := average Sampler.flip_flip (flip_rho (L := normalized L)) seg
    (fun G hG => run_pieces_meas hD h0 hg mN l hl (fun k => measurable_pi_apply k) hG) (hf.comp ofUnit_meas)
    (back_reversed hD h0 hg mN palindrome hl hΞ (hf.comp ofUnit_meas))
  refine (lintegral_map hf mT).trans ((lintegral_prod _ (hf.comp mT).aemeasurable).trans ?_)
  refine (lintegral_congr fun x => mean_all mL h hs l hf Ξ x).trans ?_
  refine (lintegral_map mφ.lintegral_prod_right' ofUnit_meas).trans ?_
  refine (lintegral_lintegral_swap mφ'.aemeasurable).trans ?_
  refine (lintegral_congr fun b => lintegral_congr fun w => fixed_inputs hD mL hs h0 l hl hf w b).trans ?_
  exact mean.trans (lintegral_map hf ofUnit_meas).symm

/-- **The hypotheses can hold with dependent errors.** The target is the standard normal distribution. A trajectory consists of a partial
refresh, two steps and a partial refresh, and both steps use the score with the same normal error. -/
theorem shared_error (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (σ : ℝ) :
    Stationary (testedRide (fun x : E => ‖x‖ ^ 2 / 2) h (noisy (fun y => -y) σ) [.part 1, .step, .step, .part 1])
      ((((stdGaussian E).map fun ξ (_ : ℕ) => ξ).prod (Measure.infinitePi fun _ : ℕ => stdGaussian E)).prod (volume : Measure unitInterval))
      (equilibrium fun x : E => ‖x‖ ^ 2 / 2) := by
  have m : Measurable fun (ξ : E) (_ : ℕ) => ξ := measurable_pi_iff.mpr fun _ => measurable_id
  have : IsProbabilityMeasure ((stdGaussian E).map fun (ξ : E) (_ : ℕ) => ξ) := (Measure.isProbabilityMeasure_map_iff m.aemeasurable).mpr inferInstance
  refine invariant_with_refreshes hD (by fun_prop) GelScore.gauss_tar.int (noisy_meas measurable_neg σ) h0 rfl (fun γr m => ?_) _ ?_
  · simp only [List.mem_cons, Operation.part.injEq, reduceCtorEq, List.not_mem_nil, or_false, false_or] at m
    rcases m with rfl | rfl <;> exact one_pos
  · rw [Measure.map_map (by fun_prop) m, Measure.map_map (by fun_prop) m]
    rfl

end Theorem

end RTS.DependentErrors
