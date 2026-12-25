import RTS.Adjusted.RadialLimit.JointLimitOfEnergyError
import RTS.Adjusted.RadialLimit.AdjustedLimitStationary
import RTS.Accuracy.ErrorOfAverages.AlgorithmAsChain
import RTS.Paper.RayTracer.StartAtMode

/-!
# The limit of the tested chain (paper on constant-speed samplers, online appendix, `thm:f-tested`)

The target is `N(0, I)` in the dimension `D = n + 1`, and the step is `h = ℓ D^{-1/4}`. A trajectory begins with a full refresh, has `K` steps with
exact scores and ends with the test. The number `K` depends on `D`, and `K h → ϑ > 0`. The chain starts in equilibrium.

* `tested_chain`: part (i). The pairs `((|x|² - D)/√(2D), x₁)` converge to the chain of `limitStep`, which is stationary for `N(0, I₂)`. The pair of
  the start, the energy error and the pair of the proposal converge together.
* `rejection_rate`: part (ii). The normal limit of the energy error, the limit of the probability of a rejection, and its value for small `ℓ`.
* `proposal_formula`: the proposal of the limit chain in the notation of the paper.
* `rounded_length`: the numbers `K = ⌊ϑ/h + 1/2⌋` satisfy the condition.

The states, the energy error and the test are the definitions of the paper level (`RTS.Paper.RayTracer`). The proofs use the limits of
`JointLimitOfEnergyError.lean`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.TestedLimit

open Sampler (Phase DKD moves unif cod)
open GaussianStart (L0)
open RadialStep (kap hh)
open LargeNoise (Sp rad)
open LargeLimitChain (R2 prop p0 measurable_prop propK limK accR accR_le measurable_accR lintegral_propK limK_reversible limK_feller)
open LargeFeller (StepLimit fdd)
open ReversibleChain (Chain)
open LargeRadialChain (pr measurable_pr tt_sq hh_tt)
open LargeRadialLimit (stationary_start)
open AnyLength JointLimit
open Paper.RayTracer (State dim ofUnit ofUnit_meas path path_meas runLaw equilibrium target target_normal fullRefresh fullRefresh_meas refreshed
  refreshedTested refreshedTested_meas testedTrajectory states energyError states_eq energyError_eq states_meas_neg energyError_meas_neg
  lintegral_coin lintegral_refresh uniformVelocity uniformVelocity_eq cod_eq Stationary)

local notation "N" => gaussianReal 0 1

/-! ### The chain of the paper -/

/-- The step `h = ℓ D^{-1/4}` in the dimension `D = n + 1`. -/
noncomputable def stepSize (ℓ : ℝ) (n : ℕ) : ℝ := ℓ * dim (Sp n) ^ (-(1 / 4) : ℝ)

/-- The pair `((|x|² - D)/√(2D), x₁)` of a position. -/
noncomputable def pair (n : ℕ) (x : Sp n) : R2 := !₂[(‖x‖ ^ 2 - dim (Sp n)) / √(2 * dim (Sp n)), x 0]

/-- The equilibrium: the position has the distribution `N(0, I)` and the direction of the velocity is uniform and independent. -/
noncomputable def start (n : ℕ) : Measure (State (Sp n)) := equilibrium fun x : Sp n => ‖x‖ ^ 2 / 2

/-- The random numbers of one trajectory: the vector of the full refresh and the uniform number of the test. -/
noncomputable def draws (n : ℕ) : Measure (Sp n × unitInterval) := (stdGaussian (Sp n)).prod volume

/-- The energy error of the trajectory that begins with the full refresh of the state `q.1` with the vector `q.2`. -/
noncomputable def energyErr (ℓ : ℝ) (K n : ℕ) (q : State (Sp n) × Sp n) : ℝ :=
  energyError (fun x : Sp n => ‖x‖ ^ 2 / 2) (stepSize ℓ n) (fun _ : Unit => fun y => -y) K (fullRefresh q.1 q.2) fun _ => ()

/-- One step of the limit chain from the pair `p = (r, y)`: the proposal with the normal numbers `ω.1 = (ξ, ξ')`, and the test with the uniform
number `ω.2`. -/
noncomputable def limitStep (ℓ ϑ : ℝ) (p : R2) (ω : (ℝ × ℝ) × unitInterval) : R2 :=
  if (ω.2 : ℝ) ≤ min 1 (exp (-(kap ℓ * (p 0 - proposal ℓ ϑ (p, ω.1) 0)))) then proposal ℓ ϑ (p, ω.1) else p

/-- **The proposal** `r' = -κ + (r + κ) cos √2ϑ + |sin √2ϑ| ξ` and `y' = y cos ϑ + ξ' sin ϑ` with `κ = √2 ℓ²/12`. -/
theorem proposal_formula (ℓ ϑ : ℝ) (p : R2) (ξ : ℝ × ℝ) :
    proposal ℓ ϑ (p, ξ) = !₂[-(√2 / 12 * ℓ ^ 2) + (p 0 + √2 / 12 * ℓ ^ 2) * cos (√2 * ϑ) + |sin (√2 * ϑ)| * ξ.1, p 1 * cos ϑ + ξ.2 * sin ϑ] := by
  have sq : √(1 - cos (√2 * ϑ) ^ 2) = |sin (√2 * ϑ)| := by
    rw [← sqrt_sq_eq_abs]; congr 1; linarith [sin_sq_add_cos_sq (√2 * ϑ)]
  have k : kap ℓ = √2 / 12 * ℓ ^ 2 := by rw [kap]; ring
  ext i
  fin_cases i
  · simp [proposal, prop, p0, sq, k]
  · simp [proposal, prop]; ring

instance {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] (μ : Measure S) [IsProbabilityMeasure μ] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] : IsProbabilityMeasure (runLaw μ ρ) := by unfold runLaw; infer_instance

instance (n : ℕ) : IsProbabilityMeasure (draws n) := by unfold draws; infer_instance

instance (n : ℕ) : IsProbabilityMeasure (start n) := by
  have m : Measurable fun u : Dir (Sp n) => √(dim (Sp n)) • (u : Sp n) := by fun_prop
  have : IsProbabilityMeasure ((unif (Sp n)).map fun u : Dir (Sp n) => √(dim (Sp n)) • (u : Sp n)) :=
    (Measure.isProbabilityMeasure_map_iff m.aemeasurable).mpr inferInstance
  rw [start, equilibrium, target_normal, uniformVelocity_eq]
  infer_instance

/-! ### From the archive to these definitions -/

theorem dim_Sp (n : ℕ) : dim (Sp n) = n + 1 := by rw [dim, finrank_euclideanSpace_fin]; push_cast; rfl

theorem pair_eq (n : ℕ) : pair n = pr n := by funext x; rw [pair, pr, rad, dim_Sp]

theorem stepSize_eq (ℓ : ℝ) (n : ℕ) : stepSize ℓ n = ℓ * EnergyLaw.tt n ^ 2 := by rw [stepSize, dim_Sp, tt_sq]

theorem length_eq (ℓ : ℝ) (n : ℕ) : stepSize ℓ n * √(dim (Sp n)) = hh ℓ (EnergyLaw.tt n) := by
  rw [stepSize, dim_Sp, ← hh_tt, sqrt_eq_rpow, mul_assoc, ← rpow_add (by positivity)]; norm_num

section Bridge

variable {ℓ : ℝ} {n : ℕ}

theorem stepSize_pos (hℓ : 0 < ℓ) (n : ℕ) : 0 < stepSize ℓ n := by
  rw [stepSize, dim_Sp]; positivity

theorem field_neg (hD : 2 ≤ Module.finrank ℝ (Sp n)) :
    (fun (_ : Unit) (y : Sp n) => (dim (Sp n) - 1)⁻¹ • (fun y : Sp n => -y) y) = MartsLimit.field := by
  funext _ y
  rw [MartsLimit.field, cod_eq hD, one_div, smul_neg]

theorem states_last (hD : 2 ≤ Module.finrank ℝ (Sp n)) (hℓ : 0 < ℓ) (K : ℕ) (w : Phase (Sp n)) :
    (states (stepSize ℓ n) (fun _ : Unit => fun y => -y) (ofUnit w) (fun _ => ()) K).1 = last ℓ K n w := by
  rw [states_eq hD (stepSize_pos hℓ n) (fun _ : Unit => fun y => -y), field_neg hD, length_eq]; rfl

theorem energy_err (hD : 2 ≤ Module.finrank ℝ (Sp n)) (hℓ : 0 < ℓ) (K : ℕ) (w : Phase (Sp n)) :
    energyError (fun x : Sp n => ‖x‖ ^ 2 / 2) (stepSize ℓ n) (fun _ : Unit => fun y => -y) K (ofUnit w) (fun _ => ()) = err ℓ K n w := by
  rw [energyError_eq hD (stepSize_pos hℓ n) _ (fun _ : Unit => fun y => -y), field_neg hD, length_eq, err]
  simp only [Sampler.energy, GaussianStart.L0]
  ring

theorem start_fst (n : ℕ) : (start n).map Prod.fst = stdGaussian (Sp n) := by
  have m : Measurable fun u : Dir (Sp n) => √(dim (Sp n)) • (u : Sp n) := by fun_prop
  have : IsProbabilityMeasure ((unif (Sp n)).map fun u : Dir (Sp n) => √(dim (Sp n)) • (u : Sp n)) :=
    (Measure.isProbabilityMeasure_map_iff m.aemeasurable).mpr inferInstance
  rw [start, equilibrium, target_normal, uniformVelocity_eq, Measure.map_fst_prod, measure_univ, one_smul]

/-- After the full refresh the chain in equilibrium has a position from `N(0, I)` and an independent uniform direction. -/
theorem refresh_law (hD : 2 ≤ Module.finrank ℝ (Sp n)) {G : State (Sp n) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q, G (fullRefresh q.1 q.2) ∂(start n).prod (stdGaussian (Sp n)) = ∫⁻ w, G (ofUnit w) ∂(stdGaussian (Sp n)).prod (unif (Sp n)) := by
  have m : Measurable fun w : Phase (Sp n) => G (ofUnit w) := hG.comp ofUnit_meas
  have mH : Measurable fun x : Sp n => ∫⁻ u, G (ofUnit (x, u)) ∂unif (Sp n) := m.lintegral_prod_right'
  rw [lintegral_prod (fun q : State (Sp n) × Sp n => G (fullRefresh q.1 q.2)) (hG.comp fullRefresh_meas).aemeasurable,
    lintegral_prod (fun w : Phase (Sp n) => G (ofUnit w)) m.aemeasurable]
  refine (lintegral_congr fun z => lintegral_refresh hD z hG).trans ?_
  rw [← start_fst n]
  exact (lintegral_map mH measurable_fst).symm

/-- **One trajectory with the full refresh and the test** moves the position according to the kernel `testK`. -/
theorem one_step (hD : 2 ≤ Module.finrank ℝ (Sp n)) (hℓ : 0 < ℓ) (K : ℕ) (z : State (Sp n)) :
    (draws n).map (fun ω => (refreshedTested (stepSize ℓ n) K z ω).1) = testK ℓ K n z.1 := by
  let a : State (Sp n) → ℝ := fun y =>
    min 1 (exp (-energyError (fun x : Sp n => ‖x‖ ^ 2 / 2) (stepSize ℓ n) (fun _ : Unit => fun y => -y) K y fun _ => ()))
  have ma : Measurable a := measurable_const.min (energyError_meas_neg _ K).neg.exp
  have mF : Measurable fun ω => (refreshedTested (stepSize ℓ n) K z ω).1 :=
    ((refreshedTested_meas (E := Sp n) (stepSize ℓ n) K).comp (measurable_prodMk_left (x := z))).fst
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  let G : State (Sp n) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (a y) * g (states (stepSize ℓ n) (fun _ : Unit => fun y => -y) y (fun _ => ()) K).1 + (1 - ENNReal.ofReal (a y)) * g y.1
  have mG : Measurable G := (ma.ennreal_ofReal.mul (hg.comp (states_meas_neg _ K).fst)).add
    ((measurable_const.sub ma.ennreal_ofReal).mul (hg.comp measurable_fst))
  have inner : ∀ ξ, ∫⁻ U : unitInterval, g (refreshedTested (stepSize ℓ n) K z (ξ, U)).1 = G (fullRefresh z ξ) := fun ξ => by
    have e : ∀ U : unitInterval, g (refreshedTested (stepSize ℓ n) K z (ξ, U)).1 = if (U : ℝ) ≤ a (fullRefresh z ξ) then
        g (states (stepSize ℓ n) (fun _ : Unit => fun y => -y) (fullRefresh z ξ) (fun _ => ()) K).1 else g z.1 := fun U => by
      rw [refreshedTested, testedTrajectory]; exact apply_ite (fun y : State (Sp n) => g y.1) _ _ _
    simp only [e]
    exact lintegral_coin (le_min zero_le_one (exp_pos _).le) (min_le_left _ _) _ _
  rw [lintegral_map hg mF, draws, lintegral_prod (fun ω => g (refreshedTested (stepSize ℓ n) K z ω).1) (hg.comp mF).aemeasurable]
  refine (lintegral_congr inner).trans ((lintegral_refresh hD z mG).trans ?_)
  rw [testK, ExactChain.lintegral_draw _ _ _ hg]
  refine lintegral_congr fun u => ?_
  simp only [G, a, accept]
  rw [states_last hD hℓ, energy_err hD hℓ]
  rfl

end Bridge

/-! ### Recursions and chains -/

/-- **A function of a recursion with fresh random numbers.** If the distribution of `f (F z ω)` depends on `z` only through `f z`, then the values of
`f` along the recursion are a Markov chain. -/
theorem image_chain {X O Y : Type*} [MeasurableSpace X] [MeasurableSpace O] [MeasurableSpace Y] {F : X → O → X}
    (mF : Measurable fun q : X × O => F q.1 q.2) {M : Measure O} [IsProbabilityMeasure M] {p₀ : Measure X} [IsProbabilityMeasure p₀]
    {f : X → Y} (mf : Measurable f) {P : Kernel Y Y} (hP : ∀ z, M.map (fun ω => f (F z ω)) = P (f z)) :
    Chain (runLaw p₀ M) (TavgRun.pastF X O) P (p₀.map f) fun k q => f (path F q.1 q.2 k) := by
  let κ : Kernel X X := (Kernel.id ×ₖ Kernel.const X M).map fun q => F q.1 q.2
  have mκ : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ mF
  have hκ : ∀ z, κ z = M.map fun ω => F z ω := fun z => by
    rw [Kernel.map_apply _ mF, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod, Measure.map_map mF measurable_prodMk_left]
    rfl
  have start : (runLaw p₀ M).map (fun q : X × (ℕ → O) => q.1) = p₀ := by
    rw [runLaw]
    exact Measure.map_fst_prod.trans (by rw [measure_univ, one_smul])
  have C : Chain (runLaw p₀ M) (TavgRun.pastF X O) κ p₀ fun k q => path F q.1 q.2 k :=
    TavgRun.rec_chain (Φ := fun q => F q.1 q.2) mF hκ TavgRun.past_start start TavgRun.past_adapted TavgRun.past_noise
      (TavgRun.past_indep p₀) fun k q => rfl
  refine ⟨fun k => mf.comp (C.adapted k), ?_, fun k A hA A' hA' => (C.next k _ (mf hA) A' hA').trans (lintegral_congr fun q => ?_)⟩
  · have s := Measure.map_map (μ := runLaw p₀ M) mf (C.meas 0)
    rw [C.start] at s
    exact s.symm
  · have m : Measurable fun ω => F (path F q.1 q.2 k) ω := mF.comp measurable_prodMk_left
    rw [hκ, ← hP, Measure.map_apply m (mf hA)]
    exact (Measure.map_apply (mf.comp m) hA).symm

theorem measurable_limitStep (ℓ ϑ : ℝ) : Measurable fun q : R2 × ((ℝ × ℝ) × unitInterval) => limitStep ℓ ϑ q.1 q.2 := by
  have m : Measurable fun q : R2 × ((ℝ × ℝ) × unitInterval) => proposal ℓ ϑ (q.1, q.2.1) :=
    (continuous_proposal ℓ ϑ).measurable.comp (by fun_prop)
  unfold limitStep
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) m measurable_fst

theorem measurable_limitStep_right (ℓ ϑ : ℝ) (p : R2) : Measurable fun ω => limitStep ℓ ϑ p ω := by
  have c : Measurable fun ω : (ℝ × ℝ) × unitInterval => (p, ω) := measurable_prodMk_left
  exact ((measurable_limitStep ℓ ϑ).comp c :)

/-- The step of the limit chain has the kernel `limK`, a Metropolis test of the proposal. -/
theorem limit_kernel (ℓ ϑ : ℝ) (p : R2) :
    ((Measure.prod N N).prod (volume : Measure unitInterval)).map (fun ω => limitStep ℓ ϑ p ω) =
      limK (kap ℓ) (cos (√2 * ϑ)) (cos ϑ) (sin ϑ) p := by
  have m := measurable_limitStep_right ℓ ϑ p
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have mA := measurable_accR (kap ℓ)
  have m1 : Measurable fun y : R2 => accR (kap ℓ) (p, y) * g y + (1 - accR (kap ℓ) (p, y)) * g p := by fun_prop
  rw [lintegral_map hg m, lintegral_prod (fun ω => g (limitStep ℓ ϑ p ω)) (hg.comp m).aemeasurable, limK,
    TestChain.lintegral_mh (accR_le _) p hg, lintegral_propK _ _ _ _ m1]
  refine lintegral_congr fun v => ?_
  have e : ∀ U : unitInterval, g (limitStep ℓ ϑ p (v, U)) =
      if (U : ℝ) ≤ min 1 (exp (-(kap ℓ * (p 0 - proposal ℓ ϑ (p, v) 0)))) then g (proposal ℓ ϑ (p, v)) else g p := fun U => apply_ite g _ _ _
  simp only [e]
  rw [lintegral_coin (le_min zero_le_one (exp_pos _).le) (min_le_left _ _)]
  have k : -(kap ℓ * (p 0 - proposal ℓ ϑ (p, v) 0)) = kap ℓ * (proposal ℓ ϑ (p, v) 0 - p 0) := by ring
  rw [k]; rfl

/-- **The limit chain is stationary** with the distribution `N(0, I₂)`. -/
theorem limit_stationary (ℓ ϑ : ℝ) :
    Stationary (limitStep ℓ ϑ) ((Measure.prod N N).prod (volume : Measure unitInterval)) (stdGaussian R2) := by
  have m := measurable_limitStep ℓ ϑ
  refine ⟨inferInstance, Measure.ext_of_lintegral _ fun g hg => ?_⟩
  have e : ∀ p, ∫⁻ ω, g (limitStep ℓ ϑ p ω) ∂(Measure.prod N N).prod (volume : Measure unitInterval) =
      ∫⁻ y, g y ∂limK (kap ℓ) (cos (√2 * ϑ)) (cos ϑ) (sin ϑ) p := fun p => by
    rw [← limit_kernel]
    exact (lintegral_map hg (measurable_limitStep_right ℓ ϑ p)).symm
  have inv : (stdGaussian R2).bind (limK (kap ℓ) (cos (√2 * ϑ)) (cos ϑ) (sin ϑ)) = stdGaussian R2 :=
    (limK_reversible (cos_sq_le_one _) (cos_sq_add_sin_sq ϑ)).invariant
  rw [lintegral_map hg m, lintegral_prod (fun q : R2 × ((ℝ × ℝ) × unitInterval) => g (limitStep ℓ ϑ q.1 q.2)) (hg.comp m).aemeasurable]
  refine (lintegral_congr e).trans ((Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable).symm.trans ?_)
  rw [inv]

/-! ### Convergence in distribution -/

section Transfer

variable {V : Type*} [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V] {Ω Ω₁ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  [∀ n, MeasurableSpace (Ω₁ n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {P₁ : ∀ n, Measure (Ω₁ n)}
  [∀ n, IsProbabilityMeasure (P₁ n)] {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ] {Z : Ω' → V}
  {X : ∀ n, Ω n → V} {Y : ∀ n, Ω₁ n → V}

/-- The limit in distribution depends only on the distributions in large dimensions. -/
theorem transfer (T : TendstoInDistribution Y atTop Z P₁ μ) (mX : ∀ n, AEMeasurable (X n) (P n))
    (e : ∀ n, 1 ≤ n → (P n).map (X n) = (P₁ n).map (Y n)) : TendstoInDistribution X atTop Z P μ := by
  refine ⟨mX, T.aemeasurable_limit, T.tendsto.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact Subtype.ext (e n hn).symm

theorem shift (T : TendstoInDistribution X atTop Z P μ) :
    TendstoInDistribution (fun n => X (n + 1)) atTop Z (fun n => P (n + 1)) μ :=
  ⟨fun n => T.forall_aemeasurable (n + 1), T.aemeasurable_limit, T.tendsto.comp (tendsto_add_atTop_nat 1)⟩

theorem unshift (mX : ∀ n, AEMeasurable (X n) (P n)) (T : TendstoInDistribution (fun n => X (n + 1)) atTop Z (fun n => P (n + 1)) μ) :
    TendstoInDistribution X atTop Z P μ :=
  ⟨mX, T.aemeasurable_limit, (tendsto_add_atTop_iff_nat (f := fun n => ((P n).map (X n)).toProbabilityMeasure) 1).mp T.tendsto⟩

end Transfer

theorem rank_ge {n : ℕ} (hn : 1 ≤ n) : 2 ≤ Module.finrank ℝ (Sp n) := by rw [finrank_euclideanSpace_fin]; omega

variable {ℓ ϑ : ℝ} {K : ℕ → ℕ}

theorem length_lim (hK : Tendsto (fun n => K n * stepSize ℓ n) atTop (𝓝 ϑ)) :
    Tendsto (fun n => (K n : ℝ) * (ℓ * EnergyLaw.tt n ^ 2)) atTop (𝓝 ϑ) := by simpa only [stepSize_eq] using hK

/-- **`thm:f-tested`(i).** Let `K h → ϑ > 0`. The limit chain is stationary for `N(0, I₂)`. The pairs of the positions of the tested chain in
equilibrium converge to this chain in the sense of finite-dimensional distributions. For one trajectory the pair of the start, the energy error
and the pair of the proposal converge together to `(r, y)`, `κ (r - r')` and `(r', y')`. -/
theorem tested_chain (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hK : Tendsto (fun n => K n * stepSize ℓ n) atTop (𝓝 ϑ)) :
    Stationary (limitStep ℓ ϑ) ((Measure.prod N N).prod volume) (stdGaussian R2) ∧
      (∀ m : ℕ, TendstoInDistribution
        (fun n ω => WithLp.toLp 2 fun k : Fin (m + 1) => pair n (path (refreshedTested (stepSize ℓ n) (K n)) ω.1 ω.2 k).1) atTop
        (fun ω => WithLp.toLp 2 fun k : Fin (m + 1) => path (limitStep ℓ ϑ) ω.1 ω.2 k)
        (fun n => runLaw (start n) (draws n)) (runLaw (stdGaussian R2) ((Measure.prod N N).prod volume))) ∧
      TendstoInDistribution
        (fun n q => (pair n q.1.1, energyErr ℓ (K n) n q, pair n (refreshed (stepSize ℓ n) (K n) q.1 q.2).1)) atTop
        (fun p => (p.1, kap ℓ * (p.1 0 - proposal ℓ ϑ p 0), proposal ℓ ϑ p))
        (fun n => (start n).prod (stdGaussian (Sp n))) ((stdGaussian R2).prod (Measure.prod N N)) := by
  have hK' := length_lim hK
  refine ⟨limit_stationary ℓ ϑ, fun m => ?_, ?_⟩
  · -- the chain in the dimensions `n + 2`
    have C : ∀ n, Chain (runLaw (start (n + 1)) (draws (n + 1))) (TavgRun.pastF _ _) (testK ℓ (K (n + 1)) (n + 1)) (stdGaussian (Sp (n + 1)))
        fun k q => (path (refreshedTested (stepSize ℓ (n + 1)) (K (n + 1))) q.1 q.2 k).1 := fun n => by
      rw [← start_fst]
      exact image_chain (refreshedTested_meas _ _) measurable_fst (one_step (rank_ge (by omega)) hℓ _)
    have C' := image_chain (p₀ := stdGaussian R2) (measurable_limitStep ℓ ϑ) measurable_id (limit_kernel ℓ ϑ)
    rw [Measure.map_id] at C'
    have S : StepLimit (fun n => pr (n + 1)) (fun n => testK ℓ (K (n + 1)) (n + 1)) (limK (kap ℓ) (cos (√2 * ϑ)) (cos ϑ) (sin ϑ)) :=
      fun f cf bf n x s hn hx => step_limit hℓ hϑ hK' f cf bf (fun i => n i + 1) x s ((tendsto_add_atTop_nat 1).comp hn) hx
    have T := fdd C C' (fun n => measurable_pr (n + 1)) S (limK_feller _ _ _ _) (shift stationary_start) m
    simp only [pair_eq]
    refine unshift (fun n => Measurable.aemeasurable ?_) T
    exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun k =>
      (measurable_pr n).comp (path_meas (refreshedTested_meas _ _) k).fst)
  · simp only [pair_eq]
    have mY : ∀ n, Measurable fun y : State (Sp n) => (pr n y.1,
        energyError (fun x : Sp n => ‖x‖ ^ 2 / 2) (stepSize ℓ n) (fun _ : Unit => fun y => -y) (K n) y fun _ => (),
        pr n (states (stepSize ℓ n) (fun _ : Unit => fun y => -y) y (fun _ => ()) (K n)).1) := fun n =>
      ((measurable_pr n).comp measurable_fst).prodMk ((energyError_meas_neg _ _).prodMk ((measurable_pr n).comp (states_meas_neg _ _).fst))
    refine transfer (joint_limit hℓ hϑ hK') (fun n => ((mY n).comp fullRefresh_meas).aemeasurable) fun n hn => ?_
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    refine (lintegral_map hg ((mY n).comp fullRefresh_meas)).trans (((refresh_law (rank_ge hn) (hg.comp (mY n))).trans ?_).trans
      (lintegral_map hg (measurable_triple ℓ (K n) n)).symm)
    refine lintegral_congr fun w => ?_
    simp only [Function.comp_apply, triple]
    rw [states_last (rank_ge hn) hℓ, energy_err (rank_ge hn) hℓ]
    rfl

/-- **`thm:f-tested`(ii).** Let `K h → ϑ > 0` and `σ² = ℓ⁴ sin²(ϑ/√2)/18`. In equilibrium the energy error converges in distribution to
`N(σ²/2, σ²)`, the probability of a rejection converges to `2Φ(σ/2) - 1`, and this number is `|sin(ϑ/√2)| ℓ²/(6√π)` up to an error of at most
`ℓ⁶/1000`. -/
theorem rejection_rate (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hK : Tendsto (fun n => K n * stepSize ℓ n) atTop (𝓝 ϑ)) {σ : NNReal}
    (hσ : (σ : ℝ) ^ 2 = 1 / 18 * ℓ ^ 4 * sin (ϑ / √2) ^ 2) :
    TendstoInDistribution (fun n => energyErr ℓ (K n) n) atTop (id : ℝ → ℝ) (fun n => (start n).prod (stdGaussian (Sp n)))
        (gaussianReal ((σ : ℝ) ^ 2 / 2) (σ ^ 2)) ∧
      Tendsto (fun n => ((start n).prod (draws n)).real {q | ¬ (q.2.2 : ℝ) ≤ min 1 (exp (-energyErr ℓ (K n) n (q.1, q.2.1)))}) atTop
        (𝓝 (2 * Tuning.Phi (σ / 2) - 1)) ∧
      |2 * Tuning.Phi (σ / 2) - 1 - |sin (ϑ / √2)| / (6 * √π) * ℓ ^ 2| ≤ ℓ ^ 6 / 1000 := by
  have hK' := length_lim hK
  have hσ' : (σ : ℝ) ^ 2 = ℓ ^ 4 * (1 / 18 * sin (ϑ / √2) ^ 2) := by rw [hσ]; ring
  have mW : ∀ n, Measurable (energyErr ℓ (K n) n) := fun n => (energyError_meas_neg _ _).comp fullRefresh_meas
  have T : TendstoInDistribution (fun n => energyErr ℓ (K n) n) atTop (id : ℝ → ℝ) (fun n => (start n).prod (stdGaussian (Sp n)))
      (gaussianReal ((σ : ℝ) ^ 2 / 2) (σ ^ 2)) := by
    refine transfer (error_law hℓ hϑ hK' hσ') (fun n => (mW n).aemeasurable) fun n hn => ?_
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    refine (lintegral_map hg (mW n)).trans (((refresh_law (rank_ge hn) (hg.comp (energyError_meas_neg _ _))).trans ?_).trans
      (lintegral_map hg (measurable_err ℓ (K n) n)).symm)
    refine lintegral_congr fun w => ?_
    simp only [Function.comp_apply]
    rw [energy_err (rank_ge hn) hℓ]
  refine ⟨T, ?_, rejection_expansion σ.2 hσ⟩
  -- the probability of an acceptance is the mean of `min{1, e^{-W}}`
  have R := rate_tendsto T
  have mS : ∀ n, MeasurableSet {q : State (Sp n) × (Sp n × unitInterval) | (q.2.2 : ℝ) ≤ min 1 (exp (-energyErr ℓ (K n) n (q.1, q.2.1)))} :=
    fun n => measurableSet_le (by fun_prop) (measurable_const.min ((mW n).comp (by fun_prop)).neg.exp)
  have acc : ∀ n, ((start n).prod (draws n)) {q | (q.2.2 : ℝ) ≤ min 1 (exp (-energyErr ℓ (K n) n (q.1, q.2.1)))} =
      ∫⁻ q, ENNReal.ofReal (min 1 (exp (-energyErr ℓ (K n) n q))) ∂(start n).prod (stdGaussian (Sp n)) := fun n => by
    have ma : Measurable fun q : State (Sp n) × Sp n => ENNReal.ofReal (min 1 (exp (-energyErr ℓ (K n) n q))) :=
      (measurable_const.min (mW n).neg.exp).ennreal_ofReal
    have mi : Measurable ({q : State (Sp n) × (Sp n × unitInterval) | (q.2.2 : ℝ) ≤ min 1 (exp (-energyErr ℓ (K n) n (q.1, q.2.1)))}.indicator
        fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator (mS n)
    have coin : ∀ (z : State (Sp n)) (ξ : Sp n), ∫⁻ U : unitInterval,
        {q : State (Sp n) × (Sp n × unitInterval) | (q.2.2 : ℝ) ≤ min 1 (exp (-energyErr ℓ (K n) n (q.1, q.2.1)))}.indicator
          (fun _ => (1 : ℝ≥0∞)) (z, (ξ, U)) = ENNReal.ofReal (min 1 (exp (-energyErr ℓ (K n) n (z, ξ)))) := fun z ξ => by
      have := lintegral_coin (le_min zero_le_one (exp_pos _).le) (min_le_left 1 (exp (-energyErr ℓ (K n) n (z, ξ)))) 1 0
      rw [mul_one, mul_zero, add_zero] at this
      rw [← this]
      exact lintegral_congr fun U => by simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [← lintegral_indicator_one (mS n)]
    refine (lintegral_prod _ mi.aemeasurable).trans ((lintegral_congr fun z => ?_).trans (lintegral_prod _ ma.aemeasurable).symm)
    refine (lintegral_prod _ (mi.comp measurable_prodMk_left).aemeasurable).trans (lintegral_congr fun ξ => coin z ξ)
  have L : (2 * gaussianReal 0 1 (Set.Iic (-(σ : ℝ) / 2))).toReal = 2 * Tuning.Phi (-(σ / 2)) := by
    rw [ENNReal.toReal_mul, Tuning.Phi, cdf_eq_real, measureReal_def, neg_div]; simp
  have R' := (ENNReal.tendsto_toReal (a := 2 * gaussianReal 0 1 (Set.Iic (-(σ : ℝ) / 2)))
    (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _))).comp R
  rw [L, Phi_reflect] at R'
  have R'' := R'.const_sub 1
  rw [show 1 - 2 * (1 - Tuning.Phi (σ / 2)) = 2 * Tuning.Phi (σ / 2) - 1 by ring] at R''
  refine R''.congr fun n => ?_
  have c := probReal_compl_eq_one_sub (μ := (start n).prod (draws n)) (mS n)
  refine Eq.trans ?_ c.symm
  rw [measureReal_def, acc n]
  rfl

/-- The rounded number of steps `K = ⌊ϑ/h + 1/2⌋` satisfies the condition of both theorems. -/
theorem rounded_length (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) : Tendsto (fun n => (⌊ϑ / stepSize ℓ n + 1 / 2⌋₊ : ℝ) * stepSize ℓ n) atTop (𝓝 ϑ) := by
  have h0 : ∀ n, 0 < stepSize ℓ n := stepSize_pos hℓ
  have lim : Tendsto (stepSize ℓ) atTop (𝓝 0) := by
    have := (EnergyLaw.tt_tendsto.pow 2).const_mul ℓ
    rw [zero_pow two_ne_zero, mul_zero] at this
    exact this.congr fun n => (stepSize_eq ℓ n).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => ϑ - stepSize ℓ n) (h := fun n => ϑ + stepSize ℓ n)
    (by simpa using lim.const_sub ϑ) (by simpa using lim.const_add ϑ) (fun n => ?_) fun n => ?_
  · have f := Nat.lt_floor_add_one (ϑ / stepSize ℓ n + 1 / 2)
    have e : ϑ / stepSize ℓ n * stepSize ℓ n = ϑ := div_mul_cancel₀ _ (h0 n).ne'
    simp only
    nlinarith [h0 n]
  · have f := Nat.floor_le (a := ϑ / stepSize ℓ n + 1 / 2) (by have := h0 n; positivity)
    have e : ϑ / stepSize ℓ n * stepSize ℓ n = ϑ := div_mul_cancel₀ _ (h0 n).ne'
    simp only
    nlinarith [h0 n]

end RTS.TestedLimit
