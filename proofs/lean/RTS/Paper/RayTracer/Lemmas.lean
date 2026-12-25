import RTS.Paper.RayTracer.Algorithm
import RTS.Bias.RadialTargets.RefreshedChainKernel
import RTS.Concentration.FixedStep.StationaryExponentialMoments

/-!
# Lemmas for the proofs of the front files

Nothing in this file is needed to read the statements. It holds what several of the proofs share: a trajectory without partial refreshes in
the units of the archive, its distribution, and the chain on the standard normal target in the units of the archive.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

namespace RTS.Paper.RayTracer

open Sampler (Phase KK DKD Sub moves run unif)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*}

/-- One more step of a trajectory of the archive. -/
theorem moves_last (T : List Sub) (b : ℕ → B) (k : ℕ) : moves T (fun i : Fin (k + 1) => b i) =
    moves T (fun i : Fin k => b i) ++ T.map fun m => (m, b k) := by
  rw [moves, List.ofFn_succ', List.concat_eq_append, List.flatMap_append]
  simp [moves]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The state after `n` steps depends on the random numbers of these steps only. -/
theorem path_congr {S Ω : Type*} (F : S → Ω → S) (z : S) {ω ω' : ℕ → Ω} {n : ℕ} (h : ∀ k < n, ω k = ω' k) :
    path F z ω n = path F z ω' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [path, path, ih fun k hk => h k (by omega), h n (by omega)]

/-- **`k` steps without partial refreshes** in the units of the archive. -/
theorem path_moves (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (s : B → E → E) (w : Phase E) (ω : ℕ → B × E) (k : ℕ) :
    path (pass h 0 s) (ofUnit w) ω k =
      ofUnit (run (fun b y => (dim E - 1)⁻¹ • s b y) (moves (DKD (h * √(dim E))) fun i : Fin k => (ω i).1) w) := by
  induction k with
  | zero => simp [path, moves, run]
  | succ k ih =>
    rw [path, ih, moves_last (DKD (h * √(dim E))) (fun i => (ω i).1) k, Sampler.run_append, pass,
      step_eq hD h0 (s (ω k).1) _ (fun b y => (dim E - 1)⁻¹ • s b y) (ω k).1 fun _ => rfl, refresh_zero h _ _ (speed_ofUnit _)]

variable [MeasurableSpace B]

/-- The first `k` terms of an infinite sequence of independent draws. -/
theorem draws_fin {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (ρ : Measure Ω) [IsProbabilityMeasure ρ] {g : Ω → Ω'}
    (hg : Measurable g) (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ρ).map (fun ω (i : Fin k) => g (ω i)) = Measure.pi fun _ : Fin k => ρ.map g := by
  have : IsProbabilityMeasure (ρ.map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have h1 := (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ρ) (f := fun i : Fin k => (i : ℕ)) Fin.val_injective).trans
    (Measure.infinitePi_eq_pi _)
  have h2 := Measure.pi_map_pi (μ := fun _ : Fin k => ρ) (f := fun _ => g) fun _ => hg.aemeasurable
  rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- **The distribution of a trajectory with a full refresh** and without partial refreshes in the units of the archive. The old velocity `v` does not
matter. -/
theorem trajectory_law (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) {s : B → E → E} (hs : Measurable fun p : B × E => s p.1 p.2)
    (ρ : Measure B) [IsProbabilityMeasure ρ] (x v : E) (k : ℕ) :
    ((stdGaussian E).prod (Measure.infinitePi fun _ : ℕ => ρ.prod (stdGaussian E))).map (fun ω => trajectory true h 0 s k (x, v) ω) =
      ((unif E).prod (Measure.pi fun _ : Fin k => ρ)).map fun p =>
        ofUnit (run (fun b y => (dim E - 1)⁻¹ • s b y) (moves (DKD (h * √(dim E))) p.2) (x, p.1)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e⟩ := SphereMoments.dir_nonempty (E := E)
  have mg : Measurable fun p : E × B => (dim E - 1)⁻¹ • s p.2 p.1 := (hs.comp measurable_swap).const_smul _
  have mΨ : Measurable fun p : Dir E × (Fin k → B) =>
      ofUnit (run (fun b y => (dim E - 1)⁻¹ • s b y) (moves (DKD (h * √(dim E))) p.2) (x, p.1)) :=
    ofUnit_meas.comp ((Sampler.measurable_moves mg (DKD (h * √(dim E))) k).1.comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have m2 : Measurable fun (ω : ℕ → B × E) (i : Fin k) => (ω i).1 := by fun_prop
  have mφ : Measurable (Prod.map (ProductStart.dir e) fun (ω : ℕ → B × E) (i : Fin k) => (ω i).1) := (ProductStart.dir_meas e).prodMap m2
  have law : ((stdGaussian E).prod (Measure.infinitePi fun _ : ℕ => ρ.prod (stdGaussian E))).map
      (Prod.map (ProductStart.dir e) fun (ω : ℕ → B × E) (i : Fin k) => (ω i).1) = (unif E).prod (Measure.pi fun _ : Fin k => ρ) := by
    rw [← Measure.map_prod_map _ _ (ProductStart.dir_meas e) m2, ProductStart.dir_law, draws_fin _ measurable_fst, Measure.map_fst_prod]
    simp
  rw [← law, Measure.map_map mΨ mφ]
  refine Measure.map_congr ?_
  have n0 : ∀ᵐ ξ ∂stdGaussian E, ξ ≠ 0 := by
    rw [← GaussianStart.withDensity_L0]
    exact (withDensity_absolutelyContinuous _ _).ae_le (Measure.ae_ne (volume : Measure E) 0)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae n0] with ω hω
  have f : fullRefresh (x, v) ω.1 = ofUnit (x, ProductStart.dir e ω.1) := by
    refine Prod.ext rfl ?_
    change rescale v ω.1 = √(dim E) • (ProductStart.dir e ω.1 : E)
    rw [rescale, ite_eq_right hω, ProductStart.dir_of e hω, smul_smul, div_eq_mul_inv]
  change path (pass h 0 s) (fullRefresh (x, v) ω.1) ω.2 k = _
  rw [f, path_moves hD h0]
  rfl

theorem trajectory_meas (full : Bool) (h γr : ℝ) {s : B → E → E} (hs : Measurable fun p : B × E => s p.1 p.2) (k : ℕ) :
    Measurable fun q : State E × (E × (ℕ → B × E)) => trajectory full h γr s k q.1 q.2 := by
  have m : Measurable fun q : State E × (E × (ℕ → B × E)) => (if full then fullRefresh q.1 q.2.1 else q.1, q.2.2) := by
    refine Measurable.prodMk ?_ (measurable_snd.comp measurable_snd)
    cases full
    · exact measurable_fst
    · exact fullRefresh_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact (path_meas (pass_meas h γr hs) k).comp m

omit [MeasurableSpace B] in
/-- The distribution after a random map with an independent input is the image under the kernel of the archive. -/
theorem map_prod_ker {X Y Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Θ] (μ : Measure X) [SFinite μ]
    (ν : Measure Θ) [IsProbabilityMeasure ν] {F : X × Θ → Y} (hF : Measurable F) : (μ.prod ν).map F = BiasKernel.ker ν F ∘ₘ μ := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hF, lintegral_prod (fun q => f (F q)) (hf.comp hF).aemeasurable,
    Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
  exact lintegral_congr fun x => (BiasKernel.lintegral_ker hF hf x).symm

/-! ### The potential with the normalizing constant -/

section Normalized

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The function `L` with the constant for which `e^{-L}` has the integral one. -/
noncomputable def normalized (L : E → ℝ) (x : E) : ℝ := L x + log (∫ y, exp (-L y))

theorem gradient_normalized (L : E → ℝ) : gradient (normalized L) = gradient L := by
  funext x
  have : fderiv ℝ (normalized L) x = fderiv ℝ L x := fderiv_add_const (f := L) _
  rw [gradient, gradient, this]

theorem exp_normalized {L : E → ℝ} (h : Integrable fun x => exp (-L x)) (x : E) :
    exp (-normalized L x) = exp (-L x) / ∫ y, exp (-L y) := by
  rw [normalized, neg_add, exp_add, exp_neg (log _), exp_log (integral_exp_pos h), div_eq_mul_inv]

/-- The density of the target. -/
theorem density_normalized {L : E → ℝ} (h : Integrable fun x => exp (-L x)) :
    (volume : Measure E).withDensity (fun x => ENNReal.ofReal (exp (-normalized L x))) = target L := by
  rw [target, Measure.tilted]
  simp only [exp_normalized h]

/-- The equilibrium in the units of the archive. -/
theorem equilibrium_normalized {L : E → ℝ} (h : Integrable fun x => exp (-L x)) :
    equilibrium L = (Sampler.rho (normalized L)).map ofUnit := by
  rw [equilibrium, uniformVelocity_eq, prod_ofUnit, ← density_normalized h]
  rfl

end Normalized

/-! ### The chain on the standard normal target -/

/-- The size `σ` of the errors from their friction. -/
theorem size_of_friction {σ h γn : ℝ} (h0 : 0 < h) (hσ : 0 ≤ σ) (e : noiseFriction σ h = γn) : σ = √(2 * γn / h) := by
  have : 2 * γn / h = σ ^ 2 := by rw [← e, noiseFriction]; field_simp
  rw [this, sqrt_sq hσ]

theorem sq_of_friction {σ h γn : ℝ} (e : noiseFriction σ h = γn) : σ ^ 2 * h = 2 * γn := by rw [← e, noiseFriction]; ring

/-- **Stationary distributions on the standard normal target**, for errors `σ K ζ` with any function `K`. The archive uses the positions `X = x/√D`. -/
theorem stationary_scaled {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (γr σ : ℝ) {K : E → E} (hK : Measurable K) {μ : Measure (State E)} :
    StationaryLaw (pass h γr fun ζ y => -y + σ • K ζ) (normalDraws E) μ ↔ ∃ μ' : Measure (Phase E), IsProbabilityMeasure μ' ∧
      (μ'.prod (normalDraws E)).map (fun q => NoisyStep.step h σ √(dim E) (dim E / (dim E - 1)) √(2 * γr * h / dim E) q.1
        (K q.2.1, q.2.2)) = μ' ∧ μ = μ'.map ofScaled := by
  have mK : Measurable fun p : E × E => -p.2 + σ • K p.1 := by fun_prop
  have mk : Measurable fun q : Phase E × (E × E) => (q.1, (K q.2.1, q.2.2)) := by fun_prop
  have mF : Measurable fun q : Phase E × (E × E) => NoisyStep.step h σ √(dim E) (dim E / (dim E - 1)) √(2 * γr * h / dim E) q.1
      (K q.2.1, q.2.2) := by
    have := (StepMoments.measurable_step (E := E) (h := h) (σ := σ) (d := √(dim E)) (κ := dim E / (dim E - 1))
      (ν := √(2 * γr * h / dim E))).comp mk
    exact this
  exact stationary_iff (ofScaled_emb hD) speed_ofScaled (fun z hz => range_ofScaled hD hz) mF (pass_meas h γr mK)
    (fun z ω => pass_scaled hD h0 γr σ K z ω)

/-- The same for the errors `σ ζ` of the paper. -/
theorem stationary_normal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (γr σ : ℝ) {μ : Measure (State E)} :
    StationaryLaw (pass h γr (noisy (fun y => -y) σ)) (normalDraws E) μ ↔ ∃ μ' : Measure (Phase E), IsProbabilityMeasure μ' ∧
      StepMoments.Stationary h σ √(dim E) (dim E / (dim E - 1)) √(2 * γr * h / dim E) μ' ∧ μ = μ'.map ofScaled :=
  stationary_scaled hD h0 γr σ (K := id) measurable_id

/-- The parameters of the chain satisfy the hypotheses of the archive for `D ≥ 16`. -/
theorem par_of {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hD : 16 ≤ Module.finrank ℝ E) {h σ γr : ℝ} (h0 : 0 < h)
    (hσ : 0 < σ) (gr : 0 ≤ γr) {T : ℝ} (hT : T = 2 * γr * h) :
    StepDrift.Par E h σ T √(dim E) (dim E / (dim E - 1)) √(2 * γr * h / dim E) where
  h0 := h0
  hσ := hσ
  hT := by rw [hT]; positivity
  hd := sqrt_nonneg _
  hD := sq_sqrt (Nat.cast_nonneg _)
  h16 := hD
  hκ := by rw [sq_sqrt (Nat.cast_nonneg _)]
  hν := sqrt_nonneg _
  hνT := by
    have d0 : 0 < dim E := dim_pos (by omega)
    rw [sq_sqrt (by positivity), sq_sqrt d0.le, div_mul_cancel₀ _ d0.ne', hT]; simp

/-- The refresh of the paper in the units of the archive. -/
theorem refresh_level {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hD : 2 ≤ Module.finrank ℝ E) {h γr : ℝ} (h0 : 0 < h)
    (gr : 0 ≤ γr) : √(2 * γr * h / dim E) ^ 2 * √(dim E) ^ 2 = 2 * γr * h := by
  have d0 : 0 < dim E := dim_pos hD
  rw [sq_sqrt (by positivity), sq_sqrt d0.le, div_mul_cancel₀ _ d0.ne']

theorem refresh_factor {x : ℝ} (hx : 0 ≤ x) : 1 - x ≤ 1 / √(1 + 2 * x) := by
  have a : √(1 + 2 * x) ≤ 1 + x := (sqrt_le_sqrt (by nlinarith)).trans_eq (sqrt_sq (by linarith) : √((1 + x) ^ 2) = 1 + x)
  have b : 0 < √(1 + 2 * x) := sqrt_pos.mpr (by linarith)
  rw [le_div_iff₀ b]
  rcases le_total x 1 with h | h
  · nlinarith
  · nlinarith

end RTS.Paper.RayTracer
