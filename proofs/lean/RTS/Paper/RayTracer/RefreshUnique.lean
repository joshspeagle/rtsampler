import RTS.Paper.RayTracer.Endpoints
import RTS.Langevin.FixedDimension.OneStationaryLaw
import RTS.Concentration.UTurn.SquaredCoordinateFlow

/-!
# One stationary distribution at the full refreshes (a step of the proof of `thm:s-refreshes`(ii) in the Online Supplement)

The target is the standard normal distribution, the errors are standard normal with `σ > 0`, and a full refresh starts every trajectory. The positions at
the refreshes are then a chain with at most one stationary distribution, for every step `h > 0`, every number of steps `K ≥ 1` and every `D ≥ 2` (`unique`).
A rotation of a stationary distribution is a stationary distribution, so this distribution is invariant under rotations (`rotation_invariant`).

**Steps of the proof.** Let `x` be the position at a refresh, and let `u_0, …, u_K` be the directions of the trajectory. The next position is
`x + h (u_0/2 + u_1 + ⋯ + u_{K-1} + u_K/2)`. Every kick contains a normal error, so a property that holds almost surely for the directions of the chain also
holds almost surely for independent uniform directions (`FinDNull.ae_noise`). Two different stationary distributions give two disjoint sets of positions that
the chain cannot leave (`FinDAbsorb.two`).
1. The sum of two independent uniform directions has a density. So such a set contains almost every point of some ball (`some_ball`).
2. For every unit vector `v` it contains almost every point of the ball that is shifted by `K h v` (`shift_trajectory`).
3. The vectors `K h v` generate the space, so it contains almost every point of a ball around the origin (`origin_ball`). This holds for both sets, which
   is a contradiction (`meet`).

This file has no definition that a statement of the paper uses. The lengths are in the units of the archive, where the position is divided by `√D`.
-/

open MeasureTheory Measure Real ProbabilityTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.Paper.RayTracer.RefreshUnique

open Sampler
open NoisyStep (nrm nrm_coe)
open StepMoments (NL)
open FinDBase (md stp)
open FinDSum (dr cd_dr measurable_dr ball_of_dirs)
open FinDUniq (pair_sum)
open Existence (rotD rotS)
open CoordPath (seqL cons run)
open CoordDrift (stepK measurable_stepK)
open CoordCycleChain (cycK cycN)

set_option linter.unusedSectionVars false

/-! ### Sets that a random walk with uniform directions does not leave -/

section Walk

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {R W V : E → Prop} {h s t : ℝ} {k : ℕ}

/-- The property `R` holds at `z + t u` for almost every direction `u = a/|a|`. -/
def Around (t : ℝ) (R : E → Prop) (z : E) : Prop := ∀ᵐ a ∂(volume : Measure E), R (z + t • dr a)

theorem around_meas (t : ℝ) (mR : MeasurableSet {z | R z}) : MeasurableSet {z | Around t R z} := by
  have m : Measurable fun w : E × E => w.1 + t • dr w.2 := measurable_fst.add ((measurable_dr.comp measurable_snd).const_smul t)
  exact measurable_measure_prodMk_left (ν := (volume : Measure E)) (m mR.compl) (measurableSet_singleton 0)

theorem iterate_meas (t : ℝ) (mR : MeasurableSet {z | R z}) (k : ℕ) : MeasurableSet {z | ((Around t)^[k] R) z} := by
  induction k with
  | zero => exact mR
  | succ k ih => simp only [Function.iterate_succ_apply']; exact around_meas t ih

/-- The directions in the middle can be fixed. -/
theorem fix_middle (s t : ℝ) (mR : MeasurableSet {z | R z}) (k : ℕ) {x : E} (H : Around s ((Around t)^[k] R) x) : ∃ y, Around s R y := by
  induction k generalizing x with
  | zero => exact ⟨x, H⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at H
    have m : Measurable fun w : E × E => x + s • dr w.1 + t • dr w.2 :=
      (measurable_const.add ((measurable_dr.comp measurable_fst).const_smul s)).add ((measurable_dr.comp measurable_snd).const_smul t)
    have H' : ∀ᵐ b ∂(volume : Measure E), ∀ᵐ a ∂(volume : Measure E), ((Around t)^[k] R) (x + s • dr a + t • dr b) :=
      (Measure.ae_ae_comm (m (iterate_meas t mR k))).mp H
    obtain ⟨b, hb⟩ := H'.exists
    refine ih (x := x + t • dr b) (hb.mono fun a ha => ?_)
    rwa [add_right_comm] at ha

/-- **Two directions fill a ball.** -/
theorem some_ball (hE : 2 ≤ Module.finrank ℝ E) (s0 : s ≠ 0) (t : ℝ) (mR : MeasurableSet {z | R z}) (k : ℕ) {x : E}
    (H : Around s ((Around t)^[k] (Around s R)) x) : ∃ c ρ, 0 < ρ ∧ ∀ᵐ z ∂(volume : Measure E).restrict (ball c ρ), R z := by
  obtain ⟨y, hy⟩ := fix_middle s t (around_meas s mR) k H
  exact ball_of_dirs hE mR s0 hy

/-- **One direction moves the ball** by a vector of the length `|t|`. -/
theorem shift_ball (t : ℝ) (mR : MeasurableSet {z | R z}) {c : E} {ρ ρ' : ℝ} (hQ : ∀ᵐ z ∂(volume : Measure E).restrict (ball c ρ), Around t R z)
    (hρ : ρ' < ρ) {v : E} (hv : ‖v‖ = 1) : ∀ᵐ z ∂(volume : Measure E).restrict (ball (c + t • v) ρ'), R z := by
  have v0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have m1 : Measurable fun w : E × E => w.1 + t • dr w.2 := measurable_fst.add ((measurable_dr.comp measurable_snd).const_smul t)
  have h2 : ∀ᵐ a ∂(volume : Measure E), ∀ᵐ z ∂(volume : Measure E).restrict (ball c ρ), R (z + t • dr a) := (Measure.ae_ae_comm (m1 mR)).mp hQ
  have ev : ∀ᶠ a in 𝓝 v, dist (t • dr a) (t • v) < ρ - ρ' := by
    have c1 : ContinuousAt (fun a : E => t • dr a) v := (cd_dr v0).continuousAt.const_smul t
    have e : t • dr v = t • v := by rw [dr, hv, inv_one, one_smul]
    have := Metric.tendsto_nhds.mp c1 (ρ - ρ') (by linarith)
    simpa only [e] using this
  obtain ⟨a, ha, hd⟩ := (Measure.dense_of_ae h2).inter_nhds_nonempty ev
  have ha : ∀ᵐ z ∂(volume : Measure E).restrict (ball c ρ), R (z + t • dr a) := ha
  have hd : dist (t • dr a) (t • v) < ρ - ρ' := hd
  rw [ae_restrict_iff' measurableSet_ball] at ha
  have h3 : ∀ᵐ z ∂(volume : Measure E), z - t • dr a ∈ ball c ρ → R z := by
    refine (eventually_add_right_iff (volume : Measure E) (t • dr a) (p := fun z => z - t • dr a ∈ ball c ρ → R z)).mp ?_
    filter_upwards [ha] with z hz
    rwa [add_sub_cancel_right]
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [h3] with z hz hzb
  refine hz ?_
  rw [mem_ball] at hzb ⊢
  calc dist (z - t • dr a) c = dist z (c + t • dr a) := by rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    _ ≤ dist z (c + t • v) + dist (c + t • v) (c + t • dr a) := dist_triangle _ _ _
    _ < ρ' + (ρ - ρ') := by
      refine add_lt_add hzb ?_
      rwa [dist_add_left, dist_comm]
    _ = ρ := by ring

/-- `k` directions move the ball by `k t v`. -/
theorem shift_many (t : ℝ) (mR : MeasurableSet {z | R z}) {v : E} (hv : ‖v‖ = 1) (k : ℕ) : ∀ {c : E} {ρ ρ' : ℝ},
    (∀ᵐ z ∂(volume : Measure E).restrict (ball c ρ), ((Around t)^[k] R) z) → ρ' < ρ →
      ∀ᵐ z ∂(volume : Measure E).restrict (ball (c + (k * t) • v) ρ'), R z := by
  induction k with
  | zero =>
    intro c ρ ρ' H hρ
    rw [Nat.cast_zero, zero_mul, zero_smul, add_zero]
    exact ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hρ.le) H
  | succ k ih =>
    intro c ρ ρ' H hρ
    simp only [Function.iterate_succ_apply'] at H
    obtain ⟨ρ₁, r1, r2⟩ := exists_between hρ
    have a := ih (shift_ball t (iterate_meas t mR k) H r2 hv) r1
    have e : c + t • v + (k * t) • v = c + ((k + 1 : ℕ) * t) • v := by rw [add_assoc, ← add_smul]; congr 2; push_cast; ring
    rwa [e] at a

/-- **One trajectory moves the ball** by `(k + 1) h v`. -/
theorem shift_trajectory (mW : MeasurableSet {z | W z}) (H : ∀ x, W x → Around (h / 2) ((Around h)^[k] (Around (h / 2) W)) x) {v : E} (hv : ‖v‖ = 1)
    {c : E} {ρ ρ' : ℝ} (hW : ∀ᵐ z ∂(volume : Measure E).restrict (ball c ρ), W z) (hρ : ρ' < ρ) :
    ∀ᵐ z ∂(volume : Measure E).restrict (ball (c + ((k + 1) * h) • v) ρ'), W z := by
  obtain ⟨ρ₁, r1, r2⟩ := exists_between hρ
  obtain ⟨ρ₂, r3, r4⟩ := exists_between r1
  have a := shift_ball (h / 2) (iterate_meas h (around_meas (h / 2) mW) k) (hW.mono fun z hz => H z hz) r2 hv
  have b := shift_ball (h / 2) mW (shift_many h (around_meas (h / 2) mW) hv k a r4) r3 hv
  have e : c + (h / 2) • v + (k * h) • v + (h / 2) • v = c + ((k + 1) * h) • v := by
    rw [add_assoc, add_assoc, ← add_smul, ← add_smul]; congr 2; ring
  rwa [e] at b

/-- **A set that the walk does not leave contains almost every point of a ball around the origin.** -/
theorem origin_ball (hE : 2 ≤ Module.finrank ℝ E) (h0 : 0 < h) (mW : MeasurableSet {z | W z})
    (H : ∀ x, W x → Around (h / 2) ((Around h)^[k] (Around (h / 2) W)) x) (ne : ∃ x, W x) :
    ∃ ρ, 0 < ρ ∧ ∀ᵐ z ∂(volume : Measure E).restrict (ball (0 : E) ρ), W z := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨c, ρ, ρ0, hc⟩ := some_ball hE (by positivity : h / 2 ≠ 0) h mW k (H x hx)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (k + 1) * h := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; positivity
  -- the vectors that can be added to the center
  let G : AddSubmonoid E :=
    { carrier := {w | ∀ y : E, (∀ ρ' < ρ, ∀ᵐ z ∂(volume : Measure E).restrict (ball y ρ'), W z) →
        ∀ ρ' < ρ, ∀ᵐ z ∂(volume : Measure E).restrict (ball (y + w) ρ'), W z}
      zero_mem' := fun y hy => by rw [add_zero]; exact hy
      add_mem' := fun {a b} ha hb y hy => by
        have := hb _ (ha y hy)
        rwa [add_assoc] at this }
  have unit : ∀ v : E, ‖v‖ = 1 → L • v ∈ G := fun v hv y hy ρ' hρ' => by
    obtain ⟨ρ₁, r1, r2⟩ := exists_between hρ'
    rw [hL]
    exact shift_trajectory mW H hv (hy ρ₁ r2) r1
  have small : ∀ w : E, ‖w‖ ≤ 2 * L → w ∈ G := fun w hw => by
    obtain ⟨v, v', hv, hv', e⟩ := pair_sum hE (d := L⁻¹ • w) (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ L0]; linarith)
    have := G.add_mem (unit v hv) (unit v' hv')
    rwa [← smul_add, e, smul_smul, mul_inv_cancel₀ L0.ne', one_smul] at this
  have all : ∀ w : E, w ∈ G := fun w => by
    obtain ⟨n, hn⟩ := exists_nat_gt (‖w‖ / (2 * L))
    have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    have := G.nsmul_mem (small ((n : ℝ)⁻¹ • w) (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ n0]
      rw [div_lt_iff₀ (by positivity)] at hn
      linarith)) n
    rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ n0.ne', one_smul] at this
  have a := all (-c) c (fun ρ' hρ' => ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hρ'.le) hc) (ρ / 2) (by linarith)
  rw [add_neg_cancel] at a
  exact ⟨ρ / 2, by positivity, a⟩

/-- **Two such sets meet.** -/
theorem meet (hE : 2 ≤ Module.finrank ℝ E) (h0 : 0 < h) (mV : MeasurableSet {z | V z}) (mW : MeasurableSet {z | W z})
    (HV : ∀ x, V x → Around (h / 2) ((Around h)^[k] (Around (h / 2) V)) x) (HW : ∀ x, W x → Around (h / 2) ((Around h)^[k] (Around (h / 2) W)) x)
    (nV : ∃ x, V x) (nW : ∃ x, W x) : ∃ x, V x ∧ W x := by
  obtain ⟨ρ₁, r1, h1⟩ := origin_ball hE h0 mV HV nV
  obtain ⟨ρ₂, r2, h2⟩ := origin_ball hE h0 mW HW nW
  have m0 : 0 < min ρ₁ ρ₂ := lt_min r1 r2
  have k1 := ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (min_le_left ρ₁ ρ₂)) h1
  have k2 := ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (min_le_right ρ₁ ρ₂)) h2
  have nb : (ae ((volume : Measure E).restrict (ball (0 : E) (min ρ₁ ρ₂)))).NeBot := ae_restrict_neBot.mpr (measure_ball_pos _ _ m0).ne'
  exact (k1.and k2).exists

end Walk

/-! ### The chain of the positions at the refreshes -/

section Chain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {h σ d κ : ℝ} {A : Set E}

/-- From the state `s` the position after `j` steps is almost surely in `A`. -/
def Ends (h σ d κ : ℝ) (A : Set E) (j : ℕ) (s : E × Dir E) : Prop :=
  ∀ᵐ ω ∂seqL (NL E), (run (stepK h σ d κ 0 (1 : E →L[ℝ] E)) s ω j).1 ∈ A

/-- After a step the direction is any direction up to a null set. -/
theorem ends_succ (hE : 2 ≤ Module.finrank ℝ E) (τ0 : κ * h * (σ / d) ≠ 0) (u₀ : Dir E) {j : ℕ} {s : E × Dir E} (H : Ends h σ d κ A (j + 1) s) :
    ∀ᵐ a ∂(volume : Measure E), Ends h σ d κ A j (md h s + (h / 2) • (nrm u₀ a : E), nrm u₀ a) := by
  have h1 : ∀ᵐ q ∂(NL E).prod (seqL (NL E)), (run (stepK h σ d κ 0 (1 : E →L[ℝ] E)) s (cons q) (j + 1)).1 ∈ A := by
    refine ae_of_ae_map (p := fun ω => (run (stepK h σ d κ 0 (1 : E →L[ℝ] E)) s ω (j + 1)).1 ∈ A) CoordPath.measurable_cons.aemeasurable ?_
    rw [CoordPath.cons_law]
    exact H
  have h2 : ∀ᵐ w ∂(stdGaussian E).prod (stdGaussian E), Ends h σ d κ A j (stp h (κ * h * (σ / d)) (κ * h) s w.1) := by
    have e : ∀ w : E × E, stepK h σ d κ 0 (1 : E →L[ℝ] E) (s, w) = stp h (κ * h * (σ / d)) (κ * h) s w.1 := fun w => FinDBase.step_eq h σ d κ s _
    refine (Measure.ae_ae_of_ae_prod h1).mono fun w hw => ?_
    refine Eventually.mono hw fun ω hω => ?_
    rwa [run_cons, e] at hω
  have h3 : ∀ᵐ ζ ∂stdGaussian E, Ends h σ d κ A j (stp h (κ * h * (σ / d)) (κ * h) s ζ) :=
    (Measure.ae_ae_of_ae_prod h2).mono fun ζ hζ => hζ.exists.choose_spec
  exact FinDNull.ae_noise hE τ0 (-((κ * h) • md h s)) u₀ s.2 (p := fun u' => Ends h σ d κ A j (md h s + (h / 2) • (u' : E), u')) h3

/-- The remaining steps of a trajectory. -/
theorem around_of_ends (hE : 2 ≤ Module.finrank ℝ E) (τ0 : κ * h * (σ / d) ≠ 0) (u₀ : Dir E) (j : ℕ) : ∀ {z : E},
    (∀ᵐ a ∂(volume : Measure E), Ends h σ d κ A j (z + (h / 2) • (nrm u₀ a : E), nrm u₀ a)) → ((Around h)^[j] (Around (h / 2) fun x => x ∈ A)) z := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  induction j with
  | zero =>
    intro z H
    change ∀ᵐ a ∂(volume : Measure E), z + (h / 2) • dr a ∈ A
    filter_upwards [H, Measure.ae_ne volume (0 : E)] with a ha a0
    obtain ⟨ω, hω⟩ := Eventually.exists ha
    have hω : z + (h / 2) • (nrm u₀ a : E) ∈ A := hω
    rwa [nrm_coe a0] at hω
  | succ j ih =>
    intro z H
    rw [Function.iterate_succ_apply']
    change ∀ᵐ a ∂(volume : Measure E), _
    filter_upwards [H, Measure.ae_ne volume (0 : E)] with a ha a0
    have b := ih (ends_succ hE τ0 u₀ ha)
    have e : md h (z + (h / 2) • (nrm u₀ a : E), nrm u₀ a) = z + h • dr a := by
      rw [md]; simp only
      rw [add_assoc, ← add_smul, add_halves, nrm_coe a0]; rfl
    rwa [e] at b

/-- The normalized vector is the direction of the archive. -/
theorem nrm_eq (u₀ : Dir E) (a : E) : nrm u₀ a = ProductStart.dir u₀ a := by
  by_cases a0 : a = 0
  · refine Subtype.ext ?_
    rw [a0, nrm, dite_eq_left rfl]
    simp [ProductStart.dir]
  · exact Subtype.ext (by rw [nrm_coe a0, ProductStart.dir_of u₀ a0])

/-- **A set of positions that the chain does not leave** is a set that the walk does not leave. -/
theorem stays (hE : 2 ≤ Module.finrank ℝ E) (τ0 : κ * h * (σ / d) ≠ 0) (k : ℕ) {x : E}
    (H : ∀ᵐ w ∂cycN (Measure.dirac ()) E, cycK h σ d κ (1 : E →L[ℝ] E) (fun _ : Unit => k + 1) (x, w) ∈ A) :
    Around (h / 2) ((Around h)^[k] (Around (h / 2) fun x => x ∈ A)) x := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u₀⟩ := SphereMoments.dir_nonempty (E := E)
  have h1 : ∀ᵐ w ∂(unif E).prod (seqL (NL E)), cycK h σ d κ (1 : E →L[ℝ] E) (fun _ : Unit => k + 1) (x, ((), w)) ∈ A := by
    have := Measure.ae_ae_of_ae_prod H
    rwa [ae_dirac_eq] at this
  have h2 : ∀ᵐ u ∂unif E, Ends h σ d κ A (k + 1) (x, u) := Measure.ae_ae_of_ae_prod h1
  have h3 : ∀ᵐ a ∂(volume : Measure E), Ends h σ d κ A (k + 1) (x, nrm u₀ a) := by
    rw [← ProductStart.dir_law u₀] at h2
    have h4 : ∀ᵐ a ∂(volume : Measure E), Ends h σ d κ A (k + 1) (x, ProductStart.dir u₀ a) :=
      FinDNull.ac.ae_le (ae_of_ae_map (ProductStart.dir_meas u₀).aemeasurable h2)
    exact h4.mono fun a ha => by rw [nrm_eq]; exact ha
  change ∀ᵐ a ∂(volume : Measure E), _
  filter_upwards [h3, Measure.ae_ne volume (0 : E)] with a ha a0
  have b := around_of_ends hE τ0 u₀ k (ends_succ hE τ0 u₀ ha)
  have e : md h (x, nrm u₀ a) = x + (h / 2) • dr a := by rw [md]; simp only; rw [nrm_coe a0]; rfl
  rwa [e] at b

end Chain

/-! ### At most one stationary distribution -/

section Law

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {h σ d κ : ℝ}

theorem cyc_meas (K : ℕ) : Measurable (cycK (A := Unit) (E := E) h σ d κ (1 : E →L[ℝ] E) fun _ : Unit => K) :=
  CoordRefreshLimit.measurable_cyc measurable_const

/-- **The positions at the refreshes have at most one stationary distribution.** -/
theorem unique (hE : 2 ≤ Module.finrank ℝ E) (h0 : 0 < h) (τ0 : κ * h * (σ / d) ≠ 0) (k : ℕ) {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : CoordPath.Stat (cycK h σ d κ (1 : E →L[ℝ] E) fun _ : Unit => k + 1) (cycN (Measure.dirac ()) E) μ)
    (hν : CoordPath.Stat (cycK h σ d κ (1 : E →L[ℝ] E) fun _ : Unit => k + 1) (cycN (Measure.dirac ()) E) ν) : μ = ν := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have mc := cyc_meas (E := E) (h := h) (σ := σ) (d := d) (κ := κ) (k + 1)
  let P : Kernel E E := BiasKernel.ker (cycN (Measure.dirac ()) E) (cycK h σ d κ (1 : E →L[ℝ] E) fun _ : Unit => k + 1)
  have mP : IsMarkovKernel P := BiasKernel.markov_ker mc
  -- a stationary distribution of the chain is a stationary distribution of its kernel
  have inv : ∀ {ρ : Measure E} [IsProbabilityMeasure ρ],
      CoordPath.Stat (cycK h σ d κ (1 : E →L[ℝ] E) fun _ : Unit => k + 1) (cycN (Measure.dirac ()) E) ρ → P ∘ₘ ρ = ρ := fun {ρ} _ st => by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [Measure.lintegral_bind P.measurable.aemeasurable hf.aemeasurable]
    calc ∫⁻ x, ∫⁻ y, f y ∂P x ∂ρ = ∫⁻ x, CoordPath.Op (cycK h σ d κ (1 : E →L[ℝ] E) fun _ : Unit => k + 1) (cycN (Measure.dirac ()) E) f x ∂ρ :=
          lintegral_congr fun x => BiasKernel.lintegral_ker mc hf x
      _ = ∫⁻ x, f x ∂ρ := (st.lint mc hf).symm
  by_contra ne
  obtain ⟨A, B, mA, mB, nA, nB, dis, sA, sB⟩ := FinDAbsorb.two (P := P) (inv hμ) (inv hν) ne
  -- both sets are not left by the walk
  have H : ∀ {C : Set E}, MeasurableSet C → (∀ s ∈ C, P s Cᶜ = 0) → ∀ x, x ∈ C → Around (h / 2) ((Around h)^[k] (Around (h / 2) fun x => x ∈ C)) x :=
    fun {C} mC sC x hx => by
      refine stays hE τ0 k ?_
      have m1 : Measurable fun w : Unit × (Dir E × (ℕ → E × E)) => cycK h σ d κ (1 : E →L[ℝ] E) (fun _ : Unit => k + 1) (x, w) := mc.comp measurable_prodMk_left
      have a := sC x hx
      rw [show P x = _ from BiasKernel.ker_apply mc x, Measure.map_apply m1 mC.compl] at a
      exact a
  obtain ⟨x, h1, h2⟩ := meet hE h0 (V := fun x => x ∈ A) (W := fun x => x ∈ B) mA mB (H mA sA) (H mB sB) nA nB
  have : x ∈ A ∩ B := ⟨h1, h2⟩
  rw [dis] at this
  exact this

/-- A trajectory from rotated values is the rotated trajectory. -/
theorem run_rot (g : E ≃ₗᵢ[ℝ] E) (s : E × Dir E) (ω : ℕ → E × E) (K : ℕ) :
    run (stepK h σ d κ 0 (1 : E →L[ℝ] E)) (rotS g s) (fun n => Prod.map g g (ω n)) K = rotS g (run (stepK h σ d κ 0 (1 : E →L[ℝ] E)) s ω K) := by
  have e : ∀ (s : E × Dir E) (w : E × E), stepK h σ d κ 0 (1 : E →L[ℝ] E) (s, w) = NoisyStep.step h σ d κ 0 s w := fun s w => rfl
  induction K with
  | zero => rfl
  | succ K ih =>
    change stepK h σ d κ 0 (1 : E →L[ℝ] E) (run _ (rotS g s) _ K, Prod.map g g (ω K)) = rotS g (stepK h σ d κ 0 (1 : E →L[ℝ] E) (run _ s ω K, ω K))
    rw [ih, e, e]
    exact Existence.step_rot g h σ d κ 0 _ (ω K)

/-- The draws of a trajectory have a distribution that is invariant under rotations. -/
theorem draws_rot [Nontrivial E] (g : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (Prod.map id (Prod.map (rotD g) fun (ω : ℕ → E × E) n => Prod.map g g (ω n))) (cycN (Measure.dirac ()) E) (cycN (Measure.dirac ()) E) := by
  have mg : Measurable (Prod.map g g : E × E → E × E) := g.continuous.measurable.prodMap g.continuous.measurable
  have mr : Measurable (rotD g : Dir E → Dir E) := (g.continuous.comp continuous_subtypeVal).measurable.subtype_mk
  have a : MeasurePreserving (rotD g) (unif E) (unif E) := ⟨mr, LargeSquare.unif_rot g⟩
  have b : MeasurePreserving (fun (ω : ℕ → E × E) n => Prod.map g g (ω n)) (seqL (NL E)) (seqL (NL E)) := by
    refine ⟨measurable_pi_iff.mpr fun n => mg.comp (measurable_pi_apply n), ?_⟩
    rw [seqL, Measure.infinitePi_map_pi (fun _ => NL E) (fun _ => mg)]
    simp only [(TextNoiseSym.noise_inv g).map_eq]
  exact (MeasurePreserving.id _).prod (a.prod b)

/-- **A stationary distribution of the positions at the refreshes is invariant under rotations.** -/
theorem rotation_invariant (hE : 2 ≤ Module.finrank ℝ E) (h0 : 0 < h) (τ0 : κ * h * (σ / d) ≠ 0) (k : ℕ) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : CoordPath.Stat (cycK h σ d κ (1 : E →L[ℝ] E) fun _ : Unit => k + 1) (cycN (Measure.dirac ()) E) μ) (g : E ≃ₗᵢ[ℝ] E) : μ.map g = μ := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have mc := cyc_meas (E := E) (h := h) (σ := σ) (d := d) (κ := κ) (k + 1)
  have mg : Measurable (g : E → E) := g.continuous.measurable
  have p1 : IsProbabilityMeasure (μ.map g) := (Measure.isProbabilityMeasure_map_iff mg.aemeasurable).mpr inferInstance
  refine unique hE h0 τ0 k ?_ hμ
  -- the distribution of the next position from a rotated start
  have pr : MeasurePreserving (Prod.map g (Prod.map id (Prod.map (rotD g) fun (ω : ℕ → E × E) n => Prod.map g g (ω n))))
      (μ.prod (cycN (Measure.dirac ()) E)) ((μ.map g).prod (cycN (Measure.dirac ()) E)) := (MeasurePreserving.mk mg rfl).prod (draws_rot g)
  have e : (cycK h σ d κ (1 : E →L[ℝ] E) fun _ : Unit => k + 1) ∘ (Prod.map g (Prod.map id (Prod.map (rotD g) fun (ω : ℕ → E × E) n => Prod.map g g (ω n)))) =
      g ∘ (cycK h σ d κ (1 : E →L[ℝ] E) fun _ : Unit => k + 1) := by
    funext p
    exact congrArg Prod.fst (run_rot g (p.1, p.2.2.1) p.2.2.2 (k + 1))
  rw [CoordPath.Stat, CoordPath.law, ← pr.map_eq, Measure.map_map mc pr.measurable, e, ← Measure.map_map mg mc]
  exact congrArg (Measure.map g) hμ

end Law

end RTS.Paper.RayTracer.RefreshUnique
