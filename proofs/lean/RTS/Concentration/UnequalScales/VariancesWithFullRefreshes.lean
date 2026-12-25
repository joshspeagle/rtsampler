import RTS.Concentration.UnequalScales.BiasOfTheSteps
import RTS.Concentration.UnequalScales.ExactStepFixedPoint

/-!
# Variances with full refreshes and exact scores (paper on constant-speed samplers, online appendix, `sec:f-full`)

The target is normal with independent coordinates, which belong to finitely many groups. The coordinates of the group `g` have the variance `1/ω_g²`, and
their fraction tends to `p_g`. The sampler uses exact scores, and every trajectory starts with a full refresh of the velocity. The numbers of steps of the
trajectories are arbitrary. The main theorem `variances` gives numbers `A_g` in closed form. If the sampler starts with independent normal coordinates of the
variances `A_g`, then the variance of a coordinate of the group `g` after any number of trajectories tends to `A_g` as the dimension tends to infinity.
Moreover `ω_g² A_g = 1 + h² (G/12 - ω_g²/4)` up to `(G h²)²/100`, where `G = Σ p ω²`.

* `ride`, `states`: one trajectory, and the states of the sampler.
* `states_size`, `states_map`: the size of the states, and the isometries that commute with the sampler.
* `small_refresh`, `small_step`, `small_states`: in the limit the averages over the groups stay at the fixed point of `ExactStepFixedPoint.lean`.
* `two_scales`: an example.
-/

open Filter Topology Set Real MeasureTheory ProbabilityTheory
open scoped ENNReal Gradient
open RTS.CoordProb RTS.CoordPath

namespace RTS.FullRefreshScales

open UnequalScales

/-! ### The sampler -/

section paths

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **One trajectory**: a full refresh `v ← √D ξ/|ξ|` and then `K` steps with the exact score `s`. -/
noncomputable def ride (h : ℝ) (s : E → E) (K : ℕ) (z : State E) (ξ : E) : State E := (step h s)^[K] (z.1, rescale z.2 ξ)

/-- **The states of the sampler.** The state after `n` trajectories with the numbers of steps `K 0, K 1, …`. -/
noncomputable def states (h : ℝ) (s : E → E) (K : ℕ → ℕ) (z : State E) (ξ : ℕ → E) : ℕ → State E
  | 0 => z
  | n + 1 => ride h s (K n) (states h s K z ξ n) (ξ n)

theorem states_shift (h : ℝ) (s : E → E) (K : ℕ → ℕ) (z : State E) (ξ : ℕ → E) (n : ℕ) :
    states h s K z ξ (n + 1) = states h s (fun k => K (k + 1)) (ride h s (K 0) z (ξ 0)) (fun k => ξ (k + 1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ride h s (K (n + 1)) (states h s K z ξ (n + 1)) (ξ (n + 1)) = _
    rw [ih]; rfl

/-- `k` steps keep the speed `√D`, and they move the position by at most `k h √D`. -/
theorem steps_size (dE : 0 < dim E) {h : ℝ} (h0 : 0 ≤ h) (s : E → E) (z : State E) (hz : ‖z.2‖ = √(dim E)) (k : ℕ) :
    ‖((step h s)^[k] z).2‖ = √(dim E) ∧ ‖((step h s)^[k] z).1‖ ≤ ‖z.1‖ + k * (h * √(dim E)) := by
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨y, hy⟩ : ∃ y, y = (step h s)^[k] z := ⟨_, rfl⟩
    rw [← hy] at ih ⊢
    have t := norm_turn h (s (mid h y)) dE ih.1
    have h2 : 0 ≤ h / 2 := by linarith
    refine ⟨t, ?_⟩
    have a : ‖(step h s y).1‖ ≤ ‖y.1‖ + h * √(dim E) := by
      change ‖y.1 + (h / 2) • y.2 + (h / 2) • turn h y.2 (s (mid h y))‖ ≤ _
      calc _ ≤ ‖y.1‖ + ‖(h / 2) • y.2‖ + ‖(h / 2) • turn h y.2 (s (mid h y))‖ := norm_add₃_le
        _ = _ := by rw [norm_smul, norm_smul, ih.1, t, norm_of_nonneg h2]; ring
    refine a.trans ?_
    push_cast
    linarith [ih.2]

theorem states_size (dE : 0 < dim E) {h : ℝ} (h0 : 0 ≤ h) (s : E → E) (K : ℕ → ℕ) (z : State E) (ξ : ℕ → E) (hz : ‖z.2‖ = √(dim E)) (n : ℕ) :
    ‖(states h s K z ξ n).2‖ = √(dim E) ∧ ‖(states h s K z ξ n).1‖ ≤ ‖z.1‖ + (∑ k ∈ Finset.range n, (K k : ℝ)) * (h * √(dim E)) := by
  induction n with
  | zero => simp [states, hz]
  | succ n ih =>
    have r := norm_rescale (v := (states h s K z ξ n).2) (ξ n) ih.1
    obtain ⟨a, b⟩ := steps_size dE h0 s ((states h s K z ξ n).1, rescale (states h s K z ξ n).2 (ξ n)) r (K n)
    have b' : ‖(states h s K z ξ (n + 1)).1‖ ≤ ‖(states h s K z ξ n).1‖ + K n * (h * √(dim E)) := b
    refine ⟨a, b'.trans ?_⟩
    rw [Finset.sum_range_succ, add_mul]
    linarith [ih.2]

/-- The sampler commutes with every isometry that commutes with the score. -/
theorem states_map (T : E ≃ₗᵢ[ℝ] E) {s : E → E} (hs : ∀ x, s (T x) = T (s x)) (h : ℝ) (K : ℕ → ℕ) (z : State E) (ξ : ℕ → E) (n : ℕ) :
    states h s K (Prod.map T T z) (fun k => T (ξ k)) n = Prod.map T T (states h s K z ξ n) := by
  have one : ∀ z : State E, step h s (Prod.map T T z) = Prod.map T T (step h s z) := fun z => by
    have a : mid h (Prod.map T T z) = T (mid h z) := by change T z.1 + (h / 2) • T z.2 = T (z.1 + (h / 2) • z.2); rw [map_add, map_smul]
    change (mid h (Prod.map T T z) + (h / 2) • turn h (T z.2) (s (mid h (Prod.map T T z))), turn h (T z.2) (s (mid h (Prod.map T T z)))) =
      (T (mid h z + (h / 2) • turn h z.2 (s (mid h z))), T (turn h z.2 (s (mid h z))))
    rw [a, hs, turn_map, map_add, map_smul]
  have it : ∀ (k : ℕ) (z : State E), (step h s)^[k] (Prod.map T T z) = Prod.map T T ((step h s)^[k] z) := fun k z =>
    ((Function.Semiconj.iterate_right (f := Prod.map T T) (ga := step h s) (gb := step h s) (fun z => (one z).symm) k) z).symm
  induction n with
  | zero => rfl
  | succ n ih =>
    change ride h s (K n) (states h s K (Prod.map T T z) (fun k => T (ξ k)) n) (T (ξ n)) = _
    rw [ih]
    change (step h s)^[K n] (T (states h s K z ξ n).1, rescale (T (states h s K z ξ n).2) (T (ξ n))) = _
    rw [rescale_map]
    exact it (K n) ((states h s K z ξ n).1, rescale (states h s K z ξ n).2 (ξ n))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ride_meas {s : E → E} (hs : Measurable s) (h : ℝ) (K : ℕ) : Measurable fun q : State E × E => ride h s K q.1 q.2 := by
  have e : ∀ z : State E, step h (noisy s 0 0) z = step h s z := fun z => by
    have : noisy s 0 (0 : E) = s := by funext y; simp [noisy]
    rw [this]
  have a : Measurable (step h s) := by
    have c : Measurable fun z : State E => step h (noisy s 0 0) z :=
      (step_meas h 0 hs).comp (measurable_id.prodMk measurable_const : Measurable fun z : State E => (z, (0 : E)))
    rwa [show (fun z : State E => step h (noisy s 0 0) z) = step h s from funext e] at c
  have b : Measurable fun q : State E × E => (q.1.1, rescale q.1.2 q.2) := by
    have := rescale_meas.comp (by fun_prop : Measurable fun q : State E × E => (q.1.2, q.2))
    exact (by fun_prop : Measurable fun q : State E × E => q.1.1).prodMk this
  exact (a.iterate K).comp b

theorem states_meas {s : E → E} (hs : Measurable s) (h : ℝ) (K : ℕ → ℕ) (n : ℕ) :
    Measurable fun q : State E × (ℕ → E) => states h s K q.1 q.2 n := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih => exact (ride_meas hs h (K n)).comp (ih.prodMk ((measurable_pi_apply n).comp measurable_snd))

end paths

/-! ### The averages over the groups stay at the fixed point -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : Groups ι} {J : Type*} {l : Filter J} {D : J → ℕ} {grp : ∀ j, Fin (D j) → ι}

theorem small_of_ae {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)] {P : ∀ j, Measure (Ω j)} {F : Type*} [SeminormedAddCommGroup F] {X Y : ∀ j, Ω j → F}
    (h : Small l P X) (e : ∀ᶠ j in l, ∀ᵐ ω ∂P j, X j ω = Y j ω) : Small l P Y := fun ε hε =>
  (h ε hε).congr' (e.mono fun j hj => measure_congr (Filter.eventuallyEqSet_iff.mpr (hj.mono fun ω hω => by
    change ε ≤ ‖X j ω‖ ↔ ε ≤ ‖Y j ω‖; rw [hω])))

omit [DecidableEq ι] in
theorem startFun_cont_one (m : Groups ι) (a : ι → ℝ) : ContinuousAt (startFun fun _ : ι => (1 : ℝ)) (a, fun _ => 0, m.p) ∧
    startFun (fun _ : ι => (1 : ℝ)) (a, fun _ => 0, m.p) = (a, fun _ => 0, m.p) := by
  have s : Continuous fun q : Moments ι => ∑ k, q.2.2 k := by fun_prop
  have s1 : ∑ k, (a, (fun _ => 0 : ι → ℝ), m.p).2.2 k = 1 := m.p_sum
  have r : ContinuousAt (fun q : Moments ι => (√(∑ k, q.2.2 k))⁻¹) (a, fun _ => 0, m.p) := s.sqrt.continuousAt.inv₀ (by rw [s1]; simp)
  have r' : ContinuousAt (fun q : Moments ι => (∑ k, q.2.2 k)⁻¹) (a, fun _ => 0, m.p) := s.continuousAt.inv₀ (by rw [s1]; simp)
  constructor
  · unfold startFun
    refine (by fun_prop : Continuous fun q : Moments ι => fun g => q.1 g / 1).continuousAt.prodMk
      (ContinuousAt.prodMk (continuousAt_pi.mpr fun g => ?_) (continuousAt_pi.mpr fun g => ?_))
    · exact r.mul (by fun_prop : Continuous fun q : Moments ι => q.2.1 g / √1).continuousAt
    · exact r'.mul (by fun_prop : Continuous fun q : Moments ι => q.2.2 g).continuousAt
  · refine Prod.ext (funext fun g => ?_) (Prod.ext (funext fun g => ?_) (funext fun g => ?_))
    · simp [startFun]
    · simp [startFun]
    · change (∑ k, m.p k)⁻¹ * m.p g = m.p g; rw [m.p_sum]; simp

set_option maxHeartbeats 1000000 in
/-- The averages of the position and an independent normal vector. -/
theorem small_pair (H : Fractions m l D grp) {μ : ∀ j, Measure (State (V (D j)))} [∀ j, IsProbabilityMeasure (μ j)] {a : ι → ℝ}
    (hμ : Small l μ fun j s => mo (grp j) s - (a, fun _ => 0, m.p)) :
    Small l (fun j => (μ j).prod (stdGaussian (V (D j)))) fun j q => mo (grp j) (q.1.1, q.2) - (a, fun _ => 0, m.p) := by
  have hx : ∀ g, Small l μ fun j s => av (grp j) s.1 s.1 g - a g := fun g =>
    hμ.of_le (.of_forall fun j s => (norm_le_pi_norm (f := (mo (grp j) s - (a, fun _ => 0, m.p)).1) g).trans (norm_fst_le _))
  have a' : Small l (fun j => (μ j).prod (stdGaussian (V (D j)))) fun j q => av (grp j) q.1.1 q.1.1 - a :=
    small_pi fun g => small_fst (β := fun j => stdGaussian (V (D j))) (hx g)
  have b' : Small l (fun j => (μ j).prod (stdGaussian (V (D j)))) fun j q => av (grp j) q.1.1 q.2 := small_pi fun g =>
    small_products H.dim (T := fun j => State (V (D j))) (U := fun j s => s.1) (fun j => measurable_fst) g (tight_of_small (hx g))
  have c' : Small l (fun j => (μ j).prod (stdGaussian (V (D j)))) fun j q => av (grp j) q.2 q.2 - m.p :=
    small_pi fun g => small_snd (α := μ) (small_squares H.dim g (H.frac g))
  refine (small_prodMk a' (small_prodMk b' c')).of_le (.of_forall fun j q => ?_)
  have e : mo (grp j) (q.1.1, q.2) - (a, fun _ => 0, m.p) = (av (grp j) q.1.1 q.1.1 - a, av (grp j) q.1.1 q.2, av (grp j) q.2 q.2 - m.p) :=
    Prod.ext rfl (Prod.ext (sub_zero _) rfl)
  rw [e]

/-- The averages after a full refresh are a function of the averages of the position and the new normal vector. -/
theorem mo_refresh {d : ℕ} (hd : 0 < d) (gr : Fin d → ι) (μ : Measure (State (V d))) [SFinite μ] :
    ∀ᵐ q ∂μ.prod (stdGaussian (V d)), startFun (fun _ => (1 : ℝ)) (mo gr (q.1.1, q.2)) = mo gr (q.1.1, rescale q.1.2 q.2) := by
  have nt : Nontrivial (V d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hd)
  have ne : ∀ᵐ ξ ∂stdGaussian (V d), ξ ≠ 0 := by
    rw [← GaussianStart.withDensity_L0]
    exact (withDensity_absolutelyContinuous _ _).ae_le (Measure.ae_ne (volume : Measure (V d)) 0)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ne] with q hq
  have e : startMap (fun _ => (1 : ℝ)) gr (q.1.1, q.2) = (q.1.1, rescale q.1.2 q.2) := by
    refine Prod.ext ?_ ?_
    · change scale (fun _ => (1 : ℝ)) gr q.1.1 = q.1.1; ext i; simp [scale]
    · change √(dim (V d)) • ‖q.2‖⁻¹ • q.2 = rescale q.1.2 q.2
      rw [rescale, ite_eq_right hq, smul_smul, div_eq_mul_inv]
  rw [← e, mo_start (fun _ => one_pos) hd]

set_option maxHeartbeats 1000000 in
/-- **A full refresh.** If the averages of the state converge to `(a, 0, p)`, then so do the averages after a full refresh. -/
theorem small_refresh (H : Fractions m l D grp) {μ : ∀ j, Measure (State (V (D j)))} [∀ j, IsProbabilityMeasure (μ j)] {a : ι → ℝ}
    (hμ : Small l μ fun j s => mo (grp j) s - (a, fun _ => 0, m.p)) :
    Small l (fun j => (μ j).prod (stdGaussian (V (D j)))) fun j q => mo (grp j) (q.1.1, rescale q.1.2 q.2) - (a, fun _ => 0, m.p) := by
  have c := (small_pair H hμ).cont (startFun_cont_one m a).1
  rw [(startFun_cont_one m a).2] at c
  exact small_of_ae c ((H.dim.eventually_gt_atTop 0).mono fun j hj => (mo_refresh hj (grp j) (μ j)).mono fun q hq => by rw [hq])

section fixed

variable {h δ : ℝ} (hn : m.γn = 0) (h0 : 0 < h) (hδ : 0 < δ) (e : 2 * δ * sinh (δ / 2) = h ^ 2 * (∑ g, m.p g * m.l g) * cosh (δ / 2))
  (H : Fractions m l D grp)
include hn h0 hδ e H

/-- **A step.** If the averages of a state converge to the fixed point, then so do the averages after a step. -/
theorem small_step {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)] {P : ∀ j, Measure (Ω j)} {Z : ∀ j, Ω j → State (V (D j))}
    (hZ : Small l P fun j ω => mo (grp j) (Z j ω) - rest m h (cothHalf δ)) :
    Small l P fun j ω => mo (grp j) (step h (score m.l (grp j)) (Z j ω)) - rest m h (cothHalf δ) := by
  have a : Small l P fun j _ => (D j : ℝ) / (D j - 1) - 1 := small_det (tendsto_ratio H)
  have k0 : Small l P fun j ω => (((D j : ℝ) / (D j - 1), mo (grp j) (Z j ω)) : ℝ × Moments ι) - (1, rest m h (cothHalf δ)) := small_prodMk a hZ
  have k := k0.cont (stepFun_cont hn hδ e)
  rw [(stepFun_rest hn hδ e).2] at k
  exact k.of_le ((H.dim.eventually_ge_atTop 2).mono fun j hj ω => by rw [mo_step hj h0])

theorem small_ride (K : ℕ) {μ : ∀ j, Measure (State (V (D j)))} [∀ j, IsProbabilityMeasure (μ j)]
    (hμ : Small l μ fun j s => mo (grp j) s - rest m h (cothHalf δ)) :
    Small l (fun j => law (fun q => ride h (score m.l (grp j)) K q.1 q.2) (stdGaussian (V (D j))) (μ j)) fun j s => mo (grp j) s - rest m h (cothHalf δ) := by
  have k : ∀ K : ℕ, Small l (fun j => (μ j).prod (stdGaussian (V (D j)))) fun j q =>
      mo (grp j) (ride h (score m.l (grp j)) K q.1 q.2) - rest m h (cothHalf δ) := fun K => by
    induction K with
    | zero => exact small_refresh H hμ
    | succ K ih =>
      refine (small_step hn h0 hδ e H ih).of_le (.of_forall fun j q => ?_)
      rw [ride, Function.iterate_succ_apply']; rfl
  exact small_map (P := fun j => (μ j).prod (stdGaussian (V (D j)))) (T := fun j q => ride h (score m.l (grp j)) K q.1 q.2)
    (X := fun j (s : State (V (D j))) => mo (grp j) s - rest m h (cothHalf δ)) (fun j => ride_meas (score_meas m.l (grp j)) h K)
    (fun j => ((mo_meas (grp j)).sub_const _).norm) (k K)

/-- **The averages after any number of trajectories.** -/
theorem small_states (n : ℕ) : ∀ (K : ℕ → ℕ) (μ : ∀ j, Measure (State (V (D j)))), (∀ j, IsProbabilityMeasure (μ j)) →
    (Small l μ fun j s => mo (grp j) s - rest m h (cothHalf δ)) → Small l (fun j => runLaw (μ j) (stdGaussian (V (D j)))) fun j q =>
      mo (grp j) (states h (score m.l (grp j)) K q.1 q.2 n) - rest m h (cothHalf δ) := by
  induction n with
  | zero =>
    intro K μ p hμ
    exact small_fst (β := fun j => Measure.infinitePi fun _ : ℕ => stdGaussian (V (D j))) hμ
  | succ n ih =>
    intro K μ p hμ
    have mR := fun j => ride_meas (score_meas m.l (grp j)) h (K 0)
    have k := ih (fun k => K (k + 1)) _ (fun j => prob_law (μ := μ j) (N := stdGaussian (V (D j))) (mR j)) (small_ride hn h0 hδ e H (K 0) hμ)
    have c := Small.comp (Ω := fun j => State (V (D j)) × (ℕ → V (D j))) (P := fun j => runLaw (μ j) (stdGaussian (V (D j)))) k
      (T := fun j => adv fun q => ride h (score m.l (grp j)) (K 0) q.1 q.2) (fun j => measurable_adv (mR j)) (.of_forall fun j => adv_law (mR j))
    refine c.of_le (.of_forall fun j q => ?_)
    rw [states_shift]; rfl

end fixed

/-! ### The variance of a coordinate -/

section variance

variable {d : ℕ} {gr : Fin d → ι}

omit [DecidableEq ι] in
/-- The second moment of `|x_n|²/D` has a bound that does not depend on the dimension. -/
theorem second_moment (a : Groups ι) (hd : 0 < d) {h : ℝ} (h0 : 0 ≤ h) (s : V d → V d) (K : ℕ → ℕ) (n : ℕ) :
    ∫⁻ q, ENNReal.ofReal ((‖(states h s K q.1 q.2 n).1‖ ^ 2 / d) ^ 2) ∂runLaw (startLaw a.l gr) (stdGaussian (V d)) ≤
      ENNReal.ofReal (8 * (3 * (∑ g, 1 / a.l g) ^ 2) + 8 * ((∑ k ∈ Finset.range n, (K k : ℝ)) * h) ^ 4) := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have dm : dim (V d) = d := by simp [dim]
  have dE : 0 < dim (V d) := by rw [dm]; exact d0
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (∑ k ∈ Finset.range n, (K k : ℝ)) * h := ⟨_, rfl⟩
  rw [← hN, runLaw]
  have sp : ∀ᵐ q ∂(startLaw a.l gr).prod (Measure.infinitePi fun _ : ℕ => stdGaussian (V d)), ‖q.1.2‖ = √(dim (V d)) :=
    Measure.quasiMeasurePreserving_fst.ae (state_size a h hd h0 gr 0).1
  calc _ ≤ ∫⁻ q, (ENNReal.ofReal 8 * ENNReal.ofReal ((‖q.1.1‖ ^ 2 / d) ^ 2) + ENNReal.ofReal (8 * N ^ 4))
          ∂(startLaw a.l gr).prod (Measure.infinitePi fun _ : ℕ => stdGaussian (V d)) := by
        refine lintegral_mono_ae (sp.mono fun q hq => ?_)
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        obtain ⟨-, b⟩ := states_size dE h0 s K q.1 q.2 hq n
        rw [dm, ← mul_assoc, ← hN] at b
        have s0 := sq_sqrt d0.le
        have b2 : ‖(states h s K q.1 q.2 n).1‖ ^ 2 ≤ 2 * ‖q.1.1‖ ^ 2 + 2 * N ^ 2 * d := by
          calc _ ≤ (‖q.1.1‖ + N * √d) ^ 2 := by gcongr
            _ ≤ 2 * ‖q.1.1‖ ^ 2 + 2 * (N * √d) ^ 2 := by nlinarith [sq_nonneg (‖q.1.1‖ - N * √d)]
            _ = _ := by rw [mul_pow, s0]; ring
        have c : ‖(states h s K q.1 q.2 n).1‖ ^ 2 / d ≤ 2 * (‖q.1.1‖ ^ 2 / d) + 2 * N ^ 2 := by
          calc _ ≤ (2 * ‖q.1.1‖ ^ 2 + 2 * N ^ 2 * d) / d := by gcongr
            _ = _ := by field_simp
        calc _ ≤ (2 * (‖q.1.1‖ ^ 2 / d) + 2 * N ^ 2) ^ 2 := by gcongr
          _ ≤ _ := by nlinarith [sq_nonneg (‖q.1.1‖ ^ 2 / d - N ^ 2)]
    _ = ENNReal.ofReal 8 * ∫⁻ z, ENNReal.ofReal ((‖z.1‖ ^ 2 / d) ^ 2) ∂startLaw a.l gr + ENNReal.ofReal (8 * N ^ 4) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ (by fun_prop),
          measurePreserving_fst.lintegral_comp (f := fun z : State (V d) => ENNReal.ofReal ((‖z.1‖ ^ 2 / d) ^ 2)) (by fun_prop)]
    _ ≤ ENNReal.ofReal 8 * ENNReal.ofReal (3 * (∑ g, 1 / a.l g) ^ 2) + ENNReal.ofReal (8 * N ^ 4) := by gcongr; exact start_size a hd gr
    _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]

omit [Fintype ι] in
/-- For a distribution with the symmetries of the sampler, the variance of a coordinate times the fraction of its group is the mean of the group average. -/
theorem variance_sym {μ : Measure (State (V d))} [IsProbabilityMeasure μ] (hμ : ∀ T, Sym gr T → μ.map (Prod.map T T) = μ)
    (int : ∀ k, Integrable (fun z : State (V d) => z.1 k * z.1 k) μ) {i : Fin d} {g : ι} (hg : gr i = g) :
    Var[fun z : State (V d) => z.1 i; μ] * (((Finset.univ.filter fun k => gr k = g).card : ℝ) / d) = ∫ z, av gr z.1 z.1 g ∂μ := by
  have mi : ∀ k : Fin d, Measurable fun z : State (V d) => z.1 k := fun k => by fun_prop
  have inv : ∀ (T : V d ≃ₗᵢ[ℝ] V d) (_ : Sym gr T) (f : State (V d) → ℝ) (_ : Measurable f), ∫ z, f z ∂μ = ∫ z, f (T z.1, T z.2) ∂μ := fun T hT f hf => by
    have mT : Measurable T := T.continuous.measurable
    conv_lhs => rw [← hμ T hT, integral_map (mT.prodMap mT).aemeasurable hf.aestronglyMeasurable]
    rfl
  have mean : ∫ z, z.1 i ∂μ = 0 := by
    have := inv _ (sym_neg gr) _ (mi i)
    simp only [LinearIsometryEquiv.coe_neg, PiLp.neg_apply, integral_neg] at this
    linarith
  have sw : ∀ k, gr k = g → ∫ z, z.1 k * z.1 k ∂μ = ∫ z, z.1 i * z.1 i ∂μ := fun k hk => by
    have e : ∀ x : V d, LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i k) x k = x i := fun x => by
      change x ((Equiv.swap i k).symm k) = x i; rw [Equiv.symm_swap, Equiv.swap_apply_right]
    have := inv _ (sym_swap (hg.trans hk.symm)) _ ((mi k).mul (mi k))
    simp only [Pi.mul_apply, e] at this
    exact this
  rw [variance_of_integral_eq_zero (mi i).aemeasurable mean]
  unfold av
  rw [integral_div, integral_finsetSum _ fun k _ => ?_]
  · have : ∀ k, ∫ z : State (V d), (if gr k = g then z.1 k * z.1 k else 0) ∂μ = if gr k = g then ∫ z, z.1 i * z.1 i ∂μ else 0 := fun k => by
      split_ifs with hk
      · exact sw k hk
      · simp
    rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    simp only [sq]; ring
  · split_ifs
    · exact int k
    · exact integrable_zero _ _ _

/-- The variance of a coordinate after `n` trajectories, times the fraction of its group, is the mean of the group average. -/
theorem variance_states (a : Groups ι) (hd : 0 < d) {h : ℝ} (h0 : 0 ≤ h) (c : ι → ℝ) (K : ℕ → ℕ) (n : ℕ) {i : Fin d} {g : ι} (hg : gr i = g) :
    Var[fun q => (states h (score c gr) K q.1 q.2 n).1 i; runLaw (startLaw a.l gr) (stdGaussian (V d))] *
      (((Finset.univ.filter fun k => gr k = g).card : ℝ) / d) =
      ∫ q, av gr (states h (score c gr) K q.1 q.2 n).1 (states h (score c gr) K q.1 q.2 n).1 g ∂runLaw (startLaw a.l gr) (stdGaussian (V d)) := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have mS := states_meas (score_meas c gr) h K n
  have pr : IsProbabilityMeasure (runLaw (startLaw a.l gr) (stdGaussian (V d))) := by unfold runLaw; infer_instance
  have pm : IsProbabilityMeasure ((runLaw (startLaw a.l gr) (stdGaussian (V d))).map fun q => states h (score c gr) K q.1 q.2 n) :=
    (Measure.isProbabilityMeasure_map_iff mS.aemeasurable).mpr pr
  have mi : ∀ k : Fin d, Measurable fun z : State (V d) => z.1 k := fun k => by fun_prop
  have sym : ∀ T, Sym gr T → ((runLaw (startLaw a.l gr) (stdGaussian (V d))).map fun q => states h (score c gr) K q.1 q.2 n).map (Prod.map T T) =
      (runLaw (startLaw a.l gr) (stdGaussian (V d))).map fun q => states h (score c gr) K q.1 q.2 n := fun T hT => by
    have mT : Measurable T := T.continuous.measurable
    have mP : Measurable fun (ξ : ℕ → V d) (k : ℕ) => T (ξ k) := measurable_pi_iff.mpr fun k => mT.comp (measurable_pi_apply k)
    have a1 : (startLaw a.l gr).map (Prod.map T T) = startLaw a.l gr := stateLaw_map hT a 0 0
    have a2 : (Measure.infinitePi fun _ : ℕ => stdGaussian (V d)).map (fun ξ k => T (ξ k)) = Measure.infinitePi fun _ => stdGaussian (V d) := by
      rw [Measure.infinitePi_map_pi (fun _ => stdGaussian (V d)) (f := fun _ => T) fun _ => mT]; simp only [stdGaussian_map]
    have r : (runLaw (startLaw a.l gr) (stdGaussian (V d))).map (Prod.map (Prod.map T T) fun ξ k => T (ξ k)) =
        runLaw (startLaw a.l gr) (stdGaussian (V d)) := by
      rw [runLaw, ← Measure.map_prod_map _ _ (mT.prodMap mT) mP, a1, a2]
    have co : Prod.map T T ∘ (fun q : State (V d) × (ℕ → V d) => states h (score c gr) K q.1 q.2 n) =
        (fun q => states h (score c gr) K q.1 q.2 n) ∘ Prod.map (Prod.map T T) fun ξ k => T (ξ k) :=
      funext fun q => (states_map T (score_map hT c) h K q.1 q.2 n).symm
    rw [Measure.map_map (mT.prodMap mT) mS, co, ← Measure.map_map mS ((mT.prodMap mT).prodMap mP), r]
  have int : ∀ k, Integrable (fun z : State (V d) => z.1 k * z.1 k)
      ((runLaw (startLaw a.l gr) (stdGaussian (V d))).map fun q => states h (score c gr) K q.1 q.2 n) := fun k => by
    refine (integrable_map_measure ((mi k).mul (mi k)).aestronglyMeasurable mS.aemeasurable).mpr ?_
    have i2 : Integrable (fun q : State (V d) × (ℕ → V d) => (‖(states h (score c gr) K q.1 q.2 n).1‖ ^ 2 / d) ^ 2)
        (runLaw (startLaw a.l gr) (stdGaussian (V d))) := by
      refine (lintegral_ofReal_ne_top_iff_integrable (((mS.fst.norm.pow_const 2).div_const _).pow_const 2).aestronglyMeasurable
        (.of_forall fun q => by positivity)).mp ?_
      exact ((second_moment a hd h0 (score c gr) K n).trans_lt ENNReal.ofReal_lt_top).ne
    have i1 := ((memLp_two_iff_integrable_sq ((mS.fst.norm.pow_const 2).div_const (d : ℝ)).aestronglyMeasurable).mpr i2).integrable one_le_two
    refine (i1.const_mul d).mono' (((mi k).comp mS).mul ((mi k).comp mS)).aestronglyMeasurable (.of_forall fun q => ?_)
    change ‖(states h (score c gr) K q.1 q.2 n).1 k * (states h (score c gr) K q.1 q.2 n).1 k‖ ≤ _
    rw [norm_of_nonneg (mul_self_nonneg _), mul_div_cancel₀ _ d0.ne', EuclideanSpace.real_norm_sq_eq, ← sq]
    exact Finset.single_le_sum (f := fun k => (states h (score c gr) K q.1 q.2 n).1 k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ k)
  have v := variance_sym sym int hg
  rw [integral_map mS.aemeasurable (measurable_av measurable_fst measurable_fst gr g).aestronglyMeasurable,
    variance_map (mi i).aemeasurable mS.aemeasurable] at v
  exact v

end variance

/-! ### The main theorem -/

/-- The equation `2 δ tanh(δ/2) = a` has at most one positive solution. -/
theorem delta_unique {a δ δ' : ℝ} (hδ : 0 < δ) (e : 2 * δ * sinh (δ / 2) = a * cosh (δ / 2)) (hδ' : 0 < δ')
    (e' : 2 * δ' * sinh (δ' / 2) = a * cosh (δ' / 2)) : δ = δ' := by
  have key : ∀ x y : ℝ, 0 < x → 2 * x * sinh (x / 2) = a * cosh (x / 2) → 2 * y * sinh (y / 2) = a * cosh (y / 2) → ¬ x < y := fun x y hx ex ey hxy => by
    have s : 0 < sinh (y / 2) * cosh (x / 2) - sinh (x / 2) * cosh (y / 2) := by
      have := sinh_sub (y / 2) (x / 2)
      rw [show sinh (y / 2) * cosh (x / 2) - sinh (x / 2) * cosh (y / 2) = sinh (y / 2 - x / 2) by rw [this]; ring]
      exact sinh_pos_iff.mpr (by linarith)
    have sx : 0 < sinh (x / 2) := sinh_pos_iff.mpr (by positivity)
    have cy : 0 < cosh (y / 2) := cosh_pos _
    have q : y * (sinh (y / 2) * cosh (x / 2)) = x * (sinh (x / 2) * cosh (y / 2)) := by
      linear_combination (cosh (x / 2) / 2) * ey - (cosh (y / 2) / 2) * ex
    nlinarith [mul_pos sx cy, mul_pos (hx.trans hxy) s, mul_pos (sub_pos.mpr hxy) (mul_pos sx cy)]
  exact le_antisymm (not_lt.mp (key δ' δ hδ' e' e)) (not_lt.mp (key δ δ' hδ e e'))

/-- **The variances with full refreshes and exact scores.** Let `G = Σ p ω²`, and let `h > 0` satisfy `ω_g² h² < 4` for all groups. Exactly one `δ > 0` solves
`2 δ tanh(δ/2) = G h²`. Let `A_g = (δ/2) coth(δ/2) / ω_g² - h²/4`. These numbers are positive. If `G h² ≤ 1`, then `ω_g² A_g = 1 + h² (G/12 - ω_g²/4)` up to
`(G h²)²/100`. If the sampler starts with independent normal coordinates of the variances `A_g` and an independent velocity with a uniform direction, then the
variance of a coordinate of the group `g` after `n` trajectories tends to `A_g` as `D → ∞`, for every `n` and for all numbers of steps of the trajectories. -/
theorem variances {ω p : ι → ℝ} (hω : ∀ g, 0 < ω g) (hp : ∀ g, 0 < p g) (sp : ∑ g, p g = 1) {G h : ℝ} (hG : G = ∑ g, p g * ω g ^ 2)
    (h0 : 0 < h) (hh : ∀ g, ω g ^ 2 * h ^ 2 < 4) :
    (∃! δ : ℝ, 0 < δ ∧ 2 * δ * sinh (δ / 2) = h ^ 2 * G * cosh (δ / 2)) ∧
    ∀ δ : ℝ, 0 < δ → 2 * δ * sinh (δ / 2) = h ^ 2 * G * cosh (δ / 2) →
      ∀ A : ι → ℝ, (∀ g, A g = δ / 2 * cosh (δ / 2) / sinh (δ / 2) / ω g ^ 2 - h ^ 2 / 4) →
        (∀ g, 0 < A g) ∧ (h ^ 2 * G ≤ 1 → ∀ g, |ω g ^ 2 * A g - (1 + h ^ 2 * (G / 12 - ω g ^ 2 / 4))| ≤ (h ^ 2 * G) ^ 2 / 100) ∧
        ∀ (D : ℕ → ℕ) (grp : ∀ j, Fin (D j) → ι), Tendsto D atTop atTop →
          (∀ g, Tendsto (fun j => ((Finset.univ.filter fun i => grp j i = g).card : ℝ) / D j) atTop (𝓝 (p g))) →
          ∀ (K : ℕ → ℕ) (n : ℕ) (g : ι) (i : ∀ j, Fin (D j)), (∀ j, grp j (i j) = g) →
            Tendsto (fun j => Var[fun q => (states h (fun x => -∇ (potential (fun g => ω g ^ 2) (grp j)) x) K q.1 q.2 n).1 (i j);
              runLaw (equilibrium (potential (fun g => 1 / A g) (grp j))) (stdGaussian (EuclideanSpace ℝ (Fin (D j))))]) atTop (𝓝 (A g)) := by
  have w2 : ∀ g, 0 < ω g ^ 2 := fun g => pow_pos (hω g) 2
  have ne : (Finset.univ : Finset ι).Nonempty := by
    rcases Finset.univ.eq_empty_or_nonempty (α := ι) with h1 | h1
    · rw [h1, Finset.sum_empty] at sp; exact absurd sp zero_ne_one
    · exact h1
  have G0 : 0 < G := by rw [hG]; exact Finset.sum_pos (fun g _ => mul_pos (hp g) (w2 g)) ne
  have a0 : 0 < h ^ 2 * G := by positivity
  obtain ⟨δ₀, d1, d2⟩ := exists_delta a0
  refine ⟨⟨δ₀, ⟨d1, d2⟩, fun y hy => delta_unique hy.1 hy.2 d1 d2⟩, fun δ hδ e A hA => ?_⟩
  have T1 := (coth_bounds hδ).1
  have hA' : ∀ g, A g = cothHalf δ / ω g ^ 2 - h ^ 2 / 4 := hA
  have A0 : ∀ g, 0 < A g := fun g => by
    rw [hA', sub_pos, div_lt_div_iff₀ (by norm_num) (w2 g)]
    linarith [hh g]
  refine ⟨A0, fun hs g => ?_, fun D grp hD hf K n g i hi => ?_⟩
  · have x := expansion hδ e a0 hs
    have y : ω g ^ 2 * A g - (1 + h ^ 2 * (G / 12 - ω g ^ 2 / 4)) = cothHalf δ - (1 + h ^ 2 * G / 12) := by
      rw [hA', mul_sub, mul_div_cancel₀ _ (w2 g).ne']; ring
    rw [y]; exact x
  · obtain ⟨m, ml, mp, mn⟩ : ∃ m : Groups ι, m.l = (fun g => ω g ^ 2) ∧ m.p = p ∧ m.γn = 0 :=
      ⟨⟨fun g => ω g ^ 2, p, 0, 1, w2, hp, sp, le_rfl, zero_le_one, by norm_num⟩, rfl, rfl, rfl⟩
    obtain ⟨a, al, ap⟩ : ∃ a : Groups ι, a.l = (fun g => 1 / A g) ∧ a.p = p :=
      ⟨⟨fun g => 1 / A g, p, 0, 1, fun g => one_div_pos.mpr (A0 g), hp, sp, le_rfl, zero_le_one, by norm_num⟩, rfl, rfl⟩
    have H : Fractions m atTop D grp := ⟨hD, by rw [mp]; exact hf⟩
    have Ha : Fractions a atTop D grp := ⟨hD, by rw [ap]; exact hf⟩
    have d0 : ∀ j, 0 < D j := fun j => Fin.pos (i j)
    have e' : 2 * δ * sinh (δ / 2) = h ^ 2 * (∑ g, m.p g * m.l g) * cosh (δ / 2) := by rw [mp, ml, ← hG]; exact e
    have st : start a = rest m h (cothHalf δ) := by
      refine Prod.ext (funext fun g => ?_) (Prod.ext rfl (by change a.p = m.p; rw [ap, mp]))
      change a.p g / a.l g = m.p g * (cothHalf δ / m.l g - h ^ 2 / 4)
      rw [ap, al, mp, ml, ← hA', div_div_eq_mul_div, div_one]
    have c0 := conv_zero Ha
    rw [st] at c0
    have k := small_states mn h0 hδ e' H n K (fun j => startLaw a.l (grp j)) (fun j => inferInstance) c0
    have kg : Small atTop (fun j => runLaw (startLaw a.l (grp j)) (stdGaussian (V (D j)))) fun j q =>
        av (grp j) (states h (score m.l (grp j)) K q.1 q.2 n).1 (states h (score m.l (grp j)) K q.1 q.2 n).1 g - p g * A g :=
      k.of_le (.of_forall fun j q => by
        have b := (norm_le_pi_norm (f := (mo (grp j) (states h (score m.l (grp j)) K q.1 q.2 n) - rest m h (cothHalf δ)).1) g).trans (norm_fst_le _)
        have r : (rest m h (cothHalf δ)).1 g = p g * A g := by change m.p g * (cothHalf δ / m.l g - h ^ 2 / 4) = _; rw [mp, ml, ← hA']
        rw [← r]; exact b)
    have mS := fun j => states_meas (score_meas m.l (grp j)) h K n
    have pr : ∀ j, IsProbabilityMeasure (runLaw (startLaw a.l (grp j)) (stdGaussian (V (D j)))) := fun j => by unfold runLaw; infer_instance
    have t := tendsto_mean (fun j => measurable_av (mS j).fst (mS j).fst (grp j) g) kg (.of_forall fun j =>
      (lintegral_mono fun q => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (av_self_nonneg (grp j) _ g) (av_self_le (grp j) _ g) 2)).trans
        (second_moment a (d0 j) h0.le (score m.l (grp j)) K n))
    have t2 := t.div (hf g) (hp g).ne'
    rw [mul_div_cancel_left₀ _ (hp g).ne'] at t2
    refine t2.congr fun j => ?_
    have c0 : 0 < ((Finset.univ.filter fun k => grp j k = g).card : ℝ) / D j :=
      div_pos (by exact_mod_cast Finset.card_pos.mpr ⟨i j, by simp [hi j]⟩) (by exact_mod_cast d0 j)
    have v := variance_states a (d0 j) h0.le m.l K n (hi j)
    change (∫ q, av (grp j) (states h (score m.l (grp j)) K q.1 q.2 n).1 (states h (score m.l (grp j)) K q.1 q.2 n).1 g
      ∂runLaw (startLaw a.l (grp j)) (stdGaussian (V (D j)))) / (((Finset.univ.filter fun k => grp j k = g).card : ℝ) / D j) = _
    rw [← v, mul_div_cancel_right₀ _ c0.ne', ← ml, ← al, score_eq, equilibrium_eq a.l_pos (d0 j)]

/-- **The hypotheses can hold.** Two groups of equal size have the scales `1` and `2`, and `h ≤ 1/2`. There is a number `A` with `|A - (1 - h²/24)| ≤ h⁴/16` such that
the variance of the first coordinate tends to `A` for all numbers of trajectories and of steps. -/
theorem two_scales {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 2) : ∃ A : Fin 2 → ℝ, |A 0 - (1 - h ^ 2 / 24)| ≤ h ^ 4 / 16 ∧ ∀ (K : ℕ → ℕ) (n : ℕ),
    Tendsto (fun j : ℕ => Var[fun q => (states h (fun x => -∇ (potential (fun g => (![1, 2] : Fin 2 → ℝ) g ^ 2) (halves (j + 1))) x) K q.1 q.2 n).1 ⟨0, by omega⟩;
      runLaw (equilibrium (potential (fun g => 1 / A g) (halves (j + 1)))) (stdGaussian (EuclideanSpace ℝ (Fin (j + 1 + (j + 1)))))]) atTop (𝓝 (A 0)) := by
  have hq : h ^ 2 ≤ 1 / 4 := by nlinarith
  obtain ⟨⟨δ, ⟨hδ, e⟩, -⟩, main⟩ := variances (ι := Fin 2) (ω := ![1, 2]) (p := ![1 / 2, 1 / 2]) (G := 5 / 2) (h := h)
    (fun g => by fin_cases g <;> norm_num) (fun g => by fin_cases g <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num) (by rw [Fin.sum_univ_two]; norm_num) h0
    (fun g => by
      have w : (![1, 2] : Fin 2 → ℝ) g ^ 2 ≤ 4 := by fin_cases g <;> norm_num
      linarith [mul_le_mul_of_nonneg_right w (sq_nonneg h)])
  obtain ⟨-, x, lim⟩ := main δ hδ e _ fun g => rfl
  refine ⟨_, ?_, fun K n => lim (fun j => j + 1 + (j + 1)) (fun j => halves (j + 1)) ?_ (fun g => ?_) K n 0 (fun j => ⟨0, by omega⟩) fun j => by simp [halves]⟩
  · have y := x (by linarith) 0
    simp only [Matrix.cons_val_zero, one_pow, one_mul] at y ⊢
    calc _ = _ := by congr 1; ring
      _ ≤ _ := y
      _ = _ := by ring
  · exact tendsto_atTop_mono (fun j => show j ≤ j + 1 + (j + 1) by omega) tendsto_id
  · have k : ∀ j : ℕ, ((Finset.univ.filter fun i => halves (j + 1) i = g).card : ℝ) / ((j + 1 + (j + 1) : ℕ) : ℝ) = (![1 / 2, 1 / 2] : Fin 2 → ℝ) g := fun j => by
      have j0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      rw [halves_card]; push_cast
      fin_cases g <;> simp <;> field_simp <;> ring
    simp only [k]; exact tendsto_const_nhds

end RTS.FullRefreshScales
