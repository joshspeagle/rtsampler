import RTS.Basics.LinearChains.StationaryChainLimits
import RTS.Concentration.UnequalScales.GroupSums

/-!
# The law of the state after `n` passes

This file belongs to `prop:f-unequal-steps`, the bias of the steps for unequal curvatures, in the second online appendix of the constant-speed
paper. The sampler starts with a normal position and an independent velocity with a uniform direction (`startLaw`), and `stateLaw` is the law of the state
after `n` passes of the sampler with normal errors of the score. The file also shows that all maps are measurable, and it computes the group averages of the
start (`mo_start`).
-/

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open RTS.CoordProb RTS.CoordPath

namespace RTS.UnequalScales

/-! ### The random numbers and the passes are measurable -/

section meas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The law of the random numbers of one pass with normal errors: `ζ` and `ξ` are independent standard normal vectors. -/
noncomputable def normalDraws (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] : Measure (E × E) := (stdGaussian E).prod (stdGaussian E)

instance : IsProbabilityMeasure (normalDraws E) := by unfold normalDraws; infer_instance

theorem turn_meas (h : ℝ) : Measurable fun p : E × E => turn h p.1 p.2 := by unfold turn Z delta cosine; fun_prop

theorem mid_meas (h : ℝ) : Measurable fun z : State E => mid h z := by unfold mid; fun_prop

theorem rescale_meas : Measurable fun p : E × E => rescale p.1 p.2 := by
  unfold rescale
  exact Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_fst (by fun_prop)

theorem step_meas (h σ : ℝ) {s : E → E} (hs : Measurable s) : Measurable fun q : State E × E => step h (noisy s σ q.2) q.1 := by
  have m1 : Measurable fun q : State E × E => mid h q.1 := (mid_meas h).comp measurable_fst
  have m2 : Measurable fun q : State E × E => s (mid h q.1) := hs.comp m1
  have m3 : Measurable fun q : State E × E => s (mid h q.1) + σ • q.2 := m2.add (by fun_prop)
  have m4 : Measurable fun q : State E × E => (q.1.2, s (mid h q.1) + σ • q.2) := (by fun_prop : Measurable fun q : State E × E => q.1.2).prodMk m3
  have m5 : Measurable fun q : State E × E => turn h q.1.2 (s (mid h q.1) + σ • q.2) := by
    have := (turn_meas h).comp m4
    exact this
  have m6 : Measurable fun q : State E × E => mid h q.1 + (h / 2) • turn h q.1.2 (s (mid h q.1) + σ • q.2) := m1.add (m5.const_smul (h / 2))
  unfold step noisy
  exact m6.prodMk m5

theorem refresh_meas (γr h : ℝ) : Measurable fun q : State E × E => refresh γr h q.1 q.2 := by
  have m1 : Measurable fun q : State E × E => (q.1.2, q.1.2 + √(2 * γr * h) • q.2) := by fun_prop
  have m2 : Measurable fun q : State E × E => rescale q.1.2 (q.1.2 + √(2 * γr * h) • q.2) := by
    have := rescale_meas.comp m1
    exact this
  unfold refresh
  exact (by fun_prop : Measurable fun q : State E × E => q.1.1).prodMk m2

theorem pass_meas (h γr σ : ℝ) {s : E → E} (hs : Measurable s) : Measurable fun q : State E × (E × E) => pass h γr (noisy s σ) q.1 q.2 := by
  have m1 : Measurable fun q : State E × (E × E) => (q.1, q.2.1) := by fun_prop
  have m2 : Measurable fun q : State E × (E × E) => step h (noisy s σ q.2.1) q.1 := by
    have := (step_meas h σ hs).comp m1
    exact this
  have m3 : Measurable fun q : State E × (E × E) => (step h (noisy s σ q.2.1) q.1, q.2.2) := m2.prodMk (by fun_prop)
  have := (refresh_meas γr h).comp m3
  exact this

end meas

variable {ι : Type*} {d : ℕ}

theorem score_meas (l : ι → ℝ) (grp : Fin d → ι) : Measurable (score l grp) := by
  have k : Measurable fun x : EuclideanSpace ℝ (Fin d) => fun i => -(l (grp i) * x i) := Measurable.of_eval fun i => by fun_prop
  exact (WithLp.measurable_toLp 2 _).comp k

/-! ### The start in equilibrium -/

/-- A normal position `x` with the variances `1 / l`, from a standard normal vector. -/
noncomputable def scale (l : ι → ℝ) (grp : Fin d → ι) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => x i / √(l (grp i))

/-- The start `(x, v)` from two standard normal vectors: `x` is scaled, and `v = √D ξ / |ξ|` has a uniform direction. -/
noncomputable def startMap (l : ι → ℝ) (grp : Fin d → ι) (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    State (EuclideanSpace ℝ (Fin d)) := (scale l grp q.1, √(dim (EuclideanSpace ℝ (Fin d))) • ‖q.2‖⁻¹ • q.2)

/-- The law of the start in equilibrium. -/
noncomputable def startLaw (l : ι → ℝ) (grp : Fin d → ι) : Measure (State (EuclideanSpace ℝ (Fin d))) :=
  (normalDraws (EuclideanSpace ℝ (Fin d))).map (startMap l grp)

theorem scale_meas (l : ι → ℝ) (grp : Fin d → ι) : Measurable (scale l grp) := by
  have k : Measurable fun x : EuclideanSpace ℝ (Fin d) => fun i => x i / √(l (grp i)) := Measurable.of_eval fun i => by fun_prop
  exact (WithLp.measurable_toLp 2 _).comp k

theorem startMap_meas (l : ι → ℝ) (grp : Fin d → ι) : Measurable (startMap l grp) := by
  have a : Measurable fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => scale l grp q.1 := (scale_meas l grp).comp measurable_fst
  have b : Measurable fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => √(dim (EuclideanSpace ℝ (Fin d))) • ‖q.2‖⁻¹ • q.2 := by fun_prop
  exact a.prodMk b

instance (l : ι → ℝ) (grp : Fin d → ι) : IsProbabilityMeasure (startLaw l grp) :=
  (Measure.isProbabilityMeasure_map_iff (startMap_meas l grp).aemeasurable).mpr inferInstance

section start

variable [DecidableEq ι]

theorem av_scale (l : ι → ℝ) (grp : Fin d → ι) (x v : EuclideanSpace ℝ (Fin d)) (g : ι) :
    av grp (scale l grp x) v g = av grp x v g / √(l g) := by
  have e : (∑ i, if grp i = g then scale l grp x i * v i else 0) = (∑ i, if grp i = g then x i * v i else 0) / √(l g) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · simp only [scale, h]; ring
    · simp
  rw [av, av, e, div_right_comm]

variable [Fintype ι]

/-- The averages of the start, as a function of the averages of the products of the two normal vectors. -/
noncomputable def startFun (l : ι → ℝ) (q : Moments ι) : Moments ι :=
  (fun g => q.1 g / l g, fun g => (√(∑ k, q.2.2 k))⁻¹ * (q.2.1 g / √(l g)), fun g => (∑ k, q.2.2 k)⁻¹ * q.2.2 g)

theorem mo_start {l : ι → ℝ} (hl : ∀ g, 0 < l g) (hd : 0 < d) (grp : Fin d → ι)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : mo grp (startMap l grp q) = startFun l (mo grp q) := by
  obtain ⟨x, v⟩ := q
  have dm : dim (EuclideanSpace ℝ (Fin d)) = d := by simp [dim]
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have s : ∑ k, (mo grp (x, v)).2.2 k = ‖v‖ ^ 2 / d := sum_av_self grp v
  have r : (√(‖v‖ ^ 2 / d))⁻¹ = √d * ‖v‖⁻¹ := by rw [Real.sqrt_div' _ d0.le, Real.sqrt_sq (norm_nonneg v), inv_div, div_eq_mul_inv]
  refine Prod.ext (funext fun g => ?_) (Prod.ext (funext fun g => ?_) (funext fun g => ?_))
  · change av grp (scale l grp x) (scale l grp x) g = av grp x x g / l g
    rw [av_scale, av_comm, av_scale, div_div, Real.mul_self_sqrt (hl g).le]
  · change av grp (scale l grp x) (√(dim (EuclideanSpace ℝ (Fin d))) • ‖v‖⁻¹ • v) g = (√(∑ k, (mo grp (x, v)).2.2 k))⁻¹ * (av grp x v g / √(l g))
    rw [av_smul_right, av_smul_right, av_scale, s, r, dm]; ring
  · change av grp (√(dim (EuclideanSpace ℝ (Fin d))) • ‖v‖⁻¹ • v) (√(dim (EuclideanSpace ℝ (Fin d))) • ‖v‖⁻¹ • v) g =
      (∑ k, (mo grp (x, v)).2.2 k)⁻¹ * av grp v v g
    rw [av_smul_right, av_smul_right, av_smul_left, av_smul_left, s, dm, inv_div]
    have := Real.mul_self_sqrt d0.le
    rw [div_eq_mul_inv, ← inv_pow]; linear_combination ‖v‖⁻¹ ^ 2 * av grp v v g * this

omit [DecidableEq ι] in
theorem startFun_cont (m : Groups ι) : ContinuousAt (startFun m.l) (m.p, 0, m.p) := by
  have s : Continuous fun q : Moments ι => ∑ k, q.2.2 k := by fun_prop
  have s1 : ∑ k, (m.p, (0 : ι → ℝ), m.p).2.2 k = 1 := m.p_sum
  have r : ContinuousAt (fun q : Moments ι => (√(∑ k, q.2.2 k))⁻¹) (m.p, 0, m.p) := s.sqrt.continuousAt.inv₀ (by rw [s1]; simp)
  have r' : ContinuousAt (fun q : Moments ι => (∑ k, q.2.2 k)⁻¹) (m.p, 0, m.p) := s.continuousAt.inv₀ (by rw [s1]; simp)
  have a : Continuous fun q : Moments ι => fun g => q.1 g / m.l g := by fun_prop
  unfold startFun
  refine a.continuousAt.prodMk (ContinuousAt.prodMk (continuousAt_pi.mpr fun g => ?_) (continuousAt_pi.mpr fun g => ?_))
  · exact r.mul (by fun_prop : Continuous fun q : Moments ι => q.2.1 g / √(m.l g)).continuousAt
  · exact r'.mul (by fun_prop : Continuous fun q : Moments ι => q.2.2 g).continuousAt

omit [DecidableEq ι] in
theorem startFun_lim (m : Groups ι) : startFun m.l (m.p, 0, m.p) = start m := by
  refine Prod.ext rfl (Prod.ext (funext fun g => ?_) (funext fun g => ?_))
  · simp [startFun, start]
  · change (∑ k, m.p k)⁻¹ * m.p g = m.p g; rw [m.p_sum]; simp

end start

/-! ### The law of the state -/

section state

variable [Fintype ι] (m : Groups ι) (h : ℝ)

/-- One pass of the sampler on the normal target, as a function of the state and the two normal vectors. -/
noncomputable def passMap (grp : Fin d → ι) (q : State (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    State (EuclideanSpace ℝ (Fin d)) := pass h m.γr (noisy (score m.l grp) (sig m h)) q.1 q.2

theorem passMap_meas (grp : Fin d → ι) : Measurable (passMap m h grp) := pass_meas h _ _ (score_meas m.l grp)

/-- **The law of the state after `n` passes.** -/
noncomputable def stateLaw (grp : Fin d → ι) (n : ℕ) : Measure (State (EuclideanSpace ℝ (Fin d))) :=
  (law (passMap m h grp) (normalDraws (EuclideanSpace ℝ (Fin d))))^[n] (startLaw m.l grp)

theorem stateLaw_prob (grp : Fin d → ι) (n : ℕ) : IsProbabilityMeasure (stateLaw m h grp n) := prob_iter (passMap_meas m h grp) n

theorem stateLaw_succ (grp : Fin d → ι) (n : ℕ) :
    stateLaw m h grp (n + 1) = ((stateLaw m h grp n).prod (normalDraws (EuclideanSpace ℝ (Fin d)))).map (passMap m h grp) := by
  rw [stateLaw, Function.iterate_succ_apply']; rfl

end state

theorem mo_meas [DecidableEq ι] (grp : Fin d → ι) : Measurable (mo grp) := by
  have a : Measurable fun z : State (EuclideanSpace ℝ (Fin d)) => av grp z.1 z.1 := Measurable.of_eval fun g => measurable_av measurable_fst measurable_fst grp g
  have b : Measurable fun z : State (EuclideanSpace ℝ (Fin d)) => av grp z.1 z.2 := Measurable.of_eval fun g => measurable_av measurable_fst measurable_snd grp g
  have c : Measurable fun z : State (EuclideanSpace ℝ (Fin d)) => av grp z.2 z.2 := Measurable.of_eval fun g => measurable_av measurable_snd measurable_snd grp g
  exact a.prodMk (b.prodMk c)

end RTS.UnequalScales
