import RTS.HighDim.ExactGradients.ObservableAutocorrelations
import RTS.HighDim.ExactGradients.UnadjustedTrajectoryLength
import RTS.Basics.Gaussian.ReferenceSamplerLaws
import RTS.Dynamics.PolarGaussian.SphereMoments

/-!
# Autocorrelations of autoregressions and of unadjusted HMC (paper: `thm:unadjusted`)

* `cov_eig`: if one step maps `f` to `ρ f + b` in the mean, then under a stationary law the covariance of `f(x_i)` and `f(x_j)`
  is `Var f · ρ^{|i-j|}`. This is the hypothesis of `RadiusUnadjusted.ess_limit`.
* `hmc`: the endpoints of `K` position-leapfrog steps with a full refresh on `N(0, I_D)`, in every dimension: the lag `m`
  autocorrelations of `x·e`, `(x·e)²` and `|x|²` are `cos^m`, `cos^{2m}` and `cos^{2m}` of `K φ(h)`, with `K φ(h) → ϑ`.
* `ar`: the same for the limit autoregressions of the ray tracer.
* `Auto`: autocorrelations `ρ^n` and the effective sample size per gradient that follows from them.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusHmc

open CoordPath RadiusPair RadiusUnadjusted Reference

section general

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {Φ : S × Ω → S} {N : Measure Ω} {μ : Measure S}
    [IsProbabilityMeasure N]
  [IsProbabilityMeasure μ]

/-- The chain that also keeps its start. -/
def keep (Φ : S × Ω → S) (q : (S × S) × Ω) : S × S := (q.1.1, Φ (q.1.2, q.2))

theorem keep_run (a z : S) (ω : ℕ → Ω) (n : ℕ) : run (keep Φ) (a, z) ω n = (a, run Φ z ω n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, ih]; rfl

/-- The noise of the next step is independent of the start and of the state at time `n`. -/
theorem next_law (hΦ : Measurable Φ) (n : ℕ) :
    (μ.prod (seqL N)).map (fun p => ((p.1, run Φ p.1 p.2 n), p.2 n)) =
      ((μ.prod (seqL N)).map fun p => (p.1, run Φ p.1 p.2 n)).prod N := by
  have mk : Measurable (keep Φ) := by unfold keep; fun_prop
  have md : Measurable fun s : S => (s, s) := by fun_prop
  have hν : IsProbabilityMeasure (μ.map fun s : S => (s, s)) :=
      (Measure.isProbabilityMeasure_map_iff md.aemeasurable).mpr inferInstance
  have h := run_law (N := N) (μ := μ.map fun s : S => (s, s)) mk n
  have e0 : (μ.map fun s : S => (s, s)).prod (seqL N) = (μ.prod (seqL N)).map fun p => ((p.1, p.1), p.2) := by
    have := Measure.map_prod_map μ (seqL N) md measurable_id
    rw [Measure.map_id] at this
    exact this
  have m1 : Measurable fun p : (S × S) × (ℕ → Ω) => (run (keep Φ) p.1 p.2 n, p.2 n) :=
    (measurable_run mk n).prodMk ((measurable_pi_apply n).comp measurable_snd)
  have m2 : Measurable fun p : S × (ℕ → Ω) => ((p.1, p.1), p.2) := by fun_prop
  rw [e0, Measure.map_map m1 m2] at h
  have e1 : ((fun p : (S × S) × (ℕ → Ω) => (run (keep Φ) p.1 p.2 n, p.2 n)) ∘ fun p : S × (ℕ → Ω) => ((p.1, p.1), p.2)) =
      fun p => ((p.1, run Φ p.1 p.2 n), p.2 n) := by
    funext p; simp only [Function.comp, keep_run]
  rw [e1] at h
  have hp := prob_iter (N := N) (μ := μ.map fun s : S => (s, s)) mk n
  have e2 : (μ.prod (seqL N)).map (fun p => (p.1, run Φ p.1 p.2 n)) = (law (keep Φ) N)^[n] (μ.map fun s : S => (s, s)) := by
    have m3 : Measurable fun p : S × (ℕ → Ω) => ((p.1, run Φ p.1 p.2 n), p.2 n) :=
      (measurable_fst.prodMk (measurable_run hΦ n)).prodMk ((measurable_pi_apply n).comp measurable_snd)
    have : (fun p : S × (ℕ → Ω) => (p.1, run Φ p.1 p.2 n)) = Prod.fst ∘ fun p => ((p.1, run Φ p.1 p.2 n), p.2 n) := rfl
    rw [this, ← Measure.map_map measurable_fst m3, h, Measure.map_fst_prod, measure_univ, one_smul]
  rw [h, e2]

variable {f : S → ℝ} {ρ b : ℝ}

theorem run_memLp (hΦ : Measurable Φ) (st : Stat Φ N μ) (f2 : MemLp f 2 μ) (n : ℕ) :
    MemLp (fun p : S × (ℕ → Ω) => f (run Φ p.1 p.2 n)) 2 (μ.prod (seqL N)) := by
  have h : MemLp f 2 ((μ.prod (seqL N)).map fun p => run Φ p.1 p.2 n) := by rwa [run_marg hΦ st n]
  exact h.comp_of_map (measurable_run hΦ n).aemeasurable

theorem run_mean (hΦ : Measurable Φ) (st : Stat Φ N μ) (mf : Measurable f) (n : ℕ) :
    ∫ p, f (run Φ p.1 p.2 n) ∂μ.prod (seqL N) = ∫ x, f x ∂μ := by
  conv_rhs => rw [← run_marg hΦ st n]
  rw [integral_map (measurable_run hΦ n).aemeasurable mf.aestronglyMeasurable]

/-- One step in the mean, against a function of the start. -/
theorem step_mean (hΦ : Measurable Φ) (st : Stat Φ N μ) (mf : Measurable f) (f2 : MemLp f 2 μ)
    (eig : ∀ x, ∫ w, f (Φ (x, w)) ∂N = ρ * f x + b) {F : S → ℝ} (mF : Measurable F) (F2 : MemLp F 2 μ) (n : ℕ) :
    ∫ p, F p.1 * f (run Φ p.1 p.2 (n + 1)) ∂μ.prod (seqL N) =
      ρ * ∫ p, F p.1 * f (run Φ p.1 p.2 n) ∂μ.prod (seqL N) + b * ∫ x, F x ∂μ := by
  have F2' : MemLp (fun p : S × (ℕ → Ω) => F p.1) 2 (μ.prod (seqL N)) := run_memLp hΦ st F2 0
  have i1 : Integrable (fun p : S × (ℕ → Ω) => F p.1 * f (run Φ p.1 p.2 (n + 1))) (μ.prod (seqL N)) :=
    F2'.integrable_mul (run_memLp hΦ st f2 (n + 1))
  have i0 : Integrable (fun p : S × (ℕ → Ω) => F p.1 * f (run Φ p.1 p.2 n)) (μ.prod (seqL N)) :=
    F2'.integrable_mul (run_memLp hΦ st f2 n)
  have iF : Integrable (fun p : S × (ℕ → Ω) => F p.1) (μ.prod (seqL N)) := F2'.integrable (by norm_num)
  have m3 : Measurable fun p : S × (ℕ → Ω) => ((p.1, run Φ p.1 p.2 n), p.2 n) :=
    (measurable_fst.prodMk (measurable_run hΦ n)).prodMk ((measurable_pi_apply n).comp measurable_snd)
  have mr : Measurable fun p : S × (ℕ → Ω) => (p.1, run Φ p.1 p.2 n) := measurable_fst.prodMk (measurable_run hΦ n)
  have mH : Measurable fun q : (S × S) × Ω => F q.1.1 * f (Φ (q.1.2, q.2)) := by fun_prop
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (μ.prod (seqL N)).map fun p => (p.1, run Φ p.1 p.2 n) := ⟨_, rfl⟩
  have pκ : IsProbabilityMeasure κ := by rw [hκ]; exact (Measure.isProbabilityMeasure_map_iff mr.aemeasurable).mpr inferInstance
  have law := next_law (N := N) (μ := μ) hΦ n
  rw [← hκ] at law
  have iH : Integrable (fun q : (S × S) × Ω => F q.1.1 * f (Φ (q.1.2, q.2))) (κ.prod N) := by
    rw [← law, integrable_map_measure mH.aestronglyMeasurable m3.aemeasurable]
    exact i1
  have a1 : ∫ p, F p.1 * f (run Φ p.1 p.2 (n + 1)) ∂μ.prod (seqL N) = ∫ q, F q.1.1 * f (Φ (q.1.2, q.2)) ∂κ.prod N := by
    rw [← law, integral_map m3.aemeasurable mH.aestronglyMeasurable]; rfl
  have a2 : ∫ q, F q.1.1 * f (Φ (q.1.2, q.2)) ∂κ.prod N = ∫ y, F y.1 * (ρ * f y.2 + b) ∂κ := by
    rw [integral_prod _ iH]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only
    rw [integral_const_mul, eig]
  have a3 : ∫ y, F y.1 * (ρ * f y.2 + b) ∂κ = ∫ p, F p.1 * (ρ * f (run Φ p.1 p.2 n) + b) ∂μ.prod (seqL N) := by
    rw [hκ, integral_map mr.aemeasurable (by fun_prop)]
  have a4 : ∫ p, F p.1 ∂μ.prod (seqL N) = ∫ x, F x ∂μ := run_mean hΦ st mF 0
  rw [a1, a2, a3, ← a4, ← integral_const_mul, ← integral_const_mul, ← integral_add (i0.const_mul ρ) (iF.const_mul b)]
  exact integral_congr_ae (.of_forall fun p => by ring)

theorem lag_zero (hΦ : Measurable Φ) (st : Stat Φ N μ) (mf : Measurable f) (f2 : MemLp f 2 μ)
    (eig : ∀ x, ∫ w, f (Φ (x, w)) ∂N = ρ * f x + b) (n : ℕ) :
    cov[fun p => f p.1, fun p => f (run Φ p.1 p.2 n); μ.prod (seqL N)] = Var[f; μ] * ρ ^ n := by
  have k0 := run_memLp hΦ st f2 0
  have kn := run_memLp hΦ st f2 n
  have k0' : MemLp (fun p : S × (ℕ → Ω) => f p.1) 2 (μ.prod (seqL N)) := k0
  have m0 : ∫ p, f p.1 ∂μ.prod (seqL N) = ∫ x, f x ∂μ := run_mean hΦ st mf 0
  have one := step_mean hΦ st mf f2 eig (F := fun _ => 1) measurable_const (memLp_const 1) 0
  have mean : ∫ x, f x ∂μ = ρ * ∫ x, f x ∂μ + b := by
    have r1 := run_mean hΦ st mf 1
    have r0 := run_mean hΦ st mf 0
    simp only [one_mul] at one
    rw [zero_add, r1, r0] at one
    simpa using one
  have main : ∀ n, (∫ p, f p.1 * f (run Φ p.1 p.2 n) ∂μ.prod (seqL N)) - (∫ x, f x ∂μ) * ∫ x, f x ∂μ =
      ((∫ x, f x * f x ∂μ) - (∫ x, f x ∂μ) * ∫ x, f x ∂μ) * ρ ^ n := by
    intro n
    induction n with
    | zero =>
      have := run_mean (f := fun x => f x * f x) hΦ st (by fun_prop) 0
      rw [pow_zero, mul_one, ← this]; rfl
    | succ n ih =>
      rw [step_mean hΦ st mf f2 eig mf f2 n, pow_succ]
      generalize ∫ p, f p.1 * f (run Φ p.1 p.2 n) ∂μ.prod (seqL N) = X at *
      generalize ∫ x, f x ∂μ = m at *
      generalize ∫ x, f x * f x ∂μ = Y at *
      linear_combination ρ * ih - m * mean
  rw [covariance_eq_sub k0' kn, variance_eq_sub f2, m0, run_mean hΦ st mf n]
  have h := main n
  have e : ∫ x, (f ^ 2) x ∂μ = ∫ x, f x * f x ∂μ := integral_congr_ae (.of_forall fun x => by simp [sq])
  rw [e, sq]
  exact h

/-- The path from time `i` on has the same law. -/
theorem shift_cov (hΦ : Measurable Φ) (st : Stat Φ N μ) (mf : Measurable f) (i n : ℕ) :
    cov[fun p => f (run Φ p.1 p.2 i), fun p => f (run Φ p.1 p.2 (i + n)); μ.prod (seqL N)] =
      cov[fun p => f p.1, fun p => f (run Φ p.1 p.2 n); μ.prod (seqL N)] := by
  have h := iter_law (N := N) (μ := μ) hΦ i
  rw [st.iter] at h
  have ma : Measurable ((adv Φ)^[i]) := (measurable_adv hΦ).iterate i
  have m0 : Measurable fun p : S × (ℕ → Ω) => f p.1 := mf.comp measurable_fst
  have mn : Measurable fun p : S × (ℕ → Ω) => f (run Φ p.1 p.2 n) := mf.comp (measurable_run hΦ n)
  conv_rhs => rw [← h]
  rw [covariance_map m0.aestronglyMeasurable mn.aestronglyMeasurable ma.aemeasurable]
  congr 1 <;> funext p <;> simp only [Function.comp, adv_iter]
  rw [run_add]

/-- **The covariances of an eigenfunction along the stationary chain.** -/
theorem cov_eig (hΦ : Measurable Φ) (st : Stat Φ N μ) (mf : Measurable f) (f2 : MemLp f 2 μ)
    (eig : ∀ x, ∫ w, f (Φ (x, w)) ∂N = ρ * f x + b) (i j : ℕ) :
    cov[fun p => f (run Φ p.1 p.2 i), fun p => f (run Φ p.1 p.2 j); μ.prod (seqL N)] = Var[f; μ] * ρ ^ (max i j - min i j) := by
  rcases le_total i j with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [shift_cov hΦ st mf, lag_zero hΦ st mf f2 eig, max_eq_right h, min_eq_left h, Nat.add_sub_cancel_left]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [covariance_comm, shift_cov hΦ st mf, lag_zero hΦ st mf f2 eig, max_eq_left h, min_eq_right h, Nat.add_sub_cancel_left]

end general

/-- `X` has the autocorrelations `ρ^{|i-j|}` of an autoregression, and the averages of `X`, with `ϑ/h` gradients per value, have
`eff ρ h ϑ` effective samples per gradient. -/
structure Auto {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ) (X : ℕ → Ξ → ℝ) (ρ : ℝ) : Prop where
  corr : ∀ i j, Langevin.corr Q (X i) (X j) = ρ ^ (max i j - min i j)
  eff : ∀ h ϑ : ℝ, 0 < h → 0 < ϑ → Tendsto (fun n : ℕ => ess Q X n / (n * ENNReal.ofReal (ϑ / h))) atTop (𝓝 (eff ρ h ϑ))

/-- Eigenfunctions of the one-step mean have the autocorrelations of an autoregression. -/
theorem auto_eig {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {Φ : S × Ω → S} {N : Measure Ω} {μ : Measure S}
    [IsProbabilityMeasure N] [IsProbabilityMeasure μ] {f : S → ℝ} {ρ b : ℝ} (hΦ : Measurable Φ) (st : Stat Φ N μ)
        (mf : Measurable f)
    (f2 : MemLp f 2 μ) (eig : ∀ x, ∫ w, f (Φ (x, w)) ∂N = ρ * f x + b) (V : 0 < Var[f; μ]) (r1 : -1 ≤ ρ) (r2 : ρ ≤ 1) :
    Auto (μ.prod (seqL N)) (fun i p => f (run Φ p.1 p.2 i)) ρ := by
  have hv : ∀ i, Var[fun p : S × (ℕ → Ω) => f (run Φ p.1 p.2 i); μ.prod (seqL N)] = Var[f; μ] := fun i => by
    have m : Measurable fun p : S × (ℕ → Ω) => f (run Φ p.1 p.2 i) := mf.comp (measurable_run hΦ i)
    rw [← covariance_self m.aemeasurable, cov_eig hΦ st mf f2 eig i i]
    simp
  refine ⟨fun i j => ?_, fun h ϑ h0 ϑ0 => ?_⟩
  · rw [Langevin.corr, cov_eig hΦ st mf f2 eig, hv, hv, sqrt_mul_self V.le, mul_div_cancel_left₀ _ V.ne']
  · exact eff_limit (fun i => run_memLp hΦ st f2 i) V (cov_eig hΦ st mf f2 eig) r1 r2 h0 ϑ0

theorem int_three {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P] {A B : Ξ → ℝ} (hA : Integrable A P)
    (hB : Integrable B P) (k α β : ℝ) : ∫ p, (k + (α * A p + β * B p)) ∂P = k + (α * ∫ p, A p ∂P + β * ∫ p, B p ∂P) := by
  have h1 : Integrable (fun p => α * A p + β * B p) P := (hA.const_mul α).add (hB.const_mul β)
  rw [integral_add (integrable_const k) h1, integral_add (hA.const_mul α) (hB.const_mul β), integral_const_mul,
      integral_const_mul]
  simp

/-- **The limit autoregression** `z' = ρ z + w`, `w ∼ N(0, b)`, in its stationary law `N(0, V)`. -/
theorem ar {ρ V b : ℝ} (hV : 0 < V) (hb : 0 ≤ b) (h : ρ ^ 2 * V + b = V) :
    Auto ((gl V).prod (seqL (gl b))) (fun i p => run (RadiusProcess.G (mulL ρ)) p.1 p.2 i) ρ ∧
      Auto ((gl V).prod (seqL (gl b))) (fun i p => run (RadiusProcess.G (mulL ρ)) p.1 p.2 i ^ 2) (ρ ^ 2) := by
  have r2 : ρ ^ 2 ≤ 1 := by nlinarith
  have r1 := abs_le.mp ((sq_le_one_iff_abs_le_one ρ).mp r2)
  have st := gl_stat hV.le hb h
  have mG := RadiusProcess.G_meas (mulL ρ)
  have L1 : ∀ v, MemLp (fun x : ℝ => x) 2 (gl v) := fun v => memLp_id_gaussianReal' _ (by simp)
  have i1 : ∀ v, Integrable (fun x : ℝ => x) (gl v) := fun v => (L1 v).integrable (by norm_num)
  have i2 : ∀ v, Integrable (fun x : ℝ => x ^ 2) (gl v) := fun v => (L1 v).integrable_sq
  have L2 : MemLp (fun x : ℝ => x ^ 2) 2 (gl V) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have L4 : MemLp (fun x : ℝ => x) ((4 : ℕ) : ℝ≥0∞) (gl V) := memLp_id_gaussianReal' _ (by simp)
    have := L4.integrable_norm_pow'
    refine this.congr (.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, ← pow_mul]
    exact (even_two_mul 2).pow_abs x
  obtain ⟨m1, m2, m4⟩ := gl_moments hV.le
  obtain ⟨n1, n2, -⟩ := gl_moments hb
  have G1 : ∀ x w, RadiusProcess.G (mulL ρ) (x, w) = ρ * x + w := fun x w => by rw [RadiusProcess.G, mulL_apply]
  refine ⟨auto_eig (f := fun x => x) (b := 0) mG st measurable_id (L1 V) (fun x => ?_) ?_ r1.1 r1.2,
    auto_eig (f := fun x => x ^ 2) (b := b) mG st (by fun_prop) L2 (fun x => ?_) ?_ (by nlinarith) r2⟩
  · simp only [G1]
    rw [integral_add (integrable_const _) (i1 b), n1]; simp
  · rw [variance_eq_sub (L1 V)]
    simp only [Pi.pow_apply]
    rw [m1, m2]; nlinarith
  · have e : ∀ w, RadiusProcess.G (mulL ρ) (x, w) ^ 2 = ρ ^ 2 * x ^ 2 + (2 * ρ * x * w + 1 * w ^ 2) := fun w => by rw [G1]; ring
    simp only [e]
    rw [int_three (i1 b) (i2 b), n1, n2]; ring
  · rw [variance_eq_sub L2]
    simp only [Pi.pow_apply, ← pow_mul]
    rw [m2, show 2 * 2 = 4 from rfl, m4]; nlinarith [mul_pos hV hV]

section hmc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem inner_moments (e : E) : ∫ p, ⟪e, p⟫ ∂stdGaussian E = 0 ∧ ∫ p, ⟪e, p⟫ ^ 2 ∂stdGaussian E = ‖e‖ ^ 2 ∧
    ∫ p, ⟪e, p⟫ ^ 4 ∂stdGaussian E = 3 * ‖e‖ ^ 4 := by
  refine ⟨integral_strongDual_stdGaussian (innerSL ℝ e), ?_, ?_⟩
  · simp only [← SphereMoments.gauss_sq e, real_inner_comm]
  · simp only [← SphereMoments.gauss_fourth e, real_inner_comm]

theorem norm_int (k : ℕ) : Integrable (fun p : E => ‖p‖ ^ k) (stdGaussian E) :=
  (IsGaussian.memLp_id (stdGaussian E) k (by simp)).integrable_norm_pow'

theorem inner_int (e : E) (k : ℕ) : Integrable (fun p : E => ⟪e, p⟫ ^ k) (stdGaussian E) := by
  refine ((norm_int (E := E) k).const_mul (‖e‖ ^ k)).mono' (by fun_prop) (.of_forall fun p => ?_)
  rw [norm_pow, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm e p) k

theorem int_gauss (s : ℝ) {f : E → ℝ} (mf : Measurable f) : ∫ x, f x ∂gauss E s = ∫ x, f (s • x) ∂stdGaussian E := by
  rw [gauss, integral_map (by fun_prop) mf.aestronglyMeasurable]

theorem memLp_gauss (s : ℝ) {f : E → ℝ} (mf : Measurable f) {C : ℝ} (hf : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) : MemLp f 2
    (gauss E s) := by
  have m2 : Measurable fun x => f x ^ 2 := mf.pow_const 2
  have m3 : Measurable ((fun x => f x ^ 2) ∘ fun x : E => s • x) := m2.comp (by fun_prop)
  rw [memLp_two_iff_integrable_sq mf.aestronglyMeasurable, gauss, integrable_map_measure m2.aestronglyMeasurable (by fun_prop)]
  have i : Integrable (fun x : E => C ^ 2 * (2 + 2 * s ^ 4 * ‖x‖ ^ 4)) (stdGaussian E) :=
    ((integrable_const 2).add ((norm_int (E := E) 4).const_mul (2 * s ^ 4))).const_mul _
  refine i.mono' m3.aestronglyMeasurable (.of_forall fun x => ?_)
  simp only [Function.comp, Real.norm_eq_abs, abs_pow]
  have h1 := hf (s • x)
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
  have h2 : |f (s • x)| ^ 2 ≤ (C * (1 + s ^ 2 * ‖x‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  refine h2.trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
  nlinarith [sq_nonneg (1 - s ^ 2 * ‖x‖ ^ 2)]

/-- The angle of one position-leapfrog step on `N(0, I)`. -/
noncomputable def ang (h : ℝ) : ℝ := 2 * arcsin (h / 2)

/-- The endpoint of `K` position-leapfrog steps from `x` with the momentum `p`, on `N(0, I)` with exact gradients. -/
noncomputable def hmcK (h : ℝ) (K : ℕ) (q : E × E) : E := (leap h 0 q.1 q.2 (fun _ => 0) K).1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hmcK_eq {h : ℝ} (h0 : 0 < h) (h2 : h < 2) (K : ℕ) (q : E × E) :
    hmcK h K q = cos (K * ang h) • q.1 + (cos (ang h / 2) * sin (K * ang h)) • q.2 := by
  have hs : sin (ang h / 2) = h / 2 := by
    rw [ang, mul_div_cancel_left₀ _ (two_ne_zero), sin_arcsin (by linarith) (by linarith)]
  have := (leap_eq hs rfl 0 q.1 q.2 (fun _ => (0 : E)) K).1
  rw [hmcK, this]; simp

/-- The linear step `(x, p) ↦ a x + c p`. -/
def lin (a c : ℝ) (q : E × E) : E := a • q.1 + c • q.2

theorem lin_meas (a c : ℝ) : Measurable (lin a c : E × E → E) := by unfold lin; fun_prop

theorem lin_stat {a c s : ℝ} (ha : |a| < 1) (h : (1 - a ^ 2) * s ^ 2 = c ^ 2) (μ : Measure E) [IsProbabilityMeasure μ] :
    Stat (lin a c) (stdGaussian E) μ ↔ μ = gauss E s := arStep_eq_iff ha h μ

/-- One step in the mean for the three observables. -/
theorem lin_eig (a c : ℝ) (e x : E) :
    ∫ p, ⟪e, lin a c (x, p)⟫ ∂stdGaussian E = a * ⟪e, x⟫ + 0 ∧
      ∫ p, ⟪e, lin a c (x, p)⟫ ^ 2 ∂stdGaussian E = a ^ 2 * ⟪e, x⟫ ^ 2 + c ^ 2 * ‖e‖ ^ 2 ∧
      ∫ p, ‖lin a c (x, p)‖ ^ 2 ∂stdGaussian E = a ^ 2 * ‖x‖ ^ 2 + c ^ 2 * Module.finrank ℝ E := by
  obtain ⟨m1, m2, -⟩ := inner_moments e
  have i1 : Integrable (fun p : E => ⟪e, p⟫) (stdGaussian E) := by simpa using inner_int e 1
  have i2 := inner_int e 2
  have mx : ∫ p, ⟪x, p⟫ ∂stdGaussian E = 0 := (inner_moments x).1
  have ix : Integrable (fun p : E => ⟪x, p⟫) (stdGaussian E) := by simpa using inner_int x 1
  refine ⟨?_, ?_, ?_⟩
  · have e1 : ∀ p : E, ⟪e, lin a c (x, p)⟫ = a * ⟪e, x⟫ + c * ⟪e, p⟫ := fun p => by
      rw [lin, inner_add_right, inner_smul_right, inner_smul_right]
    simp only [e1]
    rw [integral_add (integrable_const _) (i1.const_mul c), integral_const_mul c, m1]; simp
  · have e1 : ∀ p : E, ⟪e, lin a c (x, p)⟫ ^ 2 = a ^ 2 * ⟪e, x⟫ ^ 2 + (2 * a * c * ⟪e, x⟫ * ⟪e, p⟫ + c ^ 2 * ⟪e, p⟫ ^ 2) :=
        fun p => by
      rw [lin, inner_add_right, inner_smul_right, inner_smul_right]; ring
    simp only [e1]
    rw [int_three i1 i2, m1, m2]; ring
  · have e1 : ∀ p : E, ‖lin a c (x, p)‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + (2 * a * c * ⟪x, p⟫ + c ^ 2 * ‖p‖ ^ 2) := fun p => by
      rw [lin, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, conj_trivial]; ring
    simp only [e1]
    rw [int_three ix (norm_int 2), mx, SphereMoments.norm_moments.1]; ring

/-- The variances of the three observables. -/
theorem gauss_var [Nontrivial E] {s : ℝ} (hs : s ≠ 0) {e : E} (he : ‖e‖ = 1) :
    0 < Var[fun x : E => ⟪e, x⟫; gauss E s] ∧ 0 < Var[fun x : E => ⟪e, x⟫ ^ 2; gauss E s] ∧
        0 < Var[fun x : E => ‖x‖ ^ 2; gauss E s] := by
  obtain ⟨m1, m2, m4⟩ := inner_moments e
  have s2 : 0 < s ^ 2 := by positivity
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have L1 : MemLp (fun x : E => ⟪e, x⟫) 2 (gauss E s) := memLp_gauss s (C := 1) (by fun_prop) fun x => by
    have := abs_real_inner_le_norm e x
    rw [he, one_mul] at this
    nlinarith [sq_nonneg (‖x‖ - 1)]
  have L2 : MemLp (fun x : E => ⟪e, x⟫ ^ 2) 2 (gauss E s) := memLp_gauss s (C := 1) (by fun_prop) fun x => by
    have := abs_real_inner_le_norm e x
    rw [he, one_mul] at this
    rw [abs_pow]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) this 2]
  have L3 : MemLp (fun x : E => ‖x‖ ^ 2) 2 (gauss E s) := memLp_gauss s (C := 1) (by fun_prop) fun x => by
    rw [abs_of_nonneg (by positivity)]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [variance_eq_sub L1, int_gauss s (by fun_prop), int_gauss s (by fun_prop)]
    simp only [Pi.pow_apply, inner_smul_right, mul_pow]
    rw [integral_const_mul, integral_const_mul, m1, m2, he]; nlinarith
  · rw [variance_eq_sub L2, int_gauss s (by fun_prop), int_gauss s (by fun_prop)]
    simp only [Pi.pow_apply, inner_smul_right, mul_pow, ← pow_mul]
    rw [integral_const_mul, integral_const_mul, m2, show 2 * 2 = 4 from rfl, m4, he]
    have : 0 < s ^ 4 := by positivity
    nlinarith
  · rw [variance_eq_sub L3, int_gauss s (by fun_prop), int_gauss s (by fun_prop)]
    simp only [Pi.pow_apply, norm_smul, mul_pow, ← pow_mul, Real.norm_eq_abs, sq_abs]
    rw [integral_const_mul, integral_const_mul, SphereMoments.norm_moments.1, show 2 * 2 = 4 from rfl,
        SphereMoments.norm_moments.2,
      show s ^ 4 = (s ^ 2) ^ 2 by ring]
    nlinarith [mul_pos (pow_pos s2 2) D0]

/-- **`thm:unadjusted`, unadjusted HMC.** `K` position-leapfrog steps of size `h < 2` with a full refresh on `N(0, I_D)`, in
every dimension: for `|cos (K φ_h)| < 1` the stationary law is `N(0, (1 - h²/4) I_D)`, and `x·e`, `(x·e)²` and `|x|²` have the
autocorrelations of autoregressions with the lag-one values `cos (K φ_h)`, `cos² (K φ_h)` and `cos² (K φ_h)`. -/
theorem hmc [Nontrivial E] {h : ℝ} (h0 : 0 < h) (h2 : h < 2) {K : ℕ} (hK : |cos (K * ang h)| < 1) {μ : Measure E}
    [IsProbabilityMeasure μ]
    {e : E} (he : ‖e‖ = 1) : (Stat (hmcK h K) (stdGaussian E) μ ↔ μ = gauss E (cos (ang h / 2))) ∧
      (Stat (hmcK h K) (stdGaussian E) μ →
        Auto (μ.prod (seqL (stdGaussian E))) (fun i p => ⟪e, run (hmcK h K) p.1 p.2 i⟫) (cos (K * ang h)) ∧
        Auto (μ.prod (seqL (stdGaussian E))) (fun i p => ⟪e, run (hmcK h K) p.1 p.2 i⟫ ^ 2) (cos (K * ang h) ^ 2) ∧
        Auto (μ.prod (seqL (stdGaussian E))) (fun i p => ‖run (hmcK h K) p.1 p.2 i‖ ^ 2) (cos (K * ang h) ^ 2)) := by
  have hl : (hmcK h K : E × E → E) = lin (cos (K * ang h)) (cos (ang h / 2) * sin (K * ang h)) :=
      funext fun q => hmcK_eq h0 h2 K q
  have c0 : cos (ang h / 2) ≠ 0 := by
    rw [ang, mul_div_cancel_left₀ _ (two_ne_zero), cos_arcsin]
    exact (sqrt_pos.mpr (by nlinarith)).ne'
  have iff := lin_stat hK (s := cos (ang h / 2)) (c := cos (ang h / 2) * sin (K * ang h)) (by rw [mul_pow, sin_sq]; ring) μ
  rw [hl]
  refine ⟨iff, fun st => ?_⟩
  have hμ := iff.mp st
  obtain ⟨V1, V2, V3⟩ := gauss_var (E := E) c0 he
  rw [← hμ] at V1 V2 V3
  have mm := lin_meas (E := E) (cos (K * ang h)) (cos (ang h / 2) * sin (K * ang h))
  have L1 : MemLp (fun x : E => ⟪e, x⟫) 2 μ := by
    rw [hμ]
    refine memLp_gauss _ (C := 1) (by fun_prop) fun x => ?_
    have := abs_real_inner_le_norm e x
    rw [he, one_mul] at this
    nlinarith [sq_nonneg (‖x‖ - 1)]
  have L2 : MemLp (fun x : E => ⟪e, x⟫ ^ 2) 2 μ := by
    rw [hμ]
    refine memLp_gauss _ (C := 1) (by fun_prop) fun x => ?_
    have := abs_real_inner_le_norm e x
    rw [he, one_mul] at this
    rw [abs_pow]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) this 2]
  have L3 : MemLp (fun x : E => ‖x‖ ^ 2) 2 μ := by
    rw [hμ]
    refine memLp_gauss _ (C := 1) (by fun_prop) fun x => ?_
    rw [abs_of_nonneg (by positivity)]; linarith
  have b1 := abs_le.mp hK.le
  have b2 : cos (K * ang h) ^ 2 ≤ 1 := cos_sq_le_one _
  have b3 : (-1 : ℝ) ≤ cos (K * ang h) ^ 2 := by nlinarith [sq_nonneg (cos (K * ang h))]
  exact ⟨auto_eig mm st (by fun_prop) L1 (fun x => (lin_eig _ _ e x).1) V1 b1.1 b1.2,
    auto_eig mm st (by fun_prop) L2 (fun x => (lin_eig _ _ e x).2.1) V2 b3 b2,
    auto_eig mm st (by fun_prop) L3 (fun x => (lin_eig _ _ e x).2.2) V3 b3 b2⟩

end hmc

/-- `K φ_h → ϑ` when `h → 0` and `K h → ϑ`. -/
theorem ang_lim {ι : Type*} {l : Filter ι} {h : ι → ℝ} {K : ι → ℕ} {ϑ : ℝ} (h0 : ∀ i, 0 < h i) (hh : Tendsto h l (𝓝 0))
    (hK : Tendsto (fun i => K i * h i) l (𝓝 ϑ)) : Tendsto (fun i => K i * ang (h i)) l (𝓝 ϑ) := by
  have d : HasDerivAt ang 1 0 := by
    have d1 : HasDerivAt (fun h : ℝ => h / 2) (1 / 2) 0 := (hasDerivAt_id 0).div_const 2
    have d2 : HasDerivAt arcsin (1 / √(1 - (0 / 2 : ℝ) ^ 2)) (0 / 2) := hasDerivAt_arcsin (by norm_num) (by norm_num)
    have := (d2.comp (0 : ℝ) d1).const_mul 2
    simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, sqrt_one, div_one, one_mul] at this
    exact this.congr_deriv (by norm_num)
  have sl : Tendsto (fun i => ang (h i) / h i) l (𝓝 1) := by
    have hw : Tendsto h l (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨hh, .of_forall fun i => (h0 i).ne'⟩
    have := (hasDerivAt_iff_tendsto_slope.mp d).comp hw
    refine this.congr fun i => ?_
    simp [slope_def_field, ang]
  have := hK.mul sl
  rw [mul_one] at this
  exact this.congr fun i => by have := (h0 i).ne'; field_simp

end RTS.RadiusHmc
