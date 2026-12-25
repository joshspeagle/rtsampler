import RTS.LargeData.Window.JoinCouplings
import RTS.LargeData.GaussianRates.LaggedAutocorrelation
import RTS.LargeData.CostLargeData.SumFromCovariances

/-!
# The second moment of a sum along a run (paper: `cor:ld-cost`)

A chain with one stationary law and a function `f` of the state with stationary mean zero. Two copies of the chain with the same random numbers come together: the mean square
of the difference of the values of `f` after `j` steps is at most `c² (1 - r) ^ j` (`Near`). Then the second moment of the sum of the values of `f` along `k` steps is `k R` up to
`48 c² / r²`, from every start (`run_sum`). The number `R` is the sum of all autocovariances (`rate`).

* `prod_close`: means of products of functions that are close in mean square.
* `mean_two`: the mean of the product of two values of `f` along a run, in terms of the kernel.
* `up_memLp`, `up_pair`: the mean of `f` after `n` steps as a function of the start.
* `cov_close`: the covariances from any start approach the stationary ones.
* `run_sum`: the statement above.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped ENNReal

namespace RTS.BigCostPath

open RandomStep RateTransport RateStationary RateEss BigCostSum
open GrowRuns (run run_meas)
open GelRun (run_joint)
open BigWinGlue (law_run lint_run)
open CostSequential (draws next past past_mono)

section products

variable {X : Type*} [MeasurableSpace X] {Q : Measure X}

/-- The Cauchy-Schwarz inequality with given bounds of the root mean squares. -/
theorem abs_prod_le [IsProbabilityMeasure Q] {f g : X → ℝ} (hf : MemLp f 2 Q) (hg : MemLp g 2 Q) {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (h1 : ∫ o, f o ^ 2 ∂Q ≤ x ^ 2)
    (h2 : ∫ o, g o ^ 2 ∂Q ≤ y ^ 2) : |∫ o, f o * g o ∂Q| ≤ x * y := by
  refine abs_le_of_sq_le_sq ((cs2 hf hg).trans ?_) (by positivity)
  rw [mul_pow]
  exact mul_le_mul h1 h2 (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)

/-- **Products of close functions have close means.** -/
theorem prod_close [IsProbabilityMeasure Q] {a a' b b' : X → ℝ} (ha : MemLp a 2 Q) (ha' : MemLp a' 2 Q) (hb : MemLp b 2 Q) (hb' : MemLp b' 2 Q) {c s t : ℝ} (c0 : 0 ≤ c)
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (h1 : ∫ o, a o ^ 2 ∂Q ≤ c ^ 2) (h2 : ∫ o, (a o - a' o) ^ 2 ∂Q ≤ (c * s) ^ 2) (h3 : ∫ o, b o ^ 2 ∂Q ≤ (c * t) ^ 2)
    (h4 : ∫ o, (b o - b' o) ^ 2 ∂Q ≤ (c * (s * t)) ^ 2) : |∫ o, a' o * b' o ∂Q - ∫ o, a o * b o ∂Q| ≤ 3 * c ^ 2 * (s * t) := by
  have da := ha.sub ha'
  have db := hb.sub hb'
  have k1 := abs_prod_le da db (by positivity) (by positivity) h2 h4
  have k2 := abs_prod_le da hb (by positivity) (by positivity) h2 h3
  have k3 := abs_prod_le ha db (by positivity) (by positivity) h1 h4
  have e : ∀ o, a' o * b' o = (a - a') o * (b - b') o + -((a - a') o * b o) + -(a o * (b - b') o) + a o * b o := fun o => by simp only [Pi.sub_apply]; ring
  have i1 : Integrable (fun o => (a - a') o * (b - b') o) Q := da.integrable_mul db
  have i2 : Integrable (fun o => (a - a') o * b o) Q := da.integrable_mul hb
  have i3 : Integrable (fun o => a o * (b - b') o) Q := ha.integrable_mul db
  have i4 : Integrable (fun o => a o * b o) Q := ha.integrable_mul hb
  have E : ∫ o, a' o * b' o ∂Q = ∫ o, (a - a') o * (b - b') o ∂Q + -∫ o, (a - a') o * b o ∂Q + -∫ o, a o * (b - b') o ∂Q + ∫ o, a o * b o ∂Q := by
    have n2 : Integrable (fun o => -((a - a') o * b o)) Q := i2.neg
    have n3 : Integrable (fun o => -(a o * (b - b') o)) Q := i3.neg
    have s2 : Integrable (fun o => (a - a') o * (b - b') o + -((a - a') o * b o)) Q := i1.add n2
    have s3 : Integrable (fun o => (a - a') o * (b - b') o + -((a - a') o * b o) + -(a o * (b - b') o)) Q := s2.add n3
    simp only [e]
    rw [integral_add s3 i4, integral_add s2 n3, integral_add i1 n2, integral_neg, integral_neg]
  have k4 : c * s * (c * (s * t)) ≤ c ^ 2 * (s * t) := by
    calc c * s * (c * (s * t)) = c ^ 2 * (s * t) * s := by ring
      _ ≤ c ^ 2 * (s * t) * 1 := by gcongr
      _ = _ := mul_one _
  rw [E]
  have t1 := abs_le.mp k1
  have t2 := abs_le.mp k2
  have t3 := abs_le.mp k3
  rw [abs_le]
  constructor <;> nlinarith

/-- From the upper integral of a square to the integral. -/
theorem sq_of_lint {f : X → ℝ} (mf : AEStronglyMeasurable f Q) {D : ℝ} (D0 : 0 ≤ D) (h : ∫⁻ o, ENNReal.ofReal (f o ^ 2) ∂Q ≤ ENNReal.ofReal D) :
    MemLp f 2 Q ∧ ∫ o, f o ^ 2 ∂Q ≤ D := by
  have i : Integrable (fun o => f o ^ 2) Q := by
    refine ⟨mf.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun o => sq_nonneg _)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq mf).mpr i, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff D0]
  exact (ofReal_integral_eq_lintegral_ofReal i (.of_forall fun o => sq_nonneg _)).trans_le h

end products

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ] {F : Z → W → Z}

/-- The kernel of one step. -/
noncomputable abbrev Pk (ρ : Measure W) (F : Z → W → Z) : Kernel Z Z := rk ρ fun q : Z × W => F q.1 q.2

/-- The kernel of one step of two copies with the same random numbers. -/
noncomputable abbrev Pk2 (ρ : Measure W) (F : Z → W → Z) : Kernel (Z × Z) (Z × Z) := rk ρ (twin fun q : Z × W => F q.1 q.2)

/-- The states after `i` and after `i + n` steps, from a fixed start. -/
theorem lint_two (mF : Measurable fun q : Z × W => F q.1 q.2) (z : Z) (i n : ℕ) : ∀ {g : Z × Z → ℝ≥0∞}, Measurable g →
    ∫⁻ u, g (run F z u i, run F z u (i + n)) ∂draws ρ = ∫⁻ u, ∫⁻ y, g (run F z u i, y) ∂(Pk ρ F ^ n : Kernel Z Z) (run F z u i) ∂draws ρ := by
  have mk := rk_markov (ν := ρ) mF
  induction n with
  | zero =>
    intro g mg
    refine lintegral_congr fun u => ?_
    exact (lint_pow_zero (Pk ρ F) (f := fun y => g (run F z u i, y)) (by fun_prop) _).symm
  | succ n ih =>
    intro g mg
    have m1 : Measurable fun q : (Z × Z) × W => g (q.1.1, F q.1.2 q.2) :=
      mg.comp ((measurable_fst.comp measurable_fst).prodMk (mF.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have mX : Measurable[past W (i + n)] fun u => (run F z u i, run F z u (i + n)) :=
      ((run_meas mF z i).mono (past_mono (Nat.le_add_right i n)) le_rfl).prodMk (run_meas mF z (i + n))
    have m2 : Measurable fun q : Z × Z => ∫⁻ w, g (q.1, F q.2 w) ∂ρ := m1.lintegral_prod_right'
    refine (next mX m1 (ν := ρ)).trans ((ih m2).trans (lintegral_congr fun u => ?_))
    obtain ⟨a, ha⟩ : ∃ a, a = run F z u i := ⟨_, rfl⟩
    rw [← ha]
    have m3 : Measurable fun y => g (a, y) := by fun_prop
    rw [pow_succ']
    refine Eq.trans ?_ (Kernel.lintegral_comp (Pk ρ F) (Pk ρ F ^ n : Kernel Z Z) a m3).symm
    exact lintegral_congr fun y => (lint_rk mF m3 y).symm

/-- **The joint law of the states after `i` and after `i + n` steps.** -/
theorem law_two (mF : Measurable fun q : Z × W => F q.1 q.2) (μ : Measure Z) [IsProbabilityMeasure μ] (i n : ℕ) :
    (μ.prod (draws ρ)).map (fun o => (run F o.1 o.2 i, run F o.1 o.2 (i + n))) = ((Pk ρ F ^ i : Kernel Z Z) ∘ₘ μ) ⊗ₘ (Pk ρ F ^ n : Kernel Z Z) := by
  have mk := rk_markov (ν := ρ) mF
  have mkn := pow_markov (Pk ρ F) n
  have mki := pow_markov (Pk ρ F) i
  have mp := (run_joint mF i).prodMk (run_joint mF (i + n))
  refine Measure.ext_of_lintegral _ fun g mg => ?_
  have m1 : Measurable fun a => ∫⁻ y, g (a, y) ∂(Pk ρ F ^ n : Kernel Z Z) a := mg.lintegral_kernel_prod_right'
  rw [lintegral_map mg mp, Measure.lintegral_compProd mg, lint_comp _ _ m1]
  refine (lintegral_prod _ (mg.comp mp).aemeasurable).trans (lintegral_congr fun z => ?_)
  exact (lint_two mF z i n mg).trans (lint_run mF z i m1)

section function

variable {f : Z → ℝ}

/-- Square integrability along a run. -/
theorem run_memLp (mF : Measurable fun q : Z × W => F q.1 q.2) (mf : Measurable f) (μ : Measure Z) [IsProbabilityMeasure μ] (i : ℕ) :
    MemLp (fun o : Z × (ℕ → W) => f (run F o.1 o.2 i)) 2 (μ.prod (draws ρ)) ↔ MemLp f 2 ((Pk ρ F ^ i : Kernel Z Z) ∘ₘ μ) := by
  rw [← law_run mF μ i, memLp_map_measure_iff mf.aestronglyMeasurable (run_joint mF i).aemeasurable]; rfl

/-- **The mean of a product along a run.** -/
theorem mean_two (mF : Measurable fun q : Z × W => F q.1 q.2) (mf : Measurable f) (μ : Measure Z) [IsProbabilityMeasure μ] (i n : ℕ)
    (h1 : MemLp f 2 ((Pk ρ F ^ i : Kernel Z Z) ∘ₘ μ)) (h2 : MemLp f 2 ((Pk ρ F ^ (i + n) : Kernel Z Z) ∘ₘ μ)) :
    ∫ o : Z × (ℕ → W), f (run F o.1 o.2 i) * f (run F o.1 o.2 (i + n)) ∂μ.prod (draws ρ) = ∫ z, f z * up (Pk ρ F) f n z ∂((Pk ρ F ^ i : Kernel Z Z) ∘ₘ μ) := by
  have mk := rk_markov (ν := ρ) mF
  have mkn := pow_markov (Pk ρ F) n
  have mki := pow_markov (Pk ρ F) i
  have mp := (run_joint mF i).prodMk (run_joint mF (i + n))
  have mφ : Measurable fun p : Z × Z => f p.1 * f p.2 := (mf.comp measurable_fst).mul (mf.comp measurable_snd)
  have i0 : Integrable (fun o : Z × (ℕ → W) => f (run F o.1 o.2 i) * f (run F o.1 o.2 (i + n))) (μ.prod (draws ρ)) :=
    ((run_memLp mF mf μ i).mpr h1).integrable_mul ((run_memLp mF mf μ (i + n)).mpr h2)
  have i1 : Integrable (fun p : Z × Z => f p.1 * f p.2) (((Pk ρ F ^ i : Kernel Z Z) ∘ₘ μ) ⊗ₘ (Pk ρ F ^ n : Kernel Z Z)) := by
    rw [← law_two mF μ i n, integrable_map_measure mφ.aestronglyMeasurable mp.aemeasurable]; exact i0
  have e : ∫ o : Z × (ℕ → W), f (run F o.1 o.2 i) * f (run F o.1 o.2 (i + n)) ∂μ.prod (draws ρ) =
      ∫ p, f p.1 * f p.2 ∂((μ.prod (draws ρ)).map (fun o => (run F o.1 o.2 i, run F o.1 o.2 (i + n)))) :=
    (integral_map (f := fun p : Z × Z => f p.1 * f p.2) mp.aemeasurable mφ.aestronglyMeasurable).symm
  rw [e, law_two mF μ i n, Measure.integral_compProd i1]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change ∫ y, f z * f y ∂(Pk ρ F ^ n : Kernel Z Z) z = f z * ∫ y, f y ∂(Pk ρ F ^ n : Kernel Z Z) z
  exact integral_const_mul _ _

/-- **The mean of `f` after `n` steps** exists for almost every start and is square integrable. -/
theorem up_memLp (mF : Measurable fun q : Z × W => F q.1 q.2) (mf : Measurable f) {η : Measure Z} [IsProbabilityMeasure η] (n : ℕ)
    (h : MemLp f 2 ((Pk ρ F ^ n : Kernel Z Z) ∘ₘ η)) : (∀ᵐ z ∂η, Integrable f ((Pk ρ F ^ n : Kernel Z Z) z)) ∧ MemLp (up (Pk ρ F) f n) 2 η := by
  have mk := rk_markov (ν := ρ) mF
  have mkn := pow_markov (Pk ρ F) n
  have m2 := (mf.pow_const 2).ennreal_ofReal
  have fin : ∫⁻ z, ∫⁻ w, ENNReal.ofReal (f w ^ 2) ∂(Pk ρ F ^ n : Kernel Z Z) z ∂η < ⊤ := by
    rw [← lint_comp _ _ m2]
    have := h.integrable_sq.2
    rwa [hasFiniteIntegral_iff_ofReal (.of_forall fun o => sq_nonneg _)] at this
  refine ⟨?_, memLp_of_lint (up_meas _ mf n) (ne_top_of_le_ne_top fin.ne (lintegral_mono fun z => jens mf))⟩
  filter_upwards [ae_lt_top m2.lintegral_kernel fin.ne] with z hz
  exact (memLp_of_lint mf hz.ne).integrable one_le_two

/-- **The means after `n` steps of two copies** are at least as close as the copies. -/
theorem up_pair (mF : Measurable fun q : Z × W => F q.1 q.2) (mf : Measurable f) {Q : Measure (Z × Z)} [IsProbabilityMeasure Q] (n : ℕ)
    (h1 : MemLp f 2 ((Pk ρ F ^ n : Kernel Z Z) ∘ₘ Q.map Prod.fst)) (h2 : MemLp f 2 ((Pk ρ F ^ n : Kernel Z Z) ∘ₘ Q.map Prod.snd)) :
    ∫⁻ p, ENNReal.ofReal ((up (Pk ρ F) f n p.1 - up (Pk ρ F) f n p.2) ^ 2) ∂Q ≤
      ∫⁻ q, ENNReal.ofReal ((f q.1 - f q.2) ^ 2) ∂((Pk2 ρ F ^ n : Kernel (Z × Z) (Z × Z)) ∘ₘ Q) := by
  have mk := rk_markov (ν := ρ) mF
  have mk' := rk_markov (ν := ρ) (twin_meas mF)
  have mkn := pow_markov (Pk ρ F) n
  have mkn' := pow_markov (Pk2 ρ F) n
  have p1 : IsProbabilityMeasure (Q.map Prod.fst) := (isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have p2 : IsProbabilityMeasure (Q.map Prod.snd) := (isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have mg : Measurable fun q : Z × Z => ENNReal.ofReal ((f q.1 - f q.2) ^ 2) :=
    (((mf.comp measurable_fst).sub (mf.comp measurable_snd)).pow_const 2).ennreal_ofReal
  have a1 : ∀ᵐ p ∂Q, Integrable f ((Pk ρ F ^ n : Kernel Z Z) p.1) := ae_of_ae_map measurable_fst.aemeasurable (up_memLp mF mf n h1).1
  have a2 : ∀ᵐ p ∂Q, Integrable f ((Pk ρ F ^ n : Kernel Z Z) p.2) := ae_of_ae_map measurable_snd.aemeasurable (up_memLp mF mf n h2).1
  rw [lint_comp _ _ mg]
  refine lintegral_mono_ae ?_
  filter_upwards [a1, a2] with p i1 i2
  obtain ⟨T, hT⟩ : ∃ T, T = (Pk2 ρ F ^ n : Kernel (Z × Z) (Z × Z)) p := ⟨_, rfl⟩
  have t1 : T.map Prod.fst = (Pk ρ F ^ n : Kernel Z Z) p.1 := Measure.ext_of_lintegral _ fun φ mφ => by
    rw [lintegral_map mφ measurable_fst, hT, marg_fst mF mφ]
  have t2 : T.map Prod.snd = (Pk ρ F ^ n : Kernel Z Z) p.2 := Measure.ext_of_lintegral _ fun φ mφ => by
    rw [lintegral_map mφ measurable_snd, hT, marg_snd mF mφ]
  have pT : IsProbabilityMeasure T := by rw [hT]; infer_instance
  have j1 : Integrable (fun q : Z × Z => f q.1) T := by rw [← t1] at i1; exact i1.comp_measurable measurable_fst
  have j2 : Integrable (fun q : Z × Z => f q.2) T := by rw [← t2] at i2; exact i2.comp_measurable measurable_snd
  have e : up (Pk ρ F) f n p.1 - up (Pk ρ F) f n p.2 = ∫ q, (f q.1 - f q.2) ∂T := by
    rw [integral_sub j1 j2, up, up, ← t1, ← t2, integral_map measurable_fst.aemeasurable mf.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable mf.aestronglyMeasurable]
  rw [e, ← hT]
  exact jens ((mf.comp measurable_fst).sub (mf.comp measurable_snd))

/-- **Two copies come together.** `Q` is the joint law of the starts, and the two copies use the same random numbers. The mean square of the difference of the values of `f` after `j` steps
is at most `c² (1 - r) ^ j`. -/
def Near (ρ : Measure W) (F : Z → W → Z) (f : Z → ℝ) (c r : ℝ) (Q : Measure (Z × Z)) : Prop :=
  ∀ j : ℕ, ∫⁻ q, ENNReal.ofReal ((f q.1 - f q.2) ^ 2) ∂((Pk2 ρ F ^ j : Kernel (Z × Z) (Z × Z)) ∘ₘ Q) ≤ ENNReal.ofReal (c ^ 2 * (1 - r) ^ j)

/-- **The sum of all autocovariances** of `f` under the law `a`, for a function with mean zero. -/
noncomputable def rate (P : Kernel Z Z) (a : Measure Z) (f : Z → ℝ) : ℝ := ∫ z, f z * up P f 0 z ∂a + 2 * ∑' n : ℕ, ∫ z, f z * up P f (n + 1) z ∂a

variable {μs μ : Measure Z} [IsProbabilityMeasure μs] [IsProbabilityMeasure μ] {c r : ℝ}

/-- The mean squares for the stationary law. -/
theorem stat_sq (mF : Measurable fun q : Z × W => F q.1 q.2) (mf : Measurable f) (inv : Pk ρ F ∘ₘ μs = μs) (f2 : MemLp f 2 μs) (f0 : ∫ z, f z ∂μs = 0) (r1 : r ≤ 1)
    (hs : Near ρ F f c r (μs.prod μs)) (n : ℕ) : MemLp (up (Pk ρ F) f n) 2 μs ∧ ∫ z, up (Pk ρ F) f n z ^ 2 ∂μs ≤ c ^ 2 * (1 - r) ^ n := by
  have mk := rk_markov (ν := ρ) mF
  have mkn := pow_markov (Pk ρ F) n
  have invn := inv_pow inv n
  have p0 : 0 ≤ (1 - r) ^ n := pow_nonneg (by linarith) n
  have f1 : Integrable f μs := f2.integrable one_le_two
  have u2 : MemLp (up (Pk ρ F) f n) 2 μs := (up_memLp mF mf n (by rw [invn]; exact f2)).2
  refine ⟨u2, ?_⟩
  have m1 : (μs.prod μs).map Prod.fst = μs := by simp
  have m2 : (μs.prod μs).map Prod.snd = μs := by simp
  have k := (up_pair mF mf (Q := μs.prod μs) n (by rw [m1, invn]; exact f2) (by rw [m2, invn]; exact f2)).trans (hs n)
  have mean : ∫ z, up (Pk ρ F) f n z ∂μs = 0 := by
    have := int_comp (Pk ρ F ^ n : Kernel Z Z) μs (f := f) (by rw [invn]; exact f1)
    rw [invn, f0] at this
    exact this.symm
  obtain ⟨i, e⟩ := two_copies u2
  rw [mean] at e
  simp only [sub_zero] at e
  have : ∫ p, (up (Pk ρ F) f n p.1 - up (Pk ρ F) f n p.2) ^ 2 ∂(μs.prod μs) ≤ c ^ 2 * (1 - r) ^ n := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
    exact (ofReal_integral_eq_lintegral_ofReal i (.of_forall fun x => sq_nonneg _)).trans_le k
  have : 0 ≤ ∫ z, up (Pk ρ F) f n z ^ 2 ∂μs := integral_nonneg fun _ => sq_nonneg _
  linarith

/-- The mean of `f` after no step is `f`. -/
theorem up_zero (mf : Measurable f) (P : Kernel Z Z) (z : Z) : up P f 0 z = f z := by
  rw [up, pow_zero]
  exact (integral_congr_ae (.of_forall fun _ => rfl)).trans (by rw [show (1 : Kernel Z Z) = Kernel.id from rfl, Kernel.id_apply, integral_dirac' _ _ mf.stronglyMeasurable])

/-- **The covariances from any start approach the stationary ones**, and the stationary ones decrease. The start of the first copy has the stationary law, and `q = √(1 - r)`. -/
theorem cov_close (mF : Measurable fun q : Z × W => F q.1 q.2) (mf : Measurable f) (inv : Pk ρ F ∘ₘ μs = μs) (f2 : MemLp f 2 μs) (f0 : ∫ z, f z ∂μs = 0) (c0 : 0 ≤ c)
    (r0 : 0 < r) (r1 : r ≤ 1) (hs : Near ρ F f c r (μs.prod μs)) (hμ : Near ρ F f c r (μs.prod μ)) :
    (∀ i : ℕ, MemLp f 2 ((Pk ρ F ^ i : Kernel Z Z) ∘ₘ μ)) ∧ (∀ n, |∫ z, f z * up (Pk ρ F) f n z ∂μs| ≤ c ^ 2 * √(1 - r) ^ n) ∧
      ∀ i n, |∫ z, f z * up (Pk ρ F) f n z ∂((Pk ρ F ^ i : Kernel Z Z) ∘ₘ μ) - ∫ z, f z * up (Pk ρ F) f n z ∂μs| ≤ 3 * c ^ 2 * √(1 - r) ^ (i + n) := by
  have mk := rk_markov (ν := ρ) mF
  have mk' := rk_markov (ν := ρ) (twin_meas mF)
  obtain ⟨q0, q1, q2, -⟩ := gap_sq r0 r1
  obtain ⟨q, hq⟩ : ∃ q, q = √(1 - r) := ⟨_, rfl⟩
  rw [← hq] at q0 q1 q2 ⊢
  have pw : ∀ n : ℕ, c ^ 2 * (1 - r) ^ n = (c * q ^ n) ^ 2 := fun n => by rw [← q2]; ring
  have fs : ∫ z, f z ^ 2 ∂μs ≤ c ^ 2 := by
    have := (stat_sq mF mf inv f2 f0 r1 hs 0).2
    simpa only [up_zero mf, pow_zero, mul_one] using this
  -- the coupling after `i` steps
  have cp : ∀ i : ℕ, (Pk2 ρ F ^ i : Kernel (Z × Z) (Z × Z)) ∘ₘ (μs.prod μ) ∈ Cpl μs ((Pk ρ F ^ i : Kernel Z Z) ∘ₘ μ) := fun i => by
    have := cpl_pow (μ := ρ) (F := fun q : Z × W => F q.1 q.2) mF (a := μs) (b := μ) (Q := μs.prod μ) ⟨by simp, by simp⟩ i
    rwa [inv_pow inv i] at this
  have fi : ∀ i : ℕ, MemLp f 2 ((Pk ρ F ^ i : Kernel Z Z) ∘ₘ μ) := fun i => by
    have mki := pow_markov (Pk2 ρ F) i
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = (Pk2 ρ F ^ i : Kernel (Z × Z) (Z × Z)) ∘ₘ (μs.prod μ) := ⟨_, rfl⟩
    have c1 := cp i
    have h := hμ i
    rw [← hQ] at c1 h
    have d := (sq_of_lint ((mf.comp measurable_fst).sub (mf.comp measurable_snd)).aestronglyMeasurable (mul_nonneg (sq_nonneg c) (pow_nonneg (by linarith) i)) h).1
    have a : MemLp (fun p : Z × Z => f p.1) 2 Q := by
      have := f2
      rw [← c1.1, memLp_map_measure_iff mf.aestronglyMeasurable measurable_fst.aemeasurable] at this
      exact this
    have b := a.sub d
    rw [← c1.2, memLp_map_measure_iff mf.aestronglyMeasurable measurable_snd.aemeasurable]
    refine b.ae_eq (.of_forall fun p => ?_)
    simp
  refine ⟨fi, fun n => ?_, fun i n => ?_⟩
  · obtain ⟨u2, us⟩ := stat_sq mF mf inv f2 f0 r1 hs n
    rw [pw] at us
    refine (abs_prod_le f2 u2 c0 (by positivity) fs us).trans (le_of_eq ?_)
    ring
  · have mki := pow_markov (Pk2 ρ F) i
    obtain ⟨u2, us⟩ := stat_sq mF mf inv f2 f0 r1 hs n
    rw [pw] at us
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = (Pk2 ρ F ^ i : Kernel (Z × Z) (Z × Z)) ∘ₘ (μs.prod μ) := ⟨_, rfl⟩
    have c1 := cp i
    have h := hμ i
    rw [← hQ] at c1 h
    have pQ : IsProbabilityMeasure Q := cpl_prob c1
    have mu := up_meas (Pk ρ F) mf n
    -- square integrability under the coupling
    have to1 : ∀ {g : Z → ℝ}, Measurable g → MemLp g 2 μs → MemLp (fun p : Z × Z => g p.1) 2 Q := fun {g} mg hg => by
      rw [← c1.1, memLp_map_measure_iff mg.aestronglyMeasurable measurable_fst.aemeasurable] at hg; exact hg
    have to2 : ∀ {g : Z → ℝ}, Measurable g → MemLp g 2 ((Pk ρ F ^ i : Kernel Z Z) ∘ₘ μ) → MemLp (fun p : Z × Z => g p.2) 2 Q := fun {g} mg hg => by
      rw [← c1.2, memLp_map_measure_iff mg.aestronglyMeasurable measurable_snd.aemeasurable] at hg; exact hg
    have in1 : ∀ {g : Z → ℝ}, Measurable g → ∫ z, g z ∂μs = ∫ p, g p.1 ∂Q := fun {g} mg => by
      conv_lhs => rw [← c1.1]
      exact integral_map measurable_fst.aemeasurable mg.aestronglyMeasurable
    have in2 : ∀ {g : Z → ℝ}, Measurable g → ∫ z, g z ∂((Pk ρ F ^ i : Kernel Z Z) ∘ₘ μ) = ∫ p, g p.2 ∂Q := fun {g} mg => by
      conv_lhs => rw [← c1.2]
      exact integral_map measurable_snd.aemeasurable mg.aestronglyMeasurable
    have add : (Pk ρ F ^ n : Kernel Z Z) ∘ₘ ((Pk ρ F ^ i : Kernel Z Z) ∘ₘ μ) = (Pk ρ F ^ (i + n) : Kernel Z Z) ∘ₘ μ := by
      rw [Measure.comp_assoc, add_comm i n, pow_add]; rfl
    have add2 : (Pk2 ρ F ^ n : Kernel (Z × Z) (Z × Z)) ∘ₘ Q = (Pk2 ρ F ^ (i + n) : Kernel (Z × Z) (Z × Z)) ∘ₘ (μs.prod μ) := by
      rw [hQ, Measure.comp_assoc, add_comm i n, pow_add]; rfl
    have mkZ := pow_markov (Pk ρ F) i
    have u2' : MemLp (up (Pk ρ F) f n) 2 ((Pk ρ F ^ i : Kernel Z Z) ∘ₘ μ) := (up_memLp mF mf n (by rw [add]; exact fi (i + n))).2
    have d1 := (sq_of_lint ((mf.comp measurable_fst).sub (mf.comp measurable_snd)).aestronglyMeasurable (mul_nonneg (sq_nonneg c) (pow_nonneg (by linarith) i)) h).2
    have d2 := (sq_of_lint (Q := Q) ((mu.comp measurable_fst).sub (mu.comp measurable_snd)).aestronglyMeasurable
      (mul_nonneg (sq_nonneg c) (pow_nonneg (by linarith : 0 ≤ 1 - r) (i + n)))
      ((up_pair mF mf n (by rw [c1.1, inv_pow inv n]; exact f2) (by rw [c1.2, add]; exact fi (i + n))).trans (by rw [add2]; exact hμ (i + n)))).2
    rw [pw] at d1 d2
    have b1 : ∫ p : Z × Z, f p.1 ^ 2 ∂Q ≤ c ^ 2 := by rw [← in1 (mf.pow_const 2)]; exact fs
    have b2 : ∫ p : Z × Z, up (Pk ρ F) f n p.1 ^ 2 ∂Q ≤ (c * q ^ n) ^ 2 := by rw [← in1 (mu.pow_const 2)]; exact us
    rw [pow_add] at d2 ⊢
    have mm : Measurable fun z => f z * up (Pk ρ F) f n z := mf.mul mu
    rw [in1 mm, in2 mm]
    exact prod_close (to1 mf f2) (to2 mf (fi i)) (to1 mu u2) (to2 mu u2') c0 (pow_nonneg q0 i) (pow_le_one₀ q0 q1.le) (pow_nonneg q0 n) b1 d1 b2 d2

/-- **The second moment of a sum along a run.** From every start `μ` the second moment of the sum of the values of `f` after the steps `1, …, k` is `k` times the sum of all autocovariances,
up to an error that does not depend on `k`. The hypotheses are the approach of two copies when the first one starts from the stationary law `μs` and the second one from `μs` or from `μ`. -/
theorem run_sum (mF : Measurable fun q : Z × W => F q.1 q.2) (mf : Measurable f) (inv : Pk ρ F ∘ₘ μs = μs) (f2 : MemLp f 2 μs) (f0 : ∫ z, f z ∂μs = 0) (c0 : 0 ≤ c)
    (r0 : 0 < r) (r1 : r ≤ 1) (hs : Near ρ F f c r (μs.prod μs)) (hμ : Near ρ F f c r (μs.prod μ)) :
    (∀ i : ℕ, MemLp (fun o : Z × (ℕ → W) => f (run F o.1 o.2 i)) 2 (μ.prod (draws ρ))) ∧ ∀ k : ℕ,
      |∫ o : Z × (ℕ → W), (∑ j ∈ range k, f (run F o.1 o.2 (j + 1))) ^ 2 ∂μ.prod (draws ρ) - k * rate (Pk ρ F) μs f| ≤ 48 * c ^ 2 / r ^ 2 := by
  obtain ⟨fi, hA, hT⟩ := cov_close mF mf inv f2 f0 c0 r0 r1 hs hμ
  obtain ⟨q0, q1, q2, gap⟩ := gap_sq r0 r1
  obtain ⟨q, hq⟩ : ∃ q, q = √(1 - r) := ⟨_, rfl⟩
  rw [← hq] at q0 q1 q2 gap hA hT
  have L : ∀ i : ℕ, MemLp (fun o : Z × (ℕ → W) => f (run F o.1 o.2 i)) 2 (μ.prod (draws ρ)) := fun i => (run_memLp mF mf μ i).mpr (fi i)
  refine ⟨L, fun k => ?_⟩
  obtain ⟨A, hAd⟩ : ∃ A : ℕ → ℝ, A = fun n => ∫ z, f z * up (Pk ρ F) f n z ∂μs := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T : ℕ → ℕ → ℝ, T = fun i n => ∫ o : Z × (ℕ → W), f (run F o.1 o.2 (i + 1)) * f (run F o.1 o.2 (i + 1 + n)) ∂μ.prod (draws ρ) := ⟨_, rfl⟩
  obtain ⟨V, hVd⟩ : ∃ V : ℕ → ℝ, V = fun k => ∫ o : Z × (ℕ → W), (∑ j ∈ range k, f (run F o.1 o.2 (j + 1))) ^ 2 ∂μ.prod (draws ρ) := ⟨_, rfl⟩
  have s := sum_bound (T := T) (A := A) (V := V) (c := 3 * c ^ 2) (q := q) (by positivity) q0 q1 (fun n => by
      rw [hAd]
      refine (hA n).trans ?_
      have : 0 ≤ c ^ 2 * q ^ n := by positivity
      linarith) (fun i n => by
      rw [hTd, hAd]
      simp only
      rw [mean_two mF mf μ (i + 1) n (fi _) (fi _)]
      refine (hT (i + 1) n).trans ?_
      have : q ^ (i + 1 + n) ≤ q ^ (i + n) := pow_le_pow_of_le_one q0 q1.le (by omega)
      gcongr) (by rw [hVd]; simp) (fun k => by
      rw [hVd, hTd]
      simp only
      have i1 : ∀ i, Integrable (fun o : Z × (ℕ → W) => f (run F o.1 o.2 (i + 1)) * f (run F o.1 o.2 (k + 1))) (μ.prod (draws ρ)) := fun i => (L _).integrable_mul (L _)
      have M : MemLp (fun o : Z × (ℕ → W) => ∑ j ∈ range k, f (run F o.1 o.2 (j + 1))) 2 (μ.prod (draws ρ)) := memLp_finsetSum _ fun j _ => L (j + 1)
      have e : ∀ o : Z × (ℕ → W), (∑ j ∈ range (k + 1), f (run F o.1 o.2 (j + 1))) ^ 2 = (∑ j ∈ range k, f (run F o.1 o.2 (j + 1))) ^ 2 +
          f (run F o.1 o.2 (k + 1)) ^ 2 + 2 * ∑ j ∈ range k, f (run F o.1 o.2 (j + 1)) * f (run F o.1 o.2 (k + 1)) := fun o => by
        rw [sum_range_succ, ← sum_mul]; ring
      simp only [e]
      rw [int3 M.integrable_sq (L (k + 1)).integrable_sq ((integrable_finsetSum _ fun i _ => i1 i).const_mul 2), integral_const_mul, integral_finsetSum _ fun i _ => i1 i]
      have e1 : ∀ o : Z × (ℕ → W), f (run F o.1 o.2 (k + 1)) * f (run F o.1 o.2 (k + 1 + 0)) = f (run F o.1 o.2 (k + 1)) ^ 2 := fun o => by rw [add_zero]; ring
      have e2 : ∑ i ∈ range k, ∫ o : Z × (ℕ → W), f (run F o.1 o.2 (i + 1)) * f (run F o.1 o.2 (i + 1 + (k - i))) ∂μ.prod (draws ρ) =
          ∑ i ∈ range k, ∫ o : Z × (ℕ → W), f (run F o.1 o.2 (i + 1)) * f (run F o.1 o.2 (k + 1)) ∂μ.prod (draws ρ) := sum_congr rfl fun i hi => by
        have : i + 1 + (k - i) = k + 1 := by have := mem_range.mp hi; omega
        rw [this]
      simp only [e1]
      rw [e2]; ring) k
  have R : A 0 + 2 * ∑' n, A (n + 1) = rate (Pk ρ F) μs f := by rw [hAd]; rfl
  rw [R, hVd] at s
  refine s.trans ?_
  calc 4 * (3 * c ^ 2) / (1 - q) ^ 2 = 12 * c ^ 2 * (1 / (1 - q) ^ 2) := by ring
    _ ≤ 12 * c ^ 2 * (4 / r ^ 2) := by gcongr
    _ = _ := by ring

end function

end RTS.BigCostPath
