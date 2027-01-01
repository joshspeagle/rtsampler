import RTS.Accuracy.Contraction.ContractionAutocorrelation

/-!
# From the error of one step to the bias (paper: `thm:explicit-bias`)

`P` is the kernel of the chain, `a` the law that one would like to sample and `μs` the stationary law of `P`. `tele` sums the errors
`∫ P g da - ∫ g da` of one step over the test functions `g = P^k f`. `unbdd` removes the bound on `f`.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RTS.NearTele

open RateTransport RateStationary RateEss RandomStep

section kernel

variable {Z : Type*} [MeasurableSpace Z] {P : Kernel Z Z} [IsMarkovKernel P] {f : Z → ℝ} {B : ℝ}

theorem int_bdd {a : Measure Z} [IsFiniteMeasure a] (mf : Measurable f) (hB : ∀ z, |f z| ≤ B) : Integrable f a :=
  Integrable.of_bound mf.aestronglyMeasurable B (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hB z)

theorem up_bdd (hB : ∀ z, |f z| ≤ B) (k : ℕ) (z : Z) : |up P f k z| ≤ B := by
  have := pow_markov P k
  have h := norm_integral_le_of_norm_le_const (μ := (P ^ k : Kernel Z Z) z) (f := f) (C := B)
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hB z)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

omit [IsMarkovKernel P] in
theorem up_zero (mf : Measurable f) (z : Z) : up P f 0 z = f z := by
  rw [up, pow_zero]
  change ∫ w, f w ∂(Kernel.id : Kernel Z Z) z = f z
  rw [Kernel.id_apply, integral_dirac' _ _ mf.stronglyMeasurable]

theorem up_succ (mf : Measurable f) (hB : ∀ z, |f z| ≤ B) (k : ℕ) (z : Z) : up P f (k + 1) z = ∫ y, up P f k y ∂P z := by
  have := pow_markov P k
  have := pow_markov P (k + 1)
  have e : (P ^ (k + 1) : Kernel Z Z) z = (P ^ k : Kernel Z Z) ∘ₘ P z := by
    rw [pow_succ]
    change ((P ^ k : Kernel Z Z) ∘ₖ P) z = _
    rw [Kernel.comp_apply]
  rw [up, e, int_comp (P ^ k) (P z) (by rw [← e]; exact int_bdd mf hB)]
  rfl

/-- **The bias is the sum of the errors of one step.** The test functions are the means `P^k f` of `f` after `k` steps. -/
theorem tele {a μs : Measure Z} [IsProbabilityMeasure a] (mf : Measurable f) (hB : ∀ z, |f z| ≤ B)
    (lim : ∀ z, Tendsto (fun n => up P f n z) atTop (𝓝 (∫ y, f y ∂μs))) {ε q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (ε0 : 0 ≤ ε)
    (one : ∀ k, |∫ z, (∫ y, up P f k y ∂P z) ∂a - ∫ z, up P f k z ∂a| ≤ ε * q ^ k) :
    |∫ y, f y ∂μs - ∫ y, f y ∂a| ≤ ε / (1 - q) := by
  have g0 : 0 < 1 - q := by linarith
  have sum : ∀ n : ℕ, |∫ z, up P f n z ∂a - ∫ y, f y ∂a| ≤ ε / (1 - q) * (1 - q ^ n) := fun n => by
    induction n with
    | zero => simp only [up_zero mf, sub_self, abs_zero, pow_zero, mul_zero, le_refl]
    | succ n ih =>
      have h := one n
      simp only [← up_succ mf hB n] at h
      calc _ = |(∫ z, up P f (n + 1) z ∂a - ∫ z, up P f n z ∂a) + (∫ z, up P f n z ∂a - ∫ y, f y ∂a)| := by congr 1; ring
        _ ≤ ε * q ^ n + ε / (1 - q) * (1 - q ^ n) := (abs_add_le _ _).trans (add_le_add h ih)
        _ = _ := by field_simp; ring
  have t1 : Tendsto (fun n => ∫ z, up P f n z ∂a) atTop (𝓝 (∫ _, (∫ y, f y ∂μs) ∂a)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B) (fun n => (up_meas P mf n).aestronglyMeasurable) (integrable_const B)
      (fun n => .of_forall fun z => ?_) (.of_forall lim)
    rw [Real.norm_eq_abs]; exact up_bdd hB n z
  rw [integral_const, probReal_univ, one_smul] at t1
  refine le_of_tendsto ((t1.sub_const (∫ y, f y ∂a)).abs) (.of_forall fun n => (sum n).trans ?_)
  have := pow_nonneg q0 n
  exact mul_le_of_le_one_right (by positivity) (by linarith)

end kernel

section moments

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- The bound on the test function is not needed when both laws have a mean distance. -/
theorem unbdd {a b : Measure E} [IsProbabilityMeasure a] [IsProbabilityMeasure b] (ia : Integrable (fun x => ‖x‖) a)
    (ib : Integrable (fun x => ‖x‖) b) {R : ℝ}
    (h : ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) → ∀ B, (∀ x, |f x| ≤ B) → |∫ x, f x ∂a - ∫ x, f x ∂b| ≤ R)
    {f : E → ℝ} (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) : |∫ x, f x ∂a - ∫ x, f x ∂b| ≤ R := by
  have cf : Continuous f := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]; exact hf x y).continuous
  obtain ⟨T, hT⟩ : ∃ T : ℕ → E → ℝ, T = fun (n : ℕ) x => max (-(n : ℝ)) (min (n : ℝ) (f x)) := ⟨_, rfl⟩
  have n0 : ∀ n : ℕ, (0 : ℝ) ≤ n := fun n => Nat.cast_nonneg n
  have cT : ∀ n, Continuous (T n) := fun n => by rw [hT]; fun_prop
  have T1 : ∀ n x, |T n x| ≤ n := fun n x => by
    rw [hT]; exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [n0 n]) (min_le_left _ _)⟩
  have T2 : ∀ n x, |T n x| ≤ |f x| := fun n x => by
    rw [hT]
    refine abs_le.mpr ⟨?_, max_le (by linarith [n0 n, abs_nonneg (f x)]) ((min_le_right _ _).trans (le_abs_self _))⟩
    exact (le_min (by linarith [n0 n, abs_nonneg (f x)]) (neg_abs_le _)).trans (le_max_right _ _)
  have T3 : ∀ n x y, |T n x - T n y| ≤ ‖x - y‖ := fun n x y => by
    rw [hT]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) (hf x y))))
  have T4 : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (f x)) := fun x => by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge |f x|
    filter_upwards [eventually_ge_atTop N] with n hn
    have : |f x| ≤ n := hN.trans (by exact_mod_cast hn)
    rw [hT]
    change f x = max (-(n : ℝ)) (min (n : ℝ) (f x))
    rw [min_eq_right ((le_abs_self _).trans this), max_eq_right (by linarith [neg_abs_le (f x)])]
  have key : ∀ (c : Measure E) [IsProbabilityMeasure c], Integrable (fun x => ‖x‖) c →
      Tendsto (fun n => ∫ x, T n x ∂c) atTop (𝓝 (∫ x, f x ∂c)) := fun c _ ic => by
    have i2 : Integrable (fun x => |f 0| + ‖x‖) c := (integrable_const _).add ic
    refine tendsto_integral_of_dominated_convergence (fun x => |f 0| + ‖x‖) (fun n => (cT n).aestronglyMeasurable) i2
      (fun n => .of_forall fun x => ?_) (.of_forall T4)
    rw [Real.norm_eq_abs]
    have := hf x 0
    rw [sub_zero] at this
    have := abs_sub_abs_le_abs_sub (f x) (f 0)
    linarith [T2 n x]
  exact le_of_tendsto ((key a ia).sub (key b ib)).abs (.of_forall fun n => h (T n) (T3 n) n (T1 n))

end moments

end RTS.NearTele
