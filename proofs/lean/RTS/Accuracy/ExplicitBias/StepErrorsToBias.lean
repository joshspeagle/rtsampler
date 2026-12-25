import RTS.Accuracy.Contraction.ContractionAutocorrelation

/-!
# From the error of one step to the bias (paper: `thm:explicit-bias`)

`P` is the kernel of the chain, `a` the law that one would like to sample and `μs` the stationary law of `P`. `tele` sums the errors
`∫ P g da - ∫ g da` of one step over the test functions `g = P^k f`. `up_lip` says that these test functions become flatter at the rate of
the contraction, and `up_lim` that they converge to the mean under the stationary law. `unbdd` removes the bound on `f`.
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

section coupled

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Z × Ω → Z} {f : Z → ℝ} {B : ℝ}

/-- A coupling with a small mean square cost bounds the difference of two means. -/
theorem cpl_bdd {a b : Measure Z} [IsProbabilityMeasure a] {Q : Measure (Z × Z)} (h : Q ∈ Cpl a b) (mf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) {g : Z × Z → ℝ} (hg : ∀ p : Z × Z, (f p.1 - f p.2) ^ 2 ≤ g p) {R : ℝ} (R0 : 0 ≤ R)
    (hR : ∫⁻ p, ENNReal.ofReal (g p) ∂Q ≤ ENNReal.ofReal R) : (∫ y, f y ∂a - ∫ y, f y ∂b) ^ 2 ≤ R := by
  have pQ := cpl_prob h
  have m1 : Measurable fun p : Z × Z => f p.1 := mf.comp measurable_fst
  have m2 : Measurable fun p : Z × Z => f p.2 := mf.comp measurable_snd
  have i1 : Integrable (fun p : Z × Z => f p.1) Q := int_bdd m1 fun p => hB p.1
  have i2 : Integrable (fun p : Z × Z => f p.2) Q := int_bdd m2 fun p => hB p.2
  have e1 : ∫ y, f y ∂a = ∫ p, f p.1 ∂Q := by
    rw [← h.1, integral_map measurable_fst.aemeasurable mf.aestronglyMeasurable]
  have e2 : ∫ y, f y ∂b = ∫ p, f p.2 ∂Q := by
    rw [← h.2, integral_map measurable_snd.aemeasurable mf.aestronglyMeasurable]
  rw [e1, e2, ← integral_sub i1 i2]
  have j := (jens (a := Q) (m1.sub m2)).trans ((lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hg p)).trans hR)
  exact (ENNReal.ofReal_le_ofReal_iff R0).mp j

/-- **The test functions become flatter.** -/
theorem up_lip (hF : Measurable F) {g : Z × Z → ℝ} (mg : Measurable g) (g0 : ∀ p, 0 ≤ g p) {ρ : ℝ} (ρ0 : 0 ≤ ρ)
    (hG : ∀ p, ∫⁻ q, ENNReal.ofReal (g q) ∂rk μ (twin F) p ≤ ENNReal.ofReal ρ * ENNReal.ofReal (g p))
    (mf : Measurable f) (hB : ∀ z, |f z| ≤ B) {l : ℝ} (l0 : 0 ≤ l) (hf : ∀ p : Z × Z, (f p.1 - f p.2) ^ 2 ≤ l * g p) (k : ℕ) (z w : Z) :
    (up (rk μ F) f k z - up (rk μ F) f k w) ^ 2 ≤ l * ρ ^ k * g (z, w) := by
  have mk : IsMarkovKernel (rk μ F) := rk_markov hF
  have mk2 : IsMarkovKernel (rk μ (twin F)) := rk_markov (twin_meas hF)
  have p1 := pow_markov (rk μ F) k
  have p2 := pow_markov (rk μ (twin F)) k
  have hQ : (rk μ (twin F) ^ k : Kernel (Z × Z) (Z × Z)) (z, w) ∈ Cpl ((rk μ F ^ k : Kernel Z Z) z) ((rk μ F ^ k : Kernel Z Z) w) := by
    constructor
    · refine Measure.ext_of_lintegral _ fun u mu => ?_
      rw [lintegral_map mu measurable_fst]; exact marg_fst hF mu k (z, w)
    · refine Measure.ext_of_lintegral _ fun u mu => ?_
      rw [lintegral_map mu measurable_snd]; exact marg_snd hF mu k (z, w)
  refine cpl_bdd hQ mf hB hf (mul_nonneg (by positivity) (g0 _)) ?_
  have c := cost_pow (μ := μ) (F := F) mg.ennreal_ofReal hG k (z, w)
  simp only [ENNReal.ofReal_mul l0]
  rw [lintegral_const_mul _ mg.ennreal_ofReal, mul_assoc, ENNReal.ofReal_mul l0, ENNReal.ofReal_mul (pow_nonneg ρ0 k), ENNReal.ofReal_pow ρ0]
  gcongr

/-- Convergence of the test functions to the mean under the stationary law. -/
theorem up_lim {P : Kernel Z Z} {μs : Measure Z} [IsProbabilityMeasure μs] (mf : Measurable f) (hB : ∀ z, |f z| ≤ B) {g : Z × Z → ℝ}
    (hf : ∀ p : Z × Z, (f p.1 - f p.2) ^ 2 ≤ g p) {ρ : ℝ} (ρ0 : 0 ≤ ρ) (ρ1 : ρ < 1) (z : Z) {C : ℝ} (C0 : 0 ≤ C)
    (con : ∀ k : ℕ, ∃ Q ∈ Cpl μs ((P ^ k : Kernel Z Z) z), ∫⁻ p, ENNReal.ofReal (g p) ∂Q ≤ ENNReal.ofReal (ρ ^ k * C)) :
    Tendsto (fun n => up P f n z) atTop (𝓝 (∫ y, f y ∂μs)) := by
  have h : ∀ k, (up P f k z - ∫ y, f y ∂μs) ^ 2 ≤ ρ ^ k * C := fun k => by
    obtain ⟨Q, hQ, b⟩ := con k
    have := cpl_bdd hQ mf hB hf (mul_nonneg (pow_nonneg ρ0 k) C0) b
    rwa [← neg_sq, neg_sub] at this
  have t : Tendsto (fun k : ℕ => √(ρ ^ k * C)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one ρ0 ρ1).mul_const C).sqrt
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) t
  rw [Real.norm_eq_abs]; exact abs_le_sqrt (h k)

end coupled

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
