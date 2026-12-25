import RTS.Bias.ReferenceSamplers.SghmcStationaryLaw
import RTS.Concentration.FixedStep.StationaryExponentialMoments
import RTS.Directional.MiniBatchStep.MiniBatchStationaryLaw
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# SGHMC with a position-dependent noise level (paper: `res:const-friction`)

The step of `eq:sghmc` with a score noise whose standard deviation depends on the position where the
score is taken. A continuous bounded noise level gives a chain with a stationary law (compactness and
time averages, Krylov-Bogoliubov), and all stationary laws at all small steps share one bound on an
exponential moment.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal BoundedContinuousFunction

namespace RTS.ConstFrictionChain

section exist

variable {X W : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [MeasurableSpace W]

/-- One step on laws: `F` is applied to the state and to fresh noise of law `γ`. -/
noncomputable def push (F : X × W → X) (γ : Measure W) (μ : Measure X) : Measure X := (μ.prod γ).map F

omit [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem lint_push {F : X × W → X} (mF : Measurable F) {γ : Measure W} [IsProbabilityMeasure γ] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ x, f x ∂push F γ μ = ∫⁻ x, ∫⁻ w, f (F (x, w)) ∂γ ∂μ := by
  rw [push, lintegral_map mf mF]
  exact lintegral_prod (fun z => f (F z)) (mf.comp mF).aemeasurable

omit [CompleteSpace X] in
theorem int_push {F : X × W → X} (mF : Measurable F) {γ : Measure W} [IsProbabilityMeasure γ] {μ : Measure X}
    [IsProbabilityMeasure μ] (f : X →ᵇ ℝ) :
    ∫ x, f x ∂push F γ μ = ∫ x, ∫ w, f (F (x, w)) ∂γ ∂μ := by
  rw [push, integral_map mF.aemeasurable f.continuous.aestronglyMeasurable]
  refine integral_prod (fun z => f (F z)) ?_
  refine Integrable.of_bound (f.continuous.measurable.comp mF).aestronglyMeasurable ‖f‖ (.of_forall fun z => ?_)
  exact f.norm_coe_le_norm _

/-- A chain that is continuous in its state and has a Lyapunov function with compact level sets has a
stationary law: the time averages of the law of the chain are tight, and a cluster point is stationary. -/
theorem exists_stationary {F : X × W → X} (mF : Measurable F) (cF : ∀ w, Continuous fun x => F (x, w))
    {γ : Measure W} [IsProbabilityMeasure γ] {V : X → ℝ≥0∞} (mV : Measurable V)
    (hV : ∀ r : ℝ≥0∞, r ≠ ∞ → IsCompact {x | V x ≤ r}) {q b K : ℝ≥0∞}
    (drift : ∀ x, ∫⁻ w, V (F (x, w)) ∂γ ≤ q * V x + b) (hK : q * K + b ≤ K) (Kf : K ≠ ∞) {x₀ : X} (h0 : V x₀ ≤ K) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ push F γ μ = μ := by
  let L : ℕ → Measure X := fun k => (push F γ)^[k] (dirac x₀)
  have Ls : ∀ k, L (k + 1) = push F γ (L k) := fun k => Function.iterate_succ_apply' _ _ _
  have Lp : ∀ k, IsProbabilityMeasure (L k) := fun k => by
    induction k with
    | zero => exact (inferInstance : IsProbabilityMeasure (dirac x₀))
    | succ k ih => rw [Ls]; exact (Measure.isProbabilityMeasure_map_iff mF.aemeasurable).mpr inferInstance
  have LV : ∀ k, ∫⁻ x, V x ∂L k ≤ K := fun k => by
    induction k with
    | zero => change ∫⁻ x, V x ∂dirac x₀ ≤ K; rwa [lintegral_dirac' _ mV]
    | succ k ih =>
      rw [Ls, lint_push mF mV]
      calc _ ≤ ∫⁻ x, (q * V x + b) ∂L k := lintegral_mono drift
        _ = q * ∫⁻ x, V x ∂L k + b := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ mV]; simp
        _ ≤ q * K + b := by gcongr
        _ ≤ K := hK
  let A : ℕ → Measure X := fun n => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (n + 1), L k
  have n0 : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := fun n => by exact_mod_cast Nat.succ_ne_zero n
  have n1 : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := fun n => ENNReal.natCast_ne_top _
  have Ap : ∀ n, IsProbabilityMeasure (A n) := fun n => ⟨by
    simp only [A, Measure.smul_apply, Measure.finsetSum_apply, measure_univ, Finset.sum_const, Finset.card_range,
      smul_eq_mul, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (n0 n) (n1 n)⟩
  have AV : ∀ n, ∫⁻ x, V x ∂A n ≤ K := fun n => by
    simp only [A, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
    calc _ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (n + 1), K := by gcongr; exact LV _
      _ = K := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (n0 n) (n1 n), one_mul]
  have Aint : ∀ n (g : X →ᵇ ℝ), ∫ x, g x ∂A n = ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), ∫ x, g x ∂L k := fun n g => by
    simp only [A, integral_smul_measure]
    rw [integral_finsetSum_measure fun k _ => g.integrable _, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    push_cast; rfl
  let a : ℕ → ProbabilityMeasure X := fun n => ⟨A n, Ap n⟩
  have tight : IsTightMeasureSet {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ Set.range a} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε ε0
    by_cases εt : ε = ∞
    · exact ⟨∅, isCompact_empty, fun μ _ => by rw [εt]; exact le_top⟩
    have rf : K / ε + 1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top Kf ε0.ne', by simp⟩
    refine ⟨{x | V x ≤ K / ε + 1}, hV _ rf, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    change A n {x | V x ≤ K / ε + 1}ᶜ ≤ ε
    calc A n {x | V x ≤ K / ε + 1}ᶜ ≤ A n {x | K / ε + 1 ≤ V x} := 
          measure_mono fun x (hx : ¬ V x ≤ K / ε + 1) => (not_le.mp hx).le
      _ ≤ (∫⁻ x, V x ∂A n) / (K / ε + 1) := meas_ge_le_lintegral_div mV.aemeasurable (by simp) rf
      _ ≤ K / (K / ε + 1) := by gcongr; exact AV n
      _ ≤ ε := by
          refine ENNReal.div_le_of_le_mul ?_
          rw [mul_add, ENNReal.mul_div_cancel ε0.ne' εt, mul_one]
          exact le_self_add
  obtain ⟨μ, _, hμ⟩ := (isCompact_closure_of_isTightMeasureSet tight).exists_mapClusterPt (f := atTop) (u := a)
    (tendsto_principal.mpr (.of_forall fun n => subset_closure ⟨n, rfl⟩))
  obtain ⟨U, hU, lim⟩ := mapClusterPt_iff_ultrafilter.mp hμ
  refine ⟨μ, inferInstance, ?_⟩
  have pr : IsProbabilityMeasure (push F γ (μ : Measure X)) :=
    (Measure.isProbabilityMeasure_map_iff mF.aemeasurable).mpr inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have bd : ∀ x w, ‖f (F (x, w))‖ ≤ ‖f‖ := fun x w => f.norm_coe_le_norm _
  have mfx : ∀ x, AEStronglyMeasurable (fun w => f (F (x, w))) γ := fun x =>
    (f.continuous.measurable.comp (mF.comp measurable_prodMk_left)).aestronglyMeasurable
  let g : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ∫ w, f (F (x, w)) ∂γ)
    (continuous_of_dominated mfx (fun x => .of_forall (bd x)) (integrable_const ‖f‖)
      (.of_forall fun w => f.continuous.comp (cF w))) ‖f‖ fun x => by
        refine (norm_integral_le_of_norm_le_const (.of_forall (bd x))).trans ?_
        simp
  have gL : ∀ k, ∫ x, g x ∂L k = ∫ x, f x ∂L (k + 1) := fun k => by rw [Ls, int_push mF]; rfl
  have tel : ∀ n, ∫ x, g x ∂A n - ∫ x, f x ∂A n = ((n : ℝ) + 1)⁻¹ * (∫ x, f x ∂L (n + 1) - ∫ x, f x ∂L 0) := fun n => by
    rw [Aint, Aint, ← mul_sub, ← Finset.sum_sub_distrib]
    simp only [gL]
    rw [Finset.sum_range_sub fun k => ∫ x, f x ∂L k]
  have z : Tendsto (fun n => ∫ x, g x ∂A n - ∫ x, f x ∂A n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (2 * ‖f‖)) (fun n => ?_) ?_
    · rw [tel, norm_mul, norm_inv, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]
      gcongr
      have e : ∀ k, ‖∫ x, f x ∂L k‖ ≤ ‖f‖ := fun k => by
        refine (norm_integral_le_of_norm_le_const (.of_forall fun x => f.norm_coe_le_norm x)).trans ?_
        simp
      calc _ ≤ ‖∫ x, f x ∂L (n + 1)‖ + ‖∫ x, f x ∂L 0‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [e (n + 1), e 0]
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 * ‖f‖)
      simpa [one_div] using this
  have lg : Tendsto (fun n => ∫ x, g x ∂A n) U (𝓝 (∫ x, g x ∂(μ : Measure X))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim g
  have lf : Tendsto (fun n => ∫ x, f x ∂A n) U (𝓝 (∫ x, f x ∂(μ : Measure X))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim f
  have e := tendsto_nhds_unique (lg.sub lf) (z.mono_left hU)
  rw [int_push mF]
  exact sub_eq_zero.mp e

end exist

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The energy with a cross term. -/
noncomputable def En (ε : ℝ) (z : Fin 2 → E) : ℝ := ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ε * ⟪z 0, z 1⟫

theorem cross (x y : E) : |⟪x, y⟫| ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
  refine (abs_real_inner_le_norm x y).trans ?_
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem En_bounds {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (z : Fin 2 → E) :
    (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) / 2 ≤ En ε z ∧ En ε z ≤ 3 / 2 * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) := by
  have c := cross (z 0) (z 1)
  have : |ε * ⟪z 0, z 1⟫| ≤ (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) / 2 := by
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans c
  rw [abs_le] at this
  unfold En
  constructor <;> linarith [this.1, this.2]

/-- The step without noise. -/
def det (h Γ : ℝ) (z : Fin 2 → E) : Fin 2 → E :=
  ![z 0 + h • z 1, (1 - Γ * h) • z 1 - h • (z 0 + h • z 1)]

/-- The step without noise lowers the energy at the rate `h`. -/
theorem det_drift {Γ : ℝ} (hΓ : 0 < Γ) : ∃ ε ρ h₁ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧
    ∀ h, 0 < h → h ≤ h₁ → ∀ z : Fin 2 → E, En ε (det h Γ z) ≤ (1 - ρ * h) * En ε z := by
  obtain ⟨ε, hε⟩ : ∃ ε, ε = Γ / (1 + Γ ^ 2) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  have εm : ε * (1 + Γ ^ 2) = Γ := by rw [hε]; field_simp
  have ε1 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; nlinarith [sq_nonneg (Γ - 1 / 2)]
  obtain ⟨k, hk⟩ : ∃ k, k = Γ ^ 2 + 4 * Γ + 7 := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; positivity
  refine ⟨ε, ε / 3, ε / (4 * k), ε0, ε1, by positivity, by linarith, by positivity, ?_, fun h h0 h1 z => ?_⟩
  · rw [div_le_one (by positivity)]; nlinarith
  have hk4 : h * k ≤ ε / 4 := by
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hh : h ≤ 1 := by nlinarith
  have c := cross (z 0) (z 1)
  have hu := (En_bounds ε0.le ε1 z).2
  have a0 := sq_nonneg ‖z 0‖
  have b0 := sq_nonneg ‖z 1‖
  have e : En ε (det h Γ z) - En ε z = -(h * (2 * Γ * ‖z 1‖ ^ 2 + ε * ‖z 0‖ ^ 2 - ε * ‖z 1‖ ^ 2 + ε * Γ * ⟪z 0, z 1⟫)) +
      h ^ 2 * (2 * ⟪z 0, z 1⟫ * (Γ + h) + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 1‖ ^ 2 * (Γ ^ 2 - 2 + h ^ 2 + 2 * Γ * h)
        - 2 * ε * ⟪z 0, z 1⟫ - ε * ‖z 1‖ ^ 2 * (Γ + h)) := by
    simp only [En, det, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm (z 0) (z 1)]
    ring
  unfold En at hu e ⊢
  have cs : ⟪z 0, z 1⟫ ^ 2 ≤ ‖z 0‖ ^ 2 * ‖z 1‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs ⟪z 0, z 1⟫]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  generalize ‖z 0‖ ^ 2 = a at *
  generalize ‖z 1‖ ^ 2 = b at *
  generalize ⟪z 0, z 1⟫ = m at *
  rw [abs_le] at c
  have f1 : ε * (3 / 4) * (a + b) ≤ 2 * Γ * b + ε * a - ε * b + ε * Γ * m := by
    have y : |Γ * m| ≤ a / 4 + Γ ^ 2 * b := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have := mul_le_mul_of_nonneg_left cs (sq_nonneg Γ)
      nlinarith [sq_nonneg (a / 4 - Γ ^ 2 * b)]
    have y1 := mul_le_mul_of_nonneg_left (abs_le.mp y).1 ε0.le
    have y2 : ε * b ≤ Γ * b := by
      refine mul_le_mul_of_nonneg_right ?_ b0
      nlinarith [mul_nonneg ε0.le (sq_nonneg Γ)]
    have y3 : ε * (1 + Γ ^ 2) * b = Γ * b := by rw [εm]
    have y4 := mul_nonneg ε0.le b0
    linarith
  have ab : 0 ≤ a + b := add_nonneg a0 b0
  have f2 : 2 * m * (Γ + h) + a + b + b * (Γ ^ 2 - 2 + h ^ 2 + 2 * Γ * h) - 2 * ε * m - ε * b * (Γ + h) ≤
      k * (a + b) := by
    have z1 : 2 * m * (Γ + h) ≤ (a + b) * (Γ + 1) := by
      have : 2 * m * (Γ + h) ≤ (a + b) * (Γ + h) := mul_le_mul_of_nonneg_right (by linarith [c.2]) (by positivity)
      have := mul_le_mul_of_nonneg_left (by linarith : Γ + h ≤ Γ + 1) ab
      linarith
    have z2 : -(2 * ε * m) ≤ a + b := by
      have : ε * -(2 * m) ≤ ε * (a + b) := mul_le_mul_of_nonneg_left (by linarith [c.1]) ε0.le
      have := mul_le_of_le_one_left ab ε1
      linarith
    have z3 : b * (Γ ^ 2 - 2 + h ^ 2 + 2 * Γ * h) ≤ (a + b) * (Γ ^ 2 + 2 * Γ) := by
      have : Γ ^ 2 - 2 + h ^ 2 + 2 * Γ * h ≤ Γ ^ 2 + 2 * Γ := by nlinarith
      calc _ ≤ b * (Γ ^ 2 + 2 * Γ) := mul_le_mul_of_nonneg_left this b0
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have z4 : 0 ≤ ε * b * (Γ + h) := by positivity
    rw [hk]; nlinarith
  have f3 := mul_le_mul_of_nonneg_left f1 h0.le
  have f4 := mul_le_mul_of_nonneg_left f2 (sq_nonneg h)
  have f5 : h ^ 2 * (k * (a + b)) ≤ h * (ε / 4 * (a + b)) := by
    have := mul_le_mul_of_nonneg_right hk4 ab
    have := mul_le_mul_of_nonneg_left this h0.le
    linarith
  have f6 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ε / 3 * h)
  linarith

section chain

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- One step of `eq:sghmc` where the score at the new position has the noise level `σ` of that position. -/
noncomputable def chain (h Γ Q₀ : ℝ) (σ : E → ℝ) (z w : Fin 2 → E) : Fin 2 → E :=
  Sghmc.update h Γ (σ (z 0 + h • z 1)) Q₀ z w

/-- The step on laws. -/
noncomputable def next (h Γ Q₀ : ℝ) (σ : E → ℝ) (μ : Measure (Fin 2 → E)) : Measure (Fin 2 → E) :=
  push (fun z => chain h Γ Q₀ σ z.1 z.2) (Measure.pi fun _ : Fin 2 => stdGaussian E) μ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem chain_eq (h Γ Q₀ : ℝ) (σ : E → ℝ) (z w : Fin 2 → E) : chain h Γ Q₀ σ z w =
    ![det h Γ z 0, det h Γ z 1 + ((h * σ (det h Γ z 0)) • w 0 + √Q₀ • w 1)] := by
  funext i
  fin_cases i
  · simp [chain, Sghmc.update, det]
  · simp [chain, Sghmc.update, det]
    module

theorem chain_meas {h Γ Q₀ : ℝ} {σ : E → ℝ} (hσ : Measurable σ) :
    Measurable fun z : (Fin 2 → E) × (Fin 2 → E) => chain h Γ Q₀ σ z.1 z.2 := by
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i
  · simp only [chain, Sghmc.update]; simp; fun_prop
  · simp only [chain, Sghmc.update]; simp; fun_prop

/-- The two noises of a step act as one Gaussian of the summed variance. -/
theorem lint_chain {h Γ Q₀ s : ℝ} {σ : E → ℝ} (z : Fin 2 → E)
    (hs : s ^ 2 = (h * σ (det h Γ z 0)) ^ 2 + √Q₀ ^ 2) {f : (Fin 2 → E) → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ w, f (chain h Γ Q₀ σ z w) ∂(Measure.pi fun _ : Fin 2 => stdGaussian E) =
      ∫⁻ ζ, f ![det h Γ z 0, det h Γ z 1 + s • ζ] ∂stdGaussian E := by
  have m2 : Measurable fun p : E => (![det h Γ z 0, p] : Fin 2 → E) := by
    refine measurable_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact measurable_const
    · exact measurable_id
  have mg : Measurable fun p : E => f ![det h Γ z 0, p] := mf.comp m2
  have mp := measurePreserving_finTwoArrow (stdGaussian E)
  have e := Reference.gauss_shift (E := E) hs (det h Γ z 1)
  have e1 : ∫⁻ w, f (chain h Γ Q₀ σ z w) ∂(Measure.pi fun _ : Fin 2 => stdGaussian E) =
      ∫⁻ p, f ![det h Γ z 0, p] ∂((stdGaussian E).prod (stdGaussian E)).map
        (fun p => det h Γ z 1 + ((h * σ (det h Γ z 0)) • p.1 + √Q₀ • p.2)) := by
    rw [lintegral_map mg (by fun_prop), ← mp.lintegral_comp (by fun_prop)]
    refine lintegral_congr fun w => ?_
    rw [chain_eq]; rfl
  rw [e1, e, lintegral_map mg (by fun_prop)]

/-- One bound on the exponential of the energy after a step, for all small steps. The noise in the new
momentum has a variance of at most `2 Γ M h` per coordinate. -/
theorem drift (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {Γ M : ℝ} (hΓ : 0 < Γ) (hM : 0 < M) : ∃ θ ε c C h₀ : ℝ, 0 < θ ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < c ∧ c < 1 ∧
    0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ (Q₀ : ℝ) (σ : E → ℝ), 0 ≤ Q₀ →
      (∀ x, (h * σ x) ^ 2 + Q₀ ≤ 2 * Γ * M * h) → ∀ z : Fin 2 → E,
      ∫⁻ w, ENNReal.ofReal (exp (θ * En ε (chain h Γ Q₀ σ z w))) ∂(Measure.pi fun _ : Fin 2 => stdGaussian E) ≤
        ENNReal.ofReal ((1 - c * h) * exp (θ * En ε z) + C * h) := by
  obtain ⟨ε, ρ, h₁, ε0, ε1, ρ0, ρ1, h10, h11, H⟩ := det_drift (E := E) hΓ
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ρ / (64 * Γ * M) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θm : θ * (64 * Γ * M) = ρ := by rw [hθ]; field_simp
  obtain ⟨c, C, c0, c1, C0, X⟩ := StationaryLaw.exp_drift (κ := ρ / 2) (K := 4 * Γ * M * D) (θ := θ) (by positivity)
    (by positivity) θ0
  refine ⟨θ, ε, c, C, h₁, θ0, ε0, ε1, c0, c1, C0, h10, h11, fun h h0 hh Q₀ σ Q0 hσ z => ?_⟩
  have h1 : h ≤ 1 := hh.trans h11
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = (h * σ (det h Γ z 0)) ^ 2 + √Q₀ ^ 2 := ⟨_, rfl⟩
  have s20 : 0 ≤ s2 := by rw [hs2]; positivity
  have s2M : s2 ≤ 2 * Γ * M * h := by rw [hs2, sq_sqrt Q0]; exact hσ _
  obtain ⟨s, hs⟩ : ∃ s, s = √s2 := ⟨_, rfl⟩
  have hss : s ^ 2 = s2 := by rw [hs, sq_sqrt s20]
  have mE : Measurable fun z : Fin 2 → E => ENNReal.ofReal (exp (θ * En ε z)) := by unfold En; fun_prop
  rw [lint_chain z (s := s) (by rw [hss, hs2]) mE]
  obtain ⟨y, hy⟩ : ∃ y, y = det h Γ z := ⟨_, rfl⟩
  have hu := H h h0 hh z
  rw [← hy] at hu ⊢
  have lo := (En_bounds ε0.le ε1 y).1
  have V0 : 0 ≤ En ε z := by have := (En_bounds ε0.le ε1 z).1; have := sq_nonneg ‖z 0‖; have := sq_nonneg ‖z 1‖; linarith
  have Y0 : 0 ≤ En ε y := by have := sq_nonneg ‖y 0‖; have := sq_nonneg ‖y 1‖; linarith
  have hc : θ * s2 ≤ ρ / 32 * h := by
    have := mul_le_mul_of_nonneg_left s2M θ0.le
    linear_combination this + h / 32 * θm
  have q : ∀ ζ : E, En ε ![y 0, y 1 + s • ζ] ≤ En ε y + ⟪ζ, s • ((2 : ℝ) • y 1 + ε • y 0)⟫ + s2 * ‖ζ‖ ^ 2 := fun ζ => by
    simp only [En, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hss]
    simp only [inner_add_right, inner_smul_right, real_inner_comm ζ]
    linarith
  refine (StepLyap.gauss_quad θ0.le s20 (by nlinarith) _ q).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ θ0.le)).trans (X h h0 h1 (En ε z) V0)
  have nb : ‖(2 : ℝ) • y 1 + ε • y 0‖ ^ 2 ≤ 16 * En ε y := by
    have a1 : ‖(2 : ℝ) • y 1 + ε • y 0‖ ≤ 2 * ‖y 1‖ + ‖y 0‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg zero_le_two, Real.norm_of_nonneg ε0.le]
      have := mul_le_of_le_one_left (norm_nonneg (y 0)) ε1
      linarith
    calc _ ≤ (2 * ‖y 1‖ + ‖y 0‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) a1 2
      _ ≤ 8 * (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2) := by nlinarith [sq_nonneg (‖y 1‖ - 2 * ‖y 0‖), sq_nonneg ‖y 0‖]
      _ ≤ _ := by linarith
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hss, ← hD]
  have t1 : θ * (s2 * ‖(2 : ℝ) • y 1 + ε • y 0‖ ^ 2) ≤ ρ / 2 * h * En ε y := by
    calc _ = θ * s2 * ‖(2 : ℝ) • y 1 + ε • y 0‖ ^ 2 := by ring
      _ ≤ ρ / 32 * h * (16 * En ε y) := by gcongr
      _ = _ := by ring
  have t2 : ρ / 2 * h * En ε y ≤ ρ / 2 * h * En ε z := by
    refine mul_le_mul_of_nonneg_left (hu.trans ?_) (by positivity)
    have : 0 ≤ ρ * h * En ε z := by positivity
    linarith
  have t3 : 2 * s2 * D ≤ 2 * (2 * Γ * M * h) * D := by gcongr
  linarith

/-- The hypotheses on a noise level: continuous, with the total variance of a step at most `2 Γ M h`. -/
structure Adm (h Γ M Q₀ : ℝ) (σ : E → ℝ) : Prop where
  cont : Continuous σ
  Q0 : 0 ≤ Q₀
  le : ∀ x, (h * σ x) ^ 2 + Q₀ ≤ 2 * Γ * M * h

theorem next_prob {h Γ Q₀ : ℝ} {σ : E → ℝ} (hσ : Continuous σ) (μ : Measure (Fin 2 → E)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (next h Γ Q₀ σ μ) :=
  (Measure.isProbabilityMeasure_map_iff (chain_meas hσ.measurable).aemeasurable).mpr inferInstance

/-- A stationary law exists for every small step, and all of them share one bound on an exponential moment. -/
theorem stationary (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Γ M : ℝ} (hΓ : 0 < Γ) (hM : 0 < M) : ∃ θ B h₀ : ℝ, 0 < θ ∧ 0 < B ∧ 0 < h₀ ∧
    h₀ ≤ 1 ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ (Q₀ : ℝ) (σ : E → ℝ), Adm h Γ M Q₀ σ →
      (∃ μ : Measure (Fin 2 → E), IsProbabilityMeasure μ ∧ next h Γ Q₀ σ μ = μ) ∧
      ∀ μ : Measure (Fin 2 → E), IsProbabilityMeasure μ → next h Γ Q₀ σ μ = μ →
        ∫⁻ z, ENNReal.ofReal (exp (θ * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2))) ∂μ ≤ ENNReal.ofReal B := by
  obtain ⟨θ, ε, c, C, h₀, θ0, ε0, ε1, c0, c1, C0, h00, h01, H⟩ := drift E hΓ hM
  refine ⟨θ / 2, C / c, h₀, by positivity, by positivity, h00, h01, fun h h0 hh Q₀ σ A => ?_⟩
  have ch0 : 0 < c * h := by positivity
  have ch1 : c * h < 1 := by nlinarith [hh.trans h01]
  have mE : Measurable fun z : Fin 2 → E => ENNReal.ofReal (exp (θ * En ε z)) := by unfold En; fun_prop
  have mF := chain_meas (E := E) (h := h) (Γ := Γ) (Q₀ := Q₀) A.cont.measurable
  have dr : ∀ z : Fin 2 → E, ∫⁻ w, ENNReal.ofReal (exp (θ * En ε (chain h Γ Q₀ σ z w)))
      ∂(Measure.pi fun _ : Fin 2 => stdGaussian E) ≤
      ENNReal.ofReal (1 - c * h) * ENNReal.ofReal (exp (θ * En ε z)) + ENNReal.ofReal (C * h) := fun z => by
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (mul_nonneg (by linarith) (exp_pos _).le) (by positivity)]
    exact H h h0 hh Q₀ σ A.Q0 A.le z
  constructor
  · refine exists_stationary mF (fun w => ?_) (V := fun z => ENNReal.ofReal (exp (θ * En ε z))) mE (fun r hr => ?_) dr
      (K := ENNReal.ofReal (1 + C / c)) ?_ ENNReal.ofReal_ne_top (x₀ := 0) ?_
    · have cσ := A.cont
      refine continuous_pi fun i => ?_
      fin_cases i
      · simp only [chain, Sghmc.update]; simp; fun_prop
      · simp only [chain, Sghmc.update]; simp; fun_prop
    · have cl : IsClosed {z : Fin 2 → E | ENNReal.ofReal (exp (θ * En ε z)) ≤ r} := by
        refine isClosed_le (ENNReal.continuous_ofReal.comp ?_) continuous_const
        unfold En; fun_prop
      refine Metric.isCompact_of_isClosed_isBounded cl ?_
      refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → E)) (r := √(2 * (r.toReal / θ)))).subset fun z hz => ?_
      have hz1 : exp (θ * En ε z) ≤ r.toReal := (ENNReal.ofReal_le_iff_le_toReal hr).mp hz
      have hz2 : θ * En ε z ≤ r.toReal := by linarith [add_one_le_exp (θ * En ε z)]
      have hz3 : En ε z ≤ r.toReal / θ := by rw [le_div_iff₀ θ0]; linarith
      have lo := (En_bounds ε0.le ε1 z).1
      have a0 := sq_nonneg ‖z 0‖
      have a1 := sq_nonneg ‖z 1‖
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
      intro i
      refine le_sqrt_of_sq_le ?_
      fin_cases i
      · change ‖z 0‖ ^ 2 ≤ _; linarith
      · change ‖z 1‖ ^ 2 ≤ _; linarith
    · rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (mul_nonneg (by linarith) (by positivity)) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : c * h * (C / c) = C * h := by field_simp
      linarith
    · refine ENNReal.ofReal_le_ofReal ?_
      have : 0 < C / c := by positivity
      simp [En]; exact this.le
  · intro μ hμ st
    have pr := StepDrift.drift_stationary (μ := μ) mE (fun z => ENNReal.ofReal_ne_top) (q := ENNReal.ofReal (1 - c * h))
      (b := ENNReal.ofReal (C * h)) (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by linarith))
      ENNReal.ofReal_ne_top fun N => by
        have mN : Measurable fun z : Fin 2 → E => min (ENNReal.ofReal (exp (θ * En ε z))) (N : ℝ≥0∞) := mE.min measurable_const
        calc ∫⁻ z, min (ENNReal.ofReal (exp (θ * En ε z))) N ∂μ
            = ∫⁻ z, min (ENNReal.ofReal (exp (θ * En ε z))) N ∂next h Γ Q₀ σ μ := by rw [st]
          _ = ∫⁻ z, ∫⁻ w, min (ENNReal.ofReal (exp (θ * En ε (chain h Γ Q₀ σ z w)))) N
                ∂(Measure.pi fun _ : Fin 2 => stdGaussian E) ∂μ := lint_push mF mN
          _ ≤ _ := by
              refine lintegral_mono fun z => le_min ?_ ?_
              · exact (lintegral_mono fun w => min_le_left _ _).trans (dr z)
              · refine (lintegral_mono fun w => min_le_right _ _).trans ?_
                simp
    have e : ENNReal.ofReal (C * h) / (1 - ENNReal.ofReal (1 - c * h)) = ENNReal.ofReal (C / c) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith), ← ENNReal.ofReal_div_of_pos (by linarith)]
      congr 1; field_simp; ring
    rw [e] at pr
    refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)).trans pr
    have := mul_le_mul_of_nonneg_left (En_bounds ε0.le ε1 z).1 θ0.le
    linarith

end chain

end RTS.ConstFrictionChain
