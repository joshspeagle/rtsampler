import RTS.Dynamics.PolarGaussian.GaussianNormMoments
import Mathlib.Probability.Independence.InfinitePi

/-!
# Sequences of Gaussian vectors with adapted shifts (paper: `lem:poisson`)

`Ω = ℕ → E` carries independent standard Gaussian vectors `ω 0, ω 1, …`, and `past n` is the
σ-algebra of the first `n`. A function of the past is independent of `ω n`, a shift of one Gaussian
vector has an explicit density, and sums `∑ ⟪ω j, e j⟫` with bounded adapted `e` have Gaussian
exponential moments.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShiftedNoise

open GaussianStart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- The law of the noise sequence. -/
noncomputable def PN : Measure (ℕ → E) := infinitePi fun _ => stdGaussian E

instance : IsProbabilityMeasure (PN E) := by unfold PN; infer_instance

variable (E) in
/-- The σ-algebra of the first `n` noise vectors. -/
def past (n : ℕ) : MeasurableSpace (ℕ → E) :=
  ⨆ i ∈ Set.Iio n, MeasurableSpace.comap (fun ω : ℕ → E => ω i) inferInstance

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem past_le (n : ℕ) : past E n ≤ (inferInstance : MeasurableSpace (ℕ → E)) :=
  iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem past_mono {m n : ℕ} (h : m ≤ n) : past E m ≤ past E n :=
  iSup₂_le fun i hi => le_iSup₂_of_le i (lt_of_lt_of_le hi h) le_rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_noise {i n : ℕ} (h : i < n) : Measurable[past E n] fun ω : ℕ → E => ω i :=
  Measurable.of_comap_le (le_iSup₂_of_le (f := fun i (_ : i ∈ Set.Iio n) =>
    MeasurableSpace.comap (fun ω : ℕ → E => ω i) inferInstance) i h le_rfl)

/-- A function of the past and the next noise vector have a product law. -/
theorem law_pair {𝓧 : Type*} [MeasurableSpace 𝓧] {n : ℕ} {X : (ℕ → E) → 𝓧}
    (hX : Measurable[past E n] X) :
    (PN E).map (fun ω => (X ω, ω n)) = ((PN E).map X).prod (stdGaussian E) := by
  have ind : iIndepFun (fun i (ω : ℕ → E) => ω i) (PN E) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => stdGaussian E) (X := fun _ x => x) fun _ => measurable_id
  have i1 := indep_iSup_of_disjoint (S := Set.Iio n) (T := {n})
    (fun i => (measurable_pi_apply i).comap_le) ((iIndepFun_iff_iIndep _ _ _).mp ind) (by simp)
  have i2 : IndepFun X (fun ω : ℕ → E => ω n) (PN E) := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left i1 hX.comap_le) ?_
    exact le_iSup₂_of_le (f := fun i (_ : i ∈ ({n} : Set ℕ)) =>
      MeasurableSpace.comap (fun ω : ℕ → E => ω i) inferInstance) n rfl le_rfl
  have := i2.map_prod_eq_prod_map_map (hX.mono (past_le n) le_rfl).aemeasurable
    (measurable_pi_apply n).aemeasurable
  rw [this]
  congr 1
  exact infinitePi_map_eval (fun _ : ℕ => stdGaussian E) n

theorem lintegral_next {𝓧 : Type*} [MeasurableSpace 𝓧] {n : ℕ} {X : (ℕ → E) → 𝓧}
    (hX : Measurable[past E n] X) {f : 𝓧 × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (X ω, ω n) ∂PN E = ∫⁻ ω, ∫⁻ ζ, f (X ω, ζ) ∂stdGaussian E ∂PN E := by
  have mX := hX.mono (past_le n) le_rfl
  have m : Measurable fun ω : ℕ → E => (X ω, ω n) := mX.prodMk (measurable_pi_apply n)
  rw [← lintegral_map (μ := PN E) hf m, law_pair hX, lintegral_prod _ hf.aemeasurable,
    lintegral_map hf.lintegral_prod_right' mX]

theorem integral_next {𝓧 : Type*} [MeasurableSpace 𝓧] {n : ℕ} {X : (ℕ → E) → 𝓧}
    (hX : Measurable[past E n] X) {f : 𝓧 × E → ℝ} (hf : Measurable f)
    (hi : Integrable (fun ω => f (X ω, ω n)) (PN E)) :
    ∫ ω, f (X ω, ω n) ∂PN E = ∫ ω, ∫ ζ, f (X ω, ζ) ∂stdGaussian E ∂PN E := by
  have mX := hX.mono (past_le n) le_rfl
  have m : Measurable fun ω : ℕ → E => (X ω, ω n) := mX.prodMk (measurable_pi_apply n)
  have hi' := (integrable_map_measure (μ := PN E) hf.aestronglyMeasurable m.aemeasurable).mpr hi
  rw [law_pair hX] at hi'
  rw [← integral_map (μ := PN E) m.aemeasurable hf.aestronglyMeasurable, law_pair hX,
    integral_prod _ hi', integral_map mX.aemeasurable]
  exact hf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

/-- The density of a shift of the standard Gaussian. -/
noncomputable def dens (η ζ : E) : ℝ := exp (-⟪ζ, η⟫ - ‖η‖ ^ 2 / 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dens_pos (η ζ : E) : 0 < dens η ζ := exp_pos _

theorem lintegral_shift (η : E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ζ, ENNReal.ofReal (dens η ζ) * f (ζ + η) ∂stdGaussian E = ∫⁻ ζ, f ζ ∂stdGaussian E := by
  have m := measurable_L0 (E := E)
  have md : Measurable (dens η : E → ℝ) := by unfold dens; fun_prop
  rw [← withDensity_L0, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  conv_rhs => rw [← lintegral_add_right_eq_self _ η]
  refine lintegral_congr fun ζ => ?_
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, dens, ← exp_add]
  congr 3
  unfold L0
  rw [norm_add_sq_real]; ring

theorem integral_shift (η : E) (f : E → ℝ) :
    ∫ ζ, dens η ζ * f (ζ + η) ∂stdGaussian E = ∫ ζ, f ζ ∂stdGaussian E := by
  have m := measurable_L0 (E := E)
  rw [← withDensity_L0, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  conv_rhs => rw [← integral_add_right_eq_self _ η]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (exp_pos _).le]
  rw [← mul_assoc, dens, ← exp_add]
  congr 2
  unfold L0
  rw [norm_add_sq_real]; ring

theorem lintegral_exp_inner (e : E) :
    ∫⁻ ζ, ENNReal.ofReal (exp ⟪ζ, e⟫) ∂stdGaussian E = ENNReal.ofReal (exp (‖e‖ ^ 2 / 2)) := by
  have h := lintegral_shift (-e) (f := fun _ => (1 : ℝ≥0∞)) measurable_const
  simp only [mul_one, lintegral_one, measure_univ] at h
  have k : ∀ ζ : E, ENNReal.ofReal (exp ⟪ζ, e⟫) =
      ENNReal.ofReal (exp (‖e‖ ^ 2 / 2)) * ENNReal.ofReal (dens (-e) ζ) := fun ζ => by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, dens, ← exp_add]
    congr 2; rw [inner_neg_right, norm_neg]; ring
  simp only [k]
  rw [lintegral_const_mul _ (by unfold dens; fun_prop), h, mul_one]

/-- Exponential moments of a sum with bounded adapted coefficients. -/
theorem exp_martingale {e : ℕ → (ℕ → E) → E} (he : ∀ j, Measurable[past E j] (e j)) {c : ℝ}
    (n : ℕ) (hc : ∀ j < n, ∀ ω, ‖e j ω‖ ≤ c) :
    ∫⁻ ω, ENNReal.ofReal (exp (∑ j ∈ Finset.range n, ⟪ω j, e j ω⟫)) ∂PN E ≤
      ENNReal.ofReal (exp (n * (c ^ 2 / 2))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih fun j hj => hc j (hj.trans n.lt_succ_self)
    have mS : Measurable[past E n] fun ω : ℕ → E => ∑ j ∈ Finset.range n, ⟪ω j, e j ω⟫ := by
      refine Finset.measurable_fun_sum _ fun j hj => ?_
      have hj := Finset.mem_range.mp hj
      exact (measurable_noise hj).inner ((he j).mono (past_mono hj.le) le_rfl)
    have key := lintegral_next (mS.prodMk (he n)) (f := fun p : (ℝ × E) × E =>
      ENNReal.ofReal (exp p.1.1) * ENNReal.ofReal (exp ⟪p.2, p.1.2⟫)) (by fun_prop)
    simp only at key
    calc _ = ∫⁻ ω, ENNReal.ofReal (exp (∑ j ∈ Finset.range n, ⟪ω j, e j ω⟫)) *
          ENNReal.ofReal (exp ⟪ω n, e n ω⟫) ∂PN E := by
          refine lintegral_congr fun ω => ?_
          rw [Finset.sum_range_succ, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
      _ = _ := key
      _ ≤ ∫⁻ ω, ENNReal.ofReal (exp (∑ j ∈ Finset.range n, ⟪ω j, e j ω⟫)) *
          ENNReal.ofReal (exp (c ^ 2 / 2)) ∂PN E := by
          refine lintegral_mono fun ω => ?_
          rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_inner]
          gcongr
          exact hc n n.lt_succ_self ω
      _ ≤ ENNReal.ofReal (exp (n * (c ^ 2 / 2))) * ENNReal.ofReal (exp (c ^ 2 / 2)) := by
          rw [lintegral_mul_const _ (Measurable.ennreal_ofReal (Measurable.exp
            (mS.mono (past_le n) le_rfl)))]
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; push_cast; congr 2; ring

end RTS.ShiftedNoise
