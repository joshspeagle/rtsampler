import RTS.Langevin.GeneralTargets.ReferenceMeanError
/-!
# Discounted sums of the increments of a Brownian motion (paper: `thm:long-langevin`)

`dis L f n` is the sum `∑_{j<n} L^{n-1-j} f j`. For the increments of a Brownian motion over intervals of length `r ≤ h` in different steps of
length `h` its mean square is at most `r D / (1 - L)` for every `n`. A sum without the factors `L` would grow with `n`.

* `draws_dis`: independent standard normal vectors.
* `inc_dis`, `ic_dis`: the increments of the path over a step, and the integrals of the increments.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.LngDisc
open GelBm GelPath GelMean
open CostSequential (draws next)
open GrowRuns (run run_meas)

section algebra
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : ℝ}

/-- The discounted sum `∑_{j<n} L^{n-1-j} f j`. -/
noncomputable def dis (L : ℝ) (f : ℕ → V) : ℕ → V
  | 0 => 0
  | n + 1 => L • dis L f n + f n

theorem dis_run (z : ℕ → V) (n : ℕ) : run (fun a ζ => L • a + ζ) 0 z n = dis L z n := by
  induction n with
  | zero => rfl
  | succ n ih => change L • run (fun a ζ => L • a + ζ) 0 z n + z n = _; rw [ih]; rfl

theorem dis_smul (c : ℝ) (f : ℕ → V) (n : ℕ) : dis L (fun j => c • f j) n = c • dis L f n := by
  induction n with
  | zero => simp [dis]
  | succ n ih => rw [dis, dis, ih]; module

theorem dis_cont {f : ℕ → ℝ → V} (cf : ∀ j, Continuous (f j)) (n : ℕ) : Continuous fun r => dis L (fun j => f j r) n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (ih.const_smul L).add (cf n)

theorem dis_meas {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {f : ℕ → Ω → V}
    (mf : ∀ j, Measurable (f j)) (n : ℕ) : Measurable fun ω => dis L (fun j => f j ω) n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (ih.const_smul L).add (mf n)

variable [CompleteSpace V]

/-- The discounted sum of integrals is the integral of the discounted sums. -/
theorem dis_int {f : ℕ → ℝ → V} (cf : ∀ j, Continuous (f j)) (h : ℝ) (n : ℕ) :
    dis L (fun j => ∫ r in (0 : ℝ)..h, f j r) n = ∫ r in (0 : ℝ)..h, dis L (fun j => f j r) n := by
  induction n with
  | zero => simp [dis]
  | succ n ih =>
    have a : IntervalIntegrable (fun r => L • dis L (fun j => f j r) n) volume 0 h := ((dis_cont cf n).const_smul L).intervalIntegrable 0 h
    simp only [dis]
    rw [ih, intervalIntegral.integral_add a ((cf n).intervalIntegrable 0 h), intervalIntegral.integral_smul]

end algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L h : ℝ}
local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- One more normal vector. -/
theorem one_more (a : E) : ∫⁻ ζ, ENNReal.ofReal (‖L • a + ζ‖ ^ 2) ∂stdGaussian E = ENNReal.ofReal (L ^ 2 * ‖a‖ ^ 2 + dd) := by
  have i1 : Integrable (fun ζ : E => ⟪a, ζ⟫) (stdGaussian E) := by
    refine ((ChiMoments.integrable_norm (E := E) 1).const_mul ‖a‖).mono' (by fun_prop) (.of_forall fun ζ => ?_)
    rw [Real.norm_eq_abs, pow_one]; exact abs_real_inner_le_norm a ζ
  have z1 : ∫ ζ : E, ⟪a, ζ⟫ ∂stdGaussian E = 0 := GelNoise.odd_mean fun ξ => inner_neg_right a ξ
  have e : ∀ ζ : E, ‖L • a + ζ‖ ^ 2 = (L ^ 2 * ‖a‖ ^ 2 + 2 * L * ⟪a, ζ⟫) + ‖ζ‖ ^ 2 := fun ζ => by
    rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left]; ring
  have i2 : Integrable (fun ζ : E => L ^ 2 * ‖a‖ ^ 2 + 2 * L * ⟪a, ζ⟫) (stdGaussian E) := (integrable_const _).add (i1.const_mul _)
  have i3 : Integrable (fun ζ : E => ‖L • a + ζ‖ ^ 2) (stdGaussian E) := by simp only [e]; exact i2.add GelNoise.hi_norm.1
  rw [← ofReal_integral_eq_lintegral_ofReal i3 (.of_forall fun ζ => by positivity)]
  simp only [e]
  rw [integral_add i2 GelNoise.hi_norm.1, integral_add (integrable_const _) (i1.const_mul _), integral_const, integral_const_mul, z1, GelNoise.hi_norm.2]
  simp

/-- **The discounted sum of independent standard normal vectors** has a mean square of at most `D / (1 - L)`. -/
theorem draws_dis (L0 : 0 ≤ L) (L1 : L < 1) (n : ℕ) :
    ∫⁻ z, ENNReal.ofReal (‖dis L z n‖ ^ 2) ∂draws (stdGaussian E) ≤ ENNReal.ofReal (dd / (1 - L)) := by
  have p : 0 < 1 - L := by linarith
  have D0 : (0 : ℝ) ≤ dd := Nat.cast_nonneg _
  have mF : Measurable fun q : E × E => (fun a ζ : E => L • a + ζ) q.1 q.2 := by fun_prop
  induction n with
  | zero => simp [dis]
  | succ n ih =>
    have a := next (ν := stdGaussian E) (run_meas (F := fun a ζ : E => L • a + ζ) mF 0 n) (f := fun q : E × E => ENNReal.ofReal (‖L • q.1 + q.2‖ ^ 2)) (by fun_prop)
    simp only [dis_run] at a
    have b : ∀ z : ℕ → E, ENNReal.ofReal (L ^ 2 * ‖dis L z n‖ ^ 2 + dd) = ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (‖dis L z n‖ ^ 2) + ENNReal.ofReal dd :=
      fun z => by rw [ENNReal.ofReal_add (by positivity) D0, ENNReal.ofReal_mul (by positivity)]
    calc _ = ∫⁻ z, ENNReal.ofReal (‖L • dis L z n + z n‖ ^ 2) ∂draws (stdGaussian E) := rfl
      _ = ∫⁻ z, ENNReal.ofReal (L ^ 2 * ‖dis L z n‖ ^ 2 + dd) ∂draws (stdGaussian E) := by rw [a]; simp only [one_more]
      _ = ENNReal.ofReal (L ^ 2) * ∫⁻ z, ENNReal.ofReal (‖dis L z n‖ ^ 2) ∂draws (stdGaussian E) + ENNReal.ofReal dd := by
          simp only [b]
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (dd / (1 - L)) + ENNReal.ofReal dd := by gcongr
      _ = ENNReal.ofReal (L ^ 2 * (dd / (1 - L)) + dd) := by rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) D0]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show L ^ 2 * (dd / (1 - L)) + dd = (L ^ 2 * dd + dd * (1 - L)) / (1 - L) by field_simp]
          refine div_le_div_of_nonneg_right ?_ p.le
          nlinarith [mul_nonneg D0 (mul_nonneg L0 p.le)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → ℝ → E}

/-- **The discounted sum of the increments** over the first parts of length `r` of the steps. -/
theorem inc_dis (H : BM W P) (L0 : 0 ≤ L) (L1 : L < 1) {r : ℝ} (r0 : 0 ≤ r) (rh : r ≤ h) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (‖dis L (fun j : ℕ => W ω (j * h + r) - W ω (j * h)) n‖ ^ 2) ∂P ≤ ENNReal.ofReal (r * (dd / (1 - L))) := by
  have mi : Measurable fun ω (k : ℕ) => W ω (k * h + r) - W ω (k * h) := measurable_pi_iff.mpr fun n => (H.meas _).sub (H.meas _)
  have ms : Measurable fun (z : ℕ → E) (k : ℕ) => √r • z k := measurable_pi_iff.mpr fun n => (measurable_pi_apply n).const_smul _
  have mf : Measurable fun z : ℕ → E => ENNReal.ofReal (‖dis L z n‖ ^ 2) :=
    ((dis_meas (f := fun j (z : ℕ → E) => z j) (fun j => measurable_pi_apply j) n).norm.pow_const 2).ennreal_ofReal
  have a := lintegral_map mf mi (μ := P)
  rw [H.gaps r0 rh, lintegral_map mf ms] at a
  rw [← a, ENNReal.ofReal_mul r0]
  have e : ∀ z : ℕ → E, ENNReal.ofReal (‖dis L (fun k => √r • z k) n‖ ^ 2) = ENNReal.ofReal r * ENNReal.ofReal (‖dis L z n‖ ^ 2) := fun z => by
    rw [dis_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq_sqrt r0, ENNReal.ofReal_mul r0]
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (draws_dis L0 L1 n) _

/-- **The discounted sum of the integrals of the increments** over the steps. -/
theorem ic_dis [SFinite P] (H : BM W P) (L0 : 0 ≤ L) (L1 : L < 1) (h0 : 0 < h) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (‖dis L (fun j : ℕ => ic (W ω) h (j * h)) n‖ ^ 2) ∂P ≤ ENNReal.ofReal (h ^ 2 * (h * (dd / (1 - L)))) := by
  have p : 0 < 1 - L := by linarith
  have cF : ∀ ω, Continuous fun r => dis L (fun j : ℕ => W ω (j * h + r) - W ω (j * h)) n := fun ω => dis_cont (fun j => inc_cont H (j * h) ω) n
  have mF : ∀ r, Measurable fun ω => dis L (fun j : ℕ => W ω (j * h + r) - W ω (j * h)) n := fun r => dis_meas (fun j => inc_meas H (j * h) r) n
  have b := int_sq (P := P) cF mF (C := h * (dd / (1 - L))) h0 fun r r0 rh =>
    (inc_dis H L0 L1 r0 rh n).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_).trans b
  have e : dis L (fun j : ℕ => ic (W ω) h (j * h)) n = ∫ r in (0 : ℝ)..h, dis L (fun j : ℕ => W ω (j * h + r) - W ω (j * h)) n :=
    dis_int (fun j => inc_cont H (j * h) ω) h n
  rw [e]
  exact pow_le_pow_left₀ (norm_nonneg _) (intervalIntegral.norm_integral_le_integral_norm h0.le) 2

end RTS.LngDisc
