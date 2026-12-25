import RTS.Dynamics.PolarGaussian.SphereMoments
import RTS.Directional.PoissonEquation.KineticOneStep
import RTS.Bias.AveragedStep.TaylorChains

/-!
# Gaussian averages of second differences (paper: `thm:averaged`, `lem:onestep-noise`)

For `ζ ~ N(0, I)` the odd part of `Φ (w + t ζ)` averages to zero, so the noise changes the mean of `Φ`
by half of the mean second difference. `mean_expand` turns a bound on second differences for
increments of length at most one into a bound on the mean, for functions of exponential growth.
-/

open Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.AvgGauss

open AvgTaylor Sampler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem integrable_weight (k : ℕ) (C : ℝ) :
    Integrable (fun ζ : E => (1 + ‖ζ‖) ^ k * exp (C * ‖ζ‖)) (stdGaussian E) := by
  have h := (RTS.ChainGenerator.exp_sq_int (E := E)).const_mul (k.factorial * exp (1 + (C + 1) ^ 2))
  refine h.mono' (by fun_prop) (.of_forall fun ζ => ?_)
  have n0 := norm_nonneg ζ
  rw [Real.norm_of_nonneg (by positivity)]
  calc (1 + ‖ζ‖) ^ k * exp (C * ‖ζ‖) ≤ k.factorial * exp (1 + ‖ζ‖) * exp (C * ‖ζ‖) := by
        gcongr; exact ChainSmooth.pow_le_exp n0 k
    _ = k.factorial * exp (1 + (C + 1) * ‖ζ‖) := by rw [mul_assoc, ← exp_add]; ring_nf
    _ ≤ k.factorial * exp (1 + (C + 1) ^ 2 + 1 / 4 * ‖ζ‖ ^ 2) := by
        have : 1 + (C + 1) * ‖ζ‖ ≤ 1 + (C + 1) ^ 2 + 1 / 4 * ‖ζ‖ ^ 2 := by
          nlinarith [sq_nonneg (‖ζ‖ / 2 - (C + 1))]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr this) (by positivity)
    _ = _ := by rw [exp_add]; ring

theorem map_neg : (stdGaussian E).map (fun ζ : E => -ζ) = stdGaussian E :=
  stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := E))

/-- The Gaussian law is symmetric. -/
theorem integral_neg (f : E → ℝ) : ∫ ζ, f (-ζ) ∂stdGaussian E = ∫ ζ, f ζ ∂stdGaussian E := by
  have h : MeasurePreserving (fun ζ : E => -ζ) (stdGaussian E) (stdGaussian E) :=
    ⟨measurable_neg, map_neg⟩
  exact h.integral_comp (Homeomorph.neg E).measurableEmbedding f

/-- The noise changes a mean by half of the mean second difference. -/
theorem mean_SD {Φ : E → ℝ} {w : E} {t : ℝ}
    (hi : Integrable (fun ζ => Φ (w + t • ζ)) (stdGaussian E)) :
    ∫ ζ, Φ (w + t • ζ) ∂stdGaussian E - Φ w = 1 / 2 * ∫ ζ, SD Φ w (t • ζ) ∂stdGaussian E := by
  have h : MeasurePreserving (fun ζ : E => -ζ) (stdGaussian E) (stdGaussian E) :=
    ⟨measurable_neg, map_neg⟩
  have hi' : Integrable (fun ζ => Φ (w - t • ζ)) (stdGaussian E) := by
    have := (h.integrable_comp_emb (Homeomorph.neg E).measurableEmbedding).mpr hi
    refine this.congr (.of_forall fun ζ => ?_)
    simp [sub_eq_add_neg]
  have e : ∫ ζ, Φ (w - t • ζ) ∂stdGaussian E = ∫ ζ, Φ (w + t • ζ) ∂stdGaussian E := by
    rw [← integral_neg fun ζ => Φ (w + t • ζ)]
    simp [sub_eq_add_neg]
  have s1 : ∫ ζ, SD Φ w (t • ζ) ∂stdGaussian E = ∫ ζ, Φ (w + t • ζ) ∂stdGaussian E +
      ∫ ζ, Φ (w - t • ζ) ∂stdGaussian E - 2 * Φ w := by
    have a1 := integral_add hi hi'
    have a2 := integral_sub (hi.add hi') (integrable_const (2 * Φ w))
    simp only [Pi.add_apply] at a1 a2
    simp only [SD]
    rw [a2, a1]; simp
  rw [s1, e]; ring

/-- **Averaging.** A bound on second differences for increments of length at most one, with
exponential growth of the function, bounds the mean. -/
theorem mean_expand (R T c : ℝ) (c0 : 0 ≤ c) (k : ℕ) : ∃ M, 0 ≤ M ∧ ∀ (Φ q : E → ℝ),
    Measurable Φ → Measurable q → ∀ (w : E) (t a C G : ℝ), ‖w‖ ≤ R → 0 ≤ t → t ≤ T → 0 ≤ a →
    0 ≤ C → 0 ≤ G → (∀ w', |Φ w'| ≤ G * exp (c * ‖w'‖)) →
    (∀ v, |q v| ≤ C * exp (c * ‖v‖)) →
    (∀ v, ‖v‖ ≤ 1 → |SD Φ w v - q v| ≤ C * ‖v‖ ^ 2 * (a + ‖v‖) ^ k) →
    |∫ ζ, Φ (w + t • ζ) ∂stdGaussian E - Φ w - 1 / 2 * ∫ ζ, q (t • ζ) ∂stdGaussian E| ≤
      M * (C + G) * t ^ 2 * (a + t) ^ k := by
  have I1 := integrable_weight (E := E) (k + 2) (c * T)
  set W := ∫ ζ : E, (1 + ‖ζ‖) ^ (k + 2) * exp (c * T * ‖ζ‖) ∂stdGaussian E with hW
  have W0 : 0 ≤ W := integral_nonneg fun ζ => by positivity
  refine ⟨(2 + 4 * exp (c * R)) * W, by positivity, fun Φ q mΦ mq w t a C G hw t0 tT a0 C0 G0 gΦ gq hs => ?_⟩
  set K := 2 * C + 4 * G * exp (c * R) with hK
  have K0 : 0 ≤ K := by positivity
  -- the bound for all increments
  have glob : ∀ v, |SD Φ w v - q v| ≤ K * ‖v‖ ^ 2 * (a + ‖v‖) ^ k * exp (c * ‖v‖) := fun v => by
    have n0 := norm_nonneg v
    have e1 : 1 ≤ exp (c * ‖v‖) := one_le_exp (by positivity)
    rcases le_total ‖v‖ 1 with h | h
    · have r1 : 0 ≤ C * ‖v‖ ^ 2 * (a + ‖v‖) ^ k := by positivity
      calc _ ≤ C * ‖v‖ ^ 2 * (a + ‖v‖) ^ k := hs v h
        _ ≤ C * ‖v‖ ^ 2 * (a + ‖v‖) ^ k * exp (c * ‖v‖) := le_mul_of_one_le_right r1 e1
        _ ≤ _ := by gcongr; rw [hK]; nlinarith [mul_nonneg G0 (exp_pos (c * R)).le]
    · have p1 : 1 ≤ ‖v‖ ^ 2 * (a + ‖v‖) ^ k :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ h) (one_le_pow₀ (by linarith))
      have g1 : ∀ w', ‖w'‖ ≤ R + ‖v‖ → |Φ w'| ≤ G * exp (c * R) * exp (c * ‖v‖) := fun w' h' => by
        refine (gΦ w').trans ?_
        rw [mul_assoc, ← exp_add]
        gcongr
        nlinarith
      have h1 := abs_le.mp (g1 (w + v) ((norm_add_le _ _).trans (by linarith)))
      have h2 := abs_le.mp (g1 (w - v) ((norm_sub_le _ _).trans (by linarith)))
      have h3 := abs_le.mp (g1 w (by linarith))
      have h4 := abs_le.mp (gq v)
      have h5 : |SD Φ w v - q v| ≤ 4 * G * exp (c * R) * exp (c * ‖v‖) + C * exp (c * ‖v‖) := by
        unfold SD; exact abs_le.mpr ⟨by linarith [h1.1, h2.1, h3.2, h4.2], by linarith [h1.2, h2.2, h3.1, h4.1]⟩
      refine h5.trans ?_
      have h6 : 4 * G * exp (c * R) * exp (c * ‖v‖) + C * exp (c * ‖v‖) ≤
          (4 * G * exp (c * R) * exp (c * ‖v‖) + C * exp (c * ‖v‖)) * (‖v‖ ^ 2 * (a + ‖v‖) ^ k) :=
        le_mul_of_one_le_right (by positivity) p1
      have h8 : 0 ≤ C * ‖v‖ ^ 2 * exp (c * ‖v‖) * (a + ‖v‖) ^ k := by positivity
      refine h6.trans ?_
      rw [hK]; nlinarith
  -- the scaled bound
  have sc : ∀ ζ : E, |SD Φ w (t • ζ) - q (t • ζ)| ≤
      K * t ^ 2 * (a + t) ^ k * ((1 + ‖ζ‖) ^ (k + 2) * exp (c * T * ‖ζ‖)) := fun ζ => by
    have n0 := norm_nonneg ζ
    refine (glob (t • ζ)).trans ?_
    rw [norm_smul, Real.norm_of_nonneg t0]
    have b1 : t * ‖ζ‖ ≤ t * (1 + ‖ζ‖) := by nlinarith
    have b2 : a + t * ‖ζ‖ ≤ (a + t) * (1 + ‖ζ‖) := by nlinarith
    have b3 : c * (t * ‖ζ‖) ≤ c * T * ‖ζ‖ := by
      rw [mul_assoc]; gcongr
    calc K * (t * ‖ζ‖) ^ 2 * (a + t * ‖ζ‖) ^ k * exp (c * (t * ‖ζ‖)) ≤
          K * (t * (1 + ‖ζ‖)) ^ 2 * ((a + t) * (1 + ‖ζ‖)) ^ k * exp (c * T * ‖ζ‖) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow]; ring
  -- integrability
  have T0 : 0 ≤ T := t0.trans tT
  have gen : ∀ {f : E → ℝ}, Measurable f → (∃ B, ∀ ζ, |f ζ| ≤ B * ((1 + ‖ζ‖) ^ (k + 2) * exp (c * T * ‖ζ‖))) →
      Integrable f (stdGaussian E) := fun mf ⟨B, hB⟩ =>
    (I1.const_mul B).mono' mf.aestronglyMeasurable (.of_forall hB)
  have m1 : Measurable fun ζ : E => w + t • ζ := by fun_prop
  have iΦ : Integrable (fun ζ => Φ (w + t • ζ)) (stdGaussian E) := by
    refine gen (mΦ.comp m1) ⟨G * exp (c * R), fun ζ => ?_⟩
    have n0 := norm_nonneg ζ
    refine (gΦ _).trans ?_
    have o1 : 1 ≤ (1 + ‖ζ‖) ^ (k + 2) := one_le_pow₀ (by linarith)
    have b : ‖w + t • ζ‖ ≤ R + T * ‖ζ‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg t0]; gcongr
    calc G * exp (c * ‖w + t • ζ‖) ≤ G * exp (c * R + c * T * ‖ζ‖) := by
          gcongr; nlinarith [mul_le_mul_of_nonneg_left b c0]
      _ = G * exp (c * R) * (1 * exp (c * T * ‖ζ‖)) := by rw [exp_add]; ring
      _ ≤ _ := by gcongr
  have iq : Integrable (fun ζ => q (t • ζ)) (stdGaussian E) := by
    refine gen (mq.comp (by fun_prop)) ⟨C, fun ζ => ?_⟩
    have n0 := norm_nonneg ζ
    refine (gq _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg t0]
    have b3 : c * (t * ‖ζ‖) ≤ c * T * ‖ζ‖ := by rw [mul_assoc]; gcongr
    have o1 : 1 ≤ (1 + ‖ζ‖) ^ (k + 2) := one_le_pow₀ (by linarith)
    calc C * exp (c * (t * ‖ζ‖)) ≤ C * (1 * exp (c * T * ‖ζ‖)) := by rw [one_mul]; gcongr
      _ ≤ _ := by gcongr
  have mSD : Measurable fun ζ : E => SD Φ w (t • ζ) := by
    unfold SD
    exact ((mΦ.comp m1).add (mΦ.comp (by fun_prop : Measurable fun ζ : E => w - t • ζ))).sub measurable_const
  have iSD : Integrable (fun ζ => SD Φ w (t • ζ)) (stdGaussian E) := by
    have := ((I1.const_mul (K * t ^ 2 * (a + t) ^ k)).mono'
      (mSD.sub (mq.comp (by fun_prop : Measurable fun ζ : E => t • ζ))).aestronglyMeasurable (.of_forall sc)).add iq
    refine this.congr (.of_forall fun ζ => ?_)
    simp
  rw [mean_SD iΦ, ← mul_sub, ← integral_sub iSD iq, abs_mul]
  have fin := norm_integral_le_of_norm_le (f := fun ζ : E => SD Φ w (t • ζ) - q (t • ζ))
    (I1.const_mul (K * t ^ 2 * (a + t) ^ k)) (.of_forall sc)
  rw [integral_const_mul, ← hW, Real.norm_eq_abs] at fin
  have KK : K ≤ (2 + 4 * exp (c * R)) * (C + G) := by
    rw [hK]; have := exp_pos (c * R); nlinarith [mul_nonneg C0 this.le]
  calc |(1 / 2 : ℝ)| * _ ≤ 1 * (K * t ^ 2 * (a + t) ^ k * W) := by
        gcongr; rw [abs_of_pos] <;> norm_num
    _ ≤ (2 + 4 * exp (c * R)) * (C + G) * t ^ 2 * (a + t) ^ k * W := by rw [one_mul]; gcongr
    _ = _ := by ring

/-! ### Moments -/

theorem integrable_poly {f : E → ℝ} (mf : Measurable f) {B : ℝ} {k : ℕ}
    (h : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ k) : Integrable f (stdGaussian E) := by
  have := (integrable_weight (E := E) k 0).const_mul B
  exact this.mono' mf.aestronglyMeasurable (.of_forall fun ζ => by simpa using h ζ)

theorem mean_pair (a b : E) : ∫ ζ, ⟪ζ, a⟫ * ⟪ζ, b⟫ ∂stdGaussian E = ⟪a, b⟫ := by
  have i : ∀ c : E, Integrable (fun ζ : E => ⟪ζ, c⟫ ^ 2) (stdGaussian E) := fun c =>
    integrable_poly (by fun_prop) (B := ‖c‖ ^ 2) (k := 2) fun ζ => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← mul_pow]
      gcongr
      have := abs_real_inner_le_norm ζ c
      nlinarith [norm_nonneg ζ, norm_nonneg c]
  have e : ∀ ζ : E, ⟪ζ, a⟫ * ⟪ζ, b⟫ = 1 / 4 * (⟪ζ, a + b⟫ ^ 2 - ⟪ζ, a - b⟫ ^ 2) := fun ζ => by
    rw [inner_add_right, inner_sub_right]; ring
  simp only [e]
  rw [integral_const_mul, integral_sub (i _) (i _), SphereMoments.gauss_sq, SphereMoments.gauss_sq,
    norm_add_sq_real, norm_sub_sq_real]
  ring

/-- `E (ζ·u)² |ζ|² = D + 2` for a unit vector `u`. -/
theorem mean_sq_norm [Nontrivial E] (u : Dir E) :
    ∫ ζ : E, ⟪ζ, (u : E)⟫ ^ 2 * ‖ζ‖ ^ 2 ∂stdGaussian E = Module.finrank ℝ E + 2 := by
  have m1 : Measurable fun v : Dir E => ENNReal.ofReal (⟪(v : E), (u : E)⟫ ^ 2) := by fun_prop
  have h := SphereMoments.polar u m1 (g := fun r => ENNReal.ofReal (r ^ 4)) (by fun_prop)
  have h1 : ∫⁻ v : Dir E, ENNReal.ofReal (⟪(v : E), (u : E)⟫ ^ 2) ∂unif E =
      ENNReal.ofReal (1 / Module.finrank ℝ E) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (SphereMoments.integrable_dir (by fun_prop))
      (.of_forall fun v => sq_nonneg _), SphereMoments.second, norm_dir]
    norm_num
  have h2 : ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ 4) ∂stdGaussian E =
      ENNReal.ofReal (Module.finrank ℝ E * (Module.finrank ℝ E + 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_poly (by fun_prop) (B := 1) (k := 4)
      fun ζ => by rw [abs_of_nonneg (by positivity), one_mul]; gcongr; linarith)
      (.of_forall fun v => by positivity), SphereMoments.norm_moments.2]
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  rw [h1, h2, ← ENNReal.ofReal_mul (by positivity)] at h
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ζ => by positivity) (by fun_prop)]
  have e : ∀ ζ : E, ENNReal.ofReal (⟪ζ, (u : E)⟫ ^ 2 * ‖ζ‖ ^ 2) =
      ENNReal.ofReal (⟪(ProductStart.dir u ζ : E), (u : E)⟫ ^ 2) * ENNReal.ofReal (‖ζ‖ ^ 4) := fun ζ => by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    conv_lhs => rw [← SphereMoments.norm_smul_dir u ζ]
    rw [real_inner_smul_left, norm_smul, norm_norm, norm_dir]
    ring
  simp only [e]
  rw [h, ENNReal.toReal_ofReal (by positivity)]
  field_simp

end RTS.AvgGauss
