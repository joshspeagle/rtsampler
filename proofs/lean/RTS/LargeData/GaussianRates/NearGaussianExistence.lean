import RTS.LargeData.GaussianRates.EnergyMeanStep
import RTS.LargeData.GaussianRates.VelocityFourthMoment
import RTS.Concentration.FixedStep.StationaryExponentialMoments
import RTS.Optimality.StrongBatchNoise.StrongNoiseExistence

/-!
# A stationary law exists (paper: `prop:near-gauss`)

`wt` is the energy with a small multiple of the product of position and velocity. For a potential with `q |y - m|² ≤ U(y) ≤ -s(y)·(y - m)`, a damping that
does not increase the speed and a bounded batch noise, `drift` shows that the mean of `wt` decreases by a factor in every step, up to a constant.
`exists_law` deduces a stationary law with finite second moments. The constants do not enter the bounds of `GsrRule.near_gauss`, which hold for every
stationary law with finite second moments. The algorithm is treated in `GsrExist`.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrDrift

open RateEnergy RatePair RateKernel ChainStep RandomStep NoiseLimit DampCov GsrPhi GsrWork GsrMean GsrFour

section general
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {N : Measure Ω} [IsProbabilityMeasure N] {F : Z × Ω → Z} {μ : Measure Z} [IsProbabilityMeasure μ]

/-- A law that a random map preserves is stationary for its kernel. -/
theorem stat_rk (mF : Measurable F) (st : (μ.prod N).map F = μ) : rk N F ∘ₘ μ = μ := by
  refine Measure.ext_of_lintegral _ fun f mf => ?_
  have := rk_markov (ν := N) mF
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) mf.aemeasurable]
  calc ∫⁻ z, ∫⁻ y, f y ∂rk N F z ∂μ = ∫⁻ z, ∫⁻ o, f (F (z, o)) ∂N ∂μ := lintegral_congr fun z => lint_rk mF mf z
    _ = ∫⁻ p, f (F p) ∂μ.prod N := (lintegral_prod (fun p => f (F p)) (mf.comp mF).aemeasurable).symm
    _ = ∫⁻ y, f y ∂(μ.prod N).map F := (lintegral_map mf mF).symm
    _ = _ := by rw [st]

/-- A preserved law integrates a function that contracts in the mean. -/
theorem stat_lint (mF : Measurable F) (st : (μ.prod N).map F = μ) {G : Z → ℝ≥0∞} (mG : Measurable G) (fin : ∀ z, G z ≠ ∞) {q b : ℝ≥0∞} (hq : q < 1)
    (hb : b ≠ ∞) (dr : ∀ z, ∫⁻ o, G (F (z, o)) ∂N ≤ q * G z + b) : ∫⁻ z, G z ∂μ ≤ b / (1 - q) := by
  refine StepDrift.drift_stationary mG fin hq hb fun k => ?_
  have mk : Measurable fun z => min (G z) (k : ℝ≥0∞) := mG.min measurable_const
  calc ∫⁻ z, min (G z) k ∂μ = ∫⁻ z, min (G z) k ∂(μ.prod N).map F := by rw [st]
    _ = ∫⁻ p, min (G (F p)) k ∂μ.prod N := lintegral_map mk mF
    _ = ∫⁻ z, ∫⁻ o, min (G (F (z, o))) k ∂N ∂μ := lintegral_prod (fun p => min (G (F p)) (k : ℝ≥0∞)) (mk.comp mF).aemeasurable
    _ ≤ _ := lintegral_mono fun z => le_min ((lintegral_mono fun o => min_le_left _ _).trans (dr z)) (by
        calc _ ≤ ∫⁻ _, (k : ℝ≥0∞) ∂N := lintegral_mono fun _ => min_le_right _ _
          _ = _ := by rw [lintegral_const, measure_univ, mul_one])

end general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : E → ℝ} {s : E → E} {H : E →L[ℝ] E} {m : E} {M h c σ : ℝ}

/-- The energy with a multiple of the product of the position and the velocity. -/
noncomputable def wt (U : E → ℝ) (m : E) (h c α : ℝ) (z : E × E) : ℝ := En U (kc c) h z + α * ⟪mid h z - m, z.2⟫

/-- The size of the weight: `u` is the potential, `x = |y - m|`, `v = |v|`, `t` the product. -/
theorem wt_num {u x v t k q α : ℝ} (u0 : 0 ≤ u) (qx : q * x ^ 2 ≤ u) (k0 : 3 / 8 ≤ k) (k1 : k ≤ 5 / 8) (ht : |t| ≤ x * v) (α0 : 0 ≤ α) (α1 : α ≤ 1 / 2)
    (α2 : α ≤ q) : u / 2 + v ^ 2 / 8 ≤ u + k * v ^ 2 + α * t ∧ u + k * v ^ 2 + α * t ≤ 2 * (u + v ^ 2) := by
  have b := abs_le.mp ht
  have a1 : α * t ≤ α * (x * v) := mul_le_mul_of_nonneg_left b.2 α0
  have a2 : α * (-(x * v)) ≤ α * t := mul_le_mul_of_nonneg_left b.1 α0
  have v2 := sq_nonneg v
  have d1 : α * (x * v) ≤ α * (x ^ 2 / 2 + v ^ 2 / 2) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x - v)]) α0
  have d2 : α * x ^ 2 ≤ q * x ^ 2 := by gcongr
  have d3 : α * v ^ 2 ≤ 1 / 2 * v ^ 2 := by gcongr
  have c2 : 3 / 8 * v ^ 2 ≤ k * v ^ 2 := by gcongr
  have c3 : k * v ^ 2 ≤ 5 / 8 * v ^ 2 := by gcongr
  constructor <;> linarith

/-- The decrease of the weight for one batch. `P` is the speed after the damping and the noise, `t` and `T` are products with the position, `S1` is the product
of the score and the position, `s2` and `W2` are the squares of the step of the score and of the velocity before the refresh. -/
theorem dr_num {u x v P t S1 s2 W2 T σ2 κ q α Z : ℝ} (h0 : 0 < h) (c2 : 1 / 2 ≤ c) (c1 : c < 1) (hσ : σ2 = 1 - c ^ 2) (hκ : κ = (1 + c) / 4) (q0 : 0 < q)
    (u0 : 0 ≤ u) (qx : q * x ^ 2 ≤ u) (ht : t ≤ x * P) (xP : 0 ≤ x * P) (hS : S1 ≤ -u) (hs : s2 ≤ 2 * (1 - c) * u) (hW : W2 ≤ 9 * P ^ 2 + 9 / 8 * s2) (Z0 : 0 ≤ Z)
    (hP : P ^ 2 ≤ (1 + σ2 / 16) * v ^ 2 + Z) (hT : -(x * v) ≤ T) (α0 : 0 < α) (α1 : α * (9 * h + 16 / (h * q)) ≤ κ * σ2 / 32) :
    u + κ * P ^ 2 + α * (c * (t + h * S1) + h / 2 * (c * (1 + c)) * W2) ≤
      u + κ * (1 + σ2 / 4) * v ^ 2 + α * T - (3 * α * h / 64 * u + 3 * κ * σ2 / 32 * v ^ 2) + 2 * κ * Z := by
  have s0 : 0 < σ2 := by rw [hσ]; nlinarith
  have s1 : σ2 ≤ 3 / 4 := by rw [hσ]; nlinarith
  have κ0 : 0 < κ := by rw [hκ]; linarith
  have hq : 0 < h * q := mul_pos h0 q0
  have y : ∀ r : ℝ, x * r ≤ h / 64 * u + 16 / (h * q) * r ^ 2 := fun r => by
    have e : h * q / 64 * x ^ 2 + 16 / (h * q) * r ^ 2 - x * r = (h * q * x / 8 - 4 * r) ^ 2 / (h * q) := by field_simp; ring
    have p := div_nonneg (sq_nonneg (h * q * x / 8 - 4 * r)) hq.le
    have g : h / 64 * (q * x ^ 2) ≤ h / 64 * u := by gcongr
    linarith
  -- the part of the product
  have a1 : c * t ≤ h / 64 * u + 16 / (h * q) * P ^ 2 := by
    have : c * t ≤ c * (x * P) := by gcongr
    have k : c * (x * P) ≤ 1 * (x * P) := by gcongr
    linarith [y P]
  have a2 : c * (h * S1) ≤ -(c * h * u) := by
    have := mul_le_mul_of_nonneg_left hS (show 0 ≤ c * h by positivity)
    linarith
  have a3 : h / 2 * (c * (1 + c)) * W2 ≤ 9 * h * P ^ 2 + 9 / 8 * (c * h * (σ2 * u)) := by
    have k1 : h / 2 * (c * (1 + c)) * W2 ≤ h / 2 * (c * (1 + c)) * (9 * P ^ 2 + 9 / 8 * (2 * (1 - c) * u)) := by gcongr; linarith
    have k2 : h / 2 * (c * (1 + c)) * (9 * P ^ 2) ≤ h / 2 * 2 * (9 * P ^ 2) := by gcongr; nlinarith
    have k3 : h / 2 * (c * (1 + c)) * (9 / 8 * (2 * (1 - c) * u)) = 9 / 8 * (c * h * (σ2 * u)) := by rw [hσ]; ring
    linarith
  have a4 : 9 / 8 * (c * h * (σ2 * u)) ≤ 27 / 32 * (c * h * u) := by
    have : c * h * (σ2 * u) ≤ c * h * (3 / 4 * u) := by gcongr
    linarith
  have a5 : 1 / 2 * (h * u) ≤ c * h * u := by
    have : 1 / 2 * (h * u) ≤ c * (h * u) := by gcongr
    linarith
  have a6 : c * (t + h * S1) + h / 2 * (c * (1 + c)) * W2 ≤ -(h / 16 * u) + (9 * h + 16 / (h * q)) * P ^ 2 := by linarith
  have a7 := mul_le_mul_of_nonneg_left a6 α0.le
  have a8 : α * (9 * h + 16 / (h * q)) * P ^ 2 ≤ κ * σ2 / 32 * P ^ 2 := by gcongr
  have a9 : (κ + κ * σ2 / 32) * P ^ 2 ≤ κ * (1 + σ2 / 8) * v ^ 2 + 2 * κ * Z := by
    have k1 : (κ + κ * σ2 / 32) * P ^ 2 ≤ (κ + κ * σ2 / 32) * ((1 + σ2 / 16) * v ^ 2 + Z) := by gcongr
    have k2 : (κ + κ * σ2 / 32) * Z ≤ 2 * κ * Z := by gcongr; nlinarith
    have k3 : (κ + κ * σ2 / 32) * ((1 + σ2 / 16) * v ^ 2) ≤ κ * (1 + σ2 / 8) * v ^ 2 := by
      have : (κ + κ * σ2 / 32) * (1 + σ2 / 16) ≤ κ * (1 + σ2 / 8) := by nlinarith [mul_pos κ0 s0, mul_nonneg (mul_pos κ0 s0).le (sub_nonneg.mpr s1)]
      calc _ = (κ + κ * σ2 / 32) * (1 + σ2 / 16) * v ^ 2 := by ring
        _ ≤ _ := by gcongr
    linarith
  -- the product in the weight
  have b1 : -(α * T) ≤ α * h / 64 * u + κ * σ2 / 32 * v ^ 2 := by
    have k1 : α * -T ≤ α * (h / 64 * u + 16 / (h * q) * v ^ 2) := by gcongr; linarith [y v]
    have k2 : α * (16 / (h * q)) * v ^ 2 ≤ κ * σ2 / 32 * v ^ 2 := by
      have : α * (16 / (h * q)) ≤ α * (9 * h + 16 / (h * q)) := by gcongr; linarith
      gcongr; linarith
    linarith
  linarith

variable {B : Type*} {n : B → E → E} {K : B → E → E →L[ℝ] E}

/-- The product of position and velocity after a step. -/
theorem step_prod [Fintype B] (z : E × E) (b : B) (ζ : E) : ⟪mid h (Fs s n K h c σ (z, (b, ζ))) - m, (Fs s n K h c σ (z, (b, ζ))).2⟫ =
    c * ⟪mid h z - m, vk s n K h b (mid h z) z.2⟫ + h / 2 * (c * (1 + c)) * ‖vk s n K h b (mid h z) z.2‖ ^ 2 +
      ⟪ζ, σ • (mid h z - m) + (h / 2 * σ * (1 + 2 * c)) • vk s n K h b (mid h z) z.2⟫ + h / 2 * σ ^ 2 * ‖ζ‖ ^ 2 := by
  rw [Fs_mid, Fs_vel]
  generalize vk s n K h b (mid h z) z.2 = w
  have e : mid h z + ((h * (1 + c) / 2) • w + (h / 2 * σ) • ζ) - m = (mid h z - m) + ((h * (1 + c) / 2) • w + (h / 2 * σ) • ζ) := by module
  rw [e]
  generalize mid h z - m = y
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm ζ y, real_inner_comm ζ w]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The mean of a nonnegative function of the refresh vector with a quadratic bound. -/
theorem gau1 {A C₀ : ℝ} (B : E) {e : E → ℝ} (e0 : ∀ ζ, 0 ≤ e ζ) (he : ∀ ζ, e ζ ≤ A + ⟪ζ, B⟫ + C₀ * ‖ζ‖ ^ 2) :
    ∫⁻ ζ, ENNReal.ofReal (e ζ) ∂stdGaussian E ≤ ENNReal.ofReal (A + C₀ * Module.finrank ℝ E) := by
  obtain ⟨n2, -⟩ := SphereMoments.norm_moments (E := E)
  have i2 : Integrable (fun ζ : E => ‖ζ‖ ^ 2) (stdGaussian E) := (memLp_two_iff_integrable_sq_norm (by fun_prop)).mp IsGaussian.memLp_two_id
  obtain ⟨g1, g2, -⟩ := NoiseLimit.gm B
  have l1 : Integrable (fun ζ : E => ⟪B, ζ⟫) (stdGaussian E) := g1.integrable one_le_two
  have j2 : Integrable (fun ζ : E => C₀ * ‖ζ‖ ^ 2) (stdGaussian E) := i2.const_mul _
  have a1 : Integrable (fun ζ : E => A + ⟪B, ζ⟫) (stdGaussian E) := (integrable_const _).add l1
  have a2 : Integrable (fun ζ : E => A + ⟪B, ζ⟫ + C₀ * ‖ζ‖ ^ 2) (stdGaussian E) := a1.add j2
  have he' : ∀ ζ, e ζ ≤ A + ⟪B, ζ⟫ + C₀ * ‖ζ‖ ^ 2 := fun ζ => by rw [real_inner_comm]; exact he ζ
  calc _ ≤ ∫⁻ ζ, ENNReal.ofReal (A + ⟪B, ζ⟫ + C₀ * ‖ζ‖ ^ 2) ∂stdGaussian E := lintegral_mono fun ζ => ENNReal.ofReal_le_ofReal (he' ζ)
    _ = ENNReal.ofReal (∫ ζ, (A + ⟪B, ζ⟫ + C₀ * ‖ζ‖ ^ 2) ∂stdGaussian E) :=
        (ofReal_integral_eq_lintegral_ofReal a2 (.of_forall fun ζ => (e0 ζ).trans (he' ζ))).symm
    _ = _ := by
        rw [integral_add a1 j2, integral_add (integrable_const _) l1, integral_const, integral_const_mul, n2, g2, probReal_univ, smul_eq_mul]
        congr 1; ring

variable [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] {ν : Measure B} [IsProbabilityMeasure ν]

/-- **The mean of the weight decreases** by the factor `1 - S` in every step, up to a constant. -/
theorem drift (P : Pot U s H m M h c) (c2 : 1 / 2 ≤ c) (c1 : c < 1) (hσ : σ ^ 2 = 1 - c ^ 2) (h0 : 0 < h) (cs : Continuous s) (cn : ∀ b, Continuous (n b))
    (cK : ∀ b, Continuous (K b)) (fK : ∀ b y v, ‖K b y v‖ ≤ ‖v‖) {n₁ q : ℝ} (hn : ∀ b y, ‖h • n b y‖ ≤ n₁) (q0 : 0 < q)
    (lo : ∀ y, q * ‖y - m‖ ^ 2 ≤ U y) (cv : ∀ y, U y ≤ -⟪s y, y - m⟫) :
    ∃ α S D : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ α ≤ q ∧ 0 < S ∧ S < 1 ∧ 0 ≤ D ∧ ∀ z : E × E,
      ∫⁻ o, ENNReal.ofReal (wt U m h c α (Fs s n K h c σ (z, o))) ∂ν.prod (stdGaussian E) ≤ ENNReal.ofReal ((1 - S) * wt U m h c α z + D) := by
  obtain ⟨σ2, hσ2⟩ : ∃ x, x = σ ^ 2 := ⟨_, rfl⟩
  have s0 : 0 < σ2 := by rw [hσ2, hσ]; nlinarith
  have s1 : σ2 ≤ 3 / 4 := by rw [hσ2, hσ]; nlinarith
  obtain ⟨κ, hκ⟩ : ∃ x, x = (1 + c) / 4 := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; linarith
  have κ1 : κ ≤ 1 / 2 := by rw [hκ]; linarith
  have hk : kc c = κ * (1 + σ2 / 4) := by rw [kc, hκ, hσ2, hσ]
  have k1 : 3 / 8 ≤ kc c := by rw [hk, hκ]; nlinarith
  have k2 := (kc_bd (by linarith) c1.le).2
  have G0 : 0 < 9 * h + 16 / (h * q) := by positivity
  obtain ⟨α, hα⟩ : ∃ x, x = min (min (1 / 2) q) (κ * σ2 / 32 / (9 * h + 16 / (h * q))) := ⟨_, rfl⟩
  have α0 : 0 < α := by rw [hα]; exact lt_min (lt_min (by norm_num) q0) (by positivity)
  have α1 : α ≤ 1 / 2 := by rw [hα]; exact (min_le_left _ _).trans (min_le_left _ _)
  have α2 : α ≤ q := by rw [hα]; exact (min_le_left _ _).trans (min_le_right _ _)
  have α3 : α * (9 * h + 16 / (h * q)) ≤ κ * σ2 / 32 := by
    rw [← le_div_iff₀ G0, hα]; exact min_le_right _ _
  obtain ⟨S, hS⟩ : ∃ x, x = min (3 * α * h / 128) (3 * κ * σ2 / 64) := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; exact lt_min (by positivity) (by positivity)
  have S1 : S ≤ 3 * α * h / 128 := by rw [hS]; exact min_le_left _ _
  have S2 : S ≤ 3 * κ * σ2 / 64 := by rw [hS]; exact min_le_right _ _
  have S3 : S < 1 := by nlinarith
  have n0 : 0 ≤ n₁ := (norm_nonneg _).trans (hn (Classical.choice (by
    by_contra e
    rw [not_nonempty_iff] at e
    have := measure_univ (μ := ν)
    rw [Set.univ_eq_empty_iff.mpr e, measure_empty] at this
    exact zero_ne_one this)) m)
  obtain ⟨Z, hZ⟩ : ∃ x, x = (1 + 16 / σ2) * n₁ ^ 2 := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  obtain ⟨C₀, hC₀⟩ : ∃ x, x = σ ^ 2 * (kc c + M * h ^ 2 / 8) + α * (h / 2 * σ ^ 2) := ⟨_, rfl⟩
  have M0 := P.M0
  have C0 : 0 ≤ C₀ := by rw [hC₀]; positivity
  refine ⟨α, S, 2 * κ * Z + C₀ * Module.finrank ℝ E, α0, α1, α2, S0, S3, by positivity, fun z => ?_⟩
  have mF := Fs_meas (c := c) (σ := σ) (h := h) cs cn cK
  have cw : Continuous (wt U m h c α) := by
    have := en_cont P (kc c)
    unfold wt mid; fun_prop
  -- sizes
  obtain ⟨y, hy⟩ : ∃ y, y = mid h z := ⟨_, rfl⟩
  have u0 := P.U0 y
  have wz : wt U m h c α z = U y + kc c * ‖z.2‖ ^ 2 + α * ⟪y - m, z.2⟫ := by rw [wt, En, hy]
  have wb : ∀ z' : E × E, 0 ≤ wt U m h c α z' := fun z' => by
    have a := (wt_num (P.U0 (mid h z')) (lo _) k1 k2 (abs_real_inner_le_norm (mid h z' - m) z'.2) α0.le α1 α2).1
    have b := P.U0 (mid h z')
    rw [wt, En]
    have := sq_nonneg ‖z'.2‖
    linarith
  -- one batch
  have key : ∀ b, ∫⁻ ζ, ENNReal.ofReal (wt U m h c α (Fs s n K h c σ (z, (b, ζ)))) ∂stdGaussian E ≤
      ENNReal.ofReal ((1 - S) * wt U m h c α z + (2 * κ * Z + C₀ * Module.finrank ℝ E)) := fun b => by
    obtain ⟨p, hp⟩ : ∃ p, p = K b y z.2 + h • n b y := ⟨_, rfl⟩
    have ev : vk s n K h b y z.2 = p + h • s y := by rw [hp]; unfold vk; module
    refine (gau1 (A := U y + κ * ‖p‖ ^ 2 + α * (c * (⟪y - m, p⟫ + h * ⟪s y, y - m⟫) + h / 2 * (c * (1 + c)) * ‖p + h • s y‖ ^ 2)) (C₀ := C₀)
      (Bv s M h c σ y (p + h • s y) + α • (σ • (y - m) + (h / 2 * σ * (1 + 2 * c)) • (p + h • s y))) (fun ζ => wb _) fun ζ => ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · have e := (step_en (n := n) (K := K) P (by linarith) c1.le hσ z b ζ).2
      have g := step_prod (s := s) (n := n) (K := K) (m := m) (h := h) (c := c) (σ := σ) z b ζ
      rw [← hy, ← hp] at e
      rw [← hy, ev] at g
      have i1 : ⟪ζ, Bv s M h c σ y (p + h • s y) + α • (σ • (y - m) + (h / 2 * σ * (1 + 2 * c)) • (p + h • s y))⟫ =
          ⟪ζ, Bv s M h c σ y (p + h • s y)⟫ + α * ⟪ζ, σ • (y - m) + (h / 2 * σ * (1 + 2 * c)) • (p + h • s y)⟫ := by
        rw [inner_add_right, real_inner_smul_right]
      have i2 : ⟪y - m, p + h • s y⟫ = ⟪y - m, p⟫ + h * ⟪s y, y - m⟫ := by rw [inner_add_right, real_inner_smul_right, real_inner_comm (s y)]
      rw [i2] at g
      rw [wt, g, i1, hC₀, hκ]
      linarith
    · have x2 : ‖p‖ ^ 2 ≤ (1 + σ2 / 16) * ‖z.2‖ ^ 2 + Z := by
        have a := norm_add_le (K b y z.2) (h • n b y)
        rw [← hp] at a
        have a' : ‖p‖ ≤ ‖z.2‖ + n₁ := by linarith [fK b y z.2, hn b y]
        have a2 := pow_le_pow_left₀ (norm_nonneg p) a' 2
        have f : (1 + σ2 / 16) * ‖z.2‖ ^ 2 + Z - (‖z.2‖ + n₁) ^ 2 = (σ2 * ‖z.2‖ / 4 - 4 * n₁) ^ 2 / σ2 := by rw [hZ]; field_simp; ring
        have := div_nonneg (sq_nonneg (σ2 * ‖z.2‖ / 4 - 4 * n₁)) s0.le
        linarith
      have x3 : h ^ 2 * ‖s y‖ ^ 2 ≤ 2 * (1 - c) * U y := by
        have a := mul_le_mul_of_nonneg_left (P.score_sq y) (sq_nonneg h)
        have b := mul_le_mul_of_nonneg_right P.hM u0
        linarith
      have x4 : ‖p + h • s y‖ ^ 2 ≤ 9 * ‖p‖ ^ 2 + 9 / 8 * (h ^ 2 * ‖s y‖ ^ 2) := by
        have a := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le p (h • s y)) 2
        rw [norm_smul, norm_eq_abs, abs_of_pos h0] at a
        nlinarith [sq_nonneg (8 * ‖p‖ - h * ‖s y‖)]
      have r := dr_num (T := ⟪y - m, z.2⟫) (S1 := ⟪s y, y - m⟫) (x := ‖y - m‖) (v := ‖z.2‖) h0 c2 c1 (hσ2.trans hσ) hκ q0 u0 (lo y) (real_inner_le_norm (y - m) p) (by positivity)
        (by linarith [cv y]) x3 x4 Z0 x2 (neg_le_of_abs_le (abs_real_inner_le_norm _ _)) α0 α3
      have up := (wt_num u0 (lo y) k1 k2 (abs_real_inner_le_norm (y - m) z.2) α0.le α1 α2).2
      have t1 : S * wt U m h c α z ≤ 3 * α * h / 64 * U y + 3 * κ * σ2 / 32 * ‖z.2‖ ^ 2 := by
        have b1 : S * wt U m h c α z ≤ S * (2 * (U y + ‖z.2‖ ^ 2)) := by rw [wz]; gcongr
        have b2 : S * U y ≤ 3 * α * h / 128 * U y := by gcongr
        have b3 : S * ‖z.2‖ ^ 2 ≤ 3 * κ * σ2 / 64 * ‖z.2‖ ^ 2 := by gcongr
        linarith
      rw [wz] at t1 ⊢
      rw [hk] at t1 ⊢
      linarith
  rw [lintegral_prod (fun o : B × E => ENNReal.ofReal (wt U m h c α (Fs s n K h c σ (z, o)))) (cw.measurable.ennreal_ofReal.comp (mF.comp measurable_prodMk_left)).aemeasurable]
  calc _ ≤ ∫⁻ _, ENNReal.ofReal ((1 - S) * wt U m h c α z + (2 * κ * Z + C₀ * Module.finrank ℝ E)) ∂ν := lintegral_mono key
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- **A stationary law with finite second moments exists.** -/
theorem exists_law (P : Pot U s H m M h c) (c2 : 1 / 2 ≤ c) (c1 : c < 1) (hσ : σ ^ 2 = 1 - c ^ 2) (h0 : 0 < h) (cs : Continuous s) (cn : ∀ b, Continuous (n b))
    (cK : ∀ b, Continuous (K b)) (fK : ∀ b y v, ‖K b y v‖ ≤ ‖v‖) {n₁ q : ℝ} (hn : ∀ b y, ‖h • n b y‖ ≤ n₁) (q0 : 0 < q)
    (lo : ∀ y, q * ‖y - m‖ ^ 2 ≤ U y) (cv : ∀ y, U y ≤ -⟪s y, y - m⟫) :
    ∃ μ : Measure (E × E), Fin2 m μ ∧ rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ∘ₘ μ = μ := by
  obtain ⟨α, S, D, α0, α1, α2, S0, S1, D0, dr⟩ := drift (ν := ν) (σ := σ) P c2 c1 hσ h0 cs cn cK fK hn q0 lo cv
  have k1 : 3 / 8 ≤ kc c := by
    have : 0 ≤ 1 - c ^ 2 := by nlinarith
    rw [kc]; nlinarith
  have k2 := (kc_bd (by linarith) c1.le).2
  have mF := Fs_meas (c := c) (σ := σ) (h := h) cs cn cK
  have cw : Continuous (wt U m h c α) := by
    have := en_cont P (kc c)
    unfold wt mid; fun_prop
  have lb : ∀ z, q / 2 * ‖mid h z - m‖ ^ 2 + 1 / 8 * ‖z.2‖ ^ 2 ≤ wt U m h c α z := fun z => by
    have a := (wt_num (P.U0 (mid h z)) (lo _) k1 k2 (abs_real_inner_le_norm (mid h z - m) z.2) α0.le α1 α2).1
    have b := lo (mid h z)
    rw [wt, En]; linarith
  have w0 : ∀ z, 0 ≤ wt U m h c α z := fun z => le_trans (by positivity) (lb z)
  have yb : ∀ z, ‖mid h z - m‖ ^ 2 ≤ 2 / q * wt U m h c α z := fun z => by
    have a := lb z
    have b := sq_nonneg ‖z.2‖
    rw [div_mul_eq_mul_div, le_div_iff₀ q0]; linarith
  have vb : ∀ z : E × E, ‖z.2‖ ^ 2 ≤ 8 * wt U m h c α z := fun z => by
    have a := lb z
    have b : 0 ≤ q / 2 * ‖mid h z - m‖ ^ 2 := by positivity
    linarith
  have cpt : ∀ k : ℕ, ∃ C : Set (E × E), IsCompact C ∧ ∀ z, wt U m h c α z < k → z ∈ C := fun k => by
    refine ⟨Metric.closedBall (m, 0) (√(2 / q * k) + (1 + h) * √(8 * k)), isCompact_closedBall _ _, fun z hz => ?_⟩
    have v1 : ‖z.2‖ ≤ √(8 * k) := Real.le_sqrt_of_sq_le ((vb z).trans (by linarith))
    have y1 : ‖mid h z - m‖ ≤ √(2 / q * k) := Real.le_sqrt_of_sq_le ((yb z).trans (by gcongr))
    have e : z.1 - m = (mid h z - m) - (h / 2) • z.2 := by unfold mid; module
    have x1 : ‖z.1 - m‖ ≤ √(2 / q * k) + h * √(8 * k) := by
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_eq_abs, abs_of_pos (by positivity)]
      have : h / 2 * ‖z.2‖ ≤ h * √(8 * k) := by gcongr; linarith
      linarith
    have r0 := Real.sqrt_nonneg (8 * (k : ℝ))
    have r1 := Real.sqrt_nonneg (2 / q * (k : ℝ))
    have r2 := mul_nonneg h0.le r0
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_eq_norm, dist_eq_norm, sub_zero]
    exact max_le (by linarith) (by linarith)
  obtain ⟨μ, pμ, st⟩ := StrnStat.exists_weight mF (fun o => (Fs_cont cs cn cK o.1).comp (continuous_id.prodMk continuous_const)) cw.measurable w0 cpt
    (sub_nonneg.mpr S1.le) (by linarith) D0 dr (m, 0)
  have st' : (μ.prod (ν.prod (stdGaussian E))).map (Fs s n K h c σ) = μ := st
  have q1 : ENNReal.ofReal (1 - S) < 1 := by rw [ENNReal.ofReal_lt_one]; linarith
  have I := stat_lint mF st' (G := fun z => ENNReal.ofReal (wt U m h c α z)) cw.measurable.ennreal_ofReal (fun _ => ENNReal.ofReal_ne_top) q1
    (ENNReal.ofReal_ne_top (r := D)) fun z => by
      refine (dr z).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (mul_nonneg (by linarith) (w0 z)) D0, ENNReal.ofReal_mul (by linarith)]
  have iw : Integrable (wt U m h c α) μ := by
    refine ⟨cw.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall w0)).mpr (I.trans_lt ?_)⟩
    exact ENNReal.div_lt_top ENNReal.ofReal_ne_top (tsub_pos_of_lt q1).ne'
  refine ⟨μ, ⟨pμ, fun z => ?_⟩, stat_rk mF st'⟩
  have cl : Continuous (lin m z) := by unfold lin; fun_prop
  refine (memLp_two_iff_integrable_sq cl.aestronglyMeasurable).mpr
    ((iw.const_mul (4 / q * ‖z.1‖ ^ 2 + 16 * ‖z.2 - (h / 2) • z.1‖ ^ 2)).mono' (cl.pow 2).aestronglyMeasurable (.of_forall fun o => ?_))
  rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have e : lin m z o = ⟪z.1, mid h o - m⟫ + ⟪z.2 - (h / 2) • z.1, o.2⟫ := by
    unfold lin mid
    rw [inner_sub_left, real_inner_smul_left, show o.1 + (h / 2) • o.2 - m = (o.1 - m) + (h / 2) • o.2 by module, inner_add_right, real_inner_smul_right]
    ring
  have a1 : ⟪z.1, mid h o - m⟫ ^ 2 ≤ ‖z.1‖ ^ 2 * (2 / q * wt U m h c α o) := by
    rw [← sq_abs]
    calc _ ≤ (‖z.1‖ * ‖mid h o - m‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖z.1‖ ^ 2 * ‖mid h o - m‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (yb o) (sq_nonneg _)
  have a2 : ⟪z.2 - (h / 2) • z.1, o.2⟫ ^ 2 ≤ ‖z.2 - (h / 2) • z.1‖ ^ 2 * (8 * wt U m h c α o) := by
    rw [← sq_abs]
    calc _ ≤ (‖z.2 - (h / 2) • z.1‖ * ‖o.2‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖z.2 - (h / 2) • z.1‖ ^ 2 * ‖o.2‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (vb o) (sq_nonneg _)
  rw [e]
  have f : (4 / q * ‖z.1‖ ^ 2 + 16 * ‖z.2 - (h / 2) • z.1‖ ^ 2) * wt U m h c α o =
      2 * (‖z.1‖ ^ 2 * (2 / q * wt U m h c α o)) + 2 * (‖z.2 - (h / 2) • z.1‖ ^ 2 * (8 * wt U m h c α o)) := by ring
  rw [f]
  linarith [sq_nonneg (⟪z.1, mid h o - m⟫ - ⟪z.2 - (h / 2) • z.1, o.2⟫)]

end RTS.GsrDrift
