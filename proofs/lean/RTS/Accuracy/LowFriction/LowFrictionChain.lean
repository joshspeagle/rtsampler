import RTS.Accuracy.LowFriction.LowFrictionStep
import RTS.Accuracy.LowFriction.SquaredDistanceMixing
import RTS.Concentration.FixedStep.ConditionalStepMean

/-!
# The chain at low friction (paper: `prop:low-friction`)

`Vz` is the form of `ExplCircle` as a function of the state. `mean_low` bounds its mean after a step of two coupled copies and `drift_low`
the drift to the state at rest in the mode. `ExplLowAlgo.low_add` and `ExplLowFull.low_gen` use them for the algorithm.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ExplLow

open RateTarget RatePair RateEnergy RateKernel RateTransport RateMixing RandomStep ExplCircle ExplStep ExplMix
open ChainStep (mid)

section form

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b c h : ℝ}

/-- The form of a state: `mid h z` is the midpoint and `mid h z - (h (1 + c) / (2 c)) z.2` the previous midpoint, without the refresh. -/
noncomputable def Vz (b c h : ℝ) (z : E × E) : ℝ := Wf b c (mid h z) (mid h z - (h * (1 + c) / 2 / c) • z.2)

theorem mid_sub (h : ℝ) (z w : E × E) : mid h (z - w) = mid h z - mid h w := by
  simp only [mid, Prod.fst_sub, Prod.snd_sub]; module

theorem Vz_cont : Continuous (Vz (E := E) b c h) := by unfold Vz Wf mid; fun_prop

theorem Vz_pos (c0 : 0 < c) (h : ℝ) (z : E × E) : (1 + c) • z.1 = mid h z + c • (mid h z - (h * (1 + c) / 2 / c) • z.2) := by
  unfold mid; match_scalars <;> field_simp <;> ring

/-- The form is a squared distance. -/
theorem Vz_sq (c0 : 0 < c) (h0 : 0 < h) (bc : b ^ 2 < c) : ∃ A, Sq (Vz (E := E) b c h) A := by
  have k0 : 0 < c - b ^ 2 := by linarith
  refine ⟨max 1 (max (2 * c / ((1 + c) * (c - b ^ 2))) ((2 * c / (h * (1 + c))) ^ 2 * (2 * (c / (c - b ^ 2) + 1 / (c - b ^ 2))))),
    Vz_cont, fun z => Wf_nonneg bc.le _ _, fun z w => ?_, lt_max_of_lt_left one_pos, fun z => ?_⟩
  · have n := Wf_nonneg bc.le (mid h z + mid h w) (mid h z - (h * (1 + c) / 2 / c) • z.2 + (mid h w - (h * (1 + c) / 2 / c) • w.2))
    have e : Vz b c h (z - w) + Wf b c (mid h z + mid h w) (mid h z - (h * (1 + c) / 2 / c) • z.2 + (mid h w - (h * (1 + c) / 2 / c) • w.2)) =
        2 * Vz b c h z + 2 * Vz b c h w := by
      have e2 : mid h z - mid h w - (h * (1 + c) / 2 / c) • (z - w).2 =
          (mid h z - (h * (1 + c) / 2 / c) • z.2) - (mid h w - (h * (1 + c) / 2 / c) • w.2) := by rw [Prod.snd_sub]; module
      unfold Vz
      rw [mid_sub, e2]
      unfold Wf
      simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right]
      ring
    linarith
  · have V0 : 0 ≤ Vz b c h z := Wf_nonneg bc.le _ _
    obtain ⟨d, hd⟩ : ∃ d, d = mid h z := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p, p = d - (h * (1 + c) / 2 / c) • z.2 := ⟨_, rfl⟩
    have eV : Vz b c h z = Wf b c d p := by rw [Vz, hp, hd]
    have a1 : ‖d‖ ^ 2 ≤ c / (c - b ^ 2) * Wf b c d p := by
      calc ‖d‖ ^ 2 = c / (c - b ^ 2) * ((1 - b ^ 2 / c) * ‖d‖ ^ 2) := by field_simp
        _ ≤ _ := by gcongr; exact Wf_low c0 _ _
    have a2 : ‖p‖ ^ 2 ≤ 1 / (c - b ^ 2) * Wf b c d p := by
      calc ‖p‖ ^ 2 = 1 / (c - b ^ 2) * ((c - b ^ 2) * ‖p‖ ^ 2) := by field_simp
        _ ≤ _ := by gcongr; exact Wf_low' _ _ _ _
    have b1 : ‖z.1‖ ^ 2 ≤ 2 * c / ((1 + c) * (c - b ^ 2)) * Vz b c h z := by
      rw [eV]; exact pos_le c0 bc (by rw [hp, hd]; exact Vz_pos c0 h z)
    have b2 : ‖z.2‖ ^ 2 ≤ (2 * c / (h * (1 + c))) ^ 2 * (2 * (c / (c - b ^ 2) + 1 / (c - b ^ 2))) * Vz b c h z := by
      have e : z.2 = (2 * c / (h * (1 + c))) • (d - p) := by
        rw [hp]; match_scalars <;> field_simp <;> ring
      have t : ‖d - p‖ ^ 2 ≤ 2 * ‖d‖ ^ 2 + 2 * ‖p‖ ^ 2 := by
        have := parallelogram_law_with_norm ℝ d p
        nlinarith [mul_self_nonneg ‖d + p‖]
      rw [eV]
      calc ‖z.2‖ ^ 2 = (2 * c / (h * (1 + c))) ^ 2 * ‖d - p‖ ^ 2 := by
            conv_lhs => rw [e, norm_smul, mul_pow, norm_eq_abs, sq_abs]
        _ ≤ (2 * c / (h * (1 + c))) ^ 2 * (2 * (c / (c - b ^ 2) * Wf b c d p) + 2 * (1 / (c - b ^ 2) * Wf b c d p)) := by
            gcongr; linarith
        _ = _ := by ring
    have c1 := b1.trans (mul_le_mul_of_nonneg_right ((le_max_left _ ((2 * c / (h * (1 + c))) ^ 2 * (2 * (c / (c - b ^ 2) + 1 / (c - b ^ 2))))).trans
      (le_max_right 1 _)) V0)
    have c2 := b2.trans (mul_le_mul_of_nonneg_right ((le_max_right (2 * c / ((1 + c) * (c - b ^ 2))) _).trans (le_max_right 1 _)) V0)
    rw [Prod.norm_def]
    rcases max_choice ‖z.1‖ ‖z.2‖ with g | g
    · rw [g]; exact c1
    · rw [g]; exact c2

end form

section refresh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The refresh adds a constant to the mean of the form. -/
theorem refresh {b c : ℝ} (bc : b ^ 2 ≤ c) (X Y : E) (t t' : ℝ) :
    ∫⁻ ζ, ENNReal.ofReal (Wf b c (X + t • ζ) (Y + t' • ζ)) ∂stdGaussian E =
      ENNReal.ofReal (Wf b c X Y + Module.finrank ℝ E * (t ^ 2 - 2 * b * (t * t') + c * t' ^ 2)) := by
  obtain ⟨w, hw⟩ : ∃ w, w = (2 : ℝ) • (t • X - (b * t) • Y - (b * t') • X + (c * t') • Y) := ⟨_, rfl⟩
  have g := NoiseLimit.gm w
  have n := MeanStep.norm_moment (E := E)
  have ex : ∀ ζ : E, Wf b c (X + t • ζ) (Y + t' • ζ) = Wf b c X Y + ⟪w, ζ⟫ + (t ^ 2 - 2 * b * (t * t') + c * t' ^ 2) * ‖ζ‖ ^ 2 := fun ζ => by
    rw [hw]; unfold Wf
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm X ζ, real_inner_comm Y ζ]; ring
  have i1 : Integrable (fun ζ : E => ⟪w, ζ⟫) (stdGaussian E) := g.1.integrable (by norm_num)
  have i2 : Integrable (fun ζ : E => (t ^ 2 - 2 * b * (t * t') + c * t' ^ 2) * ‖ζ‖ ^ 2) (stdGaussian E) := n.1.const_mul _
  have i3 : Integrable (fun ζ : E => Wf b c X Y + ⟪w, ζ⟫) (stdGaussian E) := (integrable_const _).add i1
  have v : ∫ ζ, (Wf b c X Y + ⟪w, ζ⟫ + (t ^ 2 - 2 * b * (t * t') + c * t' ^ 2) * ‖ζ‖ ^ 2) ∂stdGaussian E =
      Wf b c X Y + Module.finrank ℝ E * (t ^ 2 - 2 * b * (t * t') + c * t' ^ 2) := by
    have e1 : ∫ ζ, (Wf b c X Y + ⟪w, ζ⟫ + (t ^ 2 - 2 * b * (t * t') + c * t' ^ 2) * ‖ζ‖ ^ 2) ∂stdGaussian E =
        ∫ ζ, (Wf b c X Y + ⟪w, ζ⟫) ∂stdGaussian E + ∫ ζ, (t ^ 2 - 2 * b * (t * t') + c * t' ^ 2) * ‖ζ‖ ^ 2 ∂stdGaussian E := integral_add i3 i2
    have e2 : ∫ ζ, (Wf b c X Y + ⟪w, ζ⟫) ∂stdGaussian E = ∫ _ζ : E, Wf b c X Y ∂stdGaussian E + ∫ ζ, ⟪w, ζ⟫ ∂stdGaussian E :=
      integral_add (integrable_const _) i1
    rw [e1, e2, integral_const_mul, g.2.1, n.2, integral_const, probReal_univ]
    simp; ring
  have i4 : Integrable (fun ζ : E => Wf b c X Y + ⟪w, ζ⟫ + (t ^ 2 - 2 * b * (t * t') + c * t' ^ 2) * ‖ζ‖ ^ 2) (stdGaussian E) := i3.add i2
  simp only [ex]
  rw [← ofReal_integral_eq_lintegral_ofReal i4 (.of_forall fun ζ => (Wf_nonneg bc _ _).trans_eq (ex ζ)), v]

end refresh

section chain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {β : Type*} [Fintype β] {n : β → E → E} {K : β → E → E →L[ℝ] E}
  {A : E → E →L[ℝ] E} {s : E → E} {b c h σ r₀ m M α : ℝ}

/-- One step of two copies. The refresh cancels and the previous midpoint is the old midpoint. -/
theorem twin_low (c0 : c ≠ 0) (p : (E × E) × (E × E)) (i : β) (ζ : E) :
    Vz b c h ((twin (Fs s n K h c σ) (p, (i, ζ))).1 - (twin (Fs s n K h c σ) (p, (i, ζ))).2) =
      Wf b c (mid h p.1 - mid h p.2 + (h * (1 + c) / 2) • (vk s n K h i (mid h p.1) p.1.2 - vk s n K h i (mid h p.2) p.2.2))
        (mid h p.1 - mid h p.2) := by
  unfold Vz twin
  simp only [Prod.snd_sub]
  rw [mid_sub, Fs_mid, Fs_mid, Fs_vel, Fs_vel]
  congr 1
  · module
  · match_scalars <;> field_simp <;> ring

/-- One step of a copy against the state at rest in `x₀`. -/
theorem rest_low (c0 : c ≠ 0) (x₀ : E) (z : E × E) (i : β) (ζ : E) :
    Vz b c h (Fs s n K h c σ (z, (i, ζ)) - (x₀, 0)) =
      Wf b c (mid h z - x₀ + (h * (1 + c) / 2) • vk s n K h i (mid h z) z.2 + (h / 2 * σ) • ζ) (mid h z - x₀ + (-(h / (2 * c) * σ)) • ζ) := by
  have e : mid h ((x₀, 0) : E × E) = x₀ := by simp [mid]
  unfold Vz
  simp only [Prod.snd_sub, sub_zero]
  rw [mid_sub, e, Fs_mid, Fs_vel]
  congr 1
  · module
  · match_scalars <;> field_simp <;> ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace β] [MeasurableSingletonClass β] {ν : Measure β}
  [IsProbabilityMeasure ν]

theorem wt (i : β) (x : ℝ) : ν {i} * ENNReal.ofReal x = ENNReal.ofReal (ν.real {i} * x) := by
  rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]

/-- **The mean of the form after a step of two copies.** -/
theorem mean_low (H : Num E b c h r₀ m M) (N : Bat (fun i => ν.real {i}) A n K α) (T : Tgt s m M) (cn : ∀ i, Continuous (n i))
    (cK : ∀ i, Continuous (K i)) (p : (E × E) × (E × E)) :
    ∫⁻ q, ENNReal.ofReal (Vz b c h (q.1 - q.2)) ∂rk (ν.prod (stdGaussian E)) (twin (Fs s n K h c σ)) p ≤
      ENNReal.ofReal ((r₀ + 4 / 3 * α) * Vz b c h (p.1 - p.2) +
        2 * (h * (1 + c) / 2) * ⟪(1 - b) • (mid h p.1 - mid h p.2) + (h * (1 + c) / 2) • (p.1.2 - p.2.2) -
            (h ^ 2 * (1 + c) / 2) • (s (mid h p.2) - s (mid h p.1)),
          ∑ i, ν.real {i} • ((K i (mid h p.1) p.2.2 - K i (mid h p.2) p.2.2) + h • (n i (mid h p.1) - n i (mid h p.2)))⟫ +
        5 * (h * (1 + c) / 2) ^ 2 *
          ∑ i, ν.real {i} * ‖(K i (mid h p.1) p.2.2 - K i (mid h p.2) p.2.2) + h • (n i (mid h p.1) - n i (mid h p.2))‖ ^ 2) := by
  have c0 := H.c0
  have mG : Measurable fun q : (E × E) × (E × E) => ENNReal.ofReal (Vz b c h (q.1 - q.2)) :=
    (Vz_cont.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal
  rw [lint_twin T.cont cn cK mG]
  simp only [twin_low c0.ne', lintegral_const, measure_univ, mul_one, wt]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg measureReal_nonneg (Wf_nonneg H.bc.le _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have ex : ∀ i, vk s n K h i (mid h p.1) p.1.2 - vk s n K h i (mid h p.2) p.2.2 =
      K i (mid h p.1) (p.1.2 - p.2.2) + ((K i (mid h p.1) p.2.2 - K i (mid h p.2) p.2.2) + h • (n i (mid h p.1) - n i (mid h p.2))) -
        h • (s (mid h p.2) - s (mid h p.1)) := fun i => by simp only [vk, map_sub]; module
  simp only [ex]
  have co := core N.p0 N.p1 (N.sym (mid h p.1)) (N.pos (mid h p.1)) N.α0 (N.top (mid h p.1)) (N.bar (mid h p.1) (p.1.2 - p.2.2))
    (N.firm (mid h p.1) (p.1.2 - p.2.2)) (r := fun i => (K i (mid h p.1) p.2.2 - K i (mid h p.2) p.2.2) + h • (n i (mid h p.1) - n i (mid h p.2)))
    H (T.two (mid h p.1) (mid h p.2))
  have eV : Vz b c h (p.1 - p.2) = Wf b c (mid h p.1 - mid h p.2) (mid h p.1 - mid h p.2 - (h * (1 + c) / 2 / c) • (p.1.2 - p.2.2)) := by
    rw [Vz, mid_sub, Prod.snd_sub]
  rw [eV]
  exact co

/-- **The drift** to the state at rest in the mode `x₀`. -/
theorem drift_low (H : Num E b c h r₀ m M) (N : Bat (fun i => ν.real {i}) A n K α) (T : Tgt s m M) (cn : ∀ i, Continuous (n i))
    (cK : ∀ i, Continuous (K i)) {x₀ : E} (hx : s x₀ = 0) (z : E × E) :
    ∫⁻ w, ENNReal.ofReal (Vz b c h (w - (x₀, 0))) ∂rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) z ≤
      ENNReal.ofReal ((r₀ + 4 / 3 * α) * Vz b c h (z - (x₀, 0)) + 5 * (h * (1 + c) / 2) ^ 2 * (h ^ 2 * ∑ i, ν.real {i} * ‖n i (mid h z)‖ ^ 2) +
        σ ^ 2 * Module.finrank ℝ E * (h ^ 2 / 4 * (1 + 2 * b / c + 1 / c))) := by
  have c0 := H.c0
  have b0 := H.b0
  have h0 := H.h0
  have mG : Measurable fun w : E × E => ENNReal.ofReal (Vz b c h (w - (x₀, 0))) :=
    (Vz_cont.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  obtain ⟨R, hR⟩ : ∃ R, R = σ ^ 2 * Module.finrank ℝ E * (h ^ 2 / 4 * (1 + 2 * b / c + 1 / c)) := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hR]; positivity
  have eR : (Module.finrank ℝ E : ℝ) * ((h / 2 * σ) ^ 2 - 2 * b * ((h / 2 * σ) * (-(h / (2 * c) * σ))) + c * (-(h / (2 * c) * σ)) ^ 2) = R := by
    rw [hR]; field_simp; ring
  rw [lint_F T.cont cn cK mG, ← hR]
  simp only [rest_low c0.ne', refresh H.bc.le, eR, wt]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg measureReal_nonneg (add_nonneg (Wf_nonneg H.bc.le _ _) R0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have p1 : ∑ i, ν.real {i} = 1 := N.p1
  have sp : ∀ X : β → ℝ, ∑ i, ν.real {i} * (X i + R) = ∑ i, ν.real {i} * X i + R := fun X => by
    simp only [mul_add]; rw [sum_add_distrib, ← sum_mul, p1, one_mul]
  rw [sp]
  have ex : ∀ i, vk s n K h i (mid h z) z.2 = K i (mid h z) z.2 + h • n i (mid h z) - h • (s x₀ - s (mid h z)) := fun i => by
    simp only [vk, hx]; module
  simp only [ex]
  have co := core N.p0 N.p1 (N.sym (mid h z)) (N.pos (mid h z)) N.α0 (N.top (mid h z)) (N.bar (mid h z) z.2)
    (N.firm (mid h z) z.2) (r := fun i => h • n i (mid h z)) H (T.two (mid h z) x₀)
  have z1 : ∑ i, ν.real {i} • (h • n i (mid h z)) = 0 := by
    have k : ∀ i, ν.real {i} • (h • n i (mid h z)) = h • (ν.real {i} • n i (mid h z)) := fun i => by module
    simp only [k, ← smul_sum]
    have := N.mean (mid h z)
    rw [this, smul_zero]
  have z2 : ∑ i, ν.real {i} * ‖h • n i (mid h z)‖ ^ 2 = h ^ 2 * ∑ i, ν.real {i} * ‖n i (mid h z)‖ ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]; ring
  simp only [z1, inner_zero_right, mul_zero, add_zero, z2] at co
  have eV : Vz b c h (z - (x₀, 0)) = Wf b c (mid h z - x₀) (mid h z - x₀ - (h * (1 + c) / 2 / c) • z.2) := by
    have e : mid h ((x₀, 0) : E × E) = x₀ := by simp [mid]
    rw [Vz, mid_sub, e, Prod.snd_sub, sub_zero]
  rw [eV]
  linarith

end chain

end RTS.ExplLow
