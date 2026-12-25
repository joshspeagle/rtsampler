import RTS.Collapse.UnitSpeed.RefreshDensity
import RTS.Dynamics.PolarGaussian.GaussianNormMoments

/-!
# Domination of the refresh, and exponential moments of the speed (finite-step unit-speed thermostat, `thm:unit-speed`)

`dominated`: for `c² + s² = 1` and `u` uniform on the sphere the law of `c √N u + s ξ` is at most `C` times the standard
Gaussian law, and `C` depends only on `c`. `speed_exp`: `E exp ((|ζ| - √N)² / 8) ≤ 3` for a standard Gaussian vector in
any dimension. -/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.SphereDirectionalDom

open Sampler ProductStart SphereDirectionalMehler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {c s : ℝ}

theorem measurable_md (c s r : ℝ) (w : E) : Measurable fun u : Dir E => ENNReal.ofReal (mm c s (r • (u : E)) w) :=
  (measurable_mmd c s).comp (measurable_const.prodMk measurable_id : Measurable fun u : Dir E => ((r, w), u))

theorem fr_three (s0 : 0 < s) {K r₀ r₁ r₂ : ℝ} (h1 : r₀ ≤ r₁) (h1' : r₁ ≤ r₀ + K) (h2 : r₂ ≤ r₀) (h2' : r₀ - K ≤ r₂)
    (w : E) : fr c s r₀ w ≤ ENNReal.ofReal (exp (c ^ 2 * K ^ 2 / (2 * s ^ 2))) * (fr c s r₁ w + fr c s r₂ w) := by
  have e := lintegral_const_mul (μ := unif E) (ENNReal.ofReal (exp (c ^ 2 * K ^ 2 / (2 * s ^ 2))))
    (f := fun u : Dir E => ENNReal.ofReal (mm c s (r₁ • (u : E)) w) + ENNReal.ofReal (mm c s (r₂ • (u : E)) w))
    ((measurable_md c s r₁ w).add (measurable_md c s r₂ w))
  unfold fr
  rw [← lintegral_add_left (measurable_md c s r₁ w), ← e]
  refine lintegral_mono fun u => ?_
  have p : ∀ r : ℝ, 0 ≤ mm c s (r • (u : E)) w := fun r => by rw [mm_dir]; positivity
  rw [← ENNReal.ofReal_add (p _) (p _), ← ENNReal.ofReal_mul (exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (three s0 h1 h1' h2 h2' u w)

attribute [local irreducible] fr

theorem lint_two {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν] (C a : ℝ≥0∞) {G : α → ℝ≥0∞}
    (mG : Measurable G) : ∫⁻ y, C * (a + G y) ∂ν = C * (a + ∫⁻ y, G y ∂ν) := by
  have h := lintegral_const_mul (μ := ν) C (f := fun y => a + G y) (measurable_const.add mG)
  rw [h, lintegral_add_left measurable_const]; simp

/-- The density is bounded if both windows around the typical radius have mass at least `p`. -/
theorem fr_bound [Nontrivial E] (s0 : 0 < s) (cs : c ^ 2 + s ^ 2 = 1) {K p d : ℝ} (hp : 0 < p)
    (h1 : p ≤ (stdGaussian E).real {x | d ≤ ‖x‖ ∧ ‖x‖ ≤ d + K}) (h2 : p ≤ (stdGaussian E).real {x | ‖x‖ ≤ d ∧ d - K ≤ ‖x‖})
    (w : E) : fr c s d w ≤ ENNReal.ofReal (2 * exp (c ^ 2 * K ^ 2 / (2 * s ^ 2)) / p ^ 2) := by
  obtain ⟨C, hC⟩ : ∃ C, C = exp (c ^ 2 * K ^ 2 / (2 * s ^ 2)) := ⟨_, rfl⟩
  have C0 : 0 < C := by rw [hC]; exact exp_pos _
  let A : Set E := {x | d ≤ ‖x‖ ∧ ‖x‖ ≤ d + K}
  let B : Set E := {x | ‖x‖ ≤ d ∧ d - K ≤ ‖x‖}
  have mA : MeasurableSet A :=
      (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have mB : MeasurableSet B :=
      (measurableSet_le measurable_norm measurable_const).inter (measurableSet_le measurable_const measurable_norm)
  have pr : ∀ S : Set E, p ≤ (stdGaussian E).real S → ENNReal.ofReal p ≤ stdGaussian E S := fun S h => by
    rw [← ofReal_measureReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal h
  have mG : Measurable fun x : E => fr c s ‖x‖ w := (measurable_fr c s).comp (measurable_norm.prodMk measurable_const)
  have I := avg s0 cs w
  have s1 : ∀ x ∈ A, fr c s d w * ENNReal.ofReal p ≤ ENNReal.ofReal C * (fr c s ‖x‖ w + 1) := fun x hx => by
    calc fr c s d w * ENNReal.ofReal p ≤ fr c s d w * stdGaussian E B := mul_le_mul_right (pr B h2) _
      _ = ∫⁻ _ in B, fr c s d w ∂stdGaussian E := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in B, ENNReal.ofReal C * (fr c s ‖x‖ w + fr c s ‖y‖ w) ∂stdGaussian E := by
          refine setLIntegral_mono' mB fun y hy => ?_
          rw [hC]; exact fr_three s0 hx.1 hx.2 hy.1 hy.2 w
      _ ≤ ∫⁻ y, ENNReal.ofReal C * (fr c s ‖x‖ w + fr c s ‖y‖ w) ∂stdGaussian E := setLIntegral_le_lintegral _ _
      _ = _ := by rw [lint_two _ _ mG, I]
  have s2 : fr c s d w * ENNReal.ofReal p * ENNReal.ofReal p ≤ ENNReal.ofReal C * 2 := by
    calc fr c s d w * ENNReal.ofReal p * ENNReal.ofReal p ≤ fr c s d w * ENNReal.ofReal p * stdGaussian E A :=
        mul_le_mul_right (pr A h1) _
      _ = ∫⁻ _ in A, fr c s d w * ENNReal.ofReal p ∂stdGaussian E := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in A, ENNReal.ofReal C * (fr c s ‖x‖ w + 1) ∂stdGaussian E := setLIntegral_mono' mA s1
      _ ≤ ∫⁻ x, ENNReal.ofReal C * (fr c s ‖x‖ w + 1) ∂stdGaussian E := setLIntegral_le_lintegral _ _
      _ = _ := by
          simp only [add_comm _ (1 : ℝ≥0∞)]
          rw [lint_two _ _ mG, I, one_add_one_eq_two]
  rw [← hC]
  have pe : ENNReal.ofReal p * ENNReal.ofReal p = ENNReal.ofReal (p ^ 2) := by rw [← ENNReal.ofReal_mul hp.le, pow_two]
  rw [mul_assoc, pe] at s2
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le (.inl (by simpa using by positivity))
      (.inl ENNReal.ofReal_ne_top)]
  refine s2.trans (le_of_eq ?_)
  rw [mul_comm (2 : ℝ), ENNReal.ofReal_mul C0.le]; norm_num

/-- The bound in small dimension. -/
theorem fr_small [Nontrivial E] (s0 : 0 < s) (cs : c ^ 2 + s ^ 2 = 1) {d : ℝ} (hd : d ^ 2 = Module.finrank ℝ E)
    (hN : Module.finrank ℝ E ≤ 16) (w : E) : fr c s d w ≤ ENNReal.ofReal ((s ^ 16)⁻¹ * exp 8) := by
  have s1 : s ≤ 1 := by nlinarith [sq_nonneg c]
  unfold fr
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal ((s ^ 16)⁻¹ * exp 8))
      fun u => ENNReal.ofReal_le_ofReal ?_).trans_eq (by simp)
  rw [mm_dir]
  have hN' : d ^ 2 ≤ 16 := by rw [hd]; exact_mod_cast hN
  have hu : ‖(u : E)‖ = 1 := by simpa using u.2
  have ht := abs_real_inner_le_norm (u : E) w
  rw [hu, one_mul] at ht
  obtain ⟨t, h⟩ : ∃ t, t = ⟪(u : E), w⟫ := ⟨_, rfl⟩
  rw [← h] at ht ⊢
  have a1 : (s ^ Module.finrank ℝ E)⁻¹ ≤ (s ^ 16)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_of_le_one s0.le s1 hN)
  have a2 : -(c ^ 2 * d ^ 2 - 2 * c * d * t + c ^ 2 * ‖w‖ ^ 2) / (2 * s ^ 2) ≤ 8 := by
    rw [div_le_iff₀ (by positivity)]
    have t2 : t ^ 2 ≤ ‖w‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have e1 : c ^ 2 * d ^ 2 = d ^ 2 - s ^ 2 * d ^ 2 := by linear_combination d ^ 2 * cs
    nlinarith [sq_nonneg (d - c * t), mul_le_mul_of_nonneg_left t2 (sq_nonneg c), mul_le_mul_of_nonneg_left hN' (sq_nonneg s)]
  exact mul_le_mul a1 (exp_le_exp.mpr a2) (exp_pos _).le (by positivity)

/-- **The refresh from the sphere is dominated by the Gaussian law, with a constant that does not depend on the dimension.** -/
theorem dominated (s0 : 0 < s) (cs : c ^ 2 + s ^ 2 = 1) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (d : ℝ), 0 ≤ d →
      d ^ 2 = Module.finrank ℝ E → ∀ f : E → ℝ≥0∞, Measurable f →
        ∫⁻ u : Dir E, ∫⁻ ξ, f (c • (d • (u : E)) + s • ξ) ∂stdGaussian E ∂unif E ≤ ENNReal.ofReal C * ∫⁻ w,
            f w ∂stdGaussian E := by
  obtain ⟨K, p, hK, hp, hp1, hw⟩ := window
  obtain ⟨C, hC⟩ : ∃ C, C = max 1 (max (2 * exp (c ^ 2 * K ^ 2 / (2 * s ^ 2)) / p ^ 2) ((s ^ 16)⁻¹ * exp 8)) := ⟨_, rfl⟩
  refine ⟨C, by rw [hC]; exact le_max_left _ _, ?_⟩
  intro E _ _ _ _ _ _ d d0 hd f hf
  have b : ∀ w : E, fr c s d w ≤ ENNReal.ofReal C := fun w => by
    rcases le_total 16 (Module.finrank ℝ E) with h | h
    · obtain ⟨a1, a2⟩ := hw E d d0 hd h
      refine (fr_bound s0 cs hp a1 a2 w).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hC]; exact (le_max_left _ _).trans (le_max_right _ _)
    · refine (fr_small s0 cs hd h w).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hC]; exact (le_max_right _ _).trans (le_max_right _ _)
  have m1 : Measurable fun p : Dir E × E => ENNReal.ofReal (mm c s (d • (p.1 : E)) p.2) * f p.2 :=
    ((measurable_mmd c s).comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst :
      Measurable fun p : Dir E × E => ((d, p.2), p.1))).mul (hf.comp measurable_snd)
  calc ∫⁻ u : Dir E, ∫⁻ ξ, f (c • (d • (u : E)) + s • ξ) ∂stdGaussian E ∂unif E
      = ∫⁻ u : Dir E, ∫⁻ w, ENNReal.ofReal (mm c s (d • (u : E)) w) * f w ∂stdGaussian E ∂unif E :=
        lintegral_congr fun u => mehler s0 cs _ hf
    _ = ∫⁻ w, ∫⁻ u : Dir E, ENNReal.ofReal (mm c s (d • (u : E)) w) * f w ∂unif E ∂stdGaussian E :=
        lintegral_lintegral_swap m1.aemeasurable
    _ = ∫⁻ w, fr c s d w * f w ∂stdGaussian E := lintegral_congr fun w => by
          rw [fr]; exact lintegral_mul_const _ (measurable_md c s d w)
    _ ≤ ∫⁻ w, ENNReal.ofReal C * f w ∂stdGaussian E := lintegral_mono fun w => mul_le_mul_left (b w) _
    _ = _ := lintegral_const_mul _ hf

/-! ### The speed -/

/-- Exponential moments of the centered speed. -/
theorem speed_lin {d : ℝ} (d0 : 0 < d) (hd : d ^ 2 = Module.finrank ℝ E) (l : ℝ) :
    ∫⁻ x : E, ENNReal.ofReal (exp (l * (‖x‖ - d))) ∂stdGaussian E ≤ ENNReal.ofReal (2 * exp (l ^ 2)) := by
  rcases le_total 0 l with h | h
  · have k0 : 0 < d + l := by linarith
    obtain ⟨t, ht⟩ : ∃ t, t = l / (2 * (d + l)) := ⟨_, rfl⟩
    have t2 : 1 - 2 * t = d / (d + l) := by rw [ht]; field_simp; ring
    have t1 : t < 1 / 2 := by
      have : 0 < 1 - 2 * t := by rw [t2]; exact div_pos d0 k0
      linarith
    have pt : ∀ x : E, exp (l * (‖x‖ - d)) ≤ exp (l * (d + l) / 2 - l * d) * exp (t * ‖x‖ ^ 2) := fun x => by
      rw [← exp_add]
      refine exp_le_exp.mpr ?_
      have e : t * ‖x‖ ^ 2 = l * (‖x‖ ^ 2 / (d + l)) / 2 := by rw [ht]; field_simp
      have a : ‖x‖ ≤ (‖x‖ ^ 2 / (d + l) + (d + l)) / 2 := by
        rw [div_add' _ _ _ k0.ne', div_div, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (‖x‖ - (d + l))]
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left a h]
    have N := NoiseMoments.lintegral_exp_sq (E := E) t1
    calc _ ≤ ∫⁻ x : E, ENNReal.ofReal (exp (l * (d + l) / 2 - l * d)) * ENNReal.ofReal (exp (t * ‖x‖ ^ 2)) ∂stdGaussian E :=
          lintegral_mono fun x => by rw [← ENNReal.ofReal_mul (exp_pos _).le]; exact ENNReal.ofReal_le_ofReal (pt x)
      _ = ENNReal.ofReal (exp (l * (d + l) / 2 - l * d) * (1 - 2 * t) ^ (-(Module.finrank ℝ E / 2 : ℝ))) := by
          rw [lintegral_const_mul _ (by fun_prop), N, ← ENNReal.ofReal_mul (exp_pos _).le]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have q : (1 - 2 * t) ^ (-(Module.finrank ℝ E / 2 : ℝ)) ≤ exp (l * d / 2) := by
            rw [t2, ← hd, rpow_neg (by positivity), ← inv_rpow (by positivity), inv_div]
            have e : (d + l) / d = 1 + l / d := by field_simp
            have b : (d + l) / d ≤ exp (l / d) := by rw [e, add_comm]; exact add_one_le_exp _
            refine (rpow_le_rpow (by positivity) b (by positivity)).trans (le_of_eq ?_)
            rw [← exp_mul]; congr 1; field_simp
          calc _ ≤ exp (l * (d + l) / 2 - l * d) * exp (l * d / 2) := mul_le_mul_of_nonneg_left q (exp_pos _).le
            _ = exp (l ^ 2 / 2) := by rw [← exp_add]; congr 1; ring
            _ ≤ exp (l ^ 2) := exp_le_exp.mpr (by nlinarith [sq_nonneg l])
            _ ≤ _ := by linarith [exp_pos (l ^ 2)]
  · obtain ⟨m, hm⟩ : ∃ m, m = -l := ⟨_, rfl⟩
    have m0 : 0 ≤ m := by linarith
    have hl : l = -m := by linarith
    have pt : ∀ x : E, exp (l * (‖x‖ - d)) ≤ 1 + exp (m * d) * exp (-(m / d) * ‖x‖ ^ 2) := fun x => by
      rw [← exp_add]
      rcases le_total d ‖x‖ with k | k
      · have : exp (l * (‖x‖ - d)) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg h (by linarith))
        linarith [exp_pos (m * d + -(m / d) * ‖x‖ ^ 2)]
      · have : exp (l * (‖x‖ - d)) ≤ exp (m * d + -(m / d) * ‖x‖ ^ 2) := by
          refine exp_le_exp.mpr ?_
          have e : m * d + -(m / d) * ‖x‖ ^ 2 = m * ((d - ‖x‖) * (d + ‖x‖) / d) := by field_simp; ring
          have a : d - ‖x‖ ≤ (d - ‖x‖) * (d + ‖x‖) / d := by
            rw [le_div_iff₀ d0]; nlinarith [norm_nonneg x]
          rw [e, hl]; nlinarith [mul_le_mul_of_nonneg_left a m0]
        linarith
    have t1 : -(m / d) < 1 / 2 := by have : 0 ≤ m / d := by positivity
                                     linarith
    have N := NoiseMoments.lintegral_exp_sq (E := E) t1
    calc _ ≤ ∫⁻ x : E, (1 + ENNReal.ofReal (exp (m * d)) * ENNReal.ofReal (exp (-(m / d) * ‖x‖ ^ 2))) ∂stdGaussian E :=
          lintegral_mono fun x => by
            rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
            exact ENNReal.ofReal_le_ofReal (pt x)
      _ = ENNReal.ofReal (1 + exp (m * d) * (1 - 2 * -(m / d)) ^ (-(Module.finrank ℝ E / 2 : ℝ))) := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul _ (by fun_prop), N, ← ENNReal.ofReal_mul (exp_pos _).le,
            ENNReal.ofReal_add zero_le_one (by have : 0 ≤ m / d := by positivity
                                               have : 0 ≤ 1 - 2 * -(m / d) := by linarith
                                               positivity)]
          simp
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          obtain ⟨x, hx⟩ : ∃ x, x = 2 * (m / d) := ⟨_, rfl⟩
          have x0 : 0 ≤ x := by rw [hx]; positivity
          have e : 1 - 2 * -(m / d) = 1 + x := by rw [hx]; ring
          have lg : x - x ^ 2 / 2 ≤ log (1 + x) := by
            refine le_trans ?_ (le_log_one_add_of_nonneg x0)
            rw [le_div_iff₀ (by linarith)]; nlinarith [mul_nonneg x0 (sq_nonneg x)]
          have q : exp (m * d) * (1 + x) ^ (-(Module.finrank ℝ E / 2 : ℝ)) ≤ exp (m ^ 2) := by
            rw [rpow_def_of_pos (by linarith), ← exp_add, ← hd]
            refine exp_le_exp.mpr ?_
            have := mul_le_mul_of_nonneg_left lg (by positivity : 0 ≤ d ^ 2 / 2)
            have e2 : d ^ 2 / 2 * (x - x ^ 2 / 2) = m * d - m ^ 2 := by rw [hx]; field_simp
            rw [e2] at this; linarith
          rw [e, hl, neg_sq]
          have : 1 ≤ exp (m ^ 2) := one_le_exp (sq_nonneg m)
          linarith

/-- **The squared distance of the speed from `√N` has an exponential moment that does not depend on the dimension.** -/
theorem speed_exp {d : ℝ} (d0 : 0 < d) (hd : d ^ 2 = Module.finrank ℝ E) :
    ∫⁻ x : E, ENNReal.ofReal (exp ((‖x‖ - d) ^ 2 / 8)) ∂stdGaussian E ≤ ENNReal.ofReal 3 := by
  have e : ∀ x : E, ENNReal.ofReal (exp ((‖x‖ - d) ^ 2 / 8)) =
      ∫⁻ g : ℝ, ENNReal.ofReal (exp (g / 2 * (‖x‖ - d))) ∂stdGaussian ℝ := fun x => by
    have h := ShiftedNoise.lintegral_exp_inner (E := ℝ) ((‖x‖ - d) / 2)
    rw [norm_eq_abs, sq_abs] at h
    rw [show (‖x‖ - d) ^ 2 / 8 = ((‖x‖ - d) / 2) ^ 2 / 2 by ring, ← h]
    refine lintegral_congr fun g => ?_
    congr 2
    change (‖x‖ - d) / 2 * g = _
    ring
  have m1 : Measurable fun p : E × ℝ => ENNReal.ofReal (exp (p.2 / 2 * (‖p.1‖ - d))) := by fun_prop
  simp only [e]
  rw [lintegral_lintegral_swap m1.aemeasurable]
  have N := NoiseMoments.lintegral_exp_sq (E := ℝ) (t := 1 / 4) (by norm_num)
  calc _ ≤ ∫⁻ g : ℝ, ENNReal.ofReal 2 * ENNReal.ofReal (exp (1 / 4 * ‖g‖ ^ 2)) ∂stdGaussian ℝ := lintegral_mono fun g => by
          refine (speed_lin d0 hd (g / 2)).trans (le_of_eq ?_)
          rw [← ENNReal.ofReal_mul (by norm_num), norm_eq_abs, sq_abs]; congr 3; ring
    _ = ENNReal.ofReal (2 * (1 / 2) ^ (-(1 / 2 : ℝ))) := by
          rw [lintegral_const_mul _ (by fun_prop), N, ← ENNReal.ofReal_mul (by norm_num), Module.finrank_self]; norm_num
    _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          obtain ⟨y, hy⟩ : ∃ y, y = (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
          have y2 : y ^ 2 = 2 := by
            rw [hy, ← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
          have y0 : 0 ≤ y := by rw [hy]; positivity
          rw [← hy]; nlinarith

end RTS.SphereDirectionalDom
