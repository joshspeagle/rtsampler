import RTS.Langevin.GeneralTargets.CoupledRun
/-!
# Small terms under the invariant law (paper: `thm:long-langevin`)

The reference chain keeps the law `π ⊗ N(0, I)`. Under this law three numbers are small in high dimension, and all their moments have the right
order in `1/D`:

* `inner_mom`, `cross_mom`: `(v · s(x)) / D`, the work of the score along the velocity, has the size `D^{-1/2}`;
* `chi_mom`: `1 - |v|²/D`, the error of the speed, has the size `D^{-1/2}`;
* `over_mom`: the part of `|s(x)|²/D` above the level `2 M` has the size `1/D`.

All bounds come from exponential moments, so they hold in every dimension `D ≥ 2` with constants that contain only the order of the moment and `M`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.LngMom
open GelScore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {s : E → E} {U : E → ℝ} {M : ℝ}

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- An even power is below an exponential function on both sides. -/
theorem even_pow (k : ℕ) (y : ℝ) : y ^ (2 * k) ≤ (2 * k)! * (exp y + exp (-y)) := by
  have h := pow_div_factorial_le_exp (x := |y|) (abs_nonneg y) (2 * k)
  rw [div_le_iff₀ (by positivity), pow_mul, sq_abs, ← pow_mul] at h
  have a : exp |y| ≤ exp y + exp (-y) := by
    rcases abs_cases y with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith [exp_pos y, exp_pos (-y)]
  calc _ ≤ exp |y| * (2 * k)! := h
    _ ≤ (exp y + exp (-y)) * (2 * k)! := by gcongr
    _ = _ := mul_comm _ _

/-- **Moments of one direction of a normal vector.** -/
theorem inner_mom (a : E) (k : ℕ) :
    ∫⁻ v, ENNReal.ofReal (⟪v, a⟫ ^ (2 * k)) ∂stdGaussian E ≤ ENNReal.ofReal (4 * (2 * k)! * ‖a‖ ^ (2 * k)) := by
  obtain ⟨e, he⟩ : ∃ e, e = ‖a‖⁻¹ • a := ⟨_, rfl⟩
  have e1 : ‖e‖ ≤ 1 := by
    rw [he, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have ea : ∀ v, ⟪v, a⟫ = ‖a‖ * ⟪v, e⟫ := fun v => by
    rcases eq_or_ne a 0 with z | n
    · simp [z]
    · rw [he, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr n), one_mul]
  have x : ∀ e' : E, ‖e'‖ ≤ 1 → ∫⁻ v, ENNReal.ofReal (exp ⟪v, e'⟫) ∂stdGaussian E ≤ ENNReal.ofReal 2 := fun e' h => by
    rw [ShiftedNoise.lintegral_exp_inner]
    refine ENNReal.ofReal_le_ofReal ?_
    have a1 : ‖e'‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
    calc exp (‖e'‖ ^ 2 / 2) ≤ exp (1 / 2) := exp_le_exp.mpr (by linarith)
      _ ≤ 2 := by
        have h2 : exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
          rw [← exp_nat_mul]; norm_num; linarith [exp_one_lt_d9]
        exact (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) two_ne_zero).mp h2
  have m1 : Measurable fun v : E => ENNReal.ofReal (exp ⟪v, e⟫) := by fun_prop
  have m2 : Measurable fun v : E => ENNReal.ofReal (exp ⟪v, -e⟫) := by fun_prop
  have m3 : Measurable fun v : E => ENNReal.ofReal (exp ⟪v, e⟫) + ENNReal.ofReal (exp ⟪v, -e⟫) := m1.add m2
  calc ∫⁻ v, ENNReal.ofReal (⟪v, a⟫ ^ (2 * k)) ∂stdGaussian E
      ≤ ∫⁻ v, ENNReal.ofReal (‖a‖ ^ (2 * k) * (2 * k)!) * (ENNReal.ofReal (exp ⟪v, e⟫) + ENNReal.ofReal (exp ⟪v, -e⟫)) ∂stdGaussian E := by
        refine lintegral_mono fun v => ?_
        rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [ea, mul_pow, mul_assoc, inner_neg_right]
        exact mul_le_mul_of_nonneg_left (even_pow k _) (by positivity)
    _ = ENNReal.ofReal (‖a‖ ^ (2 * k) * (2 * k)!) * (∫⁻ v, ENNReal.ofReal (exp ⟪v, e⟫) ∂stdGaussian E +
          ∫⁻ v, ENNReal.ofReal (exp ⟪v, -e⟫) ∂stdGaussian E) := by
        rw [lintegral_const_mul _ m3, lintegral_add_left m1]
    _ ≤ ENNReal.ofReal (‖a‖ ^ (2 * k) * (2 * k)!) * (ENNReal.ofReal 2 + ENNReal.ofReal 2) := by
        gcongr
        · exact x e e1
        · exact x (-e) (by rwa [norm_neg])
    _ = _ := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- The exponential moment of `|v|² - D` on the scale `√D`, on both sides. -/
theorem chi_exp (hD : 2 ≤ Module.finrank ℝ E) {r : ℝ} (r1 : r ^ 2 = 1) :
    ∫⁻ v : E, ENNReal.ofReal (exp (r * (√dd / 4 * (1 - ‖v‖ ^ 2 / dd)))) ∂stdGaussian E ≤ ENNReal.ofReal 2 := by
  have d2 : (2 : ℝ) ≤ dd := by exact_mod_cast hD
  have D0 : (0 : ℝ) < dd := by linarith
  have q0 : 0 < √dd := sqrt_pos.mpr D0
  have q2 : √dd ^ 2 = dd := sq_sqrt D0.le
  have q1 : 1 ≤ √dd := by rw [one_le_sqrt]; linarith
  obtain ⟨t, ht⟩ : ∃ t, t = -(r / (4 * √dd)) := ⟨_, rfl⟩
  have tt : t ^ 2 * dd = 1 / 16 := by
    rw [ht, neg_sq, div_pow, r1, mul_pow, q2]; field_simp; norm_num
  have t2 : t ^ 2 ≤ 1 / 32 := by nlinarith [sq_nonneg t]
  have t1 : |t| ≤ 1 / 4 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  obtain ⟨ta, tb⟩ := abs_le.mp t1
  have p : ∀ v : E, exp (r * (√dd / 4 * (1 - ‖v‖ ^ 2 / dd))) = exp (-(t * dd)) * exp (t * ‖v‖ ^ 2) := fun v => by
    rw [← exp_add]; congr 1
    rw [ht]
    field_simp
    rw [show √dd ^ 2 = dd from q2]; ring
  simp only [p]
  have m : Measurable fun v : E => ENNReal.ofReal (exp (t * ‖v‖ ^ 2)) := by fun_prop
  simp only [ENNReal.ofReal_mul (exp_pos (-(t * dd))).le]
  rw [lintegral_const_mul _ m, NoiseMoments.lintegral_exp_sq (by linarith), ← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have y0 : 0 < 1 - 2 * t := by linarith
  have lo : -(2 * t + 8 * t ^ 2) ≤ log (1 - 2 * t) := by
    have h := one_sub_inv_le_log_of_pos y0
    have : (1 - 2 * t)⁻¹ ≤ 1 + 2 * t + 8 * t ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ y0]
      nlinarith [mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ 1 - 4 * t)]
    linarith
  rw [rpow_def_of_pos y0, ← exp_add]
  calc exp (-(t * dd) + log (1 - 2 * t) * -(dd / 2)) ≤ exp (1 / 4) := exp_le_exp.mpr (by nlinarith)
    _ ≤ exp 1 ^ (1 / 4 : ℝ) := by rw [← exp_mul]; simp
    _ ≤ 2 := by
      rw [← exp_mul, one_mul]
      have h2 : exp (1 / 4) ^ 4 ≤ 2 ^ 4 := by
        rw [← exp_nat_mul]; norm_num; linarith [exp_one_lt_d9]
      exact (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (by norm_num)).mp h2

/-- **Moments of the error of the speed**, `1 - |v|²/D` for a normal vector `v`. -/
theorem chi_mom (hD : 2 ≤ Module.finrank ℝ E) (k : ℕ) :
    ∫⁻ v : E, ENNReal.ofReal ((1 - ‖v‖ ^ 2 / dd) ^ (2 * k)) ∂stdGaussian E ≤ ENNReal.ofReal (4 * (2 * k)! * 16 ^ k / dd ^ k) := by
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have q2 : √dd ^ 2 = dd := sq_sqrt D0.le
  have c0 : 0 ≤ 16 ^ k / dd ^ k * ((2 * k)! : ℝ) := by positivity
  have m1 : Measurable fun v : E => ENNReal.ofReal (exp (1 * (√dd / 4 * (1 - ‖v‖ ^ 2 / dd)))) := by fun_prop
  have m2 : Measurable fun v : E => ENNReal.ofReal (exp (-1 * (√dd / 4 * (1 - ‖v‖ ^ 2 / dd)))) := by fun_prop
  have m3 : Measurable fun v : E => ENNReal.ofReal (exp (1 * (√dd / 4 * (1 - ‖v‖ ^ 2 / dd)))) +
    ENNReal.ofReal (exp (-1 * (√dd / 4 * (1 - ‖v‖ ^ 2 / dd)))) := m1.add m2
  calc ∫⁻ v : E, ENNReal.ofReal ((1 - ‖v‖ ^ 2 / dd) ^ (2 * k)) ∂stdGaussian E
      ≤ ∫⁻ v : E, ENNReal.ofReal (16 ^ k / dd ^ k * (2 * k)!) * (ENNReal.ofReal (exp (1 * (√dd / 4 * (1 - ‖v‖ ^ 2 / dd)))) +
          ENNReal.ofReal (exp (-1 * (√dd / 4 * (1 - ‖v‖ ^ 2 / dd))))) ∂stdGaussian E := by
        refine lintegral_mono fun v => ?_
        rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_mul c0]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := even_pow k (√dd / 4 * (1 - ‖v‖ ^ 2 / dd))
        have e : (√dd / 4 * (1 - ‖v‖ ^ 2 / dd)) ^ (2 * k) = dd ^ k / 16 ^ k * (1 - ‖v‖ ^ 2 / dd) ^ (2 * k) := by
          rw [mul_pow, pow_mul (√dd / 4) 2 k, div_pow, q2, div_pow]; norm_num
        rw [e] at h
        calc (1 - ‖v‖ ^ 2 / dd) ^ (2 * k) = 16 ^ k / dd ^ k * (dd ^ k / 16 ^ k * (1 - ‖v‖ ^ 2 / dd) ^ (2 * k)) := by field_simp
          _ ≤ 16 ^ k / dd ^ k * _ := mul_le_mul_of_nonneg_left h (by positivity)
          _ = _ := by rw [one_mul, neg_one_mul]; ring
    _ = ENNReal.ofReal (16 ^ k / dd ^ k * (2 * k)!) * (∫⁻ v : E, ENNReal.ofReal (exp (1 * (√dd / 4 * (1 - ‖v‖ ^ 2 / dd)))) ∂stdGaussian E +
          ∫⁻ v : E, ENNReal.ofReal (exp (-1 * (√dd / 4 * (1 - ‖v‖ ^ 2 / dd)))) ∂stdGaussian E) := by
        rw [lintegral_const_mul _ m3, lintegral_add_left m1]
    _ ≤ ENNReal.ofReal (16 ^ k / dd ^ k * (2 * k)!) * (ENNReal.ofReal 2 + ENNReal.ofReal 2) := by
        gcongr
        · exact chi_exp hD (by norm_num)
        · exact chi_exp hD (by norm_num)
    _ = _ := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul c0]
        congr 1; ring

/-- **Moments of the score above the level `2 M`.** -/
theorem over_mom (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal (max (‖s x‖ ^ 2 / dd - 2 * M) 0 ^ k) ∂law U ≤ ENNReal.ofReal (2 * k ! * (4 * M) ^ k / dd ^ k) := by
  have M0 := T.M0
  have cs := T.cont
  haveI := T.prob
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have k1 : 2 * (1 / (4 * M)) * M = 1 / 2 := by field_simp; norm_num
  have h := exp_sq T (lam := 1 / (4 * M)) (by positivity) (by rw [k1]; norm_num)
  rw [k1] at h
  have two : ((1 : ℝ) - 1 / 2) ^ (-(dd / 2)) = exp (dd / 2 * log 2) := by
    rw [rpow_def_of_pos (by norm_num)]
    congr 1
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, log_inv]; ring
  rw [two] at h
  have l2 : log 2 ≤ 1 := by have := log_two_lt_d9; linarith
  have c0 : 0 ≤ k ! * (4 * M) ^ k / dd ^ k := by positivity
  have p : ∀ x, ENNReal.ofReal (max (‖s x‖ ^ 2 / dd - 2 * M) 0 ^ k) ≤ ENNReal.ofReal (k ! * (4 * M) ^ k / dd ^ k) *
      (1 + ENNReal.ofReal (exp (-(dd / 2))) * ENNReal.ofReal (exp (1 / (4 * M) * ‖s x‖ ^ 2))) := fun x => by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul c0]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨t, ht⟩ : ∃ t, t = max (‖s x‖ ^ 2 / dd - 2 * M) 0 := ⟨_, rfl⟩
    have t0 : 0 ≤ t := by rw [ht]; exact le_max_right _ _
    rw [← ht]
    have a := pow_div_factorial_le_exp (x := dd * t / (4 * M)) (by positivity) k
    have b : exp (dd * t / (4 * M)) ≤ 1 + exp (-(dd / 2)) * exp (1 / (4 * M) * ‖s x‖ ^ 2) := by
      rcases le_total (‖s x‖ ^ 2 / dd - 2 * M) 0 with c | c
      · rw [ht, max_eq_right c]; simp; positivity
      · rw [ht, max_eq_left c, ← exp_add]
        have : dd * (‖s x‖ ^ 2 / dd - 2 * M) / (4 * M) = -(dd / 2) + 1 / (4 * M) * ‖s x‖ ^ 2 := by field_simp; ring
        rw [this]; linarith
    have e : t ^ k = k ! * (4 * M) ^ k / dd ^ k * ((dd * t / (4 * M)) ^ k / k !) := by
      rw [div_pow]; field_simp; rw [mul_pow]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (a.trans b) c0
  refine (lintegral_mono p).trans ?_
  have m : Measurable fun x => ENNReal.ofReal (exp (1 / (4 * M) * ‖s x‖ ^ 2)) := by fun_prop
  have m' : Measurable fun x => 1 + ENNReal.ofReal (exp (-(dd / 2))) * ENNReal.ofReal (exp (1 / (4 * M) * ‖s x‖ ^ 2)) :=
    measurable_const.add (m.const_mul _)
  rw [lintegral_const_mul _ m', lintegral_add_left measurable_const, lintegral_const_mul _ m, lintegral_const,
    measure_univ, mul_one]
  have g : ENNReal.ofReal (exp (-(dd / 2))) * ∫⁻ x, ENNReal.ofReal (exp (1 / (4 * M) * ‖s x‖ ^ 2)) ∂law U ≤ 1 := by
    refine (mul_le_mul_right h _).trans ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [exp_le_one_iff]; nlinarith
  refine (mul_le_mul_right (add_le_add_right g _) _).trans (le_of_eq ?_)
  rw [show (1 : ℝ≥0∞) + 1 = ENNReal.ofReal 2 by rw [ENNReal.ofReal_ofNat]; norm_num, ← ENNReal.ofReal_mul c0]
  congr 1; ring

/-- **Moments of the work of the score**, `(v · s(x)) / D` under `π ⊗ N(0, I)`. -/
theorem cross_mom (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (k : ℕ) :
    ∫⁻ w, ENNReal.ofReal ((⟪w.2, s w.1⟫ / dd) ^ (2 * k)) ∂(law U).prod (stdGaussian E) ≤
      ENNReal.ofReal (8 * (2 * k)! * k ! * (2 * M) ^ k / dd ^ k) := by
  have M0 := T.M0
  have cs := T.cont
  haveI := T.prob
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have m : Measurable fun w : E × E => ENNReal.ofReal ((⟪w.2, s w.1⟫ / dd) ^ (2 * k)) := by fun_prop
  rw [lintegral_prod _ m.aemeasurable]
  have p : ∀ x, ∫⁻ v, ENNReal.ofReal ((⟪v, s x⟫ / dd) ^ (2 * k)) ∂stdGaussian E ≤
      ENNReal.ofReal (4 * (2 * k)! / dd ^ k) * ENNReal.ofReal ((‖s x‖ ^ 2 / dd) ^ k) := fun x => by
    have e : ∀ v, ENNReal.ofReal ((⟪v, s x⟫ / dd) ^ (2 * k)) = ENNReal.ofReal (1 / dd ^ (2 * k)) * ENNReal.ofReal (⟪v, s x⟫ ^ (2 * k)) := fun v => by
      rw [← ENNReal.ofReal_mul (by positivity), div_pow]; congr 1; ring
    simp only [e]
    rw [lintegral_const_mul _ (by fun_prop)]
    refine (mul_le_mul_right (inner_mom (s x) k) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_pow, ← pow_mul, show 2 * k = k + k by ring, pow_add dd]; field_simp
  refine (lintegral_mono p).trans ?_
  rw [lintegral_const_mul _ (by fun_prop)]
  refine (mul_le_mul_right (mom T hD k) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

end RTS.LngMom
