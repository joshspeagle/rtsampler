import Mathlib

/-!
# Sums over a grid as integrals of step functions (paper: `thm:product`)

These lemmas compare sums over grids of two different step sizes: each is within `O(η)` of an integral of a step function, and an
integral inequality of Grönwall type controls the difference.
-/

open Real MeasureTheory Finset

namespace RTS.StepTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem meas_step (g : ℕ → E) [MeasurableSpace E] (η : ℝ) : Measurable fun r : ℝ => g ⌊r / η⌋₊ :=
  (measurable_from_nat (f := g)).comp (Nat.measurable_floor.comp (measurable_id.div_const η))

omit [CompleteSpace E] in
theorem sm_step (g : ℕ → E) (η : ℝ) : StronglyMeasurable fun r : ℝ => g ⌊r / η⌋₊ := by
  exact (StronglyMeasurable.of_discrete (f := g)).comp_measurable (Nat.measurable_floor.comp (measurable_id.div_const η))

theorem floor_le {η t r : ℝ} (h0 : 0 < η) (hr : r ≤ t) : ⌊r / η⌋₊ ≤ ⌊t / η⌋₊ :=
  Nat.floor_le_floor (by gcongr)

omit [CompleteSpace E] in
theorem int_step {g : ℕ → E} {η t B : ℝ} (h0 : 0 < η) (t0 : 0 ≤ t) (hB : ∀ j ≤ ⌊t / η⌋₊, ‖g j‖ ≤ B) :
    IntervalIntegrable (fun r => g ⌊r / η⌋₊) volume 0 t := by
  rw [intervalIntegrable_iff, Set.uIoc_of_le t0]
  refine Measure.integrableOn_of_bounded (M := B) (by simp) (sm_step g η).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun r hr => hB _ (floor_le h0 hr.2))

theorem cell (g : ℕ → E) {η : ℝ} (h0 : 0 < η) (j : ℕ) : ∫ r in (j * η)..((j + 1 : ℕ) * η), g ⌊r / η⌋₊ = η • g j := by
  have e : ∫ r in (j * η)..((j + 1 : ℕ) * η), g ⌊r / η⌋₊ = ∫ _r in (j * η)..((j + 1 : ℕ) * η), g j := by
    refine intervalIntegral.integral_congr_ae ?_
    have : ∀ᵐ r : ℝ, r ≠ (j + 1 : ℕ) * η := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with r hr hm
    rw [Set.uIoc_of_le (by push_cast; nlinarith)] at hm
    congr 1
    rw [Nat.floor_eq_iff (div_nonneg ((by positivity : (0 : ℝ) ≤ j * η).trans hm.1.le) h0.le)]
    refine ⟨by rw [le_div_iff₀ h0]; exact hm.1.le, ?_⟩
    rw [div_lt_iff₀ h0]
    have := lt_of_le_of_ne hm.2 hr
    push_cast at this; exact this
  rw [e, intervalIntegral.integral_const]
  congr 1; push_cast; ring

/-- A sum over the grid against the integral of its step function. -/
theorem sum_int {g : ℕ → E} {η t B : ℝ} (h0 : 0 < η) (t0 : 0 ≤ t) (hB : ∀ j ≤ ⌊t / η⌋₊, ‖g j‖ ≤ B) :
    ‖(∫ r in (0 : ℝ)..t, g ⌊r / η⌋₊) - ∑ j ∈ range ⌊t / η⌋₊, η • g j‖ ≤ η * B := by
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊t / η⌋₊ := ⟨_, rfl⟩
  have n1 : (n : ℝ) * η ≤ t := by
    have := Nat.floor_le (div_nonneg t0 h0.le)
    rw [← hn, le_div_iff₀ h0] at this; exact this
  have n2 : t < (n + 1) * η := by
    have := Nat.lt_floor_add_one (t / η)
    rw [← hn, div_lt_iff₀ h0] at this; exact this
  have I := int_step h0 t0 hB
  have I1 : IntervalIntegrable (fun r => g ⌊r / η⌋₊) volume 0 (n * η) :=
    I.mono_set (by rw [Set.uIcc_of_le t0, Set.uIcc_of_le (by positivity)]; exact Set.Icc_subset_Icc_right n1)
  have I2 : IntervalIntegrable (fun r => g ⌊r / η⌋₊) volume (n * η) t :=
    I.mono_set (by rw [Set.uIcc_of_le t0, Set.uIcc_of_le n1]; exact Set.Icc_subset_Icc_left (by positivity))
  have s : ∫ r in (0 : ℝ)..(n * η), g ⌊r / η⌋₊ = ∑ j ∈ range n, η • g j := by
    have := intervalIntegral.sum_integral_adjacent_intervals (f := fun r => g ⌊r / η⌋₊) (μ := volume)
      (a := fun j : ℕ => (j : ℝ) * η) (n := n) fun j hj => by
        refine I1.mono_set ?_
        have a1 : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
        rw [Set.uIcc_of_le (by push_cast; nlinarith), Set.uIcc_of_le (by positivity)]
        exact Set.Icc_subset_Icc (by positivity) (by gcongr)
    rw [Nat.cast_zero, zero_mul] at this
    rw [← this]
    exact sum_congr rfl fun j _ => cell g h0 j
  rw [← intervalIntegral.integral_add_adjacent_intervals I1 I2, s, ← hn, add_sub_cancel_left]
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) fun r hr => ?_).trans ?_
  · rw [Set.uIoc_of_le n1] at hr
    exact hB _ (floor_le h0 hr.2)
  · rw [abs_of_nonneg (by linarith), mul_comm]
    gcongr; linarith

/-- A discrete convolution against the integral of step functions. -/
theorem conv_int {h g : ℕ → ℝ} {η t H G d : ℝ} (h0 : 0 < η) (t0 : 0 ≤ t) (hH : ∀ j ≤ ⌊t / η⌋₊, |h j| ≤ H)
    (hG : ∀ j ≤ ⌊t / η⌋₊, |g j| ≤ G) (d0 : 0 ≤ d) (hd : ∀ j < ⌊t / η⌋₊, |h (j + 1) - h j| ≤ d * η) :
    |(∫ r in (0 : ℝ)..t, h ⌊(t - r) / η⌋₊ * g ⌊r / η⌋₊) - ∑ j ∈ range ⌊t / η⌋₊, η * (h (⌊t / η⌋₊ - 1 - j) * g j)| ≤
      η * (H * G) + d * η * G * t := by
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊t / η⌋₊ := ⟨_, rfl⟩
  rw [← hn] at hH hG hd ⊢
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hH 0 (Nat.zero_le _))
  have G0 : 0 ≤ G := (abs_nonneg _).trans (hG 0 (Nat.zero_le _))
  have T := t / η
  have n1 : (n : ℝ) ≤ t / η := by rw [hn]; exact Nat.floor_le (div_nonneg t0 h0.le)
  have n2 : t / η < n + 1 := by rw [hn]; exact Nat.lt_floor_add_one _
  have bB : ∀ j ≤ ⌊t / η⌋₊, ‖h (n - 1 - j) * g j‖ ≤ H * G := fun j hj => by
    rw [norm_mul]; exact mul_le_mul (hH _ (by omega)) (hG _ (by omega)) (abs_nonneg _) H0
  have a := sum_int (g := fun j => h (n - 1 - j) * g j) h0 t0 bB
  rw [← hn] at a
  simp only [smul_eq_mul] at a
  have I1 := int_step (g := fun j => h (n - 1 - j) * g j) h0 t0 bB
  have mh : Measurable fun r : ℝ => h ⌊(t - r) / η⌋₊ := (meas_step h η).comp (measurable_const.sub measurable_id)
  have I2 : IntervalIntegrable (fun r => h ⌊(t - r) / η⌋₊ * g ⌊r / η⌋₊) volume 0 t := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le t0]
    refine Measure.integrableOn_of_bounded (M := H * G) (by simp) (mh.mul (meas_step g η)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun r hr => ?_)
    rw [norm_mul]
    exact mul_le_mul (hH _ (by rw [hn]; exact floor_le h0 (by linarith [hr.1]))) (hG _ (by rw [hn]; exact floor_le h0 hr.2))
      (abs_nonneg _) H0
  have b : |(∫ r in (0 : ℝ)..t, h ⌊(t - r) / η⌋₊ * g ⌊r / η⌋₊) - ∫ r in (0 : ℝ)..t, h (n - 1 - ⌊r / η⌋₊) * g ⌊r / η⌋₊| ≤
      d * η * G * t := by
    rw [← intervalIntegral.integral_sub I2 I1]
    have tt : d * η * G * t = d * η * G * |t - 0| := by rw [sub_zero, abs_of_nonneg t0]
    rw [tt, ← norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
    rw [Set.uIoc_of_le t0] at hr
    rw [← sub_mul, norm_mul]
    have r0 : 0 ≤ r / η := div_nonneg hr.1.le h0.le
    have j1 := Nat.floor_le r0
    have j2 := Nat.lt_floor_add_one (r / η)
    have jn : ⌊r / η⌋₊ ≤ n := by rw [hn]; exact floor_le h0 hr.2
    refine mul_le_mul ?_ (hG _ jn) (abs_nonneg _) (by positivity)
    obtain ⟨j, hj⟩ : ∃ j, j = ⌊r / η⌋₊ := ⟨_, rfl⟩
    obtain ⟨i, hi⟩ : ∃ i, i = ⌊(t - r) / η⌋₊ := ⟨_, rfl⟩
    have tr : 0 ≤ (t - r) / η := div_nonneg (by linarith [hr.2]) h0.le
    have i1 := Nat.floor_le tr
    have i2 := Nat.lt_floor_add_one ((t - r) / η)
    rw [← hj] at j1 j2 jn ⊢
    rw [← hi] at i1 i2 ⊢
    rw [sub_div] at i1 i2
    have c1 : i ≤ n - j := by
      have : (i : ℝ) < n - j + 1 := by linarith
      have : (i : ℝ) + j < n + 1 := by linarith
      have : i + j < n + 1 := by exact_mod_cast this
      omega
    have c2 : n < i + j + 2 := by
      have : (n : ℝ) < i + j + 2 := by linarith
      exact_mod_cast this
    have : i = n - 1 - j ∨ (i = (n - 1 - j) + 1 ∧ n - 1 - j < n) := by omega
    rcases this with k | ⟨k, k'⟩
    · rw [k, sub_self, norm_zero]; positivity
    · rw [k]; exact hd _ k'
  have := abs_add_le ((∫ r in (0 : ℝ)..t, h ⌊(t - r) / η⌋₊ * g ⌊r / η⌋₊) - ∫ r in (0 : ℝ)..t, h (n - 1 - ⌊r / η⌋₊) * g ⌊r / η⌋₊)
    ((∫ r in (0 : ℝ)..t, h (n - 1 - ⌊r / η⌋₊) * g ⌊r / η⌋₊) - ∑ j ∈ range n, η * (h (n - 1 - j) * g j))
  rw [sub_add_sub_cancel] at this
  rw [norm_eq_abs] at a
  linarith

/-- **An integral inequality.** -/
theorem vgron {Δ : ℝ → ℝ} {a C B T : ℝ} (a0 : 0 ≤ a) (C0 : 0 < C) (B0 : 0 ≤ B) (hB : ∀ t ∈ Set.Icc 0 T, Δ t ≤ B)
    (hI : ∀ t ∈ Set.Icc 0 T, IntervalIntegrable Δ volume 0 t)
    (h : ∀ t ∈ Set.Icc 0 T, Δ t ≤ a + C * ∫ r in (0 : ℝ)..t, Δ r) : ∀ t ∈ Set.Icc 0 T, Δ t ≤ 2 * a * exp (2 * C * T) := by
  have key : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, Δ t ≤ (2 * a + B / 2 ^ n) * exp (2 * C * t) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have := one_le_exp (by have := ht.1; positivity : 0 ≤ 2 * C * t)
      rw [pow_zero, div_one]
      have := hB t ht
      nlinarith
    | succ n ih =>
      intro t ht
      have c : ∫ r in (0 : ℝ)..t, exp (2 * C * r) = (exp (2 * C * t) - 1) / (2 * C) := by
        have d : ∀ r ∈ Set.uIcc 0 t, HasDerivAt (fun r => exp (2 * C * r) / (2 * C)) (exp (2 * C * r)) r := fun r _ => by
          have := (((hasDerivAt_id' r).const_mul (2 * C)).exp).div_const (2 * C)
          refine this.congr_deriv ?_
          field_simp
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (by
          exact (by fun_prop : Continuous fun r => exp (2 * C * r)).intervalIntegrable _ _)]
        rw [mul_zero, exp_zero]; ring
      have I : ∫ r in (0 : ℝ)..t, Δ r ≤ (2 * a + B / 2 ^ n) * ((exp (2 * C * t) - 1) / (2 * C)) := by
        rw [← c, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on ht.1 (hI t ht) (by
          exact (by fun_prop : Continuous fun r => (2 * a + B / 2 ^ n) * exp (2 * C * r)).intervalIntegrable _ _) fun r hr => ?_
        exact ih r ⟨hr.1, hr.2.trans ht.2⟩
      refine (h t ht).trans ?_
      have bn : 0 ≤ B / 2 ^ n := by positivity
      calc _ ≤ a + C * ((2 * a + B / 2 ^ n) * ((exp (2 * C * t) - 1) / (2 * C))) := by gcongr
        _ = (a + B / 2 ^ (n + 1)) * exp (2 * C * t) - B / 2 ^ (n + 1) := by rw [pow_succ]; field_simp; ring
        _ ≤ _ := by
          have := exp_pos (2 * C * t)
          have : 0 ≤ B / 2 ^ (n + 1) := by positivity
          nlinarith
  intro t ht
  have l : Filter.Tendsto (fun n : ℕ => (2 * a + B / 2 ^ n) * exp (2 * C * t)) Filter.atTop (nhds ((2 * a + 0) * exp (2 * C * t))) := by
    refine (Filter.Tendsto.const_add _ ?_).mul_const _
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul B
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  have := ge_of_tendsto' l fun n => key n t ht
  rw [add_zero] at this
  refine this.trans ?_
  gcongr; exact ht.2

end RTS.StepTime
