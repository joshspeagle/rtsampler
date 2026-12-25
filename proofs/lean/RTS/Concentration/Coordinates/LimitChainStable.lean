import RTS.Concentration.Coordinates.LimitChainLinear

/-!
# Stability of the limit linear chain (paper: `ass:C`, `e:limitchain`)

At every fixed point `(R, 0)` of the limit map with `R > 0` the step matrix of `e:limitchain` has spectral radius below one.
No condition on the step size is needed. Its powers tend to zero, so the chain forgets its start, and it has a stationary normal
law for every scale of the coordinate noise.
-/

open Filter Topology Matrix Real

set_option linter.unusedSectionVars false

namespace RTS.CoordStable

open LyapunovStep NoisyStep LimitLinear

variable {h σ T R : ℝ}

theorem bv_pos (h0 : 0 < h) (hR : 0 < R) (hσ : 0 < σ) : 0 < bv h σ R := by
  have d0 := del_pos (σ := σ) h0 hR
  have z0 := Zv_pos h0 hR hσ
  have d1 : h * (h / 2) < del h σ R := by
    rw [del]
    refine mul_lt_mul_of_pos_left ?_ h0
    rw [Real.lt_sqrt (by positivity)]
    nlinarith [sq_nonneg σ]
  have s0 : cosh (del h σ R) - 1 < sinh (del h σ R) := by
    have := Real.cosh_sub_sinh (del h σ R)
    have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr d0)
    linarith
  have c0 : 0 ≤ cosh (del h σ R) - 1 := by linarith [Real.one_le_cosh (del h σ R)]
  have q : h * (h / 2) / del h σ R < 1 := (div_lt_one d0).mpr d1
  have q0 : 0 < h * (h / 2) / del h σ R := by positivity
  unfold bv
  refine mul_pos (by positivity) ?_
  have := mul_le_of_le_one_left c0 q.le
  linarith

theorem lv_pos (h0 : 0 < h) (hR : 0 < R) (hσ : 0 < σ) : 0 < lv h σ R := by
  have := Zv_pos h0 hR hσ
  unfold lv; positivity

theorem rf_pos (hT : 0 ≤ T) : 0 < rf T := by unfold rf; positivity

theorem rf_sq (hT : 0 ≤ T) : rf T ^ 2 = 1 / (1 + T) := by rw [rf, div_pow, one_pow, Real.sq_sqrt (by linarith)]

theorem rf_le (hT : 0 ≤ T) : rf T ≤ 1 := by
  rw [rf, div_le_one (by positivity)]
  exact Real.one_le_sqrt.mpr (by linarith)

theorem one_sub_rf (hT : 0 ≤ T) : √(1 - rf T ^ 2) = rf T * √T := by
  have p : 0 < 1 + T := by linarith
  rw [rf_sq hT, show 1 - 1 / (1 + T) = T / (1 + T) by field_simp; ring, Real.sqrt_div hT, rf]; ring

/-- The mean of `x v'` at the fixed point. -/
theorem mean_fix (h0 : 0 < h) (hR : 0 < R) (hσ : 0 < σ) (hT : 0 ≤ T) (hF : Fl h σ T (R, 0) = (R, 0)) :
    lv h σ R * (h / 2) - bv h σ R * (R + h ^ 2 / 4) = -(h / 2) := by
  rw [mean_yv h0 hR hσ]
  have := congrArg Prod.snd hF
  simp only [Fl, F2] at this
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (rf_pos hT).ne'
  · linarith

/-- The two bounds behind stability. -/
theorem bounds (h0 : 0 < h) (hR : 0 < R) (hσ : 0 < σ) (hT : 0 ≤ T) (hF : Fl h σ T (R, 0) = (R, 0)) :
    lv h σ R < 1 ∧ bv h σ R * (h / 2) < 1 + lv h σ R := by
  have e1 := mean_fix h0 hR hσ hT hF
  have e2 := speed h0 hR hσ
  have b0 := bv_pos h0 hR hσ
  obtain ⟨m, hm⟩ : ∃ m, m = lv h σ R - bv h σ R * (h / 2) := ⟨_, rfl⟩
  have e3 : bv h σ R * R = h / 2 * (1 + m) := by rw [hm]; linear_combination -e1
  have m1 : 0 < 1 + m := by
    have : 0 < h / 2 * (1 + m) := by rw [← e3]; positivity
    exact (mul_pos_iff_of_pos_left (by positivity)).mp this
  have e4 : m ^ 2 + bv h σ R * (bv h σ R * R) + bv h σ R ^ 2 * σ ^ 2 = 1 := by rw [hm]; linear_combination e2
  have s0 : 0 < bv h σ R ^ 2 * σ ^ 2 := by positivity
  rw [e3] at e4
  have k : (1 + m) * (bv h σ R * (h / 2)) < (1 + m) * (1 - m) := by nlinarith
  have k' := lt_of_mul_lt_mul_left k m1.le
  constructor <;> linarith

theorem det_M : (M h σ T R).det = rf T * lv h σ R := by rw [Matrix.det_fin_two, M]; simp; ring

theorem trace_M : (M h σ T R).trace = 1 - h / 2 * bv h σ R + rf T * (lv h σ R - bv h σ R * (h / 2)) := by
  rw [Matrix.trace_fin_two, M]; simp

/-- **The limit linear chain is stable** at every fixed point `(R, 0)` with `R > 0`. -/
theorem stable (h0 : 0 < h) (hR : 0 < R) (hσ : 0 < σ) (hT : 0 ≤ T) (hF : Fl h σ T (R, 0) = (R, 0)) :
    ∀ z ∈ spectrum ℂ ((M h σ T R).map ((↑) : ℝ → ℂ)), ‖z‖ < 1 := by
  intro z hz
  obtain ⟨l1, b1⟩ := bounds h0 hR hσ hT hF
  have l0 := lv_pos h0 hR hσ
  have b0 := bv_pos h0 hR hσ
  have r0 := rf_pos hT
  have r1 := rf_le hT
  rw [LinearLaw.spectrum_two] at hz
  refine LinChainLimit.jury (abs_lt.mpr ⟨?_, ?_⟩) ?_ hz
  · rw [det_M, trace_M]
    have a1 := mul_lt_mul_of_pos_left b1 (by linarith : 0 < 1 + rf T)
    have a2 := mul_nonneg (sub_nonneg.mpr l1.le) (sub_nonneg.mpr r1)
    nlinarith
  · rw [det_M, trace_M]
    have : 0 < bv h σ R * (h / 2) * (1 + rf T) := by positivity
    linarith
  · rw [det_M]
    calc rf T * lv h σ R ≤ 1 * lv h σ R := mul_le_mul_of_nonneg_right r1 l0.le
      _ < 1 := by linarith

/-! ### Forgetting -/

/-- The sum of the absolute values of the entries of a power. -/
noncomputable def rate (A : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ) : ℝ := ∑ i, ∑ j, |(A ^ m) i j|

theorem rate_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ) : 0 ≤ rate A m := by unfold rate; positivity

theorem mulVec_le (A : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ) (z : Fin 2 → ℝ) : ‖(A ^ m) *ᵥ z‖ ≤ rate A m * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (rate_nonneg A m) (norm_nonneg z))).mpr fun i => ?_
  have a : ‖((A ^ m) *ᵥ z) i‖ ≤ ∑ j, |(A ^ m) i j| * ‖z‖ := by
    rw [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (abs_nonneg _)
  refine a.trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)
  exact Finset.single_le_sum (f := fun i => ∑ j, |(A ^ m) i j|) (fun i _ => by positivity) (Finset.mem_univ i)

theorem rate_tendsto {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ z ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), ‖z‖ < 1) :
    Tendsto (rate A) atTop (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) => (LinChainLimit.pow_entry hA i j).abs
  simp only [abs_zero, Finset.sum_const_zero] at h
  exact h

/-- An adapted norm: `V (A z) ≤ r V z` with `r < 1`, and `V` is comparable with the norm. -/
theorem adapted {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ z ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), ‖z‖ < 1) :
    ∃ (V : (Fin 2 → ℝ) → ℝ) (r C : ℝ), 0 ≤ r ∧ r < 1 ∧ 0 < C ∧ Continuous V ∧ (∀ z, ‖z‖ ≤ V z) ∧ (∀ z, V z ≤ C * ‖z‖) ∧
      (∀ z w, V (z + w) ≤ V z + V w) ∧ ∀ z, V (A *ᵥ z) ≤ r * V z := by
  obtain ⟨n, hn, n1⟩ := (((tendsto_order.mp (rate_tendsto hA)).2 (1 / 2) (by norm_num)).and (eventually_ge_atTop 1)).exists
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- `r ^ (m + 1) = 1 / 2`
  obtain ⟨r, r0, r1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r ^ (m + 1) = 1 / 2 := by
    refine ⟨(1 / 2 : ℝ) ^ (1 / ((m + 1 : ℕ) : ℝ)), by positivity, ?_, ?_⟩
    · exact Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel (by positivity), Real.rpow_one]
  let V : (Fin 2 → ℝ) → ℝ := fun z => (∑ k ∈ Finset.range (m + 1), r ^ (m - k) * ‖(A ^ k) *ᵥ z‖) / r ^ m
  have p0 : 0 < r ^ m := by positivity
  have t0 : ∀ z k, 0 ≤ r ^ (m - k) * ‖(A ^ k) *ᵥ z‖ := fun z k => by positivity
  refine ⟨V, r, (∑ k ∈ Finset.range (m + 1), r ^ (m - k) * rate A k) / r ^ m + 1, r0.le, r1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 ≤ ∑ k ∈ Finset.range (m + 1), r ^ (m - k) * rate A k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (rate_nonneg A k)
    positivity
  · refine Continuous.div_const (continuous_finsetSum _ fun k _ => continuous_const.mul ?_) _
    exact continuous_norm.comp (Continuous.matrix_mulVec (A := fun _ : Fin 2 → ℝ => A ^ k) continuous_const continuous_id)
  · intro z
    rw [le_div_iff₀ p0]
    have := Finset.single_le_sum (f := fun k => r ^ (m - k) * ‖(A ^ k) *ᵥ z‖) (fun k _ => t0 z k)
      (Finset.mem_range.mpr m.succ_pos)
    simp only [Nat.sub_zero, pow_zero, Matrix.one_mulVec] at this
    linarith
  · intro z
    have : V z ≤ (∑ k ∈ Finset.range (m + 1), r ^ (m - k) * rate A k) / r ^ m * ‖z‖ := by
      rw [div_mul_eq_mul_div, Finset.sum_mul]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => ?_) p0.le
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mulVec_le A k z) (by positivity)
    have := norm_nonneg z
    linarith
  · intro z w
    change (_ : ℝ) / _ ≤ _ / _ + _ / _
    rw [← add_div, ← Finset.sum_add_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => ?_) p0.le
    rw [← mul_add, Matrix.mulVec_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  · intro z
    change (_ : ℝ) / _ ≤ r * (_ / _)
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ p0.le
    have e1 : ∀ k, (A ^ k) *ᵥ (A *ᵥ z) = (A ^ (k + 1)) *ᵥ z := fun k => by rw [Matrix.mulVec_mulVec, ← pow_succ]
    simp only [e1]
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun k => r ^ (m - k) * ‖(A ^ k) *ᵥ z‖), mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun k hk => le_of_eq ?_) ?_
    · rw [Finset.mem_range] at hk
      rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ]; ring
    · have := (mulVec_le A (m + 1) z).trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg z))
      rw [Nat.sub_self, pow_zero, one_mul, pow_zero, Matrix.one_mulVec, Nat.sub_zero, ← mul_assoc, ← pow_succ', hr]
      exact this

end RTS.CoordStable
