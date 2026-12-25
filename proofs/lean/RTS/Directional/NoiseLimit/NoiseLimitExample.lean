import RTS.Directional.NoiseLimit.NoiseLimitCostPrinted

/-!
# An example for the noise theorem (paper: `thm:noise-limit`)

The target is `N(m, 1)` on the line and the step is `h = 1/2`. There are four equally likely batches. The score noise is `1` or
`-1`, and the covariance estimate is `0` or `1/2`, so it is unbiased with mean `Z = 1/4` and it is never exact. The conditions of
the theorem hold with `q = 1/2` and `ζ = 1/4`. `limit` is part (i) and `cost` is part (ii) for this chain.
-/

open Real Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.NfxEx

/-- The score noise of a batch. -/
noncomputable def no (b : Bool × Bool) : ℝ := if b.1 then 1 else -1

/-- The covariance estimate of a batch. -/
noncomputable def est (b : Bool × Bool) : ℝ →L[ℝ] ℝ := (if b.2 then (1 / 2 : ℝ) else 0) • ContinuousLinearMap.id ℝ ℝ

/-- The covariance of the kick noise. -/
noncomputable def cv : ℝ →L[ℝ] ℝ := (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ

theorem est_apply (b : Bool × Bool) (x : ℝ) : est b x = (if b.2 then (1 / 2 : ℝ) else 0) * x := rfl

theorem cv_apply (x : ℝ) : cv x = 1 / 4 * x := rfl

theorem in_eq (x y : ℝ) : ⟪x, y⟫ = x * y := by simp [mul_comm]

theorem p1 : ∑ _b : Bool × Bool, (1 / 4 : ℝ) = 1 := by simp

theorem pos (x : ℝ) (hx : x ≠ 0) : 0 < ⟪ContinuousLinearMap.id ℝ ℝ x, x⟫ := by
  change 0 < ⟪x, x⟫; rw [in_eq]; exact mul_self_pos.mpr hx

theorem unb (e : ℝ) : ∑ b, (1 / 4 : ℝ) • est b e = cv e := by
  simp only [est_apply, cv_apply, Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul, if_true, Bool.false_eq_true, if_false]
  ring

theorem sym (b : Bool × Bool) (x y : ℝ) : ⟪est b x, y⟫ = ⟪x, est b y⟫ := by
  rw [in_eq, in_eq, est_apply, est_apply]; ring

theorem mean : ∑ b, (1 / 4 : ℝ) • no b = 0 := by
  simp only [no, Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul, if_true, Bool.false_eq_true, if_false]
  norm_num

theorem cov (e : ℝ) : ⟪cv e, e⟫ = ∑ b, (1 / 4 : ℝ) * (1 / 2 * ⟪e, no b⟫) ^ 2 := by
  simp only [in_eq, cv_apply, no, Fintype.sum_prod_type, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  ring

theorem size (x : ℝ) : ⟪cv x, x⟫ + (1 / 2) ^ 2 * ⟪ContinuousLinearMap.id ℝ ℝ x, x⟫ ≤ 1 / 2 * ‖x‖ ^ 2 := by
  change ⟪cv x, x⟫ + (1 / 2) ^ 2 * ⟪x, x⟫ ≤ _
  rw [in_eq, in_eq, cv_apply, Real.norm_eq_abs, sq_abs]
  exact le_of_eq (by ring)

theorem spread (e : ℝ) : ∑ b, (1 / 4 : ℝ) * ‖est b e - cv e‖ ^ 2 ≤ 1 / 4 * ⟪cv e, e⟫ := by
  simp only [in_eq, est_apply, cv_apply, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type, Fintype.sum_bool, if_true,
    Bool.false_eq_true, if_false]
  exact le_of_eq (by ring)

/-- **Part (i) for the example**: the variance converges to one number between `7/8` and `14/13` times the true value, for every
refresh with `|c| < 1`. -/
theorem limit (m : ℝ) {c s : ℝ} (cs1 : c ^ 2 + s ^ 2 = 1) (s0 : 0 < s) :
    NfxForm.Range m (ContinuousLinearMap.id ℝ ℝ) (NoiseLimit.law (fun _ : Bool × Bool => 1 / 4)
      (fun b => ContinuousLinearMap.id ℝ ℝ - (1 / 2 : ℝ) • est b) (ContinuousLinearMap.id ℝ ℝ) no m (1 / 2) c s)
      (7 / 8) (14 / 13) := by
  have k := NfxForm.limit_matrix (p := fun _ : Bool × Bool => (1 / 4 : ℝ)) (H := ContinuousLinearMap.id ℝ ℝ) (n := no) (m := m)
    (h := 1 / 2) (Zb := est) (Z := cv) (ζ := 1 / 4) (q := 1 / 2) (fun _ => by norm_num) p1 (fun _ _ => rfl) pos (by norm_num)
    cs1 s0 unb sym mean cov (by norm_num) size (by norm_num) (by norm_num) spread
  have e1 : (1 : ℝ) - 1 / 2 / 4 = 7 / 8 := by norm_num
  have e2 : (1 - (1 / 4 : ℝ) / (4 - 1 / 2))⁻¹ = 14 / 13 := by norm_num
  rwa [e1, e2] at k

/-- **Part (ii) for the example**, from the start `(m, 0)`: `K` times the variance of the average of `K` midpoints is between
the noise bound `w²` and `14/13` times this bound, up to `C / √K`. -/
theorem cost (m w : ℝ) : ∃ C, ∀ K : ℕ, 0 < K →
    w ^ 2 - C / √K ≤ K * Var[fun x : (ℝ × ℝ) × ℝ => ⟪w, m + (1 / (K : ℝ)) • x.2⟫;
      NoiseCost.law (fun _ : Bool × Bool => 1 / 4) (fun b => ContinuousLinearMap.id ℝ ℝ - (1 / 2 : ℝ) • est b)
        (ContinuousLinearMap.id ℝ ℝ) no m (1 / 2) ((Measure.dirac (m, (0 : ℝ))).prod (Measure.dirac 0)) K] ∧
    K * Var[fun x : (ℝ × ℝ) × ℝ => ⟪w, m + (1 / (K : ℝ)) • x.2⟫;
      NoiseCost.law (fun _ : Bool × Bool => 1 / 4) (fun b => ContinuousLinearMap.id ℝ ℝ - (1 / 2 : ℝ) • est b)
        (ContinuousLinearMap.id ℝ ℝ) no m (1 / 2) ((Measure.dirac (m, (0 : ℝ))).prod (Measure.dirac 0)) K] ≤
      14 / 13 * w ^ 2 + C / √K := by
  obtain ⟨J, HJ, k⟩ := NfxCost.average (p := fun _ : Bool × Bool => (1 / 4 : ℝ)) (H := ContinuousLinearMap.id ℝ ℝ) (n := no)
    (m := m) (h := 1 / 2) (Zb := est) (Z := cv) (ζ := 1 / 4) (q := 1 / 2) (fun _ => by norm_num) p1 (fun _ _ => rfl) pos
    (by norm_num) unb sym mean cov (by norm_num) size (by norm_num) (by norm_num) spread
  have J1 : ∀ x, J x = x := HJ
  have z0 : ∀ z : ℝ × ℝ, NoiseLimit.lin m z (m, 0) = 0 := fun z => by simp [NoiseLimit.lin]
  obtain ⟨C, hC⟩ := k (Measure.dirac (m, 0)) NfxForm.fin2_point (fun z => by rw [integral_dirac, z0])
    (fun z => by rw [integral_dirac, z0, J1, in_eq]; nlinarith [mul_self_nonneg z.1, sq_nonneg ‖z.2‖]) w
  have e2 : (1 - (1 / 4 : ℝ) / (4 - 1 / 2))⁻¹ = 14 / 13 := by norm_num
  have e3 : ∑ b, (1 / 4 : ℝ) * ⟪J w, no b⟫ ^ 2 = w ^ 2 := by
    simp only [J1, in_eq, no, Fintype.sum_prod_type, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
    ring
  rw [e2, e3] at hC
  exact ⟨C, hC⟩

end RTS.NfxEx
