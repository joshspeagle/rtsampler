import RTS.Basics.Analysis.OdeInitialValue

/-!
# The reduced Gaussian flow (paper: `eq:Rq`)

The planar equation `R' = 2 q`, `q' = 1 - c (R - q²)` has a unique global solution from every `(R₀, q₀)` with
`q₀² ≤ R₀` (`exists_flow`, `flow_unique`).
-/

open Real Set Filter Topology

namespace RTS.SturmFlow

/-- The planar field of `eq:Rq`. -/
def field (c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (2 * z.2, 1 - c * (z.1 - z.2 ^ 2))

theorem field_contDiff (c : ℝ) : ContDiff ℝ 1 (field c) := by unfold field; fun_prop

variable {c : ℝ}

theorem lipschitz (c ρ : ℝ) : ∃ K, LipschitzOnWith K (field c) (Metric.closedBall 0 ρ) :=
  (field_contDiff c).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 ρ) (isCompact_closedBall 0 ρ)

/-- Along the field, possibly slowed by a factor in `[0, 1]`, `q² ≤ R` is kept and `R + 1` grows at most like `e^{|t|}`. -/
theorem slowed_bound {T : ℝ} (hT : 0 ≤ T) {κ : ℝ → ℝ} (hκ : ∀ t, 0 ≤ κ t ∧ κ t ≤ 1) {R q : ℝ → ℝ}
    (hR : ∀ t ∈ Icc (-T) T, HasDerivWithinAt R (κ t * (2 * q t)) (Icc (-T) T) t)
    (hq : ∀ t ∈ Icc (-T) T, HasDerivWithinAt q (κ t * (1 - c * (R t - q t ^ 2))) (Icc (-T) T) t) (h0 : q 0 ^ 2 ≤ R 0) :
    ∀ t ∈ Icc (-T) T, q t ^ 2 ≤ R t ∧ R t + 1 ≤ (R 0 + 1) * exp T := by
  have m0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT⟩
  have inv : ∀ t ∈ Icc (-T) T, (R t - q t ^ 2) * exp (-(c * R t)) = (R (-T) - q (-T) ^ 2) * exp (-(c * R (-T))) := by
    have hd : ∀ t ∈ Icc (-T) T, HasDerivWithinAt (fun t => (R t - q t ^ 2) * exp (-(c * R t))) 0 (Icc (-T) T) t :=
      fun t ht => by
        refine (((hR t ht).fun_sub ((hq t ht).fun_pow 2)).fun_mul ((hR t ht).const_mul c).fun_neg.exp).congr_deriv ?_
        norm_num; ring
    exact constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousWithinAt)
      fun t ht => FlowDiff.right_deriv (hd t ⟨ht.1, ht.2.le⟩) ht
  have pos : ∀ t ∈ Icc (-T) T, q t ^ 2 ≤ R t := fun t ht => by
    have h : (R t - q t ^ 2) * exp (-(c * R t)) = (R 0 - q 0 ^ 2) * exp (-(c * R 0)) := (inv t ht).trans (inv 0 m0).symm
    have h2 : 0 ≤ (R t - q t ^ 2) * exp (-(c * R t)) := h ▸ mul_nonneg (by linarith) (exp_pos _).le
    linarith [nonneg_of_mul_nonneg_left h2 (exp_pos _)]
  have speed : ∀ t ∈ Icc (-T) T, |κ t * (2 * q t)| ≤ R t + 1 := fun t ht => by
    rw [abs_mul, abs_of_nonneg (hκ t).1, abs_mul, abs_two]
    have a1 : 2 * |q t| ≤ R t + 1 := by nlinarith [pos t ht, sq_abs (q t), sq_nonneg (|q t| - 1)]
    nlinarith [(hκ t).2, (hκ t).1, abs_nonneg (q t)]
  have cR : ContinuousOn R (Icc (-T) T) := fun t ht => (hR t ht).continuousWithinAt
  have int : ∀ t ∈ interior (Icc (-T) T), HasDerivAt R (κ t * (2 * q t)) t := fun t ht => by
    rw [interior_Icc] at ht
    exact (hR t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have dn : AntitoneOn (fun t => (R t + 1) * exp (-t)) (Icc (-T) T) := by
    have hd : ∀ t ∈ interior (Icc (-T) T), HasDerivAt (fun t => (R t + 1) * exp (-t))
        ((κ t * (2 * q t) - (R t + 1)) * exp (-t)) t := fun t ht => by
      refine (((int t ht).add_const 1).fun_mul (hasDerivAt_id t).fun_neg.exp).congr_deriv ?_
      simp only [id]; ring
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by fun_prop)
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hd t ht).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.mp (speed t (interior_subset ht))).2]) (exp_pos _).le
  have up : MonotoneOn (fun t => (R t + 1) * exp t) (Icc (-T) T) := by
    have hd : ∀ t ∈ interior (Icc (-T) T), HasDerivAt (fun t => (R t + 1) * exp t)
        ((κ t * (2 * q t) + (R t + 1)) * exp t) t := fun t ht => by
      refine (((int t ht).add_const 1).fun_mul (Real.hasDerivAt_exp t)).congr_deriv ?_
      ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop)
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hd t ht).deriv]
    exact mul_nonneg (by linarith [(abs_le.mp (speed t (interior_subset ht))).1]) (exp_pos _).le
  intro t ht
  have R0 : 0 ≤ R 0 := (sq_nonneg _).trans h0
  have Rt : 0 ≤ R t := (sq_nonneg _).trans (pos t ht)
  refine ⟨pos t ht, ?_⟩
  rcases le_total 0 t with h | h
  · have h1 := dn m0 ht h
    simp only [neg_zero, exp_zero, mul_one] at h1
    have h2 : (R t + 1) * exp (-t) * exp t ≤ (R 0 + 1) * exp t := by gcongr
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h2
    exact h2.trans (by gcongr; exact ht.2)
  · have h1 := up ht m0 h
    simp only [exp_zero, mul_one] at h1
    have h2 : (R t + 1) * exp t * exp (-t) ≤ (R 0 + 1) * exp (-t) := by gcongr
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at h2
    exact h2.trans (by gcongr; linarith [ht.1])

/-- **The reduced flow is global** on `q² ≤ R`. -/
theorem exists_flow (c : ℝ) {R₀ q₀ : ℝ} (h : q₀ ^ 2 ≤ R₀) :
    ∃ z : ℝ → ℝ × ℝ, z 0 = (R₀, q₀) ∧ ∀ t, HasDerivAt z (field c (z t)) t := by
  refine FlowDiff.glue (lipschitz c) fun T hT => ?_
  have R0 : 0 ≤ R₀ := (sq_nonneg _).trans h
  set B := (R₀ + 1) * exp T
  have B1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_exp hT.le)
  obtain ⟨χ, h1, h01, -, K, L, hK, hL⟩ := FlowDiff.cutoff (field_contDiff c) (r := B) (by linarith)
  obtain ⟨y, y0, hy⟩ := FlowDiff.exists_bounded hK hL (R₀, q₀) (t₀ := -T) (t₁ := T) (by linarith) hT.le
  have b := slowed_bound (c := c) hT.le (κ := fun t => χ (y t)) (fun t => h01 _) (R := fun t => (y t).1)
    (q := fun t => (y t).2)
    (fun t ht => (hasFDerivAt_fst (𝕜 := ℝ) (p := y t)).comp_hasDerivWithinAt t (hy t ht))
    (fun t ht => (hasFDerivAt_snd (𝕜 := ℝ) (p := y t)).comp_hasDerivWithinAt t (hy t ht))
    (by simpa [y0] using h)
  refine ⟨y, y0, fun t ht => ?_⟩
  have ht' := Ioo_subset_Icc_self ht
  have := (hy t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hn : ‖y t‖ ≤ B := by
    obtain ⟨b1, b2⟩ := b t ht'
    simp only [y0] at b2
    have a0 : 0 ≤ (y t).1 := (sq_nonneg _).trans b1
    have a1 : (y t).2 ^ 2 ≤ B := by linarith
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg a0]
    exact ⟨by linarith, abs_le_of_sq_le_sq (by nlinarith) (by linarith)⟩
  rwa [h1 _ hn, one_smul] at this

/-- Global solutions with the same start agree. -/
theorem flow_unique {y z : ℝ → ℝ × ℝ} (hy : ∀ t, HasDerivAt y (field c (y t)) t)
    (hz : ∀ t, HasDerivAt z (field c (z t)) t) (h : y 0 = z 0) : y = z := by
  funext t
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  have cz : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  obtain ⟨r1, b1⟩ := (isCompact_Icc (a := -(|t| + 1)) (b := |t| + 1)).exists_bound_of_continuousOn cy.continuousOn
  obtain ⟨r2, b2⟩ := (isCompact_Icc (a := -(|t| + 1)) (b := |t| + 1)).exists_bound_of_continuousOn cz.continuousOn
  obtain ⟨K, hK⟩ := lipschitz c (max r1 r2)
  refine ODE_solution_unique_of_mem_Ioo (v := fun _ => field c) (s := fun _ => Metric.closedBall 0 (max r1 r2)) (t₀ := 0)
    (a := -(|t| + 1)) (b := |t| + 1) (fun _ _ => hK) (by constructor <;> linarith [abs_nonneg t])
    (fun r hr => ⟨hy r, ?_⟩) (fun r hr => ⟨hz r, ?_⟩) h (by constructor <;> linarith [neg_abs_le t, le_abs_self t])
  · simpa using (b1 r (Ioo_subset_Icc_self hr)).trans (le_max_left r1 r2)
  · simpa using (b2 r (Ioo_subset_Icc_self hr)).trans (le_max_right r1 r2)

/-- Along a solution from `q₀² ≤ R₀`, `q² ≤ R` at all times and `R_t + 1 ≤ (R₀ + 1) e^{|t|}`. -/
theorem flow_bound {z : ℝ → ℝ × ℝ} (hz : ∀ t, HasDerivAt z (field c (z t)) t) (h : (z 0).2 ^ 2 ≤ (z 0).1) (t : ℝ) :
    (z t).2 ^ 2 ≤ (z t).1 ∧ (z t).1 + 1 ≤ ((z 0).1 + 1) * exp |t| :=
  slowed_bound (c := c) (T := |t|) (abs_nonneg t) (κ := fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
    (R := fun t => (z t).1) (q := fun t => (z t).2)
    (fun r _ => by
      rw [one_mul]; exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := z r)).comp_hasDerivAt r (hz r)).hasDerivWithinAt)
    (fun r _ => by
      rw [one_mul]; exact ((hasFDerivAt_snd (𝕜 := ℝ) (p := z r)).comp_hasDerivAt r (hz r)).hasDerivWithinAt)
    h t ⟨neg_abs_le t, le_abs_self t⟩

theorem fst_deriv {z : ℝ → ℝ × ℝ} (hz : ∀ t, HasDerivAt z (field c (z t)) t) (t : ℝ) :
    HasDerivAt (fun t => (z t).1) (2 * (z t).2) t := (hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t (hz t)

theorem snd_deriv {z : ℝ → ℝ × ℝ} (hz : ∀ t, HasDerivAt z (field c (z t)) t) (t : ℝ) :
    HasDerivAt (fun t => (z t).2) (1 - c * ((z t).1 - (z t).2 ^ 2)) t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t (hz t)

end RTS.SturmFlow
