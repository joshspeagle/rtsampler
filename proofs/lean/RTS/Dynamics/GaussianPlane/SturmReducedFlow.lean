import RTS.Basics.Analysis.OdeInitialValue
import RTS.Dynamics.GaussianPlane.SturmBound

/-!
# The reduced Gaussian flow and the Sturm bound for its actual derivative (paper: `prop:sturm`, `eq:Rq`)

The planar equation `R' = 2 q`, `q' = 1 - c (R - q²)` has a unique global solution from every `(R₀, q₀)` with
`q₀² ≤ R₀` (`exists_flow`, `flow_unique`). At such a point the solutions for nearby `q` exist up to any time `T`, the
end value `R_T` is differentiable in `q₀`, and its derivative has the Sturm lower bound (`sturm_flow`). The same bound
holds for difference quotients (`sturm_secant`).
-/

open Real Set Filter Topology

namespace RTS.SturmFlow

/-- The planar field of `eq:Rq`. -/
def field (c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (2 * z.2, 1 - c * (z.1 - z.2 ^ 2))

/-- The derivative of `field`. -/
noncomputable def field' (c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).comp ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) + (ContinuousLinearMap.inr ℝ ℝ ℝ).comp
    ((-c) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * c * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem field'_apply (c : ℝ) (z w : ℝ × ℝ) : field' c z w = (2 * w.2, -c * w.1 + 2 * c * z.2 * w.2) := by
  ext <;> simp [field']

theorem field_contDiff (c : ℝ) : ContDiff ℝ 1 (field c) := by unfold field; fun_prop

theorem field'_cont (c : ℝ) : Continuous (field' c) := by unfold field'; fun_prop

theorem field_deriv (c : ℝ) (z : ℝ × ℝ) : HasFDerivAt (field c) (field' c z) z := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have h4 : HasFDerivAt (fun z : ℝ × ℝ => z.2 ^ 2) ((2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    simpa using h2.pow 2
  have h3 := (h2.const_mul 2).prodMk (((h1.fun_sub h4).const_mul c).const_sub 1)
  refine h3.congr_fderiv ?_
  ext <;> simp [field'] <;> ring

variable {c : ℝ}

theorem lipschitz (c ρ : ℝ) : ∃ K, LipschitzOnWith K (field c) (Metric.closedBall 0 ρ) :=
  (field_contDiff c).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 ρ) (isCompact_closedBall 0 ρ)

/-- Two solutions on `[0, T]` with the same start agree. -/
theorem unique_on {T : ℝ} {y z : ℝ → ℝ × ℝ} (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (field c (y t)) (Icc 0 T) t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (field c (z t)) (Icc 0 T) t) (h : y 0 = z 0) : EqOn y z (Icc 0 T) := by
  have cy : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht).continuousWithinAt
  have cz : ContinuousOn z (Icc 0 T) := fun t ht => (hz t ht).continuousWithinAt
  obtain ⟨r1, b1⟩ := isCompact_Icc.exists_bound_of_continuousOn cy
  obtain ⟨r2, b2⟩ := isCompact_Icc.exists_bound_of_continuousOn cz
  obtain ⟨K, hK⟩ := lipschitz c (max r1 r2)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => field c) (s := fun _ => Metric.closedBall 0 (max r1 r2))
    (fun _ _ => hK) cy (fun t ht => FlowDiff.right_deriv (hy t ⟨ht.1, ht.2.le⟩) ht)
    (fun t ht => by simpa using (b1 t ⟨ht.1, ht.2.le⟩).trans (le_max_left r1 r2)) cz
    (fun t ht => FlowDiff.right_deriv (hz t ⟨ht.1, ht.2.le⟩) ht)
    (fun t ht => by simpa using (b2 t ⟨ht.1, ht.2.le⟩).trans (le_max_right r1 r2)) h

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

/-- **The Sturm bound for the flow** (`prop:sturm`). For `q₀² ≤ R₀` and `0 < T < π/√(3c)`, let `Z q` solve `eq:Rq` on
`[0, T]` from `(R₀, q)` for all `q` near `q₀`. Then `q ↦ R_T` is differentiable at `q₀`, with a derivative of at least
`2/√(3c) · sin (√(3c) T) · e^{c (R_T - R₀)/2} > 0`. -/
theorem sturm_general (hc : 0 < c) {R₀ q₀ T : ℝ} (h : q₀ ^ 2 ≤ R₀) (hT : T ∈ Ioo 0 (π / √(3 * c))) {Z : ℝ → ℝ → ℝ × ℝ}
    (hZ : ∀ᶠ q in 𝓝 q₀, Z q 0 = (R₀, q) ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt (Z q) (field c (Z q t)) (Icc 0 T) t) :
    ∃ y, HasDerivAt (fun q => (Z q T).1) y q₀ ∧
      2 / √(3 * c) * sin (√(3 * c) * T) * exp (c * ((Z q₀ T).1 - R₀) / 2) ≤ y ∧
      0 < 2 / √(3 * c) * sin (√(3 * c) * T) * exp (c * ((Z q₀ T).1 - R₀) / 2) := by
  obtain ⟨z, z0, hz⟩ := exists_flow c h
  have cz : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  have T0 : 0 ≤ T := hT.1.le
  have hz' : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (field c (z t)) (Icc 0 T) t := fun t _ => (hz t).hasDerivWithinAt
  obtain ⟨δ, δ0, ρ, near⟩ := FlowDiff.exists_near (field_contDiff c) T0 hz'
  have hN : ∀ᶠ q in 𝓝 q₀, |q - q₀| < δ ∧ Z q 0 = (R₀, q) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (Z q) (field c (Z q t)) (Icc 0 T) t := by
    refine Filter.Eventually.and ?_ hZ
    filter_upwards [Metric.ball_mem_nhds q₀ δ0] with q hq
    simpa [Real.dist_eq] using hq
  set N := {q | |q - q₀| < δ ∧ Z q 0 = (R₀, q) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (Z q) (field c (Z q t)) (Icc 0 T) t}
  have N0 : q₀ ∈ N := mem_of_mem_nhds hN
  have e0 : EqOn (Z q₀) z (Icc 0 T) := unique_on N0.2.2 hz' (by rw [N0.2.1, z0])
  have bd : ∀ q ∈ N, ∀ t ∈ Icc 0 T, ‖Z q t‖ ≤ ρ := fun q hq t ht => by
    obtain ⟨y, y0, hy, hb⟩ := near (R₀, q) (by rw [z0]; simpa [Prod.norm_def] using hq.1)
    rw [unique_on hq.2.2 hy (by rw [hq.2.1, y0]) ht]
    exact hb t ht
  obtain ⟨w, w0, hw⟩ := FlowDiff.linear_exists ((field'_cont c).comp cz) ((0, 1) : ℝ × ℝ)
  have main := FlowDiff.hasDerivWithinAt_initial (field_deriv c) (field'_cont c) N0 bd (fun q hq => hq.2.2) (v := (0, 1))
    (by
      have : HasDerivAt (fun q : ℝ => (R₀, q)) ((0, 1) : ℝ × ℝ) q₀ := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      exact this.hasDerivWithinAt.congr (fun q hq => hq.2.1) N0.2.1) w0
    (fun t ht => by rw [e0 ht]; exact (hw t).hasDerivWithinAt) (t := T) ⟨T0, le_rfl⟩
  have d := (hasFDerivAt_fst (𝕜 := ℝ) (p := Z q₀ T)).comp_hasDerivAt q₀ (main.hasDerivAt hN)
  have sb := sturm_bound hc (R := fun t => (z t).1) (q := fun t => (z t).2) (y := fun t => (w t).1) (p := fun t => (w t).2)
    (fun t => (sq_nonneg _).trans (flow_bound hz (by simpa [z0] using h) t).1) (fst_deriv hz) (snd_deriv hz)
    (fun t => ((hasFDerivAt_fst (𝕜 := ℝ) (p := w t)).comp_hasDerivAt t (hw t)).congr_deriv (by
      change (field' c (z t) (w t)).1 = _; rw [field'_apply]))
    (fun t => ((hasFDerivAt_snd (𝕜 := ℝ) (p := w t)).comp_hasDerivAt t (hw t)).congr_deriv (by
      change (field' c (z t) (w t)).2 = _; rw [field'_apply])) (by simp [w0]) (by simp [w0]) hT
  have eT := e0 ⟨T0, le_rfl⟩
  refine ⟨(w T).1, d, ?_, ?_⟩
  · rw [eT]; simpa [z0] using sb.1
  · exact mul_pos (v_pos (by positivity) hT) (exp_pos _)

/-- `S₁ = π √((D-1)/3)` is the first zero of `sin (√(3c) t)` for `c = 1/(D-1)`. -/
theorem S1_eq {n : ℝ} (hn : 0 < n) : π / √(3 * (1 / n)) = π * √(n / 3) := by
  rw [show 3 * (1 / n) = (n / 3)⁻¹ by field_simp, Real.sqrt_inv, div_inv_eq_mul]

/-- **`prop:sturm`**, in dimension `D ≥ 2` with `c = 1/(D-1)` and `S₁ = π √((D-1)/3)`. For `q₀² ≤ R₀` and `0 < T < S₁`,
solutions of `eq:Rq` on `[0, T]` from `(R₀, q)` exist for all `q` near `q₀`, and for each such family of solutions the end
value `R_T` is differentiable in `q` at `q₀`, with a derivative that has the stated positive lower bound. -/
theorem sturm_flow {D : ℕ} (hD : 2 ≤ D) {R₀ q₀ T : ℝ} (h : q₀ ^ 2 ≤ R₀)
    (hT : T ∈ Ioo 0 (π * √(((D : ℝ) - 1) / 3))) {c : ℝ} (hc : c = 1 / ((D : ℝ) - 1)) :
    (∃ Z : ℝ → ℝ → ℝ × ℝ, ∀ᶠ q in 𝓝 q₀, Z q 0 = (R₀, q) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (Z q) (field c (Z q t)) (Icc 0 T) t) ∧
    ∀ Z : ℝ → ℝ → ℝ × ℝ, (∀ᶠ q in 𝓝 q₀, Z q 0 = (R₀, q) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (Z q) (field c (Z q t)) (Icc 0 T) t) →
      ∃ y, HasDerivAt (fun q => (Z q T).1) y q₀ ∧
        2 / √(3 * c) * sin (√(3 * c) * T) * exp (c * ((Z q₀ T).1 - R₀) / 2) ≤ y ∧
        0 < 2 / √(3 * c) * sin (√(3 * c) * T) * exp (c * ((Z q₀ T).1 - R₀) / 2) := by
  have n0 : (0 : ℝ) < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have c0 : 0 < c := by rw [hc]; positivity
  constructor
  · obtain ⟨z, z0, hz⟩ := exists_flow c h
    obtain ⟨δ, δ0, ρ, near⟩ := FlowDiff.exists_near (field_contDiff c) hT.1.le
      (fun t _ => (hz t).hasDerivWithinAt (s := Icc 0 T))
    have : ∀ q : ℝ, ∃ y : ℝ → ℝ × ℝ, |q - q₀| < δ → y 0 = (R₀, q) ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt y (field c (y t)) (Icc 0 T) t := fun q => by
      by_cases hq : |q - q₀| < δ
      · obtain ⟨y, y0, hy, -⟩ := near (R₀, q) (by rw [z0]; simpa [Prod.norm_def] using hq)
        exact ⟨y, fun _ => ⟨y0, hy⟩⟩
      · exact ⟨0, fun h => absurd h hq⟩
    choose Z hZ using this
    refine ⟨Z, ?_⟩
    filter_upwards [Metric.ball_mem_nhds q₀ δ0] with q hq
    exact hZ q (by simpa [Real.dist_eq] using hq)
  · intro Z hZ
    refine sturm_general c0 h ?_ hZ
    rwa [hc, S1_eq n0]

/-- The Sturm bound for two solutions from the same `R₀`: with `q₀ < q₁`, the end values of `R` differ by at least
`(q₁ - q₀) · 2/√(3c) · sin (√(3c) t) · e^{c ((R¹ + R⁰)/2 - R₀)/2}`. -/
theorem sturm_secant (hc : 0 < c) {z₀ z₁ : ℝ → ℝ × ℝ} (h0 : ∀ t, HasDerivAt z₀ (field c (z₀ t)) t)
    (h1 : ∀ t, HasDerivAt z₁ (field c (z₁ t)) t) (hR : (z₁ 0).1 = (z₀ 0).1) (i0 : (z₀ 0).2 ^ 2 ≤ (z₀ 0).1)
    (i1 : (z₁ 0).2 ^ 2 ≤ (z₁ 0).1) (hq : (z₀ 0).2 < (z₁ 0).2) {t : ℝ} (ht : t ∈ Ioo 0 (π / √(3 * c))) :
    ((z₁ 0).2 - (z₀ 0).2) * (2 / √(3 * c) * sin (√(3 * c) * t)) *
      exp (c * (((z₁ t).1 + (z₀ t).1) / 2 - (z₀ 0).1) / 2) ≤ (z₁ t).1 - (z₀ t).1 := by
  set d := (z₁ 0).2 - (z₀ 0).2
  have d0 : 0 < d := sub_pos.mpr hq
  have hk : 0 < √(3 * c) := by positivity
  have hk2 : √(3 * c) ^ 2 = 3 * c := sq_sqrt (by positivity)
  let Λ : ℝ → ℝ := fun t => c * (((z₁ t).1 + (z₀ t).1) / 2 - (z₀ 0).1) / 2
  have hΛ : ∀ t, HasDerivAt Λ (c * ((z₁ t).2 + (z₀ t).2) / 2) t := fun t => by
    refine ((((((fst_deriv h1 t).fun_add (fst_deriv h0 t)).div_const 2).sub_const _).const_mul c).div_const 2).congr_deriv ?_
    ring
  have hE : ∀ t, HasDerivAt (fun t => exp (-Λ t)) (exp (-Λ t) * (-(c * ((z₁ t).2 + (z₀ t).2) / 2))) t :=
    fun t => (hΛ t).fun_neg.exp
  have hy : ∀ t, HasDerivAt (fun t => ((z₁ t).1 - (z₀ t).1) / d) (2 * (((z₁ t).2 - (z₀ t).2) / d)) t := fun t => by
    refine (((fst_deriv h1 t).fun_sub (fst_deriv h0 t)).div_const d).congr_deriv ?_
    ring
  have hp : ∀ t, HasDerivAt (fun t => ((z₁ t).2 - (z₀ t).2) / d)
      (-c * (((z₁ t).1 - (z₀ t).1) / d) + c * ((z₁ t).2 + (z₀ t).2) * (((z₁ t).2 - (z₀ t).2) / d)) t := fun t => by
    refine (((snd_deriv h1 t).fun_sub (snd_deriv h0 t)).div_const d).congr_deriv ?_
    ring
  have hz : ∀ t, HasDerivAt (fun t => ((z₁ t).1 - (z₀ t).1) / d * exp (-Λ t))
      ((2 * (((z₁ t).2 - (z₀ t).2) / d) - c * ((z₁ t).2 + (z₀ t).2) / 2 * (((z₁ t).1 - (z₀ t).1) / d)) * exp (-Λ t)) t :=
    fun t => by
      refine ((hy t).fun_mul (hE t)).congr_deriv ?_
      ring
  have hz' : ∀ t, HasDerivAt (fun t =>
      (2 * (((z₁ t).2 - (z₀ t).2) / d) - c * ((z₁ t).2 + (z₀ t).2) / 2 * (((z₁ t).1 - (z₀ t).1) / d)) * exp (-Λ t))
      (-(√(3 * c) ^ 2 - c ^ 2 * (((z₁ t).1 + (z₀ t).1) / 2 - ((z₁ t).2 - (z₀ t).2) ^ 2 / 4)) *
        (((z₁ t).1 - (z₀ t).1) / d * exp (-Λ t))) t := fun t => by
    refine ((((hp t).const_mul 2).fun_sub (((((snd_deriv h1 t).fun_add (snd_deriv h0 t)).const_mul c).div_const 2).fun_mul
      (hy t))).fun_mul (hE t)).congr_deriv ?_
    rw [hk2]; ring
  have comp := sturm_comparison hk (f := fun t => c ^ 2 * (((z₁ t).1 + (z₀ t).1) / 2 - ((z₁ t).2 - (z₀ t).2) ^ 2 / 4))
    (fun t => mul_nonneg (sq_nonneg _) (by
      nlinarith [(flow_bound h0 i0 t).1, (flow_bound h1 i1 t).1, sq_nonneg ((z₁ t).2 + (z₀ t).2)])) hz hz'
    (by simp [hR]) (by
      have : Λ 0 = 0 := by simp [Λ, hR]
      have hd : d / d = 1 := div_self d0.ne'
      simp only [hR, sub_self, zero_div, mul_zero, sub_zero, this, neg_zero, exp_zero, mul_one]
      change 2 * (d / d) = 2
      rw [hd, mul_one]) ht
  have e : exp (-Λ t) * exp (Λ t) = 1 := by rw [← exp_add]; simp
  calc d * (2 / √(3 * c) * sin (√(3 * c) * t)) * exp (Λ t)
      ≤ d * (((z₁ t).1 - (z₀ t).1) / d * exp (-Λ t)) * exp (Λ t) := by gcongr
    _ = d * (((z₁ t).1 - (z₀ t).1) / d) * (exp (-Λ t) * exp (Λ t)) := by ring
    _ = _ := by rw [e, mul_one, mul_div_cancel₀ _ d0.ne']

end RTS.SturmFlow
