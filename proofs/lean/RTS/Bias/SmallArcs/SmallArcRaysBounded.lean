import RTS.Dynamics.GaussianPlane.ExponentialWeightsOnFlow

/-!
# Two Gaussian rays with the same initial direction, on a bounded region (paper: `res:clean-series`, resolvent bound)

For starts `x` and `x + δ` in a ball and the same `u`, the end points after an arc `S ≤ 1` differ by
`δ - (c S²/2) P_u δ + O(S³ |δ|)` (`second_order`). For `δ = h e` the distance of the end points is therefore at most
`h (1 - (c/2) S² (1 - (u·e)²) + O(S³))` (`contract_near`).
-/

open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace RTS.CleanSeriesLocal

open Sampler FlowMap RadialChain CleanSeriesPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The difference of the bending fields at two points, against its value at the start. -/
theorem field_diff {c : ℝ} (c0 : 0 ≤ c) {x x' u u' u0 : E} (δ : E) (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (h0 : ‖u0‖ = 1) :
    ‖tang (pull c x') u' - tang (pull c x) u + c • (δ - ⟪u0, δ⟫ • u0)‖ ≤
      c * (2 * ‖x' - x - δ‖ + 2 * ‖x'‖ * ‖u' - u‖ + 2 * ‖u - u0‖ * ‖δ‖) := by
  have e : tang (pull c x') u' - tang (pull c x) u + c • (δ - ⟪u0, δ⟫ • u0) =
      (-c) • ((x' - x - δ) - ⟪u', x'⟫ • (u' - u) - ⟪u' - u, x'⟫ • u - ⟪u, x' - x - δ⟫ • u - ⟪u - u0, δ⟫ • u -
        ⟪u0, δ⟫ • (u - u0)) := by
    simp only [tang, pull, inner_sub_left, inner_sub_right, real_inner_smul_right]
    module
  have i1 : |⟪u', x'⟫| ≤ ‖x'‖ := by simpa [hu'] using abs_real_inner_le_norm u' x'
  have i2 : |⟪u' - u, x'⟫| ≤ ‖u' - u‖ * ‖x'‖ := abs_real_inner_le_norm _ _
  have i3 : |⟪u, x' - x - δ⟫| ≤ ‖x' - x - δ‖ := by simpa [hu] using abs_real_inner_le_norm u (x' - x - δ)
  have i4 : |⟪u - u0, δ⟫| ≤ ‖u - u0‖ * ‖δ‖ := abs_real_inner_le_norm _ _
  have i5 : |⟪u0, δ⟫| ≤ ‖δ‖ := by simpa [h0] using abs_real_inner_le_norm u0 δ
  rw [e, norm_smul, norm_neg, Real.norm_of_nonneg c0]
  refine mul_le_mul_of_nonneg_left ?_ c0
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _) _) _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, hu, mul_one]
  have j1 : |⟪u', x'⟫| * ‖u' - u‖ ≤ ‖x'‖ * ‖u' - u‖ := mul_le_mul_of_nonneg_right i1 (norm_nonneg _)
  have j5 : |⟪u0, δ⟫| * ‖u - u0‖ ≤ ‖δ‖ * ‖u - u0‖ := mul_le_mul_of_nonneg_right i5 (norm_nonneg _)
  linarith

theorem norm_le_of_deriv {f f' : ℝ → E} (h : ∀ t, HasDerivAt f (f' t) t) (h0 : f 0 = 0) {t C : ℝ} (ht : 0 ≤ t)
    (hC : ∀ r ∈ Icc 0 t, ‖f' r‖ ≤ C) : ‖f t‖ ≤ C * t := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (C := C) (s := Icc 0 t)
    (fun r _ => (h r).hasDerivWithinAt) hC (convex_Icc _ _) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  simpa [h0, abs_of_nonneg ht] using this

variable [FiniteDimensional ℝ E]

/-- Second-order expansion of the difference of two rays with the same initial direction. -/
theorem second_order {c : ℝ} (c0 : 0 ≤ c) {M : ℝ} (M0 : 0 ≤ M) : ∃ C, 0 ≤ C ∧
    ∀ S ∈ Icc (0 : ℝ) 1, ∀ x x' : E, ‖x‖ ≤ M → ‖x'‖ ≤ M →
    ∀ u : Dir E, ‖pt c S x' u - pt c S x u - ((x' - x) - (c * S ^ 2 / 2) • ((x' - x) - ⟪(u : E), x' - x⟫ • (u : E)))‖ ≤
      C * S ^ 3 * ‖x' - x‖ := by
  obtain ⟨K, hK⟩ := lipschitz_flow (pull_lip (E := E) c) M 1
  obtain ⟨A, hA⟩ : ∃ A, A = exp |(K : ℝ)| := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = c * (2 * A + 2 * (M + 1) * A) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨C, hC⟩ : ∃ C, C = c * (2 * B + 2 * (M + 1) * B + 2 * (c * (M + 1))) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  refine ⟨C, C0, fun S hS x x' hx hx' u => ?_⟩
  obtain ⟨S0, S1⟩ := hS
  set δ := x' - x with hδ
  set z : ℝ → Phase E := fun t => flow (pull c) t (x, u) with hz
  set z' : ℝ → Phase E := fun t => flow (pull c) t (x', u) with hz'
  have r : IsRay (pull c) z := isRay_flow (pull_lip c) _
  have r' : IsRay (pull c) z' := isRay_flow (pull_lip c) _
  have z0 : z 0 = (x, u) := flow_zero (pull_lip c) _
  have z0' : z' 0 = (x', u) := flow_zero (pull_lip c) _
  have hd : dist (x', u) (x, u) = ‖δ‖ := by rw [Prod.dist_eq]; simp [dist_eq_norm, hδ]
  -- the rays stay in the ball of radius `M + 1`
  have b1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖(z t).1‖ ≤ M + 1 := fun t ht => by
    have := norm_flow_le (pull_lip c) t (x, u); rw [abs_of_nonneg ht.1] at this
    exact this.trans (add_le_add hx ht.2)
  have b2 : ∀ t ∈ Icc (0 : ℝ) 1, ‖(z' t).1‖ ≤ M + 1 := fun t ht => by
    have := norm_flow_le (pull_lip c) t (x', u); rw [abs_of_nonneg ht.1] at this
    exact this.trans (add_le_add hx' ht.2)
  have a0 : ∀ t ∈ Icc (0 : ℝ) 1, dist (z' t) (z t) ≤ A * ‖δ‖ := fun t ht => by
    have h := hK t (by rw [abs_of_nonneg ht.1]; exact ht.2) (x', u) (x, u) hx' hx
    rw [hd, abs_of_nonneg ht.1] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hA]
    refine exp_le_exp.mpr ?_
    calc (K : ℝ) * t ≤ |(K : ℝ)| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht.1
      _ ≤ |(K : ℝ)| * 1 := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
      _ = _ := mul_one _
  have aX : ∀ t ∈ Icc (0 : ℝ) 1, ‖(z' t).1 - (z t).1‖ ≤ A * ‖δ‖ := fun t ht => by
    refine le_trans ?_ (a0 t ht); rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_left _ _
  have aU : ∀ t ∈ Icc (0 : ℝ) 1, ‖((z' t).2 : E) - (z t).2‖ ≤ A * ‖δ‖ := fun t ht => by
    refine le_trans ?_ (a0 t ht); rw [Prod.dist_eq, ← dist_eq_norm, ← Subtype.dist_eq]; exact le_max_right _ _
  have dX : ∀ t, HasDerivAt (fun t => (z' t).1 - (z t).1) (((z' t).2 : E) - (z t).2) t := fun t => (r' t).1.fun_sub (r t).1
  have dU : ∀ t, HasDerivAt (fun t => ((z' t).2 : E) - (z t).2)
      (tang (pull c (z' t).1) (z' t).2 - tang (pull c (z t).1) (z t).2) t := fun t => (r' t).2.fun_sub (r t).2
  have n1 : ∀ t, ‖((z t).2 : E)‖ = 1 := fun t => norm_dir _
  have n2 : ∀ t, ‖((z' t).2 : E)‖ = 1 := fun t => norm_dir _
  have sub : ∀ {t}, t ∈ Icc (0 : ℝ) 1 → ∀ s ∈ Icc 0 t, s ∈ Icc (0 : ℝ) 1 := fun ht s hs => ⟨hs.1, hs.2.trans ht.2⟩
  -- first bounds
  have bU : ∀ t ∈ Icc (0 : ℝ) 1, ‖((z' t).2 : E) - (z t).2‖ ≤ B * ‖δ‖ * t := fun t ht => by
    refine norm_le_of_deriv dU (by simp [z0, z0']) ht.1 fun s hs => ?_
    have h := field_diff c0 (x := (z s).1) (x' := (z' s).1) 0 (n1 s) (n2 s) (n1 s)
    simp only [inner_zero_right, zero_smul, sub_zero, smul_zero, add_zero, norm_zero, mul_zero] at h
    refine h.trans ?_
    have h1 := aX s (sub ht s hs)
    have h2 := aU s (sub ht s hs)
    have h3 := b2 s (sub ht s hs)
    have h4 : ‖(z' s).1‖ * ‖((z' s).2 : E) - (z s).2‖ ≤ (M + 1) * (A * ‖δ‖) := mul_le_mul h3 h2 (norm_nonneg _) (by linarith)
    rw [hB]
    calc c * (2 * ‖(z' s).1 - (z s).1‖ + 2 * ‖(z' s).1‖ * ‖((z' s).2 : E) - (z s).2‖)
        ≤ c * (2 * (A * ‖δ‖) + 2 * ((M + 1) * (A * ‖δ‖))) := mul_le_mul_of_nonneg_left (by linarith) c0
      _ = _ := by ring
  have bX : ∀ t ∈ Icc (0 : ℝ) 1, ‖(z' t).1 - (z t).1 - δ‖ ≤ B * ‖δ‖ * t * t := fun t ht => by
    refine norm_le_of_deriv (f := fun t => (z' t).1 - (z t).1 - δ) (fun t => (dX t).sub_const δ) (by simp [z0, z0', hδ])
      ht.1 fun s hs => (bU s (sub ht s hs)).trans ?_
    exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
  have bu : ∀ t ∈ Icc (0 : ℝ) 1, ‖((z t).2 : E) - u‖ ≤ c * (M + 1) * t := fun t ht => by
    refine norm_le_of_deriv (f := fun t => ((z t).2 : E) - u) (fun t => (r t).2.sub_const (u : E)) (by simp [z0]) ht.1
      fun s hs => (norm_tang_le _ (n1 s)).trans ?_
    rw [pull, norm_smul, norm_neg, Real.norm_of_nonneg c0]
    exact mul_le_mul_of_nonneg_left (b1 s (sub ht s hs)) c0
  -- second bounds
  set w : E := δ - ⟪(u : E), δ⟫ • (u : E) with hw
  have cU : ∀ t ∈ Icc (0 : ℝ) 1, ‖((z' t).2 : E) - (z t).2 + (c * t) • w‖ ≤ C * t * ‖δ‖ * t := fun t ht => by
    have dl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (c * t) • w) (c • w) t := fun t => by
      simpa using ((hasDerivAt_id t).const_mul c).smul_const w
    refine norm_le_of_deriv (f := fun t => ((z' t).2 : E) - (z t).2 + (c * t) • w) (fun t => (dU t).fun_add (dl t))
      (by simp [z0, z0']) ht.1 fun s hs => ?_
    refine (field_diff c0 δ (n1 s) (n2 s) (norm_dir u)).trans ?_
    have hs' := sub ht s hs
    have h1 := bX s hs'
    have h2 := bU s hs'
    have h3 := b2 s hs'
    have h5 := bu s hs'
    have h4 : ‖(z' s).1‖ * ‖((z' s).2 : E) - (z s).2‖ ≤ (M + 1) * (B * ‖δ‖ * s) := mul_le_mul h3 h2 (norm_nonneg _) (by linarith)
    have h6 : ‖((z s).2 : E) - u‖ * ‖δ‖ ≤ c * (M + 1) * s * ‖δ‖ := mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
    have h7 : B * ‖δ‖ * s * s ≤ B * ‖δ‖ * s * 1 := mul_le_mul_of_nonneg_left hs'.2 (mul_nonneg (by positivity) hs.1)
    calc c * (2 * ‖(z' s).1 - (z s).1 - δ‖ + 2 * ‖(z' s).1‖ * ‖((z' s).2 : E) - (z s).2‖ + 2 * ‖((z s).2 : E) - u‖ * ‖δ‖)
        ≤ c * (2 * (B * ‖δ‖ * s) + 2 * ((M + 1) * (B * ‖δ‖ * s)) + 2 * (c * (M + 1) * s * ‖δ‖)) :=
          mul_le_mul_of_nonneg_left (by linarith) c0
      _ = C * s * ‖δ‖ := by rw [hC]; ring
      _ ≤ C * t * ‖δ‖ := by gcongr; exact hs.2
  have dq : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (c * t ^ 2 / 2) • w) ((c * t) • w) t := fun t => by
    have := ((((hasDerivAt_id t).fun_pow 2).const_mul c).div_const 2).smul_const w
    refine this.congr_deriv ?_
    simp only [id]; norm_num; congr 1; ring
  have key := norm_le_of_deriv (f := fun t => (z' t).1 - (z t).1 - δ + (c * t ^ 2 / 2) • w)
    (fun t => ((dX t).sub_const δ).fun_add (dq t)) (by simp [z0, z0', hδ]) S0 (C := C * S * ‖δ‖ * S) fun s hs => by
      refine (cU s ⟨hs.1, hs.2.trans S1⟩).trans ?_
      have h1 := hs.1
      have h2 := hs.2
      gcongr
  have e : pt c S x' u - pt c S x u - (δ - (c * S ^ 2 / 2) • w) = (z' S).1 - (z S).1 - δ + (c * S ^ 2 / 2) • w := by
    simp only [pt, hz, hz']; module
  rw [e]
  exact key.trans (le_of_eq (by ring))

/-- **Contraction on a bounded region.** -/
theorem contract_near {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) {M : ℝ} (M0 : 0 ≤ M) : ∃ C, 0 ≤ C ∧
    ∀ S ∈ Icc (0 : ℝ) 1, ∀ e : E, ‖e‖ = 1 →
    ∀ r h : ℝ, 0 ≤ r → 0 ≤ h → r + h ≤ M → ∀ u : Dir E,
      ‖pt c S ((r + h) • e) u - pt c S (r • e) u‖ ≤ h * (1 - c / 2 * S ^ 2 * (1 - ⟪(u : E), e⟫ ^ 2) + C * S ^ 3) := by
  obtain ⟨C, C0, hC⟩ := second_order (E := E) c0 M0
  refine ⟨C + 1, by linarith, fun S hS e he r h r0 h0 hM u => ?_⟩
  obtain ⟨S0, S1⟩ := hS
  have hx : ‖r • e‖ ≤ M := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg r0]; linarith
  have hx' : ‖(r + h) • e‖ ≤ M := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith)]; exact hM
  have key := hC S ⟨S0, S1⟩ (r • e) ((r + h) • e) hx hx' u
  have ed : (r + h) • e - r • e = h • e := by rw [add_smul]; abel
  rw [ed, norm_smul, he, mul_one, Real.norm_of_nonneg h0] at key
  obtain ⟨ε, hε⟩ : ∃ ε, ε = c * S ^ 2 / 2 := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  have S2 : S ^ 2 ≤ 1 := pow_le_one₀ S0 S1
  have ε1 : ε ≤ S ^ 2 / 2 := by rw [hε]; nlinarith [sq_nonneg S]
  rw [← hε] at key
  obtain ⟨w, hw⟩ : ∃ w, w = ⟪(u : E), e⟫ := ⟨_, rfl⟩
  have w1 : w ^ 2 ≤ 1 := by
    have := abs_real_inner_le_norm (u : E) e
    rw [norm_dir, he, mul_one] at this
    rw [hw]; exact (sq_le_one_iff_abs_le_one _).mpr this
  have main : ‖h • e - ε • (h • e - ⟪(u : E), h • e⟫ • (u : E))‖ ≤ h * (1 - ε * (1 - w ^ 2) + ε ^ 2 / 2) := by
    have e1 : h • e - ε • (h • e - ⟪(u : E), h • e⟫ • (u : E)) = h • ((1 - ε) • e + (ε * w) • (u : E)) := by
      rw [real_inner_smul_right, ← hw]; module
    rw [e1, norm_smul, Real.norm_of_nonneg h0]
    refine mul_le_mul_of_nonneg_left ?_ h0
    refine abs_le_of_sq_le_sq' ?_ (by nlinarith) |>.2
    rw [norm_add_sq_real, norm_smul, norm_smul, he, norm_dir, mul_one, mul_one, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm, ← hw, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    nlinarith [sq_nonneg (ε * (1 - w ^ 2) - ε ^ 2 / 2), mul_nonneg (sq_nonneg ε) (sq_nonneg w)]
  have tri := norm_sub_norm_le (pt c S ((r + h) • e) u - pt c S (r • e) u) (h • e - ε • (h • e - ⟪(u : E), h • e⟫ • (u : E)))
  have fin : ε ^ 2 / 2 ≤ S ^ 3 := by
    have : ε ^ 2 ≤ (S ^ 2 / 2) ^ 2 := pow_le_pow_left₀ ε0 ε1 2
    have : S ^ 3 * S ≤ S ^ 3 * 1 := mul_le_mul_of_nonneg_left S1 (by positivity)
    nlinarith
  have hf := mul_le_mul_of_nonneg_left fin h0
  rw [← hw]
  have : ε * (1 - w ^ 2) = c / 2 * S ^ 2 * (1 - w ^ 2) := by rw [hε]; ring
  nlinarith
end RTS.CleanSeriesLocal
