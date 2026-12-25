import RTS.Concentration.FixedStep.ConcentrationMomentRate

/-!
# Second-order expansion of a step in the noise (paper: `thm:concentration`(iv), mean)
-/

open Real Set

namespace RTS.SecondOrder

open LyapunovStep PlanarStep

/-- Taylor's formula with a uniform constant on a compact convex set. -/
theorem taylor2 {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : V → W} {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 2 f x) : ∃ C, 0 ≤ C ∧ (∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ C) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) K := fun x hx =>
    ((hf x hx).fderiv_right (m := 1) (by norm_num)).contDiffWithinAt
  obtain ⟨L, hL⟩ := h1.exists_lipschitzOnWith one_ne_zero hc hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn h1.continuousOn
  refine ⟨max L B, le_max_of_le_left L.2, fun x hx => (hB x hx).trans (le_max_right _ _), ?_⟩
  intro x hx y hy
  have hs : segment ℝ x y ⊆ K := hc.segment_subset hx hy
  have := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ) (f := f)
    (f' := fderiv ℝ f) (φ := fderiv ℝ f x) (C := L * ‖y - x‖)
    (fun z hz => ((hf z (hs hz)).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => by
      have h := hL.dist_le_mul z (hs hz) x hx
      rw [dist_eq_norm, dist_eq_norm] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ L.2)
      obtain ⟨t, ⟨t0, t1⟩, rfl⟩ := (segment_eq_image' ℝ x y ▸ hz :)
      rw [add_sub_cancel_left, norm_smul, norm_of_nonneg t0]
      exact mul_le_of_le_one_left (norm_nonneg _) t1)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  refine this.trans ?_
  rw [mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

theorem smooth_a1 {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 a1 x :=
  (contDiff_sinh.contDiffAt.comp x (contDiffAt_sqrt hx.ne')).div (contDiffAt_sqrt hx.ne')
    (sqrt_pos.mpr hx).ne'

theorem smooth_a2 {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 a2 x :=
  ((contDiff_cosh.contDiffAt.comp x (contDiffAt_sqrt hx.ne')).sub contDiffAt_const).div
    contDiffAt_id hx.ne'

variable {h σ : ℝ}

/-- The kick to second order in the noise, uniformly over bounded states. -/
theorem eD_second (h0 : 0 < h) (hσ : 0 < σ) {M : ℝ} (hM : 0 ≤ M) : ∃ C, 0 ≤ C ∧ ∀ p q : ℝ, |p| ≤ M →
    |q| ≤ M → ∃ α β γ : ℝ, |γ| ≤ C ∧ |α| ≤ C ∧ |β| ≤ C ∧ ∀ a b τ κ : ℝ, |a| ≤ 1 / 2 → |b| ≤ 1 / 2 →
      |τ - 1| ≤ 1 / 2 → |κ - 1| ≤ 1 / 2 →
      |eD h σ p q a b τ κ - eD h σ p q 0 0 1 1 - (α * a + β * b + γ * (τ - 1))| ≤
        C * ((|a| + |b| + |τ - 1| + |κ - 1|) ^ 2 + |κ - 1|) := by
  let K : Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) := Icc (-M) M ×ˢ Icc (-M) M ×ˢ
    Icc (-(1 / 2)) (1 / 2) ×ˢ Icc (-(1 / 2)) (1 / 2) ×ˢ Icc (1 / 2) (3 / 2) ×ˢ Icc (1 / 2) (3 / 2)
  let f := fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      eD h σ v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2
  have hf : ∀ v ∈ K, ContDiffAt ℝ 2 f v := by
    rintro v ⟨-, -, -, -, hτ, hκ⟩
    have hτ : 0 < v.2.2.2.2.1 := by linarith [hτ.1]
    have hκ : 0 < v.2.2.2.2.2 := by linarith [hκ.1]
    have cX : ContDiffAt ℝ 2 (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
        XX h σ v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2) v := by
      unfold XX WW; fun_prop
    have x0 := XX_pos (p := v.1) (q := v.2.1) (a := v.2.2.1) (b := v.2.2.2.1) h0 hσ hτ hκ
    have c1 := (smooth_a1 x0).comp v cX
    have c2 := (smooth_a2 x0).comp v cX
    simp only [Function.comp_def] at c1 c2
    refine ContDiffAt.div ?_ ?_ (ZD_pos h0 hσ hτ hκ).ne'
    · unfold yw; fun_prop
    · unfold ZD; fun_prop
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))))
  have hV : Convex ℝ K := (convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))))
  obtain ⟨C, C0, hC, H⟩ := taylor2 hK hV hf
  refine ⟨C, C0, fun p q hp hq => ?_⟩
  rw [abs_le] at hp hq
  have m0 : (p, q, 0, 0, 1, 1) ∈ K :=
    ⟨hp, hq, by norm_num, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℝ f (p, q, 0, 0, 1, 1) := ⟨_, rfl⟩
  have nD : ∀ v, ‖v‖ ≤ 1 → |D v| ≤ C := fun v hv => by
    have := D.le_opNorm v
    have h2 := hC _ m0
    rw [← hD] at h2
    calc _ ≤ ‖D‖ * ‖v‖ := this
      _ ≤ C * 1 := mul_le_mul h2 hv (norm_nonneg _) C0
      _ = C := mul_one C
  refine ⟨D (0, 0, 1, 0, 0, 0), D (0, 0, 0, 1, 0, 0), D (0, 0, 0, 0, 1, 0),
    nD _ (by simp [Prod.norm_def]), nD _ (by simp [Prod.norm_def]), nD _ (by simp [Prod.norm_def]), ?_⟩
  intro a b τ κ ha hb hτ hκ
  rw [abs_le] at ha hb hτ hκ
  have := H _ m0 (p, q, a, b, τ, κ) ⟨hp, hq, ha, hb, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩
  rw [← hD] at this
  have e : (p, q, a, b, τ, κ) - (p, q, (0 : ℝ), (0 : ℝ), (1 : ℝ), (1 : ℝ)) =
      a • ((0, 0, 1, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) + b • ((0, 0, 0, 1, 0, 0) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) +
        (τ - 1) • ((0, 0, 0, 0, 1, 0) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) +
        (κ - 1) • ((0, 0, 0, 0, 0, 1) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) := by simp
  have n : ‖(p, q, a, b, τ, κ) - (p, q, (0 : ℝ), (0 : ℝ), (1 : ℝ), (1 : ℝ))‖ ≤
      |a| + |b| + |τ - 1| + |κ - 1| := by
    have := abs_nonneg a; have := abs_nonneg b
    have := abs_nonneg (τ - 1); have := abs_nonneg (κ - 1)
    simp only [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_def, norm_eq_abs, abs_zero]
    refine max_le (by positivity) (max_le (by positivity) (max_le (by linarith)
      (max_le (by linarith) (max_le (by linarith) (by linarith)))))
  have n2 := pow_le_pow_left₀ (norm_nonneg _) n 2
  rw [e, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, ← e] at this
  simp only [smul_eq_mul, norm_eq_abs] at this
  have k := nD (0, 0, 0, 0, 0, 1) (by simp [Prod.norm_def])
  have k2 : |(κ - 1) * D (0, 0, 0, 0, 0, 1)| ≤ C * |κ - 1| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right k (abs_nonneg _)
  have t := this.trans (mul_le_mul_of_nonneg_left n2 C0)
  have k3 := abs_le.mp k2
  have t := abs_le.mp t
  simp only [f] at t
  rw [abs_le]; constructor <;> linarith [t.1, t.2, k3.1, k3.2]

/-- The refresh to second order in its noise. -/
theorem refr_second {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) : ∃ C, 0 ≤ C ∧ ∀ Q q : ℝ, |Q| ≤ M → |q| ≤ M →
    ∃ α β γ : ℝ, |γ| ≤ C ∧ |α| ≤ C ∧ |β| ≤ C ∧ ∀ a b τ : ℝ, |a| ≤ 1 / 2 → |b| ≤ 1 / 2 → 0 ≤ τ →
      |τ - T| ≤ 1 →
      |refr Q q a b τ - Q / √(1 + T) - (α * a + β * b + γ * (τ - T))| ≤
        C * (|a| + |b| + |τ - T|) ^ 2 := by
  let K : Set (ℝ × ℝ × ℝ × ℝ × ℝ) := Icc (-M) M ×ˢ Icc (-M) M ×ˢ
    Icc (-(1 / 2)) (1 / 2) ×ˢ Icc (-(1 / 2)) (1 / 2) ×ˢ Icc 0 (T + 1)
  let f := fun v : ℝ × ℝ × ℝ × ℝ × ℝ => refr v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2
  have hf : ∀ v ∈ K, ContDiffAt ℝ 2 f v := by
    rintro v ⟨-, -, ha, -, hτ⟩
    have : 0 < 1 + v.2.2.1 := by linarith [ha.1]
    have : 0 < (1 + v.2.2.1) ^ 2 + v.2.2.2.1 ^ 2 + v.2.2.2.2 := by
      have := hτ.1; positivity
    refine ContDiffAt.div (by fun_prop) ?_ (sqrt_pos.mpr this).ne'
    exact ContDiffAt.sqrt (by fun_prop) this.ne'
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc)))
  have hV : Convex ℝ K := (convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod
    ((convex_Icc _ _).prod (convex_Icc _ _))))
  obtain ⟨C, C0, hC, H⟩ := taylor2 hK hV hf
  refine ⟨C, C0, fun Q q hp hq => ?_⟩
  rw [abs_le] at hp hq
  have m0 : (Q, q, 0, 0, T) ∈ K := ⟨hp, hq, by norm_num, by norm_num, ⟨hT, by linarith⟩⟩
  obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℝ f (Q, q, 0, 0, T) := ⟨_, rfl⟩
  have nD : ∀ v, ‖v‖ ≤ 1 → |D v| ≤ C := fun v hv => by
    have := D.le_opNorm v
    have h2 := hC _ m0
    rw [← hD] at h2
    calc _ ≤ ‖D‖ * ‖v‖ := this
      _ ≤ C * 1 := mul_le_mul h2 hv (norm_nonneg _) C0
      _ = C := mul_one C
  refine ⟨D (0, 0, 1, 0, 0), D (0, 0, 0, 1, 0), D (0, 0, 0, 0, 1),
    nD _ (by simp [Prod.norm_def]), nD _ (by simp [Prod.norm_def]), nD _ (by simp [Prod.norm_def]), ?_⟩
  intro a b τ ha hb hτ0 hτ
  rw [abs_le] at ha hb hτ
  have := H _ m0 (Q, q, a, b, τ) ⟨hp, hq, ha, hb, ⟨hτ0, by linarith⟩⟩
  rw [← hD] at this
  have e : (Q, q, a, b, τ) - (Q, q, (0 : ℝ), (0 : ℝ), T) =
      a • ((0, 0, 1, 0, 0) : ℝ × ℝ × ℝ × ℝ × ℝ) + b • ((0, 0, 0, 1, 0) : ℝ × ℝ × ℝ × ℝ × ℝ) +
        (τ - T) • ((0, 0, 0, 0, 1) : ℝ × ℝ × ℝ × ℝ × ℝ) := by simp
  have n : ‖(Q, q, a, b, τ) - (Q, q, (0 : ℝ), (0 : ℝ), T)‖ ≤ |a| + |b| + |τ - T| := by
    have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg (τ - T)
    simp only [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_def, norm_eq_abs, abs_zero]
    refine max_le (by positivity) (max_le (by positivity) (max_le (by linarith)
      (max_le (by linarith) (by linarith))))
  have n2 := pow_le_pow_left₀ (norm_nonneg _) n 2
  rw [e, map_add, map_add, map_smul, map_smul, map_smul, ← e] at this
  simp only [smul_eq_mul, norm_eq_abs] at this
  have t := abs_le.mp (this.trans (mul_le_mul_of_nonneg_left n2 C0))
  have f0 : f (Q, q, 0, 0, T) = Q / √(1 + T) := by simp [f, refr]
  rw [f0] at t
  simp only [f] at t
  rw [abs_le]; constructor <;> linarith [t.1, t.2]

end RTS.SecondOrder
