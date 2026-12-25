import RTS.Dynamics.Step.StepInPlane
import RTS.Dynamics.Step.RayTracer

/-!
# One noisy step of the sampler on `N(0, I_D)` (paper: `lem:apx-reduced`)

`step` is a drift, an exact kick with field `(D-1)⁻¹(-y + σζ)`, a drift and a partial refresh.
`step_planar` writes `(|x|²/D, x·u/√D)` after the step through `PlanarStep.eD` and `PlanarStep.refr`,
and `step_close` compares it with the limit map.
-/

open Real
open scoped RealInnerProductSpace

namespace RTS.NoisyStep

open Sampler LyapunovStep PlanarStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem unit_dir (u : Dir E) : ‖(u : E)‖ = 1 := by simp

open Classical in
/-- Normalization, with the old direction as default. -/
noncomputable def nrm (u : Dir E) (v : E) : Dir E :=
  if h : v = 0 then u else ⟨‖v‖⁻¹ • v, by simp [norm_smul, h]⟩

theorem nrm_coe {u : Dir E} {v : E} (h : v ≠ 0) : (nrm u v : E) = ‖v‖⁻¹ • v := by
  simp [nrm, h]

/-- `d` stands for `√D`, `κ` for `D/(D-1)`. The state is `(x, u)` with `X = x/√D`. -/
noncomputable def mid (h : ℝ) (X : E) (u : Dir E) : E := X + (h / 2) • (u : E)
noncomputable def dirK (h σ d κ : ℝ) (X : E) (u : Dir E) (ζ : E) : Dir E :=
  KK ((κ * h) • (-mid h X u + (σ / d) • ζ)) u
noncomputable def step (h σ d κ ν : ℝ) (s : E × Dir E) (ω : E × E) : E × Dir E :=
  (mid h s.1 s.2 + (h / 2) • (dirK h σ d κ s.1 s.2 ω.1 : E),
    nrm (dirK h σ d κ s.1 s.2 ω.1) ((dirK h σ d κ s.1 s.2 ω.1 : E) + ν • ω.2))

/-- `(R, Q)`. -/
noncomputable def obs (s : E × Dir E) : ℝ × ℝ := (‖s.1‖ ^ 2, ⟪s.1, (s.2 : E)⟫)

theorem obs_le (s : E × Dir E) : (obs s).2 ^ 2 ≤ (obs s).1 := by
  have := abs_real_inner_le_norm s.1 (s.2 : E)
  rw [unit_dir, mul_one] at this
  simp only [obs]; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2

/-- A unit normal to `u` in the plane of `X` and `u`, or a fixed one (`e`) if `X ∥ u`. -/
theorem exists_normal (hE : 2 ≤ Module.finrank ℝ E) (X : E) (u : Dir E) :
    ∃ n : E, ‖n‖ = 1 ∧ ⟪(u : E), n⟫ = 0 ∧
      X = ⟪X, (u : E)⟫ • (u : E) + √(‖X‖ ^ 2 - ⟪X, (u : E)⟫ ^ 2) • n := by
  have hu := unit_dir u
  have uu : ⟪(u : E), (u : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  obtain ⟨v, hv⟩ : ∃ v, v = X - ⟪X, (u : E)⟫ • (u : E) := ⟨_, rfl⟩
  have uv : ⟪(u : E), v⟫ = 0 := by
    rw [hv, inner_sub_right, inner_smul_right, uu, real_inner_comm]; ring
  have nv : ‖v‖ ^ 2 = ‖X‖ ^ 2 - ⟪X, (u : E)⟫ ^ 2 := by
    rw [hv, norm_sub_sq_real, inner_smul_right, norm_smul, hu, mul_one, norm_eq_abs, sq_abs]; ring
  have hs : √(‖X‖ ^ 2 - ⟪X, (u : E)⟫ ^ 2) = ‖v‖ := by rw [← nv]; exact sqrt_sq (norm_nonneg _)
  rw [hs]
  by_cases h : v = 0
  · obtain ⟨n, hn, hn'⟩ : ∃ n : E, n ≠ 0 ∧ ⟪(u : E), n⟫ = 0 := by
      have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
      have h1 : Module.finrank ℝ (ℝ ∙ (u : E)) = 1 := finrank_span_singleton (by
        intro h0; rw [h0, norm_zero] at hu; exact zero_ne_one hu)
      have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (u : E))
      have : 0 < Module.finrank ℝ (ℝ ∙ (u : E))ᗮ := by omega
      have := Module.finrank_pos_iff.mp this
      obtain ⟨n, hn⟩ := exists_ne (0 : (ℝ ∙ (u : E))ᗮ)
      exact ⟨n, by simpa using hn, Submodule.mem_orthogonal_singleton_iff_inner_right.mp n.2⟩
    refine ⟨‖n‖⁻¹ • n, by simp [norm_smul, hn], by rw [inner_smul_right, hn', mul_zero], ?_⟩
    rw [h, norm_zero, zero_smul, add_zero]
    rw [h] at hv; exact (sub_eq_zero.mp hv.symm)
  · refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, h], by rw [inner_smul_right, uv, mul_zero], ?_⟩
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul, hv]; abel

/-- Components of a vector along `u`, along `n`, and the rest. -/
theorem rest_nonneg {u n ζ : E} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : ⟪u, n⟫ = 0) :
    0 ≤ ‖ζ‖ ^ 2 - ⟪ζ, u⟫ ^ 2 - ⟪ζ, n⟫ ^ 2 := by
  have : ‖ζ - ⟪ζ, u⟫ • u - ⟪ζ, n⟫ • n‖ ^ 2 = ‖ζ‖ ^ 2 - ⟪ζ, u⟫ ^ 2 - ⟪ζ, n⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real]
    simp only [inner_sub_left, inner_smul_right, inner_smul_left, norm_smul, hu, hn, hun, mul_one,
      norm_eq_abs, sq_abs]
    simp; ring
  rw [← this]; positivity

set_option maxHeartbeats 1000000 in
theorem dirK_inner {h σ d κ : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (hd : 0 < d) (hκ : 0 < κ) {X n ζ : E}
    {u : Dir E} (hn : ‖n‖ = 1) (hun : ⟪(u : E), n⟫ = 0)
    (hX : X = ⟪X, (u : E)⟫ • (u : E) + √(‖X‖ ^ 2 - ⟪X, (u : E)⟫ ^ 2) • n)
    (hτ : 0 < (‖ζ‖ ^ 2 - ⟪ζ, (u : E)⟫ ^ 2 - ⟪ζ, n⟫ ^ 2) / d ^ 2) :
    ⟪mid h X u, (dirK h σ d κ X u ζ : E)⟫ = eD h σ (pp h (obs (X, u)).2)
      √((obs (X, u)).1 - (obs (X, u)).2 ^ 2) (⟪ζ, (u : E)⟫ / d) (⟪ζ, n⟫ / d)
      ((‖ζ‖ ^ 2 - ⟪ζ, (u : E)⟫ ^ 2 - ⟪ζ, n⟫ ^ 2) / d ^ 2) κ := by
  have hu := unit_dir u
  have hY : mid h X u = pp h (obs (X, u)).2 • (u : E) +
      √((obs (X, u)).1 - (obs (X, u)).2 ^ 2) • n := by
    simp only [obs, pp]
    rw [mid]; nth_rewrite 1 [hX]; rw [add_smul]; abel
  have K := kick_planar h0 hσ hu hn hun hτ hκ hY (N := (σ / d) • ζ)
    (a := ⟪ζ, (u : E)⟫ / d) (b := ⟪ζ, n⟫ / d) (by rw [inner_smul_left]; simp; ring)
    (by rw [inner_smul_left]; simp; ring)
    (by rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]; field_simp; ring)
  rw [← K]
  have k0 : 0 < κ * h := by positivity
  congr 1
  have : (dirK h σ d κ X u ζ : E) = kick ‖(κ * h) • (-mid h X u + (σ / d) • ζ)‖
      (‖(κ * h) • (-mid h X u + (σ / d) • ζ)‖⁻¹ • ((κ * h) • (-mid h X u + (σ / d) • ζ)))
      (u : E) := rfl
  rw [this, norm_smul, norm_of_nonneg k0.le]
  congr 1
  rw [smul_smul, mul_inv, mul_comm (κ * h)⁻¹, mul_assoc, inv_mul_cancel₀ k0.ne', mul_one]

/-- The first coordinate after the step. -/
theorem step_fst (h σ d κ ν : ℝ) (s : E × Dir E) (ω : E × E) :
    (obs (step h σ d κ ν s ω)).1 = rr h (obs s).1 (obs s).2 +
      h * ⟪mid h s.1 s.2, (dirK h σ d κ s.1 s.2 ω.1 : E)⟫ + h ^ 2 / 4 := by
  simp only [obs, step, rr]
  rw [norm_add_sq_real, inner_smul_right, norm_smul, unit_dir, mid, norm_add_sq_real,
    inner_smul_right, norm_smul, unit_dir]
  simp only [norm_eq_abs, mul_one, sq_abs]; ring

/-- The refresh in planar variables. -/
theorem nrm_inner {X n v : E} {u u' : Dir E} (hn : ‖n‖ = 1) (hun : ⟪(u : E), n⟫ = 0)
    (hX : X = ⟪X, (u : E)⟫ • (u : E) + √(‖X‖ ^ 2 - ⟪X, (u : E)⟫ ^ 2) • n)
    (hv : (u : E) + v ≠ 0) :
    ⟪X, (nrm u' ((u : E) + v) : E)⟫ = refr ⟪X, (u : E)⟫ √(‖X‖ ^ 2 - ⟪X, (u : E)⟫ ^ 2)
      ⟪v, (u : E)⟫ ⟪v, n⟫ (‖v‖ ^ 2 - ⟪v, (u : E)⟫ ^ 2 - ⟪v, n⟫ ^ 2) := by
  have hu := unit_dir u
  rw [nrm_coe hv, inner_smul_right, refr]
  have e1 : ‖(u : E) + v‖ = √((1 + ⟪v, (u : E)⟫) ^ 2 + ⟪v, n⟫ ^ 2 +
      (‖v‖ ^ 2 - ⟪v, (u : E)⟫ ^ 2 - ⟪v, n⟫ ^ 2)) := by
    rw [eq_comm, sqrt_eq_iff_mul_self_eq_of_pos (norm_pos_iff.mpr hv), ← sq, norm_add_sq_real, hu,
      real_inner_comm]; ring
  have e2 : ⟪X, v⟫ = ⟪X, (u : E)⟫ * ⟪v, (u : E)⟫ + √(‖X‖ ^ 2 - ⟪X, (u : E)⟫ ^ 2) * ⟪v, n⟫ := by
    nth_rewrite 1 [hX]
    rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_comm v, real_inner_comm v]
    simp
  rw [← e1, inner_add_right, e2]
  field_simp; ring

/-- The limit map with variance `σ²` and refresh `T = lim ν² D`. -/
noncomputable def Fl (h σ T : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (F1 h (σ ^ 2 * h ^ 2) z.1 z.2, F2 h (σ ^ 2 * h ^ 2) (1 / √(1 + T)) z.1 z.2)

theorem eD_bdd {h σ : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (M : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ p q : ℝ, |p| ≤ M → |q| ≤ M → |eD h σ p q 0 0 1 1| ≤ B := by
  have hc : ContinuousOn (fun v : ℝ × ℝ => eD h σ v.1 v.2 0 0 1 1)
      (Set.Icc (-M) M ×ˢ Set.Icc (-M) M) := by
    intro v _
    have cX : ContinuousAt (fun v : ℝ × ℝ => XX h σ v.1 v.2 0 0 1 1) v := by
      unfold XX WW; fun_prop
    have x0 := XX_pos (p := v.1) (q := v.2) (a := 0) (b := 0) h0 hσ one_pos one_pos
    have c1 := ContinuousAt.comp (f := fun v : ℝ × ℝ => XX h σ v.1 v.2 0 0 1 1)
      (contDiffAt_a1 x0).continuousAt cX
    have c2 := ContinuousAt.comp (f := fun v : ℝ × ℝ => XX h σ v.1 v.2 0 0 1 1)
      (contDiffAt_a2 x0).continuousAt cX
    simp only [Function.comp_def] at c1 c2
    have z0 := (ZD_pos (p := v.1) (q := v.2) (a := 0) (b := 0) h0 hσ one_pos one_pos).ne'
    have cy : ContinuousAt (fun v : ℝ × ℝ => yw σ v.1 v.2 0 0) v := by unfold yw; fun_prop
    have cz : ContinuousAt (fun v : ℝ × ℝ => ZD h σ v.1 v.2 0 0 1 1) v := by unfold ZD; fun_prop
    have cn : ContinuousAt (fun v : ℝ × ℝ => v.1 + 1 * h * a1 (XX h σ v.1 v.2 0 0 1 1) *
        yw σ v.1 v.2 0 0 + (1 * h) ^ 2 * a2 (XX h σ v.1 v.2 0 0 1 1) * (-v.1 + σ * 0) *
          yw σ v.1 v.2 0 0) v := by fun_prop
    exact (cn.mul (cz.inv₀ z0)).continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  exact ⟨max B 0, le_max_right _ _, fun p q hp hq =>
    (hB (p, q) ⟨abs_le.mp hp, abs_le.mp hq⟩).trans (le_max_left _ _)⟩

set_option maxHeartbeats 1000000 in
/-- The planar step is within a constant times the size of the noise of the limit map. -/
theorem planar_close {h σ T M : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ R Q a b τ κ a' b' τ' e q₁ R₁ Q₁ : ℝ, Q ^ 2 ≤ R → R ≤ M ^ 2 → 0 ≤ τ' →
      e = eD h σ (pp h Q) √(R - Q ^ 2) a b τ κ → e ^ 2 ≤ rr h R Q →
      R₁ = rr h R Q + h * e + h ^ 2 / 4 → Q₁ = refr (e + h / 2) q₁ a' b' τ' →
      Q₁ ^ 2 ≤ R₁ → q₁ ^ 2 ≤ R₁ →
        |R₁ - (Fl h σ T (R, Q)).1| + |Q₁ - (Fl h σ T (R, Q)).2| ≤
          C * (|a| + |b| + |τ - 1| + |κ - 1| + |a'| + |b'| + |τ' - T|) := by
  obtain ⟨C1, p1, L1⟩ := eD_lip h0 hσ (M + h)
  obtain ⟨B, B0, hB⟩ := eD_bdd h0 hσ (M + h)
  obtain ⟨C2, p2, L2⟩ := refr_lip (M + B + 2 * h) T hT
  obtain ⟨G, hG⟩ : ∃ G, G = (M + h) ^ 2 + (M + h) ^ 2 + h * B + h ^ 2 + (M + h) + (B + h) :=
    ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  refine ⟨h * C1 + C2 * (C1 + 1) + 2 * G, by positivity, ?_⟩
  intro R Q a b τ κ a' b' τ' e q₁ R₁ Q₁ hQ hR hτ' he her hR1 hQ1 hQR hqR
  have Qa := abs_le.mp (abs_le_of_sq_le_sq (hQ.trans hR) hM)
  have hr : rr h R Q ≤ (M + h / 2) ^ 2 := by
    rw [rr]; nlinarith [mul_le_mul_of_nonneg_left Qa.2 h0.le]
  have hea := abs_le_of_sq_le_sq (her.trans hr) (by positivity)
  have ea := abs_le.mp hea
  have hR1' : R₁ ≤ (M + h) ^ 2 := by
    rw [hR1]; nlinarith [mul_le_mul_of_nonneg_left ea.2 h0.le]
  have Q1a := abs_le_of_sq_le_sq (hQR.trans hR1') (by positivity)
  have q1a := abs_le_of_sq_le_sq (hqR.trans hR1') (by positivity)
  have hm : 0 ≤ R - Q ^ 2 := by linarith
  have R0 : 0 ≤ R := (sq_nonneg Q).trans hQ
  have pa : |pp h Q| ≤ M + h := by rw [pp, abs_le]; constructor <;> linarith [Qa.1, Qa.2]
  have qa : |√(R - Q ^ 2)| ≤ M + h := by
    rw [abs_of_nonneg (sqrt_nonneg _), sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg Q, mul_nonneg hM h0.le]
  have hE := eD_limit h0 hσ hm
  obtain ⟨e₀, he0⟩ : ∃ e₀, e₀ = ee h (σ ^ 2 * h ^ 2) R Q := ⟨_, rfl⟩
  have e0B : |e₀| ≤ B := by rw [he0, ← hE]; exact hB _ _ pa qa
  have f1 : (Fl h σ T (R, Q)).1 = rr h R Q + h * e₀ + h ^ 2 / 4 := by simp only [Fl, F1, he0]
  have f2 : (Fl h σ T (R, Q)).2 = (e₀ + h / 2) / √(1 + T) := by simp only [Fl, F2, he0]; ring
  rw [f1, f2]
  obtain ⟨S, hS⟩ : ∃ S, S = |a| + |b| + |τ - 1| + |κ - 1| + |a'| + |b'| + |τ' - T| := ⟨_, rfl⟩
  rw [← hS]
  have n1 := abs_nonneg a; have n2 := abs_nonneg b; have n3 := abs_nonneg (τ - 1)
  have n4 := abs_nonneg (κ - 1); have n5 := abs_nonneg a'; have n6 := abs_nonneg b'
  have n7 := abs_nonneg (τ' - T)
  rcases le_or_gt S (1 / 2) with hs | hs
  · have l1 : |e - e₀| ≤ C1 * S := by
      rw [he, he0, ← hE]
      exact (L1 _ _ a b τ κ pa qa (by linarith) (by linarith) (by linarith) (by linarith)).trans
        (by gcongr; linarith)
    have l2 := L2 (e + h / 2) (e₀ + h / 2) q₁ a' b' τ'
      ((abs_add_le _ _).trans (by rw [abs_of_pos (half_pos h0)]; linarith))
      ((abs_add_le _ _).trans (by rw [abs_of_pos (half_pos h0)]; linarith))
      (by linarith) (by linarith) (by linarith) hτ' (by linarith)
    rw [← hQ1, show e + h / 2 - (e₀ + h / 2) = e - e₀ by ring] at l2
    have l3 : |R₁ - (rr h R Q + h * e₀ + h ^ 2 / 4)| = h * |e - e₀| := by
      rw [hR1, show rr h R Q + h * e + h ^ 2 / 4 - (rr h R Q + h * e₀ + h ^ 2 / 4) =
        h * (e - e₀) by ring, abs_mul, abs_of_pos h0]
    have l4 : C2 * (|e - e₀| + |a'| + |b'| + |τ' - T|) ≤ C2 * ((C1 + 1) * S) := by
      gcongr; linarith
    have l5 := mul_le_mul_of_nonneg_left l1 h0.le
    have : 0 ≤ 2 * G * S := by rw [hS]; positivity
    rw [l3]; linarith
  · have R1n : 0 ≤ R₁ := (sq_nonneg _).trans hQR
    have rn : 0 ≤ rr h R Q := (sq_nonneg _).trans her
    have e0' := abs_le.mp e0B
    have s1 : 1 ≤ √(1 + T) := one_le_sqrt.mpr (by linarith)
    have c1 : |R₁ - (rr h R Q + h * e₀ + h ^ 2 / 4)| ≤
        (M + h) ^ 2 + (M + h) ^ 2 + h * B + h ^ 2 := by
      have := mul_le_mul_of_nonneg_left e0'.1 h0.le
      have := mul_le_mul_of_nonneg_left e0'.2 h0.le
      have : (M + h / 2) ^ 2 ≤ (M + h) ^ 2 := by gcongr; linarith
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg h]
    have c2 : |Q₁ - (e₀ + h / 2) / √(1 + T)| ≤ (M + h) + (B + h) := by
      refine (abs_sub _ _).trans (add_le_add Q1a ?_)
      rw [abs_div, abs_of_pos (by linarith : 0 < √(1 + T)), div_le_iff₀ (by linarith)]
      have : |e₀ + h / 2| ≤ B + h :=
        (abs_add_le _ _).trans (by rw [abs_of_pos (half_pos h0)]; linarith)
      nlinarith
    have : G ≤ 2 * G * S := by nlinarith
    have : 0 ≤ (h * C1 + C2 * (C1 + 1)) * S := by rw [hS]; positivity
    linarith

end RTS.NoisyStep
