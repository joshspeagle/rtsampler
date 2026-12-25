import RTS.Concentration.UTurn.GaussianFlowHighDim

/-!
# Velocity orthogonality and the U-turn criterion (paper: `prop:uturn-shift`)

`meanVel E ϑ = E[u_t·u_0]` and `meanDisp E ϑ = E[(x_t - x_0)·u_t]/√D` at `t = √D ϑ` for the flow on
`N(0, I_D)` from `ρ₀`. Both are within `C(Θ)/√D` of `cos ϑ` and `sin ϑ` for `0 ≤ ϑ ≤ Θ`. For HMC the
identities are exact.
-/

open MeasureTheory Measure Real Set Metric ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.LargeUturn

open Sampler FlowMap FlowVarW GaussianStart LargeFlow

section ray

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℝ} {X V : ℝ → E}

/-- `|a| ≤ (1 + N a²)/(2√N)`. -/
theorem amgm {N : ℝ} (hN : 0 < N) (a : ℝ) : |a| ≤ 1 / √N * ((1 + N * a ^ 2) / 2) := by
  have s0 : 0 < √N := sqrt_pos.mpr hN
  have ss : √N ^ 2 = N := sq_sqrt hN.le
  rw [one_div, inv_mul_eq_div, le_div_iff₀ s0]
  nlinarith [sq_nonneg (√N * |a| - 1), sq_abs a]

/-- The constant of the two-time estimate. -/
noncomputable def KK (Θ : ℝ) : ℝ := 3 + 2 * CC Θ

theorem KK_pos {Θ : ℝ} (h : 0 ≤ Θ) : 0 < KK Θ := by unfold KK; linarith [CC_pos h]

/-- Two velocities of one ray: `u_s·u_t = cos (t - s)` up to `K(Θ) (1 + D e₀)/√D`, for every start. -/
theorem two_time (h : Scaled N X V) (hN : 2 ≤ N) {Θ : ℝ} (hΘ : 0 ≤ Θ) {s t : ℝ} (hs : s ∈ Icc 0 Θ)
    (ht : t ∈ Icc 0 Θ) :
    |⟪V s, V t⟫ / N - cos (t - s)| ≤ KK Θ * (1 + N * en N (X 0) (V 0)) / √N := by
  have n0 : 0 < N := by linarith
  have s0 : 0 < √N := sqrt_pos.mpr n0
  have ss : √N ^ 2 = N := sq_sqrt n0.le
  have s1 : 1 ≤ √N := by rw [one_le_sqrt]; linarith
  have e0 := en_nonneg N (X 0) (V 0)
  obtain ⟨w, hw⟩ : ∃ w, w = N * en N (X 0) (V 0) := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; positivity
  have C0 := CC_pos hΘ
  rw [← hw]
  -- the distance to the rotation at the two times
  have key : ∀ t ∈ Icc 0 Θ, ‖V t - (cos t • V 0 - sin t • X 0)‖ ^ 2 ≤ CC Θ * (1 + w) := fun t ht => by
    have := h.near hN hΘ ht
    rw [dev, ← hw] at this
    linarith [sq_nonneg ‖X t - (cos t • X 0 + sin t • V 0)‖]
  obtain ⟨a, ha⟩ : ∃ a, a = V s - (cos s • V 0 - sin s • X 0) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = V t - (cos t • V 0 - sin t • X 0) := ⟨_, rfl⟩
  have a2 := ha ▸ key s hs
  have b2 := hb ▸ key t ht
  have na := norm_nonneg a
  have nb := norm_nonneg b
  have e1 : ⟪V s, V t⟫ = ⟪cos s • V 0 - sin s • X 0, cos t • V 0 - sin t • X 0⟫ +
      (⟪V s, b⟫ + ⟪a, V t⟫ - ⟪a, b⟫) := by
    have hs' : cos s • V 0 - sin s • X 0 = V s - a := by rw [ha]; abel
    have ht' : cos t • V 0 - sin t • X 0 = V t - b := by rw [hb]; abel
    rw [hs', ht', inner_sub_left, inner_sub_right, inner_sub_right]; ring
  have e2 : ⟪cos s • V 0 - sin s • X 0, cos t • V 0 - sin t • X 0⟫ / N =
      cos (t - s) + (sin s * sin t * (‖X 0‖ ^ 2 / N - 1) - sin (s + t) * (⟪X 0, V 0⟫ / N)) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, h.nV 0,
      real_inner_comm (X 0) (V 0), cos_sub, sin_add]
    field_simp; ring
  have g1 : |⟪V s, b⟫ + ⟪a, V t⟫ - ⟪a, b⟫| ≤ √N * (1 + 2 * (CC Θ * (1 + w))) := by
    have i1 := abs_real_inner_le_norm (V s) b
    have i2 := abs_real_inner_le_norm a (V t)
    have i3 := abs_real_inner_le_norm a b
    rw [h.norm_V] at i1 i2
    have j1 := abs_sub (⟪V s, b⟫ + ⟪a, V t⟫) ⟪a, b⟫
    have j2 := abs_add_le ⟪V s, b⟫ ⟪a, V t⟫
    have k1 : ‖b‖ ≤ (1 + CC Θ * (1 + w)) / 2 := by nlinarith [sq_nonneg (‖b‖ - 1)]
    have k2 : ‖a‖ ≤ (1 + CC Θ * (1 + w)) / 2 := by nlinarith [sq_nonneg (‖a‖ - 1)]
    have k3 : ‖a‖ * ‖b‖ ≤ CC Θ * (1 + w) := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have k4 : CC Θ * (1 + w) ≤ √N * (CC Θ * (1 + w)) := le_mul_of_one_le_left (by positivity) s1
    have k5 := mul_le_mul_of_nonneg_left k1 s0.le
    have k6 := mul_le_mul_of_nonneg_left k2 s0.le
    nlinarith
  have r1 : |‖X 0‖ ^ 2 / N - 1| ≤ 1 / √N * (1 + w) := by
    refine (amgm n0 _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : N * (‖X 0‖ ^ 2 / N - 1) ^ 2 ≤ 2 * w := by
      rw [hw, en]; nlinarith [mul_nonneg n0.le (sq_nonneg (⟪X 0, V 0⟫ / N))]
    linarith
  have r2 : |⟪X 0, V 0⟫ / N| ≤ 1 / √N * (1 + w) := by
    refine (amgm n0 _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : N * (⟪X 0, V 0⟫ / N) ^ 2 ≤ w := by
      rw [hw, en]; nlinarith [mul_nonneg n0.le (sq_nonneg (‖X 0‖ ^ 2 / N - 1))]
    linarith
  have r3 : |sin s * sin t * (‖X 0‖ ^ 2 / N - 1) - sin (s + t) * (⟪X 0, V 0⟫ / N)| ≤
      2 * (1 / √N * (1 + w)) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have p0 : 0 ≤ 1 / √N * (1 + w) := by positivity
    have q1 : |sin s| * |sin t| ≤ 1 := mul_le_one₀ (abs_sin_le_one s) (abs_nonneg _) (abs_sin_le_one t)
    have q2 := mul_le_mul q1 r1 (abs_nonneg _) zero_le_one
    have q3 := mul_le_mul (abs_sin_le_one (s + t)) r2 (abs_nonneg _) zero_le_one
    linarith
  have e3 : ⟪V s, V t⟫ / N - cos (t - s) =
      (sin s * sin t * (‖X 0‖ ^ 2 / N - 1) - sin (s + t) * (⟪X 0, V 0⟫ / N)) +
        (⟪V s, b⟫ + ⟪a, V t⟫ - ⟪a, b⟫) / N := by
    rw [e1, add_div, e2]; ring
  rw [e3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos n0]
  have g2 : |⟪V s, b⟫ + ⟪a, V t⟫ - ⟪a, b⟫| / N ≤ 1 / √N * (1 + 2 * (CC Θ * (1 + w))) := by
    rw [div_le_iff₀ n0]
    refine g1.trans_eq ?_
    have e : 1 / √N * N = √N := by
      calc 1 / √N * N = 1 / √N * √N ^ 2 := by rw [ss]
        _ = √N := by field_simp
    calc √N * (1 + 2 * (CC Θ * (1 + w))) = 1 / √N * N * (1 + 2 * (CC Θ * (1 + w))) := by rw [e]
      _ = _ := by ring
  have fin : KK Θ * (1 + w) / √N = 2 * (1 / √N * (1 + w)) + 1 / √N * (1 + w + 2 * (CC Θ * (1 + w))) := by
    rw [KK]; ring
  rw [fin]
  have : 1 / √N * (1 + 2 * (CC Θ * (1 + w))) ≤ 1 / √N * (1 + w + 2 * (CC Θ * (1 + w))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- The displacement along the current velocity: `(X_ϑ - X₀)·V_ϑ/N = ∫₀^ϑ V_s·V_ϑ/N ds` is `sin ϑ` up to
`ϑ K(Θ) (1 + D e₀)/√D`. -/
theorem displacement (h : Scaled N X V) (hN : 2 ≤ N) {Θ : ℝ} (hΘ : 0 ≤ Θ) {ϑ : ℝ} (hϑ : ϑ ∈ Icc 0 Θ) :
    |⟪X ϑ - X 0, V ϑ⟫ / N - sin ϑ| ≤ ϑ * (KK Θ * (1 + N * en N (X 0) (V 0)) / √N) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun s => ⟪X s, V ϑ⟫ / N + sin (ϑ - s) := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : ℝ → ℝ, g' = fun s => ⟪V s, V ϑ⟫ / N - cos (ϑ - s) := ⟨_, rfl⟩
  have hd : ∀ s, HasDerivAt g (g' s) s := fun s => by
    have h1 : HasDerivAt (fun s => ⟪X s, V ϑ⟫) (⟪V s, V ϑ⟫) s := by
      have := (h.dX s).inner ℝ (hasDerivAt_const s (V ϑ))
      rwa [inner_zero_right, zero_add] at this
    have h2 : HasDerivAt (fun s => sin (ϑ - s)) (cos (ϑ - s) * -1) s :=
      ((hasDerivAt_id' s).const_sub ϑ).sin
    rw [hg, hg']
    exact ((h1.div_const N).fun_add h2).congr_deriv (by ring)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 ϑ)
    (C := KK Θ * (1 + N * en N (X 0) (V 0)) / √N)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => by
      rw [norm_eq_abs, hg']
      exact two_time h hN hΘ ⟨hx.1, hx.2.trans hϑ.2⟩ hϑ)
    (convex_Icc 0 ϑ) (left_mem_Icc.mpr hϑ.1) (right_mem_Icc.mpr hϑ.1)
  rw [norm_eq_abs, norm_eq_abs, sub_zero, abs_of_nonneg hϑ.1, hg] at this
  have e : ⟪X ϑ - X 0, V ϑ⟫ / N - sin ϑ =
      (⟪X ϑ, V ϑ⟫ / N + sin (ϑ - ϑ)) - (⟪X 0, V ϑ⟫ / N + sin (ϑ - 0)) := by
    rw [inner_sub_left, sub_self, sin_zero, sub_zero]; ring
  rw [e, mul_comm ϑ]
  exact this

end ray

/-! ### Means under `ρ₀` -/

section mean

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `E[u_t·u_0]` at the arc `t = √D ϑ`. -/
noncomputable def meanVel (ϑ : ℝ) : ℝ :=
  ∫ z, ⟪((flow (G E) (√(dm E) * ϑ) z).2 : E), (z.2 : E)⟫ ∂rho (L0 : E → ℝ)

/-- `D^{-1/2} E[(x_t - x_0)·u_t]` at the arc `t = √D ϑ`. -/
noncomputable def meanDisp (ϑ : ℝ) : ℝ :=
  1 / √(dm E) * ∫ z, ⟪(flow (G E) (√(dm E) * ϑ) z).1 - z.1, ((flow (G E) (√(dm E) * ϑ) z).2 : E)⟫
    ∂rho (L0 : E → ℝ)

variable {E}

theorem measurable_parts (t : ℝ) :
    Measurable (fun z : Phase E => (flow (G E) t z).1) ∧
      Measurable (fun z : Phase E => ((flow (G E) t z).2 : E)) := by
  have m := measurable_flow_right (F := G E) lip_G t
  exact ⟨m.fst, m.snd.subtype_val⟩

theorem vel_rate (hD : 2 ≤ Module.finrank ℝ E) {Θ : ℝ} (hΘ : 0 ≤ Θ) {ϑ : ℝ} (hϑ : ϑ ∈ Icc 0 Θ) :
    |meanVel E ϑ - cos ϑ| ≤ 3 * KK Θ / √(dm E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have N2 := two_le_dm hD
  have n0 : 0 < dm E := by linarith
  have s0 : 0 < √(dm E) := sqrt_pos.mpr n0
  have ss : √(dm E) * √(dm E) = dm E := mul_self_sqrt n0.le
  obtain ⟨is, ms⟩ := mean_st (E := E)
  obtain ⟨m1, m2⟩ := measurable_parts (E := E) (√(dm E) * ϑ)
  have pw : ∀ z : Phase E, |⟪((flow (G E) (√(dm E) * ϑ) z).2 : E), (z.2 : E)⟫ - cos ϑ| ≤
      KK Θ / √(dm E) * (1 + st z) := fun z => by
    have t := two_time (scaled hD z) N2 hΘ (left_mem_Icc.mpr hΘ) hϑ
    rw [st_eq, sub_zero, (start_eq z).2, vel, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm] at t
    have e : √(dm E) * (√(dm E) * ⟪((flow (G E) (√(dm E) * ϑ) z).2 : E), (z.2 : E)⟫) / dm E =
        ⟪((flow (G E) (√(dm E) * ϑ) z).2 : E), (z.2 : E)⟫ := by
      rw [← mul_assoc, ss]; field_simp
    rw [e] at t
    exact t.trans_eq (by ring)
  have ib : Integrable (fun z : Phase E => KK Θ / √(dm E) * (1 + st z)) (rho L0) :=
    ((integrable_const 1).add is).const_mul _
  have mi : Measurable fun z : Phase E => ⟪((flow (G E) (√(dm E) * ϑ) z).2 : E), (z.2 : E)⟫ :=
    m2.inner (measurable_snd.subtype_val)
  have i1 : Integrable (fun z : Phase E => ⟪((flow (G E) (√(dm E) * ϑ) z).2 : E), (z.2 : E)⟫) (rho L0) :=
    (integrable_const (1 : ℝ)).mono' mi.aestronglyMeasurable (.of_forall fun z => by
      have := abs_real_inner_le_norm ((flow (G E) (√(dm E) * ϑ) z).2 : E) (z.2 : E)
      rwa [norm_dir, norm_dir, mul_one] at this)
  have e : meanVel E ϑ - cos ϑ =
      ∫ z, (⟪((flow (G E) (√(dm E) * ϑ) z).2 : E), (z.2 : E)⟫ - cos ϑ) ∂rho (L0 : E → ℝ) := by
    rw [integral_sub i1 (integrable_const _), integral_const, probReal_univ, one_smul]; rfl
  rw [e, ← norm_eq_abs]
  refine (norm_integral_le_of_norm_le ib (.of_forall pw)).trans_eq ?_
  have s1 := integral_add (integrable_const (μ := rho (L0 : E → ℝ)) (1 : ℝ)) is
  rw [integral_const_mul, s1, integral_const, probReal_univ, ms]
  simp; ring

theorem disp_rate (hD : 2 ≤ Module.finrank ℝ E) {Θ : ℝ} (hΘ : 0 ≤ Θ) {ϑ : ℝ} (hϑ : ϑ ∈ Icc 0 Θ) :
    |meanDisp E ϑ - sin ϑ| ≤ ϑ * (3 * KK Θ / √(dm E)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have N2 := two_le_dm hD
  have n0 : 0 < dm E := by linarith
  have s0 : 0 < √(dm E) := sqrt_pos.mpr n0
  have ss : √(dm E) * √(dm E) = dm E := mul_self_sqrt n0.le
  obtain ⟨is, ms⟩ := mean_st (E := E)
  obtain ⟨m1, m2⟩ := measurable_parts (E := E) (√(dm E) * ϑ)
  set f : Phase E → ℝ := fun z =>
    ⟪(flow (G E) (√(dm E) * ϑ) z).1 - z.1, ((flow (G E) (√(dm E) * ϑ) z).2 : E)⟫ with hf
  have pw : ∀ z : Phase E, |1 / √(dm E) * f z - sin ϑ| ≤ ϑ * (KK Θ / √(dm E)) * (1 + st z) := fun z => by
    have t := displacement (scaled hD z) N2 hΘ hϑ
    rw [st_eq, (start_eq z).1, vel, real_inner_smul_right] at t
    have e : √(dm E) * ⟪pos z ϑ - z.1, ((flow (G E) (√(dm E) * ϑ) z).2 : E)⟫ / dm E = 1 / √(dm E) * f z := by
      rw [hf, pos]
      nth_rewrite 4 [← ss]
      field_simp
    rw [e] at t
    exact t.trans_eq (by ring)
  have ib : Integrable (fun z : Phase E => ϑ * (KK Θ / √(dm E)) * (1 + st z)) (rho L0) :=
    ((integrable_const 1).add is).const_mul _
  have mf : Measurable f := (m1.sub measurable_fst).inner m2
  have i1 : Integrable (fun z => 1 / √(dm E) * f z) (rho L0) :=
    (integrable_const (|ϑ|)).mono' (mf.const_mul _).aestronglyMeasurable (.of_forall fun z => by
      have a := abs_real_inner_le_norm ((flow (G E) (√(dm E) * ϑ) z).1 - z.1)
        ((flow (G E) (√(dm E) * ϑ) z).2 : E)
      have b := disp_flow lip_G (√(dm E) * ϑ) z
      rw [norm_dir, mul_one] at a
      rw [abs_mul, abs_of_pos s0] at b
      rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / √(dm E)), one_div,
        inv_mul_le_iff₀ s0]
      exact a.trans b)
  have e : meanDisp E ϑ - sin ϑ = ∫ z, (1 / √(dm E) * f z - sin ϑ) ∂rho (L0 : E → ℝ) := by
    rw [integral_sub i1 (integrable_const _), integral_const, probReal_univ, one_smul, integral_const_mul]
    rfl
  rw [e, ← norm_eq_abs]
  refine (norm_integral_le_of_norm_le ib (.of_forall pw)).trans_eq ?_
  have s1 := integral_add (integrable_const (μ := rho (L0 : E → ℝ)) (1 : ℝ)) is
  rw [integral_const_mul, s1, integral_const, probReal_univ, ms]
  simp; ring

end mean

end RTS.LargeUturn
