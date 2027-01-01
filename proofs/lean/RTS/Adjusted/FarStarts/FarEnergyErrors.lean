import RTS.Adjusted.FarStarts.FarTrajectories

/-!
# Energy errors far from the mode (paper: `prop:f-far`)

`Al s` is the filter of the states with a large score whose direction is close to the one of the score. Every DKD and every KDK
step maps it to itself, and its energy error is at most `τ + o(1)` there. `Cone s η` is the filter of the states with a large
score and a direction whose cosine `α` with the score is at least `-1 + η`. A KDK step maps it to `Al s`, with an energy error
of at most `τ + (D-1) log ((1 + α)/2) + o(1)`, where the logarithm comes from the normalizer of the first kick (`cone_lk`). The
energy error of a DKD step tends to infinity if the cosine is also at most `1 - η`.
-/

open Real Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.FarWord

open Sampler FarStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `L` has the score `s` with Lipschitz constant `M`, and `τ` bounds the errors of the trapezoidal rule and of the midpoint
rule for the change of `L` in one step of size `h`. -/
structure Far (L : E → ℝ) (s : E → E) (M h τ : ℝ) : Prop where
  h0 : 0 < h
  M0 : 0 ≤ M
  lip : ∀ x y, ‖s x - s y‖ ≤ M * ‖x - y‖
  trap : ∀ (x : E) (u : Dir E), |L (x + h • (u : E)) - L x + h / 2 * ⟪(u : E), s x + s (x + h • (u : E))⟫| ≤ τ
  mid : ∀ (x : E) (u u' : Dir E), |L (x + (h / 2) • (u : E) + (h / 2) • (u' : E)) - L x +
    h / 2 * ⟪(u : E) + u', s (x + (h / 2) • (u : E))⟫| ≤ τ

/-- The distance of the direction from the one of the score. -/
noncomputable def al (s : E → E) (z : Phase E) : ℝ := ‖s z.1‖ - ⟪(z.2 : E), s z.1⟫

/-- States with a large score. -/
def Big (s : E → E) : Filter (Phase E) := comap (fun z => ‖s z.1‖) atTop

/-- States with a large score and an aligned direction. -/
noncomputable def Al (s : E → E) : Filter (Phase E) := Big s ⊓ comap (al s) (𝓝 0)

/-- States with a large score and a cosine of at least `-1 + η`. -/
def Cone (s : E → E) (η : ℝ) : Filter (Phase E) := Big s ⊓ 𝓟 {z | (-1 + η) * ‖s z.1‖ ≤ ⟪(z.2 : E), s z.1⟫}

/-- The direction of the score. -/
noncomputable def sh (s : E → E) (x : E) : E := ‖s x‖⁻¹ • s x

variable {s : E → E} {n a η r : ℝ}

theorem al_nonneg (z : Phase E) : 0 ≤ al s z := by
  have := (abs_le.mp (inner_le (s z.1) z.2)).2
  unfold al; linarith

theorem big_tendsto : Tendsto (fun z : Phase E => ‖s z.1‖) (Big s) atTop := tendsto_comap

theorem al_big : Tendsto (fun z : Phase E => ‖s z.1‖) (Al s) atTop := big_tendsto.mono_left inf_le_left

theorem al_tendsto : Tendsto (al s) (Al s) (𝓝 0) := tendsto_comap.mono_left inf_le_right

theorem cone_big : Tendsto (fun z : Phase E => ‖s z.1‖) (Cone s η) atTop := big_tendsto.mono_left inf_le_left

theorem to_al {F : Filter (Phase E)} {f : Phase E → Phase E} (h1 : Tendsto (fun z => ‖s (f z).1‖) F atTop)
    (h2 : Tendsto (fun z => al s (f z)) F (𝓝 0)) : Tendsto f F (Al s) :=
  tendsto_inf.mpr ⟨tendsto_comap_iff.mpr h1, tendsto_comap_iff.mpr h2⟩

/-- A move by a bounded distance keeps the score large. -/
theorem big_move {F : Filter (Phase E)} (hF : Tendsto (fun z : Phase E => ‖s z.1‖) F atTop) {d : Phase E → E}
    (hd : ∀ z, ‖s (d z) - s z.1‖ ≤ r) : Tendsto (fun z => ‖s (d z)‖) F atTop := by
  refine tendsto_atTop_mono (fun z => ?_) (tendsto_atTop_add_const_right F (-r) hF)
  have := norm_sub_norm_le (s z.1) (s (d z))
  rw [norm_sub_rev] at this
  linarith [hd z]

theorem div_big {F : Filter (Phase E)} (hF : Tendsto (fun z : Phase E => ‖s z.1‖) F atTop) (c : ℝ) :
    Tendsto (fun z => c / ‖s z.1‖) F (𝓝 0) := tendsto_const_nhds.div_atTop hF

/-- A drift keeps aligned states aligned. -/
theorem al_drift {d : Phase E → E} (hd : ∀ z, ‖s (d z) - s z.1‖ ≤ r) :
    Tendsto (fun z => (d z, z.2)) (Al s) (Al s) := by
  refine to_al (big_move al_big hd) ?_
  have l1 : Tendsto (fun z : Phase E => 8 * al s z + 4 * r ^ 2 / ‖s z.1‖) (Al s) (𝓝 0) := by
    simpa using (al_tendsto.const_mul 8).add (div_big al_big (4 * r ^ 2))
  refine squeeze_zero' (.of_forall fun z => al_nonneg _) ?_ l1
  filter_upwards [al_big.eventually_ge_atTop (2 * r), al_big.eventually_ge_atTop 2,
    al_tendsto.eventually (gt_mem_nhds (zero_lt_one' ℝ))] with z a1 a2 a3
  exact drift_al z.2 (hd z) a1 (by linarith) (by unfold al at a3; linarith)

/-- A kick keeps aligned states aligned. -/
theorem al_kick (n0 : 0 < n) (a0 : 0 < a) : Tendsto (fun z : Phase E => (z.1, kk n a (s z.1) z.2)) (Al s) (Al s) := by
  refine to_al al_big (squeeze_zero (fun z => al_nonneg _) (fun z => ?_) al_tendsto)
  have := kk_mono n0 a0 (s z.1) z.2
  simp only [al]; linarith

/-- A kick aligns the states of the cone. -/
theorem cone_kick (n0 : 0 < n) (a0 : 0 < a) (η0 : 0 < η) :
    Tendsto (fun z : Phase E => (z.1, kk n a (s z.1) z.2)) (Cone s η) (Al s) := by
  refine to_al cone_big ?_
  have l1 : Tendsto (fun t : ℝ => 4 / η * (t * exp (-(2 * a / n * t)))) atTop (𝓝 0) := by
    have c0 : 0 < 2 * a / n := by positivity
    have := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop c0)
    have h2 := (this.const_mul (4 / η / (2 * a / n)))
    rw [mul_zero] at h2
    refine h2.congr fun t => ?_
    simp only [Function.comp, pow_one, id]
    field_simp
  refine squeeze_zero' (.of_forall fun z => al_nonneg _) ?_ (l1.comp cone_big)
  filter_upwards [cone_big.eventually_gt_atTop 0, mem_inf_of_right (mem_principal_self _)] with z a1 a2
  exact kk_al n0 a0 (norm_pos_iff.mp a1) η0 a2

/-- Along aligned states `n log Z = a |s| + o(1)`. -/
theorem al_lk (n0 : 0 < n) (a0 : 0 < a) : Tendsto (fun z : Phase E => lk n a (s z.1) z.2 - a * ‖s z.1‖) (Al s) (𝓝 0) := by
  have l1 : Tendsto (fun z : Phase E => n * log ((2 - al s z / ‖s z.1‖) / 2)) (Al s) (𝓝 0) := by
    have h1 : Tendsto (fun z : Phase E => (2 - al s z / ‖s z.1‖) / 2) (Al s) (𝓝 1) := by
      have := ((tendsto_const_nhds (x := (2 : ℝ))).sub (al_tendsto (s := s).div_atTop al_big)).div_const 2
      simpa using this
    simpa using ((continuousAt_log one_ne_zero).tendsto.comp h1).const_mul n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l1 tendsto_const_nhds ?_ (.of_forall fun z => ?_)
  · filter_upwards [al_big.eventually_ge_atTop 1, al_tendsto.eventually (gt_mem_nhds (zero_lt_one' ℝ))] with z a1 a2
    have p : 0 < ‖s z.1‖ := by linarith
    have b : al s z / ‖s z.1‖ < 2 := by rw [div_lt_iff₀ p]; linarith
    have nz : s z.1 ≠ 0 := norm_pos_iff.mp p
    have := lk_ge (u := z.2) n0 a0 nz (sub_pos.mpr b) (by
      have : (-1 + (2 - al s z / ‖s z.1‖)) * ‖s z.1‖ = ‖s z.1‖ - al s z := by field_simp; ring
      rw [this]; unfold al; linarith)
    linarith
  · have := lk_le n0 a0 (s z.1) z.2
    linarith

/-- On the cone `n log Z ≤ a |σ| + n log ((1 + α)/2) + o(1)`, where `α` is the cosine with the score `σ`. -/
theorem cone_lk (n0 : 0 < n) (a0 : 0 < a) (η0 : 0 < η) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ z in Cone s η,
    lk n a (s z.1) z.2 ≤ a * ‖s z.1‖ + n * log ((1 + ⟪(z.2 : E), sh s z.1⟫) / 2) + ε := by
  have l1 : Tendsto (fun z : Phase E => n * (2 / η * exp (-(2 * (a * ‖s z.1‖ / n))))) (Cone s η) (𝓝 0) := by
    have := ((cone_big (s := s) (η := η)).const_mul_atTop a0).atTop_div_const n0
    simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp (this.const_mul_atTop two_pos)).const_mul (2 / η)).const_mul n
  filter_upwards [l1.eventually (ge_mem_nhds ε0), cone_big.eventually_gt_atTop 0, mem_inf_of_right (mem_principal_self _)]
    with z a1 p a2
  obtain ⟨δ, q, hδ, d0, e0, -, q1, zp, e, -⟩ := kick_eq n0 a0 (norm_pos_iff.mp p) z.2
  have hq : η ≤ 1 + q := by
    have : (-1 + η) * ‖s z.1‖ ≤ q * ‖s z.1‖ := e0 ▸ a2
    linarith [le_of_mul_le_mul_right this p]
  have eq : ⟪(z.2 : E), sh s z.1⟫ = q := by rw [sh, inner_smul_right, ← e0]; field_simp
  have r0 : 0 < (1 + q) / 2 := by linarith
  have up : cosh δ + q * sinh δ ≤ exp δ * ((1 + q) / 2) * exp (2 / η * exp (-(2 * δ))) := by
    have e1 : cosh δ + q * sinh δ = exp δ * ((1 + q) / 2 + (1 - q) / 2 * exp (-(2 * δ))) := by
      have : exp δ * exp (-(2 * δ)) = exp (-δ) := by rw [← exp_add]; congr 1; ring
      rw [cosh_eq, sinh_eq]; linear_combination (-(1 - q) / 2) * this
    rw [e1, mul_assoc]
    gcongr
    calc (1 + q) / 2 + (1 - q) / 2 * exp (-(2 * δ)) ≤ (1 + q) / 2 + (1 + q) / η * exp (-(2 * δ)) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
          exact (show (1 - q) / 2 ≤ 1 by linarith).trans ((one_le_div η0).mpr hq)
      _ = (1 + q) / 2 * (2 / η * exp (-(2 * δ)) + 1) := by field_simp; ring
      _ ≤ _ := by gcongr; exact add_one_le_exp _
  have lg := log_le_log zp up
  rw [log_mul (by positivity) (exp_ne_zero _), log_mul (exp_ne_zero _) r0.ne', log_exp, log_exp] at lg
  rw [e, eq]
  calc n * log (cosh δ + q * sinh δ) ≤ n * (δ + log ((1 + q) / 2) + 2 / η * exp (-(2 * δ))) := by gcongr
    _ = a * ‖s z.1‖ + n * log ((1 + q) / 2) + n * (2 / η * exp (-(2 * δ))) := by rw [hδ]; field_simp
    _ ≤ _ := by rw [hδ]; gcongr

/-- The direction is close to the one of the score. -/
theorem al_dir : Tendsto (fun z : Phase E => (z.2 : E) - sh s z.1) (Al s) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have l1 : Tendsto (fun z : Phase E => √(2 * (al s z / ‖s z.1‖))) (Al s) (𝓝 0) := by
    have := (continuous_sqrt.tendsto _).comp ((al_tendsto (s := s).div_atTop al_big).const_mul 2)
    rwa [mul_zero, sqrt_zero] at this
  refine squeeze_zero' (.of_forall fun z => norm_nonneg _) ?_ l1
  filter_upwards [al_big.eventually_gt_atTop 0] with z a1
  refine le_sqrt_of_sq_le (le_of_eq ?_)
  have uu : ⟪(z.2 : E), (z.2 : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, dir_norm]; norm_num
  have ss : ⟪s z.1, s z.1⟫ = ‖s z.1‖ ^ 2 := real_inner_self_eq_norm_sq _
  rw [← real_inner_self_eq_norm_sq, sh]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, uu, ss, RCLike.conj_to_real,
    real_inner_comm (z.2 : E) (s z.1), al]
  field_simp; ring

/-- The direction of the score changes little in a bounded move. -/
theorem sh_move {F : Filter (Phase E)} (hF : Tendsto (fun z : Phase E => ‖s z.1‖) F atTop) {d : Phase E → E}
    (hd : ∀ z, ‖s (d z) - s z.1‖ ≤ r) : Tendsto (fun z => sh s (d z) - sh s z.1) F (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have l1 := div_big hF (2 * r)
  refine squeeze_zero' (.of_forall fun z => norm_nonneg _) ?_ l1
  filter_upwards [hF.eventually_gt_atTop 0, (big_move hF hd).eventually_gt_atTop 0] with z a1 a2
  have e : sh s (d z) - sh s z.1 = ‖s z.1‖⁻¹ • ((s (d z) - s z.1) + ((‖s z.1‖ - ‖s (d z)‖) * ‖s (d z)‖⁻¹) • s (d z)) := by
    simp only [sh, smul_add, smul_sub, smul_smul]
    match_scalars <;> field_simp <;> ring
  rw [e, norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) a1.le
  rw [norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc, inv_mul_cancel₀ a2.ne', mul_one, Real.norm_eq_abs, abs_sub_comm]
  linarith [hd z, abs_norm_sub_norm_le (s (d z)) (s z.1)]

end RTS.FarWord
