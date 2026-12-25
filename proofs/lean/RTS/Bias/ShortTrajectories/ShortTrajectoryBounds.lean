import RTS.Bias.ShortTrajectories.ShortDoeblin
import RTS.Bias.RadialTargets.CleanBiasGaussian

/-!
# Short trajectories of a regular target (paper: `thm:clean-general`, regular targets)

* `word_dif`, `flow_dif`: the differences of the end points are those of a straight line up to `O(S²)`, uniformly in the number of steps.
* `flow_pos`: the end point is `x + S u + O(S²)` on bounded sets.
* `turn`: a trajectory that starts along the gradient keeps this direction for a short time, uniformly in the start.
* `inward`: from every point outside a ball a trajectory of length `S` leads inwards by a multiple of `S`.
* `unif_close`: the discrete trajectories converge to the flow uniformly on bounded sets.
* `short_flow`, `short_word`: the conditions `GapSteer.Short` hold for all short lengths, for the flow and for the discrete trajectories.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.GapInward

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasPath BiasDrift BiasErgodic BiasPot BiasGauss GapSteer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- Bounds of the field. -/
theorem fld_bd (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) : (∀ x, ‖fld (scr L) x‖ ≤ ‖scr L 0‖ + M * ‖x‖) ∧
    ∀ x y, ‖fld (scr L) x - fld (scr L) y‖ ≤ M * ‖x - y‖ := by
  have c0 : (0:ℝ) ≤ (cod E : ℝ)⁻¹ := by positivity
  have c1 := cod_inv (E := E) hD
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · unfold fld
    rw [norm_smul, Real.norm_of_nonneg c0]
    exact (mul_le_of_le_one_left (norm_nonneg _) c1).trans (h.growth x)
  · unfold fld
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg c0]
    exact (mul_le_of_le_one_left (norm_nonneg _) c1).trans (h.lip x y)

/-- The differences of the end points of the discrete trajectories. -/
theorem word_dif (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hd : dsum l = 1) {R : ℝ} (R0 : 0 ≤ R) :
    ∃ C, 0 ≤ C ∧ ∀ S : ℝ, 0 ≤ S → S ≤ 1 → ∀ K : ℕ, 0 < K → ∀ (x x' : E) (u u' : Dir E), ‖x‖ ≤ R → ‖x'‖ ≤ R →
      ‖cF L l S K (x, u) - cF L l S K (x', u') - (x - x') - S • ((u : E) - u')‖ ≤ C * S ^ 2 * (‖x - x'‖ + ‖(u : E) - u'‖) := by
  have M0 := h.M0
  have d0 := darc_nonneg l
  have k0 := karc_nonneg l
  obtain ⟨G, hG⟩ : ∃ G, G = ‖scr L 0‖ + M * (R + darc l) := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = darc l + karc l * (2 * G + M) := ⟨_, rfl⟩
  have C10 : 0 ≤ C₁ := by rw [hC₁]; positivity
  refine ⟨darc l * (C₁ * exp C₁), by positivity, fun S S0 S1 K hK x x' u u' hx hx' => ?_⟩
  have K0 : (0:ℝ) < K := by exact_mod_cast hK
  have t0 : 0 ≤ S / K := by positivity
  have KS : (K : ℝ) * (S / K * darc l) = S * darc l := by field_simp
  have KS1 : (K : ℝ) * (S / K * dsum l) = S := by rw [hd]; field_simp
  obtain ⟨e1, e2, e3⟩ := moves_ex (fun _ : Unit => G) (fun _ : Unit => M) l t0 K fun _ => ()
  rw [KS] at e2
  rw [KS1] at e3
  have e1' : ex (fun _ : Unit => G) (fun _ : Unit => M) (moves (l.map (scale (S / K))) fun _ : Fin K => ()) = S * C₁ := by
    rw [e1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hC₁]; field_simp
  have dS : S * darc l ≤ darc l := mul_le_of_le_one_left d0 S1
  have H := (run_dev (g := fun _ : Unit => fld (scr L)) (G := fun _ => G) (Λ := fun _ => M) (fun _ => G0) (fun _ => M0.le) (x₀ := 0) (ρ := R + darc l)
    (fun _ y hy => by
      rw [sub_zero] at hy
      refine ((fld_bd h hD).1 y).trans ?_
      rw [hG]; gcongr) (fun _ y y' _ _ => (fld_bd h hD).2 y y') (moves (l.map (scale (S / K))) fun _ : Fin K => ()) (x, u) (x', u')
    (by rw [sub_zero, e2]; exact add_le_add hx dS) (by rw [sub_zero, e2]; exact add_le_add hx' dS)).2.1
  rw [e2, e3, e1', (run_moves (F := fld (scr L)) (l.map (scale (S / K))) K (x, u)).1, (run_moves (F := fld (scr L)) (l.map (scale (S / K))) K (x', u')).1] at H
  have ee : exp (S * C₁) - 1 ≤ S * C₁ * exp C₁ := by
    have a := exp_sub_one (S * C₁)
    have b0 : 0 ≤ S * C₁ := by positivity
    rw [abs_of_nonneg b0] at a
    refine (le_abs_self _).trans (a.trans ?_)
    have : exp (S * C₁) ≤ exp C₁ := exp_le_exp.mpr (mul_le_of_le_one_left C10 S1)
    gcongr
  refine (show _ ≤ _ from H).trans ?_
  have N0 : 0 ≤ ‖x - x'‖ + ‖(u : E) - u'‖ := by positivity
  calc S * darc l * ((exp (S * C₁) - 1) * (‖x - x'‖ + ‖(u : E) - u'‖)) ≤ S * darc l * (S * C₁ * exp C₁ * (‖x - x'‖ + ‖(u : E) - u'‖)) := by gcongr
    _ = _ := by ring

/-- The differences of the end points of the flow. -/
theorem flow_dif (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {R : ℝ} (R0 : 0 ≤ R) :
    ∃ C, 0 ≤ C ∧ ∀ S : ℝ, 0 < S → S ≤ 1 → ∀ (x x' : E) (u u' : Dir E), ‖x‖ ≤ R → ‖x'‖ ≤ R →
      ‖(fl L S (x, u)).1 - (fl L S (x', u')).1 - (x - x') - S • ((u : E) - u')‖ ≤ C * S ^ 2 * (‖x - x'‖ + ‖(u : E) - u'‖) := by
  obtain ⟨C, C0, H⟩ := word_dif h hD DKD_sums.1 R0
  refine ⟨C, C0, fun S S0 S1 x x' u u' hx hx' => ?_⟩
  have t : ∀ z : Phase E, Tendsto (fun K : ℕ => cF L (DKD 1) S K z) atTop (𝓝 (fl L S z).1) := fun z =>
    (continuous_fst.tendsto _).comp (wend_tendsto h DKD_sums.1 DKD_sums.2 S0 z)
  refine le_of_tendsto ((((t (x, u)).sub (t (x', u'))).sub_const (x - x')).sub_const (S • ((u : E) - u'))).norm ?_
  filter_upwards [eventually_gt_atTop 0] with K hK using H S S0.le S1 K hK x x' u u' hx hx'

/-- The end point of the flow is `x + S u + O(S²)`. -/
theorem flow_pos (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S : ℝ} (S0 : 0 ≤ S) (S1 : S ≤ 1) (x : E) (u : Dir E) :
    ‖(fl L S (x, u)).1 - x - S • (u : E)‖ ≤ (‖scr L 0‖ + M * (‖x‖ + 1)) * S ^ 2 := by
  have M0 := h.M0
  obtain ⟨G, hG⟩ : ∃ G, G = ‖scr L 0‖ + M * (‖x‖ + 1) := ⟨_, rfl⟩
  have r := isRay_flow (fld_lip h) (x, u)
  have z0 := flow_zero (fld_lip h) (x, u)
  have b1 : ∀ t ∈ Icc 0 S, ‖tang (fld (scr L) (fl L t (x, u)).1) (fl L t (x, u)).2‖ ≤ G := fun t ht => by
    refine (norm_tang_le _ (norm_dir _)).trans (((fld_bd h hD).1 _).trans ?_)
    have := norm_flow_le (fld_lip h) t (x, u)
    rw [abs_of_nonneg ht.1] at this
    rw [hG]
    have : ‖(fl L t (x, u)).1‖ ≤ ‖x‖ + 1 := this.trans (by linarith [ht.2, S1])
    gcongr
  have b2 : ∀ t ∈ Icc 0 S, ‖((fl L t (x, u)).2 : E) - u‖ ≤ G * S := fun t ht => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => ((fl L t (x, u)).2 : E)) (C := G) (s := Icc 0 S)
      (fun s _ => (r s).2.hasDerivWithinAt) b1 (convex_Icc 0 S) (left_mem_Icc.mpr S0) ht
    have e0 : ((fl L 0 (x, u)).2 : E) = u := by unfold fl; rw [z0]
    rw [e0, sub_zero, Real.norm_of_nonneg ht.1] at this
    have G0 : 0 ≤ G := by rw [hG]; positivity
    exact this.trans (by gcongr; exact ht.2)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => (fl L t (x, u)).1 - t • (u : E)) (C := G * S) (s := Icc 0 S)
    (fun s _ => ((r s).1.sub (((hasDerivAt_id s).smul_const (u : E)))).hasDerivWithinAt) (fun s hs => by rw [one_smul]; exact b2 s hs) (convex_Icc 0 S)
    (left_mem_Icc.mpr S0) (right_mem_Icc.mpr S0)
  have e0 : (fl L 0 (x, u)).1 = x := by unfold fl; rw [z0]
  rw [e0, zero_smul, sub_zero, sub_zero, Real.norm_of_nonneg S0] at this
  rw [← hG]
  calc _ = ‖(fl L S (x, u)).1 - S • (u : E) - x‖ := by congr 1; abel
    _ ≤ G * S * S := this
    _ = _ := by ring

/-- A trajectory that starts along the field keeps this direction. -/
theorem turn (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {x : E} {e : Dir E} {n₀ : ℝ} (n0 : 0 ≤ n₀) (he : fld (scr L) x = n₀ • (e : E)) {t : ℝ}
    (t0 : 0 ≤ t) (t1 : t ≤ 1) : ‖((fl L t (x, e)).2 : E) - e‖ ^ 2 ≤ 4 * M * t := by
  have M0 := h.M0
  have r := isRay_flow (fld_lip h) (x, e)
  have z0 := flow_zero (fld_lip h) (x, e)
  have ne : ⟪(e : E), (e : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir, one_pow]
  have key : ∀ s ∈ Ioo 0 t, 0 ≤ ⟪tang (fld (scr L) (fl L s (x, e)).1) (fl L s (x, e)).2, (e : E)⟫ + 2 * M := fun s hs => by
    obtain ⟨d, hdd⟩ : ∃ d, d = fld (scr L) (fl L s (x, e)).1 - n₀ • (e : E) := ⟨_, rfl⟩
    have hf : fld (scr L) (fl L s (x, e)).1 = n₀ • (e : E) + d := by rw [hdd]; abel
    have dn : ‖d‖ ≤ M := by
      rw [hdd, ← he]
      refine ((fld_bd h hD).2 _ _).trans ?_
      have := disp_flow (fld_lip h) s (x, e)
      rw [abs_of_pos hs.1] at this
      calc M * ‖(fl L s (x, e)).1 - x‖ ≤ M * 1 := by gcongr; exact this.trans (by linarith [hs.2])
        _ = M := mul_one M
    obtain ⟨v, hv⟩ : ∃ v : Dir E, v = (fl L s (x, e)).2 := ⟨_, rfl⟩
    rw [← hv, hf]
    have w1 : ⟪(v : E), (e : E)⟫ ^ 2 ≤ 1 := by
      have := abs_real_inner_le_norm (v : E) (e : E)
      rw [norm_dir, norm_dir, one_mul] at this
      exact (sq_le_one_iff_abs_le_one _).mpr this
    have a1 : |⟪d, (e : E)⟫| ≤ M := by
      have := abs_real_inner_le_norm d (e : E); rw [norm_dir, mul_one] at this; exact this.trans dn
    have a2 : |⟪(v : E), d⟫| ≤ M := by
      have := abs_real_inner_le_norm (v : E) d; rw [norm_dir, one_mul] at this; exact this.trans dn
    have a3 : |⟪(v : E), (e : E)⟫| ≤ 1 := by
      have := abs_real_inner_le_norm (v : E) (e : E); rwa [norm_dir, norm_dir, one_mul] at this
    have a4 : |⟪(v : E), d⟫ * ⟪(v : E), (e : E)⟫| ≤ M := by
      rw [abs_mul]; calc _ ≤ M * 1 := mul_le_mul a2 a3 (abs_nonneg _) M0.le
        _ = M := mul_one M
    have ev : ⟪tang (n₀ • (e : E) + d) (v : E), (e : E)⟫ = n₀ * (1 - ⟪(v : E), (e : E)⟫ ^ 2) + ⟪d, (e : E)⟫ - ⟪(v : E), d⟫ * ⟪(v : E), (e : E)⟫ := by
      unfold tang
      rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, inner_add_right, inner_smul_right, ne]
      simp only [RCLike.conj_to_real]; ring
    rw [ev]
    have := mul_nonneg n0 (sub_nonneg.mpr w1)
    linarith [(abs_le.mp a1).1, (abs_le.mp a4).2]
  have dg : ∀ s, HasDerivAt (fun s => ⟪((fl L s (x, e)).2 : E), (e : E)⟫ + 2 * M * s) (⟪tang (fld (scr L) (fl L s (x, e)).1) (fl L s (x, e)).2, (e : E)⟫ + 2 * M) s :=
    fun s => by
      have a := (r s).2.inner ℝ (hasDerivAt_const s (e : E))
      have b := (hasDerivAt_id s).const_mul (2 * M)
      refine (a.add b).congr_deriv ?_
      simp only [inner_zero_right, zero_add, mul_one]; rfl
  have mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (f := fun s => ⟪((fl L s (x, e)).2 : E), (e : E)⟫ + 2 * M * s)
    (fun s _ => (dg s).continuousAt.continuousWithinAt) (fun s _ => (dg s).differentiableAt.differentiableWithinAt) (fun s hs => by
      rw [interior_Icc] at hs; rw [(dg s).deriv]; exact key s hs)
  have mm := mono (left_mem_Icc.mpr t0) (right_mem_Icc.mpr t0) t0
  have e0 : ((fl L 0 (x, e)).2 : E) = e := by unfold fl; rw [z0]
  simp only [e0, ne, mul_zero, add_zero] at mm
  rw [norm_sub_sq_real, norm_dir, norm_dir]; linarith

/-- Outside a ball a trajectory of every short length leads inwards. -/
theorem inward (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) : ∃ r₀ S₀ μ : ℝ, 1 ≤ r₀ ∧ 0 < S₀ ∧ S₀ ≤ 1 ∧ 0 < μ ∧ μ ≤ 1 / 4 ∧ ∀ S, 0 < S → S ≤ S₀ →
    ∀ x : E, r₀ ≤ ‖x‖ → ∃ e : Dir E, ‖(fl L S (x, e)).1‖ ≤ ‖x‖ - μ * S := by
  have m0 := h.m0
  have M0 := h.M0
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = min 1 (m / (4 * M)) := ⟨_, rfl⟩
  have μ0 : 0 < μ := by rw [hμ]; positivity
  have μ1 : μ ≤ 1 := by rw [hμ]; exact min_le_left _ _
  have μ2 : μ ≤ m / (4 * M) := by rw [hμ]; exact min_le_right _ _
  obtain ⟨r₀, hr⟩ : ∃ r₀, r₀ = max (max 1 (4 * b / m)) (max (‖scr L 0‖ / M) (2 / μ)) := ⟨_, rfl⟩
  have r1 : 1 ≤ r₀ := by rw [hr]; exact (le_max_left _ _).trans (le_max_left _ _)
  have r2 : 4 * b / m ≤ r₀ := by rw [hr]; exact (le_max_right _ _).trans (le_max_left _ _)
  have r3 : ‖scr L 0‖ / M ≤ r₀ := by rw [hr]; exact (le_max_left _ _).trans (le_max_right _ _)
  have r4 : 2 / μ ≤ r₀ := by rw [hr]; exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨r₀, min 1 (μ ^ 2 / (16 * M)), μ / 4, r1, by positivity, min_le_left _ _, by positivity, by linarith, fun S S0 hS x hx => ?_⟩
  have S1 : S ≤ 1 := hS.trans (min_le_left _ _)
  have S2 : 16 * M * S ≤ μ ^ 2 := by
    have := hS.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have x0 : 0 < ‖x‖ := by linarith
  obtain ⟨f1, f2⟩ := far h (r1.trans hx) (by have := r2.trans hx; rwa [div_le_iff₀ m0] at this) (by have := r3.trans hx; rwa [div_le_iff₀ M0] at this) μ0 μ2
  have sn : 0 < ‖scr L x‖ := lt_of_lt_of_le (by positivity) f1
  let e : Dir E := ⟨‖scr L x‖⁻¹ • scr L x, by simp [norm_smul, inv_mul_cancel₀ sn.ne']⟩
  have he : fld (scr L) x = ((cod E : ℝ)⁻¹ * ‖scr L x‖) • (e : E) := by
    change (cod E : ℝ)⁻¹ • scr L x = ((cod E : ℝ)⁻¹ * ‖scr L x‖) • (‖scr L x‖⁻¹ • scr L x)
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ sn.ne', mul_one]
  have f2' : ⟪x, (e : E)⟫ ≤ -(μ * ‖x‖) := f2
  refine ⟨e, ?_⟩
  have r := isRay_flow (fld_lip h) (x, e)
  have z0 := flow_zero (fld_lip h) (x, e)
  have b1 : ∀ s ∈ Ioo 0 S, ⟪x, ((fl L s (x, e)).2 : E)⟫ ≤ -(μ / 2 * ‖x‖) := fun s hs => by
    have t := turn h hD (by positivity) he hs.1.le (hs.2.le.trans S1)
    have t2 : ‖((fl L s (x, e)).2 : E) - e‖ ≤ μ / 2 := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      nlinarith [hs.2, hs.1]
    have cs := (abs_le.mp (abs_real_inner_le_norm x (((fl L s (x, e)).2 : E) - e))).2
    rw [inner_sub_right] at cs
    have : ‖x‖ * ‖((fl L s (x, e)).2 : E) - e‖ ≤ ‖x‖ * (μ / 2) := by gcongr
    linarith
  have dg : ∀ s, HasDerivAt (fun s => ⟪x, (fl L s (x, e)).1⟫) ⟪x, ((fl L s (x, e)).2 : E)⟫ s := fun s => by
    have a := (hasDerivAt_const s x).inner ℝ (r s).1
    refine a.congr_deriv ?_
    simp only [inner_zero_left, add_zero]; rfl
  have mv := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 S) (f := fun s => ⟪x, (fl L s (x, e)).1⟫) (C := -(μ / 2 * ‖x‖))
    (fun s _ => (dg s).continuousAt.continuousWithinAt) (fun s _ => (dg s).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [interior_Icc] at hs; rw [(dg s).deriv]; exact b1 s hs) 0 (left_mem_Icc.mpr S0.le) S (right_mem_Icc.mpr S0.le) S0.le
  have e0 : (fl L 0 (x, e)).1 = x := by unfold fl; rw [z0]
  simp only [e0, sub_zero] at mv
  have ds : ‖(fl L S (x, e)).1 - x‖ ≤ S := by have := disp_flow (fld_lip h) S (x, e); rwa [abs_of_pos S0] at this
  have r5 : 2 ≤ μ * ‖x‖ := by have := r4.trans hx; rw [div_le_iff₀ μ0] at this; linarith
  refine abs_le_of_sq_le_sq' ?_ (by nlinarith) |>.2
  have ex : ‖(fl L S (x, e)).1‖ ^ 2 = ‖(fl L S (x, e)).1 - x‖ ^ 2 + 2 * ⟪x, (fl L S (x, e)).1⟫ - ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]; ring
  have xx : ⟪x, x⟫ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  rw [xx] at mv
  have ds2 : ‖(fl L S (x, e)).1 - x‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ds 2
  rw [ex]
  nlinarith [mul_le_mul_of_nonneg_left r5 S0.le, sq_nonneg (μ * S)]

/-- The discrete trajectories converge to the flow, uniformly on bounded sets. -/
theorem unif_close (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hd : dsum l = 1) (hk : ksum l = 1) {S B ϵ : ℝ} (S0 : 0 < S)
    (S1 : S ≤ 1) (B0 : 0 ≤ B) (ϵ0 : 0 < ϵ) : ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K ≥ K₀, ∀ (x : E) (u : Dir E), ‖x‖ ≤ B → ‖cF L l S K (x, u) - (fl L S (x, u)).1‖ ≤ ϵ := by
  obtain ⟨C₁, C10, H₁⟩ := word_dif h hD hd B0
  obtain ⟨C₂, C20, H₂⟩ := flow_dif h hD B0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 1 + C₁ + C₂ := ⟨_, rfl⟩
  have L0 : 0 < Λ := by rw [hΛ]; positivity
  have lip : ∀ (p p' x x' : E) (u u' : Dir E) (C : ℝ), 0 ≤ C → C ≤ C₁ + C₂ → ‖p - p' - (x - x') - S • ((u : E) - u')‖ ≤ C * S ^ 2 * (‖x - x'‖ + ‖(u : E) - u'‖) →
      ‖p - p'‖ ≤ Λ * (‖x - x'‖ + ‖(u : E) - u'‖) := fun p p' x x' u u' C C0 hC H => by
    have n : ‖p - p'‖ ≤ ‖p - p' - (x - x') - S • ((u : E) - u')‖ + ‖x - x'‖ + ‖S • ((u : E) - u')‖ := by
      calc ‖p - p'‖ = ‖(p - p' - (x - x') - S • ((u : E) - u')) + (x - x') + S • ((u : E) - u')‖ := by congr 1; abel
        _ ≤ _ := norm_add₃_le
    rw [norm_smul, Real.norm_of_nonneg S0.le] at n
    have q0 := norm_nonneg (x - x')
    have q1 := norm_nonneg ((u : E) - u')
    have s2 : S ^ 2 ≤ 1 := pow_le_one₀ S0.le S1
    have a1 : C * S ^ 2 * (‖x - x'‖ + ‖(u : E) - u'‖) ≤ (C₁ + C₂) * 1 * (‖x - x'‖ + ‖(u : E) - u'‖) := by gcongr
    have a2 : S * ‖(u : E) - u'‖ ≤ 1 * ‖(u : E) - u'‖ := by gcongr
    rw [hΛ]; nlinarith
  obtain ⟨t, tZ, ft, ht⟩ := finite_cover_balls_of_compact ((isCompact_closedBall (0 : E) B).prod (isCompact_univ (X := Dir E))) (show 0 < ϵ / (6 * Λ) by positivity)
  have ev : ∀ᶠ K : ℕ in atTop, ∀ p ∈ t, ‖cF L l S K p - (fl L S p).1‖ ≤ ϵ / 3 := by
    refine (ft.eventually_all).mpr fun p _ => ?_
    have := ((continuous_fst.tendsto _).comp (wend_tendsto h hd hk S0 p))
    have := (tendsto_iff_norm_sub_tendsto_zero.mp this).eventually (ge_mem_nhds (show (0:ℝ) < ϵ / 3 by positivity))
    exact this
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (ev.and (eventually_gt_atTop 0))
  refine ⟨K₀, (hK₀ K₀ le_rfl).2, fun K hK x u hx => ?_⟩
  obtain ⟨hp, K0⟩ := hK₀ K hK
  obtain ⟨p, pt, hpx⟩ := mem_iUnion₂.mp (ht (show (x, u) ∈ _ from ⟨by simpa using hx, mem_univ _⟩))
  have pB : ‖p.1‖ ≤ B := by simpa using (tZ pt).1
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, Subtype.dist_eq, dist_eq_norm] at hpx
  have d : ‖x - p.1‖ + ‖(u : E) - p.2‖ ≤ ϵ / (3 * Λ) := by
    have : ϵ / (3 * Λ) = ϵ / (6 * Λ) + ϵ / (6 * Λ) := by field_simp; norm_num
    rw [this]; exact add_le_add hpx.1.le hpx.2.le
  have e : Λ * (ϵ / (3 * Λ)) = ϵ / 3 := by field_simp
  have l1 := (lip _ _ _ _ _ _ C₁ C10 (by linarith) (H₁ S S0.le S1 K K0 x p.1 u p.2 hx pB)).trans (mul_le_mul_of_nonneg_left d L0.le)
  have l2 := (lip _ _ _ _ _ _ C₂ C20 (by linarith) (H₂ S S0 S1 x p.1 u p.2 hx pB)).trans (mul_le_mul_of_nonneg_left d L0.le)
  rw [e] at l1 l2
  have l3 := hp p pt
  have split : cF L l S K (x, u) - (fl L S (x, u)).1 = (cF L l S K (x, u) - cF L l S K (p.1, p.2)) + (cF L l S K p - (fl L S p).1) + ((fl L S (p.1, p.2)).1 - (fl L S (x, u)).1) := by
    simp only [Prod.mk.eta]; abel
  rw [split]
  refine norm_add₃_le.trans ?_
  rw [norm_sub_rev (fl L S (p.1, p.2)).1]
  linarith

section
variable [Nontrivial E]

/-- The bounds of the flow and of the discrete trajectories for short lengths. -/
theorem core (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hd : dsum l = 1) {κ : ℝ} (κ0 : 0 < κ) :
    ∃ S₀, 0 < S₀ ∧ S₀ ≤ 1 ∧ ∀ s₁, 0 < s₁ → ∀ r, 0 ≤ r → ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ ∀ S, s₁ ≤ S → S ≤ S₀ →
      (∀ (x : E) (u : Dir E), ‖x‖ ≤ 4 * S → ‖(fl L S (x, u)).1 - x - S • (u : E)‖ ≤ κ / 2 * S) ∧
      (∀ (x x' : E) (u u' : Dir E), ‖x‖ ≤ 4 * S → ‖x'‖ ≤ 4 * S →
        ‖(fl L S (x, u)).1 - (fl L S (x', u')).1 - (x - x') - S • ((u : E) - u')‖ ≤ κ * (‖x - x'‖ + S * ‖(u : E) - u'‖)) ∧
      (∀ K : ℕ, 0 < K → ∀ (x x' : E) (u u' : Dir E), ‖x‖ ≤ 4 * S → ‖x'‖ ≤ 4 * S →
        ‖cF L l S K (x, u) - cF L l S K (x', u') - (x - x') - S • ((u : E) - u')‖ ≤ κ * (‖x - x'‖ + S * ‖(u : E) - u'‖)) ∧
      ∀ x : E, ‖x‖ ≤ r → ∃ u₀ : Dir E, ∀ u : Dir E, ‖(u : E) - u₀‖ ≤ δ → ‖(fl L S (x, u)).1‖ ≤ max (9 / 8 * S) (‖x‖ - 2 * η) := by
  have M0 := h.M0
  obtain ⟨r₀, S', μ, r1, S0', S1', μ0, μ1, inw⟩ := inward h hD
  obtain ⟨C₁, C10, H₁⟩ := word_dif h hD hd (show (0:ℝ) ≤ 4 by norm_num)
  obtain ⟨C₂, C20, H₂⟩ := flow_dif h hD (show (0:ℝ) ≤ 4 by norm_num)
  obtain ⟨G₄, hG₄⟩ : ∃ G₄, G₄ = ‖scr L 0‖ + M * (4 + 1) := ⟨_, rfl⟩
  obtain ⟨G₀, hG₀⟩ : ∃ G₀, G₀ = ‖scr L 0‖ + M * (r₀ + 1) := ⟨_, rfl⟩
  have G40 : 0 < G₄ := by rw [hG₄]; positivity
  have G00 : 0 < G₀ := by rw [hG₀]; positivity
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = min (min S' (κ / (2 * G₄))) (min (1 / (16 * G₀)) (κ / (C₁ + C₂ + 1))) := ⟨_, rfl⟩
  have b1 : S₀ ≤ S' := by rw [hS₀]; exact (min_le_left _ _).trans (min_le_left _ _)
  have b2 : S₀ ≤ κ / (2 * G₄) := by rw [hS₀]; exact (min_le_left _ _).trans (min_le_right _ _)
  have b3 : S₀ ≤ 1 / (16 * G₀) := by rw [hS₀]; exact (min_le_right _ _).trans (min_le_left _ _)
  have b4 : S₀ ≤ κ / (C₁ + C₂ + 1) := by rw [hS₀]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨S₀, by rw [hS₀]; positivity, b1.trans S1', fun s₁ s0 r hr => ?_⟩
  obtain ⟨C₃, C30, H₃⟩ := flow_dif h hD hr
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (1 / 16) (μ * s₁ / (4 * (1 + C₃))) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have d1 : δ ≤ 1 / 16 := by rw [hδ]; exact min_le_left _ _
  have d2 : (1 + C₃) * δ ≤ μ * s₁ / 4 := by
    have : δ ≤ μ * s₁ / (4 * (1 + C₃)) := by rw [hδ]; exact min_le_right _ _
    calc (1 + C₃) * δ ≤ (1 + C₃) * (μ * s₁ / (4 * (1 + C₃))) := by gcongr
      _ = _ := by field_simp
  refine ⟨μ * s₁ / 4, δ, by positivity, δ0, fun S hs hS => ?_⟩
  have S0 : 0 < S := by linarith
  have S1 : S ≤ 1 := hS.trans (b1.trans S1')
  have q1 : G₄ * S ≤ κ / 2 := by
    have := hS.trans b2; rw [le_div_iff₀ (by positivity)] at this; linarith
  have q2 : G₀ * S ≤ 1 / 16 := by
    have := hS.trans b3; rw [le_div_iff₀ (by positivity)] at this; linarith
  have q3 : (C₁ + C₂ + 1) * S ≤ κ := by
    have := hS.trans b4; rw [le_div_iff₀ (by positivity)] at this; linarith
  have small : ∀ C, 0 ≤ C → C ≤ C₁ + C₂ → ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → C * S ^ 2 * (a + c) ≤ κ * (a + S * c) := fun C C0 hC a c a0 c0 => by
    have w1 : C * S ≤ κ := by nlinarith
    have w2 : C * S ^ 2 ≤ κ := by nlinarith [mul_nonneg C0 S0.le]
    have w3 : C * S ^ 2 * a ≤ κ * a := by gcongr
    have w4 : C * S ^ 2 * c ≤ κ * (S * c) := by
      calc C * S ^ 2 * c = C * S * (S * c) := by ring
        _ ≤ _ := by gcongr
    linarith
  refine ⟨fun x u hx => ?_, fun x x' u u' hx hx' => ?_, fun K hK x x' u u' hx hx' => ?_, fun x hx => ?_⟩
  · refine (flow_pos h hD S0.le S1 x u).trans ?_
    have : ‖scr L 0‖ + M * (‖x‖ + 1) ≤ G₄ := by rw [hG₄]; gcongr; linarith
    calc _ ≤ G₄ * S ^ 2 := by gcongr
      _ = G₄ * S * S := by ring
      _ ≤ _ := by gcongr
  · exact (H₂ S S0 S1 x x' u u' (by linarith) (by linarith)).trans (small C₂ C20 (by linarith) _ _ (norm_nonneg _) (norm_nonneg _))
  · exact (H₁ S S0.le S1 K hK x x' u u' (by linarith) (by linarith)).trans (small C₁ C10 (by linarith) _ _ (norm_nonneg _) (norm_nonneg _))
  · rcases le_total r₀ ‖x‖ with hx0 | hx0
    · obtain ⟨e, he⟩ := inw S S0 (hS.trans b1) x hx0
      refine ⟨e, fun u hu => le_max_of_le_right ?_⟩
      have l := H₃ S S0 S1 x x u e hx hx
      rw [sub_self, sub_zero, norm_zero, zero_add] at l
      have n : ‖(fl L S (x, u)).1‖ ≤ ‖(fl L S (x, e)).1‖ + ‖(fl L S (x, u)).1 - (fl L S (x, e)).1 - S • ((u : E) - e)‖ + ‖S • ((u : E) - e)‖ := by
        calc ‖(fl L S (x, u)).1‖ = ‖(fl L S (x, e)).1 + ((fl L S (x, u)).1 - (fl L S (x, e)).1 - S • ((u : E) - e)) + S • ((u : E) - e)‖ := by congr 1; abel
          _ ≤ _ := norm_add₃_le
      rw [norm_smul, Real.norm_of_nonneg S0.le] at n
      have s2 : S ^ 2 ≤ 1 := pow_le_one₀ S0.le S1
      have w1 : C₃ * S ^ 2 * ‖(u : E) - e‖ ≤ C₃ * 1 * δ := by gcongr
      have w2 : S * ‖(u : E) - e‖ ≤ 1 * δ := by gcongr
      have w3 : μ * s₁ ≤ μ * S := by gcongr
      have w4 : 0 < μ * s₁ := by positivity
      linarith
    · obtain ⟨e, he⟩ := BiasShoot.direction x
      refine ⟨-e, fun u hu => ?_⟩
      have p := flow_pos h hD S0.le S1 x u
      have g : (‖scr L 0‖ + M * (‖x‖ + 1)) * S ^ 2 ≤ 1 / 16 * S := by
        have : ‖scr L 0‖ + M * (‖x‖ + 1) ≤ G₀ := by rw [hG₀]; gcongr
        calc _ ≤ G₀ * S ^ 2 := by gcongr
          _ = G₀ * S * S := by ring
          _ ≤ _ := by gcongr
      have w : ‖x - S • (e : E)‖ = |‖x‖ - S| := by
        conv_lhs => rw [he]
        rw [← sub_smul, norm_smul, norm_dir, mul_one, Real.norm_eq_abs]
      have hu' : ‖(u : E) + e‖ ≤ δ := by
        have : (u : E) - ((-e : Dir E) : E) = u + e := by change (u : E) - (-(e : E)) = _; abel
        rwa [this] at hu
      have n : ‖(fl L S (x, u)).1‖ ≤ ‖(fl L S (x, u)).1 - x - S • (u : E)‖ + ‖x - S • (e : E)‖ + ‖S • ((u : E) + e)‖ := by
        calc ‖(fl L S (x, u)).1‖ = ‖((fl L S (x, u)).1 - x - S • (u : E)) + (x - S • (e : E)) + S • ((u : E) + e)‖ := by congr 1; module
          _ ≤ _ := norm_add₃_le
      rw [norm_smul, Real.norm_of_nonneg S0.le, w] at n
      have w2 : S * ‖(u : E) + e‖ ≤ S * (1 / 16) := by gcongr; exact hu'.trans d1
      rcases le_total S ‖x‖ with hs | hs
      · rw [abs_of_nonneg (by linarith)] at n
        refine le_max_of_le_right ?_
        have : μ * s₁ ≤ 1 / 4 * S := by gcongr
        linarith
      · rw [abs_of_nonpos (by linarith)] at n
        exact le_max_of_le_left (by linarith [norm_nonneg x])

/-- The flow has the properties `Short` for all short lengths, with common constants for lengths in a compact interval. -/
theorem short_flow (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (κ0 : 0 < κ) :
    ∃ S₀, 0 < S₀ ∧ S₀ ≤ 1 ∧ ∀ s₁, 0 < s₁ → ∀ r, 0 ≤ r → ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ ∀ S, s₁ ≤ S → S ≤ S₀ →
      Short (fun x u => (fl L S (x, u)).1) S κ r η δ := by
  obtain ⟨S₀, S0, S1, H⟩ := core h hD DKD_sums.1 κ0
  refine ⟨S₀, S0, S1, fun s₁ s0 r hr => ?_⟩
  obtain ⟨η, δ, η0, δ0, H'⟩ := H s₁ s0 r hr
  refine ⟨η, δ, η0, δ0, fun S hs hS => ?_⟩
  obtain ⟨a1, a2, -, a4⟩ := H' S hs hS
  have S0' : 0 < S := by linarith
  refine ⟨meas_fend h S, fun x u hx => (a1 x u hx).trans (by nlinarith), a2, fun x hx => ?_⟩
  obtain ⟨u₀, hu⟩ := a4 x hx
  exact ⟨u₀, fun u h' => (hu u h').trans (max_le_max (by linarith) (by linarith))⟩

/-- The discrete trajectories have the properties `Short` for all short lengths and all large numbers of steps, with common constants. -/
theorem short_word (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hd : dsum l = 1) (hk : ksum l = 1) {κ : ℝ} (κ0 : 0 < κ) :
    ∃ S₀, 0 < S₀ ∧ S₀ ≤ 1 ∧ ∀ S, 0 < S → S ≤ S₀ → ∀ r, 0 ≤ r → ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K ≥ K₀,
      Short (fun x u => cF L l S K (x, u)) S κ r η δ := by
  obtain ⟨S₀, S0, S1, H⟩ := core h hD hd κ0
  refine ⟨S₀, S0, S1, fun S s0 hS r hr => ?_⟩
  obtain ⟨η, δ, η0, δ0, H'⟩ := H S s0 r hr
  obtain ⟨a1, a2, a3, a4⟩ := H' S le_rfl hS
  obtain ⟨K₀, K00, hK₀⟩ := unif_close h hD hd hk (B := max (4 * S) r) (ϵ := min (κ / 2 * S) (min (1 / 8 * S) η)) s0 (hS.trans S1) (le_max_of_le_right hr) (by positivity)
  refine ⟨η, δ, η0, δ0, K₀, K00, fun K hK => ?_⟩
  refine ⟨meas_cF h l S K, fun x u hx => ?_, a3 K (by omega), fun x hx => ?_⟩
  · have c := (hK₀ K hK x u (hx.trans (le_max_left _ _))).trans (min_le_left _ _)
    calc ‖cF L l S K (x, u) - x - S • (u : E)‖ = ‖(cF L l S K (x, u) - (fl L S (x, u)).1) + ((fl L S (x, u)).1 - x - S • (u : E))‖ := by congr 1; abel
      _ ≤ κ / 2 * S + κ / 2 * S := (norm_add_le _ _).trans (add_le_add c (a1 x u hx))
      _ = κ * S := by ring
  · obtain ⟨u₀, hu⟩ := a4 x hx
    refine ⟨u₀, fun u h' => ?_⟩
    have c := hK₀ K hK x u (hx.trans (le_max_right _ _))
    have c1 := (c.trans (min_le_right _ _)).trans (min_le_left _ _)
    have c2 := (c.trans (min_le_right _ _)).trans (min_le_right _ _)
    have n := norm_le_norm_add_norm_sub' (cF L l S K (x, u)) (fl L S (x, u)).1
    rcases le_max_iff.mp (hu u h') with h1 | h1
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)

end

end RTS.GapInward
