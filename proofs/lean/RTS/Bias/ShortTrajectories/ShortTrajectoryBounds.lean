import RTS.Bias.ShortTrajectories.ShortDoeblin
import RTS.Bias.RadialTargets.CleanBiasGaussian

/-!
# Short trajectories of a regular target (paper: `thm:clean-general`, regular targets)

* `word_dif`, `flow_dif`: the differences of the end points are those of a straight line up to `O(S²)`, uniformly in the number of steps.
* `unif_close`: the discrete trajectories converge to the flow uniformly on bounded sets.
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

end RTS.GapInward
