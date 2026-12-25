import RTS.Langevin.SquareTimes.RefreshedVelocityPair
import RTS.Bias.NoisyChain.WeightedTrajectoryMean

/-!
# Refresh levels that tend to zero (paper: `thm:observable-times`(i), minorization)

For `ν² D → 0` with `ν > 0` the refresh between two kicks is a small change of the velocity pair, with a small Lipschitz constant as a
function of the noise of the first kick (`pert`). So the mean of the pairs before and after the refresh has a density that is bounded below
on every ball, as after the kick alone, on an event where the observable is bounded (`kick2_low`).
-/

open MeasureTheory Measure Real ProbabilityTheory Metric
open scoped RealInnerProductSpace ENNReal

namespace RTS.ObsSmall

open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift LimitLinear RadiusKick RadiusOsc CoordStep CoordStable ObsState ObsNoise ObsFrame
  ObsKick ObsMinor ObsRefr

section one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The length after a small refresh. -/
theorem len {u u' ξ : E} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) {ν r : ℝ} (hν : ‖ν • ξ‖ ≤ r) (hr : r ≤ 1 / 2) :
    1 / 2 ≤ ‖u + ν • ξ‖ ∧ |‖u + ν • ξ‖⁻¹ - 1| ≤ 2 * r ∧ ‖u + ν • ξ‖⁻¹ ≤ 2 ∧ |‖u + ν • ξ‖⁻¹ - ‖u' + ν • ξ‖⁻¹| ≤ 4 * ‖u - u'‖ := by
  have r0 : 0 ≤ r := (norm_nonneg _).trans hν
  have a : ∀ v : E, ‖v‖ = 1 → |‖v + ν • ξ‖ - 1| ≤ r := fun v hv => by
    rw [← hv]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [add_sub_cancel_left]; exact hν
  have b : ∀ v : E, ‖v‖ = 1 → 1 / 2 ≤ ‖v + ν • ξ‖ := fun v hv => by linarith [(abs_le.mp (a v hv)).1]
  have i : ∀ v : E, ‖v‖ = 1 → ‖v + ν • ξ‖⁻¹ ≤ 2 := fun v hv => by
    rw [inv_le_comm₀ (by linarith [b v hv]) two_pos]; linarith [b v hv]
  have p1 : 0 < ‖u + ν • ξ‖ := by linarith [b u hu]
  have p2 : 0 < ‖u' + ν • ξ‖ := by linarith [b u' hu']
  refine ⟨b u hu, ?_, i u hu, ?_⟩
  · rw [show ‖u + ν • ξ‖⁻¹ - 1 = ‖u + ν • ξ‖⁻¹ * (1 - ‖u + ν • ξ‖) by field_simp, abs_mul, abs_of_pos (inv_pos.mpr p1), abs_sub_comm]
    exact mul_le_mul (i u hu) (a u hu) (abs_nonneg _) two_pos.le
  · rw [show ‖u + ν • ξ‖⁻¹ - ‖u' + ν • ξ‖⁻¹ = ‖u + ν • ξ‖⁻¹ * ‖u' + ν • ξ‖⁻¹ * (‖u' + ν • ξ‖ - ‖u + ν • ξ‖) by field_simp, abs_mul,
      abs_of_pos (mul_pos (inv_pos.mpr p1) (inv_pos.mpr p2)), show (4 : ℝ) = 2 * 2 by norm_num]
    refine mul_le_mul (mul_le_mul (i u hu) (i u' hu') (inv_pos.mpr p2).le two_pos.le) ?_ (abs_nonneg _) (by norm_num)
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [add_sub_add_right_eq_sub, norm_sub_rev]

/-- One component. -/
theorem pert1 {l l' a a' p p' N : ℝ} (N0 : 0 ≤ N) : |l * (a + N * p) - l' * (a' + N * p') - (a - a')| ≤
    |l - 1| * |a - a'| + |l - l'| * |a'| + N * (|l| * |p - p'| + |l - l'| * |p'|) := by
  rw [show l * (a + N * p) - l' * (a' + N * p') - (a - a') =
    (l - 1) * (a - a') + (l - l') * a' + N * (l * (p - p') + (l - l') * p') by ring]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg N0]
  gcongr
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]

/-- **A small refresh** changes differences of velocity pairs by a small amount. -/
theorem pert {d R ν M : ℝ} {e ξ : E} {s s' : E × Dir E} (d0 : 0 < d) (ν0 : 0 ≤ ν) (he : ‖e‖ = 1) (hξ : ‖ξ‖ ≤ 2 * d) (hN : ν * d ≤ 1 / 4)
    (M1 : 1 ≤ M) (hX : ‖s'.1‖ ≤ M) :
    ‖(yy d R e (rf ν s ξ)).1 - (yy d R e (rf ν s' ξ)).1 - ((yy d R e s).1 - (yy d R e s').1)‖ ≤
      4 * (ν * d) * ‖(yy d R e s).1 - (yy d R e s').1‖ + 4 * ‖(s.2 : E) - s'.2‖ * ‖(yy d R e s').1‖ +
        ν * d * (4 * d * ‖s.1 - s'.1‖ + 8 * d * M * ‖(s.2 : E) - s'.2‖) := by
  have N0 : 0 ≤ ν * d := by positivity
  have hν : ‖ν • ξ‖ ≤ 2 * (ν * d) := by
    rw [norm_smul, Real.norm_of_nonneg ν0]
    calc _ ≤ ν * (2 * d) := mul_le_mul_of_nonneg_left hξ ν0
      _ = _ := by ring
  obtain ⟨l0, l1, l2, l3⟩ := len (unit_dir s.2) (unit_dir s'.2) hν (by linarith)
  obtain ⟨l0', -, -, -⟩ := len (unit_dir s'.2) (unit_dir s.2) hν (by linarith)
  have p1 : 0 < ‖(s.2 : E) + ν • ξ‖ := by linarith
  have p2 : 0 < ‖(s'.2 : E) + ν • ξ‖ := by linarith
  rw [rf_vel p1, rf_vel p2]
  obtain ⟨l, hl⟩ : ∃ l, l = ‖(s.2 : E) + ν • ξ‖⁻¹ := ⟨_, rfl⟩
  obtain ⟨l', hl'⟩ : ∃ l, l = ‖(s'.2 : E) + ν • ξ‖⁻¹ := ⟨_, rfl⟩
  have li : 0 ≤ l := by rw [hl]; positivity
  rw [← hl] at l1 l2 l3
  rw [← hl'] at l3
  rw [← hl, ← hl']
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = ‖(s.2 : E) - s'.2‖ := ⟨_, rfl⟩
  rw [← hΔ] at l3 ⊢
  have Δ0 : 0 ≤ Δ := by rw [hΔ]; exact norm_nonneg _
  have gen : ∀ (g g' : E) (a a' : ℝ), ‖g'‖ ≤ M → ‖g - g'‖ ≤ ‖s.1 - s'.1‖ → |a - a'| ≤ ‖(yy d R e s).1 - (yy d R e s').1‖ →
      |a'| ≤ ‖(yy d R e s').1‖ → |l * (a + ν * d * ⟪g, ξ⟫) - l' * (a' + ν * d * ⟪g', ξ⟫) - (a - a')| ≤
        4 * (ν * d) * ‖(yy d R e s).1 - (yy d R e s').1‖ + 4 * Δ * ‖(yy d R e s').1‖ +
          ν * d * (4 * d * ‖s.1 - s'.1‖ + 8 * d * M * Δ) := fun g g' a a' hg hgg ha ha' => by
    refine (pert1 N0).trans ?_
    have q1 : |⟪g, ξ⟫ - ⟪g', ξ⟫| ≤ ‖s.1 - s'.1‖ * (2 * d) := by
      rw [← inner_sub_left]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hgg hξ (norm_nonneg _) (norm_nonneg _))
    have q2 : |⟪g', ξ⟫| ≤ M * (2 * d) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hg hξ (norm_nonneg _) (by linarith))
    have q3 : |l| ≤ 2 := by rw [abs_of_nonneg li]; exact l2
    have t1 : |l - 1| * |a - a'| ≤ 2 * (2 * (ν * d)) * ‖(yy d R e s).1 - (yy d R e s').1‖ :=
      mul_le_mul l1 ha (abs_nonneg _) (by positivity)
    have t2 : |l - l'| * |a'| ≤ 4 * Δ * ‖(yy d R e s').1‖ := mul_le_mul l3 ha' (abs_nonneg _) (by positivity)
    have t3 : |l| * |⟪g, ξ⟫ - ⟪g', ξ⟫| ≤ 2 * (‖s.1 - s'.1‖ * (2 * d)) := mul_le_mul q3 q1 (abs_nonneg _) two_pos.le
    have t4 : |l - l'| * |⟪g', ξ⟫| ≤ 4 * Δ * (M * (2 * d)) := mul_le_mul l3 q2 (abs_nonneg _) (by positivity)
    have t5 := mul_le_mul_of_nonneg_left (add_le_add t3 t4) N0
    refine (add_le_add (add_le_add t1 t2) t5).trans (le_of_eq ?_)
    ring
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · exact gen s.1 s'.1 _ _ hX le_rfl (norm_fst_le ((yy d R e s).1 - (yy d R e s').1)) (norm_fst_le (yy d R e s').1)
  · exact gen e e _ _ (by rw [he]; exact M1) (by rw [sub_self, norm_zero]; exact norm_nonneg _)
      (norm_snd_le ((yy d R e s).1 - (yy d R e s').1)) (norm_snd_le (yy d R e s').1)

/-- The kick is a Lipschitz function of the noise. -/
theorem ks_lip [FiniteDimensional ℝ E] {h σ d κ M : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (d0 : 0 < d) (κ0 : 0 ≤ κ) (κ2 : κ ≤ 2) {s : E × Dir E} {ζ ζ' : E} (hs : ‖s.1‖ + h ≤ M)
    (hζ : ‖ζ‖ ≤ 3 * d) :
    ‖((ks h σ d κ s ζ).2 : E) - (ks h σ d κ s ζ').2‖ ≤ exp (4 * h * (M + 3 * σ)) * (2 * h * σ) / d * ‖ζ - ζ'‖ ∧
    (ks h σ d κ s ζ).1 - (ks h σ d κ s ζ').1 = (h / 2) • (((ks h σ d κ s ζ).2 : E) - (ks h σ d κ s ζ').2) ∧
    ‖(ks h σ d κ s ζ').1‖ ≤ M := by
  have u1 := unit_dir s.2
  have hm : ‖mid h s.1 s.2‖ ≤ ‖s.1‖ + h / 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, u1, mul_one, Real.norm_of_nonneg (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · change ‖(KK ((κ * h) • (-mid h s.1 s.2 + (σ / d) • ζ)) s.2 : E) - KK ((κ * h) • (-mid h s.1 s.2 + (σ / d) • ζ')) s.2‖ ≤ _
    refine (BiasExp.kick_close _ _ _).trans ?_
    have a : ‖(κ * h) • (-mid h s.1 s.2 + (σ / d) • ζ)‖ ≤ 2 * h * (M + 3 * σ) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul (mul_le_mul_of_nonneg_right κ2 h0.le) ?_ (norm_nonneg _) (by positivity)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_neg]; linarith
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc σ / d * ‖ζ‖ ≤ σ / d * (3 * d) := mul_le_mul_of_nonneg_left hζ (by positivity)
          _ = 3 * σ := by field_simp
    have b : ‖(κ * h) • (-mid h s.1 s.2 + (σ / d) • ζ) - (κ * h) • (-mid h s.1 s.2 + (σ / d) • ζ')‖ ≤ 2 * h * σ / d * ‖ζ - ζ'‖ := by
      rw [← smul_sub, add_sub_add_left_eq_sub, ← smul_sub, smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc κ * h * (σ / d) ≤ 2 * h * (σ / d) := by gcongr
        _ = _ := by ring
    calc _ ≤ exp (2 * (2 * h * (M + 3 * σ))) * (2 * h * σ / d * ‖ζ - ζ'‖) :=
          mul_le_mul (Real.exp_le_exp.mpr (by linarith)) b (norm_nonneg _) (exp_pos _).le
      _ = _ := by rw [show 2 * (2 * h * (M + 3 * σ)) = 4 * h * (M + 3 * σ) by ring]; ring
  · change mid h s.1 s.2 + (h / 2) • (dirK h σ d κ s.1 s.2 ζ : E) - (mid h s.1 s.2 + (h / 2) • (dirK h σ d κ s.1 s.2 ζ' : E)) = _
    rw [add_sub_add_left_eq_sub, ← smul_sub]; rfl
  · change ‖mid h s.1 s.2 + (h / 2) • (dirK h σ d κ s.1 s.2 ζ' : E)‖ ≤ M
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, unit_dir, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith

/-- The size of the noise with two new coordinates, and its differences. -/
theorem comb_lip {n f : E} (hn : ‖n‖ = 1) (hf : ‖f‖ = 1) (c₁ c₂ : ℝ) (ζ : E) {ρ : ℝ} {z z' : ℝ × ℝ} (hz : ‖z‖ ≤ ρ) :
    ‖comb n f c₁ c₂ ζ z‖ ≤ ‖ζ‖ + |⟪n, ζ⟫| + |⟪f, ζ⟫| + (|c₁|⁻¹ + |c₂|⁻¹) * ρ ∧
      ‖comb n f c₁ c₂ ζ z - comb n f c₁ c₂ ζ z'‖ ≤ (|c₁|⁻¹ + |c₂|⁻¹) * ‖z - z'‖ := by
  have sm : ∀ (a c : ℝ) (v : E), ‖v‖ = 1 → ‖(a / c) • v‖ = |c|⁻¹ * |a| := fun a c v hv => by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_div]; ring
  constructor
  · have z1 : |z.1| ≤ ρ := (norm_fst_le z).trans hz
    have z2 : |z.2| ≤ ρ := (norm_snd_le z).trans hz
    unfold comb
    have a1 : ‖⟪n, ζ⟫ • n‖ = |⟪n, ζ⟫| := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs]
    have a2 : ‖⟪f, ζ⟫ • f‖ = |⟪f, ζ⟫| := by rw [norm_smul, hf, mul_one, Real.norm_eq_abs]
    have b1 := norm_sub_le ζ (⟪n, ζ⟫ • n)
    have b2 := norm_sub_le (ζ - ⟪n, ζ⟫ • n) (⟪f, ζ⟫ • f)
    have b3 := norm_add_le (ζ - ⟪n, ζ⟫ • n - ⟪f, ζ⟫ • f) ((z.1 / c₁) • n)
    have b4 := norm_add_le (ζ - ⟪n, ζ⟫ • n - ⟪f, ζ⟫ • f + (z.1 / c₁) • n) ((z.2 / c₂) • f)
    rw [sm _ _ _ hn] at b3
    rw [sm _ _ _ hf] at b4
    have c1 := mul_le_mul_of_nonneg_left z1 (inv_nonneg.mpr (abs_nonneg c₁))
    have c2 := mul_le_mul_of_nonneg_left z2 (inv_nonneg.mpr (abs_nonneg c₂))
    linarith
  · have e : comb n f c₁ c₂ ζ z - comb n f c₁ c₂ ζ z' = ((z.1 - z'.1) / c₁) • n + ((z.2 - z'.2) / c₂) • f := by
      unfold comb; module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [sm _ _ _ hn, sm _ _ _ hf, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le (z - z')) (inv_nonneg.mpr (abs_nonneg _)))
      (mul_le_mul_of_nonneg_left (norm_snd_le (z - z')) (inv_nonneg.mpr (abs_nonneg _)))

end one

section meas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The scalars of the noises of the kick and of the refresh that have to be bounded. -/
noncomputable def sd (d : ℝ) (u n f e : E) (W : E → Dir E) : Fin 7 → E × E → ℝ :=
  ![fun ω => ⟪u, ω.1⟫, fun ω => ⟪n, ω.1⟫, fun ω => ⟪f, ω.1⟫, fun ω => Yn d ω.1, fun ω => Yn d ω.2, fun ω => ⟪e, ω.2⟫,
    fun ω => ⟪(W ω.1 : E), ω.2⟫]

theorem all_cons {α : Type*} {p : α → Prop} {m : ℕ} {a : α} {v : Fin m → α} (h : p a) (hv : ∀ i, p (v i)) :
    ∀ i, p (Matrix.vecCons a v i) := fun i => Fin.cases h hv i

theorem all_nil {α : Type*} {p : α → Prop} : ∀ i, p ((![] : Fin 0 → α) i) := fun i => i.elim0

theorem sd_meas (d : ℝ) (u n f e : E) {W : E → Dir E} (mW : Measurable W) (i : Fin 7) : Measurable (sd d u n f e W i) := by
  have m : ∀ v : E, Measurable fun ω : E × E => ⟪v, ω.1⟫ := fun v => measurable_const.inner measurable_fst
  have m' : Measurable fun ω : E × E => Yn d ω.1 := (measurable_Yn d).comp measurable_fst
  have m2 : Measurable fun ω : E × E => Yn d ω.2 := (measurable_Yn d).comp measurable_snd
  have m3 : Measurable fun ω : E × E => ⟪e, ω.2⟫ := measurable_const.inner measurable_snd
  have m4 : Measurable fun ω : E × E => ⟪(W ω.1 : E), ω.2⟫ := (measurable_subtype_coe.comp (mW.comp measurable_fst)).inner measurable_snd
  exact all_cons (m u) (all_cons (m n) (all_cons (m f) (all_cons m' (all_cons m2 (all_cons m3 (all_cons m4 all_nil)))))) i

/-- A bounded exponential moment. -/
def Ex (F : E × E → ℝ) : Prop := ∫⁻ ω, ENNReal.ofReal (rexp |F ω|) ∂NL E ≤ ENNReal.ofReal Ae

theorem ex_fst {v : E} (hv : ‖v‖ = 1) : Ex fun ω : E × E => ⟪v, ω.1⟫ := by
  unfold Ex
  rw [int_fst (f := fun ζ => ENNReal.ofReal (rexp |⟪v, ζ⟫|)) (by fun_prop)]; exact exp_one_inner hv

theorem ex_sq {h σ T d κ ν : ℝ} (P : Par E h σ T d κ ν) : Ex fun ω : E × E => Yn d ω.1 := by
  have mY := measurable_Yn (E := E) d
  unfold Ex
  rw [int_fst (f := fun ζ => ENNReal.ofReal (rexp |Yn d ζ|)) (by fun_prop)]; exact exp_one_sq P

theorem ex_gen {F : E × E → ℝ} (mF : Measurable F) (hF : ∀ ζ, ∫⁻ ξ, ENNReal.ofReal (rexp |F (ζ, ξ)|) ∂stdGaussian E ≤ ENNReal.ofReal Ae) :
    Ex F := by
  have m : Measurable fun ω => ENNReal.ofReal (rexp |F ω|) := (Real.measurable_exp.comp mF.abs).ennreal_ofReal
  unfold Ex
  rw [NL, lintegral_prod _ m.aemeasurable]
  refine (lintegral_mono hF).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

theorem ex_sq2 {h σ T d κ ν : ℝ} (P : Par E h σ T d κ ν) : Ex fun ω : E × E => Yn d ω.2 :=
  ex_gen ((measurable_Yn (E := E) d).comp measurable_snd) fun _ => exp_one_sq P

theorem ex_snd {v : E} (hv : ‖v‖ = 1) : Ex fun ω : E × E => ⟪v, ω.2⟫ :=
  ex_gen (measurable_const.inner measurable_snd) fun _ => exp_one_inner hv

theorem ex_dir {W : E → Dir E} (mW : Measurable W) : Ex fun ω : E × E => ⟪(W ω.1 : E), ω.2⟫ := by
  obtain ⟨V, hV⟩ : ∃ V : E → E, V = fun ζ => (W ζ : E) := ⟨_, rfl⟩
  have mV : Measurable V := by rw [hV]; exact measurable_subtype_coe.comp mW
  have nV : ∀ ζ, ‖V ζ‖ = 1 := fun ζ => by rw [hV]; exact unit_dir (W ζ)
  have m : Measurable fun ω : E × E => ⟪V ω.1, ω.2⟫ := (mV.comp measurable_fst).inner measurable_snd
  have b : ∀ ζ : E, ∫⁻ ξ, ENNReal.ofReal (rexp |⟪V ζ, ξ⟫|) ∂stdGaussian E ≤ ENNReal.ofReal Ae := fun ζ => by
    have := exp_one_inner (nV ζ)
    exact this
  have k : Ex fun ω : E × E => ⟪V ω.1, ω.2⟫ := ex_gen m b
  rw [hV] at k
  exact k

theorem sd_exp {h σ T d κ ν : ℝ} (P : Par E h σ T d κ ν) {u n f e : E} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hf : ‖f‖ = 1) (he : ‖e‖ = 1)
    {W : E → Dir E} (mW : Measurable W) : ∀ i : Fin 7, Ex (sd d u n f e W i) := by
  unfold sd
  refine all_cons (ex_fst hu) (all_cons (ex_fst hn) (all_cons (ex_fst hf) (all_cons (ex_sq P) (all_cons (ex_sq2 P) (all_cons (ex_snd he)
    (all_cons (ex_dir mW) all_nil))))))

end meas

set_option maxHeartbeats 2000000 in
/-- **The mean of the velocity pairs before and after a small refresh** has a density that is bounded below on every ball, on an event
where the observable after the refresh is bounded. -/
theorem kick2_low {h σ R : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (hR : 0 < R) (he : ee h (σ ^ 2 * h ^ 2) R 0 = -(h / 2)) (hc : cb h σ R ≠ 0)
    (C Λ : ℝ) : ∃ m D₀ δ M : ℝ, 0 < m ∧ 0 < δ ∧ ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] {T : ℝ} (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → ν * d ≤ δ → ∀ e : E, ‖e‖ = 1 → ∀ s : E × Dir E,
        ‖yy d R e s‖ ≤ C → ENNReal.ofReal m • (volume : Measure (ℝ × ℝ)).restrict (closedBall 0 Λ) ≤
          ((NL E).restrict {ω | ‖yy d R e (rf ν (ks h σ d κ s ω.1) ω.2)‖ ≤ M}).map fun ω =>
            (1 / 2 : ℝ) • (vv h σ R d κ e s ω.1 + (yy d R e (rf ν (ks h σ d κ s ω.1) ω.2)).1) := by
  obtain ⟨K, D₁, K0, D11, h1⟩ := frame hR C
  have b0 : bv h σ R * σ ≠ 0 := (mul_pos (bv_pos h0 hR hσ) hσ).ne'
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = cb h σ R := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = bv h σ R * σ := ⟨_, rfl⟩
  have c10 : c₁ ≠ 0 := by rw [hc₁]; exact hc
  have c20 : c₂ ≠ 0 := by rw [hc₂]; exact b0
  obtain ⟨M', hM'⟩ : ∃ M, M = max (max (2 * |C|) K) 36 := ⟨_, rfl⟩
  have M1 : 2 * |C| ≤ M' := by rw [hM']; exact (le_max_left _ _).trans (le_max_left _ _)
  have M2 : K ≤ M' := by rw [hM']; exact (le_max_right _ _).trans (le_max_left _ _)
  have M3 : 36 ≤ M' := by rw [hM']; exact le_max_right _ _
  obtain ⟨K₁, H⟩ := kick_close h0 hσ hR he c₁ c₂ M'
  obtain ⟨C', hC'⟩ : ∃ C', C' = |C| := ⟨_, rfl⟩
  have C0 : 0 ≤ C' := by rw [hC']; exact abs_nonneg C
  obtain ⟨MX, hMX⟩ : ∃ MX, MX = R + 2 * C' + 1 + h := ⟨_, rfl⟩
  have MX1 : 1 ≤ MX := by rw [hMX]; linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * |K₁| + 9 * MX := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 * (Q + |Λ|) := ⟨_, rfl⟩
  have ρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  obtain ⟨D₂, D21, h2⟩ := H ρ (1 / 8) (by norm_num)
  obtain ⟨i, hi⟩ : ∃ i, i = |c₁|⁻¹ + |c₂|⁻¹ := ⟨_, rfl⟩
  have i0 : 0 ≤ i := by rw [hi]; positivity
  obtain ⟨KL, hKL⟩ : ∃ KL, KL = exp (4 * h * (MX + 3 * σ)) * (2 * h * σ) * i := ⟨_, rfl⟩
  have KL0 : 0 ≤ KL := by rw [hKL]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = |K₁| + 9 / 8 * ρ := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = 5 + KL * (2 * h + 8 * MX) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  obtain ⟨m, m0, hm⟩ := gg_low c10 c20 ρ
  refine ⟨m / 8, max D₁ (max D₂ (max (72 + i * ρ) (32 * KL * A))), min (1 / 4) (1 / (8 * q)),
    max (2 * |K₁| + 18 * MX + 11 / 8 * ρ) (C' + h / 2 * (C' + A)), by positivity, by positivity, ?_⟩
  intro E _ _ _ _ _ T d κ ν P hd hν e he1 s hs
  have hd1 := (le_max_left _ _).trans hd
  have hd := (le_max_right _ _).trans hd
  have hd2 := (le_max_left _ _).trans hd
  have hd := (le_max_right _ _).trans hd
  have hd3 := (le_max_left _ _).trans hd
  have hd4 := (le_max_right _ _).trans hd
  have hE : 2 ≤ Module.finrank ℝ E := by have := P.h16; omega
  obtain ⟨n, f, w, r, F⟩ := h1 hE d hd1 e he1 s hs
  have F' : Fr d M' e s n f w r := { F with wK := F.wK.trans M2, eK := F.eK.trans M2, rK := F.rK.trans M2 }
  have d0 : 0 < d := by linarith [P.d4]
  have ν0 := P.hν
  have N0 : 0 ≤ ν * d := by positivity
  have N1 : ν * d ≤ 1 / 4 := hν.trans (min_le_left _ _)
  have N2 : ν * d * q ≤ 1 / 8 := by
    have := hν.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨k1, k2⟩ := P.k1
  have κ2 : κ ≤ 2 := by
    have : 2 / d ≤ 1 := by rw [div_le_one d0]; linarith [P.d4]
    linarith [(abs_le.mp k2).2]
  have kM : |d * (κ - 1)| ≤ M' := by
    rw [abs_mul, abs_of_pos d0]
    have : d * |κ - 1| ≤ d * (2 / d) := mul_le_mul_of_nonneg_left k2 d0.le
    rw [mul_div_cancel₀ _ d0.ne'] at this
    linarith
  have hsC : ‖yy d R e s‖ ≤ C' := hs.trans ((le_abs_self C).trans hC'.symm.le)
  have sX : ‖s.1‖ + h ≤ MX := by
    obtain ⟨-, -, b3, -⟩ := yy_bound d0 hsC
    have a1 : |‖s.1‖ ^ 2 - R| ≤ 2 * C' := by
      rw [abs_mul, abs_of_pos d0] at b3
      have := mul_le_mul_of_nonneg_right (by linarith [P.d4] : (1 : ℝ) ≤ d) (abs_nonneg (‖s.1‖ ^ 2 - R))
      linarith
    have a2 := (abs_le.mp a1).2
    rw [hMX]; nlinarith [sq_nonneg (‖s.1‖ - 1), norm_nonneg s.1]
  have my := yy_meas (E := E) d R e
  have mk := ks_meas (E := E) h σ d κ
  have mr := rf_meas (E := E) ν
  have mks : Measurable fun ω : E × E => ks h σ d κ s ω.1 := mk.comp (measurable_const.prodMk measurable_fst)
  have mY : Measurable fun ω : E × E => yy d R e (rf ν (ks h σ d κ s ω.1) ω.2) := my.comp (mr.comp (mks.prodMk measurable_snd))
  have mv1 : Measurable fun ω : E × E => vv h σ R d κ e s ω.1 := (vv_meas h σ R d κ e).comp (measurable_const.prodMk measurable_fst)
  have mv2 : Measurable fun ω : E × E => (yy d R e (rf ν (ks h σ d κ s ω.1) ω.2)).1 := measurable_fst.comp mY
  have mF : Measurable fun ω : E × E => (1 / 2 : ℝ) • (vv h σ R d κ e s ω.1 + (yy d R e (rf ν (ks h σ d κ s ω.1) ω.2)).1) :=
    (mv1.add mv2).const_smul (1 / 2 : ℝ)
  -- the direction of the position after the kick with zero coordinates
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : E → E, X₀ = fun ζ => (ks h σ d κ s (comb n f c₁ c₂ ζ 0)).1 := ⟨_, rfl⟩
  have mX₀ : Measurable X₀ := by
    rw [hX₀]
    exact measurable_fst.comp (mk.comp (measurable_const.prodMk ((comb_meas n f c₁ c₂).comp (measurable_id.prodMk measurable_const))))
  obtain ⟨Wd, hWd⟩ : ∃ Wd : E → Dir E, Wd = fun ζ => nrm s.2 (X₀ ζ) := ⟨_, rfl⟩
  have mW : Measurable Wd := by rw [hWd]; exact StepMoments.measurable_nrm.comp (measurable_const.prodMk mX₀)
  have hW : ∀ ζ, X₀ ζ = ‖X₀ ζ‖ • (Wd ζ : E) := fun ζ => by
    by_cases h : X₀ ζ = 0
    · rw [h, norm_zero, zero_smul]
    · rw [hWd]
      change _ = ‖X₀ ζ‖ • (nrm s.2 (X₀ ζ) : E)
      rw [nrm_coe h, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]
  have G := good (P := NL E) Finset.univ (sd_meas d (s.2 : E) n f e mW) (fun i _ => sd_exp P (unit_dir s.2) F.hn F.hf he1 mW i)
    (t := 36) (t_ok (by simp))
  have mG : MeasurableSet {ω : E × E | ∀ i ∈ Finset.univ, |sd d (s.2 : E) n f e Wd i ω| ≤ 36} := by
    have : {ω : E × E | ∀ i ∈ Finset.univ, |sd d (s.2 : E) n f e Wd i ω| ≤ 36} = ⋂ i, {ω | |sd d (s.2 : E) n f e Wd i ω| ≤ 36} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_le (sd_meas d (s.2 : E) n f e mW i).abs measurable_const
  obtain ⟨MB, hMB⟩ : ∃ MB, MB = max (2 * |K₁| + 18 * MX + 11 / 8 * ρ) (C' + h / 2 * (C' + A)) := ⟨_, rfl⟩
  rw [← hMB]
  have mB : MeasurableSet {ω : E × E | ‖yy d R e (rf ν (ks h σ d κ s ω.1) ω.2)‖ ≤ MB} := measurableSet_le mY.norm measurable_const
  refine Measure.le_iff.mpr fun S mS => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply mS, Measure.map_apply mF mS, Measure.restrict_apply (mF mS)]
  refine spread (N₂ := stdGaussian E) F.hn F.hf F.nf c10 c20 (ρ := ρ) (Λ := Λ) m0 hm mF mB mG G (fun p hp => ?_) mS
  obtain ⟨ζ, ξ⟩ := p
  have hp' : ∀ i, |sd d (s.2 : E) n f e Wd i (ζ, ξ)| ≤ 36 := fun i => hp i (Finset.mem_univ i)
  have p1 : |⟪(s.2 : E), ζ⟫| ≤ 36 := hp' 0
  have p2 : |⟪n, ζ⟫| ≤ 36 := hp' 1
  have p3 : |⟪f, ζ⟫| ≤ 36 := hp' 2
  have p4 : |Yn d ζ| ≤ 36 := hp' 3
  have p5 : |Yn d ξ| ≤ 36 := hp' 4
  have p6 : |⟪e, ξ⟫| ≤ 36 := hp' 5
  have p7 : |⟪(Wd ζ : E), ξ⟫| ≤ 36 := hp' 6
  have d72 : 72 ≤ d := by have : 0 ≤ i * ρ := by positivity
                          linarith
  have nb : ∀ x : E, |Yn d x| ≤ 36 → ‖x‖ ≤ 2 * d := fun x hx => by
    have a1 : ‖x‖ ^ 2 = d ^ 2 + d * Yn d x := by unfold Yn; field_simp; ring
    have a2 : d * Yn d x ≤ d * 36 := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 d0.le
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  have nζ := nb ζ p4
  have nξ := nb ξ p5
  obtain ⟨a1, a2⟩ := h2 d κ hd2 (by linarith) kM e s n f w r F' (by linarith) ζ (p1.trans M3) (p2.trans M3) (p3.trans M3) (p4.trans M3)
  -- names for the pairs
  obtain ⟨a, ha⟩ : ∃ a : ℝ × ℝ → ℝ × ℝ, a = fun z => vv h σ R d κ e s (comb n f c₁ c₂ ζ z) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ × ℝ → ℝ × ℝ, Z = fun z => (yy d R e (rf ν (ks h σ d κ s (comb n f c₁ c₂ ζ z)) ξ)).1 := ⟨_, rfl⟩
  have a10 : ‖a 0‖ ≤ |K₁| := by rw [ha]; exact a1.trans (le_abs_self _)
  have a20 : ∀ z z', ‖z‖ ≤ ρ → ‖z'‖ ≤ ρ → ‖a z - a z' - (z - z')‖ ≤ 1 / 8 * ‖z - z'‖ := fun z z' hz hz' => by
    have := a2 z z' hz hz'
    rw [← hc₁, ← hc₂, div_self c10, div_self c20, one_mul, one_mul] at this
    rw [ha]; exact this
  have a30 : ∀ z z', ‖z‖ ≤ ρ → ‖z'‖ ≤ ρ → ‖a z - a z'‖ ≤ 9 / 8 * ‖z - z'‖ := fun z z' hz hz' => by
    have t := norm_add_le (a z - a z' - (z - z')) (z - z')
    rw [sub_add_cancel] at t
    linarith [a20 z z' hz hz']
  have z0 : ‖(0 : ℝ × ℝ)‖ ≤ ρ := by rw [norm_zero]; exact ρ0
  have a40 : ∀ z, ‖z‖ ≤ ρ → ‖a z‖ ≤ A := fun z hz => by
    have t := norm_add_le (a z - a 0) (a 0)
    have t2 := a30 z 0 hz z0
    rw [sub_add_cancel] at t
    rw [sub_zero] at t2
    rw [hA]; linarith
  have Zp : ∀ z z', ‖z‖ ≤ ρ → ‖z'‖ ≤ ρ → ‖Z z - Z z' - (a z - a z')‖ ≤ 1 / 4 * ‖z - z'‖ := fun z z' hz hz' => by
    obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = ‖z - z'‖ := ⟨_, rfl⟩
    have Δ0 : 0 ≤ Δ := by rw [hΔ]; exact norm_nonneg _
    obtain ⟨c1, c2⟩ := comb_lip F.hn F.hf c₁ c₂ ζ (z' := z') hz
    rw [← hi] at c1 c2
    obtain ⟨l1, l2, l3⟩ := ks_lip (ζ' := comb n f c₁ c₂ ζ z') h0 hσ d0 (by linarith) κ2 sX (c1.trans (by linarith) : _ ≤ 3 * d)
    have pe := pert (R := R) (e := e) (ξ := ξ) (s := ks h σ d κ s (comb n f c₁ c₂ ζ z)) (s' := ks h σ d κ s (comb n f c₁ c₂ ζ z')) d0 ν0 he1 nξ N1
      MX1 l3
    obtain ⟨u, hu⟩ : ∃ u, u = ‖((ks h σ d κ s (comb n f c₁ c₂ ζ z)).2 : E) - (ks h σ d κ s (comb n f c₁ c₂ ζ z')).2‖ := ⟨_, rfl⟩
    rw [l2, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ h / 2), ← hu] at pe
    rw [← hu] at l1
    have u0 : 0 ≤ u := by rw [hu]; exact norm_nonneg _
    have u1 : d * u ≤ KL * Δ := by
      have : u ≤ exp (4 * h * (MX + 3 * σ)) * (2 * h * σ) / d * (i * Δ) := by
        rw [hΔ]; exact l1.trans (mul_le_mul_of_nonneg_left c2 (by positivity))
      calc d * u ≤ d * (exp (4 * h * (MX + 3 * σ)) * (2 * h * σ) / d * (i * Δ)) := mul_le_mul_of_nonneg_left this d0.le
        _ = _ := by rw [hKL]; field_simp
    have pa : ‖Z z - Z z' - (a z - a z')‖ ≤ 4 * (ν * d) * ‖a z - a z'‖ + 4 * u * ‖a z'‖ + ν * d * (4 * d * (h / 2 * u) + 8 * d * MX * u) := by
      rw [hZ, ha]; exact pe
    have t1 : 4 * (ν * d) * ‖a z - a z'‖ ≤ ν * d * 5 * Δ := by
      have := mul_le_mul_of_nonneg_left (a30 z z' hz hz') (by positivity : 0 ≤ 4 * (ν * d))
      rw [← hΔ] at this
      have : 0 ≤ ν * d * Δ := by positivity
      linarith
    have t2 : 4 * u * ‖a z'‖ ≤ 1 / 8 * Δ := by
      have b1 : 4 * u * ‖a z'‖ ≤ 4 * u * A := mul_le_mul_of_nonneg_left (a40 z' hz') (by positivity)
      have b2 : 32 * KL * A * u ≤ d * u := mul_le_mul_of_nonneg_right hd4 u0
      have b3 : 32 * KL * (4 * u * A) ≤ 4 * (KL * Δ) := by nlinarith
      rcases KL0.eq_or_lt with hk | hk
      · have : u = 0 := by
          rw [← hk, zero_mul] at u1
          exact le_antisymm (by nlinarith) u0
        rw [this]; simp only [mul_zero, zero_mul]; positivity
      · have : KL * (8 * (4 * u * A)) ≤ KL * Δ := by linarith
        have := le_of_mul_le_mul_left this hk
        linarith
    have t3 : ν * d * (4 * d * (h / 2 * u) + 8 * d * MX * u) ≤ ν * d * (KL * (2 * h + 8 * MX)) * Δ := by
      have : 4 * d * (h / 2 * u) + 8 * d * MX * u = (2 * h + 8 * MX) * (d * u) := by ring
      rw [this, mul_assoc (ν * d)]
      refine mul_le_mul_of_nonneg_left ?_ N0
      calc _ ≤ (2 * h + 8 * MX) * (KL * Δ) := mul_le_mul_of_nonneg_left u1 (by positivity)
        _ = _ := by ring
    have t4 : ν * d * 5 * Δ + ν * d * (KL * (2 * h + 8 * MX)) * Δ ≤ 1 / 8 * Δ := by
      have : ν * d * 5 * Δ + ν * d * (KL * (2 * h + 8 * MX)) * Δ = ν * d * q * Δ := by rw [hq]; ring
      rw [this]; exact mul_le_mul_of_nonneg_right N2 Δ0
    rw [← hΔ]
    linarith
  -- the value at zero
  have Z0 : ‖Z 0‖ ≤ 2 * |K₁| + 18 * MX := by
    obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = ks h σ d κ s (comb n f c₁ c₂ ζ 0) := ⟨_, rfl⟩
    have hν' : ‖ν • ξ‖ ≤ 2 * (ν * d) := by
      rw [norm_smul, Real.norm_of_nonneg ν0]
      calc _ ≤ ν * (2 * d) := mul_le_mul_of_nonneg_left nξ ν0
        _ = _ := by ring
    obtain ⟨l0, -, l2, -⟩ := len (unit_dir s₁.2) (unit_dir s₁.2) hν' (by linarith)
    have pp : 0 < ‖(s₁.2 : E) + ν • ξ‖ := by linarith
    have X1 : |⟪s₁.1, ξ⟫| ≤ MX * 36 := by
      have e1 : s₁.1 = X₀ ζ := by rw [hs₁, hX₀]
      have e2 : ‖X₀ ζ‖ ≤ MX := by
        obtain ⟨c1, -⟩ := comb_lip F.hn F.hf c₁ c₂ ζ (z' := 0) z0
        rw [← hi] at c1
        rw [← e1, hs₁]
        exact (ks_lip (ζ' := comb n f c₁ c₂ ζ 0) h0 hσ d0 (by linarith) κ2 sX (c1.trans (by linarith) : _ ≤ 3 * d)).2.2
      rw [e1, hW ζ, real_inner_smul_left, abs_mul, abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul e2 p7 (abs_nonneg _) (by linarith)
    have a11 : ‖(yy d R e s₁).1‖ ≤ |K₁| := by rw [hs₁]; rw [ha] at a10; exact a10
    have e3 : Z 0 = (yy d R e (rf ν s₁ ξ)).1 := by rw [hZ, hs₁]
    rw [e3, rf_vel pp, Prod.norm_def]
    have li : 0 ≤ ‖(s₁.2 : E) + ν • ξ‖⁻¹ := by positivity
    have gen : ∀ x y : ℝ, |x| ≤ |K₁| → |y| ≤ MX * 36 → |‖(s₁.2 : E) + ν • ξ‖⁻¹ * (x + ν * d * y)| ≤ 2 * |K₁| + 18 * MX := fun x y hx hy => by
      rw [abs_mul, abs_of_nonneg li]
      have b1 : |x + ν * d * y| ≤ |K₁| + 1 / 4 * (MX * 36) := by
        refine (abs_add_le _ _).trans (add_le_add hx ?_)
        rw [abs_mul, abs_of_nonneg N0]
        exact mul_le_mul N1 hy (abs_nonneg _) (by norm_num)
      calc _ ≤ 2 * (|K₁| + 1 / 4 * (MX * 36)) := mul_le_mul l2 b1 (abs_nonneg _) two_pos.le
        _ = _ := by ring
    refine max_le ?_ ?_
    · exact gen _ _ ((norm_fst_le (yy d R e s₁).1).trans a11) X1
    · exact gen _ _ ((norm_snd_le (yy d R e s₁).1).trans a11) (p6.trans (by linarith))
  have Z1 : ∀ z, ‖z‖ ≤ ρ → ‖Z z‖ ≤ 2 * |K₁| + 18 * MX + 11 / 8 * ρ := fun z hz => by
    have t1 := Zp z 0 hz z0
    have t2 := a30 z 0 hz z0
    rw [sub_zero] at t1 t2
    have t3 := norm_add_le (Z z - Z 0 - (a z - a 0)) (a z - a 0)
    have t4 := norm_add_le (Z z - Z 0) (Z 0)
    rw [sub_add_cancel] at t3 t4
    linarith
  refine ⟨fun z hz => ?_, fun z hz z' hz' => ?_, ?_⟩
  · change ‖yy d R e (rf ν (ks h σ d κ s (comb n f c₁ c₂ ζ z)) ξ)‖ ≤ MB
    rw [Prod.norm_def, hMB]
    refine max_le_max ?_ ?_
    · have := Z1 z hz; rw [hZ] at this; exact this
    · rw [ObsRefr.rf_pos, yy_ks]
      have t := a40 z hz
      rw [ha] at t
      refine (norm_add_le _ _).trans (add_le_add ((norm_snd_le _).trans hsC) ?_)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ((norm_fst_le _).trans hsC) t)) (by positivity)
  · have e1 : (1 / 2 : ℝ) • (a z + Z z) - (1 / 2 : ℝ) • (a z' + Z z') - (z - z') =
        (a z - a z' - (z - z')) + (1 / 2 : ℝ) • (Z z - Z z' - (a z - a z')) := by module
    have t := norm_add_le (a z - a z' - (z - z')) ((1 / 2 : ℝ) • (Z z - Z z' - (a z - a z')))
    rw [← e1, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at t
    have t1 := a20 z z' hz hz'
    have t2 := Zp z z' hz hz'
    have t3 : ‖(1 / 2 : ℝ) • (a z + Z z) - (1 / 2 : ℝ) • (a z' + Z z') - (z - z')‖ ≤ 1 / 2 * ‖z - z'‖ := by
      linarith [norm_nonneg (z - z')]
    rw [ha, hZ] at t3; exact t3
  · have t := norm_add_le (a 0) (Z 0)
    have t3 : ‖(1 / 2 : ℝ) • (a 0 + Z 0)‖ + Λ ≤ ρ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hρ, hQ]
      linarith [le_abs_self Λ, abs_nonneg K₁]
    rw [ha, hZ] at t3; exact t3

end RTS.ObsSmall
