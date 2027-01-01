import RTS.Paper.RayTracer.Process
import RTS.Collapse.LowRankNoise.CollapseLimitAdditions

/-!
# How long the noiseless directions keep a velocity (`thm:collapse`(iii))

This file contains a step of the proof of the theorem in `Collapse.lean`. The limit process of small steps has errors in a subspace `V` only. For the direction
`u = v/√D` let `a = |u_V|²`, and let `ω = π_⊥^{2 c}` with `c = 1/(D - 1)`. The generator applied to `ω a` is at least `2 δ ω (1 - a)` with a number `δ > 0` if the
noise dominates the score in `V`. The mean of `ω a` cannot exceed the supremum of `ω`, so the mean of `ω (1 - a)` has a bounded integral over all times.

**Where to look.** `occupation` is this bound for every start, in the units of the archive (the unit vector `u`, and the length of the path as the time).
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

namespace RTS.Paper.RayTracer

open Sampler (Phase KK measurable_KK)
open AnisoKick (shear_KK)
open AnisoGenerator (up gen)
open AnisoCarried (bump dcut dcut_near cpt_dcut cpt_scale contDiff_dcut gen_lower)
open AnisoModes (qd)
open AnisoTransverse (wt rate contDiff_wt)
open AnisoLimitCollapse (PE ll_score)
open AnisoLimitLaw (lfst)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {V : Submodule ℝ E}

/-- The kernel of the semigroup at the time `t` is defined by the means of the test functions. -/
theorem PE_semi {c τ r : ℝ} {sd : V → V} (hd : LocallyLipschitz sd) {sn : Vᗮ → Vᗮ} (ln : LocallyLipschitz sn) (t : ℝ≥0) :
    PE hd ln r c τ t = AnisoSemigroup.semi (stdGaussian E) (AnisoGenerator.stepG KK (fun p => AnisoCollapse.score V sd sn p.1)
      (fun _ => r • V.starProjection) c τ) (t : ℝ) := rfl

/-- **The noiseless directions keep a velocity for a bounded time.** For every start `z` and every time `T` the mean of the integral of `ω |u_⊥|²` over the time
`[0, T]` exists and is at most `M/(2 δ)`, where `M` is a bound for `ω`. -/
theorem occupation {c τ r : ℝ} (hc : 0 ≤ c) {sd : V → V} (hd : LocallyLipschitz sd) {Ln : Vᗮ → ℝ} (hn : ContDiff ℝ 3 Ln) {sn : Vᗮ → Vᗮ}
    (ln : LocallyLipschitz sn) (gn : ∀ x w, fderiv ℝ Ln x w = -⟪sn x, w⟫) {M b : ℝ} (hM : ∀ x, wt V c Ln x ≤ M) (hb : ∀ x, c * ‖sd x‖ ≤ b) (z : Phase E)
    {T : ℝ} (T0 : 0 ≤ T) :
    IntervalIntegrable (fun t : ℝ => ∫ x, wt V c Ln x.1 * ‖Vᗮ.starProjection (x.2 : E)‖ ^ 2 ∂PE hd ln r c τ t.toNNReal z) volume 0 T ∧
    2 * (rate c τ r * (Module.finrank ℝ V - 3) - b) *
      ∫ t in (0 : ℝ)..T, ∫ x, wt V c Ln x.1 * ‖Vᗮ.starProjection (x.2 : E)‖ ^ 2 ∂PE hd ln r c τ t.toNNReal z ≤ M := by
  obtain ⟨θ, t1, t2, t3, t4, t5, C, C0, t6⟩ := bump (E := E)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 * (rate c τ r * (Module.finrank ℝ V - 3) - b) := ⟨_, rfl⟩
  rw [← hδ]
  have lS := (ll_score (V := V) hd ln).comp lfst
  have lK := (LocallyLipschitz.const (α := E) (r • V.starProjection)).comp (lfst (E := E))
  have H := AnisoProcess.plain_reg (measurable_KK (E := E)) shear_KK c τ lS lK
  have w0 : ∀ x, 0 ≤ wt V c Ln x := fun x => (exp_pos _).le
  have M0 : 0 ≤ M := (w0 0).trans (hM 0)
  have cw := contDiff_wt (V := V) c hn
  have p1 : ∀ x : Phase E, ‖Vᗮ.starProjection (x.2 : E)‖ ^ 2 ≤ 1 := fun x => by
    rw [← AnisoTransverse.one_sub_qd (Sampler.norm_dir x.2)]; linarith [AnisoTransverse.qd_nonneg (V := V) (x.2 : E)]
  -- The weight `W = ω |u_⊥|²` and its cutoffs `F n`.
  obtain ⟨W, hW⟩ : ∃ W : E × E → ℝ, W = fun p => wt V c Ln p.1 * ‖Vᗮ.starProjection p.2‖ ^ 2 := ⟨_, rfl⟩
  have cW : ContDiff ℝ 3 W := by
    rw [hW]; exact (cw.comp contDiff_fst).mul ((Vᗮ.starProjection.contDiff.comp contDiff_snd).norm_sq ℝ)
  have W0 : ∀ x, 0 ≤ W (up x) := fun x => by rw [hW]; exact mul_nonneg (w0 _) (sq_nonneg _)
  have W1 : ∀ x, W (up x) ≤ M := fun x => by
    rw [hW]; exact (mul_le_of_le_one_right (w0 _) (p1 x)).trans (hM _)
  obtain ⟨F, hF⟩ : ∃ F : ℕ → E × E → ℝ, F = fun (n : ℕ) p => θ ((1 / ((n : ℝ) + 1)) • p.1) * W p := ⟨_, rfl⟩
  have cF : ∀ n, ContDiff ℝ 3 (F n) := fun n => by
    rw [hF]; exact (t1.comp (contDiff_fst.const_smul _)).mul cW
  have F0 : ∀ n x, 0 ≤ F n (up x) := fun n x => by rw [hF]; exact mul_nonneg (t2 _) (W0 x)
  have F1 : ∀ n x, F n (up x) ≤ M := fun n x => by
    rw [hF]; exact (mul_le_of_le_one_left (W0 x) (t3 _)).trans (W1 x)
  have clF : ∀ n, AnisoSemigroup.Cls (fun x => F n (up x)) M := fun n =>
    AnisoProcess.cls_of ((cF n).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).locallyLipschitz fun x => by rw [abs_of_nonneg (F0 n x)]; exact F1 n x
  have sub : Set.uIcc 0 T ⊆ Set.Ici 0 := by rw [Set.uIcc_of_le T0]; exact fun x hx => hx.1
  -- The means as functions of the time.
  have coe : ∀ t ∈ Set.uIcc 0 T, ∀ φ : Phase E → ℝ, ∫ x, φ x ∂PE hd ln r c τ t.toNNReal z =
      ∫ x, φ x ∂AnisoSemigroup.semi (stdGaussian E) (AnisoGenerator.stepG KK (fun p => AnisoCollapse.score V sd sn p.1)
        (fun _ => r • V.starProjection) c τ) t z :=
    fun t ht φ => by rw [PE_semi, Real.coe_toNNReal t (sub ht)]
  have conF : ∀ n, ContinuousOn (fun t : ℝ => ∫ x, F n (up x) ∂PE hd ln r c τ t.toNNReal z) (Set.uIcc 0 T) := fun n =>
    ((AnisoGenEq.cont_time H (clF n) z).mono sub).congr fun t ht => coe t ht _
  -- The bound for every cutoff.
  have key : ∀ n : ℕ, δ * ∫ t in (0 : ℝ)..T, ∫ x, F n (up x) ∂PE hd ln r c τ t.toNNReal z ≤ M + 1 / ((n : ℝ) + 1) * (C * M * T) := fun n => by
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
    have ρ0 : 0 < ρ := by rw [hρ]; positivity
    obtain ⟨f, hf⟩ : ∃ f : E × E → ℝ, f = fun p => (θ (ρ • p.1) * wt V c Ln p.1) * dcut θ (qd V) p.2 := ⟨_, rfl⟩
    have cf : ContDiff ℝ 3 f := by
      rw [hf]
      exact (((t1.comp (contDiff_id.const_smul ρ)).mul cw).comp contDiff_fst).mul ((contDiff_dcut t1 AnisoTransverse.contDiff_qd).comp contDiff_snd)
    have kf : HasCompactSupport f := by rw [hf]; exact cpt_dcut t5 (cpt_scale t5 ρ0 _) _
    have fq : ∀ x : Phase E, f (up x) = (θ (ρ • x.1) * wt V c Ln x.1) * qd V (x.2 : E) := fun x => by
      rw [hf]; exact congrArg (_ * ·) (dcut_near t4 (qd V) x.2).eq_of_nhds
    have q1 : ∀ x : Phase E, qd V (x.2 : E) ≤ 1 := fun x => by
      have := AnisoTransverse.one_sub_qd (V := V) (Sampler.norm_dir x.2); linarith [sq_nonneg ‖Vᗮ.starProjection (x.2 : E)‖]
    have f0 : ∀ x, 0 ≤ f (up x) := fun x => by rw [fq]; exact mul_nonneg (mul_nonneg (t2 _) (w0 _)) (AnisoTransverse.qd_nonneg _)
    have f1 : ∀ x, f (up x) ≤ M := fun x => by
      rw [fq]
      exact (mul_le_of_le_one_right (mul_nonneg (t2 _) (w0 _)) (q1 x)).trans ((mul_le_of_le_one_left (w0 _) (t3 _)).trans (hM _))
    have A := AnisoProcess.forward (measurable_KK (E := E)) shear_KK c τ lS lK cf kf T.toNNReal z
    rw [Real.coe_toNNReal T T0] at A
    have up1 : ∫ x, f (up x) ∂PE hd ln r c τ T.toNNReal z ≤ M := by
      have cc : Continuous fun x : Phase E => f (up x) := cf.continuous.comp AnisoGenerator.continuous_up
      have i : Integrable (fun x : Phase E => f (up x)) (PE hd ln r c τ T.toNNReal z) :=
        Integrable.of_bound cc.aestronglyMeasurable M (.of_forall fun x => by rw [Real.norm_of_nonneg (f0 x)]; exact f1 x)
      have := integral_mono i (integrable_const M) f1
      simpa using this
    -- The generator is at least `δ F n - ρ C M`.
    obtain ⟨g, hg⟩ : ∃ g : E × E → ℝ, g = AnisoGenerator.genG (1 / 2) c τ ((AnisoCollapse.score V sd sn) ∘ Prod.fst) ((fun _ => r • V.starProjection) ∘ Prod.fst) f :=
      ⟨_, rfl⟩
    obtain ⟨B, clg⟩ := AnisoProcess.cls_up (AnisoProcess.ll_genG (1 / 2) c τ lS lK cf) (AnisoStationary.compact_genG (1 / 2) c τ _ _ kf)
    rw [← hg] at clg
    have low : ∀ x : Phase E, δ * F n (up x) - ρ * (C * M) ≤ g (up x) := fun x => by
      have k := gen_lower (lam := 1 / 2) (c := c) (τ := τ) (r := r) hc (by norm_num) sd hn gn hb hM t1 t2 t4 C0 t6 ρ0 x
      have e1 : F n (up x) = θ (ρ • x.1) * (wt V c Ln x.1 * ‖Vᗮ.starProjection (x.2 : E)‖ ^ 2) := by rw [hF, hW, hρ]; rfl
      rw [show (2 + 2 * (1 / 2) : ℝ) = 3 by norm_num, ← e1, ← hδ] at k
      rw [hg, hf]
      exact k
    have cong : ContinuousOn (fun t : ℝ => ∫ x, g (up x) ∂PE hd ln r c τ t.toNNReal z) (Set.uIcc 0 T) :=
      ((AnisoGenEq.cont_time H clg z).mono sub).congr fun t ht => coe t ht _
    have low2 : ∫ t in (0 : ℝ)..T, (δ * (∫ x, F n (up x) ∂PE hd ln r c τ t.toNNReal z) - ρ * (C * M)) ≤
        ∫ t in (0 : ℝ)..T, ∫ x, g (up x) ∂PE hd ln r c τ t.toNNReal z := by
      refine intervalIntegral.integral_mono_on T0 (((conF n).intervalIntegrable.const_mul δ).sub intervalIntegrable_const) cong.intervalIntegrable fun t _ => ?_
      have iF : Integrable (fun x : Phase E => F n (up x)) (PE hd ln r c τ t.toNNReal z) :=
        Integrable.of_bound (clF n).cont.aestronglyMeasurable M (.of_forall fun x => by rw [Real.norm_of_nonneg (F0 n x)]; exact F1 n x)
      have ig : Integrable (fun x : Phase E => g (up x)) (PE hd ln r c τ t.toNNReal z) :=
        Integrable.of_bound clg.cont.aestronglyMeasurable B (.of_forall clg.bd)
      have e : ∫ x, (δ * F n (up x) - ρ * (C * M)) ∂PE hd ln r c τ t.toNNReal z = δ * (∫ x, F n (up x) ∂PE hd ln r c τ t.toNNReal z) - ρ * (C * M) := by
        rw [integral_sub (iF.const_mul δ) (integrable_const _), integral_const_mul]; simp
      rw [← e]
      exact integral_mono ((iF.const_mul δ).sub (integrable_const _)) ig low
    rw [intervalIntegral.integral_sub ((conF n).intervalIntegrable.const_mul δ) intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at low2
    have A' : ∫ x, f (up x) ∂PE hd ln r c τ T.toNNReal z - f (up z) = ∫ t in (0 : ℝ)..T, ∫ x, g (up x) ∂PE hd ln r c τ t.toNNReal z := by
      rw [hg]; exact A
    rw [← hρ]
    have := f0 z
    linarith
  -- The cutoffs disappear.
  have mF : ∀ n, AEStronglyMeasurable (fun t : ℝ => ∫ x, F n (up x) ∂PE hd ln r c τ t.toNNReal z) (volume.restrict (Set.uIoc 0 T)) := fun n =>
    ((conF n).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have bF : ∀ n (t : ℝ), ‖∫ x, F n (up x) ∂PE hd ln r c τ t.toNNReal z‖ ≤ M := fun n t =>
    (norm_integral_le_of_norm_le_const (C := M) (.of_forall fun x => by rw [Real.norm_of_nonneg (F0 n x)]; exact F1 n x)).trans (by simp)
  have pt : ∀ t : ℝ, Tendsto (fun n => ∫ x, F n (up x) ∂PE hd ln r c τ t.toNNReal z) atTop (𝓝 (∫ x, W (up x) ∂PE hd ln r c τ t.toNNReal z)) := fun t => by
    refine tendsto_integral_of_dominated_convergence (fun _ => M) (fun n => (clF n).cont.aestronglyMeasurable) (integrable_const M)
      (fun n => .of_forall fun x => by rw [Real.norm_of_nonneg (F0 n x)]; exact F1 n x) (.of_forall fun x => ?_)
    have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • x.1) atTop (𝓝 ((0 : ℝ) • x.1)) := tendsto_one_div_add_atTop_nhds_zero_nat.smul_const _
    have h2 := ((t1.continuous.tendsto ((0 : ℝ) • x.1)).comp h1).mul_const (W (up x))
    rw [t4 _ (by rw [zero_smul, norm_zero]; exact zero_le_one), one_mul] at h2
    rw [hF]; exact h2
  have lim : Tendsto (fun n => ∫ t in (0 : ℝ)..T, ∫ x, F n (up x) ∂PE hd ln r c τ t.toNNReal z) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, ∫ x, W (up x) ∂PE hd ln r c τ t.toNNReal z)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M) (.of_forall mF) (.of_forall fun n => .of_forall fun t _ => bF n t)
      intervalIntegrable_const (.of_forall fun t _ => pt t)
  have int : IntervalIntegrable (fun t : ℝ => ∫ x, W (up x) ∂PE hd ln r c τ t.toNNReal z) volume 0 T :=
    (intervalIntegrable_const (c := M)).mono_fun' (aestronglyMeasurable_of_tendsto_ae atTop mF (.of_forall pt))
      (.of_forall fun t => le_of_tendsto' (pt t).norm fun n => bF n t)
  have lim' : Tendsto (fun n : ℕ => M + 1 / ((n : ℝ) + 1) * (C * M * T)) atTop (𝓝 M) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (C * M * T)).const_add M
  rw [hW] at lim int
  exact ⟨int, le_of_tendsto_of_tendsto' (lim.const_mul δ) lim' key⟩

end RTS.Paper.RayTracer
