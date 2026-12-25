import RTS.Langevin.SquareTimes.SmallRefreshLevels
import RTS.Langevin.SquareTimes.ObservableErgodicity

/-!
# A common part of the laws after two steps, with refresh (paper: `thm:observable-times`(i), minorization)

For `ν² D → T > 0`: the first kick leaves the observable bounded with positive probability, the refresh after it and the second kick give a
density on `R⁴` that is bounded below on a ball, and the last refresh is a Markov kernel for the observable, which keeps the mass of the
common part (`common_refr`). For `ν² D → 0` two kicks give the density, since the refresh between them is a small change (`common_zero`).
-/

open MeasureTheory Measure Real ProbabilityTheory Metric
open scoped RealInnerProductSpace ENNReal

namespace RTS.ObsCommon

open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift LimitLinear RadiusKick RadiusOsc CoordPath IatPath IatNear IatLag Existence
  TextNoiseSym ObsLump ObsState ObsKick ObsMinor ObsRefr ObsSmall ObsErg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem rf_rot (ν : ℝ) (g : E ≃ₗᵢ[ℝ] E) (s : E × Dir E) (ξ : E) : rf ν (rotS g s) (g ξ) = rotS g (rf ν s ξ) := by
  refine Prod.ext rfl ?_
  change nrm (rotD g s.2) (g (s.2 : E) + ν • g ξ) = rotD g (nrm s.2 ((s.2 : E) + ν • ξ))
  rw [← nrm_rot, map_add, map_smul]

/-- The observable is a Markov chain under the refresh alone. -/
theorem lump_rf {d R ν : ℝ} (hd : 0 < d) {e : E} {sec : Y4 → E × Dir E} (ms : Measurable sec)
    (hs : ∀ s, yy d R e (sec (yy d R e s)) = yy d R e s) :
    Lump (fun p : (E × Dir E) × E => rf ν p.1 p.2) (stdGaussian E) (yy d R e) sec := by
  refine ⟨rf_meas ν, yy_meas d R e, ms, hs, fun s s' hss f hf => ?_⟩
  obtain ⟨g, hg, rfl⟩ := exists_rot hd.ne' hss
  have m : Measurable fun ξ : E => f (yy d R e (rf ν (rotS g s) ξ)) :=
    hf.comp ((yy_meas d R e).comp ((rf_meas ν).comp measurable_prodMk_left))
  have mp : MeasurePreserving g (stdGaussian E) (stdGaussian E) := ⟨g.continuous.measurable, stdGaussian_map g⟩
  change ∫⁻ ξ, f (yy d R e (rf ν s ξ)) ∂stdGaussian E = ∫⁻ ξ, f (yy d R e (rf ν (rotS g s) ξ)) ∂stdGaussian E
  rw [← mp.lintegral_comp m]
  refine lintegral_congr fun ξ => ?_
  rw [rf_rot, yy_rot d R hg]

/-- A step is a kick and a refresh. -/
theorem step_rf (h σ d κ ν : ℝ) (s : E × Dir E) (ω : E × E) : Φ h σ d κ ν (s, ω) = rf ν (ks h σ d κ s ω.1) ω.2 := rfl

theorem two_rf (h σ d κ ν : ℝ) (s : E × Dir E) (p : (E × E) × (E × E)) : Φ h σ d κ ν (Φ h σ d κ ν (s, p.1), p.2) =
    rf ν (ks h σ d κ (rf ν (ks h σ d κ s p.1.1) p.1.2) p.2.1) p.2.2 := by rw [step_rf, step_rf]

/-- The mean over two steps, with the noises in order. -/
theorem lint_two {h σ d κ ν : ℝ} {f : E × Dir E → ℝ≥0∞} (hf : Measurable f) (s : E × Dir E) :
    ∫⁻ p, f (Φ h σ d κ ν (Φ h σ d κ ν (s, p.1), p.2)) ∂(NL E).prod (NL E) =
      ∫⁻ ζ, ∫⁻ q, ∫⁻ ξ, f (rf ν (ks h σ d κ (rf ν (ks h σ d κ s ζ) q.1) q.2) ξ) ∂stdGaussian E
        ∂(stdGaussian E).prod (stdGaussian E) ∂stdGaussian E := by
  have mk := ks_meas (E := E) h σ d κ
  have mr := rf_meas (E := E) ν
  obtain ⟨a, ha⟩ : ∃ a : (E × E) × E → E × Dir E, a = fun p => ks h σ d κ (rf ν (ks h σ d κ s p.1.1) p.1.2) p.2 := ⟨_, rfl⟩
  have ma : Measurable a := by
    rw [ha]
    exact mk.comp ((mr.comp ((mk.comp (measurable_const.prodMk (measurable_fst.comp measurable_fst))).prodMk
      (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
  obtain ⟨F, hF⟩ : ∃ F : ((E × E) × E) × E → ℝ≥0∞, F = fun p => f (rf ν (a p.1) p.2) := ⟨_, rfl⟩
  have mF : Measurable F := by rw [hF]; exact hf.comp (mr.comp ((ma.comp measurable_fst).prodMk measurable_snd))
  have e : ∀ p : (E × E) × (E × E), f (Φ h σ d κ ν (Φ h σ d κ ν (s, p.1), p.2)) = F ((p.1, p.2.1), p.2.2) := fun p => by
    rw [two_rf, hF, ha]
  have e' : ∀ (ζ : E) (q : E × E) (ξ : E), f (rf ν (ks h σ d κ (rf ν (ks h σ d κ s ζ) q.1) q.2) ξ) = F (((ζ, q.1), q.2), ξ) := fun ζ q ξ => by
    rw [hF, ha]
  simp only [e, e']
  have m1 : Measurable fun p : (E × E) × (E × E) => F ((p.1, p.2.1), p.2.2) :=
    mF.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  have m2 : Measurable fun p : (E × E) × E => ∫⁻ ξ, F (p, ξ) ∂stdGaussian E := mF.lintegral_prod_right'
  rw [lintegral_prod _ m1.aemeasurable]
  have i1 : ∀ ω : E × E, ∫⁻ ω' : E × E, F ((ω, ω'.1), ω'.2) ∂NL E = ∫⁻ ζ, ∫⁻ ξ, F ((ω, ζ), ξ) ∂stdGaussian E ∂stdGaussian E := fun ω => by
    have m3 : Measurable fun ω' : E × E => F ((ω, ω'.1), ω'.2) := m1.comp measurable_prodMk_left
    rw [NL, lintegral_prod _ m3.aemeasurable]
  rw [lintegral_congr i1, NL, lintegral_prod _ (m2.lintegral_prod_right').aemeasurable]
  refine lintegral_congr fun ζ => ?_
  have m4 : Measurable fun q : E × E => ∫⁻ ξ, F (((ζ, q.1), q.2), ξ) ∂stdGaussian E :=
    m2.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [lintegral_prod _ m4.aemeasurable]

set_option maxHeartbeats 1000000 in
/-- **With refresh** the laws of the observable after two steps have a common part. -/
theorem common_refr {h σ T R : ℝ} (S : Setup h σ T R) (hT : 0 < T) (hc : cb h σ R ≠ 0) : Common h σ T R := fun C => by
  have h0 := S.h0
  have he := ee_fix S.h0 S.fix
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = max 1 (|C| + h / 2 * (|C| + 1)) := ⟨_, rfl⟩
  have C20 : 0 ≤ C₂ := by rw [hC₂]; exact zero_le_one.trans (le_max_left _ _)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = (1 + (C₂ + h / 2)) / (h / 2) := ⟨_, rfl⟩
  have Λ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have hΛ' : h / 2 * Λ = 1 + (C₂ + h / 2) := by rw [hΛ]; field_simp
  obtain ⟨m₀, D₀, m00, H0⟩ := kick_low (T := T) h0 S.hσ S.hR he hc C 1
  obtain ⟨m₁, D₁, δ, m10, δ0, H1⟩ := refr_low hT S.hR C₂ Λ
  obtain ⟨m₂, D₂, m20, H2⟩ := kick_low (T := T) h0 S.hσ S.hR he hc (max Λ C₂) 1
  obtain ⟨ε, ε0, hε⟩ := mass m10 m20 (half_pos h0).ne'
  have v0 : 0 < volume (closedBall (0 : ℝ × ℝ) 1) := measure_closedBall_pos _ _ one_pos
  have v1 : volume (closedBall (0 : ℝ × ℝ) 1) ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  have v2 : 0 < (volume (closedBall (0 : ℝ × ℝ) 1)).toReal := ENNReal.toReal_pos v0.ne' v1
  refine ⟨m₀ * (volume (closedBall (0 : ℝ × ℝ) 1)).toReal * ε, max D₀ (max D₁ D₂), δ, by positivity, δ0, ?_⟩
  intro E _ _ _ _ _ d κ ν P hd hν e he1
  have hd0 := (le_max_left _ _).trans hd
  have hd1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
  have hd2 := ((le_max_right _ _).trans (le_max_right _ _)).trans hd
  have d0 : 0 < d := by linarith [P.d4]
  obtain ⟨sec, ms, hs⟩ := exists_sec d0 R (by have := P.h16; omega) he1
  obtain ⟨L, hL⟩ : ∃ L, L = lump_rf (ν := ν) d0 ms hs := ⟨_, rfl⟩
  obtain ⟨η₀, hη₀⟩ : ∃ η₀, η₀ = (ENNReal.ofReal m₁ * ENNReal.ofReal m₂ * ENNReal.ofReal |((h / 2) ^ 2)⁻¹|) • B1.prod B1 := ⟨_, rfl⟩
  rw [← hη₀] at hε
  refine ⟨((ENNReal.ofReal m₀ * volume (closedBall (0 : ℝ × ℝ) 1)) • η₀).bind (ker L), ?_, fun s hs' => ?_⟩
  · rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
    simp only [measure_univ, lintegral_one]
    rw [Measure.smul_apply, smul_eq_mul, ← hε, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul m00.le, ENNReal.ofReal_toReal v1]
  · have hsC : ‖yy d R e s‖ ≤ |C| := hs'.trans (le_abs_self C)
    have mv := vv_meas (E := E) h σ R d κ e
    have mk := ks_meas (E := E) h σ d κ
    have mr := rf_meas (E := E) ν
    have my := yy_meas (E := E) d R e
    refine Measure.le_iff.mpr fun A mA => ?_
    obtain ⟨f, hf⟩ : ∃ f : Y4 → ℝ≥0∞, f = A.indicator 1 := ⟨_, rfl⟩
    have mf : Measurable f := by rw [hf]; exact measurable_one.indicator mA
    obtain ⟨g, hg⟩ : ∃ g : Y4 → ℝ≥0∞, g = fun y => ∫⁻ y', f y' ∂ker L y := ⟨_, rfl⟩
    have mg : Measurable g := by rw [hg]; exact mf.lintegral_kernel
    have gy : ∀ s, g (yy d R e s) = ∫⁻ ξ, f (yy d R e (rf ν s ξ)) ∂stdGaussian E := fun s => by
      rw [hg]; exact ker_lint L s mf
    have m2 : Measurable fun p : (E × E) × (E × E) => yy d R e (Φ h σ d κ ν (Φ h σ d κ ν (s, p.1), p.2)) :=
      my.comp (measurable_Φ.comp ((measurable_Φ.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
    have l2 := lint_two (h := h) (σ := σ) (d := d) (κ := κ) (ν := ν) (mf.comp my) s
    simp only [Function.comp] at l2
    rw [← lintegral_indicator_one mA, ← lintegral_indicator_one mA, ← hf, Measure.lintegral_bind (Kernel.aemeasurable _) mf.aemeasurable,
      law_two my s, lintegral_map mf m2, l2]
    have hg' : (fun y => ∫⁻ y', f y' ∂ker L y) = g := hg.symm
    rw [hg', lintegral_smul_measure, smul_eq_mul]
    -- the first kick leaves the observable bounded
    obtain ⟨G, hG⟩ : ∃ G : Set E, G = {ζ | vv h σ R d κ e s ζ ∈ closedBall (0 : ℝ × ℝ) 1} := ⟨_, rfl⟩
    have mZ0 : Measurable fun ζ : E => vv h σ R d κ e s ζ := mv.comp measurable_prodMk_left
    have mG : MeasurableSet G := by rw [hG]; exact mZ0 measurableSet_closedBall
    have pG : ENNReal.ofReal m₀ * volume (closedBall (0 : ℝ × ℝ) 1) ≤ stdGaussian E G := by
      have := H0 d κ ν P hd0 e he1 s hs' (closedBall 0 1)
      rw [map_one mZ0, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_closedBall, Set.inter_self,
        Measure.map_apply mZ0 measurableSet_closedBall] at this
      rw [hG]; exact this
    have mid : ∀ ζ ∈ G, ∫⁻ y, g y ∂η₀ ≤ ∫⁻ q, ∫⁻ ξ, f (yy d R e (rf ν (ks h σ d κ (rf ν (ks h σ d κ s ζ) q.1) q.2) ξ)) ∂stdGaussian E
        ∂(stdGaussian E).prod (stdGaussian E) := fun ζ hζ => by
      have z1 : ‖vv h σ R d κ e s ζ‖ ≤ 1 := by rw [hG] at hζ; exact mem_closedBall_zero_iff.mp hζ
      obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = ks h σ d κ s ζ := ⟨_, rfl⟩
      have b1 : ‖yy d R e s₁‖ ≤ C₂ := by
        rw [hs₁, yy_ks, Prod.norm_def, hC₂]
        refine max_le_max z1 ((norm_add_le _ _).trans (add_le_add ((norm_snd_le _).trans hsC) ?_))
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ((norm_fst_le _).trans hsC) z1)) (by positivity)
      rw [← hs₁]
      have mZ : Measurable fun ξ : E => (yy d R e (rf ν s₁ ξ)).1 := measurable_fst.comp (my.comp (mr.comp measurable_prodMk_left))
      have mU : Measurable fun q : E × E => vv h σ R d κ e (rf ν s₁ q.1) q.2 :=
        mv.comp ((mr.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
      obtain ⟨G', hG'⟩ : ∃ G' : Set E, G' = {ξ | (yy d R e (rf ν s₁ ξ)).1 ∈ closedBall (0 : ℝ × ℝ) Λ} := ⟨_, rfl⟩
      have mG' : MeasurableSet G' := by rw [hG']; exact mZ measurableSet_closedBall
      have r1 := H1 d κ ν P hd1 hν e he1 s₁ b1
      have r1' : ENNReal.ofReal m₁ • (volume : Measure (ℝ × ℝ)).restrict (closedBall 0 Λ) ≤
          ((stdGaussian E).restrict G').map fun ξ => (yy d R e (rf ν s₁ ξ)).1 := by
        have := Measure.restrict_mono_measure r1 (closedBall (0 : ℝ × ℝ) Λ)
        rw [Measure.restrict_smul, Measure.restrict_restrict measurableSet_closedBall, Set.inter_self,
          Measure.restrict_map mZ measurableSet_closedBall] at this
        rw [hG']; exact this
      have t := two (N := stdGaussian E) mZ mU mG' (half_pos h0).ne' (b' := h / 2) (c := (yy d R e s₁).2) (Λ := Λ) (m₁ := m₁) (m₂ := m₂)
        (by
          have := (norm_snd_le _).trans b1
          rw [abs_of_pos (half_pos h0), hΛ']; linarith) r1' fun ξ hξ => by
            have k := H2 d κ ν P hd2 e he1 (rf ν s₁ ξ) (by
              rw [Prod.norm_def]
              refine max_le_max ?_ ?_
              · rw [hG'] at hξ; exact mem_closedBall_zero_iff.mp hξ
              · rw [rf_pos]; exact (norm_snd_le _).trans b1)
            rwa [map_one (F := fun ζ => vv h σ R d κ e (rf ν s₁ ξ) ζ) (mv.comp measurable_prodMk_left)] at k
      rw [← hη₀] at t
      have mm : Measurable fun q : E × E => (vv h σ R d κ e (rf ν s₁ q.1) q.2,
          (yy d R e s₁).2 + (h / 2) • (yy d R e (rf ν s₁ q.1)).1 + (h / 2) • vv h σ R d κ e (rf ν s₁ q.1) q.2) :=
        mU.prodMk (((mZ.comp measurable_fst).const_smul (h / 2) |>.const_add _).add (mU.const_smul (h / 2)))
      refine (lintegral_mono' t (le_refl g)).trans (le_of_eq ?_)
      rw [lintegral_map mg mm]
      refine lintegral_congr fun q => ?_
      rw [← gy, yy_ks, rf_pos, smul_add, add_assoc]
    calc _ ≤ stdGaussian E G * ∫⁻ y, g y ∂η₀ := mul_le_mul_left pG _
      _ = ∫⁻ _ in G, ∫⁻ y, g y ∂η₀ ∂stdGaussian E := by rw [setLIntegral_const, mul_comm]
      _ ≤ _ := setLIntegral_mono' mG mid
      _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The mean over the second step, with the refresh integrated out. -/
theorem one_rf {h σ d κ ν R : ℝ} {e : E} {f g : Y4 → ℝ≥0∞} (mf : Measurable f) (mg : Measurable g)
    (gy : ∀ s, g (yy d R e s) = ∫⁻ ξ, f (yy d R e (rf ν s ξ)) ∂stdGaussian E) (s s₁ : E × Dir E) (ω : E × E)
    (hs : s₁ = rf ν (ks h σ d κ s ω.1) ω.2) : ∫⁻ ω', f (yy d R e (Φ h σ d κ ν (Φ h σ d κ ν (s, ω), ω'))) ∂NL E =
      ∫⁻ ω', g (yy d R e (ks h σ d κ s₁ ω'.1)) ∂NL E := by
  have mk := ks_meas (E := E) h σ d κ
  have mr := rf_meas (E := E) ν
  have my := yy_meas (E := E) d R e
  have e1 : ∀ ω' : E × E, f (yy d R e (Φ h σ d κ ν (Φ h σ d κ ν (s, ω), ω'))) = f (yy d R e (rf ν (ks h σ d κ s₁ ω'.1) ω'.2)) :=
    fun ω' => by rw [two_rf h σ d κ ν s (ω, ω'), hs]
  obtain ⟨F, hF⟩ : ∃ F : E × E → ℝ≥0∞, F = fun ω' => f (yy d R e (rf ν (ks h σ d κ s₁ ω'.1) ω'.2)) := ⟨_, rfl⟩
  have mF : Measurable F := by
    rw [hF]; exact mf.comp (my.comp (mr.comp ((mk.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)))
  obtain ⟨G, hG⟩ : ∃ G : E → ℝ≥0∞, G = fun ζ => g (yy d R e (ks h σ d κ s₁ ζ)) := ⟨_, rfl⟩
  have mG : Measurable G := by rw [hG]; exact mg.comp (my.comp (mk.comp measurable_prodMk_left))
  have l : ∫⁻ ω', F ω' ∂NL E = ∫⁻ ω', G ω'.1 ∂NL E := by
    rw [CoordStep.int_fst mG, NL, lintegral_prod _ mF.aemeasurable]
    refine lintegral_congr fun ζ => ?_
    have k := (gy (ks h σ d κ s₁ ζ)).symm
    rw [hG, hF]; exact k
  rw [lintegral_congr e1]
  rw [hF, hG] at l
  exact l

set_option maxHeartbeats 1000000 in
/-- **Refresh levels that tend to zero**, the chain without refresh included. -/
theorem common_zero {h σ R : ℝ} (S : Setup h σ 0 R) (hc : cb h σ R ≠ 0) : Common h σ 0 R := fun C => by
  have h0 := S.h0
  have he := ee_fix S.h0 S.fix
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = (1 + (|C| + h / 2 * |C| + h / 2)) / h := ⟨_, rfl⟩
  have hΛ' : h * Λ = 1 + (|C| + h / 2 * |C| + h / 2) := by rw [hΛ]; field_simp
  obtain ⟨m₁, D₁, δ, M, m10, δ0, H1⟩ := kick2_low h0 S.hσ S.hR he hc C Λ
  obtain ⟨m₂, D₂, m20, H2⟩ := kick_low (T := 0) h0 S.hσ S.hR he hc M 1
  obtain ⟨ε, ε0, hε⟩ := mass m10 m20 h0.ne'
  refine ⟨ε, max D₁ D₂, δ ^ 2, ε0, by positivity, ?_⟩
  intro E _ _ _ _ _ d κ ν P hd hν e he1
  have d0 : 0 < d := by linarith [P.d4]
  have ν0 := P.hν
  have hN : ν * d ≤ δ := by
    rw [sub_zero, ← mul_pow, abs_of_nonneg (by positivity)] at hν
    exact le_of_sq_le_sq hν δ0.le
  obtain ⟨sec, ms, hs⟩ := exists_sec d0 R (by have := P.h16; omega) he1
  obtain ⟨L, hL⟩ : ∃ L, L = lump_rf (ν := ν) d0 ms hs := ⟨_, rfl⟩
  obtain ⟨η₀, hη₀⟩ : ∃ η₀, η₀ = (ENNReal.ofReal m₁ * ENNReal.ofReal m₂ * ENNReal.ofReal |(h ^ 2)⁻¹|) • B1.prod B1 := ⟨_, rfl⟩
  rw [← hη₀] at hε
  refine ⟨η₀.bind (ker L), ?_, fun s hs' => ?_⟩
  · rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
    simp only [measure_univ, lintegral_one]
    exact hε.le
  · have hsC : ‖yy d R e s‖ ≤ |C| := hs'.trans (le_abs_self C)
    have mv := vv_meas (E := E) h σ R d κ e
    have mk := ks_meas (E := E) h σ d κ
    have mr := rf_meas (E := E) ν
    have my := yy_meas (E := E) d R e
    refine Measure.le_iff.mpr fun A mA => ?_
    obtain ⟨f, hf⟩ : ∃ f : Y4 → ℝ≥0∞, f = A.indicator 1 := ⟨_, rfl⟩
    have mf : Measurable f := by rw [hf]; exact measurable_one.indicator mA
    obtain ⟨g, hg⟩ : ∃ g : Y4 → ℝ≥0∞, g = fun y => ∫⁻ y', f y' ∂ker L y := ⟨_, rfl⟩
    have mg : Measurable g := by rw [hg]; exact mf.lintegral_kernel
    have gy : ∀ s, g (yy d R e s) = ∫⁻ ξ, f (yy d R e (rf ν s ξ)) ∂stdGaussian E := fun s => by
      rw [hg]; exact ker_lint L s mf
    have m2 : Measurable fun p : (E × E) × (E × E) => yy d R e (Φ h σ d κ ν (Φ h σ d κ ν (s, p.1), p.2)) :=
      my.comp (measurable_Φ.comp ((measurable_Φ.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
    -- the state after one step
    obtain ⟨s₁, hs₁⟩ : ∃ s₁ : E × E → E × Dir E, s₁ = fun ω => rf ν (ks h σ d κ s ω.1) ω.2 := ⟨_, rfl⟩
    have ms₁ : Measurable s₁ := by
      rw [hs₁]; exact mr.comp ((mk.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
    have mU : Measurable fun p : (E × E) × (E × E) => vv h σ R d κ e (s₁ p.1) p.2.1 :=
      mv.comp ((ms₁.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
    have mK : Measurable fun p : (E × E) × (E × E) => g (yy d R e (ks h σ d κ (s₁ p.1) p.2.1)) :=
      mg.comp (my.comp (mk.comp ((ms₁.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))))
    have l2 : ∫⁻ p, f (yy d R e (Φ h σ d κ ν (Φ h σ d κ ν (s, p.1), p.2))) ∂(NL E).prod (NL E) =
        ∫⁻ p, g (yy d R e (ks h σ d κ (s₁ p.1) p.2.1)) ∂(NL E).prod (NL E) := by
      have mf2 : Measurable fun p : (E × E) × (E × E) => f (yy d R e (Φ h σ d κ ν (Φ h σ d κ ν (s, p.1), p.2))) := mf.comp m2
      rw [lintegral_prod _ mf2.aemeasurable, lintegral_prod _ mK.aemeasurable]
      exact lintegral_congr fun ω => one_rf mf mg gy s (s₁ ω) ω (by rw [hs₁])
    rw [← lintegral_indicator_one mA, ← lintegral_indicator_one mA, ← hf, Measure.lintegral_bind (Kernel.aemeasurable _) mf.aemeasurable,
      law_two my s, lintegral_map mf m2, l2]
    have hg' : (fun y => ∫⁻ y', f y' ∂ker L y) = g := hg.symm
    rw [hg']
    obtain ⟨Z, hZ⟩ : ∃ Z : E × E → ℝ × ℝ, Z = fun ω => (1 / 2 : ℝ) • (vv h σ R d κ e s ω.1 + (yy d R e (s₁ ω)).1) := ⟨_, rfl⟩
    have mZ : Measurable Z := by
      have a : Measurable fun ω : E × E => vv h σ R d κ e s ω.1 := mv.comp (measurable_const.prodMk measurable_fst)
      have b : Measurable fun ω : E × E => (yy d R e (s₁ ω)).1 := measurable_fst.comp (my.comp ms₁)
      rw [hZ]; exact (a.add b).const_smul (1 / 2 : ℝ)
    have mG : MeasurableSet {ω : E × E | ‖yy d R e (s₁ ω)‖ ≤ M} := measurableSet_le (my.comp ms₁).norm measurable_const
    have r1 : ENNReal.ofReal m₁ • (volume : Measure (ℝ × ℝ)).restrict (closedBall 0 Λ) ≤
        ((NL E).restrict {ω : E × E | ‖yy d R e (s₁ ω)‖ ≤ M}).map Z := by
      rw [hZ, hs₁]; exact H1 d κ ν P ((le_max_left _ _).trans hd) hN e he1 s hs'
    have nc : ‖(yy d R e s).2 + (h / 2) • (yy d R e s).1‖ ≤ |C| + h / 2 * |C| := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_snd_le _).trans hsC) ?_)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hsC) (by positivity)
    have t := two (N := NL E) mZ mU mG h0.ne' (b' := h / 2) (c := (yy d R e s).2 + (h / 2) • (yy d R e s).1) (Λ := Λ) (m₁ := m₁) (m₂ := m₂)
      (by rw [abs_of_pos h0, hΛ', abs_of_pos (by positivity : 0 < h / 2)]; linarith) r1 fun ω hω =>
        H2 d κ ν P ((le_max_right _ _).trans hd) e he1 (s₁ ω) hω
    rw [← hη₀] at t
    have mm : Measurable fun p : (E × E) × (E × E) => (vv h σ R d κ e (s₁ p.1) p.2.1,
        (yy d R e s).2 + (h / 2) • (yy d R e s).1 + h • Z p.1 + (h / 2) • vv h σ R d κ e (s₁ p.1) p.2.1) :=
      mU.prodMk (((mZ.comp measurable_fst).const_smul h |>.const_add _).add (mU.const_smul (h / 2)))
    refine (lintegral_mono' t (le_refl g)).trans (le_of_eq ?_)
    rw [lintegral_map mg mm]
    refine lintegral_congr fun p => ?_
    have e2 : (yy d R e (s₁ p.1)).2 = (yy d R e s).2 + (h / 2) • ((yy d R e s).1 + vv h σ R d κ e s p.1.1) := by
      rw [hs₁]
      change (yy d R e (ks h σ d κ s p.1.1)).2 = _
      rw [yy_ks]
    rw [yy_ks, e2, hZ]
    congr 1
    refine Prod.ext rfl ?_
    simp only
    module

/-- **All chains of the concentration theorem.** -/
theorem common_all {h σ T R : ℝ} (S : Setup h σ T R) (hc : cb h σ R ≠ 0) : Common h σ T R := by
  rcases S.hT.eq_or_lt with h | h
  · subst h; exact common_zero S hc
  · exact common_refr S h hc

end RTS.ObsCommon
