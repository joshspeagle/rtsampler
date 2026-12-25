import RTS.Concentration.GeneralCovariance.CovObservables
import RTS.Concentration.UniformStep.UniformMeanRate

/-!
# The means of the two scalars for noise `K ζ` (`thm:uniform`(iii) with a general covariance)

`test_fnK`: `E V(z₁) = V(F(z)) + O(h/D)` and `E V(z₁) = V(z) + O(h)` for a smooth `V` that vanishes at large radius.
`mean_auxK`: the means of `R - R_σ` and `Q` under a stationary law are at most `C (1/D + E |z - z*|²)`. -/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.StepUMean

open Sampler NoisyStep DstarNear StepMoments LyapunovStep LocalContraction DstarState DstarFlow DstarCore DstarSmooth DstarMean
  DstarMeanRate CoordDrift CoordPath
open StepUNoise StepUObs

set_option maxHeartbeats 1000000 in
/-- One step of the chain applied to a smooth function that vanishes at large radius. -/
theorem test_fnK {γn Γ M₂ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (hM₂ : 0 ≤ M₂) {V : ℝ × ℝ → ℝ} (cV : ContDiff ℝ 2 V)
    (Z : ∀ z : ℝ × ℝ, M₂ ≤ z.1 → V z = 0) : ∃ h₁ : ℝ, 0 < h₁ ∧ h₁ ≤ 1 ∧ ∀ c' : ℝ, ∃ C, 0 ≤ C ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Ns K c' d → h ≤ h₁ → ∀ s : E × Dir E,
      |∫ ω, V (obs (stepK h σ d κ ν K (s, ω))) ∂NL E - V (obs s)| ≤ C * h ∧
      (‖s.1‖ < √M₂ + 1 →
        |∫ ω, V (obs (stepK h σ d κ ν K (s, ω))) ∂NL E - V (Fl h σ (ν ^ 2 * d ^ 2) (obs s))| ≤ C * (h / d ^ 2)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = √M₂ + 1 := ⟨_, rfl⟩
  have m1 : 1 ≤ m := by rw [hm]; linarith [sqrt_nonneg M₂]
  obtain ⟨h₂, h20, h21, N'⟩ := near_obsK hγ hΓ (by linarith : (1 : ℝ) ≤ m + 1)
  obtain ⟨C₁, h₃, C10, h30, h31, HF⟩ := F_flow hγ hΓ (by linarith : (0 : ℝ) ≤ m)
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * m + (1 + m ^ 2 + (γn + Γ) * m) := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = (m + 2) ^ 2 + W + C₁ := ⟨_, rfl⟩
  obtain ⟨C₂, C20, HV⟩ := expand_fderiv cV A
  refine ⟨min h₂ h₃, by positivity, (min_le_left _ _).trans h21, fun c' => ?_⟩
  obtain ⟨B, B', N⟩ := N' c'
  obtain ⟨S, hS⟩ : ∃ S, S = |B 0| + |B' 0| + |B 1| + |B' 1| := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; positivity
  refine ⟨C₂ * (W + C₁) + C₂ * (W + C₁) ^ 2 + C₂ * S, by positivity, fun E _ _ _ _ _ K h σ d κ ν P NK hh s => ?_⟩
  rw [← hm]
  have h0 := P.par.h0
  have h1 : h ≤ 1 := (hh.trans (min_le_left _ _)).trans h21
  obtain ⟨ε0, ε1⟩ := P.eps_le h1
  have ε2 : h / d ^ 2 ≤ h := div_le_self h0.le (by linarith [P.d16])
  have hR0 : (obs s).1 = ‖s.1‖ ^ 2 := rfl
  rcases le_or_gt m ‖s.1‖ with hX | hX
  · -- the cut-off region
    have z1 : ∀ x : E, ‖x - s.1‖ ≤ h → M₂ ≤ ‖x‖ ^ 2 := fun x hx => by
      have := norm_sub_norm_le s.1 x
      rw [norm_sub_rev] at this
      have h3 : √M₂ ≤ ‖x‖ := by linarith
      calc M₂ = √M₂ ^ 2 := (sq_sqrt hM₂).symm
        _ ≤ _ := pow_le_pow_left₀ (sqrt_nonneg _) h3 2
    have z0 : M₂ ≤ (obs s).1 := z1 s.1 (by simpa using h0.le)
    have zz : ∀ ω, V (obs (stepK h σ d κ ν K (s, ω))) = 0 := fun ω => Z _ (z1 _ (step_norm h0.le s _))
    simp only [zz, integral_zero]
    refine ⟨?_, fun h => absurd hX (not_le.mpr h)⟩
    rw [Z _ z0, sub_zero, abs_zero]; positivity
  -- the bounded region
  have hQ2 := obs_le s
  have hR : (obs s).1 ≤ m ^ 2 := by rw [hR0]; exact pow_le_pow_left₀ (norm_nonneg _) hX.le 2
  have R0 : 0 ≤ (obs s).1 := by rw [hR0]; positivity
  have hQ : |(obs s).2| ≤ m := abs_le_of_sq_le_sq (hQ2.trans hR) (by linarith)
  have hmid : ‖mid h s.1 s.2‖ ≤ m + 1 := by
    refine (norm_add_le _ _).trans (add_le_add hX.le ?_)
    rw [norm_smul, unit_dir, mul_one, Real.norm_of_nonneg (by positivity)]; linarith
  obtain ⟨N1, N2⟩ := N E K h σ d κ ν P NK (hh.trans (min_le_left _ _)) s hmid
  obtain ⟨g, g0, g1, hg⟩ : ∃ g, 0 ≤ g ∧ g ≤ Γ ∧ 1 / √(1 + ν ^ 2 * d ^ 2) = 1 - g * h := by
    have r := P.rho.2
    have H := P.href
    refine ⟨(1 - 1 / √(1 + ν ^ 2 * d ^ 2)) / h, div_nonneg (by linarith) h0.le, ?_, by field_simp; ring⟩
    rw [div_le_iff₀ h0]; linarith
  obtain ⟨b1, b2⟩ := HF h g _ _ h0 (hh.trans (min_le_right _ _)) g0 g1 hQ2 hR
  obtain ⟨F, hF⟩ : ∃ F, F = Fl h σ (ν ^ 2 * d ^ 2) (obs s) := ⟨_, rfl⟩
  have e1 : F1 h (2 * γn * h) (obs s).1 (obs s).2 = F.1 := by rw [hF]; simp only [Fl, P.s_eq]
  have e2 : F2 h (2 * γn * h) (1 - g * h) (obs s).1 (obs s).2 = F.2 := by rw [hF]; simp only [Fl, P.s_eq, hg]
  rw [e1] at b1
  rw [e2] at b2
  rw [← hF] at N1 N2
  obtain ⟨z, hz⟩ : ∃ z, z = obs s := ⟨_, rfl⟩
  rw [← hz] at b1 b2 hR R0 hQ hQ2 ⊢
  obtain ⟨w, hw⟩ : ∃ w : ℝ × ℝ, w = (2 * z.2, 1 - (z.1 - z.2 ^ 2) - (γn + g) * z.2) := ⟨_, rfl⟩
  have qb := abs_le.mp hQ
  have m0 : 0 ≤ z.1 - z.2 ^ 2 := by linarith
  have w1 : |w.1| ≤ W := by
    rw [hw, hW]; simp only [abs_mul, abs_two]; nlinarith [mul_nonneg (add_pos_of_pos_of_nonneg hγ hΓ).le (by linarith : 0 ≤ m)]
  have w2 : |w.2| ≤ W := by
    have t1 : |(γn + g) * z.2| ≤ (γn + Γ) * m := by
      rw [abs_mul, abs_of_nonneg (by linarith)]; exact mul_le_mul (by linarith) hQ (abs_nonneg _) (by linarith)
    have t2 := abs_le.mp t1
    rw [hw, hW]; simp only; rw [abs_le]
    constructor <;> nlinarith [sq_nonneg z.2]
  have nw : ‖w‖ ≤ W := by rw [Prod.norm_def]; exact max_le w1 w2
  have nr : ‖F - z - h • w‖ ≤ C₁ * h ^ 2 := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs]; refine le_trans (le_of_eq ?_) b1; congr 1; rw [hw]; simp
    · rw [Real.norm_eq_abs]; refine le_trans (le_of_eq ?_) b2; congr 1; rw [hw]; simp
  have nd : ‖F - z‖ ≤ (W + C₁) * h := by
    have h2 : ‖F - z‖ ≤ ‖F - z - h • w‖ + ‖h • w‖ := by
      have := norm_add_le (F - z - h • w) (h • w); rwa [sub_add_cancel] at this
    rw [norm_smul, Real.norm_of_nonneg h0.le] at h2
    have h3 := mul_le_mul_of_nonneg_left nw h0.le
    have h4 : C₁ * h ^ 2 ≤ C₁ * h := by gcongr; nlinarith
    linarith
  have m2 : m ^ 2 ≤ (m + 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have m3 : m + 2 ≤ (m + 2) ^ 2 := by nlinarith
  have box : ∀ x : ℝ × ℝ, |x.1| ≤ (m + 2) ^ 2 + W + C₁ → |x.2| ≤ (m + 2) ^ 2 + W + C₁ → x ∈ Icc (-A) A ×ˢ Icc (-A) A :=
    fun x h1 h2 => by rw [hA]; exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have zB : z ∈ Icc (-A) A ×ˢ Icc (-A) A := box z (by rw [abs_of_nonneg R0]; linarith) (by linarith)
  have dF : ‖F - z‖ ≤ W + C₁ := nd.trans (mul_le_of_le_one_right (by positivity) h1)
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at dF
  have FB : F ∈ Icc (-A) A ×ˢ Icc (-A) A := by
    refine box F ?_ ?_
    · have := abs_add_le (F.1 - z.1) z.1
      rw [sub_add_cancel, abs_of_nonneg R0] at this
      have h5 : |F.1 - z.1| ≤ W + C₁ := dF.1
      linarith
    · have := abs_add_le (F.2 - z.2) z.2
      rw [sub_add_cancel] at this
      have h5 : |F.2 - z.2| ≤ W + C₁ := dF.2
      linarith
  have B1 : ∀ ω, obs (stepK h σ d κ ν K (s, ω)) ∈ Icc (-A) A ×ˢ Icc (-A) A := fun ω => by
    have h2 : ‖(stepK h σ d κ ν K (s, ω)).1‖ ≤ m + 2 := by
      have := norm_sub_norm_le (stepK h σ d κ ν K (s, ω)).1 s.1
      have : ‖(stepK h σ d κ ν K (s, ω)).1 - s.1‖ ≤ h := step_norm h0.le s _
      linarith
    have h3 : (obs (stepK h σ d κ ν K (s, ω))).1 ≤ (m + 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 : 0 ≤ (obs (stepK h σ d κ ν K (s, ω))).1 := sq_nonneg _
    have h5 := abs_le_of_sq_le_sq ((obs_le _).trans h3) (by linarith)
    exact box _ (by rw [abs_of_nonneg h4]; linarith) (by linarith)
  -- the mean of `V` after the step
  obtain ⟨L1, L2⟩ := HV F FB
  have n1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have n2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have E1 : |∫ ω, V (obs (stepK h σ d κ ν K (s, ω))) ∂NL E - V F| ≤ C₂ * S * (h / d ^ 2) := by
    rw [hS]
    refine near_two_abs (V := V) (l := fderiv ℝ V F (1, 0)) (m := fderiv ℝ V F (0, 1)) N1 N2 cV.continuous.measurable ε0 ?_ ?_
      fun ω => ?_
    · have := (fderiv ℝ V F).le_opNorm (1, 0); rw [n1, mul_one] at this; exact this.trans L1
    · have := (fderiv ℝ V F).le_opNorm (0, 1); rw [n2, mul_one] at this; exact this.trans L1
    · have := L2 _ (B1 ω)
      change |V (obs (stepK h σ d κ ν K (s, ω))) - V F - (fderiv ℝ V F (1, 0) * ((obs (stepK h σ d κ ν K (s, ω))).1 - F.1) +
        fderiv ℝ V F (0, 1) * ((obs (stepK h σ d κ ν K (s, ω))).2 - F.2))| ≤
          C₂ * (((obs (stepK h σ d κ ν K (s, ω))).1 - F.1) ^ 2 + ((obs (stepK h σ d κ ν K (s, ω))).2 - F.2) ^ 2)
      obtain ⟨y, hy⟩ : ∃ y, y = obs (stepK h σ d κ ν K (s, ω)) := ⟨_, rfl⟩
      rw [← hy] at this ⊢
      have e : fderiv ℝ V F (y - F) = fderiv ℝ V F (1, 0) * (y.1 - F.1) + fderiv ℝ V F (0, 1) * (y.2 - F.2) := by
        have : y - F = (y.1 - F.1) • ((1 : ℝ), (0 : ℝ)) + (y.2 - F.2) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      rw [← e]
      refine this.trans (mul_le_mul_of_nonneg_left ?_ C20)
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases max_cases |y.1 - F.1| |y.2 - F.2| with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e, sq_abs]
      · linarith [sq_nonneg (y.2 - F.2)]
      · linarith [sq_nonneg (y.1 - F.1)]
  -- `V` at the image of the limit map
  obtain ⟨G1, G2⟩ := HV z zB
  have E2 : |V F - V z| ≤ (C₂ * (W + C₁) + C₂ * (W + C₁) ^ 2) * h := by
    have t1 := G2 F FB
    have t2 := (fderiv ℝ V z).le_opNorm (F - z)
    rw [Real.norm_eq_abs] at t2
    have t3 : ‖fderiv ℝ V z‖ * ‖F - z‖ ≤ C₂ * ((W + C₁) * h) := mul_le_mul G1 nd (norm_nonneg _) C20
    have t4 : ‖F - z‖ ^ 2 ≤ ((W + C₁) * h) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) nd 2
    have t5 := mul_le_mul_of_nonneg_left t4 C20
    have t6 : h ^ 2 ≤ h := by nlinarith
    have t7 := mul_le_mul_of_nonneg_left t6 (by positivity : 0 ≤ C₂ * (W + C₁) ^ 2)
    have t8 := abs_add_le (V F - V z - fderiv ℝ V z (F - z)) (fderiv ℝ V z (F - z))
    rw [sub_add_cancel] at t8
    linarith
  have p1 : 0 ≤ C₂ * S := by positivity
  have p2 : 0 ≤ C₂ * (W + C₁) + C₂ * (W + C₁) ^ 2 := by positivity
  constructor
  · have t1 := abs_add_le (∫ ω, V (obs (stepK h σ d κ ν K (s, ω))) ∂NL E - V F) (V F - V z)
    rw [sub_add_sub_cancel] at t1
    have t2 := mul_le_mul_of_nonneg_left ε2 p1
    linarith
  · intro _
    have := mul_nonneg p2 ε0
    rw [hz, ← hF]
    linarith

set_option maxHeartbeats 1000000 in
/-- The means of `R` and `Q` from the second moment of the distance to the fixed point. -/
theorem mean_auxK {γn Γ C₀ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (C00 : 0 ≤ C₀) : ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ c' : ℝ, ∃ C₁,
    0 ≤ C₁ ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (N : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Ns N c' d → h ≤ h₁ → ∀ R₀ : ℝ, |R₀ - 1| ≤ C₀ * h →
      LocalContraction.KK γn h R₀ 0 = 1 →
      ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stat (stepK h σ d κ ν N) (NL E) μ →
        Integrable (fun s => ((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2) μ → Integrable (fun s => (obs s).1) μ ∧
          |∫ s, (obs s).1 ∂μ - R₀| ≤ C₁ * (1 / d ^ 2 + ∫ s, (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2) ∂μ) ∧
          |∫ s, (obs s).2 ∂μ| ≤ C₁ * (1 / d ^ 2 + ∫ s, (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2) ∂μ) := by
  obtain ⟨ha, ha0, ha1, HA⟩ := test_fnK hγ hΓ (by norm_num : (0 : ℝ) ≤ 4) contDiff_V1 fun z hz => (cut_zero hz).1
  obtain ⟨hb, hb0, hb1, HB⟩ := test_fnK hγ hΓ (by norm_num : (0 : ℝ) ≤ 4) contDiff_V2 fun z hz => (cut_zero hz).2
  obtain ⟨Ck, hk, Ck0, hk0, hk1, hk4, HK⟩ := KK_lin hγ C00
  refine ⟨min (min ha hb) (min hk (1 / (2 * (Γ + Ck + 1)))), by positivity, fun c' => ?_⟩
  obtain ⟨Ca, Ca0, HA⟩ := HA c'
  obtain ⟨Cb, Cb0, HB⟩ := HB c'
  obtain ⟨Ct, hCt⟩ : ∃ Ct, Ct = Ca + Cb := ⟨_, rfl⟩
  have Ct0 : 0 ≤ Ct := by rw [hCt]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = 16 * Ct + 9 * Ck + 4 * Γ + 8 := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨(4 + 12 * Γ + 6 * Ck) * A + 3 * A, by positivity, ?_⟩
  intro E _ _ _ _ _ N h σ d κ ν P NK hh R₀ hR hK μ hμ St iq
  have h0 := P.par.h0
  have hha : h ≤ ha := (hh.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hhb : h ≤ hb := (hh.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hhk : h ≤ hk := (hh.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h1 : h ≤ 1 := hha.trans ha1
  have hs : h * (2 * (Γ + Ck + 1)) ≤ 1 := by
    have := (hh.trans (min_le_right _ _)).trans (min_le_right _ _); rwa [le_div_iff₀ (by positivity)] at this
  have hΓh : Γ * h ≤ 1 / 2 := by have := mul_nonneg h0.le Ck0; linarith
  have hCk : h * Ck ≤ 1 / 2 := by have := mul_nonneg h0.le hΓ; linarith
  obtain ⟨g, g0, g1, hg⟩ := DstarLocal.Reg.refresh P
  have gh : g * h ≤ 1 / 2 := (mul_le_mul_of_nonneg_right g1 h0.le).trans hΓh
  obtain ⟨l, m, hl, hl', hm, HL⟩ := HK h R₀ h0 hhk hR hK
  have hR4 : |R₀ - 1| ≤ 1 / 4 := hR.trans ((mul_le_mul_of_nonneg_left hhk C00).trans hk4)
  obtain ⟨i, hi⟩ : ∃ i, i = 1 / d ^ 2 := ⟨_, rfl⟩
  have i0 : 0 ≤ i := by rw [hi]; positivity
  have hhi : h / d ^ 2 = h * i := by rw [hi]; ring
  -- near the fixed point the cut-off is inactive
  have near : ∀ s : E × Dir E, |(obs s).1 - R₀| ≤ 1 / 4 → |(obs s).2| ≤ 1 / 4 → ‖s.1‖ < √4 + 1 ∧ (obs s).1 ≤ 3 ∧
      (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).1 ≤ 3 ∧
      (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).1 = (obs s).1 + 2 * h * (obs s).2 + h ^ 2 *
          (1 - LocalContraction.KK γn h (obs s).1 (obs s).2) ∧
      (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).2 = (1 - g * h) * ((obs s).2 + h * (1 - LocalContraction.KK γn h (obs s).1 (obs s).2)) ∧
      |LocalContraction.KK γn h (obs s).1 (obs s).2 - 1 - (l * ((obs s).1 - R₀) + m * (obs s).2)| ≤
        Ck * (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2) := fun s h2 h3 => by
    have k := HL _ _ h2 h3
    have e1 : (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).1 = (obs s).1 + 2 * h * (obs s).2 + h ^ 2 *
        (1 - LocalContraction.KK γn h (obs s).1 (obs s).2) := by
      simp only [Fl]; rw [P.s_eq, F1_eq]
    have e2 : (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).2 = (1 - g * h) * ((obs s).2 + h *
        (1 - LocalContraction.KK γn h (obs s).1 (obs s).2)) := by
      simp only [Fl]; rw [P.s_eq, hg, F2_eq]
    have eR : (obs s).1 = ‖s.1‖ ^ 2 := rfl
    obtain ⟨a1, a2⟩ := abs_le.mp h2
    obtain ⟨b1, b2⟩ := abs_le.mp h3
    obtain ⟨r1, r2⟩ := abs_le.mp hR4
    have R3 : (obs s).1 ≤ 3 / 2 := by linarith
    refine ⟨?_, by linarith, ?_, e1, e2, k⟩
    · have : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
      rw [this]
      have : ‖s.1‖ ≤ 2 := by
        refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
        rw [← eR]; linarith
      linarith
    · rw [e1]
      generalize (obs s).1 = R at *
      generalize (obs s).2 = Q at *
      generalize LocalContraction.KK γn h R Q = K at *
      have u2 : (R - R₀) ^ 2 + Q ^ 2 ≤ 1 / 8 := by
        have x1 := sq_le_sq' a1 a2
        have x2 := sq_le_sq' b1 b2
        linarith
      have k1 := (abs_le.mp k).1
      have k2 : |l * (R - R₀) + m * Q| ≤ Ck / 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ l)]
        have y1 := mul_le_mul hl' h2 (abs_nonneg _) Ck0
        have y2 := mul_le_mul hm h3 (abs_nonneg _) Ck0
        linarith
      have k3 := (abs_le.mp k2).1
      have k4 := mul_le_mul_of_nonneg_left u2 Ck0
      have k5 : 1 - K ≤ Ck := by linarith
      have k6 : h ^ 2 * (1 - K) ≤ 1 / 2 := by
        have z1 := mul_le_mul_of_nonneg_left k5 (sq_nonneg h)
        have z2 : h ^ 2 * Ck ≤ h * Ck := by
          have : h ^ 2 ≤ h := by nlinarith
          exact mul_le_mul_of_nonneg_right this Ck0
        linarith
      have k7 : 2 * h * Q ≤ 1 / 2 := by nlinarith
      linarith
  have mo := measurable_obs (E := E)
  have m1 : Measurable fun s : E × Dir E => V1 (obs s) := contDiff_V1.continuous.measurable.comp mo
  have m2 : Measurable fun s : E × Dir E => V2 (obs s) := contDiff_V2.continuous.measurable.comp mo
  obtain ⟨j1, S1⟩ := stat_integral (μ := μ) (P := NL E) (st := fun s ω => stepK h σ d κ ν N (s, ω)) measurable_stepK St m1
    fun s => (cut_bdd (obs_le s)).1
  obtain ⟨j2, S2⟩ := stat_integral (μ := μ) (P := NL E) (st := fun s ω => stepK h σ d κ ν N (s, ω)) measurable_stepK St m2
    fun s => (cut_bdd (obs_le s)).2
  -- integrability of the coordinates
  have iu : Integrable (fun s : E × Dir E => (obs s).1 - R₀) μ := by
    refine ((integrable_const (1 : ℝ)).add iq).mono' (by fun_prop) (.of_forall fun s => ?_)
    rw [Real.norm_eq_abs]
    change |(obs s).1 - R₀| ≤ 1 + (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2)
    nlinarith [sq_abs ((obs s).1 - R₀), sq_nonneg (|(obs s).1 - R₀| - 1), sq_nonneg (obs s).2]
  have iv : Integrable (fun s : E × Dir E => (obs s).2) μ := by
    refine ((integrable_const (1 : ℝ)).add iq).mono' (by fun_prop) (.of_forall fun s => ?_)
    rw [Real.norm_eq_abs]
    change |(obs s).2| ≤ 1 + (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2)
    nlinarith [sq_abs (obs s).2, sq_nonneg (|(obs s).2| - 1), sq_nonneg ((obs s).1 - R₀)]
  have iR : Integrable (fun s : E × Dir E => (obs s).1) μ := by
    have := iu.add (integrable_const R₀)
    refine this.congr (.of_forall fun s => ?_)
    simp
  obtain ⟨a, ea⟩ : ∃ a, a = ∫ s, ((obs s).1 - R₀) ∂μ := ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ b, b = ∫ s, (obs s).2 ∂μ := ⟨_, rfl⟩
  obtain ⟨M, eM⟩ : ∃ M, M = ∫ s, (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2) ∂μ := ⟨_, rfl⟩
  have ea' : ∫ s, (obs s).1 ∂μ - R₀ = a := by rw [ea, integral_sub iR (integrable_const _)]; simp
  rw [ea', ← eb, ← eM, ← hi]
  have iL : Integrable (fun s : E × Dir E => l * ((obs s).1 - R₀) + m * (obs s).2) μ := (iu.const_mul l).add (iv.const_mul m)
  have eL : ∫ s, (l * ((obs s).1 - R₀) + m * (obs s).2) ∂μ = l * a + m * b := by
    rw [integral_add (iu.const_mul l) (iv.const_mul m), integral_const_mul, integral_const_mul, ea, eb]
  have iB : Integrable (fun s : E × Dir E => A * h * (i + (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2))) μ :=
    ((integrable_const i).add iq).const_mul _
  have eB : ∫ s, A * h * (i + (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2)) ∂μ = A * h * (i + M) := by
    rw [integral_const_mul, integral_add (integrable_const i) iq, eM]; simp
  -- the equation from `Q`
  have E1 : |g * b + (1 - g * h) * (l * a + m * b)| ≤ A * (i + M) := by
    have i1 : Integrable (fun s : E × Dir E => g * (obs s).2 + (1 - g * h) * (l * ((obs s).1 - R₀) + m * (obs s).2)) μ :=
      (iv.const_mul g).add (iL.const_mul _)
    have e : ∫ s, (∫ ω, V1 (obs (stepK h σ d κ ν N (s, ω))) ∂NL E - V1 (obs s) + h * (g * (obs s).2 + (1 - g * h) *
        (l * ((obs s).1 - R₀) + m * (obs s).2))) ∂μ = h * (g * b + (1 - g * h) * (l * a + m * b)) := by
      rw [integral_add j1 (i1.const_mul h), S1, integral_const_mul, integral_add (iv.const_mul g) (iL.const_mul _),
        integral_const_mul, integral_const_mul, eL, eb, zero_add]
    have t : |h * (g * b + (1 - g * h) * (l * a + m * b))| ≤ A * h * (i + M) := by
      rw [← e, ← eB]
      refine (abs_integral_le_integral_abs).trans (integral_mono (j1.add (i1.const_mul h)).abs iB fun s => ?_)
      rw [hA]
      refine point_Q (F := (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).2) (K := LocalContraction.KK γn h (obs s).1 (obs s).2)
        Ct0 g0 g1 h0.le
        (by linarith) hl hl' hm i0 ?_ fun h2 h3 => ?_
      · refine (HA E N h σ d κ ν P NK hha s).1.trans (mul_le_mul_of_nonneg_right ?_ h0.le)
        rw [hCt]; linarith
      · obtain ⟨n1, n2, n3, -, n5, n6⟩ := near s h2 h3
        have x := (HA E N h σ d κ ν P NK hha s).2 n1
        rw [(cut_one n3).1, hhi] at x
        refine ⟨x.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)), (cut_one n2).1, n5, n6⟩
        rw [hCt]; linarith
    rw [abs_mul, abs_of_pos h0] at t
    have : h * |g * b + (1 - g * h) * (l * a + m * b)| ≤ h * (A * (i + M)) := by linarith
    exact le_of_mul_le_mul_left this h0
  -- the equation from `R`
  have E2 : |2 * b - h * (l * a + m * b)| ≤ A * (i + M) := by
    have i1 : Integrable (fun s : E × Dir E => 2 * (obs s).2 - h * (l * ((obs s).1 - R₀) + m * (obs s).2)) μ :=
      (iv.const_mul 2).sub (iL.const_mul _)
    have e : ∫ s, (∫ ω, V2 (obs (stepK h σ d κ ν N (s, ω))) ∂NL E - V2 (obs s) - h * (2 * (obs s).2 - h *
        (l * ((obs s).1 - R₀) + m * (obs s).2))) ∂μ = -(h * (2 * b - h * (l * a + m * b))) := by
      rw [integral_sub j2 (i1.const_mul h), S2, integral_const_mul, integral_sub (iv.const_mul 2) (iL.const_mul _),
        integral_const_mul, integral_const_mul, eL, eb, zero_sub]
    have t : |h * (2 * b - h * (l * a + m * b))| ≤ A * h * (i + M) := by
      rw [← abs_neg, ← e, ← eB]
      refine (abs_integral_le_integral_abs).trans (integral_mono (j2.sub (i1.const_mul h)).abs iB fun s => ?_)
      rw [hA]
      refine point_R (F := (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).1) (K := LocalContraction.KK γn h (obs s).1 (obs s).2)
          (R := (obs s).1)
        Ct0 hΓ h0.le h1 hl hl' hm i0 ?_ fun h2 h3 => ?_
      · refine (HB E N h σ d κ ν P NK hhb s).1.trans (mul_le_mul_of_nonneg_right ?_ h0.le)
        rw [hCt]; linarith
      · obtain ⟨n1, n2, n3, n4, -, n6⟩ := near s h2 h3
        have x := (HB E N h σ d κ ν P NK hhb s).2 n1
        rw [(cut_one n3).2, hhi] at x
        refine ⟨x.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)), (cut_one n2).2, n4, n6⟩
        rw [hCt]; linarith
    rw [abs_mul, abs_of_pos h0] at t
    have : h * |2 * b - h * (l * a + m * b)| ≤ h * (A * (i + M)) := by linarith
    exact le_of_mul_le_mul_left this h0
  obtain ⟨r1, r2⟩ := solve_two g0 g1 h0.le h1 hΓh hl hm E1 E2
  have M0 : 0 ≤ i + M := by
    have : 0 ≤ M := by rw [eM]; exact integral_nonneg fun s => by positivity
    linarith
  have x1 : 0 ≤ A * (i + M) := mul_nonneg A0 M0
  have x2 : 0 ≤ (4 + 12 * Γ + 6 * Ck) * (A * (i + M)) := by positivity
  exact ⟨iR, by linarith, by linarith⟩

end RTS.StepUMean
