import RTS.Concentration.UniformStep.RadialLyapunovKick

/-!
# Drift of `cosh((|Y| + C₂ ph - l₀)₊)` (`lem:unif-far`, used for `thm:uniform`)

`far_drift`: with constants that depend only on the frictions, `E f₁ ≤ f - (h/8) sinh(y₊) + C(h² + h/D) f`, for all states and
all `h ≤ h₁`. Large radii, where one kick turns the direction completely, are included.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.DstarFar

open Sampler NoisyStep DstarNear DstarMoments DstarKick DstarState DstarTurn DstarRadial DstarIncr StepMoments

/-! ### The increment without noise is at most `-h/8` -/

section turn
variable {h ρ₀ C₂ t τ Γ μ : ℝ}

theorem turn_down (h0 : 0 < h) (hr : 1 - Γ * h ≤ ρ₀) (hΓ : 0 ≤ Γ) (hΓ1 : 6 * (Γ * h) ≤ 1) (hC : 0 ≤ C₂)
    (hC' : 4 * (C₂ * Γ ^ 2) * h ≤ 1) (hτ : τ ≤ -(1 / 2)) : Bf h ρ₀ C₂ t (h / 16) τ ≤ -(h / 8) := by
  refine Bf_down (x := Γ * h) h0 hr (by linarith) (by positivity) hC le_rfl hτ ?_
  have := mul_le_mul_of_nonneg_right hC' h0.le
  have e : C₂ * (Γ * h) ^ 2 = 4 * (C₂ * Γ ^ 2) * h * h / 4 := by ring
  rw [e]; linarith

theorem turn_mid (h0 : 0 < h) (r1 : ρ₀ ≤ 1) (hr : 1 - Γ * h ≤ ρ₀) (hΓ : 0 ≤ Γ) (hΓ1 : 6 * (Γ * h) ≤ 1) (hC : 0 ≤ C₂)
    (hC' : 4 * (C₂ * Γ ^ 2) * h ≤ 1) (hμ : 9 * (μ * h) ≤ 1) (μ1 : 2 * Γ ≤ μ) (μ2 : 6 ≤ C₂ * μ) (t2 : t ≤ 1 / 2) (τ1 : τ ≤ 1)
    (hτ : τ ≤ t - μ * h) : Bf h ρ₀ C₂ t (h / 16) τ ≤ -(h / 8) := by
  rcases le_total τ (-(1 / 2)) with H | H
  · exact turn_down h0 hr hΓ hΓ1 hC hC' H
  · have m0 : 0 ≤ μ * h := mul_nonneg (by linarith) h0.le
    have := mul_le_mul_of_nonneg_right μ1 h0.le
    have := mul_le_mul_of_nonneg_right μ2 h0.le
    exact Bf_mid (x := Γ * h) h0 r1 hr (by linarith) hC le_rfl t2 (by linarith) τ1 m0 (by linarith) (by linarith) hτ
      (by linarith)

end turn

section kick
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem kick_arg {Y : E} (hY : Y ≠ 0) (l r : ℝ) (ζ : E) :
    l • (-Y + r • ζ) = -((l * ‖Y‖) • (‖Y‖⁻¹ • Y)) + (l * r) • ζ := by
  have n0 : ‖Y‖ ≠ 0 := norm_ne_zero_iff.mpr hY
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ n0, mul_one, smul_add, smul_neg, smul_smul]

theorem unit_of {Y : E} (hY : Y ≠ 0) : ‖‖Y‖⁻¹ • Y‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hY)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Steps for which the kick turns the direction by a bounded amount. -/
theorem regionI {γn Γ h σ d κ ν C₂ μ : ℝ} (P : Reg E γn Γ h σ d κ ν) (hΓ : 0 ≤ Γ) (h1 : h ≤ 1) (hs : 2 * γn * h ≤ 1)
    (hΓ1 : 6 * (Γ * h) ≤ 1) (hC : C₂ = 9 / γn) (hC' : 4 * (C₂ * Γ ^ 2) * h ≤ 1) (hμ : 9 * (μ * h) ≤ 1) (μ1 : 2 * Γ ≤ μ)
    (μ2 : 6 ≤ C₂ * μ) {Y : E} (u : Dir E) (Y0 : 72 * γn + 5 * μ < ‖Y‖) (Y1 : κ * h * ‖Y‖ ≤ 1) :
    ∃ X : E → ℝ, (∀ ζ, Bf h (1 / √(1 + ν ^ 2 * d ^ 2)) C₂ ⟪‖Y‖⁻¹ • Y, (u : E)⟫ (h / 16)
        ⟪‖Y‖⁻¹ • Y, (KK ((κ * h) • (-Y + (σ / d) • ζ)) u : E)⟫ ≤ X ζ) ∧
      Bd (stdGaussian E) X (-(h / 8) + Cs C₂ (Ks (2 * γn) (Kb CK MG)) * (h / d ^ 2))
        (2 * ((-(h / 8)) ^ 2 + Cs C₂ (Ks (2 * γn) (Kb CK MG)) * (h / d ^ 2))) := by
  have h0 := P.par.h0
  have hγ := P.gn
  have d0 := P.dpos
  have hsq := P.s_eq
  obtain ⟨k1, k2, k3⟩ := P.kap
  obtain ⟨ρ0, ρ1⟩ := P.rho
  have hr := P.href
  obtain ⟨ε0, ε1⟩ := P.eps_le h1
  have C0 : 0 < C₂ := by rw [hC]; positivity
  have μ0 : 0 ≤ μ := by linarith
  have ρpos : 0 < ‖Y‖ := by nlinarith
  have Yn : Y ≠ 0 := norm_pos_iff.mp ρpos
  have na := unit_of Yn
  generalize 1 / √(1 + ν ^ 2 * d ^ 2) = ρ₀ at *
  have N := (near_kick h0 d0 P.par.hD P.par.h16 k1 k3 (by rw [hsq]; exact hs) (v := ‖Y‖⁻¹ • Y) u na.le Y1).scale
    (ε' := h / d ^ 2) (C := 2 * γn) (by positivity) (by rw [hsq, mul_div_assoc])
  obtain ⟨ϱ, hϱ⟩ : ∃ ϱ, ϱ = κ * h * ‖Y‖ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = κ ^ 2 * (σ ^ 2 * h ^ 2) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ⟪‖Y‖⁻¹ • Y, (u : E)⟫ := ⟨_, rfl⟩
  have tb := inner_dir_le na.le u
  rw [← ht] at tb
  obtain ⟨t1, t2⟩ := abs_le.mp tb
  have es : skel (κ * h) (κ ^ 2 * (σ ^ 2 * h ^ 2)) ⟪‖Y‖⁻¹ • Y, (u : E)⟫ ⟪‖Y‖⁻¹ • Y, Y⟫ ⟪(u : E), Y⟫ (‖Y‖ ^ 2) =
      tau t ϱ n 0 := by
    have e1 : ⟪‖Y‖⁻¹ • Y, Y⟫ = ‖Y‖ := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp
    have e2 : ⟪(u : E), Y⟫ = t * ‖Y‖ := by rw [ht, real_inner_smul_left, real_inner_comm]; field_simp
    rw [e1, e2, ← ht, ← hn, skel, tau, hϱ]
    have e3 : -(κ * h * (t * ‖Y‖)) = -(t * (κ * h * ‖Y‖)) + 0 := by ring
    have e4 : (κ * h) ^ 2 * ‖Y‖ ^ 2 = (κ * h * ‖Y‖) ^ 2 := by ring
    rw [e3, e4]; ring
  rw [es] at N
  rw [← hϱ] at Y1
  have κ0 : 0 < κ := by linarith
  have ϱ0 : 0 ≤ ϱ := by rw [hϱ]; positivity
  have ϱl : h * (72 * γn + 5 * μ) ≤ ϱ := by
    calc h * (72 * γn + 5 * μ) ≤ 1 * h * ‖Y‖ := by rw [one_mul]; gcongr
      _ ≤ _ := by rw [hϱ]; gcongr
  have κ2 : 1 ≤ κ ^ 2 ∧ κ ^ 2 ≤ 9 / 4 := ⟨one_le_pow₀ k1, by nlinarith⟩
  have nl : 2 * γn * h ≤ n := by rw [hn, hsq]; exact le_mul_of_one_le_left (by positivity) κ2.1
  have nu : n ≤ 9 / 4 * (2 * γn * h) := by rw [hn, hsq]; exact mul_le_mul_of_nonneg_right κ2.2 (by positivity)
  have n0 : 0 ≤ n := le_trans (by positivity) nl
  have hμ0 : 0 ≤ h * μ := by positivity
  have nϱ : n ≤ ϱ / 16 := by linarith
  have hw : (-(t * ϱ) + 0) ^ 2 ≤ ϱ ^ 2 + n := by
    have : t ^ 2 * ϱ ^ 2 ≤ 1 * ϱ ^ 2 := by gcongr; rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) tb
    nlinarith
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = tau t ϱ n 0 := ⟨_, rfl⟩
  have main : τ ≤ 1 ∧ Bf h ρ₀ C₂ t (h / 16) τ ≤ -(h / 8) := by
    rcases le_total (1 / 2) t with c | c
    · have T := small_up hw c t2 ϱ0 Y1 n0 (by linarith)
      rw [← hτ] at T
      refine ⟨by linarith, Bf_up (m := γn * h / 4) h0 ρ0 ρ1 C0.le le_rfl c (by linarith) (by positivity) (by linarith)
        (by linarith) ?_⟩
      have : C₂ * (γn * h / 4) = 9 / 4 * h := by rw [hC]; field_simp
      rw [this]; linarith
    · rcases le_total (-(1 / 2)) t with c' | c'
      · have T := small_mid hw c' c ϱ0 Y1 n0 nϱ
        rw [← hτ] at T
        have : 0 ≤ h * γn := by positivity
        exact ⟨by linarith, turn_mid h0 ρ1 hr hΓ hΓ1 C0.le hC' hμ μ1 μ2 c (by linarith) (by linarith)⟩
      · have T := small_down hw t1 c' ϱ0 n0 nϱ
        rw [← hτ] at T
        exact ⟨by linarith, turn_down h0 hr hΓ hΓ1 C0.le hC' T⟩
  rw [← hτ] at N
  have f1 : ∀ ζ : E, ⟪‖Y‖⁻¹ • Y, (KK ((κ * h) • (-Y + (σ / d) • ζ)) u : E)⟫ ≤ 1 :=
    fun ζ => (le_abs_self _).trans (inner_dir_le na.le _)
  have B := (Bd.const (P := stdGaussian E) (-(h / 8))).add
    (near_incr (α := h / 2 * (1 + ρ₀)) N ε0 f1 main.1 ρ0.le ρ1 (by
      rw [abs_of_nonneg (by positivity)]; nlinarith) C0.le)
  refine ⟨_, fun ζ => ?_, B⟩
  have m2 := main.2
  rw [← ht]
  unfold Bf at m2 ⊢
  linarith

/-- Steps for which one kick turns the direction completely. -/
theorem regionII {γn Γ h σ d κ ν C₂ μ B₁ : ℝ} (P : Reg E γn Γ h σ d κ ν) (hΓ : 0 ≤ Γ) (h1 : h ≤ 1) (hs : 2 * γn * h ≤ 1)
    (hΓ1 : 6 * (Γ * h) ≤ 1) (hC : C₂ = 9 / γn) (hC' : 4 * (C₂ * Γ ^ 2) * h ≤ 1) (hμ : 9 * (μ * h) ≤ 1) (μ1 : 2 * Γ ≤ μ)
    (μ2 : 6 ≤ C₂ * μ) (hB : B₁ = C₂ * (6 * 10 ^ 7) + 2 ^ 20 * (3 + 9 / 4 * C₂) + 128 * C₂) {Y : E} (u : Dir E)
    (Y1 : 1 ≤ κ * h * ‖Y‖) :
    ∃ X : E → ℝ, (∀ ζ, Bf h (1 / √(1 + ν ^ 2 * d ^ 2)) C₂ ⟪‖Y‖⁻¹ • Y, (u : E)⟫ (h / 16)
        ⟪‖Y‖⁻¹ • Y, (KK ((κ * h) • (-Y + (σ / d) • ζ)) u : E)⟫ ≤ X ζ) ∧
      ∃ α β δ : ℝ, 0 ≤ β ∧ 0 ≤ δ ∧ α ^ 2 ≤ 4 * h ^ 2 ∧ α - β * (2 * γn * h) ≤ -(h / 8) ∧ β ≤ C₂ ∧ δ ≤ 15000 * C₂ ∧
        Bd (stdGaussian E) X (α - β * (κ ^ 2 * (2 * γn * h)) + (β + δ) * MM 1 * (κ ^ 2 * (2 * γn * h) / d ^ 2) +
          B₁ * (2 * (1 + MM 1)) * (κ ^ 2 * (2 * γn * h)) ^ 2)
          (4 * (α ^ 2 + (β ^ 2 + δ ^ 2) * (2 * (1 + MM 1)) * (κ ^ 2 * (2 * γn * h)) ^ 2 +
            B₁ ^ 2 * (8 * (1 + MM 2)) * (κ ^ 2 * (2 * γn * h)) ^ 4)) := by
  have h0 := P.par.h0
  have hγ := P.gn
  have d0 := P.dpos
  have hsq := P.s_eq
  obtain ⟨k1, k2, k3⟩ := P.kap
  obtain ⟨ρ0, ρ1⟩ := P.rho
  have hr := P.href
  have C0 : 0 < C₂ := by rw [hC]; positivity
  have Yn : Y ≠ 0 := fun h => by rw [h, norm_zero, mul_zero] at Y1; norm_num at Y1
  have na := unit_of Yn
  generalize 1 / √(1 + ν ^ 2 * d ^ 2) = ρ₀ at *
  have B0 : 0 ≤ B₁ := by rw [hB]; positivity
  obtain ⟨m, hm1, -, H⟩ := kick_split na u
  obtain ⟨t, ht⟩ : ∃ t, t = ⟪‖Y‖⁻¹ • Y, (u : E)⟫ := ⟨_, rfl⟩
  have tb := inner_dir_le na.le u
  rw [← ht] at tb H ⊢
  obtain ⟨t1, t2⟩ := abs_le.mp tb
  obtain ⟨c, hc⟩ : ∃ c, c = κ * h * (σ / d) := ⟨_, rfl⟩
  have cw : c ^ 2 * d ^ 2 = κ ^ 2 * (2 * γn * h) := by rw [hc, ← hsq]; field_simp
  obtain ⟨L, hL⟩ : ∃ L, L = κ * h * ‖Y‖ := ⟨_, rfl⟩
  rw [← hL] at Y1
  have earg : ∀ ζ : E, (κ * h) • (-Y + (σ / d) • ζ) = -(L • (‖Y‖⁻¹ • Y)) + c • ζ := fun ζ => by
    rw [kick_arg Yn, hL, hc]
  -- both cases on the event that the noise is small, and its complement
  have good : ∀ ζ : E, ‖c • ζ‖ ≤ 1 / 32 →
      (1 / 2 ≤ t → Bf h ρ₀ C₂ t (h / 16) ⟪‖Y‖⁻¹ • Y, (KK ((κ * h) • (-Y + (σ / d) • ζ)) u : E)⟫ ≤
        2 * h - C₂ / 8 * (‖c • ζ‖ ^ 2 - ⟪‖Y‖⁻¹ • Y, c • ζ⟫ ^ 2) + 15000 * C₂ * ⟪m, c • ζ⟫ ^ 2 +
          C₂ * (6 * 10 ^ 7) * (‖c • ζ‖ ^ 2) ^ 2) ∧
      (t ≤ 1 / 2 → Bf h ρ₀ C₂ t (h / 16) ⟪‖Y‖⁻¹ • Y, (KK ((κ * h) • (-Y + (σ / d) • ζ)) u : E)⟫ ≤ -(h / 8)) := by
    intro ζ hN
    have τ1 : ⟪‖Y‖⁻¹ • Y, (KK ((κ * h) • (-Y + (σ / d) • ζ)) u : E)⟫ ≤ 1 := (le_abs_self _).trans (inner_dir_le na.le _)
    obtain ⟨g1, g2, g3, g4⟩ := H L (c • ζ)
    rw [earg] at τ1 ⊢
    rw [g4] at τ1 ⊢
    have ab : |⟪‖Y‖⁻¹ • Y, c • ζ⟫| ≤ 1 / 32 := by
      refine (abs_real_inner_le_norm _ _).trans ?_; rw [na, one_mul]; exact hN
    have N2 : ‖c • ζ‖ ^ 2 ≤ 1 / 1024 := (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans (by norm_num)
    have x0 := sq_nonneg ⟪‖Y‖⁻¹ • Y, c • ζ⟫
    have y0 := sq_nonneg ⟪m, c • ζ⟫
    have ϱh : 1 / 2 ≤ L - ⟪‖Y‖⁻¹ • Y, c • ζ⟫ := by have := (abs_le.mp ab).2; linarith
    generalize L - ⟪‖Y‖⁻¹ • Y, c • ζ⟫ = ϱ at *
    generalize ⟪‖Y‖⁻¹ • Y, c • ζ⟫ ^ 2 = x at *
    generalize ‖c • ζ‖ ^ 2 = z at *
    have t3 : t ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) tb
    have G1 : |√(1 - t ^ 2) * ⟪m, c • ζ⟫| ≤ 1 / 32 := by
      refine abs_le_of_sq_le_sq ?_ (by norm_num)
      rw [g2]
      have : (1 - t ^ 2) * ⟪m, c • ζ⟫ ^ 2 ≤ 1 * ⟪m, c • ζ⟫ ^ 2 := by gcongr; linarith [sq_nonneg t]
      norm_num; linarith
    generalize ⟪m, c • ζ⟫ ^ 2 = g at *
    generalize √(1 - t ^ 2) * ⟪m, c • ζ⟫ = G at *
    constructor
    · intro c1
      have T := big_up g3 c1 t2 ϱh (by linarith) g2.le y0 g1 τ1
      exact Bf_big h0 ρ0 ρ1 C0.le le_rfl c1 t2 τ1 (by linarith) (by linarith) y0 (by linarith) (by linarith) T
    · intro c1
      rcases le_total (-(1 / 2)) t with c' | c'
      · have T := big_mid g3 c' c1 ϱh (by linarith) (by linarith) G1
        exact turn_mid h0 ρ1 hr hΓ hΓ1 C0.le hC' hμ μ1 μ2 c1 τ1 (by linarith)
      · exact turn_down h0 hr hΓ hΓ1 C0.le hC' (big_down g3 t1 c' ϱh (by linarith) (by linarith) G1)
  have bad : ∀ ζ : E, 1 / 32 < ‖c • ζ‖ →
      Bf h ρ₀ C₂ t (h / 16) ⟪‖Y‖⁻¹ • Y, (KK ((κ * h) • (-Y + (σ / d) • ζ)) u : E)⟫ ≤ 2 * h + 9 / 4 * C₂ ∧
        1 ≤ 2 ^ 20 * (‖c • ζ‖ ^ 2) ^ 2 ∧ ‖c • ζ‖ ^ 2 ≤ 1024 * (‖c • ζ‖ ^ 2) ^ 2 := by
    intro ζ hN
    have N2 : 1 / 1024 ≤ ‖c • ζ‖ ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hN.le 2)
    exact ⟨Bf_le h0 ρ0 ρ1 C0.le le_rfl ((le_abs_self _).trans (inner_dir_le na.le _)), by nlinarith, by nlinarith⟩
  rcases le_total (1 / 2) t with c1 | c1
  · refine ⟨_, fun ζ => ?_, 2 * h, C₂ / 8, 15000 * C₂, by positivity, by positivity, by linarith [sq_nonneg h], ?_, by linarith,
      le_rfl, quad_bd d0 P.par.hD P.par.h16 na.le hm1 (by positivity) (by positivity) B0 cw⟩
    · have z0 : 0 ≤ (‖c • ζ‖ ^ 2) ^ 2 := by positivity
      have hz : 0 ≤ C₂ * (‖c • ζ‖ ^ 2) ^ 2 := by positivity
      rcases le_or_gt ‖c • ζ‖ (1 / 32) with hN | hN
      · refine ((good ζ hN).1 c1).trans ?_
        rw [hB]; linarith
      · obtain ⟨b1, b2, b3⟩ := bad ζ hN
        refine b1.trans ?_
        have b4 := mul_le_mul_of_nonneg_left b2 C0.le
        have b5 := mul_le_mul_of_nonneg_left b3 C0.le
        have b6 : 0 ≤ C₂ * ⟪‖Y‖⁻¹ • Y, c • ζ⟫ ^ 2 := by positivity
        have b7 : 0 ≤ C₂ * ⟪m, c • ζ⟫ ^ 2 := by positivity
        rw [hB]; linarith
    · have : C₂ / 8 * (2 * γn * h) = 9 / 4 * h := by rw [hC]; field_simp; ring
      rw [this]; linarith
  · refine ⟨_, fun ζ => ?_, -(h / 8), 0, 0, le_rfl, le_rfl, by nlinarith [sq_nonneg h], by linarith, C0.le, by positivity,
      quad_bd d0 P.par.hD P.par.h16 na.le hm1 le_rfl le_rfl B0 cw⟩
    have z0 : 0 ≤ (‖c • ζ‖ ^ 2) ^ 2 := by positivity
    have hz : 0 ≤ C₂ * (‖c • ζ‖ ^ 2) ^ 2 := by positivity
    rcases le_or_gt ‖c • ζ‖ (1 / 32) with hN | hN
    · refine ((good ζ hN).2 c1).trans ?_
      rw [hB]; linarith
    · obtain ⟨b1, b2, b3⟩ := bad ζ hN
      refine b1.trans ?_
      have b4 := mul_le_mul_of_nonneg_left b2 C0.le
      rw [hB]; linarith

end kick

/-! ### The kick part of the increment -/

theorem combine_mean {α β δ w h ε m₁ C₂ B₁ G s : ℝ} (β0 : 0 ≤ β) (δ0 : 0 ≤ δ) (hα : α - β * s ≤ -(h / 8)) (hβ : β ≤ C₂)
    (hδ : δ ≤ 15000 * C₂) (C0 : 0 ≤ C₂) (M1 : 0 ≤ m₁) (G0 : 0 ≤ G) (B0 : 0 ≤ B₁) (w0 : 0 ≤ w) (w1 : s ≤ w) (ε0 : 0 ≤ ε)
    {wD : ℝ} (wD0 : 0 ≤ wD) (w6 : wD ≤ G * ε) (w4 : w ^ 2 ≤ G ^ 2 * h ^ 2) :
    α - β * w + (β + δ) * m₁ * wD + B₁ * (2 * (1 + m₁)) * w ^ 2 ≤
      -(h / 8) + (C₂ + 15000 * C₂) * m₁ * G * ε + B₁ * (2 * (1 + m₁)) * G ^ 2 * h ^ 2 := by
  have a1 : (β + δ) * m₁ * wD ≤ (C₂ + 15000 * C₂) * m₁ * (G * ε) := by gcongr
  have a2 : B₁ * (2 * (1 + m₁)) * w ^ 2 ≤ B₁ * (2 * (1 + m₁)) * (G ^ 2 * h ^ 2) := by gcongr
  have a3 := mul_le_mul_of_nonneg_left w1 β0
  linarith

theorem combine_sq {α β δ w h m₁ m₂ C₂ B₁ G : ℝ} (β0 : 0 ≤ β) (δ0 : 0 ≤ δ) (hα : α ^ 2 ≤ 4 * h ^ 2) (hβ : β ≤ C₂)
    (hδ : δ ≤ 15000 * C₂) (M1 : 0 ≤ m₁) (M2 : 0 ≤ m₂) (w0 : 0 ≤ w) (w4 : w ^ 2 ≤ G ^ 2 * h ^ 2)
    (w5 : w ^ 4 ≤ (9 / 4) ^ 2 * (G ^ 2 * h ^ 2)) :
    4 * (α ^ 2 + (β ^ 2 + δ ^ 2) * (2 * (1 + m₁)) * w ^ 2 + B₁ ^ 2 * (8 * (1 + m₂)) * w ^ 4) ≤
      4 * (4 + (C₂ ^ 2 + (15000 * C₂) ^ 2) * (2 * (1 + m₁)) * G ^ 2 +
        B₁ ^ 2 * (8 * (1 + m₂)) * ((9 / 4) ^ 2 * G ^ 2)) * h ^ 2 := by
  have a1 : (β ^ 2 + δ ^ 2) * (2 * (1 + m₁)) * w ^ 2 ≤
      (C₂ ^ 2 + (15000 * C₂) ^ 2) * (2 * (1 + m₁)) * (G ^ 2 * h ^ 2) := by gcongr
  have a2 : B₁ ^ 2 * (8 * (1 + m₂)) * w ^ 4 ≤ B₁ ^ 2 * (8 * (1 + m₂)) * ((9 / 4) ^ 2 * (G ^ 2 * h ^ 2)) := by gcongr
  linarith

theorem kick_incr {γn Γ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) : ∃ C₂ C ρ₃ h₁ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C ∧ 4 ≤ ρ₃ ∧
    16 * (6 * C₂ + 1) ≤ ρ₃ ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧ 6 * (Γ * h₁) ≤ 1 ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → h ≤ h₁ →
    ∀ (Y : E) (u : Dir E), ρ₃ < ‖Y‖ → ∃ X : E → ℝ,
      (∀ ζ, Bf h (1 / √(1 + ν ^ 2 * d ^ 2)) C₂ ⟪‖Y‖⁻¹ • Y, (u : E)⟫ (h / 16)
        ⟪‖Y‖⁻¹ • Y, (KK ((κ * h) • (-Y + (σ / d) • ζ)) u : E)⟫ ≤ X ζ) ∧
      Bd (stdGaussian E) X (-(h / 8) + C * (h ^ 2 + h / d ^ 2)) (C * (h ^ 2 + h / d ^ 2)) := by
  obtain ⟨C₂, hC⟩ : ∃ C₂, C₂ = 9 / γn := ⟨_, rfl⟩
  have C0 : 0 < C₂ := by rw [hC]; positivity
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 2 * Γ + 6 / C₂ := ⟨_, rfl⟩
  have μ1 : 2 * Γ ≤ μ := by rw [hμ]; linarith [(by positivity : 0 ≤ 6 / C₂)]
  have μ0 : 0 ≤ μ := by linarith
  have μ2 : 6 ≤ C₂ * μ := by
    have : C₂ * (6 / C₂) = 6 := by field_simp
    rw [hμ, mul_add, this]; linarith [(by positivity : 0 ≤ C₂ * (2 * Γ))]
  obtain ⟨B₁, hB⟩ : ∃ B₁, B₁ = C₂ * (6 * 10 ^ 7) + 2 ^ 20 * (3 + 9 / 4 * C₂) + 128 * C₂ := ⟨_, rfl⟩
  have B0 : 0 ≤ B₁ := by rw [hB]; positivity
  have M1 := MM_nonneg 1
  have M2 := MM_nonneg 2
  obtain ⟨G, hG⟩ : ∃ G, G = 9 / 4 * (2 * γn) := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  obtain ⟨c₁, hc1⟩ : ∃ c₁, c₁ = Cs C₂ (Ks (2 * γn) (Kb CK MG)) := ⟨_, rfl⟩
  have c10 : 0 ≤ c₁ := by rw [hc1]; exact Cs_nonneg C0.le _
  obtain ⟨c₂, hc2⟩ : ∃ c₂, c₂ = (C₂ + 15000 * C₂) * MM 1 * G := ⟨_, rfl⟩
  have c20 : 0 ≤ c₂ := by rw [hc2]; positivity
  obtain ⟨c₃, hc3⟩ : ∃ c₃, c₃ = B₁ * (2 * (1 + MM 1)) * G ^ 2 := ⟨_, rfl⟩
  have c30 : 0 ≤ c₃ := by rw [hc3]; positivity
  obtain ⟨c₄, hc4⟩ : ∃ c₄, c₄ = 4 * (4 + (C₂ ^ 2 + (15000 * C₂) ^ 2) * (2 * (1 + MM 1)) * G ^ 2 +
    B₁ ^ 2 * (8 * (1 + MM 2)) * ((9 / 4) ^ 2 * G ^ 2)) := ⟨_, rfl⟩
  have c40 : 0 ≤ c₄ := by rw [hc4]; positivity
  obtain ⟨T, hT⟩ : ∃ T, T = 1 + 2 * γn + 9 * μ + 6 * Γ + 4 * (C₂ * Γ ^ 2) := ⟨_, rfl⟩
  have T1 : 1 ≤ T := by rw [hT]; linarith [(by positivity : 0 ≤ 2 * γn + 9 * μ + 6 * Γ + 4 * (C₂ * Γ ^ 2))]
  have T0 : 0 < T := by linarith
  refine ⟨C₂, 1 + 2 * c₁ + c₂ + c₃ + c₄, 4 + 16 * (6 * C₂ + 1) + 72 * γn + 5 * μ, 1 / T, C0.le, by positivity,
    by linarith [(by positivity : 0 ≤ 16 * (6 * C₂ + 1) + 72 * γn + 5 * μ)],
    by linarith [(by positivity : 0 ≤ 72 * γn + 5 * μ)], by positivity, (div_le_one T0).mpr T1, ?_, ?_⟩
  · rw [mul_one_div, mul_div_assoc', div_le_one T0, hT]
    linarith [(by positivity : 0 ≤ 2 * γn + 9 * μ + 4 * (C₂ * Γ ^ 2))]
  intro E _ _ _ _ _ h σ d κ ν P hh Y u hY
  have h0 := P.par.h0
  rw [le_div_iff₀ T0, hT] at hh
  have p1 : 0 ≤ h * γn := by positivity
  have p2 : 0 ≤ h * μ := by positivity
  have p3 : 0 ≤ h * Γ := by positivity
  have p4 : 0 ≤ h * (C₂ * Γ ^ 2) := by positivity
  have h1 : h ≤ 1 := by linarith
  have hs : 2 * γn * h ≤ 1 := by linarith
  have q1 : 6 * (Γ * h) ≤ 1 := by linarith
  have q2 : 9 * (μ * h) ≤ 1 := by linarith
  have q3 : 4 * (C₂ * Γ ^ 2) * h ≤ 1 := by linarith
  obtain ⟨ε0, ε1⟩ := P.eps_le h1
  have e0 : 0 ≤ h ^ 2 := sq_nonneg h
  have pp : ∀ x : ℝ, 0 ≤ x → 0 ≤ x * h ^ 2 ∧ 0 ≤ x * (h / d ^ 2) := fun x hx => ⟨by positivity, mul_nonneg hx ε0⟩
  obtain ⟨u1, v1⟩ := pp c₁ c10
  obtain ⟨u2, v2⟩ := pp c₂ c20
  obtain ⟨u3, v3⟩ := pp c₃ c30
  obtain ⟨u4, v4⟩ := pp c₄ c40
  rcases le_total (κ * h * ‖Y‖) 1 with hR | hR
  · obtain ⟨X, x1, x2⟩ := regionI P hΓ h1 hs q1 hC q3 q2 μ1 μ2 u (by linarith) hR
    rw [← hc1] at x2
    refine ⟨X, x1, x2.mono ?_ ?_⟩ <;> nlinarith
  · obtain ⟨X, x1, α, β, δ, β0, δ0, hα, hαβ, hβ, hδ, x2⟩ := regionII P hΓ h1 hs q1 hC q3 q2 μ1 μ2 hB u hR
    obtain ⟨w, hw⟩ : ∃ w, w = κ ^ 2 * (2 * γn * h) := ⟨_, rfl⟩
    rw [← hw] at x2
    obtain ⟨k1, k2, k3⟩ := P.kap
    have κ2 : 1 ≤ κ ^ 2 ∧ κ ^ 2 ≤ 9 / 4 := ⟨one_le_pow₀ k1, by nlinarith⟩
    have s0 : 0 ≤ 2 * γn * h := by positivity
    have w1 : 2 * γn * h ≤ w := by rw [hw]; exact le_mul_of_one_le_left s0 κ2.1
    have w2 : w ≤ G * h := by
      rw [hw, hG]
      calc κ ^ 2 * (2 * γn * h) ≤ 9 / 4 * (2 * γn * h) := by gcongr; exact κ2.2
        _ = _ := by ring
    have w0 : 0 ≤ w := s0.trans w1
    have w3 : w ≤ 9 / 4 := by
      rw [hw]
      calc κ ^ 2 * (2 * γn * h) ≤ 9 / 4 * 1 := mul_le_mul κ2.2 hs s0 (by norm_num)
        _ = _ := by ring
    have w4 : w ^ 2 ≤ G ^ 2 * h ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ w0 w2 2
    have w5 : w ^ 4 ≤ (9 / 4) ^ 2 * (G ^ 2 * h ^ 2) := by
      calc w ^ 4 = w ^ 2 * w ^ 2 := by ring
        _ ≤ (9 / 4) ^ 2 * (G ^ 2 * h ^ 2) := by gcongr
    have D0 : 0 < d ^ 2 := by linarith [P.d16]
    have w6 : w / d ^ 2 ≤ G * (h / d ^ 2) := by rw [← mul_div_assoc]; gcongr
    have wD0 : 0 ≤ w / d ^ 2 := by positivity
    have F1 := combine_mean β0 δ0 hαβ hβ hδ C0.le M1 G0 B0 w0 w1 ε0 wD0 w6 w4
    have F2 := combine_sq (B₁ := B₁) β0 δ0 hα hβ hδ M1 M2 w0 w4 w5
    rw [← hc2, ← hc3] at F1
    rw [← hc4] at F2
    refine ⟨X, x1, x2.mono (F1.trans ?_) (F2.trans ?_)⟩ <;> linarith

end RTS.DstarFar
