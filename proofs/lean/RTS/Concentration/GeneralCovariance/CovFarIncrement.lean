import RTS.Concentration.GeneralCovariance.CovKick
import RTS.Concentration.GeneralCovariance.CovRadialLyapunov

/-!
# The increment at large radius for noise `K ζ` (`ass:C`, constants that do not depend on the step)

`kick_incr`: for `|Y| > ρ₃` the kick part of the increment of `|Y| + Ph A B (cos)` is at most a variable with mean
`-h/8 + C h² + C' h/D` and second moment `C h² + C' h/D`. Large radii, where one kick turns the direction completely, are
included. Only `C'` depends on the noise. The weight `B > 0` of the middle range is arbitrary. -/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.StepUFar

open Sampler NoisyStep DstarNear DstarState DstarTurn DstarRadial DstarIncr StepMoments
open DstarKick (CK skel inner_dir_le)
open DstarFar (turn_down turn_mid kick_arg unit_of)
open StepUNoise StepUKick StepURadial
open StepURadial (near_incr)

section kick
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Steps for which the kick turns the direction by a bounded amount. -/
theorem regionI {γn Γ h σ d κ ν A B μ c' : ℝ} {K : E →L[ℝ] E} (P : Reg E γn Γ h σ d κ ν) (NK : Ns K c' d) (hΓ : 0 ≤ Γ)
    (h1 : h ≤ 1) (hs : 2 * γn * h ≤ 1) (hΓ1 : 6 * (Γ * h) ≤ 1) (hA : A = 72 / γn) (B0 : 0 ≤ B)
    (hB : 4 * (B * Γ ^ 2) * h ≤ 1) (hμ : 9 * (μ * h) ≤ 1) (μ1 : 2 * Γ ≤ μ) (μ2 : 6 ≤ B * μ)
    {Y : E} (u : Dir E) (Y0 : 72 * γn + 5 * μ < ‖Y‖) (Y1 : κ * h * ‖Y‖ ≤ 1) :
    ∃ X : E → ℝ, (∀ ζ, Bv h (1 / √(1 + ν ^ 2 * d ^ 2)) (Ph A B) ⟪‖Y‖⁻¹ • Y, (u : E)⟫ (h / 16)
        ⟪‖Y‖⁻¹ • Y, (KK ((κ * h) • (-Y + (σ / d) • K ζ)) u : E)⟫ ≤ X ζ) ∧
      Bd (stdGaussian E) X (-(h / 8) + Cl (3 * (A + B)) (Ks (2 * γn) (Kb CK (Gc c'))) * (h / d ^ 2))
        (2 * ((-(h / 8)) ^ 2 + Cl (3 * (A + B)) (Ks (2 * γn) (Kb CK (Gc c'))) * (h / d ^ 2))) := by
  have h0 := P.par.h0
  have hγ := P.gn
  have d0 := P.dpos
  have hsq := P.s_eq
  obtain ⟨k1, k2, k3⟩ := P.kap
  obtain ⟨ρ0, ρ1⟩ := P.rho
  have hr := P.href
  obtain ⟨ε0, ε1⟩ := P.eps_le h1
  have A0 : 0 < A := by rw [hA]; positivity
  have μ0 : 0 ≤ μ := by linarith
  have ρpos : 0 < ‖Y‖ := by nlinarith
  have Yn : Y ≠ 0 := norm_pos_iff.mp ρpos
  have na := unit_of Yn
  generalize 1 / √(1 + ν ^ 2 * d ^ 2) = ρ₀ at *
  have N := (near_kickK NK h0 k1 k3 (by rw [hsq]; exact hs) (v := ‖Y‖⁻¹ • Y) u na.le Y1).scale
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
  have main : τ ≤ 1 ∧ Bv h ρ₀ (Ph A B) t (h / 16) τ ≤ -(h / 8) := by
    rcases le_total (1 / 2) t with c | c
    · have T := small_up hw c t2 ϱ0 Y1 n0 (by linarith)
      rw [← hτ] at T
      refine ⟨by linarith, Bv_up (m := γn * h / 4) h0 ρ0 ρ1 A0.le B0 le_rfl c (by linarith) (by positivity) (by linarith)
        (by linarith) ?_⟩
      have : A * (γn * h / 4) = 18 * h := by rw [hA]; field_simp; ring
      rw [this]; linarith
    · rcases le_total (-(1 / 2)) t with c' | c'
      · have T := small_mid hw c' c ϱ0 Y1 n0 nϱ
        rw [← hτ] at T
        have : 0 ≤ h * γn := by positivity
        exact ⟨by linarith, (Bv_low ρ0 ρ1 A0.le (Or.inl (by linarith))).trans
          (turn_mid h0 ρ1 hr hΓ hΓ1 B0 hB hμ μ1 μ2 c (by linarith) (by linarith))⟩
      · have T := small_down hw t1 c' ϱ0 n0 nϱ
        rw [← hτ] at T
        exact ⟨by linarith, (Bv_low ρ0 ρ1 A0.le (Or.inr (by linarith))).trans (turn_down h0 hr hΓ hΓ1 B0 hB T)⟩
  rw [← hτ] at N
  have f1 : ∀ ζ : E, ⟪‖Y‖⁻¹ • Y, (KK ((κ * h) • (-Y + (σ / d) • K ζ)) u : E)⟫ ≤ 1 :=
    fun ζ => (le_abs_self _).trans (inner_dir_le na.le _)
  have D := (Bd.const (P := stdGaussian E) (-(h / 8))).add
    (near_incr (α := h / 2 * (1 + ρ₀)) (rd_Ph A0.le B0) N ε0 f1 main.1 ρ0.le ρ1 (by
      rw [abs_of_nonneg (by positivity)]; nlinarith))
  refine ⟨_, fun ζ => ?_, D⟩
  have m2 := main.2
  rw [← ht]
  unfold Bv at m2 ⊢
  linarith

/-- Steps for which one kick turns the direction completely. -/
theorem regionII {γn Γ h σ d κ ν A B L μ B₁ c' : ℝ} {K : E →L[ℝ] E} (P : Reg E γn Γ h σ d κ ν) (NK : Ns K c' d) (hΓ : 0 ≤ Γ)
    (h1 : h ≤ 1) (hs : 2 * γn * h ≤ 1) (hΓ1 : 6 * (Γ * h) ≤ 1) (hA : A = 72 / γn) (B0 : 0 ≤ B)
    (hB' : 4 * (B * Γ ^ 2) * h ≤ 1) (hμ : 9 * (μ * h) ≤ 1) (μ1 : 2 * Γ ≤ μ) (μ2 : 6 ≤ B * μ) (hL' : L = A + B)
    (hB : B₁ = L * (6 * 10 ^ 7) + 2 ^ 20 * (3 + 3 * L) + 128 * L) {Y : E} (u : Dir E)
    (Y1 : 1 ≤ κ * h * ‖Y‖) :
    ∃ X : E → ℝ, (∀ ζ, Bv h (1 / √(1 + ν ^ 2 * d ^ 2)) (Ph A B) ⟪‖Y‖⁻¹ • Y, (u : E)⟫ (h / 16)
        ⟪‖Y‖⁻¹ • Y, (KK ((κ * h) • (-Y + (σ / d) • K ζ)) u : E)⟫ ≤ X ζ) ∧
      ∃ α β δ : ℝ, 0 ≤ β ∧ 0 ≤ δ ∧ α ^ 2 ≤ 4 * h ^ 2 ∧ α - β * (2 * γn * h) ≤ -(h / 8) ∧ β ≤ L ∧ δ ≤ 15000 * L ∧
        Bd (stdGaussian E) X (α - β * (κ ^ 2 * (2 * γn * h)) + (β + δ) * Mc c' 1 * (κ ^ 2 * (2 * γn * h) / d ^ 2) +
          B₁ * 4 * (κ ^ 2 * (2 * γn * h)) ^ 2)
          (4 * (α ^ 2 + (β ^ 2 + δ ^ 2) * 4 * (κ ^ 2 * (2 * γn * h)) ^ 2 +
            B₁ ^ 2 * 16 * (κ ^ 2 * (2 * γn * h)) ^ 4)) := by
  have h0 := P.par.h0
  have hγ := P.gn
  have d0 := P.dpos
  have hsq := P.s_eq
  obtain ⟨k1, k2, k3⟩ := P.kap
  obtain ⟨ρ0, ρ1⟩ := P.rho
  have hr := P.href
  have A0 : 0 < A := by rw [hA]; positivity
  have L0 : 0 ≤ L := by rw [hL']; positivity
  have AL : A ≤ L := by rw [hL']; linarith
  have Yn : Y ≠ 0 := fun h => by rw [h, norm_zero, mul_zero] at Y1; norm_num at Y1
  have na := unit_of Yn
  generalize 1 / √(1 + ν ^ 2 * d ^ 2) = ρ₀ at *
  have B10 : 0 ≤ B₁ := by rw [hB]; positivity
  obtain ⟨m, hm1, -, H⟩ := kick_split na u
  obtain ⟨t, ht⟩ : ∃ t, t = ⟪‖Y‖⁻¹ • Y, (u : E)⟫ := ⟨_, rfl⟩
  have tb := inner_dir_le na.le u
  rw [← ht] at tb H ⊢
  obtain ⟨t1, t2⟩ := abs_le.mp tb
  obtain ⟨c, hc⟩ : ∃ c, c = κ * h * (σ / d) := ⟨_, rfl⟩
  have cw : c ^ 2 * d ^ 2 = κ ^ 2 * (2 * γn * h) := by rw [hc, ← hsq]; field_simp
  obtain ⟨l, hl⟩ : ∃ l, l = κ * h * ‖Y‖ := ⟨_, rfl⟩
  rw [← hl] at Y1
  have earg : ∀ ζ : E, (κ * h) • (-Y + (σ / d) • ζ) = -(l • (‖Y‖⁻¹ • Y)) + c • ζ := fun ζ => by
    rw [kick_arg Yn, hl, hc]
  -- both cases on the event that the noise is small, and its complement
  have good : ∀ ζ : E, ‖c • ζ‖ ≤ 1 / 32 →
      (1 / 2 ≤ t → Bv h ρ₀ (Ph A B) t (h / 16) ⟪‖Y‖⁻¹ • Y, (KK ((κ * h) • (-Y + (σ / d) • ζ)) u : E)⟫ ≤
        2 * h - A / 32 * (‖c • ζ‖ ^ 2 - ⟪‖Y‖⁻¹ • Y, c • ζ⟫ ^ 2) + 15000 * L * ⟪m, c • ζ⟫ ^ 2 +
          L * (6 * 10 ^ 7) * (‖c • ζ‖ ^ 2) ^ 2) ∧
      (t ≤ 1 / 2 → Bv h ρ₀ (Ph A B) t (h / 16) ⟪‖Y‖⁻¹ • Y, (KK ((κ * h) • (-Y + (σ / d) • ζ)) u : E)⟫ ≤ -(h / 8)) := by
    intro ζ hN
    have τ1 : ⟪‖Y‖⁻¹ • Y, (KK ((κ * h) • (-Y + (σ / d) • ζ)) u : E)⟫ ≤ 1 := (le_abs_self _).trans (inner_dir_le na.le _)
    obtain ⟨g1, g2, g3, g4⟩ := H l (c • ζ)
    rw [earg] at τ1 ⊢
    rw [g4] at τ1 ⊢
    have ab : |⟪‖Y‖⁻¹ • Y, c • ζ⟫| ≤ 1 / 32 := by
      refine (abs_real_inner_le_norm _ _).trans ?_; rw [na, one_mul]; exact hN
    have N2 : ‖c • ζ‖ ^ 2 ≤ 1 / 1024 := (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans (by norm_num)
    have x0 := sq_nonneg ⟪‖Y‖⁻¹ • Y, c • ζ⟫
    have y0 := sq_nonneg ⟪m, c • ζ⟫
    have ϱh : 1 / 2 ≤ l - ⟪‖Y‖⁻¹ • Y, c • ζ⟫ := by have := (abs_le.mp ab).2; linarith
    generalize l - ⟪‖Y‖⁻¹ • Y, c • ζ⟫ = ϱ at *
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
      rw [hL']; exact Bv_big h0 ρ0 ρ1 A0.le B0 le_rfl c1 t2 τ1 (by linarith) (by linarith) y0 (by linarith) (by linarith) T
    · intro c1
      rcases le_total (-(1 / 2)) t with c' | c'
      · have T := big_mid g3 c' c1 ϱh (by linarith) (by linarith) G1
        have τt : ∀ x, x ≤ t - μ * h → x ≤ t := fun x hx => by
          have : 0 ≤ μ * h := mul_nonneg (by linarith) h0.le
          linarith
        have T' : _ ≤ t - μ * h := T.trans (by linarith)
        exact (Bv_low ρ0 ρ1 A0.le (Or.inl (τt _ T'))).trans (turn_mid h0 ρ1 hr hΓ hΓ1 B0 hB' hμ μ1 μ2 c1 τ1 T')
      · have T := big_down g3 t1 c' ϱh (by linarith) (by linarith) G1
        exact (Bv_low ρ0 ρ1 A0.le (Or.inr (T.trans (by norm_num)))).trans (turn_down h0 hr hΓ hΓ1 B0 hB' T)
  have bad : ∀ ζ : E, 1 / 32 < ‖c • ζ‖ →
      Bv h ρ₀ (Ph A B) t (h / 16) ⟪‖Y‖⁻¹ • Y, (KK ((κ * h) • (-Y + (σ / d) • ζ)) u : E)⟫ ≤ 2 * h + 3 * L ∧
        1 ≤ 2 ^ 20 * (‖c • ζ‖ ^ 2) ^ 2 ∧ ‖c • ζ‖ ^ 2 ≤ 1024 * (‖c • ζ‖ ^ 2) ^ 2 := by
    intro ζ hN
    have N2 : 1 / 1024 ≤ ‖c • ζ‖ ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hN.le 2)
    refine ⟨?_, by nlinarith, by nlinarith⟩
    rw [hL']; exact Bv_le (rd_Ph A0.le B0) h0 ρ0 ρ1 le_rfl ((le_abs_self _).trans (inner_dir_le na.le _))
  rcases le_total (1 / 2) t with c1 | c1
  · refine ⟨_, fun ζ => ?_, 2 * h, A / 32, 15000 * L, by positivity, by positivity, by linarith [sq_nonneg h], ?_, by linarith,
      le_rfl, quad_bdK NK na.le hm1 (by positivity) (by positivity) B10 cw⟩
    · have z0 : 0 ≤ (‖c • K ζ‖ ^ 2) ^ 2 := by positivity
      have hz : 0 ≤ L * (‖c • K ζ‖ ^ 2) ^ 2 := by positivity
      rcases le_or_gt ‖c • K ζ‖ (1 / 32) with hN | hN
      · refine ((good (K ζ) hN).1 c1).trans ?_
        rw [hB]; linarith
      · obtain ⟨b1, b2, b3⟩ := bad (K ζ) hN
        refine b1.trans ?_
        have b4 := mul_le_mul_of_nonneg_left b2 L0
        have b5 := mul_le_mul_of_nonneg_left b3 A0.le
        have b5' := mul_le_mul_of_nonneg_right AL z0
        have b6 : 0 ≤ A * ⟪‖Y‖⁻¹ • Y, c • K ζ⟫ ^ 2 := by positivity
        have b7 : 0 ≤ L * ⟪m, c • K ζ⟫ ^ 2 := by positivity
        rw [hB]; linarith
    · have : A / 32 * (2 * γn * h) = 9 / 2 * h := by rw [hA]; field_simp; ring
      rw [this]; linarith
  · refine ⟨_, fun ζ => ?_, -(h / 8), 0, 0, le_rfl, le_rfl, by nlinarith [sq_nonneg h], by linarith, L0, by positivity,
      quad_bdK NK na.le hm1 le_rfl le_rfl B10 cw⟩
    have z0 : 0 ≤ (‖c • K ζ‖ ^ 2) ^ 2 := by positivity
    have hz : 0 ≤ L * (‖c • K ζ‖ ^ 2) ^ 2 := by positivity
    rcases le_or_gt ‖c • K ζ‖ (1 / 32) with hN | hN
    · refine ((good (K ζ) hN).2 c1).trans ?_
      rw [hB]; linarith
    · obtain ⟨b1, b2, b3⟩ := bad (K ζ) hN
      refine b1.trans ?_
      have b4 := mul_le_mul_of_nonneg_left b2 L0
      rw [hB]; linarith

end kick

/-! ### The kick part of the increment -/

theorem combine_mean {α β δ w h ε m₁ L B₁ G s : ℝ} (β0 : 0 ≤ β) (δ0 : 0 ≤ δ) (hα : α - β * s ≤ -(h / 8)) (hβ : β ≤ L)
    (hδ : δ ≤ 15000 * L) (L0 : 0 ≤ L) (M1 : 0 ≤ m₁) (B0 : 0 ≤ B₁) (w1 : s ≤ w)
    {wD : ℝ} (wD0 : 0 ≤ wD) (w6 : wD ≤ G * ε) (w4 : w ^ 2 ≤ G ^ 2 * h ^ 2) :
    α - β * w + (β + δ) * m₁ * wD + B₁ * 4 * w ^ 2 ≤
      -(h / 8) + (L + 15000 * L) * m₁ * G * ε + B₁ * 4 * G ^ 2 * h ^ 2 := by
  have a1 : (β + δ) * m₁ * wD ≤ (L + 15000 * L) * m₁ * (G * ε) := by gcongr
  have a2 : B₁ * 4 * w ^ 2 ≤ B₁ * 4 * (G ^ 2 * h ^ 2) := by gcongr
  have a3 := mul_le_mul_of_nonneg_left w1 β0
  linarith

theorem combine_sq {α β δ w h L B₁ G : ℝ} (β0 : 0 ≤ β) (δ0 : 0 ≤ δ) (hα : α ^ 2 ≤ 4 * h ^ 2) (hβ : β ≤ L)
    (hδ : δ ≤ 15000 * L) (w4 : w ^ 2 ≤ G ^ 2 * h ^ 2) (w5 : w ^ 4 ≤ (9 / 4) ^ 2 * (G ^ 2 * h ^ 2)) :
    4 * (α ^ 2 + (β ^ 2 + δ ^ 2) * 4 * w ^ 2 + B₁ ^ 2 * 16 * w ^ 4) ≤
      4 * (4 + (L ^ 2 + (15000 * L) ^ 2) * 4 * G ^ 2 + B₁ ^ 2 * 16 * ((9 / 4) ^ 2 * G ^ 2)) * h ^ 2 := by
  have a1 : (β ^ 2 + δ ^ 2) * 4 * w ^ 2 ≤ (L ^ 2 + (15000 * L) ^ 2) * 4 * (G ^ 2 * h ^ 2) := by gcongr
  have a2 : B₁ ^ 2 * 16 * w ^ 4 ≤ B₁ ^ 2 * 16 * ((9 / 4) ^ 2 * (G ^ 2 * h ^ 2)) := by gcongr
  linarith

/-- The kick part of the increment for large radii. The term of order `h²`, the largest step and the radius do not depend on
the noise. -/
theorem kick_incr {γn Γ B : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (B0 : 0 < B) : ∃ A C ρ₃ h₁ : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ 4 ≤ ρ₃ ∧
    16 * (6 * (A + B) + 1) ≤ ρ₃ ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧ 6 * (Γ * h₁) ≤ 1 ∧ ∀ c' : ℝ, ∃ C', 0 ≤ C' ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν →
    Ns K c' d → h ≤ h₁ → ∀ (Y : E) (u : Dir E), ρ₃ < ‖Y‖ → ∃ X : E → ℝ,
      (∀ ζ, Bv h (1 / √(1 + ν ^ 2 * d ^ 2)) (Ph A B) ⟪‖Y‖⁻¹ • Y, (u : E)⟫ (h / 16)
        ⟪‖Y‖⁻¹ • Y, (KK ((κ * h) • (-Y + (σ / d) • K ζ)) u : E)⟫ ≤ X ζ) ∧
      Bd (stdGaussian E) X (-(h / 8) + (C * h ^ 2 + C' * (h / d ^ 2))) (C * h ^ 2 + C' * (h / d ^ 2)) := by
  obtain ⟨A, hA⟩ : ∃ A, A = 72 / γn := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = A + B := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 2 * Γ + 6 / B := ⟨_, rfl⟩
  have μ1 : 2 * Γ ≤ μ := by rw [hμ]; linarith [(by positivity : 0 ≤ 6 / B)]
  have μ0 : 0 ≤ μ := by linarith
  have μ2 : 6 ≤ B * μ := by
    have : B * (6 / B) = 6 := by field_simp
    rw [hμ, mul_add, this]; linarith [(by positivity : 0 ≤ B * (2 * Γ))]
  obtain ⟨B₁, hB⟩ : ∃ B₁, B₁ = L * (6 * 10 ^ 7) + 2 ^ 20 * (3 + 3 * L) + 128 * L := ⟨_, rfl⟩
  have B10 : 0 ≤ B₁ := by rw [hB]; positivity
  obtain ⟨G, hG⟩ : ∃ G, G = 9 / 4 * (2 * γn) := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  obtain ⟨c₃, hc3⟩ : ∃ c₃, c₃ = B₁ * 4 * G ^ 2 := ⟨_, rfl⟩
  have c30 : 0 ≤ c₃ := by rw [hc3]; positivity
  obtain ⟨c₄, hc4⟩ : ∃ c₄, c₄ = 4 * (4 + (L ^ 2 + (15000 * L) ^ 2) * 4 * G ^ 2 + B₁ ^ 2 * 16 * ((9 / 4) ^ 2 * G ^ 2)) :=
    ⟨_, rfl⟩
  have c40 : 0 ≤ c₄ := by rw [hc4]; positivity
  obtain ⟨T, hT⟩ : ∃ T, T = 1 + 2 * γn + 9 * μ + 6 * Γ + 4 * (B * Γ ^ 2) := ⟨_, rfl⟩
  have T1 : 1 ≤ T := by rw [hT]; linarith [(by positivity : 0 ≤ 2 * γn + 9 * μ + 6 * Γ + 4 * (B * Γ ^ 2))]
  have T0 : 0 < T := by linarith
  refine ⟨A, 1 + c₃ + c₄, 4 + 16 * (6 * (A + B) + 1) + 72 * γn + 5 * μ, 1 / T, A0.le, by positivity,
    by linarith [(by positivity : 0 ≤ 16 * (6 * (A + B) + 1) + 72 * γn + 5 * μ)],
    by linarith [(by positivity : 0 ≤ 72 * γn + 5 * μ)], by positivity, (div_le_one T0).mpr T1, ?_, fun c' => ?_⟩
  · rw [mul_one_div, mul_div_assoc', div_le_one T0, hT]
    linarith [(by positivity : 0 ≤ 2 * γn + 9 * μ + 4 * (B * Γ ^ 2))]
  have M1 := Mc_nonneg c' 1
  obtain ⟨c₁, hc1⟩ : ∃ c₁, c₁ = Cl (3 * L) (Ks (2 * γn) (Kb CK (Gc c'))) := ⟨_, rfl⟩
  have c10 : 0 ≤ c₁ := by rw [hc1]; exact Cl_nonneg (by positivity) _
  obtain ⟨c₂, hc2⟩ : ∃ c₂, c₂ = (L + 15000 * L) * Mc c' 1 * G := ⟨_, rfl⟩
  have c20 : 0 ≤ c₂ := by rw [hc2]; positivity
  refine ⟨2 * c₁ + c₂, by positivity, ?_⟩
  intro E _ _ _ _ _ K h σ d κ ν P NK hh Y u hY
  have h0 := P.par.h0
  rw [le_div_iff₀ T0, hT] at hh
  have p1 : 0 ≤ h * γn := by positivity
  have p2 : 0 ≤ h * μ := by positivity
  have p3 : 0 ≤ h * Γ := by positivity
  have p4 : 0 ≤ h * (B * Γ ^ 2) := by positivity
  have h1 : h ≤ 1 := by linarith
  have hs : 2 * γn * h ≤ 1 := by linarith
  have q1 : 6 * (Γ * h) ≤ 1 := by linarith
  have q2 : 9 * (μ * h) ≤ 1 := by linarith
  have q3 : 4 * (B * Γ ^ 2) * h ≤ 1 := by linarith
  obtain ⟨ε0, ε1⟩ := P.eps_le h1
  have e0 : 0 ≤ h ^ 2 := sq_nonneg h
  have pp : ∀ x : ℝ, 0 ≤ x → 0 ≤ x * h ^ 2 ∧ 0 ≤ x * (h / d ^ 2) := fun x hx => ⟨by positivity, mul_nonneg hx ε0⟩
  obtain ⟨u1, v1⟩ := pp c₁ c10
  obtain ⟨u2, v2⟩ := pp c₂ c20
  obtain ⟨u3, v3⟩ := pp c₃ c30
  obtain ⟨u4, v4⟩ := pp c₄ c40
  rcases le_total (κ * h * ‖Y‖) 1 with hR | hR
  · obtain ⟨X, x1, x2⟩ := regionI P NK hΓ h1 hs q1 hA B0.le q3 q2 μ1 μ2 u (by linarith) hR
    rw [← hL, ← hc1] at x2
    refine ⟨X, x1, x2.mono ?_ ?_⟩ <;> nlinarith
  · obtain ⟨X, x1, α, β, δ, β0, δ0, hα, hαβ, hβ, hδ, x2⟩ := regionII P NK hΓ h1 hs q1 hA B0.le q3 q2 μ1 μ2 hL hB u hR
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
    have F1 := combine_mean β0 δ0 hαβ hβ hδ L0 M1 B10 w1 wD0 w6 w4
    have F2 := combine_sq (B₁ := B₁) β0 δ0 hα hβ hδ w4 w5
    rw [← hc2, ← hc3] at F1
    rw [← hc4] at F2
    refine ⟨X, x1, x2.mono (F1.trans ?_) (F2.trans ?_)⟩ <;> linarith

end RTS.StepUFar
