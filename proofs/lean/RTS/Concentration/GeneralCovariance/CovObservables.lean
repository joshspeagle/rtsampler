import RTS.Concentration.GeneralCovariance.CovKick
import RTS.Concentration.UniformStep.UniformObservables
import RTS.Concentration.Coordinates.AnisotropicNoiseDrift

/-!
# `(R, Q)` after one step with anisotropic noise (`ass:C`, constants that do not depend on the step)

`near_obsK`: on bounded states both coordinates after one step with the noise `K ζ` have mean `F(R, Q) + O(h/D)` and centred
moments `O((h/D)^j)`. The largest admissible step does not depend on the bound `c` of `‖K‖²`. -/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.StepUObs

open Sampler NoisyStep DstarSmooth DstarNear DstarMoments DstarKick StepMoments StepDrift LyapunovStep DstarState DstarObs
open StepUNoise StepUKick CoordDrift

set_option maxHeartbeats 1000000 in
theorem near_eK {γn Γ M : ℝ} (hγ : 0 < γn) (hM : 1 ≤ M) : ∃ h₁ : ℝ, 0 < h₁ ∧ h₁ ≤ 1 ∧ ∀ c' : ℝ, ∃ B : ℕ → ℝ, ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Ns K c' d → h ≤ h₁ → ∀ (X : E) (u : Dir E), ‖mid h X u‖ ≤ M →
      Near (stdGaussian E) (h / d ^ 2) B (fun ζ => ⟪mid h X u, (dirK h σ d κ X u (K ζ) : E)⟫)
        (ee h (σ ^ 2 * h ^ 2) (obs (X, u)).1 (obs (X, u)).2) := by
  have M0 : 0 < M := by linarith
  obtain ⟨C, C0, hC⟩ := skel_pert M0.le (by positivity : 0 ≤ 2 * γn)
  refine ⟨1 / (2 * M + 2 * γn), by positivity, ?_, fun c' => ⟨Kt (2 * C) (Kc M (Ks (2 * γn) (Kb CK (Gc c')))), ?_⟩⟩
  · rw [div_le_one (by positivity)]; linarith
  intro E _ _ _ _ _ K h σ d κ ν P NK hh X u hY
  have h0 := P.par.h0
  have d0 := P.dpos
  have hh' : h * (2 * M + 2 * γn) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hh
  have hM1 : h * (2 * M) ≤ 1 := by nlinarith [mul_pos h0 hγ]
  have hγ1 : 2 * γn * h ≤ 1 := by nlinarith [mul_pos h0 M0]
  have h1 : h ≤ 1 := by nlinarith
  obtain ⟨k1, k2, k3⟩ := P.kap
  obtain ⟨ε0, ε1⟩ := P.eps_le h1
  have hsq := P.s_eq
  have κ0 : 0 < κ := by linarith
  have nv : ‖M⁻¹ • mid h X u‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg M0.le, inv_mul_le_one₀ M0]; exact hY
  have nY : κ * h * ‖mid h X u‖ ≤ 1 := by
    calc κ * h * ‖mid h X u‖ ≤ 3 / 2 * h * M := by gcongr
      _ ≤ 1 := by linarith
  have N := near_kickK NK h0 k1 k3 (by rw [hsq]; exact hγ1) u nv nY
  have N2 := Near.affine (N.scale (ε' := h / d ^ 2) (C := 2 * γn) (by positivity) (by rw [hsq, mul_div_assoc])) 0
    (c := M) (C := M) (by rw [abs_of_pos M0])
  have hR := obs_le (X, u)
  have pr : pp h (obs (X, u)).2 ^ 2 ≤ rr h (obs (X, u)).1 (obs (X, u)).2 := by
    have := rr_sub h (obs (X, u)).1 (obs (X, u)).2; linarith
  have rM : rr h (obs (X, u)).1 (obs (X, u)).2 ≤ M ^ 2 := by
    rw [← norm_mid_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hY 2
  have s0 : 0 < σ ^ 2 * h ^ 2 := by rw [hsq]; positivity
  have ec : 0 + M * skel (κ * h) (κ ^ 2 * (σ ^ 2 * h ^ 2)) ⟪M⁻¹ • mid h X u, (u : E)⟫ ⟪M⁻¹ • mid h X u, mid h X u⟫
      ⟪(u : E), mid h X u⟫ (‖mid h X u‖ ^ 2) = skel (κ * h) (κ ^ 2 * (σ ^ 2 * h ^ 2)) (pp h (obs (X, u)).2)
        (rr h (obs (X, u)).1 (obs (X, u)).2) (pp h (obs (X, u)).2) (rr h (obs (X, u)).1 (obs (X, u)).2) := by
    rw [zero_add, skel_smul, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_mid_sq,
      real_inner_comm (mid h X u), inner_mid, mul_inv_cancel_left₀ M0.ne', mul_inv_cancel_left₀ M0.ne']
  have ef : (fun ζ => 0 + M * ⟪M⁻¹ • mid h X u, (KK ((κ * h) • (-mid h X u + (σ / d) • K ζ)) u : E)⟫) =
      fun ζ => ⟪mid h X u, (dirK h σ d κ X u (K ζ) : E)⟫ := by
    funext ζ
    rw [zero_add, real_inner_smul_left, mul_inv_cancel_left₀ M0.ne']; rfl
  rw [ec, ef] at N2
  refine Near.shift N2 ε0 ε1 ?_
  rw [← skel_ee h0 s0 hR]
  have x5 : (κ * h) ^ 2 * rr h (obs (X, u)).1 (obs (X, u)).2 + κ ^ 2 * (σ ^ 2 * h ^ 2) ≤ 5 := by
    have t1 : (κ * h) ^ 2 * rr h (obs (X, u)).1 (obs (X, u)).2 ≤ 1 := by
      rw [← norm_mid_sq, ← mul_pow]; exact pow_le_one₀ (by positivity) nY
    have t2 : κ ^ 2 * (σ ^ 2 * h ^ 2) ≤ 9 / 4 * 1 := by
      rw [hsq]; exact mul_le_mul (by nlinarith) hγ1 (by positivity) (by norm_num)
    linarith
  refine (hC κ h (σ ^ 2 * h ^ 2) _ _ (2 / d ^ 2) k1 k3 k2 ?_ h0.le h1 s0.le hsq.le pr rM x5).trans (le_of_eq (by ring))
  rw [div_le_one (by positivity)]; linarith [P.d16]

/-- Both coordinates after one step. -/
theorem near_obsK {γn Γ M : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (hM : 1 ≤ M) : ∃ h₁ : ℝ, 0 < h₁ ∧ h₁ ≤ 1 ∧
    ∀ c' : ℝ, ∃ B B' : ℕ → ℝ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Ns K c' d → h ≤ h₁ →
    ∀ s : E × Dir E, ‖mid h s.1 s.2‖ ≤ M →
      Near (NL E) (h / d ^ 2) B (fun ω => (obs (stepK h σ d κ ν K (s, ω))).1) (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).1 ∧
      Near (NL E) (h / d ^ 2) B' (fun ω => (obs (stepK h σ d κ ν K (s, ω))).2) (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).2 := by
  have M0 : 0 < M := by linarith
  obtain ⟨h₂, h20, h21, He'⟩ := near_eK (Γ := Γ) hγ hM
  refine ⟨min h₂ (1 / (6 * Γ + 1)), by positivity, (min_le_left _ _).trans h21, fun c' => ?_⟩
  obtain ⟨Ke, He⟩ := He' c'
  refine ⟨Kc 1 Ke, Kp (Kc (M + 1) (Ks (6 * Γ) (Kb CR MG))) (Kc 1 Ke), ?_⟩
  intro E _ _ _ _ _ K h σ d κ ν P NK hh s hY
  have h0 := P.par.h0
  have d0 := P.dpos
  have h1 : h ≤ 1 := (hh.trans (min_le_left _ _)).trans h21
  have hΓ1 : 6 * (Γ * h) ≤ 1 := by
    have := hh.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  have hT := P.T_le (by linarith)
  have hν := P.nu_le (by linarith)
  obtain ⟨ρ0, ρ1⟩ := P.rho
  obtain ⟨X, u⟩ := s
  have N := He E K h σ d κ ν P NK (hh.trans (min_le_left _ _)) X u hY
  constructor
  · have N1 := (Near.affine N (rr h (obs (X, u)).1 (obs (X, u)).2 + h ^ 2 / 4) (c := h) (C := 1)
      (by rw [abs_of_pos h0]; exact h1)).fst (P' := stdGaussian E)
    have ea : (Fl h σ (ν ^ 2 * d ^ 2) (obs (X, u))).1 = rr h (obs (X, u)).1 (obs (X, u)).2 + h ^ 2 / 4 +
        h * ee h (σ ^ 2 * h ^ 2) (obs (X, u)).1 (obs (X, u)).2 := by simp only [Fl, F1]; ring
    have ef : (fun ω => (obs (stepK h σ d κ ν K ((X, u), ω))).1) = fun ω : E × E =>
        rr h (obs (X, u)).1 (obs (X, u)).2 + h ^ 2 / 4 +
        h * ⟪mid h X u, (dirK h σ d κ X u (K ω.1) : E)⟫ := by
      funext ω; rw [stepK, step_fst]; ring
    rw [ea, ef]; exact N1
  · have N1 := Near.affine N (h / 2 * (1 / √(1 + ν ^ 2 * d ^ 2))) (c := 1 / √(1 + ν ^ 2 * d ^ 2)) (C := 1)
      (by rw [abs_of_pos ρ0]; exact ρ1)
    have ea : (Fl h σ (ν ^ 2 * d ^ 2) (obs (X, u))).2 = h / 2 * (1 / √(1 + ν ^ 2 * d ^ 2)) +
        1 / √(1 + ν ^ 2 * d ^ 2) * ee h (σ ^ 2 * h ^ 2) (obs (X, u)).1 (obs (X, u)).2 := by simp only [Fl, F2]; ring
    rw [ea]
    have nX : ∀ e : Dir E, ‖mid h X u + (h / 2) • (e : E)‖ ≤ M + 1 := fun e => by
      refine (norm_add_le _ _).trans (add_le_add hY ?_)
      rw [norm_smul, unit_dir, mul_one, Real.norm_of_nonneg (by positivity)]; linarith
    have M1 : 0 < M + 1 := by linarith
    refine Near.prod ?_ ⟨M + 1, fun ω => ?_⟩ (fun ζ => ?_) N1
    · exact measurable_snd.comp (measurable_obs.comp (measurable_stepK.comp measurable_prodMk_left))
    · have := abs_real_inner_le_norm (stepK h σ d κ ν K ((X, u), ω)).1 ((stepK h σ d κ ν K ((X, u), ω)).2 : E)
      rw [unit_dir, mul_one] at this
      exact this.trans (nX _)
    · obtain ⟨e, he⟩ : ∃ e, e = dirK h σ d κ X u (K ζ) := ⟨_, rfl⟩
      have nv : ‖(M + 1)⁻¹ • (mid h X u + (h / 2) • (e : E))‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg M1.le, inv_mul_le_one₀ M1]; exact nX e
      have R := near_refresh d0 P.par.hD P.par.h16 (hT.trans hΓ1) nv e
      have R2 := Near.affine (R.scale (ε' := h / d ^ 2) (C := 6 * Γ) (sq_nonneg _) hν) 0 (c := M + 1) (C := M + 1)
        (by rw [abs_of_pos M1])
      have ef : (fun ζ' => 0 + (M + 1) * ⟪(M + 1)⁻¹ • (mid h X u + (h / 2) • (e : E)), (nrm e ((e : E) + ν • ζ') : E)⟫) =
          fun ζ' => (obs (stepK h σ d κ ν K ((X, u), (ζ, ζ')))).2 := by
        funext ζ'
        rw [zero_add, real_inner_smul_left, mul_inv_cancel_left₀ M1.ne', he]; rfl
      have ec : 0 + (M + 1) * (⟪(M + 1)⁻¹ • (mid h X u + (h / 2) • (e : E)), (e : E)⟫ / √(1 + ν ^ 2 * d ^ 2)) =
          h / 2 * (1 / √(1 + ν ^ 2 * d ^ 2)) + 1 / √(1 + ν ^ 2 * d ^ 2) * ⟪mid h X u, (dirK h σ d κ X u (K ζ) : E)⟫ := by
        rw [zero_add, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, unit_dir, ← he]
        field_simp; ring
      rw [ef, ec] at R2
      exact R2

end RTS.StepUObs
