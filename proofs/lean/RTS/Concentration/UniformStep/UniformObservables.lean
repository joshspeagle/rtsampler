import RTS.Concentration.UniformStep.UniformStepNearLimit

/-!
# `(R, Q)` after one step (`lem:unif-step`(iii), used for `thm:uniform`)

`near_obs`: on bounded states both coordinates after one step have mean `F(R, Q) + O(h/D)` and centred moments `O((h/D)^j)`,
where `F` is the limit map with the refresh of the given member. All constants depend only on the bound of the state and
the frictions. -/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.DstarObs

open Sampler NoisyStep DstarSmooth DstarNear DstarMoments DstarKick StepMoments StepDrift LyapunovStep DstarState

theorem norm_mid_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h : ℝ) (X : E) (u : Dir E) :
    ‖mid h X u‖ ^ 2 = rr h (obs (X, u)).1 (obs (X, u)).2 := by
  simp only [obs, rr, mid]
  rw [norm_add_sq_real, inner_smul_right, norm_smul, unit_dir, mul_one, norm_eq_abs, sq_abs]; ring

theorem inner_mid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h : ℝ) (X : E) (u : Dir E) :
    ⟪mid h X u, (u : E)⟫ = pp h (obs (X, u)).2 := by
  simp only [obs, pp, mid]
  rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, unit_dir]; simp

theorem skel_smul (c l s a b p r : ℝ) : c * skel l s a b p r = skel l s (c * a) (c * b) p r := by simp only [skel]; ring

set_option maxHeartbeats 1000000 in
theorem near_e {γn Γ M : ℝ} (hγ : 0 < γn) (hM : 1 ≤ M) : ∃ (K : ℕ → ℝ) (h₁ : ℝ), 0 < h₁ ∧ h₁ ≤ 1 ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → h ≤ h₁ → ∀ (X : E) (u : Dir E), ‖mid h X u‖ ≤ M →
      Near (stdGaussian E) (h / d ^ 2) K (fun ζ => ⟪mid h X u, (dirK h σ d κ X u ζ : E)⟫)
        (ee h (σ ^ 2 * h ^ 2) (obs (X, u)).1 (obs (X, u)).2) := by
  have M0 : 0 < M := by linarith
  obtain ⟨C, C0, hC⟩ := skel_pert M0.le (by positivity : 0 ≤ 2 * γn)
  refine ⟨Kt (2 * C) (Kc M (Ks (2 * γn) (Kb CK MG))), 1 / (2 * M + 2 * γn), by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  intro E _ _ _ _ _ h σ d κ ν P hh X u hY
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
  have N := near_kick h0 d0 P.par.hD P.par.h16 k1 k3 (by rw [hsq]; exact hγ1) u nv nY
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
  have ef : (fun ζ => 0 + M * ⟪M⁻¹ • mid h X u, (KK ((κ * h) • (-mid h X u + (σ / d) • ζ)) u : E)⟫) =
      fun ζ => ⟪mid h X u, (dirK h σ d κ X u ζ : E)⟫ := by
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
theorem near_obs {γn Γ M : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (hM : 1 ≤ M) : ∃ (K K' : ℕ → ℝ) (h₁ : ℝ), 0 < h₁ ∧ h₁ ≤ 1 ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → h ≤ h₁ → ∀ s : E × Dir E, ‖mid h s.1 s.2‖ ≤ M →
      Near (NL E) (h / d ^ 2) K (fun ω => (obs (step h σ d κ ν s ω)).1) (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).1 ∧
      Near (NL E) (h / d ^ 2) K' (fun ω => (obs (step h σ d κ ν s ω)).2) (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).2 := by
  have M0 : 0 < M := by linarith
  obtain ⟨Ke, h₂, h20, h21, He⟩ := near_e (Γ := Γ) hγ hM
  refine ⟨Kc 1 Ke, Kp (Kc (M + 1) (Ks (6 * Γ) (Kb CR MG))) (Kc 1 Ke), min h₂ (1 / (6 * Γ + 1)), by positivity,
    (min_le_left _ _).trans h21, ?_⟩
  intro E _ _ _ _ _ h σ d κ ν P hh s hY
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
  have N := He E h σ d κ ν P (hh.trans (min_le_left _ _)) X u hY
  constructor
  · have N1 := (Near.affine N (rr h (obs (X, u)).1 (obs (X, u)).2 + h ^ 2 / 4) (c := h) (C := 1)
      (by rw [abs_of_pos h0]; exact h1)).fst (P' := stdGaussian E)
    have ea : (Fl h σ (ν ^ 2 * d ^ 2) (obs (X, u))).1 = rr h (obs (X, u)).1 (obs (X, u)).2 + h ^ 2 / 4 +
        h * ee h (σ ^ 2 * h ^ 2) (obs (X, u)).1 (obs (X, u)).2 := by simp only [Fl, F1]; ring
    have ef : (fun ω => (obs (step h σ d κ ν (X, u) ω)).1) = fun ω : E × E => rr h (obs (X, u)).1 (obs (X, u)).2 + h ^ 2 / 4 +
        h * ⟪mid h X u, (dirK h σ d κ X u ω.1 : E)⟫ := by
      funext ω; rw [step_fst]; ring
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
    · exact measurable_snd.comp (measurable_obs.comp (measurable_step.comp measurable_prodMk_left))
    · have := abs_real_inner_le_norm (step h σ d κ ν (X, u) ω).1 ((step h σ d κ ν (X, u) ω).2 : E)
      rw [unit_dir, mul_one] at this
      exact this.trans (nX _)
    · obtain ⟨e, he⟩ : ∃ e, e = dirK h σ d κ X u ζ := ⟨_, rfl⟩
      have nv : ‖(M + 1)⁻¹ • (mid h X u + (h / 2) • (e : E))‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg M1.le, inv_mul_le_one₀ M1]; exact nX e
      have R := near_refresh d0 P.par.hD P.par.h16 (hT.trans hΓ1) nv e
      have R2 := Near.affine (R.scale (ε' := h / d ^ 2) (C := 6 * Γ) (sq_nonneg _) hν) 0 (c := M + 1) (C := M + 1)
        (by rw [abs_of_pos M1])
      have ef : (fun ζ' => 0 + (M + 1) * ⟪(M + 1)⁻¹ • (mid h X u + (h / 2) • (e : E)), (nrm e ((e : E) + ν • ζ') : E)⟫) =
          fun ζ' => (obs (step h σ d κ ν (X, u) (ζ, ζ'))).2 := by
        funext ζ'
        rw [zero_add, real_inner_smul_left, mul_inv_cancel_left₀ M1.ne', he]; rfl
      have ec : 0 + (M + 1) * (⟪(M + 1)⁻¹ • (mid h X u + (h / 2) • (e : E)), (e : E)⟫ / √(1 + ν ^ 2 * d ^ 2)) =
          h / 2 * (1 / √(1 + ν ^ 2 * d ^ 2)) + 1 / √(1 + ν ^ 2 * d ^ 2) * ⟪mid h X u, (dirK h σ d κ X u ζ : E)⟫ := by
        rw [zero_add, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, unit_dir, ← he]
        field_simp; ring
      rw [ef, ec] at R2
      exact R2

end RTS.DstarObs
