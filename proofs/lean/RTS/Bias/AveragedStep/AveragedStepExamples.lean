import RTS.Bias.AveragedStep.TemperedOneStep
import RTS.Directional.GaussianNoise.GaussianIntegrationByParts

/-!
# The theorems on the averaged step for two targets (paper: `thm:averaged`, `lem:g4`, `thm:onestep`, `prop:detemper`(i))

* The standard Gaussian `L0`. All hypotheses hold and `e₄` vanishes, so the remainder of `thm:onestep` is `O((1 + σ²) h⁵)`.
* The target `Q x = ‖x‖²/2 + ‖x‖⁴/4`. All hypotheses hold and `e₄` does not vanish.
* `adjoint_bump`: a test function with bounded support for the adjoint identity.
-/

open Real MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgExample

open Sampler AvgStep AvgSource AvgOneStep AvgTemper AvgFriction AvgAdjoint AvgG4 AvgFourth ShadowThm GaussianStart FlowSteps
open FlowMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "nn" => (cod E : ℝ)

theorem cd_L0 {n : WithTop ℕ∞} : ContDiff ℝ n (L0 : E → ℝ) :=
  ((contDiff_norm_sq ℝ).div_const 2).add contDiff_const

/-- A smooth target that is not Gaussian. -/
noncomputable def Q (x : E) : ℝ := ‖x‖ ^ 2 / 2 + (‖x‖ ^ 2) ^ 2 / 4

omit [FiniteDimensional ℝ E] in
theorem cd_Q {n : WithTop ℕ∞} : ContDiff ℝ n (Q : E → ℝ) :=
  ((contDiff_norm_sq ℝ).div_const 2).add (((contDiff_norm_sq ℝ).pow 2).div_const 4)

variable [MeasurableSpace E] [BorelSpace E]

theorem int_L0 : Integrable fun x : E => exp (-L0 x) := by
  simpa using (GaussIBP.integrable_gauss (E := E) fun _ => (1 : ℝ)).mp (integrable_const _)

theorem int_Q : Integrable fun x : E => exp (-Q x) := by
  have h := (int_L0 (E := E)).const_mul (exp (Module.finrank ℝ E / 2 * log (2 * π)))
  refine h.mono' (by unfold Q; fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
  refine exp_le_exp.mpr ?_
  have : 0 ≤ (‖x‖ ^ 2) ^ 2 / 4 := by positivity
  unfold Q L0
  linarith

/-- `e₄` vanishes for the standard Gaussian. -/
theorem e4_gauss (hD : 2 ≤ Module.finrank ℝ E) (x : E) (u : Dir E) : e4 L0 x u = 0 := by
  refine (e4_zero_iff cd_L0 hD int_L0).mpr ⟨1, one_pos, 0, Module.finrank ℝ E / 2 * log (2 * π), fun x => ?_⟩ x u
  unfold L0; rw [sub_zero]; ring

/-- `e₄` does not vanish for `Q`. -/
theorem e4_Q (hD : 2 ≤ Module.finrank ℝ E) : ∃ (x : E) (u : Dir E), e4 Q x u ≠ 0 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  by_contra hc
  push_neg at hc
  obtain ⟨l, -, a, c, h⟩ := (e4_zero_iff cd_Q hD int_Q).mp hc
  obtain ⟨v, hv⟩ := exists_norm_eq E (zero_le_one (α := ℝ))
  have k : ∀ t : ℝ, t ^ 2 / 2 + t ^ 4 / 4 = l / 2 * (t ^ 2 - 2 * t * ⟪v, a⟫ + ‖a‖ ^ 2) + c := fun t => by
    have := h (t • v)
    rw [Q, norm_sub_sq_real, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_left] at this
    linear_combination this
  have k0 := k 0
  have k1 := k 1
  have k2 := k (-1)
  have k3 := k 2
  have k4 := k (-2)
  norm_num at k0 k1 k2 k3 k4
  linarith

/-- **`thm:onestep` for the standard Gaussian.** The remainder is `O(h⁵) + O(σ² h⁵)`. -/
theorem onestep_gauss (hD : 2 ≤ Module.finrank ℝ E) (m : ℝ) {R : ℝ} (R0 : 0 ≤ R) {Sg : ℝ} (S0 : 0 ≤ Sg) :
    ∃ C h₀, 0 ≤ C ∧ 0 < h₀ ∧ ∀ (z : Phase E) (h σ : ℝ), ‖z.1‖ ≤ R → 0 < h → h ≤ h₀ → 0 ≤ σ → σ ≤ Sg →
      ∃ r₀ r₁, |r₀| ≤ C * h ^ 5 ∧ |r₁| ≤ C * h ^ 5 ∧
        dens nn⁻¹ σ (scr L0) (dkd h) (rhoEta L0 m (nn⁻¹ * σ ^ 2 * h ^ 2 / 12) h) z =
          rhoEta L0 m (nn⁻¹ * σ ^ 2 * h ^ 2 / 12) h z * (1 + r₀ + σ ^ 2 * r₁) := by
  obtain ⟨C, h₀, C0, hp, H⟩ := onestep (E := E) cd_L0 hD m R0 S0
  refine ⟨C, h₀, C0, hp, fun z h σ hz h0 h1 s0 s1 => ?_⟩
  obtain ⟨-, b0, r₁, b1, e⟩ := H z h σ hz h0 h1 s0 s1
  refine ⟨rC L0 h z, r₁, b0, b1, ?_⟩
  rw [e, e4_gauss hD, mul_zero, add_zero]

/-- **`prop:detemper`(i) for one DKD step on the standard Gaussian.** -/
theorem detemper_gauss (hD : 2 ≤ Module.finrank ℝ E) (R Sg : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h η σ : ℝ),
    ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ σ → σ ≤ Sg → η = nn⁻¹ * σ ^ 2 * h ^ 2 / 12 → |η| ≤ 1 →
      |dens (nn⁻¹ * (1 + η)) σ (scr L0) (dkd h) (rho0 L0) z - dens nn⁻¹ 0 (scr L0) (dkd h) (rho0 L0) z| ≤
        C * σ ^ 2 * h ^ 4 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, C0, H⟩ := detemper (E := E) cd_L0 hD (dkd 1) (by simp [sub, dkd, DKD, ksum]) R Sg
  refine ⟨C, C0, fun z h η σ hz h0 h1 s0 s1 he h2 => ?_⟩
  have := H z h η σ hz h0 h1 s0 s1 (by rw [he, kap_dkd, mul_one]) h2
  rwa [sw_dkd] at this

/-- **`res:tempering`, one step, for DKD on the standard Gaussian.** -/
theorem temper_gauss (hD : 2 ≤ Module.finrank ℝ E) (m R Sg : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h σ η : ℝ),
    ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ σ → σ ≤ Sg → η = nn⁻¹ * σ ^ 2 * h ^ 2 / 12 →
      |(dens nn⁻¹ σ (scr L0) (dkd h) (fun z => rho0 L0 z * (1 + η * (L0 z.1 - m))) z - rho0 L0 z * (1 + η * (L0 z.1 - m))) -
        (dens nn⁻¹ 0 (scr L0) (dkd h) (rho0 L0) z - rho0 L0 z)| ≤ C * σ ^ 2 * h ^ 4 := by
  obtain ⟨C, C0, H⟩ := temper (E := E) cd_L0 hD (dkd 1) one_ne_zero (by simp [sub, dkd, DKD, dsum]; norm_num)
    (by simp [sub, dkd, DKD, ksum]) m R Sg
  refine ⟨C, C0, fun z h σ η hz h0 h1 s0 s1 he => ?_⟩
  have := H z h σ η hz h0 h1 s0 s1 (by rw [he, kap_dkd, mul_one, mul_one])
  rwa [sw_dkd] at this

/-- The adjoint identity of `thm:averaged` for a smooth test function that is one near the origin and vanishes far away. -/
theorem adjoint_bump [Nontrivial E] {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) : ∃ f : E × E → ℝ, ContDiff ℝ 4 f ∧
    (∀ u : Dir E, f (0, u) = 1) ∧
    ∫ z : Phase E, r0 L0 (emb z) * L1 nn⁻¹ (scr L0) h f z ∂((volume : Measure E).prod (unif E)) =
      ∫ z : Phase E, L1s nn⁻¹ (scr L0) h (r0 L0) z * f (emb z) ∂((volume : Measure E).prod (unif E)) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have cf : ContDiff ℝ 4 fun p : E × E => b p.1 := b.contDiff.comp contDiff_fst
  refine ⟨fun p => b p.1, cf, fun u => b.one_of_mem_closedBall (by simp [b]), ?_⟩
  refine adjoint (by positivity) ?_ cf (R := 2) (fun p hp _ => b.zero_of_le_dist ?_) ?_ h0 h1
  · exact ((cd_grad (k := 0) (L := L0) (by exact_mod_cast cd_L0)).continuous).neg
  · rw [dist_zero_right]; exact hp.le
  · exact (cd_L0.comp contDiff_fst).neg.exp

end RTS.AvgExample
