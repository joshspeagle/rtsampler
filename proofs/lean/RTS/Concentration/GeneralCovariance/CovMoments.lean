import RTS.Concentration.GeneralCovariance.CovLyapunov
import RTS.Concentration.GeneralCovariance.DriftGivesMoments
import RTS.Concentration.UniformStep.UniformExistence

/-!
# Noise with a general covariance: moments with constants that do not depend on the step (`ass:C`(ii), (iii))

`moments`: for the chain without full refreshes and kick noise `K ζ`, `tr K Kᵀ = D`, `|K|² ≤ c`, there are `h₀(γₙ, Γ)`,
`D₀(γₙ, Γ, c)` and constants `C_p(γₙ, Γ, c)` such that for `h ≤ h₀` and `D ≥ D₀` a stationary law exists, invariant under
rotations if `K = 1`, and every stationary law is within `C_p D^{-1/2}` of the noisy circular orbit in `L^p`. -/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.StepUMain

open Sampler NoisyStep StepMoments LyapunovStep DstarState DstarJoint CoordDrift CoordPath StepUDrift
open CoordNoise (Nrm)

/-- The drift of `W₀` over one step in the form that the general lemmas use. -/
theorem op_le {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {Φ : S × Ω → S} {N : Measure Ω} {W : S → ℝ} {s : S}
    {x : ℝ} (W0 : ∀ s, 0 ≤ W s) (I : Integrable (fun ω => W (Φ (s, ω))) N) (H : ∫ ω, W (Φ (s, ω)) ∂N ≤ x) :
    Op Φ N (fun s => ENNReal.ofReal (W s)) s ≤ ENNReal.ofReal x := by
  rw [Op, ← ofReal_integral_eq_lintegral_ofReal I (.of_forall fun _ => W0 _)]
  exact ENNReal.ofReal_le_ofReal H

set_option maxHeartbeats 1000000 in
/-- **Concentration for noise `K ζ`.** -/
theorem moments {γn Γ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) : ∃ (h₀ C₀ : ℝ) (Rs : ℝ → ℝ), 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 ≤ C₀ ∧
    (∀ h, 0 < h → h ≤ h₀ → |Rs h - 1| ≤ C₀ * h ∧ ∀ σ T, σ ^ 2 * h = 2 * γn → Fl h σ T (Rs h, 0) = (Rs h, 0)) ∧
    ∀ c : ℝ, ∃ D₀ : ℝ,
      -- existence
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Nrm K c → h ≤ h₀ → D₀ ≤ d ^ 2 →
          ∃ μ : Measure (E × Dir E), IsProbabilityMeasure μ ∧ Stat (stepK h σ d κ ν K) (NL E) μ ∧ (K = 1 → Existence.Inv μ)) ∧
      -- moments
      ∀ p : ℝ, 0 < p → ∃ C, 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Nrm K c → h ≤ h₀ →
        D₀ ≤ d ^ 2 → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stat (stepK h σ d κ ν K) (NL E) μ →
          ∫⁻ s, ENNReal.ofReal (rad (Rs h) (obs s) ^ p) ∂μ ≤ ENNReal.ofReal (C * (1 / d) ^ p) ∧
          ∫⁻ s, ENNReal.ofReal (rad 1 (obs s) ^ p) ∂μ ≤ ENNReal.ofReal (C * (h + 1 / d) ^ p) := by
  obtain ⟨h₀, c₀, C₀, Rs, h00, h01, c00, c01, C00, -, HR, HL⟩ := StepUStep.lyap hγ hΓ one_pos
  refine ⟨h₀, C₀, Rs, h00, h01, C00, HR, fun c => ?_⟩
  obtain ⟨D₀, HL⟩ := HL c
  -- the drift for one power
  have DR : ∀ k : ℕ, ∃ G C : ℝ, 0 ≤ G ∧ 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν →
      Nrm K c → h ≤ h₀ → D₀ ≤ d ^ 2 → ∃ W : E × Dir E → ℝ, Measurable W ∧ (∀ s, 0 ≤ W s) ∧
        (∀ s, (((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) ^ (k + 1) ≤ G * W s) ∧
        (∀ s, Op (stepK h σ d κ ν K) (NL E) (fun s => ENNReal.ofReal (W s)) s ≤
          ENNReal.ofReal ((1 - c₀ * h) * W s + C * (h / (d ^ 2) ^ (k + 1)))) ∧
        ∀ s, ‖s.1‖ ≤ 3 → W s ≤ 5 / 4 := fun k => by
    obtain ⟨G, C, G0, C0, H⟩ := HL k
    refine ⟨G, C, G0, C0, ?_⟩
    intro E _ _ _ _ _ K h σ d κ ν P hK hh hD
    obtain ⟨W, mW, HW, ST, -, W3⟩ := H E K h σ d κ ν P hK hh hD
    have W0 := fun s => (HW 0 le_rfl zero_le_one s).1
    refine ⟨W 0, mW 0, W0, fun s => (HW 0 le_rfl zero_le_one s).2, fun s => ?_, W3 0 le_rfl zero_le_one⟩
    have h0 := P.par.h0
    obtain ⟨I, J⟩ := ST 0 0 le_rfl le_rfl zero_le_one (by rw [sub_self]; positivity) s
    exact op_le W0 I J
  have qh : ∀ h, 0 < h → h ≤ h₀ → 0 ≤ 1 - c₀ * h ∧ 1 - c₀ * h < 1 := fun h h0 hh => by
    have a : c₀ * h ≤ c₀ * h₀ := mul_le_mul_of_nonneg_left hh c00.le
    have b : 0 < c₀ * h := mul_pos c00 h0
    constructor <;> linarith
  refine ⟨D₀, ?_, fun p hp => ?_⟩
  · obtain ⟨G, C, G0, C0, H⟩ := DR 0
    intro E _ _ _ _ _ K h σ d κ ν P hK hh hD
    have nt : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_lt_of_le (by norm_num) P.par.h16)
    have h0 := P.par.h0
    obtain ⟨W, mW, W0, HW, dr, W3⟩ := H E K h σ d κ ν P hK hh hD
    obtain ⟨v, hv⟩ := exists_norm_eq E (zero_le_one' ℝ)
    obtain ⟨q0, q1⟩ := qh h h0 hh
    have d0 := P.dpos
    -- the sublevel sets are bounded
    have bd : ∀ (n : ℕ) (s : E × Dir E), W s < n → ‖s.1‖ ≤ |Rs h| + G * n + 1 := fun n s hs => by
      refine norm_bd (norm_nonneg _) (by positivity) ?_
      have a := HW s
      rw [zero_add, pow_one] at a
      have b := mul_le_mul_of_nonneg_left hs.le G0
      have e : (obs s).1 = ‖s.1‖ ^ 2 := rfl
      rw [e] at a
      linarith [sq_nonneg (obs s).2]
    by_cases hK1 : K = 1
    · -- isotropic noise: start at `x = 0` with a uniform direction
      subst hK1
      have b0 : 0 ≤ C * (h / (d ^ 2) ^ (0 + 1)) := by positivity
      obtain ⟨A, hA⟩ : ∃ A, A = 5 / 4 + C / c₀ / (d ^ 2) ^ (0 + 1) := ⟨_, rfl⟩
      have A0 : 0 ≤ A := by rw [hA]; positivity
      have ex : ∃ μ : Measure (E × Dir E), IsProbabilityMeasure μ ∧ Stationary h σ d κ ν μ ∧ Existence.Inv μ := by
        refine DstarExist.exists_inv P.par (G := fun s => ENNReal.ofReal (W s)) mW.ennreal_ofReal
          (θ := ENNReal.ofReal (1 - c₀ * h)) (b := ENNReal.ofReal (C * (h / (d ^ 2) ^ (0 + 1)))) (A := ENNReal.ofReal A)
          ENNReal.ofReal_ne_top (fun s => ?_) ?_ (fun s hs => ENNReal.ofReal_le_ofReal ?_)
          (fun n => ⟨|Rs h| + G * n + 1, fun s hs => bd n s ?_⟩)
        · have e := Op_stepK (h := h) (σ := σ) (d := d) (κ := κ) (ν := ν) (K := 1) mW.ennreal_ofReal s
          refine (e.symm.trans_le (dr s)).trans_eq ?_
          rw [ofReal_split q0 b0 (W0 s), add_comm]
        · rw [add_comm, ← ofReal_split q0 b0 A0]
          refine ENNReal.ofReal_le_ofReal ?_
          have e : C * (h / (d ^ 2) ^ (0 + 1)) = c₀ * h * (C / c₀ / (d ^ 2) ^ (0 + 1)) := by field_simp
          rw [e, hA]
          linarith [mul_pos c00 h0]
        · have : 0 ≤ C / c₀ / (d ^ 2) ^ (0 + 1) := by positivity
          rw [hA]; linarith [W3 s (by rw [hs, norm_zero]; norm_num)]
        · rwa [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (W0 s)] at hs
      obtain ⟨μ, pμ, St, iμ⟩ := ex
      exact ⟨μ, pμ, St, fun _ => iμ⟩
    · have ct := CoordConcentration.ae_good P.par (CoordConcentration.K_ne hK)
      obtain ⟨μ, pμ, St⟩ := exists_geo measurable_stepK ct mW W0 q0 q1 (by positivity) dr
        (fun n => ⟨Metric.closedBall 0 (|Rs h| + G * n + 1) ×ˢ Set.univ,
          (isCompact_closedBall _ _).prod isCompact_univ, fun s hs => ⟨mem_closedBall_zero_iff.mpr (bd n s hs), trivial⟩⟩)
        ((0 : E), (⟨v, by simp [hv]⟩ : Dir E))
      exact ⟨μ, pμ, St, fun e => absurd e hK1⟩
  · obtain ⟨k, hk⟩ := exists_nat_ge p
    obtain ⟨G, C, G0, C0, H⟩ := DR k
    have hk2 : p ≤ 2 * ((k : ℝ) + 1) := by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
    refine ⟨2 ^ p * (1 + G * (C / c₀) + C₀ ^ p), by positivity, ?_⟩
    intro E _ _ _ _ _ K h σ d κ ν P hK hh hD μ hμ St
    have nt : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_lt_of_le (by norm_num) P.par.h16)
    have h0 := P.par.h0
    have d0 := P.dpos
    obtain ⟨W, mW, W0, HW, dr, -⟩ := H E K h σ d κ ν P hK hh hD
    obtain ⟨q0, q1⟩ := qh h h0 hh
    have M := lint_le G0 HW (stat_geo measurable_stepK St mW W0 q0 q1 (by positivity) dr)
    have e : G * (C * (h / (d ^ 2) ^ (k + 1)) / (1 - (1 - c₀ * h))) = G * (C / c₀) / (d ^ 2) ^ (k + 1) := by
      rw [sub_sub_cancel]; field_simp
    rw [e] at M
    exact lp_of_even measurable_obs h0 d0 C00 (by positivity) hp hk2 (HR h h0 hh).1 M

end RTS.StepUMain
