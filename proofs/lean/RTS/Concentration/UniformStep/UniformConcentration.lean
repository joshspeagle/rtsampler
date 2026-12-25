import RTS.Concentration.UniformStep.UniformMeanRate

/-!
# Concentration onto the noisy circular orbit with constants that do not depend on the step (`thm:uniform`)

`uniform` collects the results: one `h₀`, one `D₀` and constants that depend only on the frictions, for existence, for
every moment of the distance to the noisy circular orbit, for the mean, and for the distance to the unit orbit. -/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.DstarUniform

open Sampler NoisyStep StepMoments LyapunovStep LocalContraction DstarState DstarJoint Existence

/-- Near `1` the fixed point of the limit map is unique, for all refresh levels at once. So `Rs h` in `uniform` is the
radius `R_σ` of `lem:apx-local` and `thm:concentration`. -/
theorem orbit_unique {γn : ℝ} (hγ : 0 < γn) : ∃ r h₁ : ℝ, 0 < r ∧ 0 < h₁ ∧ ∀ h σ σ' T T' R R' : ℝ, 0 < h → h ≤ h₁ →
    σ ^ 2 * h = 2 * γn → σ' ^ 2 * h = 2 * γn → |R - 1| ≤ r → |R' - 1| ≤ r → Fl h σ T (R, 0) = (R, 0) →
    Fl h σ' T' (R', 0) = (R', 0) → R = R' := by
  obtain ⟨t0, t00, -, C, C0, H⟩ := KK_bounds hγ
  obtain ⟨t, ht⟩ : ∃ t, t = min t0 (1 / (2 * (C + 1))) := ⟨_, rfl⟩
  have tp : 0 < t := by rw [ht]; positivity
  have tC : C * t ≤ 1 / 2 := by
    have : t ≤ 1 / (2 * (C + 1)) := by rw [ht]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have key : ∀ h σ T R : ℝ, 0 < h → σ ^ 2 * h = 2 * γn → Fl h σ T (R, 0) = (R, 0) → KK γn h R 0 = 1 := fun h σ T R h0 hs e => by
    have e := congrArg Prod.fst e
    simp only [Fl] at e
    rw [show σ ^ 2 * h ^ 2 = 2 * γn * h by linear_combination h * hs, F1_eq] at e
    have h2 : h ^ 2 * (1 - KK γn h R 0) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (by positivity)
    · linarith
  refine ⟨t, t, tp, tp, fun h σ σ' T T' R R' h0 hh hs hs' hR hR' e e' => ?_⟩
  have := (H t h R 0 R' 0 tp (by rw [ht]; exact min_le_left _ _) h0 hh hR (by simpa using tp.le) hR' (by simpa using tp.le)).2
  rw [key h σ T R h0 hs e, key h σ' T' R' h0 hs' e'] at this
  have h5 : |R - R'| ≤ C * t * |R - R'| := by simpa [abs_sub_comm] using this
  have h6 : |R - R'| ≤ 0 := by nlinarith [abs_nonneg (R - R')]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h6)

/-- **`thm:uniform`.** Every stationary law with `h ≤ h₀` and `D ≥ D₀` is within `O(D^{-1/2})` of the noisy circular orbit
`(R_σ, 0)` in `L^p`, its mean is within `O(1/D)`, and stationary laws exist. The constants do not depend on `h`. -/
theorem uniform {γn Γ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) : ∃ (h₀ D₀ C₀ : ℝ) (Rs : ℝ → ℝ), 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 ≤ C₀ ∧
    (∀ h, 0 < h → h ≤ h₀ → |Rs h - 1| ≤ C₀ * h ∧ ∀ σ T, σ ^ 2 * h = 2 * γn → Fl h σ T (Rs h, 0) = (Rs h, 0)) ∧
    -- existence
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → h ≤ h₀ → D₀ ≤ d ^ 2 →
        ∃ μ : Measure (E × Dir E), IsProbabilityMeasure μ ∧ Stationary h σ d κ ν μ ∧ Inv μ) ∧
    -- moments
    (∀ p : ℝ, 0 < p → ∃ C, 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → h ≤ h₀ → D₀ ≤ d ^ 2 →
      ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ →
        ∫⁻ s, ENNReal.ofReal (rad (Rs h) (obs s) ^ p) ∂μ ≤ ENNReal.ofReal (C * (1 / d) ^ p) ∧
        ∫⁻ s, ENNReal.ofReal (rad 1 (obs s) ^ p) ∂μ ≤ ENNReal.ofReal (C * (h + 1 / d) ^ p)) ∧
    -- means
    ∃ C, 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → h ≤ h₀ → D₀ ≤ d ^ 2 →
      ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ → Integrable (fun s => ‖s.1‖ ^ 2) μ ∧
        |∫ s, ‖s.1‖ ^ 2 ∂μ - Rs h| ≤ C / d ^ 2 ∧ |∫ s, ⟪s.1, (s.2 : E)⟫ ∂μ| ≤ C / d ^ 2 := by
  obtain ⟨h₂, D₂, C₀, Rs, h20, h21, C00, HR, HP⟩ := uniform_rate hγ hΓ
  obtain ⟨h₃, D₃, h30, HE⟩ := DstarExist.exists_stationary hγ hΓ
  obtain ⟨h₄, C₁, h40, C10, HM⟩ := DstarMeanRate.mean_aux hγ hΓ C00
  obtain ⟨h₀, e₀⟩ : ∃ h₀, h₀ = min h₂ (min h₃ h₄) := ⟨_, rfl⟩
  have l2 : h₀ ≤ h₂ := by rw [e₀]; exact min_le_left _ _
  have l3 : h₀ ≤ h₃ := by rw [e₀]; exact (min_le_right _ _).trans (min_le_left _ _)
  have l4 : h₀ ≤ h₄ := by rw [e₀]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨h₀, max D₂ D₃, C₀, Rs, by rw [e₀]; positivity, l2.trans h21, C00, fun h h0 hh => HR h h0 (hh.trans l2), ?_, ?_, ?_⟩
  · intro E _ _ _ _ _ h σ d κ ν P hh hD
    exact HE E h σ d κ ν P (hh.trans l3) ((le_max_right _ _).trans hD)
  · intro p hp
    obtain ⟨C, C0, H⟩ := HP p hp
    refine ⟨C, C0, ?_⟩
    intro E _ _ _ _ _ h σ d κ ν P hh hD
    exact H E h σ d κ ν P (hh.trans l2) ((le_max_left _ _).trans hD)
  · obtain ⟨C, C0, H⟩ := HP 2 (by norm_num)
    refine ⟨C₁ * (1 + C), by positivity, ?_⟩
    intro E _ _ _ _ _ h σ d κ ν P hh hD μ hμ St
    have h0 := P.par.h0
    have d0 := P.dpos
    have M := (H E h σ d κ ν P (hh.trans l2) ((le_max_left _ _).trans hD) μ hμ St).1
    obtain ⟨r1, r2⟩ := HR h h0 (hh.trans l2)
    have hK : LocalContraction.KK γn h (Rs h) 0 = 1 := by
      have e := congrArg Prod.fst (r2 σ 0 P.hs)
      simp only [Fl] at e
      rw [P.s_eq, F1_eq] at e
      have h2 : 0 < h ^ 2 := by positivity
      have : h ^ 2 * (1 - LocalContraction.KK γn h (Rs h) 0) = 0 := by linarith
      rcases mul_eq_zero.mp this with h3 | h3 <;> linarith
    have mo := measurable_obs (E := E)
    have mq : Measurable fun s : E × Dir E => ((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2 := by fun_prop
    have e1 : ∀ s : E × Dir E, rad (Rs h) (obs s) ^ (2 : ℝ) = ((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2 := fun s => by
      rw [rpow_two, rad_sq]
    simp only [e1] at M
    have e2 : C * (1 / d) ^ (2 : ℝ) = C / d ^ 2 := by rw [rpow_two, one_div, inv_pow]; rfl
    rw [e2] at M
    have n0 : ∀ s : E × Dir E, 0 ≤ ((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2 := fun s => by positivity
    have iq : Integrable (fun s : E × Dir E => ((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) μ := by
      refine ⟨mq.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall n0)]
      exact M.trans_lt ENNReal.ofReal_lt_top
    have m2 : ∫ s, (((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) ∂μ ≤ C / d ^ 2 := by
      rw [← ofReal_integral_eq_lintegral_ofReal iq (.of_forall n0)] at M
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp M
    obtain ⟨b0, b1, b2⟩ := HM E h σ d κ ν P (hh.trans l4) (Rs h) r1 hK μ hμ St iq
    have b3 : C₁ * (1 / d ^ 2 + ∫ s, (((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) ∂μ) ≤ C₁ * (1 + C) / d ^ 2 := by
      have := mul_le_mul_of_nonneg_left (add_le_add_right m2 (1 / d ^ 2)) C10
      refine this.trans (le_of_eq ?_)
      ring
    exact ⟨b0, b1.trans b3, b2.trans b3⟩

end RTS.DstarUniform
