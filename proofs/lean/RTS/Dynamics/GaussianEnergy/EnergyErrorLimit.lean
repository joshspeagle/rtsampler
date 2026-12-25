import RTS.Basics.Metropolis.AcceptanceOfSum
import RTS.Dynamics.GaussianEnergy.OptimalAcceptance

/-!
# Limit law of the energy error (paper: `thm:energy`(iii), closed-form part)
-/

open MeasureTheory ProbabilityTheory Real

namespace RTS.EnergyLimit

/-- `eq:beskos-Finf` as a function of `(G₁, G₂) = (m̃₀, q₀)`. -/
noncomputable def Finf (κ θ : ℝ) (g : ℝ × ℝ) : ℝ :=
  κ * ((g.1 + κ) * (1 - cos θ) - g.2 * sin θ)

/-- For independent standard normal `G₁`, `G₂`, the limit is `N(σ²/2, σ²)` with
`σ² = 2 κ² (1 - cos θ)`. -/
theorem law_Finf (κ θ : ℝ) {v : NNReal} (hv : (v : ℝ) = 2 * κ ^ 2 * (1 - cos θ)) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (Finf κ θ) = gaussianReal (v / 2) v := by
  set P := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have i : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P := indepFun_prod measurable_id measurable_id
  have h1 : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1) P :=
    ⟨by fun_prop, by simp [P]⟩
  have h2 : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 1) P :=
    ⟨by fun_prop, by simp [P]⟩
  have l1 := gaussianReal_const_mul h1 (κ * (1 - cos θ))
  have l2 := gaussianReal_const_mul h2 (-(κ * sin θ))
  have i' : IndepFun (fun g : ℝ × ℝ => κ * (1 - cos θ) * g.1)
      (fun g : ℝ × ℝ => -(κ * sin θ) * g.2) P :=
    i.comp (φ := fun x => κ * (1 - cos θ) * x) (ψ := fun x => -(κ * sin θ) * x)
      (by fun_prop) (by fun_prop)
  have s := gaussianReal_add_gaussianReal_of_indepFun i' l1 l2
  have e : Finf κ θ = (· + κ ^ 2 * (1 - cos θ)) ∘ ((fun g : ℝ × ℝ => κ * (1 - cos θ) * g.1) +
      fun g : ℝ × ℝ => -(κ * sin θ) * g.2) := by
    funext g; simp only [Finf, Function.comp, Pi.add_apply]; ring
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), s, gaussianReal_map_add_const]
  congr 1
  · rw [hv]; ring
  · ext
    push_cast
    rw [hv]
    simp only [NNReal.coe_mk, NNReal.coe_one, mul_one]
    linear_combination κ ^ 2 * sin_sq_add_cos_sq θ

/-- With `κ = √2 ℓ²/12`, `σ² = ℓ⁴ sin²(θ/2)/18`, the profile `G_RT` at `θ = √2 ϑ`. -/
theorem variance_profile (ℓ θ : ℝ) :
    2 * (√2 * ℓ ^ 2 / 12) ^ 2 * (1 - cos θ) = ℓ ^ 4 * (1 / 18 * sin (θ / 2) ^ 2) := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
    have := cos_two_mul (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero] at this
    linarith [sin_sq_add_cos_sq (θ / 2)]
  rw [h]; linear_combination ℓ ^ 4 * sin (θ / 2) ^ 2 / 36 * h2

/-- The mean acceptance of `N(σ²/2, σ²)` is `2 Φ(-σ/2)`, including `σ = 0`. -/
theorem meanAcc_gaussian (t : NNReal) :
    Acceptance.meanAcc (gaussianReal ((t : ℝ) ^ 2 / 2) (t ^ 2)) =
      2 * gaussianReal 0 1 (Set.Iic (-(t : ℝ) / 2)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h : gaussianReal 0 1 (Set.Iic (0 : ℝ)) = 1 / 2 := by
      have s : gaussianReal 0 1 (Set.Iic (0 : ℝ)) = gaussianReal 0 1 (Set.Ici (0 : ℝ)) := by
        have := gaussianReal_map_neg (μ := 0) (v := 1)
        rw [neg_zero] at this
        conv_lhs => rw [← this, Measure.map_apply measurable_neg measurableSet_Iic]
        congr 1; ext x; simp
      have a : gaussianReal 0 1 (Set.Iic (0 : ℝ)) + gaussianReal 0 1 (Set.Ioi (0 : ℝ)) = 1 := by
        rw [← Set.compl_Iic, measure_add_measure_compl measurableSet_Iic, measure_univ]
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      rw [← Ioi_ae_eq_Ici.measure_eq] at s
      rw [← s, ← two_mul] at a
      rw [ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top, a]
    simp [Acceptance.meanAcc, h, ENNReal.mul_inv_cancel]
  · have hf := Acceptance.fluct_gaussian ht
    have hv : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    have ht0 : 0 < (t : ℝ) := by positivity
    have := nullSingletonClass_gaussianReal (μ := (t : ℝ) ^ 2 / 2) hv
    rw [hf.meanAcc_eq, Iio_ae_eq_Iic.measure_eq, ← two_mul]
    congr 1
    have l := gaussianReal_map_const_mul (μ := 0) (v := 1) (t : ℝ)
    have m := gaussianReal_map_add_const (μ := (t : ℝ) * 0) (v := .mk ((t : ℝ) ^ 2) (sq_nonneg _) * 1)
      ((t : ℝ) ^ 2 / 2)
    rw [← l, Measure.map_map (by fun_prop) (by fun_prop)] at m
    have e : gaussianReal ((t : ℝ) ^ 2 / 2) (t ^ 2) =
        gaussianReal ((t : ℝ) * 0 + (t : ℝ) ^ 2 / 2) (.mk ((t : ℝ) ^ 2) (sq_nonneg _) * 1) := by
      congr 1
      · ring
      · ext; simp
    rw [e, ← m, Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext x
    simp only [Set.mem_preimage, Function.comp, Set.mem_Iic]
    constructor <;> intro hx
    · by_contra hc; push Not at hc; nlinarith
    · nlinarith

end RTS.EnergyLimit
