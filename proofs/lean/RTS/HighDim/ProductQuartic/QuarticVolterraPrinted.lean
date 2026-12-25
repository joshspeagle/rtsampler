import RTS.HighDim.ProductQuartic.QuarticStatements

/-!
# The equation of `res:product-quartic`(i) as it is printed

`MeanQuartic.energy_quartic` uses `MeanShadow.Vol`, where the forcing and the kernel are responses (`MeanResponse.Re`).
`eqn_iff` shows that this is the printed equation, with the forcing `E[(v₀² - 1) h(x_ϑ, v_ϑ)]` and the kernel `C_vL'`.
`one_sol` gives exactly one solution among the functions that are continuous on `[0, ∞)`.
`gam_eq` writes the covariance `Γ` with the printed centring `φ₁(x, v) - E φ₁(x₀, v)`.
`energy_printed` is part (i) of the theorem in this form.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal

namespace RTS.RevDVolterra

open Sampler MartsLimit ProductStart MeanStart MeanResponse MeanDuhamel MeanCorrelation MeanField MeanShadow MeanSmall MeanVar
  MeanAmplitude MeanQuartic
open PairLaw (mu En)
open MeanFree (Po phi)

variable {L l l1 : ℝ → ℝ} {h : LeapMap.Z → ℝ}

/-- The Volterra equation as printed, `X(ϑ) = E[(v₀² - 1) h(x_ϑ, v_ϑ)] + ∫₀^ϑ C_vL'(ϑ - τ) X(τ) dτ` for `ϑ ≥ 0`. -/
def Eqn (L l : ℝ → ℝ) (h : LeapMap.Z → ℝ) (X : ℝ → ℝ) : Prop := ∀ θ, 0 ≤ θ →
  X θ = ∫ y, (y.2 ^ 2 - 1) * h (phi l θ y) ∂mu L + ∫ τ in (0 : ℝ)..θ, deriv (CvL L l) (θ - τ) * X τ

/-- The printed equation is the one with the responses. -/
theorem eqn_iff (P : Po L l l1) (O : Obs L h) (X : ℝ → ℝ) : Eqn L l h X ↔
    ∀ r, 0 ≤ r → X r = Re L l l1 h r + ∫ s in (0 : ℝ)..r, Re L l l1 (pw l) (r - s) * X s := by
  refine forall₂_congr fun θ hθ => ?_
  have e : ∫ τ in (0 : ℝ)..θ, deriv (CvL L l) (θ - τ) * X τ = ∫ s in (0 : ℝ)..θ, Re L l l1 (pw l) (θ - s) * X s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hθ] at hs
    simp only [(CvL_deriv P (sub_nonneg.mpr hs.2)).2]
  rw [response P O hθ, e]

/-- **Exactly one continuous solution on `[0, ∞)`.** -/
theorem one_sol (P : Po L l l1) (O : Obs L h) : ∃ X : ℝ → ℝ, Vol L l l1 h X ∧ Eqn L l h X ∧
    ∀ Y, ContinuousOn Y (Ici 0) → Eqn L l h Y → EqOn Y X (Ici 0) := by
  obtain ⟨X, V, U⟩ := vol_exists P O
  refine ⟨X, V, (eqn_iff P O X).mpr V.2, fun Y cY hY r hr => ?_⟩
  have c : Continuous fun s => Y (max 0 s) :=
    cY.comp_continuous (continuous_const.max continuous_id) fun s => le_max_left 0 s
  have hZ : Vol L l l1 h fun s => Y (max 0 s) := by
    refine ⟨c, (eqn_iff P O fun s => Y (max 0 s)).mp fun θ hθ => ?_⟩
    have e : ∫ τ in (0 : ℝ)..θ, deriv (CvL L l) (θ - τ) * Y (max 0 τ) = ∫ τ in (0 : ℝ)..θ, deriv (CvL L l) (θ - τ) * Y τ := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hθ] at hs
      simp only [max_eq_right hs.1]
    show Y (max 0 θ) = _ + ∫ τ in (0 : ℝ)..θ, deriv (CvL L l) (θ - τ) * Y (max 0 τ)
    rw [e, max_eq_right hθ]; exact hY θ hθ
  have a := U _ hZ r hr
  simp only [max_eq_right (mem_Ici.mp hr)] at a
  exact a

/-- The centred modifier is `φ₁(x, v) - E φ₁(x₀, v)`. -/
theorem gc_eq (P : Po L l l1) (y : LeapMap.Z) : gc L l l1 y = p1 l l1 y - ∫ x, p1 l l1 (x, y.2) ∂pr L := by
  have := prob_pr P
  have i1 := pr_int P (Fam.force P).2
  have i2 := pr_int P (f := fun x => l x ^ 2) (Fam.npow P (Fam.force P).1 2)
  have e : ∀ x, p1 l l1 (x, y.2) = -(y.2 ^ 2 / 24) * l1 x + 1 / 12 * l x ^ 2 := fun x => by simp only [p1]; ring
  have s := integral_add (i1.const_mul (-(y.2 ^ 2 / 24))) (i2.const_mul (1 / 12))
  simp only [e]
  rw [s, integral_const_mul, integral_const_mul, gc]; simp only [p1]; ring

/-- The printed covariance `Γ(ϑ) = E[φ̃₁,₀ φ₁,ϑ] + ∫₀^ϑ X(ϑ - τ) E[φ̃₁,₀ p_τ] dτ`. -/
noncomputable def GamP (L l l1 X : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ y, (p1 l l1 y - ∫ x, p1 l l1 (x, y.2) ∂pr L) * p1 l l1 (phi l θ y) ∂mu L +
    ∫ τ in (0 : ℝ)..θ, X (θ - τ) * ∫ y, (p1 l l1 y - ∫ x, p1 l l1 (x, y.2) ∂pr L) * ((phi l τ y).2 * l (phi l τ y).1) ∂mu L

theorem gam_eq (P : Po L l l1) (X : ℝ → ℝ) (θ : ℝ) : Gam L l l1 X θ = GamP L l l1 X θ := by
  simp only [Gam, GamP, fr, gc_eq P, pw]

/-- **`res:product-quartic`(i) as printed**, with `D = n + 1` and `h_⊥ = ϑ/K`. -/
theorem energy_printed : ∃ X : ℝ → ℝ, ContinuousOn X (Ici 0) ∧ Eqn L4 l4 (p1 l4 m4) X ∧
    (∀ Y, ContinuousOn Y (Ici 0) → Eqn L4 l4 (p1 l4 m4) Y → EqOn Y X (Ici 0)) ∧
    ∀ θ, 0 < θ → 0 < 2 * (GamP L4 l4 m4 X 0 - GamP L4 l4 m4 X θ) ∧ ∃ G : ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n → Tendsto (fun K : ℕ => Var[Wn L4 n (√((n : ℝ) + 1) * (θ / K)) K; rh L4 n]
        / (((n : ℝ) + 1) * (θ / K) ^ 4)) atTop (𝓝 (G n))) ∧
      Tendsto G atTop (𝓝 (2 * (GamP L4 l4 m4 X 0 - GamP L4 l4 m4 X θ))) := by
  obtain ⟨X, V, E, U⟩ := one_sol po4 (p1_obs quartic_pt)
  have h6 : ContDiff ℝ 6 L4 := by fun_prop
  refine ⟨X, V.1.continuousOn, E, U, fun θ hθ => ?_⟩
  rw [← gam_eq po4, ← gam_eq po4]
  exact ⟨quartic_pos V hθ, energy_var quartic_pt h6 V hθ⟩

end RTS.RevDVolterra
