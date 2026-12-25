import RTS.Langevin.GeneralTargets.PartialRefreshMean
/-!
# The expansions of the turn and of the refresh, and the means of their quadratic parts

Paper on constant speed, Online Appendix 1, `lem:s-expansions`, parts (ii) and (iii), in the form that is printed there. For a direction `u` and a
vector `w` let `q = u·w`, `w⊥ = P_u w` (`AnisoKick.proj`) and `p = |w⊥|²`.

* `turnA`, `turnB`, `refreshA`, `refreshB`: the printed vectors `A_u(w)`, `B_u(w)`, `Â_u(w)`, `B̂_u(w)`.
* `turn_four`, `refresh_four`: part (ii), the expansions of the turn and of the refresh with the remainders `24 |w|⁴` and `800 |w|⁴`.
* `quad_mean`, `quad_sq`: for a standard normal vector `ζ` the vector `-½ p u - λ q ζ⊥` has the mean `-½ (D-1) u`, and the mean square of its
  distance from it is `(½ + λ²)(D-1)`.
* `quadratic_parts`: part (iii). It is the case `λ = ½` for the turn, with the mean square `¾ (D-1)`, and `λ = 1` for the refresh, with `3/2 (D-1)`.
  Both are at most `2 D`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.QuadraticPartMoments
open Sampler AnisoKick GelKick GelNoise GelPrKick NoisyStep
open ConstFrictionMoments (HI)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-! ### The printed vectors -/

/-- `A_u(w) = -½ p u - ½ q w⊥`, the quadratic part of the turn. -/
noncomputable def turnA (u w : E) : E := -((1 / 2 * ‖proj u w‖ ^ 2) • u) - (1 / 2 * ⟪u, w⟫) • proj u w

/-- `B_u(w) = ½ q p u + (q²/6 - p/3) w⊥`, the cubic part of the turn. -/
noncomputable def turnB (u w : E) : E := (1 / 2 * ⟪u, w⟫ * ‖proj u w‖ ^ 2) • u + (1 / 6 * ⟪u, w⟫ ^ 2 - 1 / 3 * ‖proj u w‖ ^ 2) • proj u w

/-- `Â_u(w) = -½ p u - q w⊥`, the quadratic part of the refresh. -/
noncomputable def refreshA (u w : E) : E := -((1 / 2 * ‖proj u w‖ ^ 2) • u) - ⟪u, w⟫ • proj u w

/-- `B̂_u(w) = q p u + (q² - p/2) w⊥`, the cubic part of the refresh. -/
noncomputable def refreshB (u w : E) : E := (⟪u, w⟫ * ‖proj u w‖ ^ 2) • u + (⟪u, w⟫ ^ 2 - 1 / 2 * ‖proj u w‖ ^ 2) • proj u w

theorem turnA_eq {u : E} (hu : ‖u‖ = 1) (w : E) : turnA u w = qua u w := by
  rw [turnA, qua, norm_proj_sq hu, proj]; module

theorem turnB_eq {u : E} (hu : ‖u‖ = 1) (w : E) : turnB u w = cub u w := by
  rw [turnB, cub, norm_proj_sq hu, proj]; module

theorem refreshA_eq {u : E} (hu : ‖u‖ = 1) (w : E) : refreshA u w = qpr u w := by
  rw [refreshA, qpr, norm_proj_sq hu, proj]; module

theorem refreshB_eq {u : E} (hu : ‖u‖ = 1) (w : E) : refreshB u w = cpr u w := by
  rw [refreshB, cpr, norm_proj_sq hu, proj]; module

/-- **Part (ii) for the turn.** -/
theorem turn_four (u : Dir E) (w : E) :
    ‖(KK w u : E) - ((u : E) + proj (u : E) w + turnA (u : E) w + turnB (u : E) w)‖ ≤ 24 * ‖w‖ ^ 4 := by
  rw [turnA_eq (norm_dir u), turnB_eq (norm_dir u)]; exact KK_four w u

/-- **Part (ii) for the refresh.** The vector `nrm u (u + w)` is the direction of `u + w`. -/
theorem refresh_four (u : Dir E) (w : E) :
    ‖(nrm u ((u : E) + w) : E) - ((u : E) + proj (u : E) w + refreshA (u : E) w + refreshB (u : E) w)‖ ≤ 800 * ‖w‖ ^ 4 := by
  rw [refreshA_eq (norm_dir u), refreshB_eq (norm_dir u)]; exact pr_four u w

theorem turnA_quad (u w : E) : turnA u w = quad (1 / 2) u w := by rw [turnA, quad]; module

theorem refreshA_quad (u w : E) : refreshA u w = quad 1 u w := by rw [refreshA, quad]; module

/-! ### The means for a normal vector -/

/-- The squared length of a combination of a unit vector and a vector orthogonal to it. -/
theorem sq_two {u v : E} (hu : ‖u‖ = 1) (h : ⟪u, v⟫ = 0) (a b : ℝ) : ‖a • u + b • v‖ ^ 2 = a ^ 2 + b ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, hu, real_inner_smul_left, real_inner_smul_right, h, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem quad_int (lam : ℝ) (u : Dir E) : Integrable (fun ζ : E => quad lam (u : E) ζ) (stdGaussian E) := by
  have c : Continuous fun ζ : E => quad lam (u : E) ζ := by unfold quad proj; fun_prop
  exact ((ChiMoments.integrable_norm (E := E) 2).const_mul (1 / 2 + |lam|)).mono' c.aestronglyMeasurable
    (.of_forall fun ζ => norm_quad_le lam (norm_dir u) ζ)

/-- **The mean of the quadratic part** does not depend on `λ`. -/
theorem quad_mean (lam : ℝ) (u : Dir E) : ∫ ζ : E, quad lam (u : E) ζ ∂stdGaussian E = -((dd - 1) / 2) • (u : E) := by
  refine ext_inner_left ℝ fun w => ?_
  rw [← integral_inner (quad_int lam u) w]
  have h := (((hi_norm (E := E)).sub (hi_two u)).mul (-(1 / 2) * ⟪w, (u : E)⟫)).sub
    (((hi_pair (u : E) w).sub ((hi_two u).mul ⟪w, (u : E)⟫)).mul lam)
  have e : ∀ ζ : E, -(1 / 2) * ⟪w, (u : E)⟫ * (‖ζ‖ ^ 2 - ⟪ζ, (u : E)⟫ ^ 2) -
      lam * (⟪ζ, (u : E)⟫ * ⟪ζ, w⟫ - ⟪w, (u : E)⟫ * ⟪ζ, (u : E)⟫ ^ 2) = ⟪w, quad lam (u : E) ζ⟫ := fun ζ => by
    rw [quad, norm_proj_sq (norm_dir u), proj]
    simp only [inner_sub_right, real_inner_smul_right]
    rw [real_inner_comm ζ (u : E), real_inner_comm ζ w]; ring
  rw [← funext e, h.2, real_inner_smul_right, real_inner_comm w (u : E)]; ring

/-- **The mean square of the distance from the mean.** -/
theorem quad_sq (lam : ℝ) (u : Dir E) :
    HI (stdGaussian E) (fun ζ => ‖quad lam (u : E) ζ - -((dd - 1) / 2) • (u : E)‖ ^ 2) ((1 / 2 + lam ^ 2) * (dd - 1)) := by
  have : Nontrivial E := ⟨⟨(u : E), 0, fun h => by have := norm_dir u; rw [h, norm_zero] at this; exact zero_ne_one this⟩⟩
  have h := (((((((hi_norm4 (E := E)).add (hi_four u)).add (hi_const ((dd - 1) ^ 2))).add ((hi_mix u).mul (-2))).add
    ((hi_norm (E := E)).mul (-(2 * (dd - 1))))).add ((hi_two u).mul (2 * (dd - 1)))).mul (1 / 4)).add (((hi_mix u).sub (hi_four u)).mul (lam ^ 2))
  refine h.congr (fun ζ => ?_) (by ring)
  have e : quad lam (u : E) ζ - -((dd - 1) / 2) • (u : E) =
      (-(1 / 2) * (‖proj (u : E) ζ‖ ^ 2 - (dd - 1))) • (u : E) + (-(lam * ⟪(u : E), ζ⟫)) • proj (u : E) ζ := by rw [quad]; module
  rw [e, sq_two (norm_dir u) (inner_proj (norm_dir u) ζ), norm_proj_sq (norm_dir u), real_inner_comm ζ (u : E)]; ring

/-- **Part (iii).** For a standard normal vector `ζ` both quadratic parts have the mean `-½ (D-1) u`. The mean squares of the distance from it are
`¾ (D-1)` and `3/2 (D-1)`. -/
theorem quadratic_parts (u : Dir E) :
    (Integrable (fun ζ : E => turnA (u : E) ζ) (stdGaussian E) ∧ ∫ ζ : E, turnA (u : E) ζ ∂stdGaussian E = -((dd - 1) / 2) • (u : E)) ∧
    (Integrable (fun ζ : E => refreshA (u : E) ζ) (stdGaussian E) ∧ ∫ ζ : E, refreshA (u : E) ζ ∂stdGaussian E = -((dd - 1) / 2) • (u : E)) ∧
    HI (stdGaussian E) (fun ζ => ‖turnA (u : E) ζ - -((dd - 1) / 2) • (u : E)‖ ^ 2) (3 / 4 * (dd - 1)) ∧
    HI (stdGaussian E) (fun ζ => ‖refreshA (u : E) ζ - -((dd - 1) / 2) • (u : E)‖ ^ 2) (3 / 2 * (dd - 1)) := by
  simp only [turnA_quad, refreshA_quad]
  exact ⟨⟨quad_int _ u, quad_mean _ u⟩, ⟨quad_int _ u, quad_mean _ u⟩, (quad_sq (1 / 2) u).congr (fun _ => rfl) (by ring),
    (quad_sq 1 u).congr (fun _ => rfl) (by ring)⟩

/-- **The constant of the lemma**: both mean squares are at most `2 D`. -/
theorem quadratic_parts_le (u : Dir E) :
    ∫ ζ : E, ‖turnA (u : E) ζ - -((dd - 1) / 2) • (u : E)‖ ^ 2 ∂stdGaussian E ≤ 2 * dd ∧
    ∫ ζ : E, ‖refreshA (u : E) ζ - -((dd - 1) / 2) • (u : E)‖ ^ 2 ∂stdGaussian E ≤ 2 * dd := by
  obtain ⟨-, -, a, b⟩ := quadratic_parts u
  have d0 : 0 ≤ dd := Nat.cast_nonneg _
  rw [a.2, b.2]
  constructor <;> linarith

/-- The lemma speaks about every direction of every space, for example about a direction of `ℝ²`, where the mean square for the turn is `¾`. -/
example (u : Dir (EuclideanSpace ℝ (Fin 2))) :
    ∫ ζ, ‖turnA (u : EuclideanSpace ℝ (Fin 2)) ζ - -(((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) / 2) • (u : EuclideanSpace ℝ (Fin 2))‖ ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) = 3 / 4 := by
  rw [(quadratic_parts u).2.2.1.2, finrank_euclideanSpace_fin]; norm_num

end RTS.QuadraticPartMoments
