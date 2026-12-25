import RTS.Bias.AveragedStep.SphericalLaplacian
/-!
# The mean velocity and the mean square of its components after one noisy step

Paper on constant speed, Online Appendix 1, `prop:s-turning`, in the units of the paper. A step of the length `h` from the position `x` with the velocity
`v = √D u` uses the score `s(y) + σ ζ` at the midpoint `y = x + (h/2) v`. The velocity after the step is `v' = √D K`, where `K` is the turn of `u` with
the vector `(c h/√D)(s(y) + σ ζ)` and `c = D/(D-1)` (`vel`). The noise friction `γ = σ² h/2` stays fixed, so `σ² = 2 γ/h`. With `f = P_u s(x)` and for
every coordinate, that is, for every unit vector `a`,

  `E a·v' = a·v + c h (a·f - γ a·v) + O(h²)`,
  `E (a·v')² = (a·v)² + 2 c h ((a·f)(a·v) + c γ (1 - (a·v)²)) + O(h²)`,

uniformly for `|x| ≤ R` and for all directions (`noisy_turn`). The proof puts the functions `a·u` and `(a·u)²` into `AvgFriction.friction_ii` and uses their
spherical Laplacians `-(D-1) a·u` and `2 - 2 D (a·u)²`.
-/
open Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ContDiff

namespace RTS.NoisyTurnMeans
open Sampler AvgMean AvgKickMean AvgFriction AvgLapQ FlowMap FlowSteps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "dd" => (Module.finrank ℝ E : ℝ)
local notation "nn" => (cod E : ℝ)

/-- **The velocity after one noisy step** from the position `x` with the velocity `√D u`. The step has the length `h`, and the score at the midpoint is
`s(y) + σ ζ`. -/
noncomputable def vel (s : E → E) (h σ : ℝ) (x : E) (u : Dir E) (ζ : E) : E :=
  √dd • (KK ((dd / (dd - 1) * h / √dd) • (s (x + (h / 2) • √dd • (u : E)) + σ • ζ)) u : E)

/-- `P_u w = w - (u·w) u`. -/
noncomputable def pr (u w : E) : E := w - ⟪u, w⟫ • u

section fin
variable [FiniteDimensional ℝ E]

theorem nn_eq (hD : 2 ≤ Module.finrank ℝ E) : dd = nn + 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact dim_eq

theorem nn_pos (hD : 2 ≤ Module.finrank ℝ E) : 0 < nn := by
  have a := nn_eq (E := E) hD
  have b : (2 : ℝ) ≤ dd := by exact_mod_cast hD
  linarith

theorem vel_eq (hD : 2 ≤ Module.finrank ℝ E) (s : E → E) (h σ : ℝ) (x : E) (u : Dir E) (ζ : E) :
    vel s h σ x u ζ = √dd • (KK ((h * √dd) • (nn⁻¹ • (s (x + (h * √dd / 2) • (u : E)) + σ • ζ))) u : E) := by
  have n0 := nn_pos (E := E) hD
  have d := nn_eq (E := E) hD
  have d0 : 0 < dd := by linarith
  have r0 : 0 < √dd := sqrt_pos.mpr d0
  have r2 : √dd * √dd = dd := mul_self_sqrt d0.le
  have e1 : dd / (dd - 1) * h / √dd = h * √dd * nn⁻¹ := by
    have : dd - 1 = nn := by linarith
    rw [this]; field_simp; rw [sq, r2]; ring
  rw [vel, e1, smul_smul (h / 2), mul_smul (h * √dd), show h / 2 * √dd = h * √dd / 2 by ring]

omit [FiniteDimensional ℝ E] in
/-- The square of a coordinate of the velocity as a function of position and direction. -/
theorem fd_sq (a : E) (p v : E × E) : fderiv ℝ (fun p : E × E => ⟪a, p.2⟫ ^ 2) p v = 2 * ⟪a, p.2⟫ * ⟪a, v.2⟫ := by
  have h : HasFDerivAt (fun p : E × E => ⟪a, p.2⟫) ((innerSL ℝ a).comp (ContinuousLinearMap.snd ℝ E E)) p :=
    ((innerSL ℝ a).comp (ContinuousLinearMap.snd ℝ E E)).hasFDerivAt
  rw [(h.pow 2).fderiv]
  simp

omit [FiniteDimensional ℝ E] in
theorem fd_lin (a : E) (p v : E × E) : fderiv ℝ (fun p : E × E => ⟪a, p.2⟫) p v = ⟪a, v.2⟫ := by
  have h : HasFDerivAt (fun p : E × E => ⟪a, p.2⟫) ((innerSL ℝ a).comp (ContinuousLinearMap.snd ℝ E E)) p :=
    ((innerSL ℝ a).comp (ContinuousLinearMap.snd ℝ E E)).hasFDerivAt
  rw [h.fderiv]; rfl

omit [FiniteDimensional ℝ E] in
theorem bl (a p q : E) : ((innerSL ℝ a).smulRight (innerSL ℝ a) : E →L[ℝ] E →L[ℝ] ℝ) p q = ⟪a, p⟫ * ⟪a, q⟫ := by simp

omit [FiniteDimensional ℝ E] in
theorem cd_lin (a : E) {k : WithTop ℕ∞} : ContDiff ℝ k fun p : E × E => ⟪a, p.2⟫ := contDiff_const.inner ℝ contDiff_snd

/-- `Δ_S (a·u)² = 2 |a|² - 2 D (a·u)²`. -/
theorem lapS_sq [Nontrivial E] (a : E) (z : Phase E) : lapS (fun p => ⟪a, p.2⟫ ^ 2) z = 2 * ‖a‖ ^ 2 - 2 * (nn + 1) * ⟪a, (z.2 : E)⟫ ^ 2 := by
  have h := lapS_quad ((innerSL ℝ a).smulRight (innerSL ℝ a)) (fun p q => by rw [bl, bl, mul_comm]) z
  have t : tr ((innerSL ℝ a).smulRight (innerSL ℝ a)) = ‖a‖ ^ 2 := by
    rw [tr, ← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bl, Real.norm_eq_abs, sq_abs, real_inner_comm, sq]
  rw [t] at h
  simp only [bl, ← sq] at h
  exact h

variable [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- The mean of a function of the direction after the step, in the units of `AvgFriction.Fn`. -/
theorem mean_eq (hD : 2 ≤ Module.finrank ℝ E) (s : E → E) (h σ : ℝ) (x : E) (u : Dir E) (F : E → ℝ) :
    ∫ ζ, F ((√dd)⁻¹ • vel s h σ x u ζ) ∂stdGaussian E = Fn nn⁻¹ s σ (h * √dd) (fun p => F p.2) (x, u) := by
  have d0 : 0 < dd := by have := nn_eq (E := E) hD; have := nn_pos (E := E) hD; linarith
  have r0 : √dd ≠ 0 := (sqrt_pos.mpr d0).ne'
  rw [Fn]
  congr 1
  funext ζ
  rw [vel_eq hD, smul_smul, inv_mul_cancel₀ r0, one_smul]
  simp only [DKD, List.map_cons, List.map_nil, Sampler.run, act, emb]

/-- **Noise as a friction.** Let the score `s` have two continuous derivatives, let `γ ≥ 0` and `R` be fixed, and let `a` be a unit vector. There is a
constant `C` such that for all `|x| ≤ R`, all directions `u` and all steps with `√D h ≤ 1` the mean of the coordinate `a·v'` of the velocity after a step
with `σ² = 2 γ/h`, and the mean of its square, have the printed expansions up to `C h²`. -/
theorem noisy_turn (hD : 2 ≤ Module.finrank ℝ E) {s : E → E} (hs : ContDiff ℝ 2 s) {γ : ℝ} (g0 : 0 ≤ γ) {a : E} (ha : ‖a‖ = 1) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (x : E) (u : Dir E) (h : ℝ), ‖x‖ ≤ R → 0 < h → √dd * h ≤ 1 →
      |∫ ζ, ⟪a, vel s h √(2 * γ / h) x u ζ⟫ ∂stdGaussian E -
        (⟪a, √dd • (u : E)⟫ + dd / (dd - 1) * h * (⟪a, pr (u : E) (s x)⟫ - γ * ⟪a, √dd • (u : E)⟫))| ≤ C * h ^ 2 ∧
      |∫ ζ, ⟪a, vel s h √(2 * γ / h) x u ζ⟫ ^ 2 ∂stdGaussian E -
        (⟪a, √dd • (u : E)⟫ ^ 2 + 2 * (dd / (dd - 1)) * h *
          (⟪a, pr (u : E) (s x)⟫ * ⟪a, √dd • (u : E)⟫ + dd / (dd - 1) * γ * (1 - ⟪a, √dd • (u : E)⟫ ^ 2)))| ≤ C * h ^ 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have n0 := nn_pos (E := E) hD
  have d := nn_eq (E := E) hD
  have d0 : 0 < dd := by linarith
  have r0 : 0 < √dd := sqrt_pos.mpr d0
  have r2 : √dd ^ 2 = nn + 1 := by rw [sq_sqrt d0.le, d]
  have G0 : 0 ≤ 2 * γ * √dd := by positivity
  obtain ⟨C₁, c1, H₁⟩ := friction_ii (c := nn⁻¹) (by positivity) hs (cd_lin a) R G0
  obtain ⟨C₂, c2, H₂⟩ := friction_ii (c := nn⁻¹) (by positivity) hs ((cd_lin a).pow 2) R G0
  refine ⟨√dd * C₁ * dd + dd * C₂ * dd, by positivity, fun x u h hx h0 h1 => ?_⟩
  have s2 : √(2 * γ / h) ^ 2 = 2 * γ / h := sq_sqrt (by positivity)
  have hG : √(2 * γ / h) ^ 2 * (h * √dd) ≤ 2 * γ * √dd := le_of_eq (by rw [s2]; field_simp)
  have t0 : 0 ≤ h * √dd := by positivity
  have b₁ := H₁ (x, u) (h * √dd) √(2 * γ / h) hx t0 (by linarith) (sqrt_nonneg _) hG
  have b₂ := H₂ (x, u) (h * √dd) √(2 * γ / h) hx t0 (by linarith) (sqrt_nonneg _) hG
  have hh : (h * √dd) ^ 2 = dd * h ^ 2 := by rw [mul_pow, sq_sqrt d0.le]; ring
  rw [lapS_lin, ← mean_eq hD s h _ x u fun p => ⟪a, p⟫] at b₁
  rw [lapS_sq, ← mean_eq hD s h _ x u fun p => ⟪a, p⟫ ^ 2] at b₂
  simp only [opA, opB, fd_lin, fd_sq, emb, inner_zero_right, mul_zero, zero_add, real_inner_smul_right, hh, s2] at b₁ b₂
  have e₁ : ∫ ζ, ⟪a, vel s h √(2 * γ / h) x u ζ⟫ ∂stdGaussian E = √dd * ∫ ζ, (√dd)⁻¹ * ⟪a, vel s h √(2 * γ / h) x u ζ⟫ ∂stdGaussian E := by
    rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ r0.ne', one_mul]
  have e₂ : ∫ ζ, ⟪a, vel s h √(2 * γ / h) x u ζ⟫ ^ 2 ∂stdGaussian E = dd * ∫ ζ, ((√dd)⁻¹ * ⟪a, vel s h √(2 * γ / h) x u ζ⟫) ^ 2 ∂stdGaussian E := by
    simp only [mul_pow, inv_pow, sq_sqrt d0.le]
    rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ d0.ne', one_mul]
  rw [e₁, e₂]
  generalize (∫ ζ, (√dd)⁻¹ * ⟪a, vel s h √(2 * γ / h) x u ζ⟫ ∂stdGaussian E) = F₁ at b₁ ⊢
  generalize (∫ ζ, ((√dd)⁻¹ * ⟪a, vel s h √(2 * γ / h) x u ζ⟫) ^ 2 ∂stdGaussian E) = F₂ at b₂ ⊢
  rw [ha] at b₂
  have ep : ⟪a, s x - ⟪(u : E), s x⟫ • (u : E)⟫ = ⟪a, pr (u : E) (s x)⟫ := rfl
  rw [ep] at b₁ b₂
  simp only [real_inner_smul_right]
  generalize ⟪a, pr (u : E) (s x)⟫ = q at b₁ b₂ ⊢
  generalize ⟪a, (u : E)⟫ = A at b₁ b₂ ⊢
  generalize √dd = r at *
  rw [d] at b₁ b₂ ⊢
  have dn : nn + 1 - 1 = nn := by ring
  rw [dn]
  generalize nn = n at *
  have n1 := n0.ne'
  have hh0 : 0 ≤ h ^ 2 := sq_nonneg h
  constructor
  · have e : r * F₁ - (r * A + (n + 1) / n * h * (q - γ * (r * A))) =
        r * (F₁ - A - h * r * (n⁻¹ * q) - 1 / 2 * (2 * γ / h) * n⁻¹ ^ 2 * ((n + 1) * h ^ 2) * -(n * A)) := by
      field_simp
      linear_combination (h * q) * r2
    rw [e, abs_mul, abs_of_pos r0]
    refine (mul_le_mul_of_nonneg_left b₁ r0.le).trans ?_
    have : 0 ≤ (n + 1) * C₂ * (n + 1) * h ^ 2 := by positivity
    linarith
  · have e : (n + 1) * F₂ - ((r * A) ^ 2 + 2 * ((n + 1) / n) * h * (q * (r * A) + (n + 1) / n * γ * (1 - (r * A) ^ 2))) =
        (n + 1) * (F₂ - A ^ 2 - h * r * (2 * A * (n⁻¹ * q)) - 1 / 2 * (2 * γ / h) * n⁻¹ ^ 2 * ((n + 1) * h ^ 2) * (2 * 1 ^ 2 - 2 * (n + 1) * A ^ 2)) := by
      rw [mul_pow, r2]
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos (by linarith : 0 < n + 1)]
    refine (mul_le_mul_of_nonneg_left b₂ (by linarith)).trans ?_
    have : 0 ≤ r * C₁ * (n + 1) * h ^ 2 := by positivity
    linarith

/-- The conditions hold for example for the standard normal distribution in the plane, with the score `s(x) = -x`, `γ = 1` and every coordinate `i`. -/
example (i : Fin 2) := noisy_turn (E := EuclideanSpace ℝ (Fin 2)) (s := fun x => -x) (by simp) contDiff_neg zero_le_one (a := EuclideanSpace.single i 1) (by simp) 1

end fin

end RTS.NoisyTurnMeans
