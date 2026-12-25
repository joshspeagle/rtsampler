import RTS.Langevin.GeneralTargets.LipschitzScoreSize
import RTS.Langevin.GeneralTargets.CoupledOneStep
import RTS.Langevin.GeneralTargets.ReferenceChain
import RTS.Accuracy.GrowingNoise.SmallBatchRuns
/-!
# The ray tracer next to the reference chain (paper: `thm:langevin-general`)

`ray s h σ` is one DKD step of the ray tracer with the step `h √D` along the path and the noisy score `s(y) + σ ζ`. With `σ² = 2γ/h` it uses
the same normal vector `ζ` as the reference chain `ref s γ h`. `gap z w = (|x - x'|² + |√D u - v'|²) / D` is the squared distance per
coordinate between the state `z = (x, u)` of the ray tracer and the state `w = (x', v')` of the reference chain. `step_gap` is `one_step` of
`GelOne` for these two chains. `path` bounds the score along the ray tracer by the score at its start, because the ray tracer moves with
constant speed.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.GelRay
open Sampler NoisyStep GelVel GelStep GelOne GelRef NearFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {M γ h σ : ℝ}

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- **One DKD step of the ray tracer** of arc `h √D` with the noisy score `s(y) + σ ζ`. -/
noncomputable def ray (s : E → E) (h σ : ℝ) (z : Phase E) (ζ : E) : Phase E :=
  Sampler.run (fun (ζ : E) (y : E) => (dd - 1)⁻¹ • (s y + σ • ζ)) ((DKD (h * √dd)).map fun m => (m, ζ)) z

/-- The midpoint of a step. -/
noncomputable def mid (h : ℝ) (z : Phase E) : E := z.1 + (h * √dd / 2) • (z.2 : E)

/-- The squared distance per coordinate. -/
noncomputable def gap (z : Phase E) (w : E × E) : ℝ := (‖z.1 - w.1‖ ^ 2 + ‖√dd • (z.2 : E) - w.2‖ ^ 2) / dd

theorem gap_nonneg (z : Phase E) (w : E × E) : 0 ≤ gap z w := by unfold gap; positivity

theorem ray_eq (s : E → E) (h σ : ℝ) (z : Phase E) (ζ : E) :
    ray s h σ z ζ = (mid h z + (h * √dd / 2) • (KK ((h * √dd) • ((dd - 1)⁻¹ • (s (mid h z) + σ • ζ))) z.2 : E),
      KK ((h * √dd) • ((dd - 1)⁻¹ • (s (mid h z) + σ • ζ))) z.2) := by
  simp only [ray, DKD, List.map_cons, List.map_nil, Sampler.run, act, mid]

theorem root_mul (h0 : 0 < h) (g0 : 0 ≤ γ) : h * √(2 * γ / h) = √(2 * γ * h) := by
  have : 2 * γ * h = h ^ 2 * (2 * γ / h) := by field_simp
  rw [this, sqrt_mul (sq_nonneg h), sqrt_sq h0.le]

/-- The rapidity vector of the kick in the units of `GelOne`. -/
theorem rapid (hD : 2 ≤ Module.finrank ℝ E) (h0 : 0 < h) (g0 : 0 ≤ γ) (S ζ : E) :
    (h * √dd) • ((dd - 1)⁻¹ • (S + √(2 * γ / h) • ζ)) = (dd / (dd - 1) * h) • ((√dd)⁻¹ • S) + bet dd γ h • ζ := by
  have d2 : (2 : ℝ) ≤ dd := by exact_mod_cast hD
  have d0 : (0 : ℝ) < dd := by linarith
  have d1 : dd - 1 ≠ 0 := by linarith
  have q0 : 0 < √dd := sqrt_pos.mpr d0
  have q2 : √dd ^ 2 = dd := sq_sqrt d0.le
  have e1 : h * √dd * (dd - 1)⁻¹ = dd / (dd - 1) * h * (√dd)⁻¹ := by
    field_simp; rw [q2]
  have e2 : h * √dd * (dd - 1)⁻¹ * √(2 * γ / h) = bet dd γ h := by
    rw [bet, ← root_mul h0 g0, e1]; ring
  rw [smul_smul, smul_add, smul_smul, smul_smul, e2, e1]

/-- The bound for the constants of one step. -/
noncomputable def lam (M γ : ℝ) : ℝ := 1 + M + γ + rc M γ

theorem lam_facts (M0 : 0 ≤ M) (g0 : 0 ≤ γ) : 1 ≤ lam M γ ∧ M ≤ lam M γ ∧ γ ≤ lam M γ ∧ rc M γ ≤ lam M γ := by
  have := one_lc M0
  have r0 : 0 ≤ rc M γ := by unfold rc; positivity
  unfold lam
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The part of the bound of one step that contains the reference chain, at its state `w = (x, v)`. -/
noncomputable def refCost (s : E → E) (M h : ℝ) (w : E × E) : ℝ :=
  (⟪w.2, s w.1⟫ / dd) ^ 2 + (1 + ‖w.2‖ ^ 2 / dd) * big M (‖s w.1‖ ^ 2 / dd) +
    (1 / dd + h ^ 2) * (1 + ‖w.2‖ ^ 2 / dd + ‖s w.1‖ ^ 2 / dd)

theorem cost_nonneg (w : E × E) : 0 ≤ refCost s M h w := by
  have := big_nonneg (M := M) (by positivity : 0 ≤ ‖s w.1‖ ^ 2 / dd)
  unfold refCost; positivity

theorem norm_unit (D0 : 0 < dd) (x : E) : ‖(√dd)⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / dd := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, sq_sqrt D0.le]; ring

theorem gap_eq (D0 : 0 < dd) (z : Phase E) (w : E × E) :
    gap z w = ‖(√dd)⁻¹ • z.1 - (√dd)⁻¹ • w.1‖ ^ 2 + ‖(z.2 : E) - (√dd)⁻¹ • w.2‖ ^ 2 := by
  have e : (z.2 : E) - (√dd)⁻¹ • w.2 = (√dd)⁻¹ • (√dd • (z.2 : E) - w.2) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ (sqrt_pos.mpr D0).ne', one_smul]
  rw [e, ← smul_sub, norm_unit D0, norm_unit D0, gap]; ring

section step
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **One step of the ray tracer and of the reference chain with the same normal vector.** -/
theorem step_gap (H : Fld s M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (h0 : 0 < h) (h1 : h ≤ 1) (z : Phase E) (w : E × E) :
    ∫⁻ ζ, ENNReal.ofReal (gap (ray s h √(2 * γ / h) z ζ) (ref s γ h w ζ)) ∂stdGaussian E ≤
      ENNReal.ofReal ((1 + c1 (lam M γ) * h) * gap z w +
        c1 (lam M γ) * h * (refCost s M h w + (1 / dd + h ^ 2) * (‖s (mid h z)‖ ^ 2 / dd) ^ 4)) := by
  have d2 : (2 : ℝ) ≤ dd := by exact_mod_cast hD
  have d0 : (0 : ℝ) < dd := by linarith
  have q0 : 0 < √dd := sqrt_pos.mpr d0
  have qi : 0 < (√dd)⁻¹ := inv_pos.mpr q0
  have M0 := H.M0
  obtain ⟨l1, l2, l3, l4⟩ := lam_facts M0 g0
  have scal : ∀ {a : E} {C : ℝ} {x v ζ : E}, ‖a‖ ≤ C * h ^ 2 * (‖x‖ + ‖v‖ + ‖ζ‖) → C ≤ lam M γ →
      ‖(√dd)⁻¹ • a‖ ≤ lam M γ * h ^ 2 * (‖(√dd)⁻¹ • x‖ + ‖(√dd)⁻¹ • v‖ + √(‖ζ‖ ^ 2 / dd)) := fun {a C x v ζ} ha hC => by
    have e : √(‖ζ‖ ^ 2 / dd) = (√dd)⁻¹ * ‖ζ‖ := by rw [sqrt_div (sq_nonneg _), sqrt_sq (norm_nonneg _)]; ring
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos qi, e]
    calc _ ≤ (√dd)⁻¹ * (lam M γ * h ^ 2 * (‖x‖ + ‖v‖ + ‖ζ‖)) := by
          have := ha.trans (by gcongr : C * h ^ 2 * (‖x‖ + ‖v‖ + ‖ζ‖) ≤ lam M γ * h ^ 2 * (‖x‖ + ‖v‖ + ‖ζ‖))
          gcongr
      _ = _ := by ring
  have O := one_step (γ := γ) (h := h) (Λ := lam M γ) (M := M) hD g0 l3 l1 l2 h0 h1 ((√dd)⁻¹ • z.1) ((√dd)⁻¹ • w.1) ((√dd)⁻¹ • w.2)
    ((√dd)⁻¹ • s (mid h z)) ((√dd)⁻¹ • s w.1) z.2 (fun ζ => (√dd)⁻¹ • (ray s h √(2 * γ / h) z ζ).1)
    (fun ζ => ((ray s h √(2 * γ / h) z ζ).2 : E)) (fun ζ => (√dd)⁻¹ • (ref s γ h w ζ).1) (fun ζ => (√dd)⁻¹ • (ref s γ h w ζ).2)
    ?_ ?_ ?_ ?_ ?_
  · simp only [gap_eq d0]
    refine O.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have e1 : ⟪(√dd)⁻¹ • w.2, (√dd)⁻¹ • s w.1⟫ = ⟪w.2, s w.1⟫ / dd := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, inv_pow, sq_sqrt d0.le]; ring
    have e2 : ‖(√dd)⁻¹ • s (mid h z)‖ ^ 8 = (‖s (mid h z)‖ ^ 2 / dd) ^ 4 := by rw [← norm_unit d0]; ring
    rw [e1, e2, norm_unit d0 w.2, norm_unit d0 (s w.1), refCost]; ring
  · -- the scores
    rw [← smul_sub, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos qi]
    have n : ‖mid h z - w.1‖ ≤ ‖z.1 - w.1‖ + h * √dd / 2 := by
      have e : mid h z - w.1 = (z.1 - w.1) + (h * √dd / 2) • (z.2 : E) := by rw [mid]; abel
      rw [e]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_dir, Real.norm_eq_abs, abs_of_pos (by positivity), mul_one]
    calc _ ≤ (√dd)⁻¹ * (lam M γ * (‖z.1 - w.1‖ + h * √dd / 2)) := by
          have := (H.lip (mid h z) w.1).trans (mul_le_mul l2 n (norm_nonneg _) (by linarith))
          gcongr
      _ = _ := by field_simp
  · intro ζ
    rw [ray_eq, rapid hD h0 g0]
  · intro ζ
    rw [ray_eq, mid]
    have e : (√dd)⁻¹ * (h * √dd / 2) = h / 2 := by field_simp
    simp only [smul_add, smul_smul, e]
    abel
  · intro ζ
    have r := (ref_step H g0 h0.le h1 w ζ).1
    have e : (√dd)⁻¹ • (ref s γ h w ζ).2 - ((√dd)⁻¹ • w.2 + h • (√dd)⁻¹ • s w.1 - (γ * h) • (√dd)⁻¹ • w.2 + alp dd γ h • ζ) =
        (√dd)⁻¹ • ((ref s γ h w ζ).2 - (w.2 + h • s w.1 - (γ * h) • w.2 + √(1 - exp (-(2 * γ * h))) • ζ)) := by
      rw [alp, div_eq_mul_inv]; module
    rw [e]
    exact scal r l4
  · intro ζ
    have r := (ref_step H g0 h0.le h1 w ζ).2
    have e : (√dd)⁻¹ • (ref s γ h w ζ).1 - ((√dd)⁻¹ • w.1 + (h / 2) • ((√dd)⁻¹ • w.2 + (√dd)⁻¹ • (ref s γ h w ζ).2)) =
        (√dd)⁻¹ • ((ref s γ h w ζ).1 - (w.1 + (h / 2) • (w.2 + (ref s γ h w ζ).2))) := by module
    rw [e]
    exact scal r l4

end step

end RTS.GelRay
