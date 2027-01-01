import RTS.Langevin.GeneralTargets.RayTracerFollowsReference
import RTS.HighDim.ExactGradients.PolarLaws
/-!
# One coordinate of a symmetric target (paper: `thm:langevin-general`)

`GelMain.main` bounds the average over the coordinates of the squared distance. If the target and the start do not change when two
coordinates are exchanged, all coordinates have the same mean, so the bound holds for every single coordinate. The reason is that
both chains commute with every linear isometry `g` that commutes with the score (`ray_rot`, `ref_rot`).
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GelProd
open Sampler GelScore GelRay GelRef GelRun GelMain NearFlow GrowRuns
open CostSequential (draws)
open Existence (rotD rotS KK_rot)

section equi
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {M γ h σ t : ℝ} (g : E ≃ₗᵢ[ℝ] E)

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- An isometry acts on the position and on the velocity. -/
def rotV (w : E × E) : E × E := (g w.1, g w.2)

theorem ray_rot (hs : ∀ x, s (g x) = g (s x)) (z : Phase E) (ζ : E) : ray s h σ (rotS g z) (g ζ) = rotS g (ray s h σ z ζ) := by
  have m : mid h (rotS g z) = g (mid h z) := by simp [mid, rotS, rotD]
  have k : (h * √dd) • ((dd - 1)⁻¹ • (s (mid h (rotS g z)) + σ • g ζ)) = g ((h * √dd) • ((dd - 1)⁻¹ • (s (mid h z) + σ • ζ))) := by
    rw [m, hs]; simp
  have r : (rotS g z).2 = rotD g z.2 := rfl
  rw [ray_eq, ray_eq, k, m, r, KK_rot]
  simp [rotS, rotD]

variable [FiniteDimensional ℝ E]

theorem fl_rot (H : Fld s M) (hs : ∀ x, s (g x) = g (s x)) (w : E × E) : fl s t (rotV g w) = rotV g (fl s t w) := by
  have d : ∀ t, HasDerivAt (fun t => rotV g (fl s t w)) (ham s (rotV g (fl s t w))) t := fun t => by
    have L := g.toContinuousLinearEquiv.toContinuousLinearMap
    have d1 := (g.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := (fl s t w).1)).comp_hasDerivAt t (fl_pos H w t)
    have d2 := (g.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := (fl s t w).2)).comp_hasDerivAt t (fl_vel H w t)
    refine (d1.prodMk d2).congr_deriv ?_
    simp only [ham, rotV, hs]; rfl
  have := fl_unique H (y := fun t => rotV g (fl s t w)) d t
  simp only [fl_zero H] at this
  exact this.symm

theorem ref_rot (H : Fld s M) (hs : ∀ x, s (g x) = g (s x)) (w : E × E) (ζ : E) : ref s γ h (rotV g w) (g ζ) = rotV g (ref s γ h w ζ) := by
  have e : ∀ c r : ℝ, ((rotV g (fl s (h / 2) w)).1, c • (rotV g (fl s (h / 2) w)).2 + r • g ζ) =
      rotV g ((fl s (h / 2) w).1, c • (fl s (h / 2) w).2 + r • ζ) := fun c r => by simp [rotV]
  rw [ref, ref, fl_rot g H hs, e, fl_rot g H hs]

end equi

theorem run_comm {Z W : Type*} {F : Z → W → Z} {A : Z → Z} {B : W → W} (hF : ∀ z w, F (A z) (B w) = A (F z w)) (z : Z) (ω : ℕ → W) (n : ℕ) :
    run F (A z) (fun k => B (ω k)) n = A (run F z ω n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change F (run F (A z) (fun k => B (ω k)) n) (B (ω n)) = A (F (run F z ω n) (ω n))
    rw [ih, hF]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {s : E → E} {U : E → ℝ} {M γ h : ℝ}

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- The squared distance of the two chains in the direction `e`. -/
noncomputable def coo (e : E) (z : Phase E) (w : E × E) : ℝ := ⟪z.1 - w.1, e⟫ ^ 2 + ⟪√dd • (z.2 : E) - w.2, e⟫ ^ 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem coo_rot (g : E ≃ₗᵢ[ℝ] E) (e : E) (z : Phase E) (w : E × E) : coo (g e) (rotS g z) (rotV g w) = coo e z w := by
  have h1 : (rotS g z).1 - (rotV g w).1 = g (z.1 - w.1) := by simp [rotS, rotV]
  have h2 : √dd • ((rotS g z).2 : E) - (rotV g w).2 = g (√dd • (z.2 : E) - w.2) := by simp [rotS, rotV, rotD]
  rw [coo, coo, h1, h2, g.inner_map_map, g.inner_map_map]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The squared distances in the directions of an orthonormal basis add up to `D` times `gap`. -/
theorem coo_sum (D0 : 0 < dd) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (z : Phase E) (w : E × E) :
    ∑ j, ENNReal.ofReal (coo (b j) z w) = ENNReal.ofReal dd * ENNReal.ofReal (gap z w) := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by unfold coo; positivity, ← ENNReal.ofReal_mul D0.le]
  congr 1
  simp only [coo, Finset.sum_add_distrib]
  rw [b.sum_sq_inner_left, b.sum_sq_inner_left, gap]; field_simp

end RTS.GelProd
