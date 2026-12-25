import RTS.Bias.BiasRemarks.UnrefreshedStayInPlane
import RTS.Directional.StepRule.BatchCovarianceSpread
import RTS.Directional.DirectionalLimit.KickShear

/-!
# Steps, projections and control variates (paper: Sections 7.4, 8.3 and 9.5, running text)

`step_length`: a DKD step of the ray tracer moves the position by at most `h`, for every score and every noise.
`isotropic_shift`: adding a multiple of `u` to a kick vector does not change its tangent part.
`cv_unbiased`: the score estimate with control variates at the mode is unbiased.
`cv_trapped`: if every score difference is a multiple of `x`, an unrefreshed trajectory with control variates stays in the
plane of `x₀` and `u₀`, for all batches. `location` checks this for `L_j(x) = λ_j |x - z_j|²/2`.
`rank_one_leaves`: for a score of rank one the estimate leaves the span of `x` and `u`.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace RTS.TextDirPlane

open RTS.Sampler RTS.TextCleanPlane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A DKD step moves the position by at most `h`. The kick keeps the unit speed whatever the score is. -/
theorem step_length {B : Type*} (g : B → E → E) {h : ℝ} (h0 : 0 ≤ h) (b : B) (z : Phase E) :
    ‖(run g ((DKD h).map fun m => (m, b)) z).1 - z.1‖ ≤ h := by
  have e : (run g ((DKD h).map fun m => (m, b)) z).1 - z.1 =
      (h / 2) • (z.2 : E) + (h / 2) • ((KK (h • g b (z.1 + (h / 2) • (z.2 : E))) z.2 : Dir E) : E) := by
    simp only [DKD, List.map_cons, List.map_nil, run, act]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_dir, norm_dir, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

/-- The tangent part of a kick vector does not see a multiple of `u`. For isotropic noise the vector `eq:directional` is
such a multiple. -/
theorem isotropic_shift (u : Dir E) (w : E) (r : ℝ) : AnisoKick.proj (u : E) (w + r • (u : E)) = AnisoKick.proj (u : E) w := by
  have h : ⟪(u : E), (u : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir, one_pow]
  simp only [AnisoKick.proj, inner_add_right, inner_smul_right, h]
  module

section control

variable {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J] [Nonempty J]

/-- The score estimate with control variates at the origin, for the per-datum gradients `G j = ∇L_j` and the batch `β`. -/
noncomputable def cv (G : ι → E → E) (β : J → ι) (x : E) : E :=
  -(∑ j, G j 0) - ((Fintype.card ι : ℝ) / Fintype.card J) • ∑ b, (G (β b) x - G (β b) 0)

/-- Averaged over the batches, the estimate is the score `-∑ ∇L_j(x)`. -/
theorem cv_unbiased [DecidableEq J] (G : ι → E → E) (x e : E) :
    BatchVar.Ex (J := J) (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) (fun β => ⟪cv G β x, e⟫) = ⟪-(∑ j, G j x), e⟫ := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hB : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have w1 : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by simp [hN]
  have e1 : ∀ β : J → ι, ⟪cv G β x, e⟫ = ⟪-(∑ j, G j 0), e⟫ -
      ((Fintype.card ι : ℝ) / Fintype.card J) * ∑ b, ⟪G (β b) x - G (β b) 0, e⟫ := fun β => by
    rw [cv, inner_sub_left, real_inner_smul_left, sum_inner]
  simp only [e1]
  rw [BatchVar.Ex_sub, BatchVar.Ex_const w1, BatchVar.Ex_mul, BatchVar.Ex_sum]
  simp only [BatchVar.Ex_single w1 _ fun i => ⟪G i x - G i 0, e⟫]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← sum_inner, Finset.sum_sub_distrib]
  simp only [inner_neg_left, inner_sub_left]
  field_simp; ring

/-- If the scores sum to zero at the mode and every difference `∇L_j(x) - ∇L_j(0)` is a multiple of `x`, the estimate with
control variates points along `x` for every batch. -/
theorem cv_radial {G : ι → E → E} (hm : ∑ j, G j 0 = 0) (hr : ∀ j x, ∃ r : ℝ, G j x - G j 0 = r • x) :
    Radial fun (β : J → ι) x => cv G β x := by
  intro β x
  choose r h using hr
  refine ⟨-((Fintype.card ι : ℝ) / Fintype.card J) * ∑ b, r (β b) x, ?_⟩
  simp only [cv, hm, h]
  rw [← Finset.sum_smul, smul_smul]; module

/-- Such trajectories never leave the plane of `x₀` and `u₀` without a refresh. -/
theorem cv_trapped {G : ι → E → E} (hm : ∑ j, G j 0 = 0) (hr : ∀ j x, ∃ r : ℝ, G j x - G j 0 = r • x)
    (l : List (Sub × (J → ι))) (z : Phase E) :
    (run (fun (β : J → ι) x => cv G β x) l z).1 ∈ Submodule.span ℝ {z.1, (z.2 : E)} ∧
      ((run (fun (β : J → ι) x => cv G β x) l z).2 : E) ∈ Submodule.span ℝ {z.1, (z.2 : E)} :=
  run_mem_span (cv_radial hm hr) l z

omit [Fintype ι] [Nonempty ι] in
/-- The potentials `L_j(x) = λ_j |x - z_j|²/2` have score differences along `x`. -/
theorem location (lam : ι → ℝ) (z : ι → E) (j : ι) (x : E) :
    ∃ r : ℝ, lam j • (x - z j) - lam j • ((0 : E) - z j) = r • x := ⟨lam j, by module⟩

end control

/-- One datum with `L(x) = (a · x)²/2`, `a = (1, 0, 1)`: at `x = e₀` and `u = e₁` the estimate is `-a`, which is not in the
span of `x` and `u`. -/
theorem rank_one_leaves : ∃ (a x : EuclideanSpace ℝ (Fin 3)) (u : Dir (EuclideanSpace ℝ (Fin 3))),
    cv (J := Fin 1) (fun (_ : Fin 1) (y : EuclideanSpace ℝ (Fin 3)) => ⟪a, y⟫ • a) (fun _ => 0) x ∉
      Submodule.span ℝ {x, (u : EuclideanSpace ℝ (Fin 3))} := by
  refine ⟨!₂[1, 0, 1], EuclideanSpace.single 0 1, ⟨EuclideanSpace.single 1 1, by simp⟩, ?_⟩
  intro h
  rw [Submodule.mem_span_pair] at h
  obtain ⟨p, q, h⟩ := h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp [cv, EuclideanSpace.inner_single_right] at h2

end RTS.TextDirPlane
