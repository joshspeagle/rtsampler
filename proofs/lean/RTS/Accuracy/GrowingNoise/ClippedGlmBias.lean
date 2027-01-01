import RTS.Accuracy.GrowingNoise.LinearGrowthForces

/-!
# The bias of the algorithm for generalized linear models (paper: `thm:minibatch`)

`glm_large`: no clip, for large batches.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.GrowGlmBias

open CutSharp GrowClip GrowData GrowMain GrowGlm GrowForce StepExpansion ChainBounds MinibatchTheorem MinibatchInstances
    GrowExpand
open BatchVar (pr)

universe u v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type v} [Fintype ι]
variable {a : ι → E} {ψ : ι → ℝ → ℝ} {w c : ι → ℝ} {M : ι → ℕ → ℝ} {Up : E → ℝ} {sp : E → E} {Sp : ℕ → ℝ} {α ζ ℓ : ℝ}

/-- The potential of the target. -/
noncomputable def pot (a : ι → E) (ψ : ι → ℝ → ℝ) (Up : E → ℝ) (y : E) : ℝ := Up y + ∑ i, ψ i ⟪a i, y⟫

/-- The score computed from the data point `i`. -/
noncomputable def sco (a : ι → E) (ψ : ι → ℝ → ℝ) (w : ι → ℝ) (sp : E → E) (i : ι) (y : E) : E := sp y - dat a ψ w i y

section glm

variable (G : Glm a ψ w c M Up sp Sp α ζ)
include G

/-! ### The smooth problem -/

theorem pot_smooth : ContDiff ℝ ∞ (pot a ψ Up) :=
  G.sU.add (ContDiff.sum fun i _ => (G.sψ i).comp (innerSL ℝ (a i)).contDiff)

theorem pot_grad (x v : E) : fderiv ℝ (pot a ψ Up) x v = -⟪tar a ψ sp x, v⟫ := by
  have d : ∀ i, HasFDerivAt (fun y => ψ i ⟪a i, y⟫) (deriv (ψ i) ⟪a i, x⟫ • innerSL ℝ (a i)) x := fun i => by
    have h1 : HasDerivAt (ψ i) (deriv (ψ i) ⟪a i, x⟫) ⟪a i, x⟫ :=
        ((G.sψ i).differentiable (by simp)).differentiableAt.hasDerivAt
    exact h1.comp_hasFDerivAt x (innerSL ℝ (a i)).hasFDerivAt
  have h : HasFDerivAt (pot a ψ Up) (fderiv ℝ Up x + ∑ i, deriv (ψ i) ⟪a i, x⟫ • innerSL ℝ (a i)) x :=
    ((G.sU.differentiable (by simp)).differentiableAt.hasFDerivAt).add (HasFDerivAt.fun_sum fun i _ => d i)
  rw [h.fderiv, tar, inner_sub_left, sum_inner, _root_.add_apply, G.gU, sum_apply]
  simp only [real_inner_smul_left, _root_.smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

theorem tar_force [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ∃ S, Force (tar a ψ sp) S :=
    ⟨_, GrowMain.force_sub G.fp (force_sum fun i => force_ridge (G.dψ i) (a i))⟩

theorem sco_force [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (i : ι) : ∃ S, Force (sco a ψ w sp i) S := by
  have h := force_smul (force_ridge (G.dψ i) (a i)) (1 / w i)
  have e : (fun x => (1 / w i) • deriv (ψ i) ⟪a i, x⟫ • a i) = dat a ψ w i := by funext x; rw [smul_smul]; rfl
  rw [e] at h
  exact ⟨_, GrowMain.force_sub G.fp h⟩

theorem sco_mean (y : E) : ∑ i, w i • sco a ψ w sp i y = tar a ψ sp y := by
  simp only [sco, smul_sub, sum_sub_distrib]
  rw [← sum_smul, G.w1, one_smul, tar]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have := (G.w0 i).ne'
  rw [dat, smul_smul]; congr 1; field_simp

theorem tar_inw (y : E) : ⟪y, tar a ψ sp y⟫ ≤ -(α / 2) * ‖y‖ ^ 2 + (ζ + (∑ i, c i * ‖a i‖) ^ 2 / (2 * α)) := by
  -- a clip that does not act at `y`
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ i, 1 / w i * |deriv (ψ i) ⟪a i, y⟫| * ‖a i‖ := ⟨_, rfl⟩
  have p : ∀ i, 0 ≤ 1 / w i * |deriv (ψ i) ⟪a i, y⟫| * ‖a i‖ := fun i => by have := G.w0 i; positivity
  have L0 : 0 ≤ L := by rw [hL]; exact sum_nonneg fun i _ => p i
  have e : tar a ψ sp y = sl a ψ w sp L y := by
    rw [tar, sl, ← G.mean_clv L0]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have w0 := G.w0 i
    rw [clv_eq, dat, smul_smul]
    · congr 1; field_simp
    · rw [dat, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), hL]
      exact single_le_sum (f := fun i => 1 / w i * |deriv (ψ i) ⟪a i, y⟫| * ‖a i‖) (fun i _ => p i) (mem_univ i)
  rw [e]; exact G.sl_inw L0 y

end glm

section final

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type u} [Fintype J] [DecidableEq J] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
  {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] {κ γ : ℝ}

omit [DecidableEq J] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] [Fintype J] [MeasurableSpace E]
    [BorelSpace E]
  [FiniteDimensional ℝ E] [IsProbabilityMeasure ν] in
/-- **The bias of the algorithm for a generalized linear model without a clip**, for large batches. -/
theorem glm_large [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (G : Glm a ψ w c M Up sp Sp α ζ) (κ0 : 0 < κ)
    (κ1 : κ + κ ^ 2 / 16 < 2) (hγ : 0 < γ) :
    ∃ J₀ : ℕ, ∀ {J : Type u} [Fintype J] [DecidableEq J] [MeasurableSpace (J → ι)]
        [MeasurableSingletonClass ((J → ι) × (J → ι))]
      (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν], J₀ ≤ Fintype.card J → 2 ≤ Fintype.card J →
          (∀ b, ν.real {b} = pp (pr w) b) →
      GrowTheorem.Bias (fun h => trans h γ κ (sco a ψ w sp) ν) (volume.tilted fun x => -pot a ψ Up x) (tar a ψ sp)
        (nB fun i y => sco a ψ w sp i y - tar a ψ sp y) (SB fun i y => sco a ψ w sp i y - tar a ψ sp y) ν γ := by
  obtain ⟨S₀, F₀⟩ := tar_force G
  choose S₁ F₁ using sco_force G
  exact large κ0 κ1 hγ (fun i => (G.w0 i).le) G.w1 (pot_smooth G) (pot_grad G) F₀ (half_pos G.α0) (tar_inw G) F₁ (sco_mean G)

end final

end RTS.GrowGlmBias
