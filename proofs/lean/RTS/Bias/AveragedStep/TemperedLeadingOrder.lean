import RTS.Bias.AveragedStep.NoiseSource

/-!
# The averaged density after a word is linear in the start density (paper: `res:schemes`, `thm:averaged`(iii))

* `bd_trf`: a sub-move maps a function that is bounded over bounded sets of positions to another one.
* `dens_lin`: the density after a word from `ρ₁ + k ρ₂` is the one from `ρ₁` plus `k` times the one from `ρ₂`.
-/

open Real MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgTemper

open Sampler AvgKick AvgTaylor AvgGauss AvgExpand AvgRay AvgMean AvgKickMean AvgNoise AvgStep AvgWord AvgSource
open ShadowThm FlowSteps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L : E → ℝ}

local notation "nn" => (cod E : ℝ)

/-! ### Signed densities -/

variable [MeasurableSpace E] [BorelSpace E]

/-- Measurable functions that are bounded over bounded sets of positions. -/
structure Bd (ρ : Phase E → ℝ) : Prop where
  meas : Measurable ρ
  bdd : ∀ R : ℝ, ∃ B : ℝ, ∀ z : Phase E, ‖z.1‖ ≤ R → |ρ z| ≤ B

theorem bd_trf (c σ : ℝ) {s : E → E} (hs : Continuous s) (m : Sub × ℝ) {ρ : Phase E → ℝ} (h : Bd ρ) :
    Bd (trf c σ s m ρ) := by
  refine ⟨measurable_trf c σ hs.measurable m h.meas, ?_⟩
  obtain ⟨⟨a⟩ | ⟨a⟩, r⟩ := m
  · intro R
    obtain ⟨B, hB⟩ := h.bdd (R + |a|)
    refine ⟨B, fun z hz => ?_⟩
    rw [trf_drift]
    refine hB _ ((norm_sub_le _ _).trans ?_)
    rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs]
    linarith
  · intro R
    obtain ⟨B, hB⟩ := h.bdd R
    obtain ⟨S, S0, hS⟩ := bdd_field hs R
    refine ⟨B * exp (nn * (|a * c| * S)) * em E |a * c * (σ * r)|, fun z hz => ?_⟩
    rw [trf_kick]
    refine mkD_le le_rfl ?_ z.2 fun v => hB (z.1, v) hz
    rw [norm_smul, norm_neg, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hS _ hz) (abs_nonneg _)

theorem mkD_lin (t : ℝ) (W : E) (u : Dir E) {f g : Dir E → ℝ} (k : ℝ) (hf : Measurable f) (hg : Measurable g)
    {B1 B2 : ℝ} (bf : ∀ v, |f v| ≤ B1) (bg : ∀ v, |g v| ≤ B2) :
    mkD t W u (fun v => f v + k * g v) = mkD t W u f + k * mkD t W u g := by
  have i1 := integrable_mkD t W u hf bf
  have i2 := (integrable_mkD t W u hg bg).const_mul k
  rw [mkD, mkD, mkD, ← integral_const_mul, ← integral_add i1 i2]
  exact integral_congr_ae (.of_forall fun ζ => by simp only []; ring)

theorem trf_lin (c σ : ℝ) (s : E → E) (m : Sub × ℝ) {ρ₁ ρ₂ : Phase E → ℝ} (h1 : Bd ρ₁) (h2 : Bd ρ₂) (k : ℝ) :
    trf c σ s m (fun z => ρ₁ z + k * ρ₂ z) = fun z => trf c σ s m ρ₁ z + k * trf c σ s m ρ₂ z := by
  obtain ⟨⟨a⟩ | ⟨a⟩, r⟩ := m
  · rfl
  · funext z
    obtain ⟨B1, hB1⟩ := h1.bdd ‖z.1‖
    obtain ⟨B2, hB2⟩ := h2.bdd ‖z.1‖
    simp only [trf_kick]
    exact mkD_lin _ _ _ k (h1.meas.comp measurable_prodMk_left) (h2.meas.comp measurable_prodMk_left)
      (fun v => hB1 (z.1, v) le_rfl) fun v => hB2 (z.1, v) le_rfl

theorem dens_lin (c σ : ℝ) {s : E → E} (hs : Continuous s) (k : ℝ) : ∀ (l : List (Sub × ℝ)) {ρ₁ ρ₂ : Phase E → ℝ},
    Bd ρ₁ → Bd ρ₂ → dens c σ s l (fun z => ρ₁ z + k * ρ₂ z) = fun z => dens c σ s l ρ₁ z + k * dens c σ s l ρ₂ z
  | [], _, _, _, _ => rfl
  | m :: l, ρ₁, ρ₂, h1, h2 => by
    have := dens_lin c σ hs k l (bd_trf c σ hs m h1) (bd_trf c σ hs m h2)
    change dens c σ s l (trf c σ s m fun z => ρ₁ z + k * ρ₂ z) = _
    rw [trf_lin c σ s m h1 h2 k, this]
    rfl

end RTS.AvgTemper
