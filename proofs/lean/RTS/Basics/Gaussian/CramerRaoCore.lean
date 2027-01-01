import Mathlib

/-!
# Core of the sequential Cramér-Rao bound (paper: `prop:cramer-rao`)

`likelihood_ratio_bound` is the likelihood-ratio inequality.
-/

open MeasureTheory Filter Topology

namespace RTS

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `(E[T L] - E T)² ≤ Var T · (E L² - 1)` for a likelihood ratio `L` with `E L = 1`. -/
theorem likelihood_ratio_bound {T L : Ω → ℝ} (hT : MemLp T 2 P) (hL : MemLp L 2 P)
    (hL1 : ∫ ω, L ω ∂P = 1) :
    (∫ ω, T ω * L ω ∂P - ∫ ω, T ω ∂P) ^ 2 ≤
      (∫ ω, (T ω - ∫ ω, T ω ∂P) ^ 2 ∂P) * (∫ ω, L ω ^ 2 ∂P - 1) := by
  set μ := ∫ ω, T ω ∂P with hμ
  have hT' : MemLp (fun ω => T ω - μ) 2 P := hT.sub (memLp_const μ)
  have hL' : MemLp (fun ω => L ω - 1) 2 P := hL.sub (memLp_const 1)
  have iT := hT.integrable one_le_two
  have iL := hL.integrable one_le_two
  have iTL : Integrable (fun ω => T ω * L ω) P := hT.integrable_mul hL
  have iTT := hT'.integrable_sq
  have iLL := hL'.integrable_sq
  have iX : Integrable (fun ω => (T ω - μ) * (L ω - 1)) P := hT'.integrable_mul hL'
  have eX : ∫ ω, (T ω - μ) * (L ω - 1) ∂P = ∫ ω, T ω * L ω ∂P - μ := by
    have : ∀ ω, (T ω - μ) * (L ω - 1) = T ω * L ω - T ω - (μ * L ω - μ) := fun ω => by ring
    have j1 : Integrable (fun ω => T ω * L ω - T ω) P := iTL.sub iT
    have j2 : Integrable (fun ω => μ * L ω - μ) P := (iL.const_mul μ).sub (integrable_const μ)
    simp_rw [this]
    rw [integral_sub j1 j2, integral_sub iTL iT, integral_sub (iL.const_mul μ) (integrable_const μ),
      integral_const_mul, hL1]
    simp [← hμ]
  have eL : ∫ ω, (L ω - 1) ^ 2 ∂P = ∫ ω, L ω ^ 2 ∂P - 1 := by
    have : ∀ ω, (L ω - 1) ^ 2 = L ω ^ 2 - (2 * L ω - 1) := fun ω => by ring
    have j : Integrable (fun ω => 2 * L ω - 1) P := (iL.const_mul 2).sub (integrable_const 1)
    simp_rw [this]
    rw [integral_sub hL.integrable_sq j,
      integral_sub (iL.const_mul 2) (integrable_const 1), integral_const_mul, hL1]
    simp; norm_num
  rw [← eX, ← eL]
  have hquad : ∀ s : ℝ, 0 ≤ (∫ ω, (T ω - μ) ^ 2 ∂P) * (s * s) +
      (2 * ∫ ω, (T ω - μ) * (L ω - 1) ∂P) * s + ∫ ω, (L ω - 1) ^ 2 ∂P := by
    intro s
    have h0 : 0 ≤ ∫ ω, (s * (T ω - μ) + (L ω - 1)) ^ 2 ∂P :=
      integral_nonneg fun ω => sq_nonneg _
    have : ∀ ω, (s * (T ω - μ) + (L ω - 1)) ^ 2 =
        (s * s) * (T ω - μ) ^ 2 + (2 * s) * ((T ω - μ) * (L ω - 1)) + (L ω - 1) ^ 2 :=
      fun ω => by ring
    simp_rw [this] at h0
    have j : Integrable (fun ω => (s * s) * (T ω - μ) ^ 2 +
        (2 * s) * ((T ω - μ) * (L ω - 1))) P := (iTT.const_mul _).add (iX.const_mul _)
    rw [integral_add j iLL,
      integral_add (iTT.const_mul _) (iX.const_mul _), integral_const_mul,
      integral_const_mul] at h0
    linarith
  have := discrim_le_zero hquad
  unfold discrim at this
  nlinarith

end RTS
