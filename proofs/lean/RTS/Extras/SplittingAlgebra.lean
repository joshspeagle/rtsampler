import Mathlib

/-!
# The splitting lemma (paper: `lem:splitting`, `prop:palindromic`)

`L` is the Lie algebra of vector fields, `M` the functions, `⁅X, f⁆` the derivative of `f` along
`X`, and `dv` the weighted divergence. The only property of the divergence that the proof uses is
the cocycle identity `div [X, Y] = X div Y - Y div X`.
-/

namespace RTS

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [AddCommGroup M] [Module ℝ M]
  [LieRingModule L M] [LieModule ℝ L M]

omit [LieModule ℝ L M] in
/-- `eq:div-double`, first identity. -/
theorem div_XXY (dv : L →ₗ[ℝ] M) (hdv : ∀ X Y, dv ⁅X, Y⁆ = ⁅X, dv Y⁆ - ⁅Y, dv X⁆)
    {X Y : L} {q : M} (hX : dv X = q) (hY : dv Y = -q) :
    dv ⁅X, ⁅X, Y⁆⁆ = -⁅X, ⁅X, q⁆⁆ - (2:ℝ) • ⁅X, ⁅Y, q⁆⁆ + ⁅Y, ⁅X, q⁆⁆ := by
  rw [hdv, hdv, hX, hY, lie_lie]
  simp only [lie_sub, lie_neg]
  module

omit [LieModule ℝ L M] in
/-- `eq:div-double`, second identity. -/
theorem div_YYX (dv : L →ₗ[ℝ] M) (hdv : ∀ X Y, dv ⁅X, Y⁆ = ⁅X, dv Y⁆ - ⁅Y, dv X⁆)
    {X Y : L} {q : M} (hX : dv X = q) (hY : dv Y = -q) :
    dv ⁅Y, ⁅Y, X⁆⁆ = ⁅Y, ⁅Y, q⁆⁆ + (2:ℝ) • ⁅Y, ⁅X, q⁆⁆ - ⁅X, ⁅Y, q⁆⁆ := by
  rw [hdv, hdv, hX, hY, lie_lie]
  simp only [lie_sub, lie_neg]
  module

/-- `lem:splitting`, DKD: divergence of the `h²` term of the modified field. -/
theorem splitting_DKD (dv : L →ₗ[ℝ] M) (hdv : ∀ X Y, dv ⁅X, Y⁆ = ⁅X, dv Y⁆ - ⁅Y, dv X⁆)
    {X Y : L} {q : M} (hX : dv X = q) (hY : dv Y = -q) :
    dv (-(1/24 : ℝ) • ⁅X, ⁅X, Y⁆⁆ + (1/12 : ℝ) • ⁅Y, ⁅Y, X⁆⁆) =
      ⁅X + Y, (1/24 : ℝ) • ⁅X, q⁆ + (1/12 : ℝ) • ⁅Y, q⁆⁆ - (1/12 : ℝ) • ⁅⁅X, Y⁆, q⁆ := by
  rw [map_add, map_smul, map_smul, div_XXY dv hdv hX hY, div_YYX dv hdv hX hY]
  simp only [add_lie, lie_add, lie_smul, lie_lie]
  module

/-- `prop:palindromic`: for every pair of splitting constants, when `[X, Y] q = 0` the divergence
is the flow derivative of `-α X q + β Y q`, so the shadow modifier exists in closed form. -/
theorem splitting_general (dv : L →ₗ[ℝ] M) (hdv : ∀ X Y, dv ⁅X, Y⁆ = ⁅X, dv Y⁆ - ⁅Y, dv X⁆)
    {X Y : L} {q : M} (hX : dv X = q) (hY : dv Y = -q) (hXY : ⁅⁅X, Y⁆, q⁆ = 0) (α β : ℝ) :
    dv (α • ⁅X, ⁅X, Y⁆⁆ + β • ⁅Y, ⁅Y, X⁆⁆) = ⁅X + Y, -α • ⁅X, q⁆ + β • ⁅Y, q⁆⁆ := by
  have hc : ⁅X, ⁅Y, q⁆⁆ = ⁅Y, ⁅X, q⁆⁆ := by
    rw [lie_lie] at hXY; exact sub_eq_zero.mp hXY
  rw [map_add, map_smul, map_smul, div_XXY dv hdv hX hY, div_YYX dv hdv hX hY]
  simp only [add_lie, lie_add, lie_smul, hc]
  module

end RTS
