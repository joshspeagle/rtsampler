import RTS.Bias.Shadow.ShadowStatements

/-!
# The leading energy error of one step (paper: proof of `thm:shadow`, the function `F₃`)

For DKD, `𝔡[ρ₀] = h³ F₃ + O(h⁴)` on compact sets with
`F₃ = (c²/6)(u·s)|P_u s|² + (c/4) uᵀH P_u s + (1/24) ∇³L[u, u, u]`.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open RTS.ShadowTaylor RTS.ShadowWord RTS.ShadowDensity RTS.ShadowSmooth RTS.ShadowMain RTS.Sampler RTS.FlowSteps
open RTS.KdkGeneral RTS.ShadowThm

namespace RTS.ShadowThird

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L : E → ℝ}

/-- `∇³L[u, u, u]`, the third derivative of `t ↦ L(x + t u)` at `0`. -/
noncomputable def D3 (L : E → ℝ) (x u : E) : ℝ := iteratedDeriv 3 (fun t : ℝ => L (x + t • u)) 0

/-- The function `F₃` of the paper. -/
noncomputable def F3 (L : E → ℝ) (z : Phase E) : ℝ :=
  (cod E : ℝ)⁻¹ ^ 2 / 6 * ⟪(z.2 : E), scr L z.1⟫ * perp (z.2 : E) (scr L z.1) +
    (cod E : ℝ)⁻¹ / 4 * ⟪(z.2 : E), Hess L z.1 (scr L z.1 - ⟪(z.2 : E), scr L z.1⟫ • (z.2 : E))⟫ +
    1 / 24 * D3 L z.1 z.2

theorem D3_eq (hL : ContDiff ℝ 6 L) (x u : E) : D3 L x u = -q11 (scr L) x u := by
  have h := tgt hL
  have e1 : deriv (fun t : ℝ => L (x + t • u)) = fun t => -q0 (scr L) (x + t • u) u := funext fun t => by
    have := d_GA h x u t
    simpa using (this.add_const (L x)).deriv
  have e2 : deriv (fun t : ℝ => -q0 (scr L) (x + t • u) u) = fun t => -q1 (scr L) (x + t • u) u :=
    funext fun t => ((A_q0 h.cd x u t).fun_neg).deriv
  have e3 : deriv (fun t : ℝ => -q1 (scr L) (x + t • u) u) = fun t => -q11 (scr L) (x + t • u) u :=
    funext fun t => ((A_q1 h.cd x u t).fun_neg).deriv
  rw [D3, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, e1, e2, e3]
  simp

/-- The energy error of one step, `𝔡[ρ₀]`. -/
theorem defect_rho0 (F : E → E) (l : List Sub) (z : Phase E) :
    defect (fun z : Phase E => exp (-L z.1)) F l z = L (st F l z).1 - L z.1 + cod E * lt F l z := by
  rw [defect, jac, ← exp_add, ← exp_sub, log_exp]; ring

/-- `F₃` is the third-order coefficient of the word DKD. -/
theorem F3_eq (hL : ContDiff ℝ 6 L) (z : Phase E) : alpha (DKD 1) * q11 (scr L) z.1 z.2 +
    (alpha (DKD 1) - beta (DKD 1)) * q12 (scr L) z.1 z.2 - beta (DKD 1) * q22 (scr L) z.1 z.2 = F3 L z := by
  have hs := (tgt hL).symm z.1
  have e : Hess L z.1 = -(fderiv ℝ (scr L) z.1) := (congrFun hess_eq z.1).symm
  have e1 : ∀ v : E, (-(fderiv ℝ (scr L) z.1)) v = -(fderiv ℝ (scr L) z.1 v) := fun _ => rfl
  rw [const_DKD.1, const_DKD.2, F3, D3_eq hL, perp_eq, e, e1, q12, q22, map_sub, map_smul, inner_neg_right,
    inner_sub_right, inner_smul_right, ← hs (z.2 : E) (scr L z.1), real_inner_comm (scr L z.1) (z.2 : E),
    real_inner_comm (fderiv ℝ (scr L) z.1 (z.2 : E)) (z.2 : E)]
  ring

/-- `𝔡[ρ₀] = h³ F₃ + O(h⁴)` for DKD, uniformly on compact sets. -/
theorem energy_DKD_third (hL : ContDiff ℝ 6 L) (hD : 2 ≤ Module.finrank ℝ E) {U : Set (Phase E)} (hU : IsCompact U) :
    ∃ C, 0 ≤ C ∧ ∀ h, |h| ≤ 1 → ∀ z ∈ U,
      |defect (fun z : Phase E => exp (-L z.1)) (fld (scr L)) (DKD h) z - h ^ 3 * F3 L z| ≤ C * |h| ^ 4 := by
  have hs : ContDiff ℝ 4 (scr L) := contDiff_score hL (by norm_num)
  obtain ⟨C, hC, hb⟩ := energy_bound (pr (tgt hL) (cod_ne hD)) (l := DKD 1) (by rw [path_DKD]) (by rw [path_DKD])
    (by rw [path_DKD]) (exp_eng (tgt hL) (cod_ne hD) (n := 4) (hL.of_le (by norm_num)) hs (DKD 1) hU)
  refine ⟨C, hC, fun h hh z hz => ?_⟩
  have := hb z hz h hh
  rw [(run_eq (tgt hL) (cod_ne hD) h (DKD 1) z).2, ← DKD_scale] at this
  rw [defect_rho0, ← F3_eq hL z, mul_comm (h ^ 3)]
  exact this

/-- `F₃ = -φ̇`: along the flow, `(𝒜 + ℬ) φ = -F₃` for `φ = φ^DKD`, with `𝒜 φ`, `ℬ φ` the derivatives of `φ` along a
drift and a kick from `z`. -/
theorem F3_transport (hL : ContDiff ℝ 6 L) (hD : 2 ≤ Module.finrank ℝ E) (z : Phase E) :
    ∃ a b : ℝ, a + b = -F3 L z ∧
      HasDerivAt (fun t : ℝ => phiD (Hess L) (scr L) (cod E : ℝ)⁻¹ (z.1 + t • (z.2 : E)) z.2) a 0 ∧
      HasDerivAt (fun t : ℝ => phiD (Hess L) (scr L) (cod E : ℝ)⁻¹ z.1 (KK (t • fld (scr L) z.1) z.2)) b 0 := by
  have h := tgt hL
  have e : ∀ y : Phase E, phiD (Hess L) (scr L) (cod E : ℝ)⁻¹ y.1 y.2 =
      1 / 24 * q1 (scr L) y.1 y.2 + 1 / 12 * q2 (scr L) y.1 y.2 := fun y => by
    have := congrFun (phi_eq h (cod_ne hD) (-(1 / 24)) (1 / 12)) y
    rw [hess_eq, phiD_eq] at this
    rw [← this]
    change _ = 1 / 24 * q1 (scr L) y.1 y.2 + 1 / 12 * q2 (scr L) y.1 y.2
    change -(-(1 / 24)) * q1 (scr L) y.1 y.2 + 1 / 12 * q2 (scr L) y.1 y.2 = _
    ring
  have a1 := ((A_q1 h.cd z.1 z.2 0).const_mul (1 / 24)).fun_add ((A_q2 h.cd z.1 z.2 0).const_mul (1 / 12))
  have b1 := ((B_q1 h.symm z.1 z.2 0).const_mul (1 / 24)).fun_add ((B_q2 (s := scr L) z.1 z.2 0).const_mul (1 / 12))
  refine ⟨_, _, ?_, a1.congr_of_eventuallyEq (.of_forall fun t => e (z.1 + t • (z.2 : E), z.2)),
    b1.congr_of_eventuallyEq (.of_forall fun t => e (z.1, KK (t • fld (scr L) z.1) z.2))⟩
  rw [← F3_eq hL z, const_DKD.1, const_DKD.2]
  simp only [zero_smul, add_zero, KK_zero]
  ring

end RTS.ShadowThird
