import RTS.Bias.AveragedStep.AveragedStepOnFunctions
import RTS.Bias.AveragedStep.TemperedOneStep

/-!
# The spherical Laplacian of linear and quadratic functions (paper: `thm:onestep`, `prop:friction`)

`lapS f (x, u)` is the sum of the second derivatives of `f` along the kicks in the directions of an orthonormal basis, and
`AvgFriction.lapS_eq` identifies it with `∑ᵢ Vᵢ (Vᵢ f)`.

* `lapS_lin`: `Δ_S (a·u) = -(D-1) a·u`.
* `lapS_quad`: `Δ_S (uᵀMu) = 2 tr M - 2 D uᵀMu` for symmetric `M`.
* `lapS_Ph`: `dPh` is the spherical Laplacian of the modifier `φ` of the DKD step.
* `g4_sub`, `e4_lap`: `g₄ - ½ c² Δ_S φ = e₄ = -(c²/24) Δ_S (uᵀHu)`.
-/

open Real MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RTS.AvgLapQ

open Sampler AvgKick AvgExpand AvgRay AvgMean AvgLap AvgFriction AvgFourth AvgG4 AvgShadowNoise AvgOneStep ShadowThm FlowSteps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L : E → ℝ}

local notation "nn" => (cod E : ℝ)

/-- `lapS` depends only on the values on the unit sphere over the same position. -/
theorem lapS_congr {f g : E × E → ℝ} {z : Phase E} (h : ∀ v : Dir E, f (z.1, (v : E)) = g (z.1, (v : E))) :
    lapS f z = lapS g z := by
  have : (fun w => f (z.1, (KK w z.2 : E))) = fun w => g (z.1, (KK w z.2 : E)) := funext fun w => h _
  rw [lapS, lapS, this]

theorem sum_sq (u : Dir E) : ∑ i, ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ ^ 2 = 1 := by
  have h := (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right (u : E)
  rw [norm_dir, one_pow] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm, Real.norm_eq_abs, sq_abs]

theorem sum_lin (u : E) (f : E →L[ℝ] ℝ) : ∑ i, ⟪u, stdOrthonormalBasis ℝ E i⟫ * f (stdOrthonormalBasis ℝ E i) = f u := by
  conv_rhs => rw [← (stdOrthonormalBasis ℝ E).sum_repr' u]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, real_inner_comm]

/-- `∑ᵢ |P_u eᵢ|² = D - 1`. -/
theorem sum_pp [Nontrivial E] (u : Dir E) : ∑ i, pp (stdOrthonormalBasis ℝ E i) (u : E) = nn := by
  simp only [pp, OrthonormalBasis.norm_eq_one, Finset.sum_sub_distrib, sum_sq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, AvgKickMean.dim_eq]
  ring

/-- `Δ_S (a·u) = -(D-1) a·u`. -/
theorem lapS_lin [Nontrivial E] (a : E) (z : Phase E) : lapS (fun p => ⟪a, p.2⟫) z = -(nn * ⟪a, (z.2 : E)⟫) := by
  have h : lapS (fun p => ⟪a, p.2⟫) z = ∑ i, (-(pp (stdOrthonormalBasis ℝ E i) (z.2 : E) * ⟪a, (z.2 : E)⟫) -
      ⟪(z.2 : E), stdOrthonormalBasis ℝ E i⟫ * innerSL ℝ a (stdOrthonormalBasis ℝ E i) +
        ⟪(z.2 : E), stdOrthonormalBasis ℝ E i⟫ ^ 2 * ⟪a, (z.2 : E)⟫) := by
    refine lap_of (f1 := fun i t => ⟪a, stdOrthonormalBasis ℝ E i⟫ -
      sr (stdOrthonormalBasis ℝ E i) z.2 t * gr (stdOrthonormalBasis ℝ E i) z.2 a t) (fun i t => ?_) fun i => ?_
    · simp only [zero_add]
      exact d_gr (stdOrthonormalBasis ℝ E i) z.2 a t
    · refine (((d_sr (stdOrthonormalBasis ℝ E i) z.2 0).fun_mul (d_gr (stdOrthonormalBasis ℝ E i) z.2 a 0)).const_sub
        ⟪a, stdOrthonormalBasis ℝ E i⟫).congr_deriv ?_
      rw [sr0, pr0, gr_zero, innerSL_apply_apply]
      ring
  rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_lin, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    sum_pp, sum_sq, innerSL_apply_apply]
  ring

/-- **`Δ_S (uᵀMu) = 2 tr M - 2 D uᵀMu`** for a symmetric form `M`. -/
theorem lapS_quad [Nontrivial E] (M : E →L[ℝ] E →L[ℝ] ℝ) (hM : ∀ a b, M a b = M b a) (z : Phase E) :
    lapS (fun p => M p.2 p.2) z = 2 * tr M - 2 * (nn + 1) * M z.2 z.2 := by
  have h : lapS (fun p => M p.2 p.2) z = ∑ i, (2 * M (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) -
      6 * (⟪(z.2 : E), stdOrthonormalBasis ℝ E i⟫ * M z.2 (stdOrthonormalBasis ℝ E i)) -
        2 * (pp (stdOrthonormalBasis ℝ E i) (z.2 : E) * M z.2 z.2) +
          4 * (⟪(z.2 : E), stdOrthonormalBasis ℝ E i⟫ ^ 2 * M z.2 z.2)) := by
    refine lap_of (f1 := fun i t => 2 * Jr (stdOrthonormalBasis ℝ E i) z.2 M t -
      2 * (sr (stdOrthonormalBasis ℝ E i) z.2 t * Gr (stdOrthonormalBasis ℝ E i) z.2 M t)) (fun i t => ?_) fun i => ?_
    · simp only [zero_add]
      exact d_Gr (stdOrthonormalBasis ℝ E i) z.2 M hM t
    · refine (((d_Jr (stdOrthonormalBasis ℝ E i) z.2 M hM 0).const_mul 2).fun_sub
        (((d_sr (stdOrthonormalBasis ℝ E i) z.2 0).fun_mul (d_Gr (stdOrthonormalBasis ℝ E i) z.2 M hM 0)).const_mul
          2)).congr_deriv ?_
      rw [sr0, pr0]
      simp only [Jr, Gr, zero_smul, KK_zero]
      ring
  rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_lin, ← Finset.sum_mul, ← Finset.sum_mul, sum_pp, sum_sq, ← tr]
  ring

/-- `Δ_S (uᵀH(x)u) = 2 tr H - 2 D uᵀHu`. -/
theorem lapS_hu [Nontrivial E] (hL : ContDiff ℝ 2 L) (z : Phase E) :
    lapS (fun p => hu L p.1 p.2) z = 2 * th L z.1 - 2 * (nn + 1) * hu L z.1 z.2 := by
  have k := lapS_quad (bH L z.1) (fun a b => by rw [bH_apply, bH_apply, hess_symm hL]) z
  rw [tr_bH, bH_apply] at k
  rw [hu, ← k]
  exact lapS_congr fun v => by rw [bH_apply, hu]

/-- `Δ_S` does not see a function of the position. -/
theorem lapS_add_const (f : E × E → ℝ) (k : ℝ) (z : Phase E) : lapS (fun p => f p + k) z = lapS f z := by
  rw [lapS, lapS, lap, lap]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  funext t
  exact deriv_add_const _

/-- **`dPh` is the spherical Laplacian of the modifier `φ`** of the DKD step (`eq:phi`). -/
theorem lapS_Ph [Nontrivial E] (hL : ContDiff ℝ 2 L) (z : Phase E) : lapS (Ph L) z = dPh L z.1 z.2 := by
  have e : lapS (Ph L) z = lapS (fun p => bP L z.1 p.2 p.2 + nn⁻¹ / 12 * ‖scr L z.1‖ ^ 2) z :=
    lapS_congr fun v => by rw [Ph_dir, bP_apply, hu]; ring
  have k := lapS_quad (bP L z.1) (fun a b => by rw [bP_apply, bP_apply, hess_symm hL z.1 a b]; ring) z
  have i4 : tr (bP L z.1) = -(1 / 24) * th L z.1 + -(nn⁻¹ / 12) * ‖scr L z.1‖ ^ 2 := by rw [bP, tr_lin, tr_bS, tr_bH]
  rw [e, lapS_add_const (fun p => bP L z.1 p.2 p.2), k, i4, bP_apply, dPh, hu]
  ring

/-- `g₄ - ½ c² Δ_S φ = e₄`: the coefficient of `lem:g4` corrected for the modified density. -/
theorem g4_sub [Nontrivial E] (hL : ContDiff ℝ 2 L) (z : Phase E) :
    g4 L z.1 z.2 - 1 / 2 * nn⁻¹ ^ 2 * lapS (Ph L) z = e4 L z.1 z.2 := by
  rw [lapS_Ph hL, g4, e4, dPh, AvgKickMean.dim_eq]
  ring

/-- `e₄ = -(c²/24) Δ_S (uᵀHu)` (`thm:onestep`). -/
theorem e4_lap [Nontrivial E] (hL : ContDiff ℝ 2 L) (z : Phase E) :
    e4 L z.1 z.2 = -(nn⁻¹ ^ 2 / 24) * lapS (fun p => hu L p.1 p.2) z := by
  rw [lapS_hu hL, e4, AvgKickMean.dim_eq]
  ring

end RTS.AvgLapQ
