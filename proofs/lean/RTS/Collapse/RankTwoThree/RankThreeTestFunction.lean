import RTS.Collapse.RankTwoThree.GeneratorOnPosition
import RTS.Collapse.RankTwoThree.OneSidedTestFunctions
import RTS.Collapse.RankTwoThree.RankThreeInequality

/-!
# Collapse for noise of rank `k ≥ 3` and a small data score (paper: `res:collapse-three`)

The null potential has its minimum at `x₀` and satisfies `m |y|² ≤ - y·s_null(x₀ + y) ≤ M |y|²`. With
`σ = (π_null(x_null) / π_null(x₀))^c`, `D = 1 + δ - σ² |P_V u|²` and `N = σ u·(x_null - x₀)` the test function is
`F = -(√D + κ N / √D)`. `tf_gen` is the exact value of the generator on `F`. `collapse`: if `c sup |s_data| ≤ κ`, where
`κ = kap γ √(c m) (M / m) k` depends on `γ`, `k`, `c m` and `c M` only, then every finite law that the generator annihilates is
carried by `𝓜`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.RankThree

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoModes
  AnisoTransverse AnisoCarried RankJet RankFrame RankTest RankReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : Submodule ℝ E}

/-! ### Square roots -/

section roots
variable {c τ r : ℝ} {s : E → E} {z : Phase E} {f : E × E → ℝ} {v A B S : ℝ}

theorem J_sqrt (h : J V c τ r s z f v A B) (S0 : 0 < S) (hS : f (z.1, (z.2 : E)) = S ^ 2) :
    J V c τ r s z (fun w => √(f w)) (v / (2 * S) - rate c τ r * cdc V c (s z.1) z.2 A B A B / (4 * S ^ 3))
      (A / (2 * S)) (B / (2 * S)) := by
  have e : √(f (z.1, (z.2 : E))) = S := by rw [hS, Real.sqrt_sq S0.le]
  have p : f (z.1, (z.2 : E)) ≠ 0 := by rw [hS]; positivity
  have h1 : ∀ᶠ t in 𝓝 (f (z.1, (z.2 : E))), HasDerivAt Real.sqrt ((fun t => (2 * √t)⁻¹) t) t := by
    filter_upwards [isOpen_ne.mem_nhds p] with t ht
    exact (Real.hasDerivAt_sqrt ht).congr_deriv (by rw [one_div])
  have h2 : HasDerivAt (fun t => (2 * √t)⁻¹) (-1 / (4 * S ^ 3)) (f (z.1, (z.2 : E))) := by
    have d := ((Real.hasDerivAt_sqrt p).const_mul 2).fun_inv (by rw [e]; positivity)
    refine d.congr_deriv ?_
    rw [e]; field_simp; ring
  refine (h.comp (Real.contDiffAt_sqrt p) h1 h2).of_eq ?_ ?_ ?_ <;> (simp only [e]; field_simp)
  ring

theorem J_isqrt (h : J V c τ r s z f v A B) (S0 : 0 < S) (hS : f (z.1, (z.2 : E)) = S ^ 2) :
    J V c τ r s z (fun w => (√(f w))⁻¹)
      (-v / (2 * S ^ 3) + 3 * (rate c τ r * cdc V c (s z.1) z.2 A B A B) / (4 * S ^ 5))
      (-A / (2 * S ^ 3)) (-B / (2 * S ^ 3)) := by
  have e : √(f (z.1, (z.2 : E))) = S := by rw [hS, Real.sqrt_sq S0.le]
  have p : 0 < f (z.1, (z.2 : E)) := by rw [hS]; positivity
  have h1 : ∀ᶠ t in 𝓝 (f (z.1, (z.2 : E))), HasDerivAt (fun t => (√t)⁻¹) ((fun t => -(2 * √t ^ 3)⁻¹) t) t := by
    filter_upwards [lt_mem_nhds p] with t ht
    have ht' : 0 < √t := Real.sqrt_pos.mpr ht
    refine ((Real.hasDerivAt_sqrt (ne_of_gt ht)).fun_inv ht'.ne').congr_deriv ?_
    field_simp
  have h2 : HasDerivAt (fun t => -(2 * √t ^ 3)⁻¹) (3 / (4 * S ^ 5)) (f (z.1, (z.2 : E))) := by
    have d := ((((Real.hasDerivAt_sqrt p.ne').fun_pow 3).const_mul 2).fun_inv (by rw [e]; positivity)).fun_neg
    refine d.congr_deriv ?_
    rw [e]; field_simp; norm_num; ring
  refine (h.comp ((Real.contDiffAt_sqrt p.ne').inv (by rw [e]; exact S0.ne')) h1 h2).of_eq ?_ ?_ ?_ <;>
    (simp only [e]; field_simp)

end roots

/-! ### The test function -/

/-- The displacement from `x₀` in the null block. -/
noncomputable def disp (x₀ : Vᗮ) (x : E) : E := Vᗮ.starProjection x - (x₀ : E)

theorem disp_eq (x₀ : Vᗮ) (x : E) : disp x₀ x = ((Vᗮ.orthogonalProjectionOnto x - x₀ : Vᗮ) : E) := rfl

theorem disp_mem (x₀ : Vᗮ) (x : E) : disp x₀ x ∈ Vᗮ := by rw [disp_eq]; exact (_ : Vᗮ).2

theorem contDiff_disp {n : WithTop ℕ∞} (x₀ : Vᗮ) : ContDiff ℝ n (disp x₀) :=
  Vᗮ.starProjection.contDiff.sub contDiff_const

theorem fderiv_disp (x₀ : Vᗮ) (x u : E) : fderiv ℝ (disp x₀) x u = Vᗮ.starProjection u := by
  have : HasFDerivAt (disp x₀) (Vᗮ.starProjection : E →L[ℝ] E) x := (Vᗮ.starProjection).hasFDerivAt.sub_const _
  rw [this.fderiv]

/-- `D = 1 + δ - σ² (1 - |P_{V^⊥} u|²)` with `σ = e^{-c L_null}`. -/
noncomputable def dd (V : Submodule ℝ E) (c δ : ℝ) (Ln : Vᗮ → ℝ) (z : E × E) : ℝ :=
  (1 + δ) + (-1) * ((wt V (c / 2) Ln z.1 * wt V (c / 2) Ln z.1) * (1 + (-1) * qd Vᗮ z.2))

/-- The test function `-(√D + ε N / √D)`, `N = σ u·(x_null - x₀)`. -/
noncomputable def tf (c δ ε : ℝ) (Ln : Vᗮ → ℝ) (x₀ : Vᗮ) (z : E × E) : ℝ :=
  (-1) * (√(dd V c δ Ln z) + ε * ((wt V (c / 2) Ln z.1 * ⟪z.2, disp x₀ z.1⟫) * (√(dd V c δ Ln z))⁻¹))

theorem sd_perp (sd : V → V) (sn : Vᗮ → Vᗮ) (x : E) {v : E} (hv : v ∈ Vᗮ) :
    ⟪score V sd sn x, v⟫ = ⟪(sn (Vᗮ.orthogonalProjectionOnto x) : E), v⟫ := by
  rw [score, inner_add_left, Submodule.inner_right_of_mem_orthogonal (sd _).2 hv, zero_add]

theorem inner_score (sd : V → V) (sn : Vᗮ → Vᗮ) (x u : E) : ⟪u, score V sd sn x⟫ =
    ⟪u, (sd (V.orthogonalProjectionOnto x) : E)⟫ + ⟪u, (sn (Vᗮ.orthogonalProjectionOnto x) : E)⟫ := inner_add_right _ _ _

theorem perp_score (sd : V → V) (sn : Vᗮ → Vᗮ) (x u : E) : ⟪Vᗮ.starProjection u, score V sd sn x⟫ =
    ⟪u, (sn (Vᗮ.orthogonalProjectionOnto x) : E)⟫ := by
  have h : Vᗮ.starProjection u ∈ Vᗮ := (Vᗮ.orthogonalProjectionOnto u).2
  rw [real_inner_comm, sd_perp sd sn x h, ← symm_proj, Vᗮ.starProjection_eq_self_iff.mpr (sn _).2, real_inner_comm]

/-- The exact value of the generator on the test function. -/
theorem tf_gen (c τ r ε : ℝ) {δ S : ℝ} (sd : V → V) {Ln : Vᗮ → ℝ} (hn : ContDiff ℝ 3 Ln) {sn : Vᗮ → Vᗮ}
    (gn : ∀ x w, fderiv ℝ Ln x w = -⟪sn x, w⟫) (x₀ : Vᗮ) (z : Phase E) (S0 : 0 < S)
    (hS : dd V c δ Ln (z.1, (z.2 : E)) = S ^ 2) {σ b a ν q Y : ℝ} (hσ : σ = wt V (c / 2) Ln z.1)
    (hb : b = qd Vᗮ (z.2 : E)) (ha : a = qd V (z.2 : E)) (hν : ν = ⟪(z.2 : E), disp x₀ z.1⟫)
    (hq : q = c * ⟪(z.2 : E), (sd (V.orthogonalProjectionOnto z.1) : E)⟫)
    (hY : Y = -(c * ⟪(sn (Vᗮ.orthogonalProjectionOnto z.1) : E), disp x₀ z.1⟫)) :
    gen (1 / 2) c τ (score V sd sn) (fun _ => r • V.starProjection) (tf c δ ε Ln x₀) (up z) =
      (σ ^ 2 * b * (q + rate c τ r * (Module.finrank ℝ V - 3 * a) + rate c τ r * (σ ^ 2 * a * b / S ^ 2)) + ε * σ *
        (Y - b + (q + rate c τ r * (Module.finrank ℝ V - 2 * a)) * ν) - ε * (σ ^ 2 * b) * (σ * ν / S ^ 2) *
          (q + rate c τ r * (Module.finrank ℝ V - 5 * a) + 3 * rate c τ r * (σ ^ 2 * a * b / S ^ 2))) / S := by
  have cw : ContDiff ℝ 2 (wt V (c / 2) Ln) := (contDiff_wt (c / 2) hn).of_le (by norm_num)
  have j1 : J V c τ r (score V sd sn) z (fun z => wt V (c / 2) Ln z.1) _ 0 0 := J.pos cw
  have j2 : J V c τ r (score V sd sn) z (fun z => qd Vᗮ z.2) _ _ _ := J.wn
  have j3 : J V c τ r (score V sd sn) z (fun z => ⟪z.2, disp x₀ z.1⟫) _ _ _ := J.perp (contDiff_disp x₀) (disp_mem x₀)
  rw [fderiv_wt (c / 2) (hn.of_le (by norm_num)) gn, ← hσ, real_inner_comm] at j1
  rw [perp_score, inner_score, ← hb, ← ha] at j2
  rw [fderiv_disp, sd_perp sd sn z.1 (disp_mem x₀ z.1), inner_score, ← ha, ← hν] at j3
  obtain ⟨qn, hqn⟩ : ∃ qn, qn = c * ⟪(z.2 : E), (sn (Vᗮ.orthogonalProjectionOnto z.1) : E)⟫ := ⟨_, rfl⟩
  have j4 : J V c τ r (score V sd sn) z (dd V c δ Ln) _ _ _ :=
    (J.const (1 + δ)).add ((J.const (-1)).mul ((j1.mul j1).mul ((J.const 1).add ((J.const (-1)).mul j2))))
  have j4' : J V c τ r (score V sd sn) z (dd V c δ Ln)
      (-(2 * σ ^ 2 * b * (q + rate c τ r * (Module.finrank ℝ V - 3 * a)))) 0 (-(2 * σ ^ 2 * b)) := by
    refine j4.of_eq ?_ ?_ ?_
    · simp only [cdc, ← hσ, ← hb, hq]; ring
    · ring
    · simp only [← hσ, ← hb]; ring
  have j5 := J_sqrt j4' S0 hS
  have j6 := J_isqrt j4' S0 hS
  have j7 : J V c τ r (score V sd sn) z (tf c δ ε Ln x₀) _ _ _ :=
    (J.const (-1)).mul (j5.add ((J.const ε).mul ((j1.mul j3).mul j6)))
  refine j7.gen.trans ?_
  have e1 : √(dd V c δ Ln (z.1, (z.2 : E))) = S := by rw [hS, Real.sqrt_sq S0.le]
  have e2 : ⟪(z.2 : E), Vᗮ.starProjection (z.2 : E)⟫ = b := by rw [hb, qd]
  simp only [cdc, e1, e2, ← hσ, ← hν, ← ha]
  have e3 : c * ⟪(sn (Vᗮ.orthogonalProjectionOnto z.1) : E), disp x₀ z.1⟫ = -Y := by rw [hY, neg_neg]
  have e4 : c * (⟪(z.2 : E), (sd (V.orthogonalProjectionOnto z.1) : E)⟫ +
      ⟪(z.2 : E), (sn (Vᗮ.orthogonalProjectionOnto z.1) : E)⟫) = q + qn := by rw [hq, hqn]; ring
  have e5 : 2 * (c / 2) * ⟪(z.2 : E), (sn (Vᗮ.orthogonalProjectionOnto z.1) : E)⟫ * σ = qn * σ := by rw [hqn]; ring
  rw [e3, e4, e5]
  field_simp
  ring

/-! ### The null factor -/

/-- The bounds for the null potential along the rays from `x₀`. -/
theorem ray {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : H → ℝ} (hL : ContDiff ℝ 1 L) {s : H → H}
    (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) {x₀ : H} {m M : ℝ} (hm : ∀ x, m * ‖x - x₀‖ ^ 2 ≤ -⟪x - x₀, s x⟫)
    (hM : ∀ x, -⟪x - x₀, s x⟫ ≤ M * ‖x - x₀‖ ^ 2) (x : H) :
    L x₀ + m / 2 * ‖x - x₀‖ ^ 2 ≤ L x ∧ L x ≤ L x₀ + M / 2 * ‖x - x₀‖ ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y, y = x - x₀ := ⟨_, rfl⟩
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => L (x₀ + t • y)) (-⟪s (x₀ + t • y), y⟫) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => x₀ + t • y) y t := by
      simpa using ((hasDerivAt_id t).smul_const y).const_add x₀
    have h2 := ((hL.differentiable one_ne_zero) (x₀ + t • y)).hasFDerivAt.comp_hasDerivAt t h1
    rwa [gr] at h2
  have b : ∀ t : ℝ, 0 < t → m * t * ‖y‖ ^ 2 ≤ -⟪s (x₀ + t • y), y⟫ ∧ -⟪s (x₀ + t • y), y⟫ ≤ M * t * ‖y‖ ^ 2 := by
    intro t ht
    have h1 := hm (x₀ + t • y)
    have h2 := hM (x₀ + t • y)
    rw [add_sub_cancel_left, norm_smul, real_inner_smul_left, Real.norm_of_nonneg ht.le, real_inner_comm] at h1 h2
    constructor
    · have : t * (m * t * ‖y‖ ^ 2) ≤ t * -⟪s (x₀ + t • y), y⟫ := by nlinarith
      exact le_of_mul_le_mul_left this ht
    · have : t * -⟪s (x₀ + t • y), y⟫ ≤ t * (M * t * ‖y‖ ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left this ht
  have e0 : x₀ + (0 : ℝ) • y = x₀ := by rw [zero_smul, add_zero]
  have e1 : x₀ + (1 : ℝ) • y = x := by rw [one_smul, hy, add_sub_cancel]
  have p : ∀ C t : ℝ, HasDerivAt (fun t : ℝ => C / 2 * ‖y‖ ^ 2 * t ^ 2) (C * t * ‖y‖ ^ 2) t := fun C t => by
    refine ((hasDerivAt_pow 2 t).const_mul (C / 2 * ‖y‖ ^ 2)).congr_deriv ?_
    push_cast; ring
  rw [← hy]
  constructor
  · have h : MonotoneOn (fun t : ℝ => L (x₀ + t • y) - m / 2 * ‖y‖ ^ 2 * t ^ 2) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun t _ => ((d t).sub (p m t)).continuousAt.continuousWithinAt)
        (fun t _ => ((d t).sub (p m t)).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [((d t).fun_sub (p m t)).deriv]
      linarith [(b t ht.1).1]
    have := h (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
    simp only [e0, e1] at this
    linarith
  · have h : AntitoneOn (fun t : ℝ => L (x₀ + t • y) - M / 2 * ‖y‖ ^ 2 * t ^ 2) (Set.Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (fun t _ => ((d t).sub (p M t)).continuousAt.continuousWithinAt)
        (fun t _ => ((d t).sub (p M t)).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [((d t).fun_sub (p M t)).deriv]
      linarith [(b t ht.1).2]
    have := h (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
    simp only [e0, e1] at this
    linarith

end RTS.RankThree
