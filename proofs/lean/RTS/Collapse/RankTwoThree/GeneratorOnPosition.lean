import RTS.Collapse.RankTwoThree.SecondOrderCalculus

/-!
# The generator on functions of the position, `u·v(x)`, `c u·s` and `|P_{V^⊥} u|²` (paper: `res:collapse-three`)

`J V c τ r s z f v A B`: at the point `z = (x, u)` the generator with score `s`, noise `r P_V` and the exact kick maps `f` to `v`,
and the derivative of `f` along the noise is `A c ⟪P_V e_j, s⟫ + B ⟪P_V e_j, u⟫` (times `r`). The rules `J.add`, `J.mul`, `J.comp`
follow from `RankJet`. In the values `γ` is `rate c τ r`, `k = dim V` and `|P_V u|² = qd V u`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.RankFrame

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoModes
  AnisoTransverse AnisoCarried RankJet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The coordinates of the noise. -/
noncomputable def xi (V : Submodule ℝ E) (r : ℝ) (v : E) (j : Fin (Module.finrank ℝ E)) : ℝ :=
  r * ⟪V.starProjection (stdOrthonormalBasis ℝ E j), v⟫

variable {V : Submodule ℝ E}

theorem sum_xi (c τ r : ℝ) (v w : E) :
    (c * τ) ^ 2 / 2 * ∑ j, xi V r v j * xi V r w j = rate c τ r * ⟪V.starProjection v, w⟫ := by
  have h : ∀ j, xi V r v j * xi V r w j =
      r ^ 2 * (⟪V.starProjection v, stdOrthonormalBasis ℝ E j⟫ * ⟪stdOrthonormalBasis ℝ E j, V.starProjection w⟫) :=
    fun j => by
    rw [xi, xi, symm_proj, symm_proj, real_inner_comm (V.starProjection v)]; ring
  rw [sum_congr rfl fun j _ => h j, ← mul_sum, AnisoModes.sum_mul, ← symm_proj, idem_proj, rate]; ring

theorem inner_ns (r : ℝ) (u v : E) (j : Fin (Module.finrank ℝ E)) :
    ⟪ns V r u j, v⟫ = xi V r v j - ⟪u, v⟫ * xi V r u j := by
  have h : (r • V.starProjection : E →L[ℝ] E) (stdOrthonormalBasis ℝ E j) =
      r • V.starProjection (stdOrthonormalBasis ℝ E j) := rfl
  rw [ns, proj, h, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, xi, xi,
    real_inner_comm u]
  ring

theorem xi_perp (r : ℝ) {v : E} (hv : v ∈ Vᗮ) (j : Fin (Module.finrank ℝ E)) : xi V r v j = 0 := by
  rw [xi, perp hv, mul_zero]

theorem inner_dr (c γ : ℝ) (S u v : E) : ⟪dr V c γ S u, v⟫ =
    c * ⟪S, v⟫ - (c * ⟪u, S⟫ + γ * (Module.finrank ℝ V - 2 * qd V u)) * ⟪u, v⟫ - γ * ⟪V.starProjection u, v⟫ := by
  rw [dr]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
  ring

/-- The generator with score `s` and noise `r P_V` at `z`, with its derivative along the noise. -/
def J (V : Submodule ℝ E) (c τ r : ℝ) (s : E → E) (z : Phase E) (f : E × E → ℝ) (v A B : ℝ) : Prop :=
  Jet ((z.2 : E), dr V c (rate c τ r) (s z.1) z.2) (fun j => ((0 : E), ns V r z.2 j)) ((c * τ) ^ 2 / 2) (z.1, (z.2 : E)) f v
    fun j => A * xi V r (c • s z.1) j + B * xi V r z.2 j

variable {c τ r : ℝ} {s : E → E} {z : Phase E} {f f₁ f₂ : E × E → ℝ} {v v' v₁ v₂ A A' A₁ A₂ B B' B₁ B₂ : ℝ}

theorem J.gen (h : J V c τ r s z f v A B) : gen (1 / 2) c τ s (fun _ => r • V.starProjection) f (up z) = v :=
  (gen_op c τ r s f z).trans h.val

theorem J.of_eq (h : J V c τ r s z f v A B) (hv : v = v') (hA : A = A') (hB : B = B') : J V c τ r s z f v' A' B' := by
  subst hv hA hB; exact h

theorem J.congr (h : J V c τ r s z f v A B) (e : f₁ =ᶠ[𝓝 (z.1, (z.2 : E))] f) : J V c τ r s z f₁ v A B := Jet.congr h e

theorem J.const (a : ℝ) : J V c τ r s z (fun _ => a) 0 0 0 := (Jet.const a).of_eq rfl fun j => by ring

theorem J.add (h₁ : J V c τ r s z f₁ v₁ A₁ B₁) (h₂ : J V c τ r s z f₂ v₂ A₂ B₂) :
    J V c τ r s z (fun w => f₁ w + f₂ w) (v₁ + v₂) (A₁ + A₂) (B₁ + B₂) :=
  (Jet.add h₁ h₂).of_eq rfl fun j => by ring

/-- `2 γ` times this is the carré du champ of two functions with noise coefficients `(A₁, B₁)` and `(A₂, B₂)`. -/
noncomputable def cdc (V : Submodule ℝ E) (c : ℝ) (S u : E) (A₁ B₁ A₂ B₂ : ℝ) : ℝ :=
  A₁ * A₂ * (c ^ 2 * ⟪V.starProjection S, S⟫) + (A₁ * B₂ + A₂ * B₁) * (c * ⟪V.starProjection u, S⟫) + B₁ * B₂ * qd V u

theorem sum_cdc (c τ r : ℝ) (S u : E) (A₁ B₁ A₂ B₂ : ℝ) :
    (c * τ) ^ 2 / 2 * ∑ j, (A₁ * xi V r (c • S) j + B₁ * xi V r u j) * (A₂ * xi V r (c • S) j + B₂ * xi V r u j) =
      rate c τ r * cdc V c S u A₁ B₁ A₂ B₂ := by
  have h : ∀ j, (A₁ * xi V r (c • S) j + B₁ * xi V r u j) * (A₂ * xi V r (c • S) j + B₂ * xi V r u j) =
      A₁ * A₂ * (xi V r (c • S) j * xi V r (c • S) j) + (A₁ * B₂ + A₂ * B₁) * (xi V r u j * xi V r (c • S) j) +
        B₁ * B₂ * (xi V r u j * xi V r u j) := fun j => by ring
  have h1 := sum_xi (V := V) c τ r (c • S) (c • S)
  have h2 := sum_xi (V := V) c τ r u (c • S)
  have h3 := sum_xi (V := V) c τ r u u
  rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h1
  rw [real_inner_smul_right] at h2
  rw [symm_proj] at h3
  simp only [h, sum_add_distrib, ← mul_sum]
  rw [cdc, qd]
  linear_combination A₁ * A₂ * h1 + (A₁ * B₂ + A₂ * B₁) * h2 + B₁ * B₂ * h3

theorem J.mul (h₁ : J V c τ r s z f₁ v₁ A₁ B₁) (h₂ : J V c τ r s z f₂ v₂ A₂ B₂) :
    J V c τ r s z (fun w => f₁ w * f₂ w)
      (f₁ (z.1, (z.2 : E)) * v₂ + f₂ (z.1, (z.2 : E)) * v₁ + 2 * (rate c τ r * cdc V c (s z.1) z.2 A₁ B₁ A₂ B₂))
      (f₁ (z.1, (z.2 : E)) * A₂ + f₂ (z.1, (z.2 : E)) * A₁) (f₁ (z.1, (z.2 : E)) * B₂ + f₂ (z.1, (z.2 : E)) * B₁) :=
  (Jet.mul h₁ h₂).of_eq (by rw [sum_cdc]) fun j => by ring

theorem J.comp (h : J V c τ r s z f v A B) {φ φ' : ℝ → ℝ} {d : ℝ} (hφ : ContDiffAt ℝ 2 φ (f (z.1, (z.2 : E))))
    (h1 : ∀ᶠ t in 𝓝 (f (z.1, (z.2 : E))), HasDerivAt φ (φ' t) t) (h2 : HasDerivAt φ' d (f (z.1, (z.2 : E)))) :
    J V c τ r s z (fun w => φ (f w))
      (φ' (f (z.1, (z.2 : E))) * v + d * (rate c τ r * cdc V c (s z.1) z.2 A B A B))
      (φ' (f (z.1, (z.2 : E))) * A) (φ' (f (z.1, (z.2 : E))) * B) :=
  (Jet.comp h hφ h1 h2).of_eq (by rw [sum_cdc]) fun j => by ring

/-- A function of the position. -/
theorem J.pos {η : E → ℝ} (hη : ContDiff ℝ 2 η) : J V c τ r s z (fun z => η z.1) (fderiv ℝ η z.1 (z.2 : E)) 0 0 :=
  (jet_pos hη).of_eq rfl fun j => by ring

/-- The function `⟪u, v(x)⟫` with values of `v` orthogonal to `V`. -/
theorem J.perp {v : E → E} (hv : ContDiff ℝ 2 v) (hV : ∀ x, v x ∈ Vᗮ) : J V c τ r s z (fun z => ⟪z.2, v z.1⟫)
    (⟪(z.2 : E), fderiv ℝ v z.1 z.2⟫ + c * ⟪s z.1, v z.1⟫ -
      (c * ⟪(z.2 : E), s z.1⟫ + rate c τ r * (Module.finrank ℝ V - 2 * qd V (z.2 : E))) * ⟪(z.2 : E), v z.1⟫)
    0 (-⟪(z.2 : E), v z.1⟫) :=
  (jet_inner hv).of_eq (by rw [inner_dr, AnisoModes.perp (hV _)]; ring) fun j => by
    rw [inner_ns, xi_perp r (hV _)]; ring

/-- The function `c u·s`. -/
theorem J.score (hs : ContDiff ℝ 2 s) : J V c τ r s z (fun z => c * ⟪z.2, s z.1⟫)
    (c * ⟪(z.2 : E), fderiv ℝ s z.1 z.2⟫ + c ^ 2 * ‖s z.1‖ ^ 2 -
      (c * ⟪(z.2 : E), s z.1⟫ + rate c τ r * (Module.finrank ℝ V - 2 * qd V (z.2 : E))) * (c * ⟪(z.2 : E), s z.1⟫) -
        rate c τ r * (c * ⟪V.starProjection (z.2 : E), s z.1⟫)) 1 (-(c * ⟪(z.2 : E), s z.1⟫)) := by
  have h := (Jet.const (X := ((z.2 : E), dr V c (rate c τ r) (s z.1) z.2)) (Y := fun j => ((0 : E), ns V r z.2 j))
    (g := (c * τ) ^ 2 / 2) (z := (z.1, (z.2 : E))) c).mul (jet_inner hs)
  refine h.of_eq ?_ fun j => ?_
  · rw [inner_dr, real_inner_self_eq_norm_sq]
    simp only [zero_mul, sum_const_zero]
    ring
  · have : xi V r (c • s z.1) j = c * xi V r (s z.1) j := by rw [xi, xi, real_inner_smul_right]; ring
    rw [inner_ns, this]; ring

/-- The weight `|P_{V^⊥} u|²`. -/
theorem J.wn : J V c τ r s z (fun z => qd Vᗮ z.2)
    (2 * (c * ⟪Vᗮ.starProjection (z.2 : E), s z.1⟫) -
      2 * (c * ⟪(z.2 : E), s z.1⟫ + rate c τ r * (Module.finrank ℝ V - 3 * qd V (z.2 : E))) * qd Vᗮ (z.2 : E))
    0 (-(2 * qd Vᗮ (z.2 : E))) := by
  have p1 : ∀ v : E, Vᗮ.starProjection (V.starProjection v) = 0 := fun v =>
    Vᗮ.starProjection_apply_eq_zero_iff.mpr (by
      rw [Submodule.orthogonal_orthogonal]; exact (V.orthogonalProjectionOnto v).2)
  have p2 : ∀ v : E, Vᗮ.starProjection v ∈ Vᗮ := fun v => (Vᗮ.orthogonalProjectionOnto v).2
  have g1 : ∀ j, ⟪Vᗮ.starProjection (z.2 : E), ns V r z.2 j⟫ = -(qd Vᗮ (z.2 : E)) * xi V r z.2 j := fun j => by
    rw [real_inner_comm, inner_ns, xi_perp r (p2 _), qd]; ring
  have g2 : ∀ j, ⟪Vᗮ.starProjection (ns V r (z.2 : E) j), ns V r z.2 j⟫ =
      qd Vᗮ (z.2 : E) * (xi V r z.2 j * xi V r z.2 j) := fun j => by
    have h1 : Vᗮ.starProjection (ns V r (z.2 : E) j) = -(xi V r (z.2 : E) j) • Vᗮ.starProjection (z.2 : E) := by
      have h : (r • V.starProjection : E →L[ℝ] E) (stdOrthonormalBasis ℝ E j) =
        r • V.starProjection (stdOrthonormalBasis ℝ E j) := rfl
      rw [ns, proj, h, map_sub, map_smul, map_smul, p1, smul_zero, zero_sub, real_inner_smul_right, xi,
        real_inner_comm, neg_smul]
    rw [h1, real_inner_smul_left, g1]; ring
  refine (jet_quad (symm_proj Vᗮ)).of_eq ?_ fun j => ?_
  · have h3 := sum_xi (V := V) c τ r (z.2 : E) (z.2 : E)
    rw [symm_proj] at h3
    simp only [g2, ← mul_sum]
    rw [real_inner_comm, inner_dr, AnisoModes.perp (p2 _), real_inner_comm (Vᗮ.starProjection (z.2 : E)) (s z.1)]
    change _ = 2 * (c * ⟪Vᗮ.starProjection (z.2 : E), s z.1⟫) - 2 * (c * ⟪(z.2 : E), s z.1⟫ +
      rate c τ r * (Module.finrank ℝ V - 3 * ⟪(z.2 : E), V.starProjection (z.2 : E)⟫)) * ⟪(z.2 : E), Vᗮ.starProjection (z.2 : E)⟫
    change 2 * (c * ⟪Vᗮ.starProjection (z.2 : E), s z.1⟫ - (c * ⟪(z.2 : E), s z.1⟫ + rate c τ r *
      (Module.finrank ℝ V - 2 * ⟪(z.2 : E), V.starProjection (z.2 : E)⟫)) * ⟪(z.2 : E), Vᗮ.starProjection (z.2 : E)⟫ -
        rate c τ r * 0) + (c * τ) ^ 2 / 2 * (2 * (⟪(z.2 : E), Vᗮ.starProjection (z.2 : E)⟫ *
          ∑ j, xi V r z.2 j * xi V r z.2 j)) = _
    linear_combination 2 * ⟪(z.2 : E), Vᗮ.starProjection (z.2 : E)⟫ * h3
  · rw [g1]; ring

end RTS.RankFrame
