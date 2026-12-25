import RTS.Collapse.RankTwoThree.RankThreeTestFunction
import RTS.Collapse.RankTwoThree.StrongScoreCombined

/-!
# The generator in units of `γ` (paper: `res:collapse-three`, unbounded data scores)

`K V c τ r s z f a v A B`: at the point `z = (x, u)` the function `f` has the value `a`, the generator maps it to `γ v`, and the
derivative of `f` along the noise is `A (c / γ) ⟪P_V e_j, s⟫ + B ⟪P_V e_j, u⟫` (times `r`). In the product and chain rules the noise enters
through the quadratic form `gq`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.RankStrongFrame

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoModes
  AnisoTransverse AnisoCarried RankJet RankFrame RankThree RankStrongReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : Submodule ℝ E}

/-- The quantities of the noise at a point, in units of `γ`. -/
structure Fr (V : Submodule ℝ E) (c τ r : ℝ) (s : E → E) (z : Phase E) (S2 q a : ℝ) : Prop where
  γ0 : 0 < rate c τ r
  e1 : (c / rate c τ r) ^ 2 * ⟪V.starProjection (s z.1), s z.1⟫ = S2
  e2 : c / rate c τ r * ⟪V.starProjection (z.2 : E), s z.1⟫ = q
  e3 : qd V (z.2 : E) = a

/-- The value of `f` at `z`, the generator in units of `γ` and the derivative along the noise. -/
structure K (V : Submodule ℝ E) (c τ r : ℝ) (s : E → E) (z : Phase E) (f : E × E → ℝ) (a v A B : ℝ) : Prop where
  val : f (z.1, (z.2 : E)) = a
  jet : J V c τ r s z f (rate c τ r * v) (A / rate c τ r) B

variable {c τ r : ℝ} {s : E → E} {z : Phase E} {f f₁ f₂ : E × E → ℝ} {S2 q a a' a₁ a₂ v v' v₁ v₂ A A' A₁ A₂ B B' B₁ B₂ : ℝ}

theorem Fr.cdc (F : Fr V c τ r s z S2 q a) (A₁ B₁ A₂ B₂ : ℝ) :
    cdc V c (s z.1) z.2 (A₁ / rate c τ r) B₁ (A₂ / rate c τ r) B₂ = gq S2 q a A₁ B₁ A₂ B₂ := by
  rw [RankFrame.cdc, gq, ← F.e1, ← F.e2, ← F.e3]; ring

theorem K.of_eq (h : K V c τ r s z f a v A B) (ha : a = a') (hv : v = v') (hA : A = A') (hB : B = B') :
    K V c τ r s z f a' v' A' B' := by subst ha hv hA hB; exact h

theorem K.gen (h : K V c τ r s z f a v A B) :
    gen (1 / 2) c τ s (fun _ => r • V.starProjection) f (up z) = rate c τ r * v := h.jet.gen

theorem K.const (b : ℝ) : K V c τ r s z (fun _ => b) b 0 0 0 := ⟨rfl, (J.const b).of_eq (by ring) (by ring) rfl⟩

theorem K.add (h₁ : K V c τ r s z f₁ a₁ v₁ A₁ B₁) (h₂ : K V c τ r s z f₂ a₂ v₂ A₂ B₂) :
    K V c τ r s z (fun w => f₁ w + f₂ w) (a₁ + a₂) (v₁ + v₂) (A₁ + A₂) (B₁ + B₂) :=
  ⟨by rw [h₁.val, h₂.val], (h₁.jet.add h₂.jet).of_eq (by ring) (by ring) rfl⟩

theorem K.mul (F : Fr V c τ r s z S2 q a) (h₁ : K V c τ r s z f₁ a₁ v₁ A₁ B₁) (h₂ : K V c τ r s z f₂ a₂ v₂ A₂ B₂) :
    K V c τ r s z (fun w => f₁ w * f₂ w) (a₁ * a₂) (a₁ * v₂ + a₂ * v₁ + 2 * gq S2 q a A₁ B₁ A₂ B₂) (a₁ * A₂ + a₂ * A₁)
      (a₁ * B₂ + a₂ * B₁) :=
  ⟨by rw [h₁.val, h₂.val], (h₁.jet.mul h₂.jet).of_eq (by rw [F.cdc, h₁.val, h₂.val]; ring) (by rw [h₁.val, h₂.val]; ring)
    (by rw [h₁.val, h₂.val])⟩

theorem K.smul (b : ℝ) (h : K V c τ r s z f a v A B) : K V c τ r s z (fun w => b * f w) (b * a) (b * v) (b * A) (b * B) :=
  ⟨by rw [h.val], ((J.const b).mul h.jet).of_eq (by rw [RankFrame.cdc]; ring) (by ring) (by ring)⟩

theorem K.comp (F : Fr V c τ r s z S2 q a') (h : K V c τ r s z f a v A B) {φ φ' : ℝ → ℝ} {d : ℝ} (hφ : ContDiffAt ℝ 2 φ a)
    (h1 : ∀ᶠ t in 𝓝 a, HasDerivAt φ (φ' t) t) (h2 : HasDerivAt φ' d a) :
    K V c τ r s z (fun w => φ (f w)) (φ a) (φ' a * v + d * gq S2 q a' A B A B) (φ' a * A) (φ' a * B) := by
  have e := h.val
  subst e
  exact ⟨rfl, (h.jet.comp hφ h1 h2).of_eq (by rw [F.cdc]; ring) (by ring) rfl⟩

/-- A function of the position. -/
theorem K.pos (γ0 : 0 < rate c τ r) {η : E → ℝ} (hη : ContDiff ℝ 2 η) :
    K V c τ r s z (fun z => η z.1) (η z.1) (fderiv ℝ η z.1 (z.2 : E) / rate c τ r) 0 0 :=
  ⟨rfl, (J.pos hη).of_eq (by field_simp) (by ring) rfl⟩

/-- `q = (c / γ) u·s`. -/
theorem K.score (γ0 : 0 < rate c τ r) (hs : ContDiff ℝ 2 s) {q qd' : ℝ} (hq : c / rate c τ r * ⟪(z.2 : E), s z.1⟫ = q)
    (hd : c / rate c τ r * ⟪V.starProjection (z.2 : E), s z.1⟫ = qd') :
    K V c τ r s z (fun w => 1 / rate c τ r * (c * ⟪w.2, s w.1⟫)) q
      (c / rate c τ r ^ 2 * ⟪(z.2 : E), fderiv ℝ s z.1 z.2⟫ + (c / rate c τ r) ^ 2 * ‖s z.1‖ ^ 2 -
        (q + (Module.finrank ℝ V - 2 * qd V (z.2 : E))) * q - qd') 1 (-q) := by
  subst hq hd
  refine ⟨by ring, ((J.const (1 / rate c τ r)).mul (J.score hs)).of_eq ?_ (by ring) (by ring)⟩
  have := γ0.ne'
  rw [RankFrame.cdc]; field_simp; ring

/-- `q_n = (c / γ) u·v(x)` with values of `v` orthogonal to `V`. -/
theorem K.perp (γ0 : 0 < rate c τ r) {v : E → E} (hv : ContDiff ℝ 2 v) (hV : ∀ x, v x ∈ Vᗮ) {q qn S2 : ℝ}
    (hq : c / rate c τ r * ⟪(z.2 : E), s z.1⟫ = q) (hn : c / rate c τ r * ⟪(z.2 : E), v z.1⟫ = qn)
    (h2 : (c / rate c τ r) ^ 2 * ⟪s z.1, v z.1⟫ = S2) :
    K V c τ r s z (fun w => c / rate c τ r * ⟪w.2, v w.1⟫) qn
      (c / rate c τ r ^ 2 * ⟪(z.2 : E), fderiv ℝ v z.1 z.2⟫ + S2 - (q + (Module.finrank ℝ V - 2 * qd V (z.2 : E))) * qn) 0 (-qn) := by
  subst hq hn h2
  refine ⟨rfl, ((J.const (c / rate c τ r)).mul (J.perp hv hV)).of_eq ?_ (by ring) (by ring)⟩
  have := γ0.ne'
  rw [RankFrame.cdc]; field_simp; ring

/-- `b = |P_{V^⊥} u|²`. -/
theorem K.wn (γ0 : 0 < rate c τ r) {q qn b : ℝ} (hq : c / rate c τ r * ⟪(z.2 : E), s z.1⟫ = q)
    (hn : c / rate c τ r * ⟪Vᗮ.starProjection (z.2 : E), s z.1⟫ = qn) (hb : qd Vᗮ (z.2 : E) = b) :
    K V c τ r s z (fun w => qd Vᗮ w.2) b (2 * qn - 2 * (q + (Module.finrank ℝ V - 3 * qd V (z.2 : E))) * b) 0 (-(2 * b)) := by
  subst hq hn hb
  refine ⟨rfl, J.wn.of_eq ?_ (by ring) rfl⟩
  have := γ0.ne'
  field_simp

end RTS.RankStrongFrame
