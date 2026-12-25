import RTS.Collapse.LowRankNoise.StationaryOnManifold

/-!
# Calculus for a second order operator at a point (paper: `res:collapse-three`, ranks below four)

`op X Y g f z = Df(z) X + g ∑_j D²f(z)(Y_j, Y_j)`. `Jet` records the value of the operator and the derivatives along the
noise vectors `Y_j`, and the rules for sums, products and compositions turn the generator of a function of several
quantities into arithmetic. `gen_op` writes the generator with noise `r P_V` and the exact kick in this form, and
`jet_pos`, `jet_perp`, `jet_score`, `jet_wn` are the values for a function of the position, for `⟪u, v(x)⟫` with `v ⊥ V`,
for `c u·s` and for `|P_{V^⊥} u|²`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.RankJet

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoModes
  AnisoTransverse AnisoCarried

section abstract

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Fintype ι]

/-- A second order operator at a point, with drift `X`, noise vectors `Y j` and strength `g`. -/
noncomputable def op (X : F) (Y : ι → F) (g : ℝ) (f : F → ℝ) (z : F) : ℝ :=
  fderiv ℝ f z X + g * ∑ j, fderiv ℝ (fderiv ℝ f) z (Y j) (Y j)

/-- `f` is `C²` at `z`, the operator has the value `v`, and the derivative along `Y j` is `p j`. -/
structure Jet (X : F) (Y : ι → F) (g : ℝ) (z : F) (f : F → ℝ) (v : ℝ) (p : ι → ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 f z
  val : op X Y g f z = v
  grad : ∀ j, fderiv ℝ f z (Y j) = p j

theorem near {f : F → ℝ} {z : F} (h : ContDiffAt ℝ 2 f z) : ∀ᶠ w in 𝓝 z, HasFDerivAt f (fderiv ℝ f w) w := by
  filter_upwards [h.eventually (by simp)] with w hw
  exact (hw.differentiableAt two_ne_zero).hasFDerivAt

theorem second {f : F → ℝ} {z : F} (h : ContDiffAt ℝ 2 f z) :
    HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
  ((h.fderiv_right (m := 1) (by rw [one_add_one_eq_two])).differentiableAt one_ne_zero).hasFDerivAt

variable {X : F} {Y : ι → F} {g : ℝ} {z : F} {f f₁ f₂ : F → ℝ} {v v' v₁ v₂ : ℝ} {p p' p₁ p₂ : ι → ℝ}

theorem Jet.self (h : ContDiffAt ℝ 2 f z) : Jet X Y g z f (op X Y g f z) fun j => fderiv ℝ f z (Y j) :=
  ⟨h, rfl, fun _ => rfl⟩

theorem Jet.congr (h : Jet X Y g z f v p) (e : f₁ =ᶠ[𝓝 z] f) : Jet X Y g z f₁ v p := by
  refine ⟨h.smooth.congr_of_eventuallyEq e, ?_, fun j => by rw [e.fderiv_eq, h.grad]⟩
  rw [← h.val, op, op, e.fderiv_eq, e.fderiv.fderiv_eq]

theorem Jet.of_eq (h : Jet X Y g z f v p) (hv : v = v') (hp : ∀ j, p j = p' j) : Jet X Y g z f v' p' :=
  ⟨h.smooth, h.val.trans hv, fun j => (h.grad j).trans (hp j)⟩

theorem Jet.const (a : ℝ) : Jet X Y g z (fun _ => a) 0 fun _ => 0 := by
  have h : (fderiv ℝ fun _ : F => a) = fun _ => 0 := by funext w; exact (hasFDerivAt_const a w).fderiv
  have h2 : fderiv ℝ (fun _ : F => (0 : F →L[ℝ] ℝ)) z = 0 := (hasFDerivAt_const (0 : F →L[ℝ] ℝ) z).fderiv
  refine ⟨contDiffAt_const, ?_, fun j => by rw [h]; rfl⟩
  rw [op, h, h2]
  simp

theorem Jet.add (h₁ : Jet X Y g z f₁ v₁ p₁) (h₂ : Jet X Y g z f₂ v₂ p₂) :
    Jet X Y g z (fun w => f₁ w + f₂ w) (v₁ + v₂) fun j => p₁ j + p₂ j := by
  have e : fderiv ℝ (fun w => f₁ w + f₂ w) =ᶠ[𝓝 z] fun w => fderiv ℝ f₁ w + fderiv ℝ f₂ w := by
    filter_upwards [near h₁.smooth, near h₂.smooth] with w a b using (a.add b).fderiv
  have v1 : ∀ y, fderiv ℝ (fun w => f₁ w + f₂ w) z y = fderiv ℝ f₁ z y + fderiv ℝ f₂ z y := fun y => by
    rw [e.eq_of_nhds]; rfl
  have v2 : ∀ y, fderiv ℝ (fderiv ℝ fun w => f₁ w + f₂ w) z y y =
      fderiv ℝ (fderiv ℝ f₁) z y y + fderiv ℝ (fderiv ℝ f₂) z y y := fun y => by
    have h : fderiv ℝ (fun w => fderiv ℝ f₁ w + fderiv ℝ f₂ w) z = _ :=
      ((second h₁.smooth).add (second h₂.smooth)).fderiv
    rw [e.fderiv_eq, h]; rfl
  refine ⟨h₁.smooth.add h₂.smooth, ?_, fun j => by rw [v1, h₁.grad, h₂.grad]⟩
  rw [op, v1, ← h₁.val, ← h₂.val, op, op]
  simp only [v2, sum_add_distrib]
  ring

theorem Jet.mul (h₁ : Jet X Y g z f₁ v₁ p₁) (h₂ : Jet X Y g z f₂ v₂ p₂) :
    Jet X Y g z (fun w => f₁ w * f₂ w) (f₁ z * v₂ + f₂ z * v₁ + 2 * (g * ∑ j, p₁ j * p₂ j))
      fun j => f₁ z * p₂ j + f₂ z * p₁ j := by
  have e : fderiv ℝ (fun w => f₁ w * f₂ w) =ᶠ[𝓝 z] fun w => f₁ w • fderiv ℝ f₂ w + f₂ w • fderiv ℝ f₁ w := by
    filter_upwards [near h₁.smooth, near h₂.smooth] with w a b using (a.mul b).fderiv
  have d1 := (near h₁.smooth).self_of_nhds
  have d2 := (near h₂.smooth).self_of_nhds
  have v1 : ∀ y, fderiv ℝ (fun w => f₁ w * f₂ w) z y = f₁ z * fderiv ℝ f₂ z y + f₂ z * fderiv ℝ f₁ z y := fun y => by
    rw [e.eq_of_nhds]; rfl
  have v2 : ∀ y, fderiv ℝ (fderiv ℝ fun w => f₁ w * f₂ w) z y y = f₁ z * fderiv ℝ (fderiv ℝ f₂) z y y +
      f₂ z * fderiv ℝ (fderiv ℝ f₁) z y y + 2 * (fderiv ℝ f₁ z y * fderiv ℝ f₂ z y) := fun y => by
    have h : fderiv ℝ (fun w => f₁ w • fderiv ℝ f₂ w + f₂ w • fderiv ℝ f₁ w) z = _ :=
      ((d1.smul (second h₂.smooth)).add (d2.smul (second h₁.smooth))).fderiv
    rw [e.fderiv_eq, h]
    change (f₁ z * fderiv ℝ (fderiv ℝ f₂) z y y + fderiv ℝ f₁ z y * fderiv ℝ f₂ z y) +
      (f₂ z * fderiv ℝ (fderiv ℝ f₁) z y y + fderiv ℝ f₂ z y * fderiv ℝ f₁ z y) = _
    ring
  refine ⟨h₁.smooth.mul h₂.smooth, ?_, fun j => by rw [v1, h₁.grad, h₂.grad]⟩
  rw [op, v1, ← h₁.val, ← h₂.val, op, op]
  simp only [v2, h₁.grad, h₂.grad, sum_add_distrib, ← mul_sum]
  ring

theorem Jet.comp (h : Jet X Y g z f v p) {φ φ' : ℝ → ℝ} {d : ℝ} (hφ : ContDiffAt ℝ 2 φ (f z))
    (h1 : ∀ᶠ t in 𝓝 (f z), HasDerivAt φ (φ' t) t) (h2 : HasDerivAt φ' d (f z)) :
    Jet X Y g z (fun w => φ (f w)) (φ' (f z) * v + d * (g * ∑ j, p j * p j)) fun j => φ' (f z) * p j := by
  have cf : ContinuousAt f z := h.smooth.continuousAt
  have e : fderiv ℝ (fun w => φ (f w)) =ᶠ[𝓝 z] fun w => φ' (f w) • fderiv ℝ f w := by
    filter_upwards [near h.smooth, cf.eventually h1] with w a b using (b.comp_hasFDerivAt w a).fderiv
  have d1 := (near h.smooth).self_of_nhds
  have v1 : ∀ y, fderiv ℝ (fun w => φ (f w)) z y = φ' (f z) * fderiv ℝ f z y := fun y => by
    rw [e.eq_of_nhds]; rfl
  have v2 : ∀ y, fderiv ℝ (fderiv ℝ fun w => φ (f w)) z y y = φ' (f z) * fderiv ℝ (fderiv ℝ f) z y y +
      d * (fderiv ℝ f z y * fderiv ℝ f z y) := fun y => by
    have h : fderiv ℝ (fun w => φ' (f w) • fderiv ℝ f w) z = _ :=
      ((h2.comp_hasFDerivAt z d1).smul (second h.smooth)).fderiv
    rw [e.fderiv_eq, h]
    change φ' (f z) * fderiv ℝ (fderiv ℝ f) z y y + (d * fderiv ℝ f z y) * fderiv ℝ f z y = _
    ring
  refine ⟨hφ.comp z h.smooth, ?_, fun j => by rw [v1, h.grad]⟩
  rw [op, v1, ← h.val, op]
  simp only [v2, h.grad, sum_add_distrib, ← mul_sum]
  ring

end abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section base
variable {ι : Type*} [Fintype ι] {w : ι → E} {g : ℝ} {x u X₂ : E}

/-- A function of the position. -/
theorem jet_pos {η : E → ℝ} (hη : ContDiff ℝ 2 η) :
    Jet ((u, X₂) : E × E) (fun j => (0, w j)) g (x, u) (fun z => η z.1) (fderiv ℝ η x u) fun _ => 0 := by
  have hf : ContDiff ℝ 2 fun z : E × E => η z.1 := hη.comp contDiff_fst
  have h1 : fderiv ℝ (fun z : E × E => η z.1) (x, u) = _ :=
    (((hη.differentiable two_ne_zero) x).hasFDerivAt.comp (x, u) hasFDerivAt_fst).fderiv
  have h2 : ∀ v : E, fderiv ℝ (fderiv ℝ fun z : E × E => η z.1) (x, u) (0, v) (0, v) = 0 := fun v => by
    rw [← slice_second hf x u v v]
    have h : (fderiv ℝ fun _ : E => η x) = fun _ => 0 := by funext w; exact (hasFDerivAt_const (η x) w).fderiv
    have h' : fderiv ℝ (fun _ : E => (0 : E →L[ℝ] ℝ)) u = 0 := (hasFDerivAt_const (0 : E →L[ℝ] ℝ) u).fderiv
    change fderiv ℝ (fderiv ℝ fun _ : E => η x) u v v = 0
    rw [h, h']; rfl
  refine ⟨hf.contDiffAt, ?_, fun j => ?_⟩
  · rw [op, h1]
    simp only [h2, sum_const_zero, mul_zero, add_zero]
    rfl
  · rw [h1]
    change fderiv ℝ η x 0 = 0
    exact map_zero _

/-- The function `⟪u, v(x)⟫`. -/
theorem jet_inner {v : E → E} (hv : ContDiff ℝ 2 v) :
    Jet ((u, X₂) : E × E) (fun j => (0, w j)) g (x, u) (fun z => ⟪z.2, v z.1⟫) (⟪u, fderiv ℝ v x u⟫ + ⟪X₂, v x⟫)
      fun j => ⟪w j, v x⟫ := by
  have hf : ContDiff ℝ 2 fun z : E × E => ⟪z.2, v z.1⟫ := contDiff_snd.inner ℝ (hv.comp contDiff_fst)
  have h1 : ∀ a b : E, fderiv ℝ (fun z : E × E => ⟪z.2, v z.1⟫) (x, u) (a, b) = ⟪u, fderiv ℝ v x a⟫ + ⟪b, v x⟫ :=
    fun a b => by
    have h : fderiv ℝ (fun z : E × E => ⟪z.2, v z.1⟫) (x, u) = _ := (HasFDerivAt.inner ℝ
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, u)))
      (((hv.differentiable two_ne_zero) x).hasFDerivAt.comp (x, u) hasFDerivAt_fst)).fderiv
    rw [h]; rfl
  have h2 : ∀ a : E, fderiv ℝ (fderiv ℝ fun z : E × E => ⟪z.2, v z.1⟫) (x, u) (0, a) (0, a) = 0 := fun a => by
    rw [← slice_second hf x u a a]
    have h0 : ∀ b, HasFDerivAt (fun b : E => ⟪b, v x⟫) (innerSL ℝ (v x)) b := fun b => by
      have : (fun b : E => ⟪b, v x⟫) = fun b => innerSL ℝ (v x) b := funext fun b => real_inner_comm _ _
      rw [this]; exact (innerSL ℝ (v x)).hasFDerivAt
    have h : (fderiv ℝ fun b : E => ⟪b, v x⟫) = fun _ => innerSL ℝ (v x) := by funext b; exact (h0 b).fderiv
    have h' : fderiv ℝ (fun _ : E => (innerSL ℝ (v x) : E →L[ℝ] ℝ)) u = 0 := (hasFDerivAt_const _ u).fderiv
    change fderiv ℝ (fderiv ℝ fun b : E => ⟪b, v x⟫) u a a = 0
    rw [h, h']; rfl
  refine ⟨hf.contDiffAt, ?_, fun j => ?_⟩
  · rw [op, h1]
    simp only [h2, sum_const_zero, mul_zero, add_zero]
  · rw [h1, map_zero, inner_zero_right, zero_add]

/-- A quadratic function `⟪u, M u⟫` of the direction, for a symmetric `M`. -/
theorem jet_quad {M : E →L[ℝ] E} (hM : ∀ v w, ⟪M v, w⟫ = ⟪v, M w⟫) :
    Jet ((u, X₂) : E × E) (fun j => (0, w j)) g (x, u) (fun z => ⟪z.2, M z.2⟫)
      (2 * ⟪M u, X₂⟫ + g * ∑ j, 2 * ⟪M (w j), w j⟫) fun j => 2 * ⟪M u, w j⟫ := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := (2 : ℝ) • (innerSL ℝ).comp M
  have hB : ∀ v w, B v w = 2 * ⟪M v, w⟫ := fun v w => rfl
  have h0 : ∀ v, HasFDerivAt (fun v : E => ⟪v, M v⟫) (B v) v := fun v => by
    have := (hasFDerivAt_id (𝕜 := ℝ) v).inner ℝ (M.hasFDerivAt (x := v))
    refine this.congr_fderiv ?_
    ext w
    rw [hB]
    change ⟪v, M w⟫ + ⟪w, M v⟫ = _
    rw [← hM, real_inner_comm (M v) w]; ring
  have hf : ContDiff ℝ 2 fun z : E × E => ⟪z.2, M z.2⟫ :=
    contDiff_snd.inner ℝ (M.contDiff.comp contDiff_snd)
  have h1 : ∀ a b : E, fderiv ℝ (fun z : E × E => ⟪z.2, M z.2⟫) (x, u) (a, b) = 2 * ⟪M u, b⟫ := fun a b => by
    have h : fderiv ℝ (fun z : E × E => ⟪z.2, M z.2⟫) (x, u) = _ :=
      ((h0 u).comp (x, u) hasFDerivAt_snd).fderiv
    rw [h]; rfl
  have h2 : ∀ a : E, fderiv ℝ (fderiv ℝ fun z : E × E => ⟪z.2, M z.2⟫) (x, u) (0, a) (0, a) = 2 * ⟪M a, a⟫ :=
    fun a => by
    rw [← slice_second hf x u a a]
    have h : (fderiv ℝ fun v : E => ⟪v, M v⟫) = fun v => B v := by funext v; exact (h0 v).fderiv
    have h' : fderiv ℝ (fun v => B v) u = B := B.hasFDerivAt.fderiv
    change fderiv ℝ (fderiv ℝ fun v : E => ⟪v, M v⟫) u a a = _
    rw [h, h', hB]
  refine ⟨hf.contDiffAt, ?_, fun j => h1 _ _⟩
  rw [op, h1]
  simp only [h2]

end base

variable [FiniteDimensional ℝ E]

/-- The drift of the direction for the exact kick and the noise `r P_V`, with `γ` the rate of the noise. -/
noncomputable def dr (V : Submodule ℝ E) (c γ : ℝ) (S u : E) : E :=
  c • (S - ⟪u, S⟫ • u) - γ • ((Module.finrank ℝ V - 2 * qd V u) • u + V.starProjection u)

/-- The noise vectors. -/
noncomputable def ns (V : Submodule ℝ E) (r : ℝ) (u : E) (j : Fin (Module.finrank ℝ E)) : E :=
  proj u ((r • V.starProjection : E →L[ℝ] E) (stdOrthonormalBasis ℝ E j))

/-- The generator with noise `r P_V` and the exact kick. -/
theorem gen_op {V : Submodule ℝ E} (c τ r : ℝ) (s : E → E) (f : E × E → ℝ) (z : Phase E) :
    gen (1 / 2) c τ s (fun _ => r • V.starProjection) f (up z) =
      op ((z.2 : E), dr V c (rate c τ r) (s z.1) z.2) (fun j => ((0 : E), ns V r z.2 j)) ((c * τ) ^ 2 / 2) f (z.1, (z.2 : E)) := by
  have e : c • proj (z.2 : E) (s z.1) + (c * τ) ^ 2 • ∑ j, quad (1 / 2) (z.2 : E)
      ((r • V.starProjection : E →L[ℝ] E) (stdOrthonormalBasis ℝ E j)) = dr V c (rate c τ r) (s z.1) z.2 := by
    have h : c • proj (z.2 : E) (s z.1) + (c * τ) ^ 2 • ∑ j, quad (1 / 2) (z.2 : E)
      ((r • V.starProjection : E →L[ℝ] E) (stdOrthonormalBasis ℝ E j)) =
        drift (1 / 2) c ((c * τ) ^ 2 / 2) (s z.1) (cov (r • V.starProjection)) (z.2 : E) := by
      rw [sum_quad (1 / 2) _ (norm_dir z.2), drift]; module
    rw [h, cov_proj, drift_proj, dr, rate]; module
  rw [← e]; rfl

end RTS.RankJet
