import RTS.Dynamics.GaussianEnergy.KdkGeneralTargets
import RTS.Dynamics.Step.RayTracer

/-!
# KDK on general targets, as one statement (paper: `prop:kdk-general`)

`phiD`, `phiK` are the two functions of `eq:phi`. `Solves` is the Poisson equation `eq:poisson` for any map `Φ` of the
phase space with a measurable first component.
-/

open MeasureTheory Module Filter
open scoped Topology

local notation "⟪" x ", " y "⟫" => inner ℝ x y

namespace RTS.KdkGeneral

open Sampler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `|P_u s|²`. -/
noncomputable def perp (u s : E) : ℝ := ‖s - ⟪u, s⟫ • u‖ ^ 2

noncomputable def phiD (H : E → E →L[ℝ] E) (s : E → E) (c : ℝ) (x u : E) : ℝ :=
  -(1 / 24) * ⟪u, H x u⟫ + c / 12 * perp u (s x)
noncomputable def phiK (H : E → E →L[ℝ] E) (s : E → E) (c : ℝ) (x u : E) : ℝ :=
  1 / 12 * ⟪u, H x u⟫ - c / 24 * perp u (s x)

theorem combination (H : E → E →L[ℝ] E) (s : E → E) (c : ℝ) (x u : E) :
    phiK H s c x u + 1 / 2 * phiD H s c x u = 1 / 16 * ⟪u, H x u⟫ := by
  rw [phiK, phiD]; ring

section poisson

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `(I - P) a = P φ - φ̄`, with `P f (x) = E_u f (Φ (x, u))`, and the integrals are finite. -/
structure Solves (Φ : Phase E → Phase E) (φ : Phase E → ℝ) (a : E → ℝ) : Prop where
  ia : ∀ x, Integrable (fun u : Dir E => a (Φ (x, u)).1) (unif E)
  iφ : ∀ x, Integrable (fun u : Dir E => φ (Φ (x, u))) (unif E)
  i0 : ∀ x, Integrable (fun u : Dir E => φ (x, u)) (unif E)
  eq : ∀ x, a x - ∫ u, a (Φ (x, u)).1 ∂unif E = ∫ u, φ (Φ (x, u)) ∂unif E - ∫ u, φ (x, u) ∂unif E

variable {Φ : Phase E → Phase E}

theorem Solves.comb {φ ψ : Phase E → ℝ} {a b : E → ℝ} (h : Solves Φ φ a) (h' : Solves Φ ψ b) (r : ℝ) :
    Solves Φ (fun z => r * φ z + ψ z) (fun x => r * a x + b x) where
  ia x := ((h.ia x).const_mul r).add (h'.ia x)
  iφ x := ((h.iφ x).const_mul r).add (h'.iφ x)
  i0 x := ((h.i0 x).const_mul r).add (h'.i0 x)
  eq x := by
    rw [integral_add ((h.ia x).const_mul r) (h'.ia x), integral_add ((h.iφ x).const_mul r) (h'.iφ x),
      integral_add ((h.i0 x).const_mul r) (h'.i0 x), integral_const_mul, integral_const_mul, integral_const_mul]
    linear_combination r * h.eq x + h'.eq x

/-- The bias of KDK is `-1/2` times the bias of DKD plus the bias of the solution for the source `uᵀHu / 16`. -/
theorem bias {H : E → E →L[ℝ] E} {s : E → E} {c : ℝ} {π : Measure E} {a b : E → ℝ}
    (hD : Solves Φ (fun z => phiD H s c z.1 z.2) a) (hH : Solves Φ (fun z => 1 / 16 * ⟪(z.2 : E), H z.1 z.2⟫) b)
    (a0 : ∫ x, a x ∂π = 0) (b0 : ∫ x, b x ∂π = 0) (ia : Integrable a π) (ib : Integrable b π) {f : E → ℝ}
    (iaf : Integrable (fun x => a x * f x) π) (ibf : Integrable (fun x => b x * f x) π) :
    let k := fun x => -(1 / 2) * a x + b x
    Solves Φ (fun z => phiK H s c z.1 z.2) k ∧ ∫ x, k x ∂π = 0 ∧
      ∫ x, k x * f x ∂π = -(1 / 2) * ∫ x, a x * f x ∂π + ∫ x, b x * f x ∂π := by
  intro k
  refine ⟨?_, ?_, ?_⟩
  · have := hD.comb hH (-(1 / 2))
    have e : (fun z : Phase E => phiK H s c z.1 z.2) =
        fun z => -(1 / 2) * phiD H s c z.1 z.2 + 1 / 16 * ⟪(z.2 : E), H z.1 z.2⟫ := by
      funext z; have := combination H s c z.1 (z.2 : E); linarith
    rw [e]; exact this
  · simp only [k]
    rw [integral_add (ia.const_mul _) ib, integral_const_mul, a0, b0]; ring
  · have e : (fun x => k x * f x) = fun x => -(1 / 2) * (a x * f x) + b x * f x := by funext x; simp only [k]; ring
    rw [e, integral_add (iaf.const_mul _) ibf, integral_const_mul]

/-- For `H = l I` the term `uᵀHu / 16` leaves the Poisson equation: zero solves it. -/
theorem drops [Nontrivial E] {H : E → E →L[ℝ] E} {l : ℝ} (hH : ∀ x, H x = l • ContinuousLinearMap.id ℝ E) :
    Solves Φ (fun z => 1 / 16 * ⟪(z.2 : E), H z.1 z.2⟫) (fun _ => 0) := by
  have e : (fun z : Phase E => 1 / 16 * ⟪(z.2 : E), H z.1 z.2⟫) = fun _ => 1 / 16 * l := by
    funext z
    rw [hH]
    change 1 / 16 * ⟪(z.2 : E), l • (z.2 : E)⟫ = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_dir]; ring
  rw [e]
  exact ⟨fun x => integrable_zero _ _ _, fun x => integrable_const _, fun x => integrable_const _, fun x => by simp⟩

end poisson

/-- `exp (-L)` with `L(x) = l/2 |x|² + ⟪b, x⟫ + c` is integrable only for `l > 0`. -/
theorem pos_of_integrable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {l c : ℝ} {b : E}
    (h : Integrable (fun x : E => Real.exp (-(l / 2 * ‖x‖ ^ 2 + ⟪b, x⟫ + c)))) : 0 < l := by
  by_contra hl
  push Not at hl
  have h2 : Integrable (fun x : E => Real.exp (-(l / 2 * ‖-x‖ ^ 2 + ⟪b, -x⟫ + c))) := h.comp_neg
  have low : ∀ x : E, 2 * Real.exp (-c) ≤ Real.exp (-(l / 2 * ‖x‖ ^ 2 + ⟪b, x⟫ + c)) +
      Real.exp (-(l / 2 * ‖-x‖ ^ 2 + ⟪b, -x⟫ + c)) := fun x => by
    rw [norm_neg, inner_neg_right]
    have q : 0 ≤ -(l / 2 * ‖x‖ ^ 2) := by nlinarith [sq_nonneg ‖x‖]
    have e1 : Real.exp (-c) * (1 + -⟪b, x⟫) ≤ Real.exp (-(l / 2 * ‖x‖ ^ 2 + ⟪b, x⟫ + c)) := by
      rw [show -(l / 2 * ‖x‖ ^ 2 + ⟪b, x⟫ + c) = -c + (-(l / 2 * ‖x‖ ^ 2) + -⟪b, x⟫) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(l / 2 * ‖x‖ ^ 2) + -⟪b, x⟫)]) (Real.exp_pos _).le
    have e2 : Real.exp (-c) * (1 + ⟪b, x⟫) ≤ Real.exp (-(l / 2 * ‖x‖ ^ 2 + -⟪b, x⟫ + c)) := by
      rw [show -(l / 2 * ‖x‖ ^ 2 + -⟪b, x⟫ + c) = -c + (-(l / 2 * ‖x‖ ^ 2) + ⟪b, x⟫) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(l / 2 * ‖x‖ ^ 2) + ⟪b, x⟫)]) (Real.exp_pos _).le
    linarith
  have ic : Integrable (fun _ : E => 2 * Real.exp (-c)) :=
    (h.add h2).mono' aestronglyMeasurable_const (.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]; exact low x)
  rw [integrable_const_iff] at ic
  rcases ic with ic | ic
  · exact absurd ic (by positivity)
  · have := ic.measure_univ_lt_top
    simp at this

/-- `prop:kdk-general`, the criterion. For `D ≥ 2` and `L` three times differentiable with gradient `g` and Hessian `H`,
`uᵀHu` is independent of `u` at every `x` exactly when `H` is a constant multiple of the identity. For integrable
`e^{-L}` the target is then an isotropic Gaussian. -/
theorem criterion [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hD : 2 ≤ finrank ℝ E) {L : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} (hL : ∀ x, HasGradientAt L (g x) x) (hg : ∀ x, HasFDerivAt g (H x) x) (dH : Differentiable ℝ H)
    (hs : ∀ x v w, ⟪H x v, w⟫ = ⟪v, H x w⟫) :
    ((∀ x, ∃ l : ℝ, ∀ u : E, ‖u‖ = 1 → ⟪u, H x u⟫ = l) ↔ ∃ l : ℝ, ∀ x, H x = l • ContinuousLinearMap.id ℝ E) ∧
      ((∃ l : ℝ, ∀ x, H x = l • ContinuousLinearMap.id ℝ E) → Integrable (fun x => Real.exp (-L x)) →
        ∃ l : ℝ, 0 < l ∧ ∃ (m : E) (c : ℝ), ∀ x, L x = l / 2 * ‖x - m‖ ^ 2 + c) := by
  have nt : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  constructor
  · constructor
    · intro h
      choose l hl using h
      have hl' : ∀ x, H x = l x • ContinuousLinearMap.id ℝ E := fun x =>
        (GeneralTargets.quadratic_const_iff (hs x) (l x)).mp (hl x)
      obtain ⟨e, he⟩ := exists_norm_eq (E := E) (zero_le_one : (0 : ℝ) ≤ 1)
      have dl : Differentiable ℝ l := by
        have : l = fun x => ⟪e, H x e⟫ := funext fun x => (hl x e he).symm
        rw [this]
        exact (differentiable_const e).inner ℝ (dH.clm_apply (differentiable_const e))
      obtain ⟨l0, h0⟩ := GeneralTargets.hessian_scalar_const (GeneralTargets.exists_orthogonal hD)
        (fun x => hl' x ▸ hg x) dl
      exact ⟨l0, fun x => by rw [hl' x, (h0 x).1]⟩
    · rintro ⟨l, hl⟩ x
      exact ⟨l, (GeneralTargets.quadratic_const_iff (hs x) l).mpr (hl x)⟩
  · rintro ⟨l, hl⟩ hi
    -- the gradient is affine
    have g1 : ∀ x, g x = l • x + g 0 := fun x => by
      have hd : ∀ y, HasFDerivAt (fun y => g y - l • y) (0 : E →L[ℝ] E) y := fun y => by
        have := (hg y).sub ((hasFDerivAt_id y).const_smul l)
        rw [hl y, sub_self] at this
        exact this
      have := is_const_of_fderiv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).fderiv) x 0
      simp only [smul_zero, sub_zero] at this
      rw [← this]; abel
    have L1 : ∀ x, L x = l / 2 * ‖x‖ ^ 2 + ⟪g 0, x⟫ + L 0 := fun x => by
      have hd : ∀ y, HasFDerivAt (fun y => L y - (l / 2 * ‖y‖ ^ 2 + ⟪g 0, y⟫)) (0 : E →L[ℝ] ℝ) y := fun y => by
        have h1 := (hL y).hasFDerivAt
        have h2 := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (l / 2)).add
          ((innerSL ℝ (g 0)).hasFDerivAt (x := y))
        refine (h1.sub h2).congr_fderiv ?_
        ext v
        have a1 : (InnerProductSpace.toDual ℝ E (g y)) v = ⟪g y, v⟫ := InnerProductSpace.toDual_apply_apply ..
        change (InnerProductSpace.toDual ℝ E (g y)) v - ((l / 2) * (2 • (innerSL ℝ y)) v + ⟪g 0, v⟫) = 0
        rw [a1, g1 y, inner_add_left, real_inner_smul_left]
        change _ - ((l / 2) * (2 • ⟪y, v⟫) + ⟪g 0, v⟫) = 0
        rw [two_nsmul]; ring
      have := is_const_of_fderiv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).fderiv) x 0
      simp only [norm_zero, inner_zero_right] at this
      linarith
    have l0 : 0 < l := pos_of_integrable (l := l) (c := L 0) (b := g 0) (hi.congr (.of_forall fun x => by
      change Real.exp (-L x) = Real.exp (-(l / 2 * ‖x‖ ^ 2 + ⟪g 0, x⟫ + L 0)); rw [L1 x]))
    refine ⟨l, l0, -(l⁻¹ • g 0), L 0 - ‖g 0‖ ^ 2 / (2 * l), fun x => ?_⟩
    rw [L1 x, sub_neg_eq_add, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm]
    field_simp; ring

end RTS.KdkGeneral
