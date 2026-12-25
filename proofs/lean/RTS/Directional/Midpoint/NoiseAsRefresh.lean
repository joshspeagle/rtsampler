import RTS.Directional.GaussianNoise.GaussianByCovariance
import RTS.Dynamics.PolarGaussian.GaussianDirectionMoments
import RTS.Directional.Midpoint.MidpointFriction

/-!
# Gradient noise as a refresh (paper: `thm:midpoint`)

The kick solves `(1 + Z/4) v' = (1 - Z/4) v + h (s + n)`. `P = (1 + Z/4)⁻¹` and `d = 2 P - 1`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.MidpointLaw

open GaussOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `P` is the inverse of `1 + Z/4`, for a symmetric, positive semidefinite `Z`. -/
structure Damp (Z P : E →L[ℝ] E) : Prop where
  sym : ∀ x y, ⟪Z x, y⟫ = ⟪x, Z y⟫
  pos : ∀ x, 0 ≤ ⟪Z x, x⟫
  inv : ∀ x, P (x + (1 / 4 : ℝ) • Z x) = x

theorem Damp.exists (Z : E →L[ℝ] E) (hs : ∀ x y, ⟪Z x, y⟫ = ⟪x, Z y⟫) (hp : ∀ x, 0 ≤ ⟪Z x, x⟫) :
    ∃ P, Damp Z P := by
  obtain ⟨N, -, h2⟩ := NoiseLimit.inverse (ContinuousLinearMap.id ℝ E + (1 / 4 : ℝ) • Z) fun x hx => by
    have := hp x
    have h0 : 0 < ‖x‖ ^ 2 := by positivity
    have e : (ContinuousLinearMap.id ℝ E + (1 / 4 : ℝ) • Z) x = x + (1 / 4 : ℝ) • Z x := rfl
    rw [e, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  exact ⟨N, hs, hp, h2⟩

variable {Z P : E →L[ℝ] E}

theorem Damp.inj (D : Damp Z P) {x : E} (h : x + (1 / 4 : ℝ) • Z x = 0) : x = 0 := by
  have := D.inv x; rw [h, map_zero] at this; exact this.symm

theorem Damp.inv' (D : Damp Z P) (x : E) : P x + (1 / 4 : ℝ) • Z (P x) = x := by
  let f : E →ₗ[ℝ] E := LinearMap.id + (1 / 4 : ℝ) • (Z : E →ₗ[ℝ] E)
  have hf : Function.Surjective f := LinearMap.surjective_of_injective
    ((injective_iff_map_eq_zero f).mpr fun x hx => D.inj (by simpa [f] using hx))
  obtain ⟨y, rfl⟩ := hf x
  have : f y = y + (1 / 4 : ℝ) • Z y := by simp [f]
  rw [this, D.inv]

theorem Damp.comm (D : Damp Z P) (x : E) : P (Z x) = Z (P x) := by
  have h1 := D.inv' (Z x)
  have h2 : Z (P x) + (1 / 4 : ℝ) • Z (Z (P x)) = Z x := by
    rw [← map_smul, ← map_add, D.inv']
  have h3 : P (Z x) - Z (P x) = 0 := D.inj (by
    rw [map_sub, smul_sub]
    calc _ = (P (Z x) + (1 / 4 : ℝ) • Z (P (Z x))) - (Z (P x) + (1 / 4 : ℝ) • Z (Z (P x))) := by abel
      _ = 0 := by rw [h1, h2, sub_self])
  exact sub_eq_zero.mp h3

theorem Damp.symP (D : Damp Z P) (x y : E) : ⟪P x, y⟫ = ⟪x, P y⟫ := by
  conv_lhs => rw [← D.inv' y]
  conv_rhs => rw [← D.inv' x]
  rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, D.sym]

/-- `‖d a‖² + ⟪Z P a, P a⟫ = ‖a‖²`: the noise that enters is the noise that the damping needs. -/
theorem Damp.balance (D : Damp Z P) (a : E) :
    ‖(2 : ℝ) • P a - a‖ ^ 2 + ⟪Z (P a), P a⟫ = ‖a‖ ^ 2 := by
  have h := D.inv' a
  have e : a = P a + (1 / 4 : ℝ) • Z (P a) := h.symm
  have e1 : (2 : ℝ) • P a - a = P a - (1 / 4 : ℝ) • Z (P a) := by
    nth_rewrite 2 [e]; module
  have e2 : ‖a‖ ^ 2 = ‖P a + (1 / 4 : ℝ) • Z (P a)‖ ^ 2 := by rw [h]
  rw [e1, e2, @norm_add_sq_real, @norm_sub_sq_real, real_inner_smul_right, real_inner_comm]
  ring

/-- The kick, solved for the new velocity. `f` is the noisy score. -/
theorem Damp.solve (D : Damp Z P) (h : ℝ) (v f w : E) :
    w + (1 / 4 : ℝ) • Z w = v - (1 / 4 : ℝ) • Z v + h • f ↔
      w = ((2 : ℝ) • P v - v) + h • P f := by
  have key : P (v - (1 / 4 : ℝ) • Z v + h • f) = ((2 : ℝ) • P v - v) + h • P f := by
    have : v - (1 / 4 : ℝ) • Z v = (2 : ℝ) • v - (v + (1 / 4 : ℝ) • Z v) := by module
    rw [map_add, map_smul, this, map_sub, map_smul, D.inv]
  constructor
  · intro e; rw [← key, ← e, D.inv]
  · intro e; rw [e, ← key, D.inv']

/-- `thm:midpoint`(i), one kick: for Gaussian score noise `n` with covariance `Z / h²`, the kick has
the law of a half kick, the partial refresh `w' = d w + (1 - d²)^{1/2} ξ` and a half kick.
`R` is the symmetric square root of `1 - d²`. -/
theorem kick_law (D : Damp Z P) {h : ℝ} (h0 : h ≠ 0) {κ : Measure E}
    (hκ : IsN κ 0 fun t => ⟪Z t, t⟫ / h ^ 2) {R : E →L[ℝ] E} (hR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫)
    (hR2 : ∀ x, R (R x) = x - ((2 : ℝ) • P ((2 : ℝ) • P x - x) - ((2 : ℝ) • P x - x))) (v s : E) :
    κ.map (fun n => ((2 : ℝ) • P v - v) + h • P (s + n)) =
      (stdGaussian E).map fun ξ => (((2 : ℝ) • P (v + (h / 2) • s) - (v + (h / 2) • s)) + R ξ) + (h / 2) • s := by
  have a1 := hκ.affine (h • P) (fun t => h • P t) (fun x t => by
    rw [show (h • P) x = h • P x from rfl, real_inner_smul_left, real_inner_smul_right, D.symP])
    (((2 : ℝ) • P v - v) + h • P s)
  have a2 := isN_std.affine R R hR
    (((2 : ℝ) • P (v + (h / 2) • s) - (v + (h / 2) • s)) + (h / 2) • s)
  have e1 : (fun n => (h • P) n + (((2 : ℝ) • P v - v) + h • P s)) =
      fun n => ((2 : ℝ) • P v - v) + h • P (s + n) := by
    funext n; rw [show (h • P) n = h • P n from rfl, map_add]; module
  have e2 : (fun ξ => R ξ + (((2 : ℝ) • P (v + (h / 2) • s) - (v + (h / 2) • s)) + (h / 2) • s)) =
      fun ξ => (((2 : ℝ) • P (v + (h / 2) • s) - (v + (h / 2) • s)) + R ξ) + (h / 2) • s := by
    funext ξ; abel
  rw [e1] at a1
  rw [e2] at a2
  refine a1.ext (a2.congr ?_ fun t => ?_)
  · simp only [map_zero, zero_add, map_add, map_smul]; module
  · have b := D.balance t
    have r : ‖R t‖ ^ 2 = ‖t‖ ^ 2 - ‖(2 : ℝ) • P t - t‖ ^ 2 := by
      have sy : ⟪(2 : ℝ) • P ((2 : ℝ) • P t - t) - ((2 : ℝ) • P t - t), t⟫ = ‖(2 : ℝ) • P t - t‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, real_inner_smul_left, D.symP]
        rw [inner_sub_right (((2 : ℝ) • P t - t)), real_inner_smul_right]
      rw [← real_inner_self_eq_norm_sq, hR, real_inner_comm, hR2, inner_sub_left, sy,
        real_inner_self_eq_norm_sq]
    rw [r, map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp
    linarith

/-- The square root in `kick_law` exists. -/
theorem Damp.exists_root (D : Damp Z P) : ∃ R : E →L[ℝ] E, (∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) ∧
    ∀ x, R (R x) = x - ((2 : ℝ) • P ((2 : ℝ) • P x - x) - ((2 : ℝ) • P x - x)) := by
  have sy : ∀ x y, ⟪(2 : ℝ) • P x - x, y⟫ = ⟪x, (2 : ℝ) • P y - y⟫ := fun x y => by
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, D.symP]
  let d : E →L[ℝ] E := (2 : ℝ) • P - ContinuousLinearMap.id ℝ E
  have hd : ∀ x, d x = (2 : ℝ) • P x - x := fun x => rfl
  have hD : ∀ x, (ContinuousLinearMap.id ℝ E - d ∘L d) x = x - d (d x) := fun x => rfl
  have sd : ∀ x y, ⟪d x, y⟫ = ⟪x, d y⟫ := fun x y => by rw [hd, hd, sy]
  obtain ⟨R, h1, h2⟩ := exists_sqrt (ContinuousLinearMap.id ℝ E - d ∘L d) (fun x y => by
      rw [hD, hD, inner_sub_left, inner_sub_right, sd, sd]) fun x => by
      have b := D.balance x
      have p := D.pos (P x)
      rw [hD, inner_sub_left, sd, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hd]
      linarith
  exact ⟨R, h1, fun x => by rw [h2]; rfl⟩

/-- `thm:midpoint`(iii) at a fixed midpoint: with an estimate `Ẑ` in place of `Z`, the refreshed
velocity `w' = d̂ w + h P̂ n` has `E⟪a, w'⟫² = ‖a‖² + E[h² ⟪P̂ a, n⟫² - ⟪Ẑ P̂ a, P̂ a⟫]`.
Here `n`, `Ẑ` and `P̂` are functions on a probability space, and `w` is an independent standard
Gaussian vector. -/
theorem estimated {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {n : Ω → E}
    {Zh Ph : Ω → E →L[ℝ] E} (D : ∀ ω, Damp (Zh ω) (Ph ω)) (hP : ∀ x, Measurable fun ω => Ph ω x)
    (hn : Measurable n) (i2 : Integrable (fun ω => ‖n ω‖ ^ 2) Q)
    (h : ℝ) (a : E) :
    ∫ z, ⟪a, ((2 : ℝ) • Ph z.1 z.2 - z.2) + h • Ph z.1 (n z.1)⟫ ^ 2 ∂(Q.prod (stdGaussian E)) =
      ‖a‖ ^ 2 + ∫ ω, (h ^ 2 * ⟪Ph ω a, n ω⟫ ^ 2 - ⟪Zh ω (Ph ω a), Ph ω a⟫) ∂Q := by
  -- measurability and bounds of the two linear forms
  have mPa : ∀ x, Measurable fun ω => Ph ω x := hP
  let A : Ω → E := fun ω => (2 : ℝ) • Ph ω a - a
  let B : Ω → ℝ := fun ω => h * ⟪Ph ω a, n ω⟫
  have mA : Measurable A := ((hP a).const_smul (2 : ℝ)).sub_const a
  have mB : Measurable B := ((hP a).inner hn).const_mul h
  have bA : ∀ ω, ‖A ω‖ ^ 2 ≤ ‖a‖ ^ 2 := fun ω => by
    have := (D ω).balance a; have := (D ω).pos (Ph ω a); simp only [A]; linarith
  have bP : ∀ ω, ‖Ph ω a‖ ≤ ‖a‖ := fun ω => by
    have h1 := (D ω).inv' a
    have h2 := (D ω).pos (Ph ω a)
    have h3 : ‖Ph ω a‖ ^ 2 ≤ ‖a‖ * ‖Ph ω a‖ := by
      refine le_trans ?_ (real_inner_le_norm a (Ph ω a))
      nth_rewrite 2 [← h1]
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; linarith
    rcases (norm_nonneg (Ph ω a)).eq_or_lt with z | z
    · rw [← z]; exact norm_nonneg a
    · nlinarith
  have iB : Integrable (fun ω => B ω ^ 2) Q := by
    refine (i2.const_mul (h ^ 2 * ‖a‖ ^ 2)).mono' (mB.pow_const 2).aestronglyMeasurable (.of_forall fun ω => ?_)
    have b1 : |⟪Ph ω a, n ω⟫| ≤ ‖a‖ * ‖n ω‖ := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (bP ω) (norm_nonneg _))
    have b2 := pow_le_pow_left₀ (abs_nonneg _) b1 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc B ω ^ 2 = h ^ 2 * |⟪Ph ω a, n ω⟫| ^ 2 := by simp only [B]; rw [mul_pow, sq_abs]
      _ ≤ h ^ 2 * (‖a‖ * ‖n ω‖) ^ 2 := mul_le_mul_of_nonneg_left b2 (sq_nonneg _)
      _ = _ := by ring
  have iA : Integrable (fun ω => ‖A ω‖ ^ 2) Q :=
    (integrable_const (‖a‖ ^ 2)).mono' (mA.norm.pow_const 2).aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact bA ω)
  have e : ∀ z : Ω × E, ⟪a, ((2 : ℝ) • Ph z.1 z.2 - z.2) + h • Ph z.1 (n z.1)⟫ = ⟪A z.1, z.2⟫ + B z.1 := fun z => by
    simp only [A, B]
    rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_sub_left,
      real_inner_smul_left, ← (D z.1).symP, ← (D z.1).symP]
  simp only [e]
  -- integrate over `w` first
  have inner_w : ∀ ω, ∫ w, (⟪A ω, w⟫ + B ω) ^ 2 ∂stdGaussian E = ‖A ω‖ ^ 2 + B ω ^ 2 := fun ω => by
    obtain ⟨g1, g2, g3⟩ := NoiseLimit.gm (A ω)
    have j1 : Integrable (fun w => ⟪A ω, w⟫ ^ 2) (stdGaussian E) := g1.integrable_sq
    have j2 : Integrable (fun w => ⟪A ω, w⟫) (stdGaussian E) := g1.integrable (by norm_num)
    have e : ∀ w, (⟪A ω, w⟫ + B ω) ^ 2 = ⟪A ω, w⟫ ^ 2 + (2 * B ω * ⟪A ω, w⟫ + B ω ^ 2) := fun w => by ring
    simp only [e]
    have s1 := integral_add j1 ((j2.const_mul (2 * B ω)).add (integrable_const (B ω ^ 2)))
    simp only [Pi.add_apply] at s1
    rw [s1, integral_add (j2.const_mul _) (integrable_const _), integral_const_mul, g2, g3]
    simp
  have mt : Measurable fun z : Ω × E => (⟪A z.1, z.2⟫ + B z.1) ^ 2 :=
    (((mA.comp measurable_fst).inner measurable_snd).add (mB.comp measurable_fst)).pow_const 2
  have it : Integrable (fun z : Ω × E => (⟪A z.1, z.2⟫ + B z.1) ^ 2) (Q.prod (stdGaussian E)) := by
    rw [integrable_prod_iff mt.aestronglyMeasurable]
    have ns : ∀ ω, ∫ w, ‖(⟪A ω, w⟫ + B ω) ^ 2‖ ∂stdGaussian E = ‖A ω‖ ^ 2 + B ω ^ 2 := fun ω => by
      rw [← inner_w ω]; exact integral_congr_ae (.of_forall fun w => Real.norm_of_nonneg (sq_nonneg _))
    refine ⟨.of_forall fun ω => ?_, ?_⟩
    · obtain ⟨g1, -, -⟩ := NoiseLimit.gm (A ω)
      exact (g1.add (memLp_const (B ω))).integrable_sq
    · simp only [ns]; exact iA.add iB
  rw [integral_prod _ it]
  simp only [inner_w]
  have e3 : ∀ ω, ‖A ω‖ ^ 2 + B ω ^ 2 = ‖a‖ ^ 2 + (h ^ 2 * ⟪Ph ω a, n ω⟫ ^ 2 - ⟪Zh ω (Ph ω a), Ph ω a⟫) := fun ω => by
    have := (D ω).balance a
    simp only [A, B]; linarith [mul_pow h ⟪Ph ω a, n ω⟫ 2]
  have i3 : Integrable (fun ω => h ^ 2 * ⟪Ph ω a, n ω⟫ ^ 2 - ⟪Zh ω (Ph ω a), Ph ω a⟫) Q := by
    refine ((iA.add iB).sub (integrable_const (‖a‖ ^ 2))).congr (.of_forall fun ω => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; rw [e3]; ring
  simp only [e3]
  rw [integral_add (integrable_const _) i3]
  simp

/-! ### The chain -/

section chain

variable (h : ℝ) (s : E → E) (P : E → E →L[ℝ] E) (κ : Kernel E E)

/-- New state from the old state `z = (x, v)` and the score noise `n` at the midpoint. -/
noncomputable def next (p : (E × E) × E) : E × E :=
  let y := p.1.1 + (h / 2) • p.1.2
  let v' := ((2 : ℝ) • P y p.1.2 - p.1.2) + h • P y (s y + p.2)
  (y + (h / 2) • v', v')

/-- Transition kernel of the mini-batch chain. The noise at the midpoint `y` has the law `κ y`. -/
noncomputable def stepK : Kernel (E × E) (E × E) :=
  (Kernel.id ×ₖ κ.comap (fun z : E × E => z.1 + (h / 2) • z.2) (by fun_prop)).map (next h s P)

variable {h s P κ}

theorem measurable_next (hs : Measurable s) (hP : Measurable fun p : E × E => P p.1 p.2) :
    Measurable (next h s P) := by
  have my : Measurable fun p : (E × E) × E => p.1.1 + (h / 2) • p.1.2 := by fun_prop
  have m1 : Measurable fun p : (E × E) × E => P (p.1.1 + (h / 2) • p.1.2) p.1.2 :=
    hP.comp (my.prodMk (by fun_prop))
  have m2 : Measurable fun p : (E × E) × E => P (p.1.1 + (h / 2) • p.1.2) (s (p.1.1 + (h / 2) • p.1.2) + p.2) :=
    hP.comp (my.prodMk ((hs.comp my).add measurable_snd))
  unfold next
  fun_prop

theorem stepK_apply [IsMarkovKernel κ] (hs : Measurable s) (hP : Measurable fun p : E × E => P p.1 p.2)
    (z : E × E) : stepK h s P κ z = (κ (z.1 + (h / 2) • z.2)).map fun n => next h s P (z, n) := by
  rw [stepK, Kernel.map_apply _ (measurable_next hs hP), Kernel.prod_apply, Kernel.id_apply,
    Kernel.comap_apply, Measure.dirac_prod, Measure.map_map (measurable_next hs hP) (by fun_prop)]
  rfl

/-- `thm:midpoint`(i), every target: from every state the mini-batch step has the law of a
full-gradient step with a partial refresh between two half kicks. `R y` is the symmetric square root
of `1 - d(y)²`. So the two chains have the same law. -/
theorem step_law [IsMarkovKernel κ] (h0 : h ≠ 0) (hs : Measurable s)
    (hP : Measurable fun p : E × E => P p.1 p.2) {Z R : E → E →L[ℝ] E} (D : ∀ y, Damp (Z y) (P y))
    (hκ : ∀ y, IsN (κ y) 0 fun t => ⟪Z y t, t⟫ / h ^ 2) (hR : ∀ y a b, ⟪R y a, b⟫ = ⟪a, R y b⟫)
    (hR2 : ∀ y a, R y (R y a) = a - ((2 : ℝ) • P y ((2 : ℝ) • P y a - a) - ((2 : ℝ) • P y a - a)))
    (z : E × E) : stepK h s P κ z = (stdGaussian E).map fun ξ =>
      let y := z.1 + (h / 2) • z.2
      let w := z.2 + (h / 2) • s y
      let w' := ((2 : ℝ) • P y w - w) + R y ξ
      let v' := w' + (h / 2) • s y
      (y + (h / 2) • v', v') := by
  have k := kick_law (D (z.1 + (h / 2) • z.2)) h0 (hκ _) (hR _) (hR2 _) z.2 (s (z.1 + (h / 2) • z.2))
  let g : E → E × E := fun v' => (z.1 + (h / 2) • z.2 + (h / 2) • v', v')
  have mg : Measurable g := by fun_prop
  have k2 := congrArg (Measure.map g) k
  rw [Measure.map_map mg (by fun_prop), Measure.map_map mg (by fun_prop)] at k2
  rw [stepK_apply hs hP]
  exact k2

/-- Gaussian target with precision `H` and mean `m`: position with covariance `K = H⁻¹` and
independent velocity with covariance `M = (1 - h² H / 4)⁻¹`. In the variables `y = x + (h/2) v`,
`w = v - (h/2) H (y - m)` the two parts are independent, and `w` is standard Gaussian. -/
theorem split {H K M : E →L[ℝ] E} (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (sK : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫)
    (sM : ∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫) (KH : ∀ x, K (H x) = x) (HK : ∀ x, H (K x) = x)
    (MH : ∀ x, M x = x + (h ^ 2 / 4) • M (H x)) (c : ∀ x, M (H x) = H (M x)) {m : E}
    {μ ν η : Measure E} (hμ : IsN μ m fun t => ⟪K t, t⟫) (hν : IsN ν 0 fun t => ⟪M t, t⟫)
    (hη : IsN η m fun t => ⟪K (M t), t⟫) :
    μ.prod ν = (η.prod (stdGaussian E)).map fun p =>
      (p.1 - (h / 2) • (p.2 + (h / 2) • H (p.1 - m)), p.2 + (h / 2) • H (p.1 - m)) := by
  have := hμ.prob; have := hν.prob; have := hη.prob
  have : IsProbabilityMeasure ((η.prod (stdGaussian E)).map fun p =>
      (p.1 - (h / 2) • (p.2 + (h / 2) • H (p.1 - m)), p.2 + (h / 2) • H (p.1 - m))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine ext_pair fun a b => ?_
  rw [prod_cf hμ hν, integral_map (by fun_prop) (by fun_prop)]
  obtain ⟨c', hc⟩ : ∃ c', c' = b - (h / 2) • a := ⟨_, rfl⟩
  have hb : b = c' + (h / 2) • a := by rw [hc]; abel
  have e : ∀ p : E × E, Complex.exp ((⟪p.1 - (h / 2) • (p.2 + (h / 2) • H (p.1 - m)), a⟫ +
      ⟪p.2 + (h / 2) • H (p.1 - m), b⟫ : ℝ) * Complex.I) =
      Complex.exp ((⟪p.1, a + (h / 2) • H c'⟫ + ⟪p.2, c'⟫ : ℝ) * Complex.I) *
        Complex.exp ((-(h / 2 * ⟪m, H c'⟫) : ℝ) * Complex.I) := fun p => by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 3
    rw [hb]
    simp only [inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      map_sub, sH]
    ring
  simp only [e]
  rw [integral_mul_const, prod_cf hη isN_std, ← Complex.exp_add]
  congr 1
  have key : ⟪K (M (a + (h / 2) • H c')), a + (h / 2) • H c'⟫ + ‖c'‖ ^ 2 = ⟪K a, a⟫ + ⟪M b, b⟫ := by
    have e1 : K (M (a + (h / 2) • H c')) = K a + (h ^ 2 / 4) • M a + (h / 2) • M c' := by
      rw [map_add, map_smul, map_add, map_smul, c c', KH]
      congr 1
      nth_rewrite 1 [MH a]
      rw [map_add, map_smul, c, KH]
    have e2 : ⟪K a, H c'⟫ = ⟪a, c'⟫ := by rw [← sH, HK]
    have e3 : ⟪M a, H c'⟫ = ⟪M (H a), c'⟫ := by rw [← sH, c]
    have e4 : ⟪M a, c'⟫ = ⟪a, c'⟫ + h ^ 2 / 4 * ⟪M (H a), c'⟫ := by
      nth_rewrite 1 [MH a]; rw [inner_add_left, real_inner_smul_left]
    have e5 : ⟪M c', H c'⟫ = ⟪M (H c'), c'⟫ := by rw [← sH, c]
    have e6 : ⟪M c', c'⟫ = ‖c'‖ ^ 2 + h ^ 2 / 4 * ⟪M (H c'), c'⟫ := by
      nth_rewrite 1 [MH c']; rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have e7 : ⟪M c', a⟫ = ⟪M a, c'⟫ := by rw [sM, real_inner_comm]
    rw [e1, hb]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, map_add,
      map_smul, e2, e3, e5, e7]
    linear_combination (-1 : ℝ) * e6 - h / 2 * e4
  have key' := congrArg (fun r : ℝ => (r : ℂ)) key
  push_cast at key' ⊢
  rw [inner_add_right, real_inner_smul_right, inner_zero_left, inner_zero_left]
  push_cast
  linear_combination (1 / 2 : ℂ) * key'

/-- `thm:midpoint`(i), Gaussian target: the law `N(m, H⁻¹) ⊗ N(0, M)` is invariant for the
mini-batch chain, for every state-dependent `Z`. -/
theorem invariant [IsMarkovKernel κ] (h0 : h ≠ 0) {H K M : E →L[ℝ] E} {m : E} (hsm : ∀ y, s y = -H (y - m))
    (hP : Measurable fun p : E × E => P p.1 p.2) {Z : E → E →L[ℝ] E} (D : ∀ y, Damp (Z y) (P y))
    (hκ : ∀ y, IsN (κ y) 0 fun t => ⟪Z y t, t⟫ / h ^ 2)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (sK : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫)
    (sM : ∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫) (KH : ∀ x, K (H x) = x) (HK : ∀ x, H (K x) = x)
    (MH : ∀ x, M x = x + (h ^ 2 / 4) • M (H x)) (c : ∀ x, M (H x) = H (M x))
    {μ ν η : Measure E} (hμ : IsN μ m fun t => ⟪K t, t⟫) (hν : IsN ν 0 fun t => ⟪M t, t⟫)
    (hη : IsN η m fun t => ⟪K (M t), t⟫) : (μ.prod ν).bind (stepK h s P κ) = μ.prod ν := by
  have := hμ.prob; have := hν.prob; have := hη.prob
  have hs : Measurable s := by rw [funext hsm]; fun_prop
  let T : E × E → E × E := fun p =>
    (p.1 - (h / 2) • (p.2 + (h / 2) • H (p.1 - m)), p.2 + (h / 2) • H (p.1 - m))
  let T' : E × E → E × E := fun p => (p.1 + (h / 2) • (p.2 + (h / 2) • s p.1), p.2 + (h / 2) • s p.1)
  have mT : Measurable T := by fun_prop
  have mT' : Measurable T' := by fun_prop
  have hsp : μ.prod ν = (η.prod (stdGaussian E)).map T := split sH sK sM KH HK MH c hμ hν hη
  -- the refreshed velocity is standard Gaussian at every midpoint
  have fresh : ∀ y, ((stdGaussian E).prod (κ y)).map (fun q => ((2 : ℝ) • P y q.1 - q.1) + h • P y q.2) =
      stdGaussian E := fun y => by
    have a1 := isN_std.affine ((2 : ℝ) • P y - ContinuousLinearMap.id ℝ E) (fun t => (2 : ℝ) • P y t - t)
      (fun x t => by
        rw [show ((2 : ℝ) • P y - ContinuousLinearMap.id ℝ E) x = (2 : ℝ) • P y x - x from rfl,
          inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, (D y).symP]) 0
    have a2 := (hκ y).affine (h • P y) (fun t => h • P y t) (fun x t => by
      rw [show (h • P y) x = h • P y x from rfl, real_inner_smul_left, real_inner_smul_right, (D y).symP]) 0
    have a3 := a1.add a2
    rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)] at a3
    have e : ((fun z : E × E => z.1 + z.2) ∘ Prod.map
        (fun x => ((2 : ℝ) • P y - ContinuousLinearMap.id ℝ E) x + 0) fun x => (h • P y) x + 0) =
        fun q => ((2 : ℝ) • P y q.1 - q.1) + h • P y q.2 := by
      funext q
      simp only [Function.comp_apply, Prod.map, add_zero]; rfl
    rw [e] at a3
    refine a3.ext (isN_std.congr (by simp) fun t => ?_)
    rw [← (D y).balance t, map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp
  -- one step
  have one : (μ.prod ν).bind (stepK h s P κ) = (η.prod (stdGaussian E)).map T' := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable, hsp, lintegral_map
      hf.lintegral_kernel mT, lintegral_map hf mT']
    rw [lintegral_prod (fun a => ∫⁻ b, f b ∂(stepK h s P κ) (T a)) (hf.lintegral_kernel.comp mT).aemeasurable,
      lintegral_prod (fun a => f (T' a)) (hf.comp mT').aemeasurable]
    refine lintegral_congr fun y => ?_
    let g : E → ℝ≥0∞ := fun w => f (T' (y, w))
    have mg : Measurable g := hf.comp (mT'.comp (by fun_prop))
    have e1 : ∀ w, ∫⁻ z, f z ∂(stepK h s P κ (T (y, w))) =
        ∫⁻ n, g (((2 : ℝ) • P y w - w) + h • P y n) ∂κ y := fun w => by
      have ey : (T (y, w)).1 + (h / 2) • (T (y, w)).2 = y := by simp [T]
      rw [stepK_apply hs hP, ey, lintegral_map hf (by
        exact (measurable_next hs hP).comp (by fun_prop))]
      refine lintegral_congr fun n => ?_
      simp only [g, T', next]
      rw [ey]
      have ev : ((2 : ℝ) • P y (T (y, w)).2 - (T (y, w)).2) + h • P y (s y + n) =
          ((2 : ℝ) • P y w - w) + h • P y n + (h / 2) • s y := by
        have : (T (y, w)).2 = w - (h / 2) • s y := by simp only [T]; rw [hsm]; module
        rw [this, map_sub, map_smul, map_add]; module
      rw [ev]
    simp only [e1]
    let j : E × E → E := fun q => ((2 : ℝ) • P y q.1 - q.1) + h • P y q.2
    have mj : Measurable j := by fun_prop
    have e2 : ∫⁻ w, ∫⁻ n, g (j (w, n)) ∂κ y ∂stdGaussian E = ∫⁻ q, g (j q) ∂((stdGaussian E).prod (κ y)) :=
      (lintegral_prod (fun q => g (j q)) (mg.comp mj).aemeasurable).symm
    have e3 : ∫⁻ q, g (j q) ∂((stdGaussian E).prod (κ y)) = ∫⁻ w, g w ∂stdGaussian E := by
      rw [← lintegral_map mg mj, fresh]
    exact e2.trans e3
  -- the image is the old law with the velocity reversed
  have neg_std : (stdGaussian E).map (fun x => -x) = stdGaussian E := ChiMoments.neg_law
  have flip : (η.prod (stdGaussian E)).map T' = (μ.prod ν).map fun z => (z.1, -z.2) := by
    have e : η.prod (stdGaussian E) = (η.prod (stdGaussian E)).map (Prod.map id fun x => -x) := by
      rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), neg_std, Measure.map_id]
    rw [hsp, Measure.map_map (by fun_prop) mT]
    conv_lhs => rw [e]
    rw [Measure.map_map mT' (by fun_prop)]
    congr 1
    funext p
    simp only [T, T', Function.comp_apply, Prod.map, id, hsm]
    ext <;> simp only <;> module
  have nν : ν.map (fun x => -x) = ν := by
    have a := hν.affine (-ContinuousLinearMap.id ℝ E) (fun t => -t) (fun x t => by simp) 0
    have e : (fun x => (-ContinuousLinearMap.id ℝ E) x + 0) = fun x : E => -x := by funext x; simp
    rw [e] at a
    exact a.ext (hν.congr (by simp) fun t => by simp)
  have e3 : (μ.prod ν).map (fun z => (z.1, -z.2)) = μ.prod ν := by
    have := Measure.map_prod_map μ ν (f := id) (g := fun x : E => -x) (by fun_prop) (by fun_prop)
    rw [Measure.map_id, nν] at this
    exact this.symm
  rw [one, flip, e3]

/-- `thm:midpoint`(i), Gaussian target, with the step condition `h² λ_max(H) < 4`: the target
`N(m, H⁻¹)` is the position marginal of an invariant law, for every `Z(y)`. -/
theorem invariant_exists [IsMarkovKernel κ] (h0 : h ≠ 0) {H : E →L[ℝ] E} {m : E}
    (hsm : ∀ y, s y = -H (y - m)) (hP : Measurable fun p : E × E => P p.1 p.2) {Z : E → E →L[ℝ] E}
    (D : ∀ y, Damp (Z y) (P y)) (hκ : ∀ y, IsN (κ y) 0 fun t => ⟪Z y t, t⟫ / h ^ 2)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (pH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫)
    (lH : ∀ x, x ≠ 0 → h ^ 2 * ⟪H x, x⟫ < 4 * ‖x‖ ^ 2) :
    ∃ (K : E →L[ℝ] E) (μ ν : Measure E), (∀ x, H (K x) = x) ∧ IsN μ m (fun t => ⟪K t, t⟫) ∧
      IsProbabilityMeasure ν ∧ (μ.prod ν).bind (stepK h s P κ) = μ.prod ν ∧
      ((μ.prod ν).map Prod.fst) = μ := by
  obtain ⟨K, HK, KH⟩ := NoiseLimit.inverse H pH
  let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (h ^ 2 / 4) • H
  have hA : ∀ x, A x = x - (h ^ 2 / 4) • H x := fun x => rfl
  obtain ⟨M, AM, MA⟩ := NoiseLimit.inverse A fun x hx => by
    have := lH x hx
    rw [hA, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; linarith
  have symInv : ∀ B N : E →L[ℝ] E, (∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫) → (∀ x, B (N x) = x) →
      ∀ x y, ⟪N x, y⟫ = ⟪x, N y⟫ := fun B N sB h1 x y => by
    conv_lhs => rw [← h1 y]
    rw [← sB, h1]
  have sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫ := fun x y => by
    rw [hA, hA, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, sH]
  have sK := symInv H K sH HK
  have sM := symInv A M sA AM
  have MH : ∀ x, M x = x + (h ^ 2 / 4) • M (H x) := fun x => by
    have := MA x
    rw [hA, map_sub, map_smul] at this
    exact sub_eq_iff_eq_add.mp this
  have comm : ∀ x, M (H x) = H (M x) := fun x => by
    have e : A (H (M x)) = H (A (M x)) := by simp only [hA, map_sub, map_smul]
    rw [← MA (H (M x)), e, AM]
  have posInv : ∀ B N : E →L[ℝ] E, (∀ x, x ≠ 0 → 0 < ⟪B x, x⟫) → (∀ x, B (N x) = x) →
      ∀ x, 0 ≤ ⟪N x, x⟫ := fun B N pB h1 x => by
    rcases eq_or_ne (N x) 0 with e | e
    · rw [e, inner_zero_left]
    · have := pB _ e
      rw [h1, real_inner_comm] at this; exact this.le
  have pK := posInv H K pH HK
  have pM := posInv A M (fun x hx => by
    have := lH x hx
    rw [hA, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; linarith) AM
  -- `K M = K + (h²/4) M`
  have KM : ∀ x, K (M x) = K x + (h ^ 2 / 4) • M x := fun x => by
    nth_rewrite 1 [MH x]; rw [map_add, map_smul, comm, KH]
  obtain ⟨μ, hμ⟩ := exists_isN m K sK pK
  obtain ⟨ν, hν⟩ := exists_isN 0 M sM pM
  obtain ⟨η, hη⟩ := exists_isN m (K ∘L M) (fun x y => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, KM, KM, inner_add_left,
        inner_add_right, real_inner_smul_left, real_inner_smul_right, sK, sM]) fun x => by
      rw [ContinuousLinearMap.comp_apply, KM, inner_add_left, real_inner_smul_left]
      have := pK x; have := pM x; positivity
  have := hμ.prob; have := hν.prob
  exact ⟨K, μ, ν, HK, hμ, hν.prob, invariant h0 hsm hP D hκ sH sK sM KH HK MH comm hμ hν hη,
    by rw [Measure.map_fst_prod]; simp⟩

end chain

/-! ### Cost of a linear function -/

/-- If `Var X_k → v` and `E Y_k² → 0`, then `Var (X_k + Y_k) → v`. -/
theorem variance_add_limit {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {X Y : ℕ → Ω → ℝ} (hX : ∀ k, MemLp (X k) 2 Q) (hY : ∀ k, MemLp (Y k) 2 Q) {v : ℝ}
    (h1 : Tendsto (fun k => Var[X k; Q]) atTop (𝓝 v)) {e : ℕ → ℝ} (h2 : ∀ k, ∫ ω, Y k ω ^ 2 ∂Q ≤ e k)
    (h3 : Tendsto e atTop (𝓝 0)) : Tendsto (fun k => Var[fun ω => X k ω + Y k ω; Q]) atTop (𝓝 v) := by
  have e0 : ∀ k, 0 ≤ e k := fun k => (integral_nonneg fun ω => sq_nonneg (Y k ω)).trans (h2 k)
  have hv : ∀ k, Var[Y k; Q] ≤ e k := fun k => by
    rw [variance_eq_sub (hY k)]
    have : ∫ ω, (Y k ^ 2) ω ∂Q = ∫ ω, Y k ω ^ 2 ∂Q := rfl
    rw [this]; linarith [sq_nonneg (∫ ω, Y k ω ∂Q), h2 k]
  have key : ∀ k, |Var[fun ω => X k ω + Y k ω; Q] - Var[X k; Q]| ≤ √(e k) * Var[X k; Q] + √(e k) + e k := fun k => by
    have a1 : Var[fun ω => X k ω + Y k ω; Q] = Var[X k; Q] + 2 * cov[X k, Y k; Q] + Var[Y k; Q] :=
      variance_add (hX k) (hY k)
    have v0 := variance_nonneg (X k) Q
    have w0 := variance_nonneg (Y k) Q
    have s0 := Real.sqrt_nonneg (e k)
    have ss := Real.mul_self_sqrt (e0 k)
    have cs : (cov[X k, Y k; Q]) ^ 2 ≤ Var[X k; Q] * Var[Y k; Q] := by
      -- the quadratic form is nonnegative in every direction
      have q : ∀ t : ℝ, 0 ≤ t * t * Var[X k; Q] + 2 * t * cov[X k, Y k; Q] + Var[Y k; Q] := fun t => by
        have b := variance_nonneg (fun ω => t * X k ω + Y k ω) Q
        have b1 : Var[fun ω => t * X k ω + Y k ω; Q] =
            Var[fun ω => t * X k ω; Q] + 2 * cov[fun ω => t * X k ω, Y k; Q] + Var[Y k; Q] :=
          variance_add ((hX k).const_mul t) (hY k)
        rw [b1, variance_const_mul, covariance_const_mul_left] at b
        linarith
      have := discrim_le_zero (a := Var[X k; Q]) (b := 2 * cov[X k, Y k; Q]) (c := Var[Y k; Q])
        fun t => by have := q t; linarith
      rw [discrim] at this; nlinarith
    have c1 : |2 * cov[X k, Y k; Q]| ≤ √(e k) * Var[X k; Q] + √(e k) := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have := mul_le_mul_of_nonneg_left (hv k) v0
      nlinarith [sq_nonneg (Var[X k; Q] - 1), mul_nonneg s0 s0, mul_nonneg (e0 k) (sq_nonneg (Var[X k; Q] - 1))]
    rw [a1, abs_le]
    have := abs_le.mp c1
    constructor <;> linarith [hv k]
  have se : Tendsto (fun k => √(e k)) atTop (𝓝 0) := by simpa using h3.sqrt
  have hb : Tendsto (fun k => √(e k) * Var[X k; Q] + √(e k) + e k) atTop (𝓝 0) := by
    simpa using ((se.mul h1).add se).add h3
  have h4 : Tendsto (fun k => Var[fun ω => X k ω + Y k ω; Q] - Var[X k; Q]) atTop (𝓝 0) :=
    squeeze_zero_norm key hb
  simpa using h4.add h1

/-- `thm:midpoint`(ii): `K` midpoints satisfy `K Cov(ȳ_K) → H⁻¹ Σ H⁻¹`, for every `h ≠ 0`, in any run
whose positions and velocities have bounded second moments. `G = H⁻¹`. The noise is uncorrelated
across steps with covariance `Σ`. -/
theorem average_limit {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {Z H G Sg : E →L[ℝ] E} (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (HG : ∀ x, H (G x) = x) {h : ℝ} (h0 : h ≠ 0)
    {m : E} {x v y n : ℕ → Ω → E}
    (hy : ∀ k ω, y k ω = x k ω + (h / 2) • v k ω)
    (hv : ∀ k ω, v (k + 1) ω + (4⁻¹ : ℝ) • Z (v (k + 1) ω) =
      v k ω - (4⁻¹ : ℝ) • Z (v k ω) + h • (n k ω - H (y k ω - m)))
    (hx : ∀ k ω, x (k + 1) ω = x k ω + (h / 2) • (v k ω + v (k + 1) ω))
    (Lx : ∀ k, MemLp (x k) 2 Q) (Lv : ∀ k, MemLp (v k) 2 Q) (Ln : ∀ k, MemLp (n k) 2 Q) {C : ℝ}
    (Bx : ∀ k, ∫ ω, ‖x k ω‖ ^ 2 ∂Q ≤ C) (Bv : ∀ k, ∫ ω, ‖v k ω‖ ^ 2 ∂Q ≤ C)
    (n0 : ∀ k a, ∫ ω, ⟪a, n k ω⟫ ∂Q = 0) (n1 : ∀ k a, ∫ ω, ⟪a, n k ω⟫ ^ 2 ∂Q = ⟪Sg a, a⟫)
    (n2 : ∀ j k a, j ≠ k → ∫ ω, ⟪a, n j ω⟫ * ⟪a, n k ω⟫ ∂Q = 0) (a : E) :
    Tendsto (fun K : ℕ => K * Var[fun ω => ⟪a, (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, y k ω⟫; Q]) atTop
      (𝓝 ⟪Sg (G a), G a⟫) := by
  obtain ⟨b, hb⟩ : ∃ b, b = G a := ⟨_, rfl⟩
  rw [← hb]
  have ab : ∀ z, ⟪a, z⟫ = ⟪b, H z⟫ := fun z => by rw [← sH, hb, HG]
  -- boundary terms
  let r : ℕ → Ω → E := fun K ω => v K ω - v 0 ω + (2 * h)⁻¹ • Z (x K ω - x 0 ω)
  let X : ℕ → Ω → ℝ := fun K ω => (√K)⁻¹ * ∑ k ∈ Finset.range K, ⟪b, n k ω⟫
  let Y : ℕ → Ω → ℝ := fun K ω => -((√K)⁻¹ * h⁻¹) * ⟪b, r K ω⟫
  have Lin : ∀ {f : Ω → E}, MemLp f 2 Q → ∀ c : E, MemLp (fun ω => ⟪c, f ω⟫) 2 Q := fun hf c =>
    hf.const_inner c
  have Lr : ∀ K, MemLp (r K) 2 Q := fun K =>
    ((Lv K).sub (Lv 0)).add ((Z.comp_memLp' ((Lx K).sub (Lx 0))).const_smul (2 * h)⁻¹)
  have LX : ∀ K, MemLp (X K) 2 Q := fun K => (memLp_finsetSum _ fun k _ => Lin (Ln k) b).const_mul _
  have LY : ∀ K, MemLp (Y K) 2 Q := fun K => (Lin (Lr K) b).const_mul _
  -- the noise part has a constant variance
  have vX : ∀ K : ℕ, 0 < K → Var[X K; Q] = ⟪Sg b, b⟫ := fun K hK => by
    have K0 : (0:ℝ) < K := by exact_mod_cast hK
    have mean : ∫ ω, X K ω ∂Q = 0 := by
      simp only [X]
      rw [integral_const_mul, integral_finsetSum _ fun k _ => (Lin (Ln k) b).integrable (by norm_num)]
      simp [n0]
    have ij : ∀ j k, Integrable (fun ω => ⟪b, n j ω⟫ * ⟪b, n k ω⟫) Q := fun j k =>
      (Lin (Ln j) b).integrable_mul (Lin (Ln k) b)
    rw [variance_eq_sub (LX K), mean]
    have e : ∀ ω, (X K ^ 2) ω = (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K, ⟪b, n j ω⟫ * ⟪b, n k ω⟫ :=
      fun ω => by
        simp only [X, Pi.pow_apply]
        rw [mul_pow, inv_pow, Real.sq_sqrt K0.le, sq, Finset.sum_mul_sum]
    simp only [e]
    rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => ij j k]
    have e2 : ∀ j ∈ Finset.range K, ∫ ω, ∑ k ∈ Finset.range K, ⟪b, n j ω⟫ * ⟪b, n k ω⟫ ∂Q = ⟪Sg b, b⟫ :=
      fun j hj => by
        rw [integral_finsetSum _ fun k _ => ij j k, Finset.sum_eq_single_of_mem j hj fun k _ hk =>
          n2 j k b hk.symm]
        rw [← n1 j b]; exact integral_congr_ae (.of_forall fun ω => by simp only [sq])
    rw [Finset.sum_congr rfl e2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp; ring
  -- the boundary part vanishes
  obtain ⟨B, hB⟩ : ∃ B, ∀ K, ∫ ω, ⟪b, r K ω⟫ ^ 2 ∂Q ≤ B := by
    refine ⟨4 * ‖b‖ ^ 2 * (C + C) + 4 * ((2 * h)⁻¹) ^ 2 * (‖b‖ * ‖Z‖) ^ 2 * (C + C), fun K => ?_⟩
    have i1 := fun k => (Lv k).integrable_norm_pow (p := 2) (by norm_num)
    have i2 := fun k => (Lx k).integrable_norm_pow (p := 2) (by norm_num)
    have pt : ∀ ω, ⟪b, r K ω⟫ ^ 2 ≤ 4 * ‖b‖ ^ 2 * (‖v K ω‖ ^ 2 + ‖v 0 ω‖ ^ 2) +
        4 * ((2 * h)⁻¹) ^ 2 * (‖b‖ * ‖Z‖) ^ 2 * (‖x K ω‖ ^ 2 + ‖x 0 ω‖ ^ 2) := fun ω => by
      have s : ∀ c d : E, ⟪c, d⟫ ^ 2 ≤ (‖c‖ * ‖d‖) ^ 2 := fun c d => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm c d) 2
      have sZ : ∀ d : E, ⟪b, Z d⟫ ^ 2 ≤ (‖b‖ * ‖Z‖) ^ 2 * ‖d‖ ^ 2 := fun d => (s b (Z d)).trans (by
        rw [← mul_pow, mul_assoc]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (Z.le_opNorm d) (norm_nonneg _)) 2)
      have h1 := s b (v K ω)
      have h2 := s b (v 0 ω)
      have h3 := sZ (x K ω)
      have h4 := sZ (x 0 ω)
      rw [mul_pow] at h1 h2
      have e : ⟪b, r K ω⟫ = ⟪b, v K ω⟫ - ⟪b, v 0 ω⟫ + (2 * h)⁻¹ * (⟪b, Z (x K ω)⟫ - ⟪b, Z (x 0 ω)⟫) := by
        simp only [r]; rw [inner_add_right, inner_sub_right, real_inner_smul_right, map_sub, inner_sub_right]
      rw [e]
      generalize ⟪b, v K ω⟫ = p1 at *
      generalize ⟪b, v 0 ω⟫ = p2 at *
      generalize ⟪b, Z (x K ω)⟫ = p3 at *
      generalize ⟪b, Z (x 0 ω)⟫ = p4 at *
      generalize (2 * h)⁻¹ = c
      calc (p1 - p2 + c * (p3 - p4)) ^ 2 ≤ 4 * (p1 ^ 2 + p2 ^ 2) + 4 * c ^ 2 * (p3 ^ 2 + p4 ^ 2) := by
            nlinarith [sq_nonneg (p1 + p2), sq_nonneg (c * (p3 + p4)), sq_nonneg (p1 - p2 - c * (p3 - p4))]
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by positivity : 0 ≤ 4 * c ^ 2)
            linarith
    refine (integral_mono (Lin (Lr K) b).integrable_sq ((((i1 K).add (i1 0)).const_mul _).add
      (((i2 K).add (i2 0)).const_mul _)) pt).trans ?_
    simp only [Pi.add_apply]
    have s1 := integral_add (((i1 K).add (i1 0)).const_mul (4 * ‖b‖ ^ 2))
      (((i2 K).add (i2 0)).const_mul (4 * ((2 * h)⁻¹) ^ 2 * (‖b‖ * ‖Z‖) ^ 2))
    simp only [Pi.add_apply] at s1
    rw [s1, integral_const_mul, integral_const_mul, integral_add (i1 K) (i1 0), integral_add (i2 K) (i2 0)]
    have := Bx K; have := Bx 0; have := Bv K; have := Bv 0
    gcongr
  have eY : ∀ K : ℕ, ∫ ω, Y K ω ^ 2 ∂Q ≤ (K : ℝ)⁻¹ * (h⁻¹ ^ 2 * B) := fun K => by
    have e : ∀ ω, Y K ω ^ 2 = ((K : ℝ)⁻¹ * h⁻¹ ^ 2) * ⟪b, r K ω⟫ ^ 2 := fun ω => by
      simp only [Y]
      rw [mul_pow, neg_sq, mul_pow, inv_pow (√(K:ℝ)), Real.sq_sqrt (Nat.cast_nonneg K)]
    simp only [e]
    rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB K) (by positivity)) (by positivity)
  have lim := variance_add_limit LX LY (v := ⟪Sg b, b⟫)
    (tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop 0] with K hK using (vX K hK).symm)) eY
    (by have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (h⁻¹ ^ 2 * B); rwa [zero_mul] at this)
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have K0 : (0:ℝ) < K := by exact_mod_cast hK
  have s0 : √(K:ℝ) ≠ 0 := by positivity
  have ss : √(K:ℝ) * √(K:ℝ) = K := Real.mul_self_sqrt K0.le
  have e : ∀ ω, X K ω + Y K ω = √K * ⟪a, (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, y k ω⟫ - √K * ⟪a, m⟫ := fun ω => by
    have av := Midpoint.average_error (Z : E →ₗ[ℝ] E) (H : E →ₗ[ℝ] E) h0 (x := fun k => x k ω)
      (v := fun k => v k ω) (y := fun k => y k ω) (e := fun k => n k ω) m (fun k => hv k ω)
      (fun k => hx k ω) K
    have av2 := congrArg (fun z => ⟪b, z⟫) av
    simp only [ContinuousLinearMap.coe_coe, inner_sub_right, real_inner_smul_right] at av2
    rw [← ab, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, inner_sub_right,
      inner_sum] at av2
    have e1 : ⟪a, K • m⟫ = K * ⟪a, m⟫ := by rw [← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_right]
    have e2 : ⟪b, r K ω⟫ = ⟪b, v K ω - v 0 ω + (2 * h)⁻¹ • Z (x K ω - x 0 ω)⟫ := rfl
    rw [e1] at av2
    simp only [X, Y]
    rw [e2, real_inner_smul_right, inner_sum]
    have e3 : ∑ k ∈ Finset.range K, ⟪b, n k ω⟫ - h⁻¹ * ⟪b, v K ω - v 0 ω + (2 * h)⁻¹ • Z (x K ω - x 0 ω)⟫ =
        ∑ k ∈ Finset.range K, ⟪a, y k ω⟫ - K * ⟪a, m⟫ := by
      have := congrArg (fun z => h⁻¹ * z) av2
      simp only [mul_sub] at this
      rw [inner_sum] at this
      simp only [inv_mul_cancel_left₀ h0] at this
      linarith
    have e4 : ∀ q : ℝ, √(K:ℝ) * ((K:ℝ)⁻¹ * q) = (√(K:ℝ))⁻¹ * q := fun q => by
      rw [← mul_assoc, eq_inv_of_mul_eq_one_left (by rw [mul_right_comm, ss, mul_inv_cancel₀ K0.ne'] :
        √(K:ℝ) * (K:ℝ)⁻¹ * √(K:ℝ) = 1)]
    rw [e4]
    calc _ = (√(K:ℝ))⁻¹ * (∑ k ∈ Finset.range K, ⟪b, n k ω⟫ - h⁻¹ * ⟪b, v K ω - v 0 ω + (2 * h)⁻¹ • Z (x K ω - x 0 ω)⟫) := by ring
      _ = _ := by
          rw [e3, mul_sub]
          congr 1
          have : (√(K:ℝ))⁻¹ * K = √K := by rw [inv_mul_eq_iff_eq_mul₀ s0, ss]
          rw [← mul_assoc, this]
  simp only [e]
  have mz : AEStronglyMeasurable (fun ω => ⟪a, (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, y k ω⟫) Q := by
    have Ly : ∀ k, MemLp (y k) 2 Q := fun k => by
      rw [show y k = fun ω => x k ω + (h / 2) • v k ω from funext (hy k)]
      exact (Lx k).add ((Lv k).const_smul _)
    have Ls : MemLp (fun ω => ∑ k ∈ Finset.range K, y k ω) 2 Q := memLp_finsetSum _ fun k _ => Ly k
    exact (Lin (Ls.const_smul (K : ℝ)⁻¹) a).aestronglyMeasurable
  rw [variance_sub_const (mz.const_mul _), variance_const_mul, Real.sq_sqrt K0.le]

/-- `thm:midpoint`(ii), isotropic case: with `H = 1` and per-datum noise variance `σ²`, `K` steps
with batches of size `B` cost `K B` gradients, and cost times variance tends to `σ²` for a unit
vector. So one effective sample costs `σ²` at every step size and batch size. -/
theorem cost {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {Z : E →L[ℝ] E} {h : ℝ} (h0 : h ≠ 0) {m : E} {x v y n : ℕ → Ω → E}
    (hy : ∀ k ω, y k ω = x k ω + (h / 2) • v k ω)
    (hv : ∀ k ω, v (k + 1) ω + (4⁻¹ : ℝ) • Z (v (k + 1) ω) =
      v k ω - (4⁻¹ : ℝ) • Z (v k ω) + h • (n k ω - (y k ω - m)))
    (hx : ∀ k ω, x (k + 1) ω = x k ω + (h / 2) • (v k ω + v (k + 1) ω))
    (Lx : ∀ k, MemLp (x k) 2 Q) (Lv : ∀ k, MemLp (v k) 2 Q) (Ln : ∀ k, MemLp (n k) 2 Q) {C : ℝ}
    (Bx : ∀ k, ∫ ω, ‖x k ω‖ ^ 2 ∂Q ≤ C) (Bv : ∀ k, ∫ ω, ‖v k ω‖ ^ 2 ∂Q ≤ C) {σ2 B : ℝ} (B0 : 0 < B)
    (n0 : ∀ k a, ∫ ω, ⟪a, n k ω⟫ ∂Q = 0) (n1 : ∀ k a, ∫ ω, ⟪a, n k ω⟫ ^ 2 ∂Q = σ2 / B * ‖a‖ ^ 2)
    (n2 : ∀ j k a, j ≠ k → ∫ ω, ⟪a, n j ω⟫ * ⟪a, n k ω⟫ ∂Q = 0) {a : E} (ha : ‖a‖ = 1) :
    Tendsto (fun K : ℕ => (K * B) * Var[fun ω => ⟪a, (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, y k ω⟫; Q]) atTop
      (𝓝 σ2) := by
  have := (average_limit (Q := Q) (Z := Z) (H := ContinuousLinearMap.id ℝ E) (G := ContinuousLinearMap.id ℝ E)
    (Sg := (σ2 / B) • ContinuousLinearMap.id ℝ E) (fun _ _ => rfl) (fun _ => rfl) h0 hy hv hx Lx Lv Ln Bx Bv n0
    (fun k a => by
      rw [n1, show ((σ2 / B) • ContinuousLinearMap.id ℝ E) a = (σ2 / B) • a from rfl, real_inner_smul_left,
        real_inner_self_eq_norm_sq]) n2 a).const_mul B
  have e : B * ⟪((σ2 / B) • ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ E a),
      ContinuousLinearMap.id ℝ E a⟫ = σ2 := by
    rw [show ((σ2 / B) • ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ E a) = (σ2 / B) • a from rfl,
      show ContinuousLinearMap.id ℝ E a = a from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq, ha]
    field_simp
  rw [e] at this
  exact this.congr fun K => by ring

end RTS.MidpointLaw
