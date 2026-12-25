import RTS.Optimality.FrictionMatrix.FrictionMatrixDefs

/-!
# An energy for the chain with a friction matrix (paper: `lem:friction-matrix`)

The energy is `V (x, v) = |v + a x|² + W x` with `W = 2 U - a² |x|² + k` and a small `a > 0`. The mixed term `2 a ⟨x, G(x) v⟩` is not a
gradient. It is absorbed by the friction `2 ⟨v, G(x) v⟩` and by the inward force.

* `expand`: the energy after one step is at most a quadratic function of the noise.
* `diss`: the part of first order in the step is at most `-κ V + K`.
* `energy`: the exponential moments of `V` decrease in every small step.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.FricEnergy

open FricDefs MinibatchInstances StepLyap ChainBounds MinibatchTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {U : E → ℝ} {s : E → E} {Q : E → F →L[ℝ] E} {R : E → E →L[ℝ] F} {S : ℕ → ℝ} {α ζ : ℝ}

/-- The part of the energy that depends on the position. -/
noncomputable def Wf (U : E → ℝ) (a k : ℝ) (x : E) : ℝ := 2 * U x - a ^ 2 * ‖x‖ ^ 2 + k

/-- The velocity after the step without the noise, minus the old velocity, per unit of the step. -/
noncomputable def ff (s : E → E) (Q : E → F →L[ℝ] E) (z : E × E) : E := s z.1 - fr Q z.1 z.2

theorem fr_le (Q : E → F →L[ℝ] E) {B : ℝ} (hB : ∀ x, ‖Q x‖ ≤ B) (x v : E) : ‖fr Q x v‖ ≤ B ^ 2 * ‖v‖ := by
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
  have a : ‖ContinuousLinearMap.adjoint (Q x) v‖ ≤ B * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by rw [LinearIsometryEquiv.norm_map]; gcongr; exact hB x)
  calc ‖fr Q x v‖ ≤ ‖Q x‖ * ‖ContinuousLinearMap.adjoint (Q x) v‖ := (Q x).le_opNorm _
    _ ≤ B * (B * ‖v‖) := by gcongr; exact hB x
    _ = _ := by ring

/-- **The energy after one step** is at most a quadratic function of the change `y` of the velocity by the noise. -/
theorem expand (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) {l : ℝ} (l0 : 0 ≤ l)
    (hl : ∀ x y, ‖s x - s y‖ ≤ l * ‖x - y‖) (a k h : ℝ) (z : E × E) (f y : E) :
    Vq a (Wf U a k) (z.1 + h • (z.2 + h • f + y), z.2 + h • f + y) ≤
      (‖z.2 + a • z.1 + (h * (1 + a * h)) • f + (a * h) • z.2‖ ^ 2 + Wf U a k z.1 -
        2 * h * ⟪z.2 + h • f, s z.1 + a ^ 2 • z.1⟫ + 4 * l * h ^ 2 * ‖z.2 + h • f‖ ^ 2) +
      ⟪y, (2 * (1 + a * h)) • (z.2 + a • z.1 + (h * (1 + a * h)) • f + (a * h) • z.2) - (2 * h) • (s z.1 + a ^ 2 • z.1)⟫ +
      ((1 + a * h) ^ 2 + 4 * l * h ^ 2) * ‖y‖ ^ 2 := by
  obtain ⟨x, v⟩ := z
  simp only
  obtain ⟨w, hw⟩ : ∃ w, w = v + h • f := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = v + a • x + (h * (1 + a * h)) • f + (a * h) • v := ⟨_, rfl⟩
  have e1 : w + y + a • (x + h • (w + y)) = m + (1 + a * h) • y := by rw [hw, hm]; module
  have d := descent hU gr l0 hl x (h • (w + y))
  have n1 : ‖h • (w + y)‖ ^ 2 ≤ 2 * h ^ 2 * ‖w‖ ^ 2 + 2 * h ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have t : ‖w + y‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      have := norm_add_le w y
      calc _ ≤ (‖w‖ + ‖y‖) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (‖w‖ - ‖y‖)]
    nlinarith [mul_le_mul_of_nonneg_left t (sq_nonneg h)]
  have n2 := mul_le_mul_of_nonneg_left n1 (by positivity : 0 ≤ 2 * l)
  have n3 : ‖x + h • (w + y)‖ ^ 2 = ‖x‖ ^ 2 + 2 * h * (⟪w, x⟫ + ⟪y, x⟫) + ‖h • (w + y)‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, inner_add_right, real_inner_comm w x, real_inner_comm y x]; ring
  have n4 : ‖m + (1 + a * h) • y‖ ^ 2 = ‖m‖ ^ 2 + 2 * (1 + a * h) * ⟪y, m⟫ + (1 + a * h) ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm y m]; ring
  rw [← hw, ← hm]
  simp only [Vq, Wf]
  rw [e1, n4, n3]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_sub_right, conj_trivial] at d ⊢
  have n5 : 0 ≤ a ^ 2 * ‖h • (w + y)‖ ^ 2 := by positivity
  linarith

/-- The constants: bounds for the noise matrix and for the score. -/
theorem consts (D : Data U s Q R S α ζ) : ∃ B, 1 ≤ B ∧ (∀ x, ‖Q x‖ ≤ B) ∧ (∀ x y, ‖s x - s y‖ ≤ B * ‖x - y‖) ∧ ‖s 0‖ ≤ B := by
  obtain ⟨q, q0, hq⟩ := D.bQ.bound
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  have hl : ∀ x y, ‖s x - s y‖ ≤ S 1 * ‖x - y‖ := lip_of D.force.smooth (D.force.bound 1 le_rfl)
  have l0 : 0 ≤ S 1 := (norm_nonneg _).trans (D.force.bound 1 le_rfl 0)
  have s0 := norm_nonneg (s 0)
  refine ⟨1 + q + S 1 + ‖s 0‖, by linarith, fun x => (hq x).trans (by linarith), fun x y => (hl x y).trans ?_, by linarith⟩
  gcongr; linarith

variable [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ E] in
/-- The part of first order in the step. -/
theorem first (x v sx g : E) (a : ℝ) : 2 * ⟪v + a • x, (sx - g) + a • v⟫ - 2 * ⟪v, sx + a ^ 2 • x⟫ =
    -2 * ⟪v, g⟫ + 2 * a * ‖v‖ ^ 2 + 2 * a * ⟪x, sx⟫ - 2 * a * ⟪x, g⟫ := by
  simp only [inner_add_left, inner_add_right, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_self_eq_norm_sq, real_inner_comm v x]
  ring

/-- **The first-order part is negative** where the state is large. -/
theorem diss {B g₀ a : ℝ} (hB : ∀ x, ‖Q x‖ ≤ B) (g0 : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ‖ContinuousLinearMap.adjoint (Q x) a‖ ^ 2) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (a0 : 0 < a) (ha : a * (2 + B ^ 4 / α) ≤ g₀) (x v : E) :
    2 * ⟪v + a • x, ff s Q (x, v) + a • v⟫ - 2 * ⟪v, s x + a ^ 2 • x⟫ ≤ -g₀ * ‖v‖ ^ 2 - a * α * ‖x‖ ^ 2 + 2 * a * ζ := by
  have e : ⟪v, fr Q x v⟫ = ‖ContinuousLinearMap.adjoint (Q x) v‖ ^ 2 := by
    rw [real_inner_comm, fr_apply, real_inner_self_eq_norm_sq]
  have g := g0 x v
  have i := mul_le_mul_of_nonneg_left (inw x) a0.le
  have m : -⟪x, fr Q x v⟫ ≤ ‖x‖ * (B ^ 2 * ‖v‖) := by
    have h1 := (neg_abs_le ⟪x, fr Q x v⟫)
    have h2 := abs_real_inner_le_norm x (fr Q x v)
    have h3 := mul_le_mul_of_nonneg_left (fr_le Q hB x v) (norm_nonneg x)
    linarith
  have y : 2 * (‖x‖ * (B ^ 2 * ‖v‖)) ≤ α * ‖x‖ ^ 2 + B ^ 4 / α * ‖v‖ ^ 2 := by
    have : α * ‖x‖ ^ 2 + B ^ 4 / α * ‖v‖ ^ 2 - 2 * (‖x‖ * (B ^ 2 * ‖v‖)) = (α * ‖x‖ - B ^ 2 * ‖v‖) ^ 2 / α := by
      field_simp; ring
    have : 0 ≤ (α * ‖x‖ - B ^ 2 * ‖v‖) ^ 2 / α := by positivity
    linarith
  have m' := mul_le_mul_of_nonneg_left (m.trans (by linarith : _ ≤ (α * ‖x‖ ^ 2 + B ^ 4 / α * ‖v‖ ^ 2) / 2)) a0.le
  have h := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖v‖)
  rw [ff, first, e]
  linarith

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] in
/-- Bounds for all vectors of the step by `r = 1 + |x| + |v|`. -/
theorem sizes {B a h : ℝ} (B1 : 1 ≤ B) (a0 : 0 ≤ a) (a1 : a ≤ 1) (h0 : 0 ≤ h) (h1 : h ≤ 1) {x v f e : E} {r : ℝ}
    (hr : r = 1 + ‖x‖ + ‖v‖) (hf : ‖f‖ ≤ B ^ 2 * r) (he : ‖e‖ ≤ 2 * B ^ 2 * r) :
    ‖v + a • x + (h * (1 + a * h)) • f + (a * h) • v‖ ^ 2 - 2 * h * ⟪v + h • f, e⟫ + 4 * B * h ^ 2 * ‖v + h • f‖ ^ 2 ≤
        ‖v + a • x‖ ^ 2 + h * (2 * ⟪v + a • x, f + a • v⟫ - 2 * ⟪v, e⟫) + 31 * B ^ 5 * h ^ 2 * r ^ 2 ∧
      ‖(2 * (1 + a * h)) • (v + a • x + (h * (1 + a * h)) • f + (a * h) • v) - (2 * h) • e‖ ≤ 20 * B ^ 2 * r := by
  have x0 := norm_nonneg x
  have v0 := norm_nonneg v
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have B2 : 1 ≤ B ^ 2 := one_le_pow₀ B1
  have ah0 : 0 ≤ a * h := by positivity
  have ah1 : a * h ≤ 1 := mul_le_one₀ a1 h0 h1
  have rB : r ≤ B ^ 2 * r := le_mul_of_one_le_left r0 B2
  obtain ⟨p, hp⟩ : ∃ p, p = v + a • x := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (1 + a * h) • f + a • v := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = v + h • f := ⟨_, rfl⟩
  have np : ‖p‖ ≤ r := by
    rw [hp]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg a0, hr]
    nlinarith
  have ng : ‖g‖ ≤ 3 * B ^ 2 * r := by
    rw [hg]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg a0, abs_of_nonneg (by linarith)]
    have b1 : (1 + a * h) * ‖f‖ ≤ 2 * (B ^ 2 * r) := mul_le_mul (by linarith) hf (norm_nonneg _) (by norm_num)
    have b2 : a * ‖v‖ ≤ 1 * ‖v‖ := by gcongr
    linarith
  have nw : ‖w‖ ≤ 2 * B ^ 2 * r := by
    rw [hw]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    have b1 : h * ‖f‖ ≤ 1 * (B ^ 2 * r) := mul_le_mul h1 hf (norm_nonneg _) (by norm_num)
    linarith
  have em : v + a • x + (h * (1 + a * h)) • f + (a * h) • v = p + h • g := by rw [hp, hg]; module
  rw [em, ← hw, ← hp]
  constructor
  · have q1 : ‖p + h • g‖ ^ 2 = ‖p‖ ^ 2 + 2 * h * ⟪p, g⟫ + h ^ 2 * ‖g‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    have q2 : ⟪p, g⟫ = ⟪p, f + a • v⟫ + a * h * ⟪p, f⟫ := by
      rw [hg]; simp only [inner_add_right, inner_smul_right]; ring
    have q3 : ⟪w, e⟫ = ⟪v, e⟫ + h * ⟪f, e⟫ := by rw [hw, inner_add_left, inner_smul_left, conj_trivial]
    have q4 : a * ⟪p, f⟫ ≤ B ^ 2 * r ^ 2 := by
      have h2 := (le_abs_self _).trans (abs_real_inner_le_norm p f)
      have h3 : ‖p‖ * ‖f‖ ≤ r * (B ^ 2 * r) := mul_le_mul np hf (norm_nonneg _) r0
      have h4 : 0 ≤ r * (B ^ 2 * r) := by positivity
      calc a * ⟪p, f⟫ ≤ a * (r * (B ^ 2 * r)) := mul_le_mul_of_nonneg_left (h2.trans h3) a0
        _ ≤ 1 * (r * (B ^ 2 * r)) := by gcongr
        _ = _ := by ring
    have q5 : -⟪f, e⟫ ≤ 2 * B ^ 4 * r ^ 2 := by
      have h1' := neg_abs_le ⟪f, e⟫
      have h2 := abs_real_inner_le_norm f e
      have h3 : ‖f‖ * ‖e‖ ≤ (B ^ 2 * r) * (2 * B ^ 2 * r) := mul_le_mul hf he (norm_nonneg _) (by positivity)
      linarith
    have q6 : ‖g‖ ^ 2 ≤ 9 * B ^ 4 * r ^ 2 := by
      calc _ ≤ (3 * B ^ 2 * r) ^ 2 := by gcongr
        _ = _ := by ring
    have q7 : ‖w‖ ^ 2 ≤ 4 * B ^ 4 * r ^ 2 := by
      calc _ ≤ (2 * B ^ 2 * r) ^ 2 := by gcongr
        _ = _ := by ring
    have B25 : B ^ 2 ≤ B ^ 5 := pow_le_pow_right₀ B1 (by norm_num)
    have B45 : B ^ 4 ≤ B ^ 5 := pow_le_pow_right₀ B1 (by norm_num)
    have r2 := sq_nonneg r
    have s1 : 2 * (a * ⟪p, f⟫) + ‖g‖ ^ 2 + 2 * -⟪f, e⟫ + 4 * B * ‖w‖ ^ 2 ≤ 31 * B ^ 5 * r ^ 2 := by
      have t1 := mul_le_mul_of_nonneg_left q7 (by positivity : 0 ≤ 4 * B)
      have t2 := mul_le_mul_of_nonneg_right B25 r2
      have t3 := mul_le_mul_of_nonneg_right B45 r2
      linarith
    have s2 := mul_le_mul_of_nonneg_left s1 (sq_nonneg h)
    rw [q1, q2, q3]
    linarith
  · have nm : ‖p + h • g‖ ≤ 4 * B ^ 2 * r := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
      have b1 : h * ‖g‖ ≤ 1 * (3 * B ^ 2 * r) := mul_le_mul h1 ng (norm_nonneg _) (by norm_num)
      linarith
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have b1 : 2 * (1 + a * h) * ‖p + h • g‖ ≤ 4 * (4 * B ^ 2 * r) := mul_le_mul (by linarith) nm (norm_nonneg _) (by norm_num)
    have b2 : 2 * h * ‖e‖ ≤ 2 * (2 * B ^ 2 * r) := mul_le_mul (by linarith) he (norm_nonneg _) (by norm_num)
    linarith

set_option maxHeartbeats 1000000 in
/-- **An energy of the chain with a friction matrix**, in explicit form. -/
theorem energy_form (D : Data U s Q R S α ζ) :
    ∃ a k κ K c θ₀ h₀ : ℝ, 0 < a ∧ Energy s Q (Vq a (Wf U a k)) κ K c θ₀ h₀ := by
  obtain ⟨B, B1, hQ, hl, hs0⟩ := consts D
  obtain ⟨g₀, g00, hg⟩ := fr_pos D
  have α0 := D.α0
  have z0 : 0 ≤ ζ := by have := D.inw 0; simpa using this
  have B0 : 0 < B := by linarith
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  obtain ⟨c₀, hc₀⟩ := below D.smooth D.grad α0 z0 D.inw
  -- the lower bound for the potential
  have low : ∀ x, 3 / 8 * α * ‖x‖ ^ 2 - ζ ≤ U x - c₀ := by
    refine grows (U := fun x => U x - c₀) (D.smooth.sub contDiff_const) (fun x w => ?_) (fun x => by linarith [hc₀ x]) z0 D.inw
    rw [fderiv_sub_const]; exact D.grad x w
  obtain ⟨a, ha⟩ : ∃ a, a = min (min 1 (α / 4)) (g₀ / (2 + B ^ 4 / α)) := ⟨_, rfl⟩
  have pd : 0 < 2 + B ^ 4 / α := by positivity
  have a0 : 0 < a := by rw [ha]; positivity
  have a1 : a ≤ 1 := by rw [ha]; exact (min_le_left _ _).trans (min_le_left _ _)
  have a4 : a ≤ α / 4 := by rw [ha]; exact (min_le_left _ _).trans (min_le_right _ _)
  have ag : a * (2 + B ^ 4 / α) ≤ g₀ := (le_div_iff₀ pd).mp (by rw [ha]; exact min_le_right _ _)
  have a2 : a ^ 2 ≤ α / 4 := by nlinarith
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * ζ - 2 * c₀ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = Vq a (Wf U a k) := ⟨_, rfl⟩
  have eV : ∀ z : E × E, V z = ‖z.2 + a • z.1‖ ^ 2 + Wf U a k z.1 := fun z => by rw [hV]; rfl
  have Wl : ∀ x, α / 2 * ‖x‖ ^ 2 ≤ Wf U a k x := fun x => by
    have h1 := low x
    have h2 := mul_le_mul_of_nonneg_right a2 (sq_nonneg ‖x‖)
    rw [Wf, hk]; linarith
  have V0 : ∀ z, 0 ≤ V z := fun z => by
    have h1 := Wl z.1
    have h2 : 0 ≤ α / 2 * ‖z.1‖ ^ 2 := by positivity
    rw [eV]; exact add_nonneg (sq_nonneg _) (h2.trans h1)
  have lx : ∀ z, ‖z.1‖ ^ 2 ≤ 2 / α * V z := fun z => by
    rw [div_mul_eq_mul_div, le_div_iff₀ α0, eV]; nlinarith [Wl z.1, sq_nonneg ‖z.2 + a • z.1‖]
  have lv : ∀ z, ‖z.2‖ ^ 2 ≤ 2 * V z := fun z => by
    have e : z.2 = (z.2 + a • z.1) - a • z.1 := by abel
    have h1 : ‖z.2‖ ≤ ‖z.2 + a • z.1‖ + a * ‖z.1‖ := by
      conv_lhs => rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul a, Real.norm_eq_abs, abs_of_pos a0]
    have h2 : ‖z.2‖ ^ 2 ≤ (‖z.2 + a • z.1‖ + a * ‖z.1‖) ^ 2 := by gcongr
    have h3 := mul_le_mul_of_nonneg_right a2 (sq_nonneg ‖z.1‖)
    rw [eV]
    nlinarith [Wl z.1, sq_nonneg (‖z.2 + a • z.1‖ - a * ‖z.1‖)]
  -- the upper bound
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = 2 + 2 * |U 0| + 3 * B + |k| := ⟨_, rfl⟩
  have c10 : 0 < c₁ := by rw [hc₁]; positivity
  have up : ∀ z : E × E, V z ≤ c₁ * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := fun z => by
    have h1 : ‖z.2 + a • z.1‖ ^ 2 ≤ 2 * ‖z.2‖ ^ 2 + 2 * ‖z.1‖ ^ 2 := by
      have : ‖z.2 + a • z.1‖ ≤ ‖z.2‖ + ‖z.1‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos a0]; nlinarith [norm_nonneg z.1]
      calc _ ≤ (‖z.2‖ + ‖z.1‖) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (‖z.2‖ - ‖z.1‖)]
    have h2 := descent D.smooth D.grad B0.le hl 0 z.1
    rw [zero_add] at h2
    have h3 : -⟪z.1, s 0⟫ ≤ ‖z.1‖ * B := by
      have := neg_abs_le ⟪z.1, s 0⟫
      have := abs_real_inner_le_norm z.1 (s 0)
      have := mul_le_mul_of_nonneg_left hs0 (norm_nonneg z.1)
      linarith
    have h4 : 2 * (‖z.1‖ * B) ≤ B * (1 + ‖z.1‖ ^ 2) := by nlinarith [mul_nonneg B0.le (sq_nonneg (‖z.1‖ - 1))]
    have h5 := le_abs_self (U 0)
    have h6 := le_abs_self k
    have h7 : 0 ≤ (2 * |U 0| + |k|) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by positivity
    have h8 : 0 ≤ a ^ 2 * ‖z.1‖ ^ 2 := by positivity
    have h9 : 0 ≤ B * ‖z.2‖ ^ 2 := by positivity
    rw [eV, Wf, hc₁]
    linarith
  have cV : Continuous V := by
    have := D.smooth.continuous
    rw [hV]; unfold Vq Wf; fun_prop
  -- the decrease of first order
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀, κ₀ = min g₀ (a * α) / c₁ := ⟨_, rfl⟩
  have k00 : 0 < κ₀ := by rw [hκ₀]; positivity
  have k01 : κ₀ * c₁ = min g₀ (a * α) := by rw [hκ₀]; field_simp
  have ds : ∀ z : E × E, 2 * ⟪z.2 + a • z.1, ff s Q z + a • z.2⟫ - 2 * ⟪z.2, s z.1 + a ^ 2 • z.1⟫ ≤
      -κ₀ * V z + (2 * a * ζ + g₀) := fun z => by
    have h1 := diss (s := s) hQ hg α0 D.inw a0 ag z.1 z.2
    have h2 := mul_le_mul_of_nonneg_left (up z) k00.le
    rw [← mul_assoc, k01] at h2
    have h3 := mul_le_mul_of_nonneg_right (min_le_left g₀ (a * α)) (by positivity : 0 ≤ 1 + ‖z.2‖ ^ 2)
    have h4 := mul_le_mul_of_nonneg_right (min_le_right g₀ (a * α)) (sq_nonneg ‖z.1‖)
    linarith
  -- the size of the state
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = 3 * (3 + 2 / α) := ⟨_, rfl⟩
  have c20 : 0 < c₂ := by rw [hc₂]; positivity
  have hr : ∀ z : E × E, (1 + ‖z.1‖ + ‖z.2‖) ^ 2 ≤ c₂ * (1 + V z) := fun z => by
    have h1 : (1 + ‖z.1‖ + ‖z.2‖) ^ 2 ≤ 3 * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
      nlinarith [sq_nonneg (‖z.1‖ - 1), sq_nonneg (‖z.2‖ - 1), sq_nonneg (‖z.1‖ - ‖z.2‖)]
    have h2 := lx z
    have h3 := lv z
    have h4 := V0 z
    have h5 : 0 < 2 / α := by positivity
    rw [hc₂]
    linarith
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Module.finrank ℝ F := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * a * ζ + g₀ + κ₀ / 2 + 32 * B ^ 3 * d := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀, θ₀ = min (1 / (128 * B ^ 3)) (κ₀ / (3200 * B ^ 6 * c₂)) := ⟨_, rfl⟩
  have t00 : 0 < θ₀ := by rw [hθ₀]; positivity
  have t01 : θ₀ * (128 * B ^ 3) ≤ 1 := (le_div_iff₀ (by positivity)).mp (by rw [hθ₀]; exact min_le_left _ _)
  have t02 : θ₀ * (3200 * B ^ 6 * c₂) ≤ κ₀ := (le_div_iff₀ (by positivity)).mp (by rw [hθ₀]; exact min_le_right _ _)
  obtain ⟨h₀, hh₀⟩ : ∃ h₀, h₀ = min (min 1 (1 / κ₀)) (κ₀ / (124 * B ^ 5 * c₂)) := ⟨_, rfl⟩
  have h00 : 0 < h₀ := by rw [hh₀]; positivity
  have h01 : h₀ ≤ 1 := by rw [hh₀]; exact (min_le_left _ _).trans (min_le_left _ _)
  have h02 : h₀ * κ₀ ≤ 1 := (le_div_iff₀ k00).mp (by rw [hh₀]; exact (min_le_left _ _).trans (min_le_right _ _))
  have h03 : h₀ * (124 * B ^ 5 * c₂) ≤ κ₀ := (le_div_iff₀ (by positivity)).mp (by rw [hh₀]; exact min_le_right _ _)
  have zn : ∀ z : E × E, ‖z.1‖ ^ 2 ≤ ‖z‖ ^ 2 ∧ ‖z.2‖ ^ 2 ≤ ‖z‖ ^ 2 := fun z =>
    ⟨by gcongr; exact norm_fst_le z, by gcongr; exact norm_snd_le z⟩
  refine ⟨a, k, κ₀ / 2, K, 2 * c₁ + 2 + 2 / α, θ₀, h₀, a0, ⟨by positivity, K0, by positivity, t00, h00, h01, by linarith, hV ▸ cV,
    hV ▸ V0, fun z => ?_, fun z => ?_, fun θ θ0 θ1 h hh0 hh1 z => ?_⟩⟩
  · rw [← hV]
    have h1 := lx z
    have h2 := lv z
    have h4 := V0 z
    have h5 : 0 < 2 / α := by positivity
    have h6 : 0 ≤ 2 / α * V z := by positivity
    have h7 : 0 ≤ c₁ * V z := by positivity
    have : ‖z‖ ^ 2 ≤ 2 / α * V z + 2 * V z := by
      rw [Prod.norm_def]
      rcases max_cases ‖z.1‖ ‖z.2‖ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
    linarith
  · rw [← hV]
    obtain ⟨h1, h2⟩ := zn z
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) c10.le
    have h5 : 0 ≤ 2 / α * (1 + ‖z‖ ^ 2) := by positivity
    linarith [up z, sq_nonneg ‖z‖]
  · -- one step
    rw [← hV]
    have hh1' : h ≤ 1 := hh1.trans h01
    obtain ⟨r, hr'⟩ : ∃ r, r = 1 + ‖z.1‖ + ‖z.2‖ := ⟨_, rfl⟩
    have r1 : 1 ≤ r := by rw [hr']; linarith [norm_nonneg z.1, norm_nonneg z.2]
    have r2 : r ^ 2 ≤ c₂ * (1 + V z) := by rw [hr']; exact hr z
    have x0 := norm_nonneg z.1
    have v0 := norm_nonneg z.2
    have B2 : B ≤ B ^ 2 := by nlinarith
    have ns : ‖s z.1‖ ≤ B * (1 + ‖z.1‖) := by
      have h1 := hl z.1 0
      rw [sub_zero] at h1
      linarith [norm_sub_norm_le (s z.1) (s 0)]
    have nf : ‖ff s Q z‖ ≤ B ^ 2 * r := by
      refine (norm_sub_le _ _).trans ?_
      have h1 := fr_le Q hQ z.1 z.2
      have h2 : B * (1 + ‖z.1‖) ≤ B ^ 2 * (1 + ‖z.1‖) := by gcongr
      rw [hr']; linarith
    have ne : ‖s z.1 + a ^ 2 • z.1‖ ≤ 2 * B ^ 2 * r := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : a ^ 2 * ‖z.1‖ ≤ 1 * ‖z.1‖ := by gcongr; exact pow_le_one₀ a0.le a1
      have h2 : B * (1 + ‖z.1‖) ≤ B ^ 2 * (1 + ‖z.1‖) := by gcongr
      have h3 : 1 * ‖z.1‖ ≤ B ^ 2 * ‖z.1‖ := by gcongr; nlinarith
      have h4 : 0 ≤ B ^ 2 * (1 + ‖z.2‖ * 2) := by positivity
      rw [hr']; linarith
    obtain ⟨S1, S2⟩ := sizes B1 a0.le a1 hh0.le hh1' hr' nf ne
    obtain ⟨A, hA⟩ : ∃ A, A = ‖z.2 + a • z.1 + (h * (1 + a * h)) • ff s Q z + (a * h) • z.2‖ ^ 2 + Wf U a k z.1 -
      2 * h * ⟪z.2 + h • ff s Q z, s z.1 + a ^ 2 • z.1⟫ + 4 * B * h ^ 2 * ‖z.2 + h • ff s Q z‖ ^ 2 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = (2 * (1 + a * h)) • (z.2 + a • z.1 + (h * (1 + a * h)) • ff s Q z + (a * h) • z.2) -
      (2 * h) • (s z.1 + a ^ 2 • z.1) := ⟨_, rfl⟩
    rw [← hb] at S2
    have hσ : √(2 * h) ^ 2 = 2 * h := sq_sqrt (by positivity)
    have pt : ∀ ξ, V (stQ s Q h z ξ) ≤ A + ⟪ξ, √(2 * h) • ContinuousLinearMap.adjoint (Q z.1) b⟫ + 16 * B ^ 3 * h * ‖ξ‖ ^ 2 := fun ξ => by
      have h1 := expand D.smooth D.grad B0.le hl a k h z (ff s Q z) (√(2 * h) • Q z.1 ξ)
      rw [← hA, ← hb] at h1
      have e1 : (z.1 + h • (z.2 + h • ff s Q z + √(2 * h) • Q z.1 ξ), z.2 + h • ff s Q z + √(2 * h) • Q z.1 ξ) = stQ s Q h z ξ := rfl
      have e2 : ⟪√(2 * h) • Q z.1 ξ, b⟫ = ⟪ξ, √(2 * h) • ContinuousLinearMap.adjoint (Q z.1) b⟫ := by
        rw [inner_smul_left, inner_smul_right, ContinuousLinearMap.adjoint_inner_right, conj_trivial]
      rw [e1, e2, ← hV] at h1
      refine h1.trans (add_le_add le_rfl ?_)
      have n1 : ‖√(2 * h) • Q z.1 ξ‖ ^ 2 ≤ 2 * h * (B ^ 2 * ‖ξ‖ ^ 2) := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hσ, ← mul_pow]
        gcongr
        exact ((Q z.1).le_opNorm ξ).trans (by gcongr; exact hQ _)
      have n2 : (1 + a * h) ^ 2 + 4 * B * h ^ 2 ≤ 8 * B := by
        have h2 : a * h ≤ 1 := mul_le_one₀ a1 hh0.le hh1'
        have h3 : (1 + a * h) ^ 2 ≤ 2 ^ 2 := by gcongr; linarith
        have h4 : 4 * B * h ^ 2 ≤ 4 * B * 1 := by gcongr; exact pow_le_one₀ hh0.le hh1'
        linarith
      calc _ ≤ 8 * B * (2 * h * (B ^ 2 * ‖ξ‖ ^ 2)) := by gcongr
        _ = _ := by ring
    have cθ : θ * (16 * B ^ 3 * h) ≤ 1 / 8 := by
      have h1 : θ * (16 * B ^ 3 * h) ≤ θ₀ * (16 * B ^ 3 * 1) := by gcongr
      linarith
    refine (gauss_quad θ0 (by positivity) cθ _ pt).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ?_ θ0)))
    have nb : ‖√(2 * h) • ContinuousLinearMap.adjoint (Q z.1) b‖ ^ 2 ≤ 800 * B ^ 6 * h * r ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hσ]
      have h1 : ‖ContinuousLinearMap.adjoint (Q z.1) b‖ ≤ B * (20 * B ^ 2 * r) := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map]
        gcongr; exact hQ _
      calc _ ≤ 2 * h * (B * (20 * B ^ 2 * r)) ^ 2 := by gcongr
        _ = _ := by ring
    have w1 : θ * ‖√(2 * h) • ContinuousLinearMap.adjoint (Q z.1) b‖ ^ 2 ≤ κ₀ / 4 * h * (1 + V z) := by
      have V1 := V0 z
      calc _ ≤ θ₀ * (800 * B ^ 6 * h * (c₂ * (1 + V z))) := by gcongr; exact nb.trans (by gcongr)
        _ = θ₀ * (3200 * B ^ 6 * c₂) / 4 * h * (1 + V z) := by ring
        _ ≤ _ := by gcongr
    have w2 : 31 * B ^ 5 * h ^ 2 * r ^ 2 ≤ κ₀ / 4 * h * (1 + V z) := by
      have V1 := V0 z
      calc _ ≤ 31 * B ^ 5 * (h * h₀) * (c₂ * (1 + V z)) := by rw [sq h]; gcongr
        _ = h₀ * (124 * B ^ 5 * c₂) / 4 * h * (1 + V z) := by ring
        _ ≤ _ := by gcongr
    have w3 := mul_le_mul_of_nonneg_left (ds z) hh0.le
    have w4 : A ≤ V z + h * (-κ₀ * V z + (2 * a * ζ + g₀)) + 31 * B ^ 5 * h ^ 2 * r ^ 2 := by
      rw [hA, eV z]; rw [eV z] at w3; linarith
    rw [hK, ← hd]
    linarith

/-- **An energy of the chain with a friction matrix.** -/
theorem energy (D : Data U s Q R S α ζ) : ∃ (V : E × E → ℝ) (κ K c θ₀ h₀ : ℝ), Energy s Q V κ K c θ₀ h₀ := by
  obtain ⟨a, k, κ, K, c, θ₀, h₀, -, H⟩ := energy_form D
  exact ⟨_, κ, K, c, θ₀, h₀, H⟩

end RTS.FricEnergy
