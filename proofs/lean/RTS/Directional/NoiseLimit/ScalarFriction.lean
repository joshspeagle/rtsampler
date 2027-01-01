import RTS.Directional.NoiseLimit.NoiseLimitRule

/-!
# The limit of a chain with one scalar friction (paper: `prop:one-friction`)

A step of SGHMC on a normal posterior with precision `H`, seen at the midpoints `q = x + (h/2) v`, is a half drift, a kick with the scalar
damping `1 - a`, and a half drift. The variance of the linear function `z.1 · q + z.2 · v` after a step is the variance of the linear
function `move z` before it, plus the noise along the direction `kickDir z`.

The comparison form `Gs` of the step rule loses exactly `2a |kickDir z|²` in one step. The losses of all steps together are therefore at
most `Gs z`, so `kickDir` of the iterates tends to zero and with it the iterates themselves (`orbit_zero`). In the limit the losses use up
all of `Gs` (`hasSum_loss`). If a step adds the noise `2a e · M e` along `e`, the noise of all steps adds up to the limit of the
variances. It lies between two multiples of `Gs` if `M` lies between two multiples of the identity (`limit`), and between two eigenvectors
of `H` it is given by a system of four linear equations (`entries`).
-/

open Real Finset Filter Topology
open scoped RealInnerProductSpace

namespace RTS.ScalarFriction

open DampCov DampLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The direction in which the kick acts on a linear function `z` of the midpoint and the velocity. -/
noncomputable def kickDir (h : ℝ) : E × E →ₗ[ℝ] E := (h / 2) • LinearMap.fst ℝ E E + LinearMap.snd ℝ E E

/-- One step without noise, acting on linear functions. The kick multiplies the velocity by `1 - a` and adds the score. -/
noncomputable def move (H : E →L[ℝ] E) (a h : ℝ) : E × E →ₗ[ℝ] E × E :=
  (LinearMap.fst ℝ E E - h • (H : E →ₗ[ℝ] E) ∘ₗ kickDir h).prod
    ((h / 2) • LinearMap.fst ℝ E E + (1 - a) • kickDir h - (h ^ 2 / 2) • (H : E →ₗ[ℝ] E) ∘ₗ kickDir h)

variable {H : E →L[ℝ] E} {a h : ℝ}

theorem kickDir_apply (z : E × E) : kickDir h z = (h / 2) • z.1 + z.2 := rfl

theorem move_apply (z : E × E) :
    move H a h z = (z.1 - h • H (kickDir h z), (h / 2) • z.1 + (1 - a) • kickDir h z - (h ^ 2 / 2) • H (kickDir h z)) := rfl

theorem kickDir_move (z : E × E) : kickDir h (move H a h z) = h • z.1 + ((1 - a) • kickDir h z - h ^ 2 • H (kickDir h z)) := by
  rw [kickDir_apply, move_apply]; module

/-- `k + 1` steps are one step after `k` steps. -/
theorem move_succ (k : ℕ) (z : E × E) : (move H a h ^ (k + 1)) z = move H a h ((move H a h ^ k) z) :=
  congrArg (fun L : Module.End ℝ (E × E) => L z) (pow_succ' (move H a h) k)

/-- `k + 1` steps are `k` steps after one step. -/
theorem move_succ' (k : ℕ) (z : E × E) : (move H a h ^ (k + 1)) z = (move H a h ^ k) (move H a h z) :=
  congrArg (fun L : Module.End ℝ (E × E) => L z) (pow_succ (move H a h) k)

/-! ### The noise of all steps -/

section orbit

variable {G : E × E → ℝ} (G0 : ∀ z, 0 ≤ G z) (loss : ∀ z, G (move H a h z) = G z - 2 * a * ‖kickDir h z‖ ^ 2)

include loss in
theorem sum_loss (z : E × E) (k : ℕ) :
    ∑ j ∈ range k, 2 * a * ‖kickDir h ((move H a h ^ j) z)‖ ^ 2 = G z - G ((move H a h ^ k) z) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, move_succ, loss]; ring

include G0 loss in
theorem summable_kickDir (a0 : 0 < a) (z : E × E) : Summable fun j : ℕ => ‖kickDir h ((move H a h ^ j) z)‖ ^ 2 := by
  refine summable_of_sum_range_le (c := G z / (2 * a)) (fun _ => sq_nonneg _) fun k => ?_
  rw [le_div_iff₀ (by positivity), mul_comm, mul_sum, sum_loss loss]
  linarith [G0 ((move H a h ^ k) z)]

include G0 loss in
/-- **Every linear function is forgotten.** -/
theorem orbit_zero (a0 : 0 < a) (hh : 0 < h) (z : E × E) : Tendsto (fun k : ℕ => (move H a h ^ k) z) atTop (𝓝 0) := by
  have e0 : Tendsto (fun k : ℕ => kickDir h ((move H a h ^ k) z)) atTop (𝓝 0) := by
    have := (summable_kickDir G0 loss a0 z).tendsto_atTop_zero.sqrt
    simp only [sqrt_sq (norm_nonneg _), sqrt_zero] at this
    exact tendsto_zero_iff_norm_tendsto_zero.mpr this
  have first : Tendsto (fun k : ℕ => ((move H a h ^ k) z).1) atTop (𝓝 0) := by
    have t := (((e0.comp (tendsto_add_atTop_nat 1)).sub ((e0.const_smul (1 - a)).sub
      (((H.continuous.tendsto 0).comp e0).const_smul (h ^ 2)))).const_smul h⁻¹)
    simp only [map_zero, smul_zero, sub_zero] at t
    refine t.congr fun k => ?_
    simp only [Function.comp_apply, move_succ]
    rw [kickDir_move, add_sub_cancel_right, inv_smul_smul₀ hh.ne']
  have second := e0.sub (first.const_smul (h / 2))
  simp only [smul_zero, sub_zero] at second
  have t := first.prodMk_nhds second
  rw [Prod.mk_zero_zero] at t
  have e : ∀ y : E × E, (y.1, kickDir h y - (h / 2) • y.1) = y := fun y => by rw [kickDir_apply, add_sub_cancel_left]
  simpa only [e] using t

include G0 loss in
/-- **All losses together use up the comparison form.** -/
theorem hasSum_loss (a0 : 0 < a) (hh : 0 < h) (Gc : Continuous G) (Gz : G 0 = 0) (z : E × E) :
    HasSum (fun j : ℕ => 2 * a * ‖kickDir h ((move H a h ^ j) z)‖ ^ 2) (G z) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity) _).mpr ?_
  simp only [sum_loss loss]
  have := ((Gc.tendsto 0).comp (orbit_zero G0 loss a0 hh z)).const_sub (G z)
  rwa [Gz, sub_zero] at this

include G0 loss in
/-- **The noise of all steps adds up to a limit.** -/
theorem exists_form (a0 : 0 < a) (M : E →L[ℝ] E) : ∃ Γ : E × E →ₗ[ℝ] E × E →ₗ[ℝ] ℝ, ∀ z w,
    HasSum (fun j : ℕ => 2 * a * ⟪kickDir h ((move H a h ^ j) z), M (kickDir h ((move H a h ^ j) w))⟫) (Γ z w) := by
  have s : ∀ z w, Summable fun j : ℕ => ⟪kickDir h ((move H a h ^ j) z), M (kickDir h ((move H a h ^ j) w))⟫ := fun z w => by
    refine Summable.of_norm_bounded (((summable_kickDir G0 loss a0 z).add (summable_kickDir G0 loss a0 w)).mul_left ‖M‖) fun j => ?_
    generalize kickDir h ((move H a h ^ j) z) = x
    generalize kickDir h ((move H a h ^ j) w) = y
    refine (norm_inner_le_norm x (M y)).trans ?_
    have := mul_le_mul_of_nonneg_left (M.le_opNorm y) (norm_nonneg x)
    nlinarith [norm_nonneg M, mul_nonneg (norm_nonneg M) (sq_nonneg (‖x‖ - ‖y‖)), mul_nonneg (norm_nonneg M) (sq_nonneg ‖x‖),
      mul_nonneg (norm_nonneg M) (sq_nonneg ‖y‖)]
  refine ⟨LinearMap.mk₂ ℝ (fun z w => 2 * a * ∑' j : ℕ, ⟪kickDir h ((move H a h ^ j) z), M (kickDir h ((move H a h ^ j) w))⟫)
    (fun z z' w => ?_) (fun t z w => ?_) (fun z w w' => ?_) (fun t z w => ?_), fun z w => (s z w).hasSum.mul_left (2 * a)⟩
  · simp only [map_add, inner_add_left]; rw [(s z w).tsum_add (s z' w), mul_add]
  · simp only [_root_.map_smul, real_inner_smul_left]; rw [tsum_mul_left, smul_eq_mul]; ring
  · simp only [map_add, inner_add_right]; rw [(s z w).tsum_add (s z w'), mul_add]
  · simp only [_root_.map_smul, real_inner_smul_right]; rw [tsum_mul_left, smul_eq_mul]; ring

include G0 loss in
/-- **Convergence.** -/
theorem converge (a0 : 0 < a) (hh : 0 < h) {ν : E → ℝ} {g : E × E → ℝ} {z : E × E}
    (hg : HasSum (fun j : ℕ => ν (kickDir h ((move H a h ^ j) z))) (g z)) {u : ℕ → E × E → ℝ} {C : ℝ}
    (u0 : ∀ z, 0 ≤ u 0 z) (uC : ∀ z, u 0 z ≤ C * ‖z‖ ^ 2) (hu : ∀ k z, u (k + 1) z = u k (move H a h z) + ν (kickDir h z)) :
    Tendsto (fun k => u k z) atTop (𝓝 (g z)) := by
  have e : ∀ k z, u k z = u 0 ((move H a h ^ k) z) + ∑ j ∈ range k, ν (kickDir h ((move H a h ^ j) z)) := fun k => by
    induction k with
    | zero => intro z; simp
    | succ k ih => intro z; rw [hu, ih, sum_range_succ']; simp only [move_succ']; change _ = _ + (_ + ν (kickDir h z)); ring
  have z0 : Tendsto (fun k : ℕ => u 0 ((move H a h ^ k) z)) atTop (𝓝 0) := by
    have := ((orbit_zero G0 loss a0 hh z).norm.pow 2).const_mul C
    simp only [norm_zero, zero_pow two_ne_zero, mul_zero] at this
    exact squeeze_zero (fun k => u0 _) (fun k => uC _) this
  have := z0.add hg.tendsto_sum_nat
  rw [zero_add] at this
  exact this.congr fun k => (e k z).symm

end orbit

/-! ### The entries of the limit between two eigenvectors of `H` -/

/-- The denominator in `entries` is positive under the condition on the step size, with `x = h² l` and `y = h² m`. -/
theorem denominator_pos {a x y : ℝ} (a0 : 0 < a) (x0 : 0 < x) (y0 : 0 < y) (hx : x + 2 * a < 4) (hy : y + 2 * a < 4) :
    0 < (1 - a) * (x - y) ^ 2 + a ^ 2 * ((2 - a) * (x + y) - x * y) := by
  have b0 : 0 < 2 - a := by linarith
  have p1 : 0 < x * (2 * (2 - a) - y) := mul_pos x0 (by linarith)
  have p2 : 0 < y * (2 * (2 - a) - x) := mul_pos y0 (by linarith)
  have k : 0 < (2 - a) * (x + y) - x * y := by linarith
  rcases le_total a 1 with h | h
  · have : 0 ≤ (1 - a) * (x - y) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have : 0 < a ^ 2 * ((2 - a) * (x + y) - x * y) := by positivity
    linarith
  · -- `(x - y)² ≤ 2 ((2 - a) (x + y) - x y)` and `2 (a - 1) < a²`
    have d : (x - y) ^ 2 ≤ 2 * ((2 - a) * (x + y) - x * y) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left d (by linarith : 0 ≤ a - 1), mul_pos k (by nlinarith : 0 < a ^ 2 - 2 * (a - 1))]

variable {Γ : E × E →ₗ[ℝ] E × E →ₗ[ℝ] ℝ} {M : E →L[ℝ] E}

/-- **The limit between two eigenvectors.** The fixed point equation is a system of four linear equations for the four products of
position and velocity. -/
theorem entries (fixed : ∀ z w, Γ z w = 2 * a * ⟪kickDir h z, M (kickDir h w)⟫ + Γ (move H a h z) (move H a h w))
    {u w : E} {l m : ℝ} (hu : H u = l • u) (hw : H w = m • w) :
    Γ (u, 0) (w, 0) * (2 * ((1 - a) * (h ^ 2 * l - h ^ 2 * m) ^ 2 +
          a ^ 2 * ((2 - a) * (h ^ 2 * l + h ^ 2 * m) - h ^ 2 * l * (h ^ 2 * m)))) =
        a ^ 2 * h ^ 2 * (8 - 4 * a - h ^ 2 * (l + m)) * ⟪u, M w⟫ ∧
      Γ (0, u) (0, w) * ((1 - a) * (h ^ 2 * l - h ^ 2 * m) ^ 2 + a ^ 2 * ((2 - a) * (h ^ 2 * l + h ^ 2 * m) - h ^ 2 * l * (h ^ 2 * m))) =
        2 * a ^ 2 * h ^ 2 * (l + m) * ⟪u, M w⟫ := by
  have ex : ∀ p q p' q' : ℝ, Γ (p • u, q • u) (p' • w, q' • w) =
      p * p' * Γ (u, 0) (w, 0) + p * q' * Γ (u, 0) (0, w) + q * p' * Γ (0, u) (w, 0) + q * q' * Γ (0, u) (0, w) := fun p q p' q' => by
    have e : ∀ (r s : ℝ) (v : E), (r • v, s • v) = r • (v, (0 : E)) + s • ((0 : E), v) := fun r s v => by simp
    rw [e, e]
    simp only [map_add, _root_.map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  have st : ∀ {v : E} {t : ℝ}, H v = t • v → ∀ p q : ℝ, kickDir h (p • v, q • v) = (h / 2 * p + q) • v ∧ move H a h (p • v, q • v) =
      ((p - h * t * (h / 2 * p + q)) • v, (h / 2 * p + (1 - a - h ^ 2 / 2 * t) * (h / 2 * p + q)) • v) := fun {v t} hv p q => by
    have k : kickDir h (p • v, q • v) = (h / 2 * p + q) • v := by rw [kickDir_apply]; module
    refine ⟨k, ?_⟩
    rw [move_apply, k, _root_.map_smul, hv]
    refine Prod.ext ?_ ?_ <;> (simp only; module)
  have eq : ∀ p q p' q' : ℝ, p * p' * Γ (u, 0) (w, 0) + p * q' * Γ (u, 0) (0, w) + q * p' * Γ (0, u) (w, 0) + q * q' * Γ (0, u) (0, w) =
      2 * a * ((h / 2 * p + q) * (h / 2 * p' + q')) * ⟪u, M w⟫ +
      ((p - h * l * (h / 2 * p + q)) * (p' - h * m * (h / 2 * p' + q')) * Γ (u, 0) (w, 0) +
        (p - h * l * (h / 2 * p + q)) * (h / 2 * p' + (1 - a - h ^ 2 / 2 * m) * (h / 2 * p' + q')) * Γ (u, 0) (0, w) +
        (h / 2 * p + (1 - a - h ^ 2 / 2 * l) * (h / 2 * p + q)) * (p' - h * m * (h / 2 * p' + q')) * Γ (0, u) (w, 0) +
        (h / 2 * p + (1 - a - h ^ 2 / 2 * l) * (h / 2 * p + q)) * (h / 2 * p' + (1 - a - h ^ 2 / 2 * m) * (h / 2 * p' + q')) *
          Γ (0, u) (0, w)) := fun p q p' q' => by
    rw [← ex, fixed, (st hu p q).1, (st hu p q).2, (st hw p' q').1, (st hw p' q').2, ex, _root_.map_smul, real_inner_smul_left,
      real_inner_smul_right]; ring
  have e1 := eq 1 0 1 0
  have e2 := eq 1 0 0 1
  have e3 := eq 0 1 1 0
  have e4 := eq 0 1 0 1
  clear eq ex st fixed
  generalize Γ (u, 0) (w, 0) = g0 at *
  generalize Γ (u, 0) (0, w) = g1 at *
  generalize Γ (0, u) (w, 0) = g2 at *
  generalize Γ (0, u) (0, w) = g3 at *
  generalize ⟪u, M w⟫ = n at *
  constructor
  · linear_combination (-4*a^4 - 2*a^3*h^2*l - 2*a^3*h^2*m + 8*a^3 - a^2*h^4*l*m - 2*a*h^4*l^2 + 2*a*h^4*l*m - 2*a*h^4*m^2 + 4*a*h^2*l
    + 4*a*h^2*m + 2*h^4*l^2 - 4*h^4*l*m + 2*h^4*m^2) / 2 * e1 + (h*(2*a + h^2*m - 4)*(2*a^3 + a^2*h^2*l - 4*a^2 - 2*a*h^2*l + 2*a*h^2*m
    + 2*h^2*l - 2*h^2*m)/2) / 2 * e2 + (h*(2*a + h^2*l - 4)*(2*a^3 + a^2*h^2*m - 4*a^2 + 2*a*h^2*l - 2*a*h^2*m - 2*h^2*l
    + 2*h^2*m)/2) / 2 * e3 + (-a*h^2*(a - 2)*(2*a + h^2*l - 4)*(2*a + h^2*m - 4)/4) / 2 * e4
  · linear_combination (-a*h^2*l*m*(a - 2)) * e1 + (h^3*l*(a^2*m + 2*a*l - 2*a*m - 2*l + 2*m)/2) * e2 + (h^3*m*(a^2*l - 2*a*l + 2*a*m
    + 2*l - 2*m)/2) * e3 + (-h^2*(a^2*h^2*l*m + 2*a*h^2*l^2 - 2*a*h^2*l*m + 2*a*h^2*m^2 - 4*a*l - 4*a*m - 2*h^2*l^2 + 4*h^2*l*m
    - 2*h^2*m^2)/4) * e4

/-! ### The limit as two matrices -/

section forms

variable [FiniteDimensional ℝ E]

/-- A bilinear form has a matrix. -/
theorem exists_matrix (F : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : ∃ S : E →L[ℝ] E, ∀ x y, ⟪x, S y⟫ = F x y := by
  refine ⟨LinearMap.toContinuousLinearMap ((InnerProductSpace.toDual ℝ E).symm.toLinearEquiv.toLinearMap ∘ₗ
    (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap ∘ₗ F.flip), fun x y => ?_⟩
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

/-- **The comparison form of the step rule loses `2a |e|²` in one step**, where `e` is the direction of the kick. -/
theorem comparison (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) {J : E →L[ℝ] E} (HJ : ∀ x, H (J x) = x)
    (hh : 0 < h) (a0 : 0 < a) {t : ℝ} (t0 : 0 ≤ t) (top : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ t * ‖x‖ ^ 2) (stable : t + 2 * a < 4) :
    ∃ V : E →L[ℝ] E, (∀ x, V (x - (1 / 4 : ℝ) • ((2 * a) • x + h ^ 2 • H x)) = x) ∧ (∀ z, 0 ≤ Gs J V z) ∧
      ∀ z, Gs J V (move H a h z) = Gs J V z - 2 * a * ‖kickDir h z‖ ^ 2 := by
  obtain ⟨J', V, S⟩ := NoiseLimit.mk (E := E) (B := Unit) (p := fun _ => 1) (Zb := fun _ => (2 * a) • ContinuousLinearMap.id ℝ E)
    (Z := (2 * a) • ContinuousLinearMap.id ℝ E) (c := 1) (s := 0) (q := t + 2 * a) (fun _ => zero_le_one) (by simp) sH posH hh (by norm_num)
    (fun e => by simp) (fun _ x y => by simp [real_inner_smul_left, real_inner_smul_right])
    (fun e => by change 0 ≤ ⟪(2 * a) • e, e⟫; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; positivity) (by positivity)
    (fun x => by
      change ⟪(2 * a) • x, x⟫ + _ ≤ _
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; linarith [top x]) stable
  obtain rfl : J' = J := by ext x; rw [← S.JH (J x), HJ]
  have dA : ∀ e : E, e - (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • (2 * a) • ContinuousLinearMap.id ℝ E) e = a • e := fun e => by
    change e - (e - (1 / 2 : ℝ) • (2 * a) • e) = _
    module
  refine ⟨V, fun x => ?_, S.Gs_nonneg, fun z => ?_⟩
  · have := S.hV' x
    rwa [dA, smul_smul] at this
  · have k : ee h 1 z = kickDir h z := by rw [ee, one_smul]; rfl
    have m : T H h 1 (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • (2 * a) • ContinuousLinearMap.id ℝ E) z = move H a h z := by
      rw [T, k, move_apply, ← sub_sub_cancel (kickDir h z) ((ContinuousLinearMap.id ℝ E - _) (kickDir h z)), dA]
      refine Prod.ext rfl ?_
      simp only; module
    rw [← m, S.exact, dA, k, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring

/-- **The limit.** `u k z` is the variance of the linear function `z` of the midpoint and the velocity after `k` steps, and a step adds
noise with the variance `2a e · M e` along the direction `e` of the kick. -/
theorem limit (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) {J : E →L[ℝ] E} (HJ : ∀ x, H (J x) = x)
    (hh : 0 < h) (a0 : 0 < a) {t : ℝ} (t0 : 0 ≤ t) (top : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ t * ‖x‖ ^ 2) (stable : t + 2 * a < 4)
    {M : E →L[ℝ] E} (sM : ∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫) :
    ∃ S W V : E →L[ℝ] E, (∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) ∧ (∀ x y, ⟪W x, y⟫ = ⟪x, W y⟫) ∧
      (∀ x, V (x - (1 / 4 : ℝ) • ((2 * a) • x + h ^ 2 • H x)) = x) ∧
      (∀ {u : ℕ → E × E → ℝ} {C : ℝ}, (∀ z, 0 ≤ u 0 z) → (∀ z, u 0 z ≤ C * ‖z‖ ^ 2) →
        (∀ k z, u (k + 1) z = u k (move H a h z) + 2 * a * ⟪kickDir h z, M (kickDir h z)⟫) →
        ∀ x, Tendsto (fun k => u k (x, 0)) atTop (𝓝 ⟪x, S x⟫) ∧ Tendsto (fun k => u k (0, x)) atTop (𝓝 ⟪x, W x⟫)) ∧
      (∀ {lo : ℝ}, (∀ e, lo * ‖e‖ ^ 2 ≤ ⟪e, M e⟫) → ∀ x, lo * ⟪x, J x⟫ ≤ ⟪x, S x⟫ ∧ lo * ⟪x, V x⟫ ≤ ⟪x, W x⟫) ∧
      (∀ {up : ℝ}, (∀ e, ⟪e, M e⟫ ≤ up * ‖e‖ ^ 2) → ∀ x, ⟪x, S x⟫ ≤ up * ⟪x, J x⟫ ∧ ⟪x, W x⟫ ≤ up * ⟪x, V x⟫) ∧
      ∀ {u w : E} {l m : ℝ}, H u = l • u → H w = m • w →
        ⟪u, S w⟫ * (2 * ((1 - a) * (h ^ 2 * l - h ^ 2 * m) ^ 2 +
            a ^ 2 * ((2 - a) * (h ^ 2 * l + h ^ 2 * m) - h ^ 2 * l * (h ^ 2 * m)))) =
          a ^ 2 * h ^ 2 * (8 - 4 * a - h ^ 2 * (l + m)) * ⟪u, M w⟫ ∧
        ⟪u, W w⟫ * ((1 - a) * (h ^ 2 * l - h ^ 2 * m) ^ 2 + a ^ 2 * ((2 - a) * (h ^ 2 * l + h ^ 2 * m) - h ^ 2 * l * (h ^ 2 * m))) =
          2 * a ^ 2 * h ^ 2 * (l + m) * ⟪u, M w⟫ := by
  obtain ⟨V, hV, G0, loss⟩ := comparison sH posH HJ hh a0 t0 top stable
  obtain ⟨Γ, hΓ⟩ := exists_form G0 loss a0 M
  have comm : ∀ z w, Γ z w = Γ w z := fun z w => (hΓ z w).unique ((hΓ w z).congr_fun fun j => by rw [← sM, real_inner_comm])
  have fixed : ∀ z w, Γ z w = 2 * a * ⟪kickDir h z, M (kickDir h w)⟫ + Γ (move H a h z) (move H a h w) := fun z w => by
    refine (hΓ z w).unique ?_
    have := (hasSum_nat_add_iff' (f := fun j : ℕ => 2 * a * ⟪kickDir h ((move H a h ^ j) z), M (kickDir h ((move H a h ^ j) w))⟫)
      (g := Γ z w) 1).mpr (hΓ z w)
    have e := (hΓ (move H a h z) (move H a h w)).unique (by simpa only [move_succ'] using this)
    rw [e]
    simpa using hΓ z w
  have total := hasSum_loss G0 loss a0 hh Gs_cont (by simp [Gs])
  obtain ⟨S, hS⟩ := exists_matrix (Γ.compl₁₂ (LinearMap.inl ℝ E E) (LinearMap.inl ℝ E E))
  obtain ⟨W, hW⟩ := exists_matrix (Γ.compl₁₂ (LinearMap.inr ℝ E E) (LinearMap.inr ℝ E E))
  replace hS : ∀ x y, ⟪x, S y⟫ = Γ (x, 0) (y, 0) := hS
  replace hW : ∀ x y, ⟪x, W y⟫ = Γ (0, x) (0, y) := hW
  have GJ : ∀ x, Gs J V (x, 0) = ⟪x, J x⟫ := fun x => by simp [Gs]
  have GV : ∀ x, Gs J V (0, x) = ⟪x, V x⟫ := fun x => by simp [Gs]
  refine ⟨S, W, V, fun x y => ?_, fun x y => ?_, hV, fun u0 uC hu x => ?_, fun {lo} hlo x => ?_, fun {up} hup x => ?_, fun hu hw => ?_⟩
  · rw [real_inner_comm, hS, hS, comm]
  · rw [real_inner_comm, hW, hW, comm]
  · rw [hS, hW]
    have c := fun z => converge G0 loss a0 hh (ν := fun e => 2 * a * ⟪e, M e⟫) (g := fun z => Γ z z) (z := z) (hΓ z z) u0 uC hu
    exact ⟨c _, c _⟩
  · have b : ∀ z, lo * Gs J V z ≤ Γ z z := fun z => hasSum_le (fun j => by
      have := mul_le_mul_of_nonneg_left (hlo (kickDir h ((move H a h ^ j) z))) (by positivity : 0 ≤ 2 * a)
      linarith) ((total z).mul_left lo) (hΓ z z)
    rw [hS, hW, ← GJ, ← GV]; exact ⟨b _, b _⟩
  · have b : ∀ z, Γ z z ≤ up * Gs J V z := fun z => hasSum_le (fun j => by
      have := mul_le_mul_of_nonneg_left (hup (kickDir h ((move H a h ^ j) z))) (by positivity : 0 ≤ 2 * a)
      linarith) (hΓ z z) ((total z).mul_left up)
    rw [hS, hW, ← GJ, ← GV]; exact ⟨b _, b _⟩
  · rw [hS, hW]; exact entries fixed hu hw

end forms

end RTS.ScalarFriction
