import RTS.Cost.CostLaw.CurvatureOfBatchChain

/-!
# The cost of an average with a control variate (paper: `thm:control`)

For the chain of `CostChain`. `Chain.exists` builds the operators from the score errors, the step and the refresh. `stays` and
`scaled`: with exact second moments at the start they stay exact, and without additive noise every multiple of them stays.
`cost`: the sum of `K` centered midpoints along `w` has the second moment `K ⟪Z J w, J w⟫ / h²` up to `c (√K + 1)`. `cost_any`
is this statement for every start with finite second moments, and `cost_exact` for a start with the exact second moments. -/

open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.CostControl

open DampCov (Gs)
open DampLimit (Gs_cont Gs_smul)
open NoiseLimit (lin)
open NoiseCost (fn)
open CostDecay (Op)
open CostLinear (Fin3)
open CostChain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*} [Fintype B]
  {p : B → ℝ} {Eb : B → E →L[ℝ] E} {n : B → E} {H J W Z P C C' : E →L[ℝ] E} {h g : ℝ} {m : E}

/-! ### The operators of a step -/

/-- A symmetric `H` with `0 ≤ h² H ≤ g` has `h² H² ≤ g H`. -/
theorem square_le (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (H0 : ∀ x, 0 ≤ ⟪H x, x⟫) (g0 : 0 < g)
    (hg : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) (x : E) :
    h ^ 2 * ‖H x‖ ^ 2 ≤ g * ⟪H x, x⟫ := by
  have a := H0 (g • x - h ^ 2 • H x)
  have b := hg (H x)
  have e : ⟪H (g • x - h ^ 2 • H x), g • x - h ^ 2 • H x⟫ = g ^ 2 * ⟪H x, x⟫ - 2 * g * h ^ 2 * ‖H x‖ ^ 2 + h ^ 4 * ⟪H (H x),
      H x⟫ := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [sH (H x) x, real_inner_self_eq_norm_sq]; ring
  rw [e] at a
  have c : h ^ 4 * ⟪H (H x), H x⟫ ≤ h ^ 2 * (g * ‖H x‖ ^ 2) := by
    calc _ = h ^ 2 * (h ^ 2 * ⟪H (H x), H x⟫) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b (sq_nonneg _)
  have d : 0 ≤ g * (g * ⟪H x, x⟫ - h ^ 2 * ‖H x‖ ^ 2) := by nlinarith
  linarith [nonneg_of_mul_nonneg_right d g0]

/-- `W = (1 - h² H / 4)⁻¹`. -/
theorem inverse_half [FiniteDimensional ℝ E] (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (H0 : ∀ x, 0 ≤ ⟪H x, x⟫) (g0 : 0 < g) (g4 : g < 4)
    (hg : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) : ∃ W : E →L[ℝ] E, (∀ x, W (x - (h ^ 2 / 4) • H x) = x) ∧
        (∀ x y, ⟪W x, y⟫ = ⟪x, W y⟫) ∧
      ∀ x, ‖x‖ ^ 2 ≤ ⟪x, W x⟫ := by
  obtain ⟨W, h1, h2⟩ := NoiseLimit.inverse (ContinuousLinearMap.id ℝ E - (h ^ 2 / 4) • H) fun x hx => by
    change 0 < ⟪x - (h ^ 2 / 4) • H x, x⟫
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have := hg x
    have : 0 < ‖x‖ ^ 2 := by positivity
    nlinarith
  change ∀ x, W x - (h ^ 2 / 4) • H (W x) = x at h1
  change ∀ x, W (x - (h ^ 2 / 4) • H x) = x at h2
  refine ⟨W, h2, fun x y => ?_, fun x => ?_⟩
  · conv_lhs => rw [← h1 y]
    conv_rhs => rw [← h1 x]
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, sH]
  · obtain ⟨y, hy⟩ : ∃ y, y = W x := ⟨_, rfl⟩
    have hx : x = y - (h ^ 2 / 4) • H y := by rw [hy, h1]
    rw [← hy]
    have a := square_le sH H0 g0 hg y
    have b := H0 y
    have e1 : ⟪x, y⟫ = ‖y‖ ^ 2 - h ^ 2 / 4 * ⟪H y, y⟫ := by rw [hx, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    have e2 : ‖x‖ ^ 2 = ‖y‖ ^ 2 - h ^ 2 / 2 * ⟪H y, y⟫ + h ^ 4 / 16 * ‖H y‖ ^ 2 := by
      rw [hx, @norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs, real_inner_comm]; ring
    rw [e1, e2]
    have c : h ^ 2 * (h ^ 2 * ‖H y‖ ^ 2) ≤ h ^ 2 * (4 * ⟪H y, y⟫) := by
      refine mul_le_mul_of_nonneg_left (a.trans ?_) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right g4.le b
    nlinarith

/-- The covariance of the midpoints is at most `(1 - g / 4)⁻¹` times the covariance of the target. -/
theorem mid_le (S : Chain p Eb n H J W Z P C C' h) (g0 : 0 < g) (g4 : g < 4) (hg : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) (x : E) :
    (1 - g / 4) * ⟪mid J W h x, x⟫ ≤ ⟪J x, x⟫ := by
  have H0 : ∀ x, 0 ≤ ⟪H x, x⟫ := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (S.posH x hx).le
  have h1 : W x - (h ^ 2 / 4) • H (W x) = x := ext_inner_right ℝ fun y => by
    rw [inner_sub_left, real_inner_smul_left, S.sH, S.sW, S.sW, ← real_inner_smul_right, ← inner_sub_right, ← map_smul,
        ← map_sub, S.hW]
  obtain ⟨u, hu⟩ : ∃ u, u = mid J W h x := ⟨_, rfl⟩
  have Hu : H u = W x := by
    rw [hu]; change H (J x + (h ^ 2 / 4) • W x) = _
    rw [map_add, map_smul, S.HJ]
    nth_rewrite 1 [← h1]; abel
  have hx : x = H u - (h ^ 2 / 4) • H (H u) := by rw [Hu, h1]
  have e1 : ⟪u, x⟫ = ⟪H u, u⟫ - h ^ 2 / 4 * ‖H u‖ ^ 2 := by
    nth_rewrite 1 [hx]
    rw [inner_sub_right, real_inner_smul_right, ← S.sH u (H u), real_inner_self_eq_norm_sq, S.sH]
  have a := square_le S.sH H0 g0 hg u
  have b := H0 ((1 - g / 4) • u - J x)
  have e2 : ⟪H ((1 - g / 4) • u - J x), (1 - g / 4) • u - J x⟫ = (1 - g / 4) ^ 2 * ⟪H u, u⟫ - 2 * (1 - g / 4) * ⟪u, x⟫ + ⟪J x,
      x⟫ := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [S.HJ, S.sH u (J x), S.HJ, real_inner_comm u x, real_inner_comm (J x) x]; ring
  rw [← hu]
  have t0 : 0 < 1 - g / 4 := by linarith
  have c : (1 - g / 4) * ⟪H u, u⟫ ≤ ⟪u, x⟫ := by rw [e1]; linarith
  have d := mul_le_mul_of_nonneg_left c t0.le
  rw [e2] at b
  nlinarith

/-- The operators of a step exist, for every symmetric positive definite precision `H` with `h² H ≤ g < 4`, all batch errors
with mean zero and every refresh `C`. -/
theorem exists_chain [FiniteDimensional ℝ E] (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (Em : ∀ e, ∑ b, p b • Eb b e = 0)
    (sE : ∀ b x y, ⟪Eb b x, y⟫ = ⟪x, Eb b y⟫) (nm : ∑ b, p b • n b = 0) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫)
        (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫)
    (h0 : 0 < h) (g0 : 0 < g) (g4 : g < 4) (hg : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) (C : E →L[ℝ] E) :
    ∃ J W Z P C', Chain p Eb n H J W Z P C C' h := by
  have H0 : ∀ x, 0 ≤ ⟪H x, x⟫ := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (posH x hx).le
  obtain ⟨J, HJ, JH⟩ := NoiseLimit.inverse H posH
  obtain ⟨W, hW, sW, W0⟩ := inverse_half sH H0 g0 g4 hg
  have sJ : ∀ x y, ⟪J x, y⟫ = ⟪x, J y⟫ := fun x y => by
    conv_lhs => rw [← HJ y]
    rw [← sH, HJ]
  have J0 : ∀ x, 0 ≤ ⟪J x, x⟫ := fun x => by have := H0 (J x); rwa [HJ, real_inner_comm] at this
  have sM : ∀ x y, ⟪mid J W h x, y⟫ = ⟪x, mid J W h y⟫ := fun x y => by
    change ⟪J x + (h ^ 2 / 4) • W x, y⟫ = ⟪x, J y + (h ^ 2 / 4) • W y⟫
    rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, sJ, sW]
  have M0 : ∀ x, 0 ≤ ⟪mid J W h x, x⟫ := fun x => by
    rw [mid_form]
    have := (sq_nonneg _).trans (W0 x)
    rw [real_inner_comm] at this
    exact _root_.add_nonneg (J0 x) (mul_nonneg (by positivity) this)
  let C' := ContinuousLinearMap.adjoint C
  have adj : ∀ x y, ⟪C x, y⟫ = ⟪x, C' y⟫ := fun x y => (ContinuousLinearMap.adjoint_inner_right C x y).symm
  let Z : E →L[ℝ] E := h ^ 2 • (∑ b, p b • ((Eb b ∘L mid J W h ∘L Eb b) + (innerSL ℝ (n b)).smulRight (n b))) + C ∘L C'
  have Za : ∀ e, Z e = h ^ 2 • (∑ b, p b • (Eb b (mid J W h (Eb b e)) + ⟪n b, e⟫ • n b)) + C (C' e) := fun e => by
    change h ^ 2 • (∑ b, p b • ((Eb b ∘L mid J W h ∘L Eb b) + (innerSL ℝ (n b)).smulRight (n b))) e + C (C' e) = _
    rw [_root_.sum_apply]; rfl
  have Zf : ∀ e y, ⟪Z e, y⟫ = h ^ 2 * (∑ b, p b * (⟪mid J W h (Eb b e), Eb b y⟫ + ⟪n b, e⟫ * ⟪n b, y⟫)) + ⟪C' e, C' y⟫ :=
      fun e y => by
    rw [Za, inner_add_left, real_inner_smul_left, sum_inner, adj]
    congr 2
    exact sum_congr rfl fun b _ => by rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, sE]
  have sZ : ∀ x y, ⟪Z x, y⟫ = ⟪x, Z y⟫ := fun x y => by
    rw [← real_inner_comm x (Z y), Zf, Zf, real_inner_comm (C' y)]
    congr 2
    exact sum_congr rfl fun b _ => by rw [sM, real_inner_comm (Eb b x)]; ring
  have cov : ∀ e, ⟪Z e, e⟫ = h ^ 2 * ∑ b, p b * ⟪mid J W h (Eb b e), Eb b e⟫ + add p n C' h e := fun e => by
    rw [Zf, add, real_inner_self_eq_norm_sq]
    simp only [mul_add, sum_add_distrib]
    rw [sum_congr rfl fun b _ => show p b * (⟪n b, e⟫ * ⟪n b, e⟫) = p b * ⟪e, n b⟫ ^ 2 by rw [real_inner_comm]; ring]
    ring
  have Z0 : ∀ e, 0 ≤ ⟪Z e, e⟫ := fun e => by
    rw [cov]
    refine _root_.add_nonneg (mul_nonneg (sq_nonneg _) (sum_nonneg fun b _ => mul_nonneg (p0 b) (M0 _))) ?_
    exact _root_.add_nonneg (mul_nonneg (sq_nonneg _) (sum_nonneg fun b _ => mul_nonneg (p0 b) (sq_nonneg _))) (sq_nonneg _)
  obtain ⟨P, hP⟩ : ∃ P : E →L[ℝ] E, (∀ x, P x + (1 / 4 : ℝ) • Z (P x) = x) ∧ ∀ x, P (x + (1 / 4 : ℝ) • Z x) = x :=
    NoiseLimit.inverse (ContinuousLinearMap.id ℝ E + (1 / 4 : ℝ) • Z) fun x hx => by
      change 0 < ⟪x + (1 / 4 : ℝ) • Z x, x⟫
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have := Z0 x
      positivity
  have sP : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫ := fun x y => by
    conv_lhs => rw [← hP.1 y]
    conv_rhs => rw [← hP.1 x]
    rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, sZ]
  exact ⟨J, W, Z, P, C', ⟨p0, p1, Em, sE, nm, sH, HJ, JH, posH, h0, hW, sW, W0, sZ, sP, hP.2, hP.1, adj, cov⟩⟩

/-! ### Exact second moments -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `thm:control`(i): a start with mean `(m, 0)` and the second moments `J`, `W` keeps them. -/
theorem stays (S : Chain p Eb n H J W Z P C C' h) {X : Measure ((E × E) × E)} (hX : Fin3 m X) (h1 : ∀ z, ∫ x, lin m z x.1 ∂X = 0)
    (h2 : ∀ z, ∫ x, lin m z x.1 ^ 2 ∂X = Gs J W z) (k : ℕ) :
    (∀ z, ∫ x, lin m z x.1 ∂law p (fun b => H + Eb b) P C m h n X k = 0) ∧
    ∀ z, ∫ x, lin m z x.1 ^ 2 ∂law p (fun b => H + Eb b) P C m h n X k = Gs J W z := by
  unfold law
  induction k with
  | zero => exact ⟨h1, h2⟩
  | succ k ih =>
    have a := fun z => S.recur.second_step S.solves (S.recur.fin3_law hX k) z
    simp only [ih.1, ih.2, sub_self, abs_zero, zero_pow two_ne_zero, Op, mul_zero, sum_const_zero, zero_add] at a
    refine ⟨fun z => ?_, fun z => ?_⟩
    · rw [CostLinear.law_succ]; exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (a z).1 (sq_nonneg _))
    · obtain ⟨-, q, q0, q1, q2⟩ := a z
      have : q = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm q1 (sq_nonneg _))
      rw [this, mul_zero] at q2
      rw [CostLinear.law_succ]; exact sub_eq_zero.mp (abs_nonpos_iff.mp q2)

/-- `thm:control`(iv): if the batch noise vanishes at the center and there is no refresh, every multiple `t` of the second
moments stays, so the chain does not find the temperature. -/
theorem scaled (S : Chain p Eb n H J W Z P C C' h) (n0 : ∀ b, n b = 0) (C0 : ∀ e, C' e = 0) {t : ℝ} {X : Measure ((E × E) × E)}
    (hX : Fin3 m X)
    (h2 : ∀ z, ∫ x, lin m z x.1 ^ 2 ∂X = t * Gs J W z) (k : ℕ) (z : E × E) :
    ∫ x, lin m z x.1 ^ 2 ∂law p (fun b => H + Eb b) P C m h n X k = t * Gs J W z := by
  have a0 : ∀ f, add p n C' h f = 0 := fun f => by simp [add, n0, C0]
  have r0 : ∀ b z, Chain.rr P n h b z = 0 := fun b z => by
    change h * ⟪n b, dir P h z⟫ = 0; rw [n0, inner_zero_left, mul_zero]
  have fe : ∀ z (x : (E × E) × E), fn m z 0 x = lin m z x.1 := fun z x => by simp [fn]
  unfold law
  induction k generalizing z with
  | zero => exact h2 z
  | succ k ih =>
    have a := (S.recur.moments (S.recur.fin3_law hX k)).2.2 z 0
    simp only [map_zero, add_zero, fe, r0, mul_zero, zero_mul, Chain.N_eq, a0] at a
    have b := S.balance z
    rw [a0, sub_zero] at b
    rw [CostLinear.law_succ, a, ← b, Op, mul_sum]
    exact sum_congr rfl fun b _ => by rw [ih]; ring

/-! ### The cost of an average -/

/-- The function of the state that turns the running sum into a sum of score errors. -/
noncomputable def z0 (J Z : E →L[ℝ] E) (h : ℝ) (w : E) : E × E := ((1 / (2 * h ^ 2)) • Z (J w), h⁻¹ • J w)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dir_z0 (S : Chain p Eb n H J W Z P C C' h) (w : E) : dir P h (z0 J Z h w) = h⁻¹ • J w := by
  have h0 := S.h0.ne'
  have e : (h / 2) • (z0 J Z h w).1 + (z0 J Z h w).2 = h⁻¹ • J w + (1 / 4 : ℝ) • Z (h⁻¹ • J w) := by
    simp only [z0]
    rw [map_smul, smul_smul, smul_smul, add_comm]
    congr 2
    field_simp; ring
  rw [dir_apply, e, S.hP]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- One step changes the function only by the error of the score. -/
theorem mart (S : Chain p Eb n H J W Z P C C' h) (w : E) (b : B) :
    T (H + Eb b) P h (z0 J Z h w) + (w, (h / 2) • w) = z0 J Z h w - (Eb b (J w), (h / 2) • Eb b (J w)) := by
  have h0 := S.h0.ne'
  rw [CostChain.T_add, T_apply, dir_z0 S]
  have e1 : h • H (h⁻¹ • J w) = w := by rw [map_smul, smul_smul, mul_inv_cancel₀ h0, one_smul, S.HJ]
  have e2 : h • Eb b (h⁻¹ • J w) = Eb b (J w) := by rw [map_smul, smul_smul, mul_inv_cancel₀ h0, one_smul]
  rw [e1]
  refine Prod.ext ?_ ?_
  · change (z0 J Z h w).1 - w - h • Eb b (h⁻¹ • J w) + w = _
    rw [e2]; change _ = (z0 J Z h w).1 - Eb b (J w); abel
  · change (h / 2) • ((z0 J Z h w).1 - w) + ((2 : ℝ) • h⁻¹ • J w - ((h / 2) • (z0 J Z h w).1 + (z0 J Z h w).2)) -
      h • (h / 2) • Eb b (h⁻¹ • J w) + (h / 2) • w = (z0 J Z h w).2 - (h / 2) • Eb b (J w)
    rw [smul_comm h (h / 2), e2]
    simp only [z0]
    module

/-- The second moment of the sum of the centered midpoints along `w` plus a linear function `y` of the last state. -/
theorem cost_add (S : Chain p Eb n H J W Z P C C' h) {X : Measure ((E × E) × E)} (hX : Fin3 m X) {A γ : ℝ} (A0 : 0 ≤ A)
    (γ0 : 0 < γ) (γ1 : γ < 1)
    (hc : ∀ k z, (∫ x, lin m z x.1 ∂law p (fun b => H + Eb b) P C m h n X k) ^ 2 ≤ (A * γ ^ k) ^ 2 * Gs J W z ∧
      |∫ x, lin m z x.1 ^ 2 ∂law p (fun b => H + Eb b) P C m h n X k - Gs J W z| ≤ A * γ ^ k * Gs J W z) (y : E × E) (w : E) :
    ∃ c, 0 ≤ c ∧ ∀ k : ℕ, |∫ x, fn m y w x ∂law p (fun b => H + Eb b) P C m h n X k| ≤ c ∧
      |∫ x, fn m y w x ^ 2 ∂law p (fun b => H + Eb b) P C m h n X k - k * (⟪Z (J w), J w⟫ / h ^ 2)| ≤ c * (√k + 1) := by
  have h0 := S.h0
  have mt : ∀ b, T (H + Eb b) P h (z0 J Z h w) + CostStep.psi h w = z0 J Z h w - (Eb b (J w), (h / 2) • Eb b (J w)) := fun b =>
      mart S w b
  refine S.recur.cost_add S.Gs_nonneg S.Gs_nonneg (D₁ := 1) (fun z => by rw [one_mul]) hX A0 γ0 γ1 hc (z := z0 J Z h w) ?_ ?_ y
  · have e : ∑ b, p b • (T (H + Eb b) P h (z0 J Z h w) + CostStep.psi h w) = z0 J Z h w := by
      have e1 : ∑ b, p b • ((Eb b (J w), (h / 2) • Eb b (J w)) : E × E) = 0 := by
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum]; exact S.Em (J w)
        · rw [Prod.snd_sum]
          change ∑ b, p b • (h / 2) • Eb b (J w) = 0
          rw [sum_congr rfl fun b _ => smul_comm (p b) (h / 2) (Eb b (J w)), ← smul_sum, S.Em, smul_zero]
      simp only [mt, smul_sub, sum_sub_distrib]
      rw [e1, sub_zero, ← sum_smul, S.p1, one_smul]
    simp only [smul_add, sum_add_distrib] at e
    rwa [← sum_smul, S.p1, one_smul] at e
  · obtain ⟨f, hf⟩ : ∃ f, f = h⁻¹ • J w := ⟨_, rfl⟩
    have a := S.cov f
    have a1 : ⟪Z f, f⟫ = ⟪Z (J w), J w⟫ / h ^ 2 := by
      rw [hf, map_smul, real_inner_smul_left, real_inner_smul_right]; field_simp
    have a2 : ∀ b, h ^ 2 * (p b * ⟪mid J W h (Eb b f), Eb b f⟫) = p b *
        Gs J W (T (H + Eb b) P h (z0 J Z h w) + CostStep.psi h w - z0 J Z h w) := fun b => by
      have e : Gs J W (-((Eb b (J w), (h / 2) • Eb b (J w)) : E × E)) = Gs J W (Eb b (J w), (h / 2) • Eb b (J w)) := by simp [Gs]
      rw [mt, sub_sub_cancel_left, e, S.Gs_pair, hf]
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
      field_simp
    rw [← a1, a, mul_sum, sum_congr rfl fun b _ => a2 b, Chain.N_eq, dir_z0 S, hf]

/-- **`thm:control`(iii).** If the means and second moments of the state tend to those of the target at a geometric rate, the
sum of `K` centered midpoints along `w` has mean at most `c` and second moment `K ⟪Z J w, J w⟫ / h²` up to `c (√K + 1)`. -/
theorem cost (S : Chain p Eb n H J W Z P C C' h) {X : Measure ((E × E) × E)} (hX : Fin3 m X) {A γ : ℝ} (A0 : 0 ≤ A) (γ0 : 0 < γ)
    (γ1 : γ < 1)
    (hc : ∀ k z, (∫ x, lin m z x.1 ∂law p (fun b => H + Eb b) P C m h n X k) ^ 2 ≤ (A * γ ^ k) ^ 2 * Gs J W z ∧
      |∫ x, lin m z x.1 ^ 2 ∂law p (fun b => H + Eb b) P C m h n X k - Gs J W z| ≤ A * γ ^ k * Gs J W z) (w : E) :
    ∃ c, 0 ≤ c ∧ ∀ k : ℕ, |∫ x, ⟪w, x.2⟫ ∂law p (fun b => H + Eb b) P C m h n X k| ≤ c ∧
      |∫ x, ⟪w, x.2⟫ ^ 2 ∂law p (fun b => H + Eb b) P C m h n X k - k * (⟪Z (J w), J w⟫ / h ^ 2)| ≤ c * (√k + 1) := by
  have e : ∀ x : (E × E) × E, fn m 0 w x = ⟪w, x.2⟫ := fun x => by simp [fn, lin]
  simpa only [e] using cost_add S hX A0 γ0 γ1 hc 0 w

/-- One step of the chain with the sum of the positions after each step, which a run records. -/
noncomputable def stpP (M P C : E →L[ℝ] E) (m : E) (h : ℝ) (e : E) (w : ((E × E) × E) × E) : (E × E) × E :=
  ((CostChain.stp M P C m h e w).1, w.1.2 + ((CostChain.stp M P C m h e w).1.1 - m))

/-- The laws of the run with the sum of the recorded positions. -/
noncomputable def lawP (p : B → ℝ) (M : B → E →L[ℝ] E) (P C : E →L[ℝ] E) (m : E) (h : ℝ) (n : B → E) (X : Measure ((E × E) × E))
    (k : ℕ) :
    Measure ((E × E) × E) := CostLinear.law p (fun b => stpP (M b) P C m h (n b)) X k

/-- **`thm:control`(iii) for the recorded positions.** The sum of the positions differs from the sum of the midpoints by a
linear function of the last state and one of the first state. So it has the same cost, from every start, if every direction
receives fresh noise. -/
theorem cost_pos (S : Chain p Eb n H J W Z P C C' h) (pd : ∀ f, f ≠ 0 → 0 < add p n C' h f) {X : Measure ((E × E) × E)}
    (hX : Fin3 m X) (w : E) :
    ∃ c, 0 ≤ c ∧ ∀ k : ℕ, |∫ x, ⟪w, x.2⟫ ∂lawP p (fun b => H + Eb b) P C m h n X k| ≤ c ∧
      |∫ x, ⟪w, x.2⟫ ^ 2 ∂lawP p (fun b => H + Eb b) P C m h n X k - k * (⟪Z (J w), J w⟫ / h ^ 2)| ≤ c * (√k + 1) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (E × E) × E → (E × E) × E, Φ = fun x => (x.1, x.2 + ((1 / 2 : ℝ) • (x.1.1 - m) + (h / 4) • x.1.2)) :=
      ⟨_, rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (E × E) × E → (E × E) × E, Ψ = fun x => (x.1, x.2 - ((1 / 2 : ℝ) • (x.1.1 - m) + (h / 4) • x.1.2)) :=
      ⟨_, rfl⟩
  have mΦ : Measurable Φ := by rw [hΦ]; fun_prop
  have mΨ : Measurable Ψ := by rw [hΨ]; fun_prop
  have pX := hX.1
  have inv : (X.map Ψ).map Φ = X := by
    rw [Measure.map_map mΦ mΨ]
    have : Φ ∘ Ψ = id := by funext x; rw [hΦ, hΨ]; exact Prod.ext rfl (sub_add_cancel _ _)
    rw [this, Measure.map_id]
  have pX' : IsProbabilityMeasure (X.map Ψ) := (Measure.isProbabilityMeasure_map_iff mΨ.aemeasurable).mpr pX
  have hX' : Fin3 m (X.map Ψ) := ⟨pX', fun z w => by
    rw [memLp_map_measure_iff (NoiseCost.fn_meas z w).aestronglyMeasurable mΨ.aemeasurable]
    refine (hX.2 (z - ((1 / 2 : ℝ) • w, (h / 4) • w)) w).ae_eq (.of_forall fun x => ?_)
    rw [hΨ]
    simp only [Function.comp, fn, lin, Prod.fst_sub, Prod.snd_sub, inner_sub_left, inner_sub_right, inner_add_right,
        real_inner_smul_left,
      real_inner_smul_right]
    ring⟩
  have m1 : ∀ b, Measurable (CostChain.stp (H + Eb b) P C m h (n b)) := fun b => CostChain.stp_meas _ _ _ _
  have m2 : ∀ b, Measurable (stpP (H + Eb b) P C m h (n b)) := fun b => by
    have := m1 b
    unfold stpP; fun_prop
  have lawE : ∀ k, lawP p (fun b => H + Eb b) P C m h n X k = (law p (fun b => H + Eb b) P C m h n (X.map Ψ) k).map Φ :=
      fun k => by
    unfold lawP law
    conv_lhs => rw [← inv]
    refine CostLinear.law_map m1 m2 mΦ (fun b x ξ => ?_) (X.map Ψ) S.p1 S.p0 k
    rw [hΦ]
    simp only [stpP, CostChain.stp]
    refine Prod.ext rfl ?_
    dsimp only
    module
  obtain ⟨A, γ, A0, γ0, γ1, hc⟩ := S.converge pd hX'
  obtain ⟨c, c0, hC⟩ := cost_add S hX' A0 γ0 γ1 hc ((1 / 2 : ℝ) • w, (h / 4) • w) w
  refine ⟨c, c0, fun k => ?_⟩
  have e : ∀ x : (E × E) × E, ⟪w, (Φ x).2⟫ = fn m ((1 / 2 : ℝ) • w, (h / 4) • w) w x := fun x => by
    rw [hΦ]; simp only [fn, lin, inner_add_right, real_inner_smul_left, real_inner_smul_right]; ring
  have i1 : ∫ x, ⟪w, x.2⟫ ∂(law p (fun b => H + Eb b) P C m h n (X.map Ψ) k).map Φ =
      ∫ x, fn m ((1 / 2 : ℝ) • w, (h / 4) • w) w x ∂law p (fun b => H + Eb b) P C m h n (X.map Ψ) k := by
    rw [integral_map mΦ.aemeasurable (by fun_prop)]; simp only [e]
  have i2 : ∫ x, ⟪w, x.2⟫ ^ 2 ∂(law p (fun b => H + Eb b) P C m h n (X.map Ψ) k).map Φ =
      ∫ x, fn m ((1 / 2 : ℝ) • w, (h / 4) • w) w x ^ 2 ∂law p (fun b => H + Eb b) P C m h n (X.map Ψ) k := by
    rw [integral_map mΦ.aemeasurable (by fun_prop)]; simp only [e]
  rw [lawE, i1, i2]
  exact hC k

/-- `thm:control`(iii) for every start, if every direction receives fresh noise. -/
theorem cost_any (S : Chain p Eb n H J W Z P C C' h) (pd : ∀ f, f ≠ 0 → 0 < add p n C' h f) {X : Measure ((E × E) × E)}
    (hX : Fin3 m X) (w : E) :
    ∃ c, 0 ≤ c ∧ ∀ k : ℕ, |∫ x, ⟪w, x.2⟫ ∂law p (fun b => H + Eb b) P C m h n X k| ≤ c ∧
      |∫ x, ⟪w, x.2⟫ ^ 2 ∂law p (fun b => H + Eb b) P C m h n X k - k * (⟪Z (J w), J w⟫ / h ^ 2)| ≤ c * (√k + 1) := by
  obtain ⟨A, γ, A0, γ0, γ1, hc⟩ := S.converge pd hX
  exact cost S hX A0 γ0 γ1 hc w

/-- `thm:control`(iii) for a start with the exact second moments. -/
theorem cost_exact (S : Chain p Eb n H J W Z P C C' h) {X : Measure ((E × E) × E)} (hX : Fin3 m X)
    (h1 : ∀ z, ∫ x, lin m z x.1 ∂X = 0)
    (h2 : ∀ z, ∫ x, lin m z x.1 ^ 2 ∂X = Gs J W z) (w : E) :
    ∃ c, 0 ≤ c ∧ ∀ k : ℕ, |∫ x, ⟪w, x.2⟫ ∂law p (fun b => H + Eb b) P C m h n X k| ≤ c ∧
      |∫ x, ⟪w, x.2⟫ ^ 2 ∂law p (fun b => H + Eb b) P C m h n X k - k * (⟪Z (J w), J w⟫ / h ^ 2)| ≤ c * (√k + 1) := by
  refine cost S hX le_rfl (by norm_num : (0:ℝ) < 1 / 2) (by norm_num) (fun k z => ?_) w
  have a := stays S hX h1 h2 k
  rw [a.1, a.2]; simp

/-- The laws of the run with the sum of the recorded positions for `pos = true` and with the sum of the midpoints for
`pos = false`. -/
noncomputable def lawB (pos : Bool) (p : B → ℝ) (M : B → E →L[ℝ] E) (P C : E →L[ℝ] E) (m : E) (h : ℝ) (n : B → E)
    (X : Measure ((E × E) × E))
    (k : ℕ) : Measure ((E × E) × E) := if pos then lawP p M P C m h n X k else law p M P C m h n X k

/-- **`thm:control`(iii)** for both sums. -/
theorem cost_both (S : Chain p Eb n H J W Z P C C' h) (pd : ∀ f, f ≠ 0 → 0 < add p n C' h f) (pos : Bool)
    {X : Measure ((E × E) × E)} (hX : Fin3 m X)
    (w : E) : ∃ c, 0 ≤ c ∧ ∀ k : ℕ, |∫ x, ⟪w, x.2⟫ ∂lawB pos p (fun b => H + Eb b) P C m h n X k| ≤ c ∧
      |∫ x, ⟪w, x.2⟫ ^ 2 ∂lawB pos p (fun b => H + Eb b) P C m h n X k - k * (⟪Z (J w), J w⟫ / h ^ 2)| ≤ c * (√k + 1) := by
  cases pos
  · exact cost_any S pd hX w
  · exact cost_pos S pd hX w

end RTS.CostControl
