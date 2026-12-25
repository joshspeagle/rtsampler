import RTS.Accuracy.Contraction.StronglyLogConcave

/-!
# The exact contraction factor of the clean step (paper: `thm:contraction`)

`d` is the difference of the midpoints of two copies, `f` the difference of the damped velocities before the
kick, `a` minus the difference of the scores. One step is `f' = f - h a`, `(d, f) ↦ (d + θ f', c f')`.
-/

open Real
open scoped RealInnerProductSpace

namespace RTS.RateSharp

open RateTarget

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scale of the velocity in the distance. -/
noncomputable def vs (c θ : ℝ) : ℝ := θ * (1 + c) / (c * (1 - c))

/-- The curvature is measured in units of `1 / ts`. -/
noncomputable def ts (c θ h : ℝ) : ℝ := h * θ * (1 + c) / (1 - c) ^ 2

/-- The distance. -/
noncomputable def Sn (c θ : ℝ) (d f : E) : ℝ := ‖d‖ ^ 2 + c * ‖d + vs c θ • f‖ ^ 2

theorem Sn_nonneg {c : ℝ} (c0 : 0 ≤ c) (θ : ℝ) (d f : E) : 0 ≤ Sn c θ d f := by unfold Sn; positivity

/-- **One step, exactly.** The part `e = t a - d` measures how far the curvature is from its best value. -/
theorem step_eq {c θ h : ℝ} (c0 : 0 < c) (c1 : c < 1) (θ0 : 0 < θ) (h0 : 0 < h) (d f a : E) :
    Sn c θ (d + θ • (f - h • a)) (c • (f - h • a)) =
      c * ‖d‖ ^ 2 + ‖c • (d + vs c θ • f) - (1 - c) • (ts c θ h • a - d)‖ ^ 2 := by
  have b0 : 0 < 1 - c := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = d + vs c θ • f := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = ts c θ h • a - d := ⟨_, rfl⟩
  have v0 : vs c θ ≠ 0 := by unfold vs; positivity
  have t0 : ts c θ h ≠ 0 := by unfold ts; positivity
  have hf : f = (vs c θ)⁻¹ • (w - d) := by rw [hw, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ v0, one_smul]
  have ha : a = (ts c θ h)⁻¹ • (e + d) := by rw [he, sub_add_cancel, smul_smul, inv_mul_cancel₀ t0, one_smul]
  have e1 : d + θ • (f - h • a) =
      (2 * c / (1 + c)) • d + (c * (1 - c) / (1 + c)) • w - ((1 - c) ^ 2 / (1 + c)) • e := by
    rw [hf, ha]; unfold vs ts
    match_scalars <;> field_simp <;> ring
  have e2 : d + θ • (f - h • a) + vs c θ • c • (f - h • a) =
      (2 * c / (1 + c)) • w - ((1 - c) / (1 + c)) • d - (2 * (1 - c) / (1 + c)) • e := by
    rw [e1, hf, ha]; unfold vs ts
    match_scalars <;> field_simp <;> ring
  unfold Sn
  rw [e2, e1, ← hw, ← he]
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm d w, real_inner_comm d e, real_inner_comm w e]
  field_simp; ring

/-- The part `e` is smaller than `d` by the factor `1 - m t`, if the curvature stays below `2 / t - m`. -/
theorem err_le {m M t : ℝ} (t0 : 0 ≤ t) (mM : m ≤ M) (ht : (m + M) * t ≤ 2) {a d : E}
    (T : 0 ≤ ⟪a - m • d, M • d - a⟫) : ‖t • a - d‖ ≤ (1 - m * t) * ‖d‖ := by
  have mo := two_mono mM T
  have m1 : 0 ≤ 1 - m * t := by nlinarith
  refine le_of_sq_le_sq ?_ (by positivity)
  have e : ⟪a - m • d, M • d - a⟫ = (m + M) * ⟪a, d⟫ - m * M * ‖d‖ ^ 2 - ‖a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm a d]; ring
  have e2 : ‖t • a - d‖ ^ 2 = t ^ 2 * ‖a‖ ^ 2 - 2 * t * ⟪a, d⟫ + ‖d‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left, RCLike.conj_to_real]; ring
  rw [e2, mul_pow]
  have a2 : ‖a‖ ^ 2 ≤ (m + M) * ⟪a, d⟫ - m * M * ‖d‖ ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_left a2 (sq_nonneg t)
  have g : 0 ≤ t * ((2 - (m + M) * t) * (⟪a, d⟫ - m * ‖d‖ ^ 2)) :=
    mul_nonneg t0 (mul_nonneg (by linarith) (by linarith))
  nlinarith

/-- **The clean step contracts by `σ`**, the largest root of `σ² = c + (1 - c) (1 - m t) σ`. -/
theorem contract {c θ h m M σ : ℝ} (c0 : 0 < c) (c1 : c < 1) (θ0 : 0 < θ) (h0 : 0 < h) (mM : m ≤ M)
    (ht : (m + M) * ts c θ h ≤ 2) (σ0 : 0 < σ) (hσ : c + (1 - c) * (1 - m * ts c θ h) * σ ≤ σ ^ 2) {d f a : E}
    (T : 0 ≤ ⟪a - m • d, M • d - a⟫) :
    Sn c θ (d + θ • (f - h • a)) (c • (f - h • a)) ≤ σ ^ 2 * Sn c θ d f := by
  have b0 : 0 < 1 - c := by linarith
  have t0 : 0 ≤ ts c θ h := by unfold ts; positivity
  have er := err_le t0 mM ht T
  rw [step_eq c0 c1 θ0 h0]
  obtain ⟨w, hw⟩ : ∃ w, w = d + vs c θ • f := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = ts c θ h • a - d := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 - m * ts c θ h := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := by rw [hδ]; nlinarith
  rw [← he, ← hδ] at er
  unfold Sn
  rw [← hw, ← he]
  rw [← hδ] at hσ
  have n1 : ‖c • w - (1 - c) • e‖ ≤ c * ‖w‖ + (1 - c) * (δ * ‖d‖) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos c0, abs_of_pos b0]
    gcongr
  have n2 : ‖c • w - (1 - c) • e‖ ^ 2 ≤ (c * ‖w‖ + (1 - c) * (δ * ‖d‖)) ^ 2 := by gcongr
  obtain ⟨X, hX⟩ : ∃ X, X = ‖w‖ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ‖d‖ := ⟨_, rfl⟩
  have X0 : 0 ≤ X := hX ▸ norm_nonneg _
  have Y0 : 0 ≤ Y := hY ▸ norm_nonneg _
  obtain ⟨q, hq⟩ : ∃ q, q = (1 - c) * δ := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  rw [← hq] at hσ
  have key : c * Y ^ 2 + (c * X + q * Y) ^ 2 ≤ σ ^ 2 * (Y ^ 2 + c * X ^ 2) := by
    -- `σ (σ² S - S⁺) ≥ q c (σ X - Y)²`
    have hq2 : q * σ ≤ σ ^ 2 - c := by linarith
    have h1 : 0 ≤ (σ ^ 2 - c - q * σ) * (Y ^ 2 * (σ + q) + σ * c * X ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    have h2 : 0 ≤ q * c * (σ * X - Y) ^ 2 := by positivity
    have : 0 ≤ σ * (σ ^ 2 * (Y ^ 2 + c * X ^ 2) - (c * Y ^ 2 + (c * X + q * Y) ^ 2)) := by nlinarith
    have := nonneg_of_mul_nonneg_right this σ0
    linarith
  have e3 : c * ‖w‖ + (1 - c) * (δ * ‖d‖) = c * X + q * Y := by rw [hq, hX, hY]; ring
  rw [e3] at n2
  rw [← hX, ← hY]
  linarith

/-- An explicit upper bound for the factor. -/
theorem factor {c x : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    c + (1 - c) * (1 - x) * (1 - (1 - √c) * x) ≤ (1 - (1 - √c) * x) ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u, u = √c := ⟨_, rfl⟩
  have u0 : 0 ≤ u := hu ▸ sqrt_nonneg _
  have hc : c = u ^ 2 := by rw [hu, sq_sqrt c0]
  rw [← hu, hc]
  have : (1 - (1 - u) * x) ^ 2 - (u ^ 2 + (1 - u ^ 2) * (1 - x) * (1 - (1 - u) * x)) = u * (1 - u) ^ 2 * (x * (1 - x)) := by
    ring
  have : 0 ≤ u * (1 - u) ^ 2 * (x * (1 - x)) := by
    have : 0 ≤ x * (1 - x) := mul_nonneg x0 (by linarith)
    positivity
  linarith

/-- **Contraction with an explicit rate**: the factor is at most `1 - (1 - √c) m t`. -/
theorem contract_rate {c θ h m M : ℝ} (c0 : 0 < c) (c1 : c < 1) (θ0 : 0 < θ) (h0 : 0 < h) (m0 : 0 < m) (mM : m ≤ M)
    (ht : (m + M) * ts c θ h ≤ 2) {d f a : E} (T : 0 ≤ ⟪a - m • d, M • d - a⟫) :
    Sn c θ (d + θ • (f - h • a)) (c • (f - h • a)) ≤ (1 - (1 - √c) * (m * ts c θ h)) ^ 2 * Sn c θ d f := by
  have b0 : 0 < 1 - c := by linarith
  have t0 : 0 ≤ ts c θ h := by unfold ts; positivity
  have x1 : m * ts c θ h ≤ 1 := by nlinarith
  have s0 : 0 < √c := sqrt_pos.mpr c0
  have s1 : √c < 1 := by rw [sqrt_lt' one_pos]; simpa using c1
  have x0 : 0 ≤ m * ts c θ h := by positivity
  exact contract c0 c1 θ0 h0 mM ht (by nlinarith) (factor c0.le c1.le x0 x1) T

/-- `tanh x ≤ x`. -/
theorem tanh_bound {x : ℝ} (x0 : 0 ≤ x) : 1 - exp (-x) ^ 2 ≤ x * (1 + exp (-x) ^ 2) := by
  let g : ℝ → ℝ := fun x => x * (1 + exp (-2 * x)) - (1 - exp (-2 * x))
  have dg : ∀ x, HasDerivAt g (1 + exp (-2 * x) + x * (exp (-2 * x) * (-2)) + exp (-2 * x) * (-2)) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => exp (-2 * x)) (exp (-2 * x) * (-2)) x := by
      simpa using ((hasDerivAt_id x).const_mul (-2)).exp
    have h2 := ((hasDerivAt_id x).fun_mul (h1.const_add 1)).fun_sub (h1.const_sub 1)
    have e : 1 + exp (-2 * x) + x * (exp (-2 * x) * (-2)) + exp (-2 * x) * (-2) =
        1 * (1 + exp (-2 * x)) + id x * (exp (-2 * x) * (-2)) - -(exp (-2 * x) * (-2)) := by rw [id]; ring
    rw [e]; exact h2
  have m : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (dg x).continuousAt.continuousWithinAt)
      (fun x _ => (dg x).differentiableAt.differentiableWithinAt) fun x _ => ?_
    rw [(dg x).deriv]
    have h1 : 2 * x + 1 ≤ exp (2 * x) := add_one_le_exp _
    have h2 : exp (2 * x) * exp (-2 * x) = 1 := by rw [← exp_add]; simp
    have h3 := exp_pos (-2 * x)
    nlinarith [mul_le_mul_of_nonneg_right h1 h3.le]
  have h := m Set.self_mem_Ici x0 x0
  have e : exp (-x) ^ 2 = exp (-2 * x) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  simp only [g] at h
  norm_num at h
  rw [e]
  have : exp (-2 * x) = exp (-(2 * x)) := by congr 1; ring
  rw [this]; linarith

/-- For the refresh factor `c = e^{-γ h}` and the step `h` the rate is at least `(4/5) m h / γ`. -/
theorem rate_ge {γ h : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) :
    4 / 5 * (h / γ) ≤ (1 - √(exp (-γ * h))) * ts (exp (-γ * h)) (h * (1 + exp (-γ * h)) / 2) h := by
  obtain ⟨x, hx⟩ : ∃ x, x = γ * h / 2 := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have e1 : exp (-γ * h) = exp (-x) ^ 2 := by rw [← exp_nat_mul]; congr 1; rw [hx]; push_cast; ring
  have e2 : √(exp (-γ * h)) = exp (-x) := by rw [e1, sqrt_sq (exp_pos _).le]
  rw [e2, e1]
  obtain ⟨u, hu⟩ : ∃ u, u = exp (-x) := ⟨_, rfl⟩
  have u0 : 0 < u := hu ▸ exp_pos _
  have u1 : u < 1 := by rw [hu]; exact exp_lt_one_iff.mpr (by linarith)
  -- `(1 - u²)/(1 + u²) = tanh x ≤ x`
  have th : (1 - u ^ 2) ≤ x * (1 + u ^ 2) := by
    have h1 : 1 - u ^ 2 ≤ x * (1 + u ^ 2) := by rw [hu]; exact tanh_bound x0.le
    exact h1
  rw [← hu]
  unfold ts
  have hγ : h / γ = h ^ 2 / (2 * x) := by rw [hx]; field_simp
  rw [hγ]
  have b0 : 0 < 1 - u := by linarith
  have b1 : 0 < 1 - u ^ 2 := by nlinarith
  have e3 : (1 - u) * (h * (h * (1 + u ^ 2) / 2) * (1 + u ^ 2) / (1 - u ^ 2) ^ 2) =
      h ^ 2 / 2 * ((1 + u ^ 2) ^ 2 / ((1 + u) * (1 - u ^ 2))) := by
    have : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
    rw [this]; field_simp
  rw [e3]
  have e4 : 4 / 5 * (h ^ 2 / (2 * x)) = h ^ 2 / 2 * (4 / 5 / x) := by field_simp
  rw [e4]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ x0 (by positivity)]
  have : 4 / 5 * (1 + u) ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (u - 2 / 5)]
  calc 4 / 5 * ((1 + u) * (1 - u ^ 2)) = (4 / 5 * (1 + u)) * (1 - u ^ 2) := by ring
    _ ≤ (1 + u ^ 2) * (x * (1 + u ^ 2)) := by gcongr
    _ = _ := by ring

/-- The condition on the curvature in terms of the step and the friction: `(m + M) h² ≤ 4 tanh² (γ h / 2)`. -/
theorem cond_iff {γ h K : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) :
    K * ts (exp (-γ * h)) (h * (1 + exp (-γ * h)) / 2) h ≤ 2 ↔ K * h ^ 2 ≤ 4 * tanh (γ * h / 2) ^ 2 := by
  have c1 : exp (-γ * h) < 1 := exp_lt_one_iff.mpr (by nlinarith [mul_pos γ0 h0])
  have b0 : 0 < 1 - exp (-γ * h) := by linarith
  have p0 := exp_pos (-γ * h)
  have e : tanh (γ * h / 2) = (1 - exp (-γ * h)) / (1 + exp (-γ * h)) := by
    have q : exp (-γ * h) = exp (-(γ * h / 2)) * exp (-(γ * h / 2)) := by rw [← exp_add]; congr 1; ring
    have r : exp (γ * h / 2) * exp (-(γ * h / 2)) = 1 := by rw [← exp_add]; simp
    rw [tanh_eq, div_eq_div_iff (by positivity) (by positivity), q]
    linear_combination (2 * exp (-(γ * h / 2))) * r
  rw [e]
  obtain ⟨p, hp⟩ : ∃ p, p = exp (-γ * h) := ⟨_, rfl⟩
  rw [← hp] at b0 p0 ⊢
  have e1 : K * ts p (h * (1 + p) / 2) h = K * h ^ 2 * (1 + p) ^ 2 / (2 * (1 - p) ^ 2) := by
    unfold ts; field_simp
  have e2 : 4 * ((1 - p) / (1 + p)) ^ 2 = 4 * (1 - p) ^ 2 / (1 + p) ^ 2 := by field_simp
  rw [e1, e2, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor <;> intro H <;> linarith

/-- The position is controlled by the distance. -/
theorem pos_le {c h : ℝ} (c0 : 0 < c) (c1 : c < 1) (h0 : 0 < h) (x v : E) :
    ‖x‖ ^ 2 ≤ 2 * Sn c (h * (1 + c) / 2) (x + (h / 2) • v) v := by
  have b0 : 0 < 1 - c := by linarith
  obtain ⟨d, hd⟩ : ∃ d, d = x + (h / 2) • v := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = d + vs c (h * (1 + c) / 2) • v := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = c * (1 - c) / (1 + c) ^ 2 := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have q1 : q ≤ 1 / 8 := by rw [hq, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (3 * c - 1)]
  have q2 : q ≤ c := by rw [hq, div_le_iff₀ (by positivity)]; nlinarith [mul_pos c0 c0, mul_pos (mul_pos c0 c0) c0]
  have e : x = (1 + q) • d - q • w := by
    rw [hw, hd, hq]; unfold vs; match_scalars <;> field_simp <;> ring
  unfold Sn
  rw [← hd, ← hw]
  have n : ‖x‖ ≤ (1 + q) * ‖d‖ + q * ‖w‖ := by
    rw [e]; refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg q0, abs_of_nonneg (by linarith)]
  have n2 : ‖x‖ ^ 2 ≤ ((1 + q) * ‖d‖ + q * ‖w‖) ^ 2 := by gcongr
  have D0 := norm_nonneg d
  have W0 := norm_nonneg w
  have k1 : ((1 + q) * ‖d‖ + q * ‖w‖) ^ 2 ≤ (1 + q) * ((1 + q) * ‖d‖ ^ 2) * (1 + q) + (1 + q) * (q * ‖w‖ ^ 2) := by
    nlinarith [mul_nonneg q0 (sq_nonneg ((1 + q) * ‖d‖ - ‖w‖)), mul_nonneg (mul_nonneg q0 q0) (sq_nonneg ‖w‖)]
  have k2 : (1 + q) * ((1 + q) * ‖d‖ ^ 2) * (1 + q) ≤ 2 * ‖d‖ ^ 2 := by
    have : (1 + q) * (1 + q) * (1 + q) ≤ 2 := by nlinarith [mul_nonneg q0 q0, mul_nonneg (mul_nonneg q0 q0) q0]
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg ‖d‖)]
  have k3 : (1 + q) * (q * ‖w‖ ^ 2) ≤ 2 * (c * ‖w‖ ^ 2) := by
    have : (1 + q) * q ≤ 2 * c := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg ‖w‖)]
  linarith

end RTS.RateSharp
