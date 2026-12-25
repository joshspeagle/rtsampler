import RTS.Dynamics.Flow.FlowMap

/-!
# Two rays in a strong and almost constant field (paper: `thm:every-length`, far points)

The field is `K`-Lipschitz, and at a point `x₀` it is `F x₀ = λ e` with a unit vector `e` and a large number `λ`. Rays of length `T` that start within the distance `T` of `x₀`
see a field that differs from `λ e` by at most `g = 2 K T`.

* `cone`: a direction that starts within the distance `r` of `e` stays there.
* `decay`, `dir_dif`: the difference `η` of the directions of two such rays decays like `exp (-λ t / 2)`, up to a multiple of the difference `ξ` of the positions over `λ`.
* `speed`: with `B v = v - (e·v) e / 2`, the vector `λ ξ + B η` changes only slowly.
* `step`: `λ (ξ T - ξ 0) = B (η 0)` up to an error of the size `3 r² + O(1/λ)` relative to `η 0`, and `O(1)` relative to `ξ 0`.
-/

open Real Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.OntoRay

open Sampler FlowMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `|η|' ≤ b - α |η|`, written with squares, gives exponential decay to `b / α`. -/
theorem decay {η η' : ℝ → E} {α b T : ℝ} (α0 : 0 < α) (b0 : 0 ≤ b) (hd : ∀ t, HasDerivAt η (η' t) t)
    (hi : ∀ t ∈ Icc 0 T, ⟪η t, η' t⟫ ≤ b * ‖η t‖ - α * ‖η t‖ ^ 2) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖η t‖ ≤ exp (-(α * t)) * ‖η 0‖ + b / α := by
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  have dB : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (-(α * t)) * ‖η 0‖ + b / α + ε) (-(α * (exp (-(α * t)) * ‖η 0‖))) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => -(α * t)) (-α) t := by simpa using ((hasDerivAt_id t).const_mul α).fun_neg
    have h2 := ((h1.exp.mul_const ‖η 0‖).add_const (b / α)).add_const ε
    convert h2 using 1
    ring
  have pB : ∀ t : ℝ, 0 < exp (-(α * t)) * ‖η 0‖ + b / α + ε := fun t => by positivity
  have key := image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := T) (f := fun t => ‖η t‖ ^ 2) (f' := fun t => 2 * ⟪η t, η' t⟫)
    (B := fun t => (exp (-(α * t)) * ‖η 0‖ + b / α + ε) ^ 2) (B' := fun t => 2 * (exp (-(α * t)) * ‖η 0‖ + b / α + ε) * (-(α * (exp (-(α * t)) * ‖η 0‖))))
    (fun t _ => (hd t).norm_sq.continuousAt.continuousWithinAt) (fun t _ => (hd t).norm_sq.hasDerivWithinAt)
    (by
      have : (0 : ℝ) ≤ b / α := by positivity
      simp only [mul_zero, neg_zero, exp_zero, one_mul]
      gcongr; linarith)
    (fun t => by
      have h := (dB t).fun_pow 2
      simpa using h)
    (fun t ht he => by
      have e1 : ‖η t‖ = exp (-(α * t)) * ‖η 0‖ + b / α + ε := (pow_left_inj₀ (norm_nonneg _) (pB t).le two_ne_zero).mp he
      have h1 := hi t ⟨ht.1, ht.2.le⟩
      have e2 : α * (b / α) = b := mul_div_cancel₀ b α0.ne'
      set A := exp (-(α * t)) * ‖η 0‖ with hA
      rw [e1] at h1
      have h2 : 0 < (A + b / α + ε) * (α * ε) := mul_pos (pB t) (mul_pos α0 ε0)
      show 2 * ⟪η t, η' t⟫ < 2 * (A + b / α + ε) * (-(α * A))
      have e3 : b * (A + b / α + ε) - α * (A + b / α + ε) ^ 2 = (A + b / α + ε) * (-(α * A)) - (A + b / α + ε) * (α * ε) + (A + b / α + ε) * (b - α * (b / α)) := by ring
      rw [e2, sub_self, mul_zero, add_zero] at e3
      linarith) ht
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (pB t).le two_ne_zero).mp key

/-- `B v = v - (e·v) e / 2`. -/
noncomputable def bal (e v : E) : E := v - (⟪e, v⟫ / 2) • e

theorem bal_sub (e v w : E) : bal e (v - w) = bal e v - bal e w := by simp only [bal, inner_sub_right]; module

theorem bal_add (e v w : E) : bal e (v + w) = bal e v + bal e w := by simp only [bal, inner_add_right]; module

theorem norm_bal_le {e : E} (he : ‖e‖ = 1) (v : E) : ‖bal e v‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [bal, norm_sub_sq_real, norm_smul, inner_smul_right, he, real_inner_comm e v, mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ⟪e, v⟫]

/-- The differences of two unit vectors near `e` are almost orthogonal to `e`. -/
theorem inner_dif {e u₁ u₂ : E} {r : ℝ} (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (r1 : ‖u₁ - e‖ ≤ r) (r2 : ‖u₂ - e‖ ≤ r) :
    |⟪e, u₂ - u₁⟫| ≤ r * ‖u₂ - u₁‖ := by
  have e1 : ⟪e, u₂ - u₁⟫ = -(⟪u₁ - e, u₂ - u₁⟫ + ⟪u₂ - e, u₂ - u₁⟫) / 2 := by
    have a1 : ⟪u₁, u₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
    have a2 : ⟪u₂, u₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
    simp only [inner_sub_left, inner_sub_right]
    rw [a1, a2, real_inner_comm u₁ u₂]
    ring
  have h3 := (abs_real_inner_le_norm (u₁ - e) (u₂ - u₁)).trans (mul_le_mul_of_nonneg_right r1 (norm_nonneg _))
  have h4 := (abs_real_inner_le_norm (u₂ - e) (u₂ - u₁)).trans (mul_le_mul_of_nonneg_right r2 (norm_nonneg _))
  rw [e1, abs_div, abs_neg, abs_two, div_le_iff₀ two_pos]
  linarith [abs_add_le ⟪u₁ - e, u₂ - u₁⟫ ⟪u₂ - e, u₂ - u₁⟫]

/-- The component along `e` of a unit vector near `e`. -/
theorem inner_near {e u : E} (he : ‖e‖ = 1) (hu : ‖u‖ = 1) : ⟪e, u⟫ = 1 - ‖u - e‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, he, hu, real_inner_comm]; ring

/-- The change of `⟪η, η'⟫`: the difference of the directions of two rays is damped by the mean of the components of the field along them. -/
theorem damp {u₁ u₂ : E} (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (f₁ f₂ : E) :
    ⟪u₂ - u₁, tang f₂ u₂ - tang f₁ u₁⟫ = ⟪u₂ - u₁, f₂ - f₁⟫ - (⟪u₁, f₁⟫ + ⟪u₂, f₂⟫) / 2 * ‖u₂ - u₁‖ ^ 2 := by
  have a1 : ⟪u₁, u₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have a2 : ⟪u₂, u₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  rw [← real_inner_self_eq_norm_sq]
  simp only [tang, inner_sub_left, inner_sub_right, inner_smul_right]
  rw [a1, a2, real_inner_comm u₁ u₂]
  ring

/-- **The rate of change of `λ ξ + B η`.** -/
theorem speed {e u₁ u₂ f₁ f₂ : E} {lam g d r : ℝ} (l0 : 0 ≤ lam) (r0 : 0 ≤ r) (he : ‖e‖ = 1) (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1)
    (r1 : ‖u₁ - e‖ ≤ r) (r2 : ‖u₂ - e‖ ≤ r) (hf : ‖f₁ - lam • e‖ ≤ g) (hd : ‖f₂ - f₁‖ ≤ d) :
    ‖lam • (u₂ - u₁) + bal e (tang f₂ u₂ - tang f₁ u₁)‖ ≤ (3 / 2 * lam * r ^ 2 + 2 * g) * ‖u₂ - u₁‖ + d := by
  have a1 := inner_near he h1
  have a2 := inner_near he h2
  obtain ⟨G, hG⟩ : ∃ G, G = f₁ - lam • e := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = ⟪e, u₁⟫ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ⟪e, u₂⟫ := ⟨_, rfl⟩
  have ee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have id1 : lam • (u₂ - u₁) + bal e (tang f₂ u₂ - tang f₁ u₁) = lam • ((1 - q) • bal e (u₂ - u₁) + (p - q) • bal e (u₁ - e)) +
      bal e (tang (f₂ - f₁) u₂ + (-⟪u₂, G⟫ • (u₂ - u₁) - ⟪u₂ - u₁, G⟫ • u₁)) := by
    have e1 : f₁ = lam • e + G := by rw [hG]; abel
    have e2 : f₂ = lam • e + G + (f₂ - f₁) := by rw [← e1]; abel
    obtain ⟨D, hD⟩ : ∃ D, D = f₂ - f₁ := ⟨_, rfl⟩
    rw [← hD] at e2 ⊢
    rw [e2, e1]
    simp only [bal, tang, inner_add_right, inner_sub_right, inner_smul_right, inner_sub_left, ee, ← hp, ← hq, real_inner_comm e u₁, real_inner_comm e u₂]
    module
  have b1 : ‖(1 - q) • bal e (u₂ - u₁)‖ ≤ r ^ 2 / 2 * ‖u₂ - u₁‖ := by
    rw [norm_smul, Real.norm_eq_abs, hq, a2, sub_sub_cancel, abs_of_nonneg (by positivity)]
    gcongr
    exact norm_bal_le he _
  have b2 : ‖(p - q) • bal e (u₁ - e)‖ ≤ r ^ 2 * ‖u₂ - u₁‖ := by
    have h3 := inner_dif h1 h2 r1 r2
    rw [inner_sub_right, ← hp, ← hq, abs_sub_comm] at h3
    rw [norm_smul, Real.norm_eq_abs]
    calc |p - q| * ‖bal e (u₁ - e)‖ ≤ (r * ‖u₂ - u₁‖) * r := by gcongr; exact (norm_bal_le he _).trans r1
      _ = _ := by ring
  have b3 : ‖tang (f₂ - f₁) u₂‖ ≤ d := (norm_tang_le _ h2).trans hd
  have b4 : ‖-⟪u₂, G⟫ • (u₂ - u₁)‖ ≤ g * ‖u₂ - u₁‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    gcongr
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [h2, one_mul, hG]; exact hf
  have b5 : ‖⟪u₂ - u₁, G⟫ • u₁‖ ≤ g * ‖u₂ - u₁‖ := by
    rw [norm_smul, Real.norm_eq_abs, h1, mul_one]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_comm, hG]; gcongr
  rw [id1]
  calc _ ≤ ‖lam • ((1 - q) • bal e (u₂ - u₁) + (p - q) • bal e (u₁ - e))‖ + ‖bal e (tang (f₂ - f₁) u₂ + (-⟪u₂, G⟫ • (u₂ - u₁) - ⟪u₂ - u₁, G⟫ • u₁))‖ := norm_add_le _ _
    _ ≤ lam * (r ^ 2 / 2 * ‖u₂ - u₁‖ + r ^ 2 * ‖u₂ - u₁‖) + (d + (g * ‖u₂ - u₁‖ + g * ‖u₂ - u₁‖)) := by
        gcongr
        · rw [norm_smul, Real.norm_of_nonneg l0]
          gcongr
          exact (norm_add_le _ _).trans (add_le_add b1 b2)
        · exact (norm_bal_le he _).trans ((norm_add_le _ _).trans (add_le_add b3 ((norm_sub_le _ _).trans (add_le_add b4 b5))))
    _ = _ := by ring

/-- **A direction near the field stays there.** -/
theorem cone {F : E → E} {γ : ℝ → Phase E} (h : IsRay F γ) {e : E} (he : ‖e‖ = 1) {lam g r T : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (g0 : 0 ≤ g) (hl : 4 * g < lam * r ^ 2)
    (hF : ∀ t ∈ Icc 0 T, ‖F (γ t).1 - lam • e‖ ≤ g) (h0 : ‖((γ 0).2 : E) - e‖ ≤ r) {t : ℝ} (ht : t ∈ Icc 0 T) : ‖((γ t).2 : E) - e‖ ≤ r := by
  have hd : ∀ t, HasDerivAt (fun t => ((γ t).2 : E) - e) (tang (F (γ t).1) (γ t).2) t := fun t => (h t).2.sub_const e
  have key := image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := T) (f := fun t => ‖((γ t).2 : E) - e‖ ^ 2)
    (f' := fun t => 2 * ⟪((γ t).2 : E) - e, tang (F (γ t).1) (γ t).2⟫) (B := fun _ => r ^ 2) (B' := fun _ => 0)
    (fun t _ => (hd t).norm_sq.continuousAt.continuousWithinAt) (fun t _ => (hd t).norm_sq.hasDerivWithinAt) (by gcongr) (fun t => hasDerivAt_const t _)
    (fun t ht hs => by
      have hu : ‖((γ t).2 : E)‖ = 1 := norm_dir _
      have hG := hF t ⟨ht.1, ht.2.le⟩
      obtain ⟨u, eu⟩ : ∃ u : E, u = (γ t).2 := ⟨_, rfl⟩
      obtain ⟨G, eG⟩ : ∃ G, G = F (γ t).1 - lam • e := ⟨_, rfl⟩
      have eF : F (γ t).1 = lam • e + G := by rw [eG]; abel
      have hp := inner_near he hu
      simp only [← eu] at hs hp hu ⊢
      rw [← eG] at hG
      rw [hs] at hp
      have ee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
      have id1 : ⟪u - e, tang (F (γ t).1) u⟫ = -(lam * (1 - ⟪e, u⟫ ^ 2) + (⟪e, G⟫ - ⟪e, u⟫ * ⟪u, G⟫)) := by
        rw [inner_sub_left, inner_tang, hu, eF]
        simp only [tang, inner_add_right, inner_sub_right, inner_smul_right, ee, real_inner_comm e u]
        ring
      have b1 : |⟪e, G⟫| ≤ g := (abs_real_inner_le_norm _ _).trans (by rw [he, one_mul]; exact hG)
      have b2 : |⟪u, G⟫| ≤ g := (abs_real_inner_le_norm _ _).trans (by rw [hu, one_mul]; exact hG)
      have b3 : |⟪e, u⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans (by rw [he, hu, one_mul])
      have b4 : |⟪e, u⟫ * ⟪u, G⟫| ≤ g := by rw [abs_mul]; exact (mul_le_mul b3 b2 (abs_nonneg _) zero_le_one).trans (one_mul g).le
      have r2 : r ^ 2 ≤ 1 := pow_le_one₀ r0 r1
      have l0 : 0 ≤ lam := by
        by_contra hc
        push Not at hc
        nlinarith [sq_nonneg r]
      have b5 : 3 / 4 * r ^ 2 ≤ 1 - ⟪e, u⟫ ^ 2 := by rw [hp]; nlinarith [sq_nonneg r]
      have b6 := mul_le_mul_of_nonneg_left b5 l0
      rw [id1]
      linarith [(abs_le.mp b1).1, (abs_le.mp b4).2]) ht
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) r0 two_ne_zero).mp key

theorem hasDerivAt_bal (e : E) {η : ℝ → E} {η' : E} {t : ℝ} (h : HasDerivAt η η' t) : HasDerivAt (fun t => bal e (η t)) (bal e η') t := by
  have h1 : HasDerivAt (fun t => ⟪e, η t⟫) ⟪e, η'⟫ t := by simpa using (hasDerivAt_const t e).inner ℝ h
  exact h.fun_sub ((h1.div_const 2).smul_const e)

/-- **The end point of a ray in a strong field, as a function of the start.** For two rays of length `T` in a `K`-Lipschitz field, which start near a point where the field is `λ e` and in
directions within the distance `r` of `e`. -/
theorem step [FiniteDimensional ℝ E] {F : E → E} {K T r : ℝ} (hF : ∀ x y, ‖F x - F y‖ ≤ K * ‖x - y‖) (K0 : 0 ≤ K) (T0 : 0 < T) (r0 : 0 < r) (r1 : r ≤ 1 / 2) :
    ∃ C lam₀ : ℝ, 0 ≤ C ∧ 1 ≤ lam₀ ∧ ∀ lam ≥ lam₀, ∀ x₀ e : E, ‖e‖ = 1 → F x₀ = lam • e → ∀ z₁ z₂ : Phase E, ‖z₁.1 - x₀‖ ≤ T → ‖z₂.1 - x₀‖ ≤ T →
      ‖(z₁.2 : E) - e‖ ≤ r → ‖(z₂.2 : E) - e‖ ≤ r →
        ‖lam • ((flow F T z₂).1 - (flow F T z₁).1 - (z₂.1 - z₁.1)) - bal e ((z₂.2 : E) - z₁.2)‖ ≤
          (3 * r ^ 2 + C / lam) * ‖(z₂.2 : E) - z₁.2‖ + C * ‖z₂.1 - z₁.1‖ := by
  have lF : LocallyLipschitz F := (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun x y => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K K0]; exact hF x y).locallyLipschitz
  obtain ⟨g, hg⟩ : ∃ g, g = 2 * K * T := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by rw [hg]; positivity
  refine ⟨4 * g + 2 / T + 4 * K * (2 * T + 2), 4 * g / r ^ 2 + 1, by positivity, by linarith [show 0 ≤ 4 * g / r ^ 2 by positivity], ?_⟩
  intro lam hlam x₀ e he hx₀ z₁ z₂ s1 s2 d1 d2
  have l1 : 1 ≤ lam := le_trans (by linarith [show 0 ≤ 4 * g / r ^ 2 by positivity]) hlam
  have l0 : 0 < lam := by linarith
  have hl : 4 * g < lam * r ^ 2 := by
    have h1 : 4 * g / r ^ 2 < lam := by linarith
    exact (div_lt_iff₀ (by positivity)).mp h1
  have r2 : r ^ 2 ≤ 1 / 4 := by nlinarith
  have gl : g ≤ lam / 16 := by nlinarith
  -- the rays
  have ray : ∀ z : Phase E, IsRay F fun t => flow F t z := isRay_flow lF
  have pos : ∀ z : Phase E, ‖z.1 - x₀‖ ≤ T → ∀ t ∈ Icc 0 T, ‖F (flow F t z).1 - lam • e‖ ≤ g := fun z hz t ht => by
    rw [← hx₀, hg]
    refine (hF _ _).trans ?_
    have h1 := disp_flow lF t z
    rw [abs_of_nonneg ht.1] at h1
    have h2 : ‖(flow F t z).1 - x₀‖ ≤ 2 * T := by
      calc _ = ‖((flow F t z).1 - z.1) + (z.1 - x₀)‖ := by congr 1; abel
        _ ≤ t + T := (norm_add_le _ _).trans (add_le_add h1 hz)
        _ ≤ _ := by linarith [ht.2]
    calc K * ‖(flow F t z).1 - x₀‖ ≤ K * (2 * T) := by gcongr
      _ = _ := by ring
  have dir : ∀ z : Phase E, ‖z.1 - x₀‖ ≤ T → ‖(z.2 : E) - e‖ ≤ r → ∀ t ∈ Icc 0 T, ‖((flow F t z).2 : E) - e‖ ≤ r := fun z hz hr t ht =>
    cone (ray z) he r0.le (by linarith) g0 hl (pos z hz) (by simpa only [flow_zero lF] using hr) ht
  have coer : ∀ z : Phase E, ‖z.1 - x₀‖ ≤ T → ‖(z.2 : E) - e‖ ≤ r → ∀ t ∈ Icc 0 T, lam / 2 ≤ ⟪((flow F t z).2 : E), F (flow F t z).1⟫ := fun z hz hr t ht => by
    have h1 := pos z hz t ht
    have h2 := dir z hz hr t ht
    have hu : ‖((flow F t z).2 : E)‖ = 1 := norm_dir _
    have h3 := inner_near he hu
    have h4 : ⟪((flow F t z).2 : E), F (flow F t z).1⟫ = lam * ⟪e, ((flow F t z).2 : E)⟫ + ⟪((flow F t z).2 : E), F (flow F t z).1 - lam • e⟫ := by
      rw [inner_sub_right, inner_smul_right, real_inner_comm e]; ring
    have h5 : |⟪((flow F t z).2 : E), F (flow F t z).1 - lam • e⟫| ≤ g := (abs_real_inner_le_norm _ _).trans (by rw [hu, one_mul]; exact h1)
    have h6 : ‖((flow F t z).2 : E) - e‖ ^ 2 ≤ r ^ 2 := by gcongr
    have h7 : lam * (7 / 8) ≤ lam * ⟪e, ((flow F t z).2 : E)⟫ := by
      gcongr; rw [h3]; linarith
    rw [h4]
    linarith [(abs_le.mp h5).1]
  -- the differences of the positions and of the directions
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ → E, ξ = fun t => (flow F t z₂).1 - (flow F t z₁).1 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ → E, η = fun t => ((flow F t z₂).2 : E) - (flow F t z₁).2 := ⟨_, rfl⟩
  obtain ⟨η', hη'⟩ : ∃ η' : ℝ → E, η' = fun t => tang (F (flow F t z₂).1) (flow F t z₂).2 - tang (F (flow F t z₁).1) (flow F t z₁).2 := ⟨_, rfl⟩
  have dξ : ∀ t, HasDerivAt ξ (η t) t := fun t => by rw [hξ, hη]; exact (ray z₂ t).1.fun_sub (ray z₁ t).1
  have dη : ∀ t, HasDerivAt η (η' t) t := fun t => by rw [hη, hη']; exact (ray z₂ t).2.fun_sub (ray z₁ t).2
  have ξ0 : ξ 0 = z₂.1 - z₁.1 := by simp only [hξ, flow_zero lF]
  have η0 : η 0 = (z₂.2 : E) - z₁.2 := by simp only [hη, flow_zero lF]
  have cξ : Continuous ξ := continuous_iff_continuousAt.mpr fun t => (dξ t).continuousAt
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr T0.le) cξ.norm.continuousOn
  obtain ⟨N, hN⟩ : ∃ N, N = ‖ξ t₀‖ := ⟨_, rfl⟩
  have N0 : 0 ≤ N := hN ▸ norm_nonneg _
  have leN : ∀ t ∈ Icc 0 T, ‖ξ t‖ ≤ N := fun t ht => by rw [hN]; exact hmax ht
  have dF : ∀ t ∈ Icc 0 T, ‖F (flow F t z₂).1 - F (flow F t z₁).1‖ ≤ K * N := fun t ht => (hF _ _).trans (by
    have := leN t ht
    rw [hξ] at this
    gcongr)
  obtain ⟨a, ha⟩ : ∃ a, a = ‖η 0‖ := ⟨_, rfl⟩
  have a0 : 0 ≤ a := ha ▸ norm_nonneg _
  obtain ⟨α, hα⟩ : ∃ α, α = lam / 2 := ⟨_, rfl⟩
  have α0 : 0 < α := by rw [hα]; positivity
  -- the difference of the directions decays
  have hdec : ∀ t ∈ Icc 0 T, ‖η t‖ ≤ exp (-(α * t)) * a + K * N / α := fun t ht => by
    rw [ha]
    refine decay α0 (by positivity) dη (fun t ht => ?_) ht
    have h1 := damp (norm_dir (flow F t z₁).2) (norm_dir (flow F t z₂).2) (F (flow F t z₁).1) (F (flow F t z₂).1)
    have h2 := coer z₁ s1 d1 t ht
    have h3 := coer z₂ s2 d2 t ht
    have h4 : ⟪η t, F (flow F t z₂).1 - F (flow F t z₁).1⟫ ≤ K * N * ‖η t‖ := (real_inner_le_norm _ _).trans (by
      rw [mul_comm]; gcongr; exact dF t ht)
    have h5 : α * ‖η t‖ ^ 2 ≤ (⟪((flow F t z₁).2 : E), F (flow F t z₁).1⟫ + ⟪((flow F t z₂).2 : E), F (flow F t z₂).1⟫) / 2 * ‖η t‖ ^ 2 := by
      gcongr; rw [hα]; linarith
    have h6 : ⟪η t, η' t⟫ = ⟪η t, F (flow F t z₂).1 - F (flow F t z₁).1⟫ -
        (⟪((flow F t z₁).2 : E), F (flow F t z₁).1⟫ + ⟪((flow F t z₂).2 : E), F (flow F t z₂).1⟫) / 2 * ‖η t‖ ^ 2 := by
      simp only [hη, hη']; exact h1
    rw [h6]; linarith
  -- a primitive of the bound
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun t => a / α * (1 - exp (-(α * t))) + K * N / α * t := ⟨_, rfl⟩
  have dP : ∀ t, HasDerivAt P (exp (-(α * t)) * a + K * N / α) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => -(α * t)) (-α) t := by simpa using ((hasDerivAt_id t).const_mul α).fun_neg
    have h2 : HasDerivAt (fun t : ℝ => a / α * (1 - exp (-(α * t))) + K * N / α * t) (a / α * -(exp (-(α * t)) * -α) + K * N / α * 1) t :=
      ((h1.exp.const_sub 1).const_mul (a / α)).fun_add ((hasDerivAt_id' t).const_mul (K * N / α))
    rw [hP]
    exact h2.congr_deriv (by field_simp)
  have P0 : P 0 = 0 := by simp [hP]
  have PT : ∀ t ∈ Icc 0 T, P t ≤ (a + K * N * T) / α := fun t ht => by
    rw [hP]
    have h1 : a / α * (1 - exp (-(α * t))) ≤ a / α * 1 := by gcongr; linarith [exp_pos (-(α * t))]
    have h2 : K * N / α * t ≤ K * N / α * T := by gcongr; exact ht.2
    calc _ ≤ a / α * 1 + K * N / α * T := add_le_add h1 h2
      _ = _ := by ring
  -- the size of the difference of the positions
  have hpos : ∀ t ∈ Icc 0 T, ‖ξ t - ξ 0‖ ≤ (a + K * N * T) / α := fun t ht => by
    refine (image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := T) (f := fun t => ξ t - ξ 0) (f' := η) (B := P) (B' := fun t => exp (-(α * t)) * a + K * N / α)
      (cξ.sub continuous_const).continuousOn (fun t _ => ((dξ t).sub_const _).hasDerivWithinAt) (by simp [P0]) dP (fun t ht => hdec t ⟨ht.1, ht.2.le⟩) ht).trans (PT t ht)
  have KT : K * T = g / 2 := by rw [hg]; ring
  have Nle : N ≤ 2 * ‖ξ 0‖ + 4 * a / lam := by
    have h1 := hpos t₀ ht₀
    have h2 : N ≤ ‖ξ 0‖ + (a + K * N * T) / α := by
      rw [hN]
      calc ‖ξ t₀‖ = ‖ξ 0 + (ξ t₀ - ξ 0)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by rw [← hN]; gcongr)
    have h3 : (a + K * N * T) / α = 2 * a / lam + g / lam * N := by
      rw [show K * N * T = K * T * N by ring, KT, hα]; field_simp
    have h4 : g / lam ≤ 1 / 2 := by rw [div_le_iff₀ l0]; linarith
    have h5 : g / lam * N ≤ 1 / 2 * N := by gcongr
    rw [h3] at h2
    have h6 : 4 * a / lam = 2 * (2 * a / lam) := by ring
    rw [h6]; linarith
  -- the vector `λ ξ + B η`
  obtain ⟨c, hc⟩ : ∃ c, c = 3 / 2 * lam * r ^ 2 + 2 * g := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have hQ : ‖lam • (ξ T - ξ 0) + (bal e (η T) - bal e (η 0))‖ ≤ c * ((a + K * N * T) / α) + K * N * T := by
    have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := T) (f := fun t => lam • (ξ t - ξ 0) + (bal e (η t) - bal e (η 0)))
      (f' := fun t => lam • η t + bal e (η' t)) (B := fun t => c * P t + K * N * t) (B' := fun t => c * (exp (-(α * t)) * a + K * N / α) + K * N * 1)
      (fun t _ => ((((dξ t).sub_const _).const_smul lam).fun_add ((hasDerivAt_bal e (dη t)).sub_const _)).continuousAt.continuousWithinAt)
      (fun t _ => ((((dξ t).sub_const _).const_smul lam).fun_add ((hasDerivAt_bal e (dη t)).sub_const _)).hasDerivWithinAt)
      (by simp [P0]) (fun t => ((dP t).const_mul c).fun_add ((hasDerivAt_id' t).const_mul (K * N)))
      (fun t ht => by
        have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
        have h2 := speed l0.le r0.le he (norm_dir (flow F t z₁).2) (norm_dir (flow F t z₂).2) (dir z₁ s1 d1 t ht') (dir z₂ s2 d2 t ht') (pos z₁ s1 t ht') (dF t ht')
        have h3 : ‖lam • η t + bal e (η' t)‖ ≤ c * ‖η t‖ + K * N := by simp only [hη, hη', hc]; exact h2
        refine h3.trans ?_
        rw [mul_one]
        gcongr
        exact hdec t ht') (right_mem_Icc.mpr T0.le)
    refine h1.trans ?_
    have := PT T (right_mem_Icc.mpr T0.le)
    gcongr
  have hηT : ‖η T‖ ≤ 2 / T * a / lam + 2 * (K * N) / lam := by
    refine (hdec T (right_mem_Icc.mpr T0.le)).trans (add_le_add ?_ (le_of_eq (by rw [hα]; field_simp)))
    have h1 : exp (-(α * T)) ≤ 1 / (α * T) := by
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp (α * T)])
    calc exp (-(α * T)) * a ≤ 1 / (α * T) * a := by gcongr
      _ = _ := by rw [hα]; field_simp
  have cα : c / α = 3 * r ^ 2 + 4 * g / lam := by rw [hc, hα]; field_simp; ring
  have gl' : 4 * g / lam ≤ 1 / 4 := by rw [div_le_iff₀ l0]; linarith
  have li : 2 / lam ≤ 2 := by rw [div_le_iff₀ l0]; linarith
  rw [← ξ0, ← η0, ← ha]
  have e1 : lam • ((flow F T z₂).1 - (flow F T z₁).1 - ξ 0) - bal e (η 0) = lam • (ξ T - ξ 0) + (bal e (η T) - bal e (η 0)) - bal e (η T) := by
    simp only [hξ]; abel
  have KN0 : 0 ≤ K * N := by positivity
  have f1 : c * ((a + K * N * T) / α) = (3 * r ^ 2 + 4 * g / lam) * a + (3 * r ^ 2 + 4 * g / lam) * (K * N * T) := by rw [← cα]; ring
  have f2 : (3 * r ^ 2 + 4 * g / lam) * (K * N * T) ≤ 1 * (K * N * T) := by gcongr; linarith
  have f3 : 2 * (K * N) / lam ≤ 2 * (K * N) := by
    calc 2 * (K * N) / lam = 2 / lam * (K * N) := by ring
      _ ≤ _ := by gcongr
  have f4 : K * (2 * T + 2) * N ≤ K * (2 * T + 2) * (2 * ‖ξ 0‖ + 4 * a / lam) := by gcongr
  have f5 : 0 ≤ (4 * g + 2 / T + 2 * K * (2 * T + 2)) * ‖ξ 0‖ := by positivity
  rw [e1]
  calc _ ≤ c * ((a + K * N * T) / α) + K * N * T + (2 / T * a / lam + 2 * (K * N) / lam) := (norm_sub_le _ _).trans (add_le_add hQ ((norm_bal_le he _).trans hηT))
    _ ≤ (3 * r ^ 2 + 4 * g / lam) * a + 2 / T * a / lam + K * (2 * T + 2) * (2 * ‖ξ 0‖ + 4 * a / lam) := by rw [f1]; linarith
    _ ≤ (3 * r ^ 2 + 4 * g / lam) * a + 2 / T * a / lam + K * (2 * T + 2) * (2 * ‖ξ 0‖ + 4 * a / lam) + (4 * g + 2 / T + 2 * K * (2 * T + 2)) * ‖ξ 0‖ := by linarith
    _ = _ := by ring

end RTS.OntoRay
