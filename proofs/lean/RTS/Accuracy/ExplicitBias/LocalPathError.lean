import RTS.Accuracy.ExplicitBias.HamiltonianPreservesTarget

/-!
# The local error along one path (paper: `thm:explicit-bias`)

`Seg s q p` says that `q' = p` and `p' = s(q)`. Lemma `size` bounds such a motion on `[0, τ]` when `M τ² ≤ 1/8`, `vel_two` expands its
velocity to second order and `mid_two` compares the points `q(τ) - τ p(τ)` of two motions from the same position. `step_err` combines them:
one step of the algorithm agrees with "motion for the time `τ = h/2`, noise, motion for the time `τ`" up to terms of third order in `h`.
`start_sep` bounds the distance of two motions that start from the same position with different velocities.
-/

open Set Filter Topology Metric Real

namespace RTS.NearPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {M M₃ τ : ℝ}

/-- A function that starts from zero and whose derivative is at most `C r ^ k`. -/
theorem grow {f f' : ℝ → E} {C : ℝ} (k : ℕ) (hf : ∀ r, HasDerivAt f (f' r) r) (h0 : f 0 = 0) (hb : ∀ r ∈ Icc 0 τ, ‖f' r‖ ≤ C * r ^ k) :
    ∀ r ∈ Icc 0 τ, ‖f r‖ ≤ C * (r ^ (k + 1) / (k + 1)) := by
  intro r hr
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := f) (f' := f') (a := 0) (b := τ) (B := fun r => C * (r ^ (k + 1) / (k + 1)))
    (B' := fun r => C * r ^ k) (fun r _ => (hf r).continuousAt.continuousWithinAt) (fun r _ => (hf r).hasDerivWithinAt) ?_ (fun r => ?_)
    (fun r hr => hb r ⟨hr.1, hr.2.le⟩) hr
  · rw [h0]; simp
  · have h := ((hasDerivAt_pow (k + 1) r).div_const ((k : ℝ) + 1)).const_mul C
    refine h.congr_deriv ?_
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp

/-- A motion with position `q` and velocity `p`. -/
structure Seg (s : E → E) (q p : ℝ → E) : Prop where
  pos : ∀ r, HasDerivAt q (p r) r
  vel : ∀ r, HasDerivAt p (s (q r)) r

/-- The bound on the score along a motion with the initial score `S` and speed `u`. -/
noncomputable def Sb (M τ S u : ℝ) : ℝ := 16 / 15 * (S + M * τ * u)

/-- The bound on the mean speed. -/
noncomputable def Ub (M τ S u : ℝ) : ℝ := u + τ / 2 * Sb M τ S u

theorem Sb_nonneg {S u : ℝ} (M0 : 0 ≤ M) (t0 : 0 ≤ τ) (S0 : 0 ≤ S) (u0 : 0 ≤ u) : 0 ≤ Sb M τ S u := by unfold Sb; positivity

theorem Ub_nonneg {S u : ℝ} (M0 : 0 ≤ M) (t0 : 0 ≤ τ) (S0 : 0 ≤ S) (u0 : 0 ≤ u) : 0 ≤ Ub M τ S u := by
  have := Sb_nonneg M0 t0 S0 u0; unfold Ub; positivity

/-- **The size of a motion.** -/
theorem size {q p : ℝ → E} (Q : Seg s q p) (M0 : 0 ≤ M) (lip : ∀ x y, ‖s x - s y‖ ≤ M * ‖x - y‖) (t0 : 0 ≤ τ) (ht : M * τ ^ 2 ≤ 1 / 8) :
    ∀ r ∈ Icc 0 τ, ‖s (q r)‖ ≤ Sb M τ ‖s (q 0)‖ ‖p 0‖ ∧ ‖q r - q 0‖ ≤ Ub M τ ‖s (q 0)‖ ‖p 0‖ * r ∧
      ‖q r - q 0 - r • p 0‖ ≤ Sb M τ ‖s (q 0)‖ ‖p 0‖ * (r ^ 2 / 2) := by
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun r => (Q.pos r).continuousAt
  obtain ⟨r₀, h0, hm⟩ := (isCompact_Icc (a := 0) (b := τ)).exists_isMaxOn ⟨0, le_rfl, t0⟩ ((cq.sub continuous_const).norm (f := fun r => q r - q 0)).continuousOn
  obtain ⟨R, hR⟩ : ∃ R, R = ‖q r₀ - q 0‖ := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ‖s (q 0)‖ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ‖p 0‖ := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; exact norm_nonneg _
  have u0 : 0 ≤ u := by rw [hu]; exact norm_nonneg _
  have R0 : 0 ≤ R := by rw [hR]; exact norm_nonneg _
  have mx : ∀ r ∈ Icc 0 τ, ‖q r - q 0‖ ≤ R := fun r hr => by rw [hR]; exact hm hr
  have s1 : ∀ r ∈ Icc 0 τ, ‖s (q r)‖ ≤ S + M * R := fun r hr => by
    have a := lip (q r) (q 0)
    have b := norm_sub_norm_le (s (q r)) (s (q 0))
    have c := mul_le_mul_of_nonneg_left (mx r hr) M0
    rw [hS]; linarith
  have two : ∀ S', (∀ r ∈ Icc 0 τ, ‖s (q r)‖ ≤ S') → ∀ r ∈ Icc 0 τ, ‖q r - q 0 - r • p 0‖ ≤ S' * (r ^ 2 / 2) := fun S' hS' => by
    have a := grow (τ := τ) (f := fun r => p r - p 0) (f' := fun r => s (q r)) (C := S') 0 (fun r => (Q.vel r).sub_const _) (sub_self _)
      fun r hr => by rw [pow_zero, mul_one]; exact hS' r hr
    have b := grow (τ := τ) (f := fun r => q r - q 0 - r • p 0) (f' := fun r => p r - p 0) (C := S') 1
      (fun r => (((Q.pos r).sub_const _).sub ((hasDerivAt_id r).smul_const (p 0))).congr_deriv (by simp)) (by simp)
      fun r hr => (a r hr).trans (le_of_eq (by norm_num))
    exact fun r hr => (b r hr).trans (le_of_eq (by norm_num))
  have pos : ∀ S', 0 ≤ S' → (∀ r ∈ Icc 0 τ, ‖s (q r)‖ ≤ S') → ∀ r ∈ Icc 0 τ, ‖q r - q 0‖ ≤ (u + τ / 2 * S') * r := fun S' S0' hS' r hr => by
    have a := two S' hS' r hr
    have b : ‖q r - q 0‖ ≤ ‖q r - q 0 - r • p 0‖ + ‖r • p 0‖ := by
      calc _ = ‖(q r - q 0 - r • p 0) + r • p 0‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg hr.1, ← hu] at b
    have c : S' * (r ^ 2 / 2) ≤ τ / 2 * S' * r := by
      have := mul_nonneg (mul_nonneg S0' hr.1) (sub_nonneg.mpr hr.2)
      nlinarith
    linarith
  have key : S + M * R ≤ Sb M τ S u := by
    have a := pos (S + M * R) (by positivity) s1 r₀ h0
    rw [← hR] at a
    have a2 : R ≤ (u + τ / 2 * (S + M * R)) * τ := a.trans (by gcongr; exact h0.2)
    have a3 := mul_le_mul_of_nonneg_left a2 M0
    have a4 : M * ((u + τ / 2 * (S + M * R)) * τ) = M * τ * u + M * τ ^ 2 / 2 * (S + M * R) := by ring
    have a5 : M * τ ^ 2 / 2 * (S + M * R) ≤ 1 / 16 * (S + M * R) := by
      have : 0 ≤ S + M * R := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) this
    unfold Sb; linarith
  rw [← hS, ← hu]
  have s2 : ∀ r ∈ Icc 0 τ, ‖s (q r)‖ ≤ Sb M τ S u := fun r hr => (s1 r hr).trans key
  exact fun r hr => ⟨s2 r hr, pos _ (Sb_nonneg M0 t0 S0 u0) s2 r hr, two _ s2 r hr⟩

/-- Second order expansion of the score. -/
theorem taylor {Ds : E → E →L[ℝ] E} (hs : ∀ x, HasFDerivAt s (Ds x) x) (h3 : ∀ x y, ‖Ds x - Ds y‖ ≤ M₃ * ‖x - y‖) (x w : E) :
    ‖s (x + w) - s x - Ds x w‖ ≤ M₃ / 2 * ‖w‖ ^ 2 := by
  have l : ∀ r : ℝ, HasDerivAt (fun r : ℝ => x + r • w) w r := fun r => by
    simpa using ((hasDerivAt_id r).smul_const w).const_add x
  have d : ∀ r : ℝ, HasDerivAt (fun r : ℝ => s (x + r • w) - s x - r • Ds x w) ((Ds (x + r • w) - Ds x) w) r := fun r => by
    have a := (hs (x + r • w)).comp_hasDerivAt r (l r)
    refine ((a.sub_const (s x)).sub ((hasDerivAt_id r).smul_const (Ds x w))).congr_deriv ?_
    simp
  have g := grow (τ := 1) (C := M₃ * ‖w‖ ^ 2) 1 d (by simp) (fun r hr => by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have := h3 (x + r • w) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1] at this
    calc _ ≤ M₃ * (r * ‖w‖) * ‖w‖ := by gcongr
      _ = _ := by ring) 1 ⟨zero_le_one, le_rfl⟩
  simp only [one_smul] at g
  refine g.trans (le_of_eq ?_); norm_num; ring

/-- **The velocity to second order.** -/
theorem vel_two {q p : ℝ → E} (Q : Seg s q p) (M0 : 0 ≤ M) {Ds : E → E →L[ℝ] E} (hs : ∀ x, HasFDerivAt s (Ds x) x)
    (h3 : ∀ x y, ‖Ds x - Ds y‖ ≤ M₃ * ‖x - y‖) (M30 : 0 ≤ M₃) (hM : ∀ x, ‖Ds x‖ ≤ M) {S' U' : ℝ} (U0 : 0 ≤ U')
    (h1 : ∀ r ∈ Icc 0 τ, ‖q r - q 0‖ ≤ U' * r) (h2 : ∀ r ∈ Icc 0 τ, ‖q r - q 0 - r • p 0‖ ≤ S' * (r ^ 2 / 2)) :
    ∀ r ∈ Icc 0 τ, ‖p r - p 0 - r • s (q 0) - (r ^ 2 / 2) • Ds (q 0) (p 0)‖ ≤ (M₃ * U' ^ 2 + M * S') * (r ^ 3 / 6) := by
  have d : ∀ r, HasDerivAt (fun r => p r - p 0 - r • s (q 0) - (r ^ 2 / 2) • Ds (q 0) (p 0)) (s (q r) - s (q 0) - r • Ds (q 0) (p 0)) r :=
    fun r => by
      have a := ((hasDerivAt_pow 2 r).div_const 2).smul_const (Ds (q 0) (p 0))
      refine ((((Q.vel r).sub_const (p 0)).sub ((hasDerivAt_id r).smul_const (s (q 0)))).sub a).congr_deriv ?_
      simp
  have g := grow (τ := τ) (C := (M₃ * U' ^ 2 + M * S') / 2) 2 d (by simp) fun r hr => by
    have e : s (q r) - s (q 0) - r • Ds (q 0) (p 0) =
        (s (q 0 + (q r - q 0)) - s (q 0) - Ds (q 0) (q r - q 0)) + Ds (q 0) (q r - q 0 - r • p 0) := by
      rw [add_sub_cancel, map_sub (Ds (q 0)) (q r - q 0), map_smul]; abel
    rw [e]
    have a1 := (taylor hs h3 (q 0) (q r - q 0)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h1 r hr) 2) (by positivity))
    have a2 := ((Ds (q 0)).le_opNorm (q r - q 0 - r • p 0)).trans (mul_le_mul (hM _) (h2 r hr) (norm_nonneg _) M0)
    refine (norm_add_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_)); ring
  exact fun r hr => (g r hr).trans (le_of_eq (by push_cast; ring))

/-- The point `q - r p` stays close to the start. -/
theorem mid_one {q p : ℝ → E} (Q : Seg s q p) {S' : ℝ} (h : ∀ r ∈ Icc 0 τ, ‖s (q r)‖ ≤ S') :
    ∀ r ∈ Icc 0 τ, ‖q r - r • p r - q 0‖ ≤ S' * (r ^ 2 / 2) := by
  have d : ∀ r, HasDerivAt (fun r => q r - r • p r - q 0) (-(r • s (q r))) r := fun r => by
    refine (((Q.pos r).sub ((hasDerivAt_id r).smul (Q.vel r))).sub_const (q 0)).congr_deriv ?_
    simp
  have g := grow (τ := τ) (C := S') 1 d (by simp) fun r hr => by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hr.1, pow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (h r hr) hr.1
  exact fun r hr => (g r hr).trans (le_of_eq (by norm_num))

/-- **The points `q - r p` of two motions from the same position.** -/
theorem mid_two {q₁ p₁ q₂ p₂ : ℝ → E} (Q₁ : Seg s q₁ p₁) (Q₂ : Seg s q₂ p₂) (e : q₁ 0 = q₂ 0) (M0 : 0 ≤ M)
    (lip : ∀ x y, ‖s x - s y‖ ≤ M * ‖x - y‖) {U₁ U₂ : ℝ} (h1 : ∀ r ∈ Icc 0 τ, ‖q₁ r - q₁ 0‖ ≤ U₁ * r)
    (h2 : ∀ r ∈ Icc 0 τ, ‖q₂ r - q₂ 0‖ ≤ U₂ * r) :
    ∀ r ∈ Icc 0 τ, ‖(q₁ r - r • p₁ r) - (q₂ r - r • p₂ r)‖ ≤ M * (U₁ + U₂) * (r ^ 3 / 3) := by
  have d : ∀ r, HasDerivAt (fun r => (q₁ r - r • p₁ r) - (q₂ r - r • p₂ r)) (-(r • (s (q₁ r) - s (q₂ r)))) r := fun r => by
    refine (((Q₁.pos r).sub ((hasDerivAt_id r).smul (Q₁.vel r))).sub ((Q₂.pos r).sub ((hasDerivAt_id r).smul (Q₂.vel r)))).congr_deriv ?_
    simp only [id_eq, one_smul]; module
  have g := grow (τ := τ) (C := M * (U₁ + U₂)) 2 d (by simp [e]) fun r hr => by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hr.1]
    have a : ‖q₁ r - q₂ r‖ ≤ (U₁ + U₂) * r := by
      calc _ = ‖(q₁ r - q₁ 0) - (q₂ r - q₂ 0)‖ := by rw [e]; congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add (h1 r hr) (h2 r hr)).trans (le_of_eq (by ring)))
    have b := (lip (q₁ r) (q₂ r)).trans (mul_le_mul_of_nonneg_left a M0)
    calc _ ≤ r * (M * ((U₁ + U₂) * r)) := mul_le_mul_of_nonneg_left b hr.1
      _ = _ := by ring
  exact fun r hr => (g r hr).trans (le_of_eq (by push_cast; ring))

/-- **The local error.** `(q₁, p₁)` is the first half backwards in time from the state `(X, V)` and `(q₂, p₂)` the second half from
`(X, V')` with `V' = K V + 2 τ n`. The algorithm starts from the end `(q₁ τ, -p₁ τ)` of the first motion, with the damping `K'` and the noise
`n'` at its midpoint `y`, and arrives at the velocity `w`. -/
theorem step_err {q₁ p₁ q₂ p₂ : ℝ → E} (Q₁ : Seg s q₁ p₁) (Q₂ : Seg s q₂ p₂) (M0 : 0 ≤ M) {Ds : E → E →L[ℝ] E}
    (hs : ∀ x, HasFDerivAt s (Ds x) x) (h3 : ∀ x y, ‖Ds x - Ds y‖ ≤ M₃ * ‖x - y‖) (M30 : 0 ≤ M₃) (hM : ∀ x, ‖Ds x‖ ≤ M)
    (lip : ∀ x y, ‖s x - s y‖ ≤ M * ‖x - y‖) (t0 : 0 ≤ τ) (ht : M * τ ^ 2 ≤ 1 / 8) {X V V' y w n n' : E} {K K' : E →L[ℝ] E} {k : ℝ}
    (x1 : q₁ 0 = X) (v1 : p₁ 0 = -V) (x2 : q₂ 0 = X) (v2 : p₂ 0 = V') (hV : V' = K V + (2 * τ) • n) (hy : y = q₁ τ - τ • p₁ τ)
    (hw : w = K' (-p₁ τ) + (2 * τ) • (s y + n')) (k0 : 0 ≤ k) (hK : ∀ a, ‖a - K' a‖ ≤ k * ‖a‖) {S₁ U₁ S₂ U₂ : ℝ}
    (hS₁ : S₁ = Sb M τ ‖s X‖ ‖V‖) (hU₁ : U₁ = Ub M τ ‖s X‖ ‖V‖) (hS₂ : S₂ = Sb M τ ‖s X‖ ‖V'‖) (hU₂ : U₂ = Ub M τ ‖s X‖ ‖V'‖) :
    ‖X - y‖ ≤ S₁ * (τ ^ 2 / 2) ∧
    ‖p₂ τ - w‖ ≤ ‖(K - K') V‖ + 2 * τ * ‖n - n'‖ + k * (S₁ * τ) + M * ‖V' - V‖ * (τ ^ 2 / 2) +
      (M₃ * (U₁ ^ 2 + U₂ ^ 2) + M * (S₁ + S₂)) * (τ ^ 3 / 6) + M * S₁ * τ ^ 3 ∧
    ‖q₂ τ - (y + τ • w)‖ ≤ τ * ‖p₂ τ - w‖ + M * (U₁ + U₂) * (τ ^ 3 / 3) := by
  have mτ : τ ∈ Icc 0 τ := ⟨t0, le_rfl⟩
  have z1 := size Q₁ M0 lip t0 ht
  have z2 := size Q₂ M0 lip t0 ht
  rw [x1, v1, norm_neg, ← hS₁, ← hU₁] at z1
  rw [x2, v2, ← hS₂, ← hU₂] at z2
  have U10 : 0 ≤ U₁ := by rw [hU₁]; exact Ub_nonneg M0 t0 (norm_nonneg _) (norm_nonneg _)
  have U20 : 0 ≤ U₂ := by rw [hU₂]; exact Ub_nonneg M0 t0 (norm_nonneg _) (norm_nonneg _)
  have S10 : 0 ≤ S₁ := by rw [hS₁]; exact Sb_nonneg M0 t0 (norm_nonneg _) (norm_nonneg _)
  have a1 := vel_two Q₁ M0 hs h3 M30 hM U10 (S' := S₁) (fun r hr => by rw [x1]; exact (z1 r hr).2.1)
    (fun r hr => by rw [x1, v1]; exact (z1 r hr).2.2) τ mτ
  have a2 := vel_two Q₂ M0 hs h3 M30 hM U20 (S' := S₂) (fun r hr => by rw [x2]; exact (z2 r hr).2.1)
    (fun r hr => by rw [x2, v2]; exact (z2 r hr).2.2) τ mτ
  have b1 := mid_one Q₁ (S' := S₁) (fun r hr => (z1 r hr).1) τ mτ
  have b2 := mid_two Q₂ Q₁ (by rw [x1, x2]) M0 lip (fun r hr => by rw [x2]; exact (z2 r hr).2.1)
    (fun r hr => by rw [x1]; exact (z1 r hr).2.1) τ mτ
  have c1 := grow (τ := τ) (f := fun r => p₁ r - p₁ 0) (C := S₁) 0 (fun r => (Q₁.vel r).sub_const _) (sub_self _)
    (fun r hr => by rw [pow_zero, mul_one]; exact (z1 r hr).1) τ mτ
  rw [x1, v1] at a1
  rw [x2, v2] at a2
  rw [x1, ← hy] at b1
  rw [v1] at c1
  have c1' : ‖p₁ τ - -V‖ ≤ S₁ * τ := c1.trans (le_of_eq (by norm_num))
  have Xy : ‖X - y‖ ≤ S₁ * (τ ^ 2 / 2) := by rw [norm_sub_rev]; exact b1
  refine ⟨Xy, ?_, ?_⟩
  · have e : p₂ τ - w = (K - K') V + (2 * τ) • (n - n') - ((p₁ τ - -V) - K' (p₁ τ - -V)) +
        (p₁ τ - -V - τ • s X - (τ ^ 2 / 2) • Ds X (-V)) + (p₂ τ - V' - τ • s X - (τ ^ 2 / 2) • Ds X V') +
        (τ ^ 2 / 2) • Ds X (V' - V) + (2 * τ) • (s X - s y) := by
      have e1 : Ds X (V' - V) = Ds X V' - Ds X V := map_sub _ _ _
      have e2 : Ds X (-V) = -Ds X V := map_neg _ _
      have e3 : K' (p₁ τ - -V) = K' V - K' (-p₁ τ) := by rw [map_sub, map_neg, map_neg]; abel
      have e4 : (K - K') V = K V - K' V := rfl
      rw [e1, e2, e3, e4, hw]
      have : K V = V' - (2 * τ) • n := by rw [hV]; abel
      rw [this]; module
    rw [e]
    have t1 : ‖(2 * τ) • (n - n')‖ = 2 * τ * ‖n - n'‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have t2 : ‖(p₁ τ - -V) - K' (p₁ τ - -V)‖ ≤ k * (S₁ * τ) := (hK _).trans (mul_le_mul_of_nonneg_left c1' k0)
    have t3 : ‖(τ ^ 2 / 2) • Ds X (V' - V)‖ ≤ M * ‖V' - V‖ * (τ ^ 2 / 2) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
      gcongr
      exact ((Ds X).le_opNorm _).trans (by gcongr; exact hM X)
    have t4 : ‖(2 * τ) • (s X - s y)‖ ≤ M * S₁ * τ ^ 3 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ 2 * τ * (M * (S₁ * (τ ^ 2 / 2))) := by gcongr; exact (lip X y).trans (by gcongr)
        _ = _ := by ring
    calc _ ≤ ‖(K - K') V‖ + ‖(2 * τ) • (n - n')‖ + ‖(p₁ τ - -V) - K' (p₁ τ - -V)‖ +
          ‖p₁ τ - -V - τ • s X - (τ ^ 2 / 2) • Ds X (-V)‖ + ‖p₂ τ - V' - τ • s X - (τ ^ 2 / 2) • Ds X V'‖ +
          ‖(τ ^ 2 / 2) • Ds X (V' - V)‖ + ‖(2 * τ) • (s X - s y)‖ := by
          refine (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
            (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)) _)) _)) _)
      _ ≤ _ := by rw [t1]; linarith
  · have e : q₂ τ - (y + τ • w) = τ • (p₂ τ - w) + ((q₂ τ - τ • p₂ τ) - (q₁ τ - τ • p₁ τ)) := by rw [hy]; module
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) (b2.trans (le_of_eq (by ring))))
    rw [norm_smul, Real.norm_of_nonneg t0]

/-- **Two motions from the same position with different velocities.** -/
theorem start_sep {q₁ p₁ q₂ p₂ : ℝ → E} (Q₁ : Seg s q₁ p₁) (Q₂ : Seg s q₂ p₂) (e : q₁ 0 = q₂ 0) (M0 : 0 ≤ M)
    (lip : ∀ x y, ‖s x - s y‖ ≤ M * ‖x - y‖) (t0 : 0 ≤ τ) (ht : M * τ ^ 2 ≤ 1 / 8) :
    ‖q₁ τ - q₂ τ‖ ≤ 16 / 15 * τ * ‖p₁ 0 - p₂ 0‖ ∧ ‖p₁ τ - p₂ τ‖ ≤ 17 / 15 * ‖p₁ 0 - p₂ 0‖ := by
  have cq : Continuous fun r => q₁ r - q₂ r := continuous_iff_continuousAt.mpr fun r => ((Q₁.pos r).sub (Q₂.pos r)).continuousAt
  obtain ⟨r₀, h0, hm⟩ := (isCompact_Icc (a := 0) (b := τ)).exists_isMaxOn ⟨0, le_rfl, t0⟩ cq.norm.continuousOn
  obtain ⟨R, hR⟩ : ∃ R, R = ‖q₁ r₀ - q₂ r₀‖ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = ‖p₁ 0 - p₂ 0‖ := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hR]; exact norm_nonneg _
  have d0 : 0 ≤ d := by rw [hd]; exact norm_nonneg _
  have mx : ∀ r ∈ Icc 0 τ, ‖q₁ r - q₂ r‖ ≤ R := fun r hr => by rw [hR]; exact hm hr
  have a := grow (τ := τ) (f := fun r => p₁ r - p₂ r - (p₁ 0 - p₂ 0)) (C := M * R) 0 (fun r => ((Q₁.vel r).sub (Q₂.vel r)).sub_const _)
    (sub_self _) fun r hr => by rw [pow_zero, mul_one]; exact (lip _ _).trans (mul_le_mul_of_nonneg_left (mx r hr) M0)
  have b := grow (τ := τ) (f := fun r => q₁ r - q₂ r - r • (p₁ 0 - p₂ 0)) (f' := fun r => p₁ r - p₂ r - (p₁ 0 - p₂ 0)) (C := M * R) 1
    (fun r => (((Q₁.pos r).sub (Q₂.pos r)).sub ((hasDerivAt_id r).smul_const (p₁ 0 - p₂ 0))).congr_deriv (by simp)) (by simp [e])
    fun r hr => (a r hr).trans (le_of_eq (by norm_num))
  have c : ∀ r ∈ Icc 0 τ, ‖q₁ r - q₂ r‖ ≤ τ * d + 1 / 16 * R := fun r hr => by
    have k : ‖q₁ r - q₂ r‖ ≤ ‖q₁ r - q₂ r - r • (p₁ 0 - p₂ 0)‖ + ‖r • (p₁ 0 - p₂ 0)‖ := by
      calc _ = ‖(q₁ r - q₂ r - r • (p₁ 0 - p₂ 0)) + r • (p₁ 0 - p₂ 0)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg hr.1, ← hd] at k
    have k2 := b r hr
    have k3 : M * R * (r ^ (1 + 1) / ((1 : ℕ) + 1)) ≤ 1 / 16 * R := by
      have : r ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hr.1 hr.2 2
      have := mul_le_mul_of_nonneg_left this M0
      norm_num
      nlinarith
    have k4 : r * d ≤ τ * d := mul_le_mul_of_nonneg_right hr.2 d0
    linarith
  have R1 : R ≤ 16 / 15 * τ * d := by
    have := c r₀ h0
    rw [← hR] at this; linarith
  have mτ : τ ∈ Icc 0 τ := ⟨t0, le_rfl⟩
  rw [← hd]
  refine ⟨(mx τ mτ).trans R1, ?_⟩
  have k : ‖p₁ τ - p₂ τ‖ ≤ ‖p₁ τ - p₂ τ - (p₁ 0 - p₂ 0)‖ + d := by
    rw [hd]
    calc _ = ‖(p₁ τ - p₂ τ - (p₁ 0 - p₂ 0)) + (p₁ 0 - p₂ 0)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have k2 := a τ mτ
  norm_num at k2
  have k3 : M * R * τ ≤ 2 / 15 * d := by
    calc _ ≤ M * (16 / 15 * τ * d) * τ := by gcongr
      _ = 16 / 15 * (M * τ ^ 2) * d := by ring
      _ ≤ 16 / 15 * (1 / 8) * d := by gcongr
      _ = _ := by ring
  linarith

end RTS.NearPath
