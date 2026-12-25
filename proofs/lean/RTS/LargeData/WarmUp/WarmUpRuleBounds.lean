import RTS.Directional.StepRule.VelocityUnderStepRule
import RTS.Directional.NoiseLimit.NoiseLimitMatrix
import RTS.Directional.StepRule.MeasuredStepRule

/-!
# The bounds of the step rule for any curvature and any thresholds (paper: `thm:warm-up`)

`z` bounds the mean covariance of the kick noise, `g` bounds `h² H`, and `r tanh (γ h / 2)` bounds the mean excess of the largest
eigenvalue of a half estimate over the cut `3/2`. The limit of the second moments of `x - m` lies between `lo z g` and `up z g r`
times `H⁻¹`, and the limit of the second moment of `b · v` between `lo z g` and `up z g r / uu z g` times `|b|²`. The numbers of
`thm:step-rule` belong to `z = 0.4`, `g = 0.16` and `r = 0.41`.
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.AlgoTwo RTS.NoiseLimit RTS.NfxForm RTS.DampCov RTS.DampLimit
open scoped RealInnerProductSpace

namespace RTS.WarmBounds

/-- `1 - q / 4`, where `q = 19/16 z + g` bounds the noise and the curvature of a step. -/
noncomputable def uu (z g : ℝ) : ℝ := 1 - (19 / 16 * z + g) / 4

/-- The factor in the lower bound. -/
noncomputable def lo (z g : ℝ) : ℝ := min (uu z g) 0.94

/-- The factor in the upper bound. -/
noncomputable def up (z g r : ℝ) : ℝ := max (1.1875 - 0.2645 / uu z g)⁻¹ (1 + r / (4 * uu z g ^ 2))

variable {z g r : ℝ}

theorem uu_ge (q3 : 19 / 16 * z + g ≤ 3) : 1 / 4 ≤ uu z g := by unfold uu; linarith

theorem uu_le (z0 : 0 ≤ z) (g0 : 0 ≤ g) : uu z g ≤ 1 := by unfold uu; linarith

theorem den {u : ℝ} (u1 : 1 / 4 ≤ u) : 0 < 1.1875 - 0.2645 / u := by
  have : 0.2645 / u ≤ 0.2645 / (1 / 4) := by gcongr
  norm_num at this ⊢
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {R : Ω → E →L[ℝ] E} {v : Ω → E} {H : E →L[ℝ] E} {m : E} {h γ : ℝ}

/-- **The limit of the chain with two halves** and the cut `3/2`, for every size of the noise and of the curvature with
`19/16 z + g ≤ 3`. -/
theorem bounds (T : Half μ R v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (z0 : 0 ≤ z) (g0 : 0 < g) (q3 : 19 / 16 * z + g ≤ 3) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2)
    (hz : ∀ e, ∑ a, μ a * ⟪R a e, e⟫ ≤ z * ‖e‖ ^ 2) {l : Ω → ℝ} (l0 : ∀ a, 0 ≤ l a)
    (hl : ∀ a x, ⟪R a x, x⟫ ≤ (3 / 2 + l a) * ‖x‖ ^ 2)
    (hr : ∑ a, μ a * l a ≤ r * tanh (γ * h / 2)) :
    Range m H (chain2 μ R v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h))) (lo z g) (up z g r) := by
  have u1 := uu_ge q3
  have u2 := uu_le z0 g0.le
  have dn := den u1
  have qe : (1 + 3 / 2 / 8) * z + g = 19 / 16 * z + g := by ring
  have ue : 1 - ((1 + 3 / 2 / 8) * z + g) / 4 = uu z g := by rw [qe]; rfl
  have u0 : 0 < uu z g := by linarith
  have th : (1 + exp (-γ * h)) / (1 - exp (-γ * h)) = (tanh (γ * h / 2))⁻¹ := by
    rw [← AlgoRule.tanh_eq, neg_mul, inv_div]
  have tp : 0 < tanh (γ * h / 2) := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr (by positivity)) (cosh_pos _)
  obtain ⟨I, h1, Γ, h2, h3⟩ := half_gen (m := m) (ω := 3 / 2) (z := z) (g := g) (a₀ := (1.1875 - 0.2645 / uu z g)⁻¹)
    (k₀ := 1 / (4 * uu z g ^ 2)) T (by norm_num) (by norm_num) (by rw [qe]; positivity) (by rw [qe]; linarith)
    (by
      refine (one_le_inv₀ dn).mpr ?_
      have : 0.2645 / 1 ≤ 0.2645 / uu z g := by gcongr
      norm_num at this ⊢
      linarith)
    (by positivity)
    (by
      unfold Gu
      rw [ue]
      rw [inv_mul_eq_div, le_div_iff₀ dn, one_mul]
      have : 1083 / 4096 / uu z g ≤ 0.2645 / uu z g := by gcongr; norm_num
      calc 1.1875 - 0.2645 / uu z g ≤ 19 / 16 - 1083 / 4096 / uu z g := by norm_num at this ⊢; linarith
        _ = _ := by ring)
    (by rw [ue]; apply le_of_eq; field_simp)
    sH posH h0 hγ hH (fun e => (T.below e).trans (hz e)) l0 hl
  refine halves_matrix (by norm_num) T ⟨I, h1, Γ, fun y => ?_, h3⟩
  have p := inv_form posH h1 y
  obtain ⟨a1, a2⟩ := h2 y
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ p) a1
    rw [ue]
    unfold lo
    refine min_le_min le_rfl ?_
    unfold Gl; norm_num
  · refine a2.trans (mul_le_mul_of_nonneg_right ?_ p)
    unfold up
    refine max_le_max le_rfl ?_
    rw [th]
    have k := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 1 / (4 * uu z g ^ 2) * (tanh (γ * h / 2))⁻¹)
    calc 1 + 1 / (4 * uu z g ^ 2) * (∑ a, μ a * l a) * (tanh (γ * h / 2))⁻¹
        = 1 + 1 / (4 * uu z g ^ 2) * (tanh (γ * h / 2))⁻¹ * ∑ a, μ a * l a := by ring
      _ ≤ 1 + 1 / (4 * uu z g ^ 2) * (tanh (γ * h / 2))⁻¹ * (r * tanh (γ * h / 2)) := by linarith
      _ = _ := by field_simp

/-- The statement about the velocity for a family of laws `F X k`, the law after `k` steps from the start `X`: the second moment
of `b · v` converges geometrically to a number between `a` and `c` times `|b|²`. -/
def Speed (m : E) (F : Measure (E × E) → ℕ → Measure (E × E)) (a c : ℝ) : Prop :=
  ∃ Θ : E → ℝ, (∀ b, a * ‖b‖ ^ 2 ≤ Θ b ∧ Θ b ≤ c * ‖b‖ ^ 2) ∧
    ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k b,
      |∫ w, ⟪b, w.2⟫ ^ 2 ∂F X k - Θ b| ≤ C * ρ ^ k * ‖b‖ ^ 2

/-- Both statements of `thm:step-rule`(ii) for a family of laws. The positions have second moments between `a` and `b` times
`H⁻¹` in the limit, and the velocities between `a` and `c` times the identity. -/
def Keeps (m : E) (H : E →L[ℝ] E) (F : Measure (E × E) → ℕ → Measure (E × E)) (a b c : ℝ) : Prop :=
  Range m H F a b ∧ Speed m F a c

/-- **The velocity of the chain with two halves**, under the assumptions of `bounds`. -/
theorem speed (T : Half μ R v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (z0 : 0 ≤ z) (g0 : 0 < g) (q3 : 19 / 16 * z + g ≤ 3) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2)
    (hz : ∀ e, ∑ a, μ a * ⟪R a e, e⟫ ≤ z * ‖e‖ ^ 2) {l : Ω → ℝ} (l0 : ∀ a, 0 ≤ l a)
    (hl : ∀ a x, ⟪R a x, x⟫ ≤ (3 / 2 + l a) * ‖x‖ ^ 2)
    (hr : ∑ a, μ a * l a ≤ r * tanh (γ * h / 2)) :
    Speed m (chain2 μ R v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h))) (lo z g) (up z g r / uu z g) := by
  have u1 := uu_ge q3
  have u2 := uu_le z0 g0.le
  have dn := den u1
  have u0 : 0 < uu z g := by linarith
  have ue : 1 - (19 / 16 * z + g) / 4 = uu z g := rfl
  obtain ⟨r3, r4⟩ := refresh hγ h0
  have c1 : exp (-γ * h) < 1 := by rw [exp_lt_one_iff]; nlinarith [mul_pos hγ h0]
  have c0 := exp_pos (-γ * h)
  have th : tanh (γ * h / 2) = (1 - exp (-γ * h)) / (1 + exp (-γ * h)) := by rw [← AlgoRule.tanh_eq, neg_mul]
  rw [th] at hr
  have a0 : 1 ≤ (1.1875 - 0.2645 / uu z g)⁻¹ := by
    refine (one_le_inv₀ dn).mpr ?_
    have : 0.2645 / 1 ≤ 0.2645 / uu z g := by gcongr
    norm_num at this ⊢
    linarith
  have a1 : (1.1875 - 0.2645 / uu z g)⁻¹ ≤ up z g r := le_max_left _ _
  have a2 : 1 + r / (4 * uu z g ^ 2) ≤ up z g r := le_max_right _ _
  have C1 := fun e => (T.below (ω := 3 / 2) e).trans (hz e)
  obtain ⟨I, V, -, hV, Γ, b1, l1⟩ := RevAHeat.split_all (m := m) (n := nv v) (H := H) (ζ := 3 / 4) (q := 19 / 16 * z + g)
    (a := up z g r) (t := 1) (L := ∑ a, μ a * l a) (T.pair (ω := 3 / 2) (by norm_num)) (by norm_num) sH posH h0 r3 r4 c0.le
    T.noise_mean (by norm_num) (fun e => by have := (T.pair (ω := 3 / 2) (by norm_num)).U_le e; norm_num at this ⊢; exact this)
    (by positivity) (by linarith) (fun x => by linarith [C1 x, hH x]) (fun e => by rw [T.noise_cov]; exact T.below e)
    (fun e => by rw [T.noise_cov]; exact T.missed l0 hl e) (a0.trans a1) one_pos
    (sum_nonneg fun a _ => mul_nonneg (T.p0 a) (l0 a))
    (by
      have k : 1.1875 - 0.2645 / uu z g ≤ 1 - 3 / 4 / 4 * Gu (3 / 2) (19 / 16 * z + g) := by
        unfold Gu
        rw [ue]
        have : 1083 / 4096 / uu z g ≤ 0.2645 / uu z g := by gcongr; norm_num
        calc 1.1875 - 0.2645 / uu z g ≤ 19 / 16 - 1083 / 4096 / uu z g := by norm_num at this ⊢; linarith
          _ = _ := by ring
      calc (1 : ℝ) = (1.1875 - 0.2645 / uu z g)⁻¹ * (1.1875 - 0.2645 / uu z g) := (inv_mul_cancel₀ dn.ne').symm
        _ ≤ _ := mul_le_mul a1 k dn.le (by linarith))
    (by
      rw [ue]
      have p1 : 0 < 1 + exp (-γ * h) := by linarith
      have d : 0 ≤ 1 - exp (-γ * h) := by linarith
      have k1 := mul_le_mul_of_nonneg_right hr p1.le
      have k2 : r * ((1 - exp (-γ * h)) / (1 + exp (-γ * h))) * (1 + exp (-γ * h)) = r * (1 - exp (-γ * h)) := by field_simp
      rw [k2] at k1
      refine k1.trans ?_
      have k3 := mul_le_mul_of_nonneg_left (by linarith : r / (4 * uu z g ^ 2) ≤ up z g r - 1)
        (mul_nonneg (by positivity) d : 0 ≤ 4 * uu z g ^ 2 * (1 - exp (-γ * h)))
      calc _ = 4 * uu z g ^ 2 * (1 - exp (-γ * h)) * (r / (4 * uu z g ^ 2)) := by field_simp
        _ ≤ _ := k3)
  have g' : ∀ b : E, Gs I V (0, b) = ⟪b, V b⟫ := fun b => by simp [Gs]
  have lw : lo z g ≤ min (1 - (19 / 16 * z + g) / 4) (1 + 3 / 4 / 4 * Gl (3 / 2))⁻¹ := min_le_min le_rfl (by unfold Gl; norm_num)
  have l00 : 0 ≤ lo z g := le_min u0.le (by norm_num)
  have up0 : 0 ≤ up z g r := by linarith
  refine ⟨fun b => Γ (0, b), fun b => ⟨?_, ?_⟩, fun X hX => ?_⟩
  · have a := (b1 (0, b)).1
    rw [g'] at a
    have n0 : 0 ≤ ‖b‖ ^ 2 := sq_nonneg _
    calc _ ≤ lo z g * ⟪b, V b⟫ := mul_le_mul_of_nonneg_left (hV b).1 l00
      _ ≤ _ := mul_le_mul_of_nonneg_right lw (n0.trans (hV b).1)
      _ ≤ _ := a
  · have a := (b1 (0, b)).2
    rw [g'] at a
    have q : ⟪b, V b⟫ ≤ ‖b‖ ^ 2 / uu z g := by rw [le_div_iff₀ u0, mul_comm]; exact (hV b).2
    calc _ ≤ _ := a
      _ ≤ up z g r * (‖b‖ ^ 2 / uu z g) := mul_le_mul_of_nonneg_left q up0
      _ = _ := by ring
  · obtain ⟨K, ρ, K0, ρ0, ρ1, k⟩ := l1 X hX
    refine ⟨K * (uu z g)⁻¹, ρ, by positivity, ρ0, ρ1, fun j b => ?_⟩
    have a := k j (0, b)
    rw [g'] at a
    simp only [NoiseLimit.lin, inner_zero_left, zero_add] at a
    have q : ⟪b, V b⟫ ≤ ‖b‖ ^ 2 / uu z g := by rw [le_div_iff₀ u0, mul_comm]; exact (hV b).2
    unfold chain2
    refine a.trans ?_
    calc _ ≤ K * ρ ^ j * (‖b‖ ^ 2 / uu z g) := mul_le_mul_of_nonneg_left q (by positivity)
      _ = _ := by ring

/-- `bounds` and `speed` together. -/
theorem keeps (T : Half μ R v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (z0 : 0 ≤ z) (g0 : 0 < g) (q3 : 19 / 16 * z + g ≤ 3) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2)
    (hz : ∀ e, ∑ a, μ a * ⟪R a e, e⟫ ≤ z * ‖e‖ ^ 2) {l : Ω → ℝ} (l0 : ∀ a, 0 ≤ l a)
    (hl : ∀ a x, ⟪R a x, x⟫ ≤ (3 / 2 + l a) * ‖x‖ ^ 2)
    (hr : ∑ a, μ a * l a ≤ r * tanh (γ * h / 2)) :
    Keeps m H (chain2 μ R v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h))) (lo z g) (up z g r) (up z g r / uu z g) :=
  ⟨bounds T sH posH h0 hγ z0 g0 q3 hH hz l0 hl hr, speed T sH posH h0 hγ z0 g0 q3 hH hz l0 hl hr⟩

theorem keeps_mono (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) {F : Measure (E × E) → ℕ → Measure (E × E)} {a a' b b' c c' : ℝ}
    (h1 : a' ≤ a) (h2 : b ≤ b') (h3 : c ≤ c') (k : Keeps m H F a b c) : Keeps m H F a' b' c' := by
  obtain ⟨⟨I, S, hI, sS, k1, k2⟩, Θ, k3, k4⟩ := k
  refine ⟨⟨I, S, hI, sS, fun u => ?_, k2⟩, Θ, fun u => ?_, k4⟩
  · have p := inv_form posH hI u
    exact ⟨(mul_le_mul_of_nonneg_right h1 p).trans (k1 u).1, (k1 u).2.trans (mul_le_mul_of_nonneg_right h2 p)⟩
  · have p := sq_nonneg ‖u‖
    exact ⟨(mul_le_mul_of_nonneg_right h1 p).trans (k3 u).1, (k3 u).2.trans (mul_le_mul_of_nonneg_right h3 p)⟩

/-- The factors of `thm:step-rule`. -/
theorem num_old : 0.841 ≤ lo 0.4 0.16 ∧ up 0.4 0.16 0.41 ≤ 1.146 := by
  constructor
  · unfold lo uu; refine le_min ?_ ?_ <;> norm_num
  · unfold up uu; refine max_le ?_ ?_ <;> norm_num

/-- The factors for thresholds that are missed by the factor `4/3` and `h² H ≤ 1/2`. -/
theorem num_half : 0.716 ≤ lo (0.4 / (1 - 1 / 4)) (1 / 2) ∧ up (0.4 / (1 - 1 / 4)) (1 / 2) (0.41 / (1 - 1 / 4)) ≤ 1.267 := by
  constructor
  · unfold lo uu; refine le_min ?_ ?_ <;> norm_num
  · unfold up uu; refine max_le ?_ ?_ <;> norm_num

/-- The factor for the velocity with thresholds that are missed by the factor `4/3` and `h² H ≤ 1/2`. -/
theorem num_speed : up (0.4 / (1 - 1 / 4)) (1 / 2) (0.41 / (1 - 1 / 4)) / uu (0.4 / (1 - 1 / 4)) (1 / 2) ≤ 1.767 := by
  have a : uu (0.4 / (1 - 1 / 4)) (1 / 2) = 43 / 60 := by unfold uu; norm_num
  have b : up (0.4 / (1 - 1 / 4)) (1 / 2) (0.41 / (1 - 1 / 4)) ≤ 1.2661 := by
    unfold up; rw [a]; refine max_le ?_ ?_ <;> norm_num
  rw [a, div_le_iff₀ (by norm_num)]
  exact b.trans (by norm_num)

/-- The factors for thresholds that are missed by the factor `4/3` and `h² H ≤ 0.3`. -/
theorem num_third : 0.766 ≤ lo (0.4 / (1 - 1 / 4)) 0.3 ∧ up (0.4 / (1 - 1 / 4)) 0.3 (0.41 / (1 - 1 / 4)) ≤ 1.233 := by
  constructor
  · unfold lo uu; refine le_min ?_ ?_ <;> norm_num
  · unfold up uu; refine max_le ?_ ?_ <;> norm_num

end RTS.WarmBounds
