import RTS.Directional.StepRule.CurvatureAnySign

/-!
# The velocity under the step rule (paper: `thm:step-rule`, the thermometer of `alg:directional`)

`HalvesRule.step_rule` bounds the second moments of the position. The same comparison function bounds those of the velocity. Under the step rule the second
moment of `v · b` converges from every start to a number between `0.841` and `1.363` for every unit vector `b`. A thermometer that averages `(v · b)²` over unit
vectors `b` that are independent of `v` therefore has a limit in this range (`reading`).
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.AlgoTwo RTS.BatchVar RTS.DampCov RTS.DampLimit RTS.NoiseLimit RTS.HalvesRule
open scoped RealInnerProductSpace

namespace RTS.RevAHeat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section general

variable {B : Type*} [Fintype B] {p : B → ℝ} {C₁ C₂ : B → E →L[ℝ] E} {C H : E →L[ℝ] E} {n : B → E} {m : E} {ω ζ q h c s : ℝ}

/-- `CutSharp.split_limit` for all linear functions of the state `(x, v)`. The comparison function is `⟪a, H⁻¹ a⟫ + ⟪b, V b⟫` with
`1 ≤ V ≤ (1 - q/4)⁻¹`. -/
theorem split_all (S : Pair p C₁ C₂ C ω) (ω8 : ω ≤ 8) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫)
    (h0 : 0 < h) (cs1 : c ^ 2 + s ^ 2 = 1) (s0 : 0 < s) (c0 : 0 ≤ c) (hn : ∑ b, p b • n b = 0) (ζ0 : 0 ≤ ζ)
    (var : ∀ e, U p C₁ C₂ C e ≤ ζ * ⟪C e, e⟫) (q0 : 0 < q) (q4 : q < 4)
    (Qq : ∀ x, (1 + ζ / 4) * ⟪C x, x⟫ + h ^ 2 * ⟪H x, x⟫ ≤ q * ‖x‖ ^ 2) {a t L : ℝ}
    (hi : ∀ e, ⟪C e, e⟫ ≤ ∑ b, p b * (h * ⟪e, n b⟫) ^ 2) (lo : ∀ e, ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 ≤ t * ⟪C e, e⟫ + L * ‖e‖ ^ 2)
    (a1 : 1 ≤ a) (t0 : 0 < t) (L0 : 0 ≤ L) (ha : t ≤ a * (1 - ζ / 4 * Gu ω q))
    (hL : L * (1 + c) ≤ 4 * (1 - q / 4) ^ 2 * (1 - c) * (a - 1)) :
    ∃ J V : E →L[ℝ] E, (∀ x, H (J x) = x) ∧ (∀ x, ‖x‖ ^ 2 ≤ ⟪x, V x⟫ ∧ (1 - q / 4) * ⟪x, V x⟫ ≤ ‖x‖ ^ 2) ∧ ∃ Γ : E × E → ℝ,
      (∀ z, min (1 - q / 4) (1 + ζ / 4 * Gl ω)⁻¹ * Gs J V z ≤ Γ z ∧ Γ z ≤ a * Gs J V z) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C' γ, 0 ≤ C' ∧ 0 < γ ∧ γ < 1 ∧ ∀ k z,
        |∫ w, lin m z w ^ 2 ∂law p (Ks C₁ C₂) H n m h c s X k - Γ z| ≤ C' * γ ^ k * Gs J V z := by
  have C0 := S.A_nonneg
  have r : 0 < 1 - q / 4 := by linarith
  have pos : 0 < 1 - ζ / 4 * Gu ω q := by
    by_contra k
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ a) (not_lt.mp k)
    linarith
  have gl : 0 ≤ Gl ω := by unfold Gl; nlinarith [S.ω0]
  have dl : 0 < 1 + ζ / 4 * Gl ω := by positivity
  obtain ⟨J, V, T⟩ := mk (p := p) (Zb := fun b => Xm (C₁ b) (C₂ b)) (Z := XM p C₁ C₂) (H := H) (h := h) (c := c) (s := s) (q := q)
    S.p0 S.p1 sH posH h0 cs1 (fun e => (XM_apply e).symm) S.sym (fun e => by rw [form S]; linarith [C0 e, S.U_nonneg e]) q0
    (fun x => by rw [form S]; linarith [var x, Qq x]) q4
  have bal := balance S ω8 q4 q0 ζ0 var
  obtain ⟨Γ, h1, h2⟩ := lost_moments (m := m) (n := n) (K := Ks C₁ C₂) (a := a) (a' := min (1 - q / 4) (1 + ζ / 4 * Gl ω)⁻¹) (L := L)
    T s0 c0 hn (fun e => le_trans (mul_nonneg pos.le (C0 e)) (bal e).1) a1 L0 (fun e => by
      have k1 := mul_le_mul_of_nonneg_left (bal e).1 (by linarith : 0 ≤ a)
      have k2 := mul_le_mul_of_nonneg_right ha (C0 e)
      have k3 := lo e
      linarith) hL (le_min r.le (inv_pos.mpr dl).le) (min_le_left _ _) fun e => by
      have k0 : 0 ≤ min (1 - q / 4) (1 + ζ / 4 * Gl ω)⁻¹ := le_min r.le (inv_pos.mpr dl).le
      have k1 := mul_le_mul_of_nonneg_left (bal e).2 k0
      have k2 := mul_le_mul_of_nonneg_right (min_le_right (1 - q / 4) (1 + ζ / 4 * Gl ω)⁻¹) (mul_nonneg dl.le (C0 e))
      have k3 : (1 + ζ / 4 * Gl ω)⁻¹ * ((1 + ζ / 4 * Gl ω) * ⟪C e, e⟫) = ⟪C e, e⟫ := by rw [← mul_assoc, inv_mul_cancel₀ dl.ne', one_mul]
      rw [k3] at k2
      exact k1.trans (k2.trans (hi e))
  exact ⟨J, V, T.HJ, fun x => ⟨T.V_ge x, T.V_le x⟩, Γ, h1, h2⟩

end general

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E} {h γ : ℝ}

/-- **The velocity under the step rule.** For every `b` the second moment of `v · b` converges from every start to a number `Θ b` between `0.841 |b|²` and
`1.363 |b|²`. -/
theorem velocity (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (hr : Rule J w ξ γ h) :
    ∃ Θ : E → ℝ, (∀ b, 0.841 * ‖b‖ ^ 2 ≤ Θ b ∧ Θ b ≤ 1.363 * ‖b‖ ^ 2) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k b,
        |∫ x, ⟪b, x.2⟫ ^ 2 ∂run J w ξ H m h γ X k - Θ b| ≤ C * ρ ^ k * ‖b‖ ^ 2 := by
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  have r1 : ∑ b, pp (pr w) b * (h ^ 2 * both (J := J) ξ b) ≤ 0.4 := (rule_iff.mp hr).1
  have hz : ∀ e, ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ ≤ 0.4 * ‖e‖ ^ 2 := fun e => by
    have a : ∑ b, pp (pr w) b * ⟪pool (fun β : J → ι => Rb ξ h β) b e, e⟫ = ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ := by
      have k : ∀ b : (J → ι) × (J → ι), pp (pr w) b * ⟪pool (fun β : J → ι => Rb ξ h β) b e, e⟫ =
          1 / 2 * (pr w b.2 * (pr w b.1 * ⟪Rb ξ h b.1 e, e⟫)) + 1 / 2 * (pr w b.1 * (pr w b.2 * ⟪Rb ξ h b.2 e, e⟫)) :=
        fun b => by rw [pool_form, pp]; ring
      simp only [k, sum_add_distrib, ← mul_sum, Fintype.sum_prod_type]
      rw [sum_comm]
      simp only [← mul_sum, ← sum_mul, T.p1, one_mul]; ring
    rw [← a]
    calc _ ≤ ∑ b, pp (pr w) b * (h ^ 2 * both ξ b * ‖e‖ ^ 2) := sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (pool_top w0 w1 hξ hN h b e) (mul_nonneg (pr_nonneg w0 b.1) (pr_nonneg w0 b.2))
      _ = (∑ b, pp (pr w) b * (h ^ 2 * both ξ b)) * ‖e‖ ^ 2 := by rw [sum_mul]; exact sum_congr rfl fun b _ => by ring
      _ ≤ _ := by gcongr
  have ex : ∀ (β : J → ι) (x : E), ⟪Rb ξ h β x, x⟫ ≤ (3 / 2 + max (h ^ 2 * top ξ β - 3 / 2) 0) * ‖x‖ ^ 2 := fun β x =>
    (half_top h β x).trans (by
      have := le_max_left (h ^ 2 * top ξ β - 3 / 2) 0
      gcongr; linarith)
  obtain ⟨r3, r4⟩ := refresh hγ h0
  have c1 : exp (-γ * h) < 1 := by rw [exp_lt_one_iff]; nlinarith [mul_pos hγ h0]
  have c0 := exp_pos (-γ * h)
  have e : tanh (γ * h / 2) = (1 - exp (-γ * h)) / (1 + exp (-γ * h)) := by rw [← AlgoRule.tanh_eq, neg_mul]
  have r2 : ∑ β : J → ι, pr w β * max (h ^ 2 * top ξ β - 3 / 2) 0 ≤ 0.41 * tanh (γ * h / 2) := hr.2
  rw [e] at r2
  have C1 := fun e => (T.below (ω := 3 / 2) e).trans (hz e)
  obtain ⟨I, V, -, hV, Γ, b1, l1⟩ := split_all (m := m) (n := nv (av ξ)) (H := H) (ζ := 3 / 4) (q := 0.635) (a := 1.146) (t := 1)
    (L := ∑ β : J → ι, pr w β * max (h ^ 2 * top ξ β - 3 / 2) 0) (T.pair (ω := 3 / 2) (by norm_num)) (by norm_num) sH posH h0 r3 r4 c0.le
    T.noise_mean (by norm_num) (fun e => by have := (T.pair (ω := 3 / 2) (by norm_num)).U_le e; norm_num at this ⊢; exact this)
    (by norm_num) (by norm_num) (fun x => by linarith [C1 x, hH x]) (fun e => by rw [T.noise_cov]; exact T.below e)
    (fun e => by rw [T.noise_cov]; exact T.missed (fun β => le_max_right _ _) ex e) (by norm_num) one_pos
    (sum_nonneg fun β _ => mul_nonneg (T.p0 β) (le_max_right _ _)) (by unfold Gu; norm_num) (by
      have p1 : 0 < 1 + exp (-γ * h) := by linarith
      have := mul_le_mul_of_nonneg_right r2 p1.le
      have k : 0.41 * ((1 - exp (-γ * h)) / (1 + exp (-γ * h))) * (1 + exp (-γ * h)) = 0.41 * (1 - exp (-γ * h)) := by field_simp
      rw [k] at this
      refine this.trans ?_
      have d : 0 ≤ 1 - exp (-γ * h) := by linarith
      nlinarith)
  have g : ∀ b : E, Gs I V (0, b) = ⟪b, V b⟫ := fun b => by simp [Gs]
  have lw : (0.841 : ℝ) ≤ min (1 - 0.635 / 4) (1 + 3 / 4 / 4 * Gl (3 / 2))⁻¹ := le_min (by norm_num) (by unfold Gl; norm_num)
  refine ⟨fun b => Γ (0, b), fun b => ⟨?_, ?_⟩, fun X hX => ?_⟩
  · have a := (b1 (0, b)).1
    rw [g] at a
    have n0 : 0 ≤ ‖b‖ ^ 2 := sq_nonneg _
    calc _ ≤ 0.841 * ⟪b, V b⟫ := mul_le_mul_of_nonneg_left (hV b).1 (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right lw (n0.trans (hV b).1)
      _ ≤ _ := a
  · have a := (b1 (0, b)).2
    rw [g] at a
    linarith [(hV b).2, sq_nonneg ‖b‖]
  · obtain ⟨K, ρ, K0, ρ0, ρ1, k⟩ := l1 X hX
    refine ⟨K * (1 - 0.635 / 4)⁻¹, ρ, by positivity, ρ0, ρ1, fun j b => ?_⟩
    have a := k j (0, b)
    rw [g] at a
    simp only [lin, inner_zero_left, zero_add] at a
    rw [run_eq hN]
    refine a.trans ?_
    have q : ⟪b, V b⟫ ≤ (1 - 0.635 / 4 : ℝ)⁻¹ * ‖b‖ ^ 2 := by
      rw [← div_eq_inv_mul, le_div_iff₀ (by norm_num)]; linarith [(hV b).2]
    calc _ ≤ K * ρ ^ j * ((1 - 0.635 / 4 : ℝ)⁻¹ * ‖b‖ ^ 2) := mul_le_mul_of_nonneg_left q (by positivity)
      _ = _ := by ring

/-- **The thermometer.** An average of the limits over unit vectors `u i` with the probabilities `P i` is between `0.841` and `1.363`. -/
theorem reading {Θ : E → ℝ} (hΘ : ∀ b, 0.841 * ‖b‖ ^ 2 ≤ Θ b ∧ Θ b ≤ 1.363 * ‖b‖ ^ 2) {K : Type*} [Fintype K] {P : K → ℝ} (P0 : ∀ i, 0 ≤ P i)
    (P1 : ∑ i, P i = 1) {u : K → E} (hu : ∀ i, ‖u i‖ = 1) : 0.841 ≤ ∑ i, P i * Θ (u i) ∧ ∑ i, P i * Θ (u i) ≤ 1.363 := by
  have a : ∀ i, 0.841 ≤ Θ (u i) ∧ Θ (u i) ≤ 1.363 := fun i => by simpa [hu i] using hΘ (u i)
  constructor
  · calc (0.841 : ℝ) = ∑ i, P i * 0.841 := by rw [← sum_mul, P1, one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (a i).1 (P0 i)
  · calc _ ≤ ∑ i, P i * 1.363 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (a i).2 (P0 i)
      _ = _ := by rw [← sum_mul, P1, one_mul]

end RTS.RevAHeat
