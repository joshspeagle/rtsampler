import RTS.LargeData.GaussianRates.GaussianStationaryLaw
import RTS.Accuracy.LowFriction.LowFrictionAlgorithm
import RTS.Directional.StepRule.StepRuleStatement

/-!
# The algorithm satisfies the hypotheses of the rate (paper: `prop:gauss-rate`, `alg:directional`)

`algo_dat`: for every noise that does not depend on the position, the damping of the algorithm with two halves and the cut `3/2` satisfies
`GsrForm.Dat` with `α = (19/32) z`, and the second moments of all linear functions of the state have limits with the constants of `thm:step-rule`.
`algo_rule` is the same under the step rule. `pa_eq` and `run_pow` identify the chain with the kernel `RateAlgo.Pa` of the algorithm.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrStep

open CutSharp AlgoTwo BatchVar DampCov DampLimit NoiseLimit HalvesRule RandomStep RateAlgo GsrForm GsrPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section general

variable {B : Type*} [Fintype B] {p : B → ℝ} {C₁ C₂ : B → E →L[ℝ] E} {C H : E →L[ℝ] E} {n : B → E} {m : E} {ω ζ q h c s α l : ℝ}

/-- The damping from two estimates satisfies the hypotheses of the contraction, and the second moments have limits. The hypotheses are those of
`CutSharp.split_limit`. -/
theorem split_dat (S : Pair p C₁ C₂ C ω) (ω8 : ω ≤ 8) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (l0 : 0 < l) (hl : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫)
    (h0 : 0 < h) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (cs1 : c ^ 2 + s ^ 2 = 1) (s0 : 0 < s) (c0 : 0 ≤ c) (c1 : c < 1)
    (hn : ∑ b, p b • n b = 0) (ζ0 : 0 ≤ ζ) (var : ∀ e, U p C₁ C₂ C e ≤ ζ * ⟪C e, e⟫) (q0 : 0 < q) (q4 : q < 4)
    (Qq : ∀ x, (1 + ζ / 4) * ⟪C x, x⟫ + h ^ 2 * ⟪H x, x⟫ ≤ q * ‖x‖ ^ 2) (α0 : 0 ≤ α) (hα : ∀ e, ⟪XM p C₁ C₂ e, e⟫ ≤ 2 * α * ‖e‖ ^ 2) {a t L : ℝ}
    (hi : ∀ e, ⟪C e, e⟫ ≤ ∑ b, p b * (h * ⟪e, n b⟫) ^ 2) (lo : ∀ e, ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 ≤ t * ⟪C e, e⟫ + L * ‖e‖ ^ 2)
    (a1 : 1 ≤ a) (t0 : 0 < t) (L0 : 0 ≤ L) (ha : t ≤ a * (1 - ζ / 4 * Gu ω q))
    (hL : L * (1 + c) ≤ 4 * (1 - q / 4) ^ 2 * (1 - c) * (a - 1)) :
    ∃ I V : E →L[ℝ] E, Dat p (Ks C₁ C₂) (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • XM p C₁ C₂) H I V h c s q α l ∧ ∃ Γ : E × E → ℝ,
      (∀ z, min (1 - q / 4) (1 + ζ / 4 * Gl ω)⁻¹ * Gs I V z ≤ Γ z ∧ Γ z ≤ a * Gs I V z) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C' γ, 0 ≤ C' ∧ 0 < γ ∧ γ < 1 ∧ ∀ k z,
        |∫ w, lin m z w ^ 2 ∂law p (Ks C₁ C₂) H n m h c s X k - Γ z| ≤ C' * γ ^ k * Gs I V z := by
  have posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫ := fun x hx => (mul_pos l0 (pow_pos (norm_pos_iff.mpr hx) 2)).trans_le (hl x)
  have C0 := S.A_nonneg
  have r : 0 < 1 - q / 4 := by linarith
  have pos : 0 < 1 - ζ / 4 * Gu ω q := by
    by_contra k
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ a) (not_lt.mp k)
    linarith
  have gl : 0 ≤ Gl ω := by unfold Gl; nlinarith [S.ω0]
  have dl : 0 < 1 + ζ / 4 * Gl ω := by positivity
  have X0 : ∀ e, 0 ≤ ⟪XM p C₁ C₂ e, e⟫ := fun e => by rw [form S]; linarith [C0 e, S.U_nonneg e]
  obtain ⟨I, V, T⟩ := mk (p := p) (Zb := fun b => Xm (C₁ b) (C₂ b)) (Z := XM p C₁ C₂) (H := H) (h := h) (c := c) (s := s) (q := q)
    S.p0 S.p1 sH posH h0 cs1 (fun e => (XM_apply e).symm) S.sym X0 q0
    (fun x => by rw [form S]; linarith [var x, Qq x]) q4
  have bal := balance S ω8 q4 q0 ζ0 var
  have hχ := fun e => le_trans (mul_nonneg pos.le (C0 e)) (bal e).1
  obtain ⟨Γ, h1, h2⟩ := lost_moments (m := m) (n := n) (K := Ks C₁ C₂) (a := a) (a' := min (1 - q / 4) (1 + ζ / 4 * Gl ω)⁻¹) (L := L)
    T s0 c0 hn hχ a1 L0 (fun e => by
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
  have dm : ∀ e, 2 * ⟪e - (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • XM p C₁ C₂) e, e⟫ = ⟪XM p C₁ C₂ e, e⟫ := dA _
  have D : Dat p (Ks C₁ C₂) (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • XM p C₁ C₂) H I V h c s q α l :=
    { st := T
      chi := hχ
      c0 := c0
      c1 := c1
      A1 := fun e => by linarith [dm e, X0 e]
      Aα := fun e => by linarith [dm e, hα e]
      α0 := α0
      hH := hH
      m0 := l0
      hm := hl }
  exact ⟨I, V, D, Γ, h1, h2⟩

end general

section algorithm

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E} {h γ l S2 : ℝ}

/-- The damping matrix of the batch. -/
noncomputable def Kg (J : Type*) [Fintype J] [DecidableEq J] (ξ : ι → E) (h : ℝ) : (J → ι) × (J → ι) → E →L[ℝ] E :=
  Ks (fun b => cutm (3 / 2) (Rb ξ h b.1)) fun b => cutm (3 / 2) (Rb ξ h b.2)

/-- The mean damping matrix. -/
noncomputable def Ag (J : Type*) [Fintype J] [DecidableEq J] (w : ι → ℝ) (ξ : ι → E) (h : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) •
    XM (pp (pr w)) (fun b : (J → ι) × (J → ι) => cutm (3 / 2) (Rb ξ h b.1)) fun b => cutm (3 / 2) (Rb ξ h b.2)

omit [MeasurableSpace E] [BorelSpace E] in
theorem damp_top (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (hS : ∀ e, ⟪Cv w ξ e, e⟫ ≤ S2 * ‖e‖ ^ 2) (e : E) :
    ⟪XM (pp (pr w)) (fun b : (J → ι) × (J → ι) => cutm (3 / 2) (Rb ξ h b.1)) (fun b => cutm (3 / 2) (Rb ξ h b.2)) e, e⟫ ≤
      2 * (19 / 32 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) * ‖e‖ ^ 2 := by
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  have k := (Am_mem (J := J) (h := h) (ξ := fun i (_ : E) => ξ i) w0 w1 (fun _ => hξ) hN (fun _ => hS) 0).2.2 e
  have r : ∀ β : J → ι, Rb ξ h β = h ^ 2 • Rb ξ 1 β := fun β => ContinuousLinearMap.ext fun x => Rb_scale h β x
  have e1 : Am w (fun i (_ : E) => ξ i) J h 0 =
      XM (pp (pr w)) (fun b : (J → ι) × (J → ι) => cutm (3 / 2) (Rb ξ h b.1)) (fun b => cutm (3 / 2) (Rb ξ h b.2)) := by
    simp only [Am, r]
  rw [e1] at k
  linarith

theorem run_law (hN : 2 ≤ Fintype.card J) (X : Measure (E × E)) (k : ℕ) : run J w ξ H m h γ X k =
    law (pp (pr w)) (Kg J ξ h) H (nv (av ξ)) m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k := run_eq hN X k

/-- **The algorithm for every noise.** -/
theorem algo_dat (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (l0 : 0 < l) (hl : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (hS : ∀ e, ⟪Cv w ξ e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S0 : 0 ≤ S2) :
    ∃ I V : E →L[ℝ] E, Dat (pp (pr w)) (Kg J ξ h) (Ag J w ξ h) H I V h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) 1.94125
        (19 / 32 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) l ∧ ∃ Γ : E × E → ℝ,
      (∀ z, 0.514 * Gs I V z ≤ Γ z ∧ Γ z ≤ max 1.485 (1 + 0.944 * (exc J w ξ h / tanh (γ * h / 2))) * Gs I V z) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C' ρ, 0 ≤ C' ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k z,
        |∫ x, lin m z x ^ 2 ∂run J w ξ H m h γ X k - Γ z| ≤ C' * ρ ^ k * Gs I V z := by
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  obtain ⟨r3, r4⟩ := refresh hγ h0
  have c0 := exp_pos (-γ * h)
  have c1 : exp (-γ * h) < 1 := by rw [exp_lt_one_iff]; nlinarith [mul_pos hγ h0]
  have ex : ∀ (β : J → ι) (x : E), ⟪Rb ξ h β x, x⟫ ≤ (3 / 2 + max (h ^ 2 * top ξ β - 3 / 2) 0) * ‖x‖ ^ 2 := fun β x =>
    (half_top h β x).trans (by
      have := le_max_left (h ^ 2 * top ξ β - 3 / 2) 0
      gcongr; linarith)
  obtain ⟨L, hL⟩ : ∃ L, L = exc J w ξ h := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; exact sum_nonneg fun β _ => mul_nonneg (T.p0 β) (le_max_right _ _)
  obtain ⟨a, ha⟩ : ∃ a, a = max 1.485 (1 + 0.944 * (L / tanh (γ * h / 2))) := ⟨_, rfl⟩
  have a1 : 1.485 ≤ a := by rw [ha]; exact le_max_left _ _
  have a2 : 0.944 * L * (1 + exp (-γ * h)) ≤ (1 - exp (-γ * h)) * (a - 1) := by
    have p1 : 0 < 1 - exp (-γ * h) := by linarith
    have th : L / tanh (γ * h / 2) = L * ((1 + exp (-γ * h)) / (1 - exp (-γ * h))) := by
      rw [show tanh (γ * h / 2) = (1 - exp (-γ * h)) / (1 + exp (-γ * h)) by rw [← AlgoRule.tanh_eq, neg_mul], div_div_eq_mul_div, mul_div_assoc]
    have : 1 + 0.944 * (L * ((1 + exp (-γ * h)) / (1 - exp (-γ * h)))) ≤ a := by rw [← th, ha]; exact le_max_right _ _
    obtain ⟨c, hc⟩ : ∃ c, c = exp (-γ * h) := ⟨_, rfl⟩
    rw [← hc] at p1 this ⊢
    calc 0.944 * L * (1 + c) = (1 - c) * (0.944 * (L * ((1 + c) / (1 - c)))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) p1.le
  have z0 : 0 ≤ 19 / 32 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2) := mul_nonneg (by norm_num) (le_min (by positivity) (by norm_num))
  have Ct : ∀ e, ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ ≤ 3 / 2 * ‖e‖ ^ 2 := Half.top T.p0 T.p1
  obtain ⟨I, V, D, Γ, b1, l1⟩ := split_dat (m := m) (n := nv (av ξ)) (H := H) (ζ := 3 / 4) (q := 1.94125) (a := a) (t := 1) (L := L)
    (T.pair (ω := 3 / 2) (by norm_num)) (by norm_num) sH l0 hl h0 hH r3 r4 c0.le c1
    T.noise_mean (by norm_num) (fun e => by have := (T.pair (ω := 3 / 2) (by norm_num)).U_le e; norm_num at this ⊢; exact this)
    (by norm_num) (by norm_num) (fun x => by linarith [Ct x, hH x]) z0 (damp_top w0 w1 hξ hN hS) (fun e => by rw [T.noise_cov]; exact T.below e)
    (fun e => by rw [T.noise_cov, hL]; exact T.missed (fun β => le_max_right _ _) ex e) (by linarith) one_pos L0
    (by
      have g : (0.6737 : ℝ) ≤ 1 - 3 / 4 / 4 * Gu (3 / 2) 1.94125 := by unfold Gu; norm_num
      nlinarith)
    (by
      have k0 : 0 ≤ L * (1 + exp (-γ * h)) := by positivity
      have k1 : 0 ≤ (1 - exp (-γ * h)) * (a - 1) := mul_nonneg (by linarith) (by linarith)
      have k2 : (4 * (1 - 1.94125 / 4) ^ 2 : ℝ) * 0.944 ≥ 1 := by norm_num
      nlinarith)
  have lw : (0.514 : ℝ) ≤ min (1 - 1.94125 / 4) (1 + 3 / 4 / 4 * Gl (3 / 2))⁻¹ := le_min (by norm_num) (by unfold Gl; norm_num)
  refine ⟨I, V, D, Γ, fun z => ⟨(mul_le_mul_of_nonneg_right lw (D.st.Gs_nonneg z)).trans (b1 z).1, ?_⟩, fun X hX => ?_⟩
  · rw [← hL, ← ha]; exact (b1 z).2
  · obtain ⟨C', ρ, h1, h2, h3, k⟩ := l1 X hX
    exact ⟨C', ρ, h1, h2, h3, fun k' z => by rw [run_law hN]; exact k k' z⟩

/-- **The algorithm under the step rule.** -/
theorem algo_rule (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (l0 : 0 < l) (hl : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (hS : ∀ e, ⟪Cv w ξ e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S0 : 0 ≤ S2) (hr : Rule J w ξ γ h) :
    ∃ I V : E →L[ℝ] E, Dat (pp (pr w)) (Kg J ξ h) (Ag J w ξ h) H I V h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) 0.635
        (19 / 32 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) l ∧ ∃ Γ : E × E → ℝ,
      (∀ z, 0.841 * Gs I V z ≤ Γ z ∧ Γ z ≤ 1.146 * Gs I V z) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C' ρ, 0 ≤ C' ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k z,
        |∫ x, lin m z x ^ 2 ∂run J w ξ H m h γ X k - Γ z| ≤ C' * ρ ^ k * Gs I V z := by
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  have r1 : ∑ b, pp (pr w) b * (h ^ 2 * both (J := J) ξ b) ≤ 0.4 := (rule_iff.mp hr).1
  have hz : ∀ e, ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ ≤ 0.4 * ‖e‖ ^ 2 := fun e => by
    have a : ∑ b, pp (pr w) b * ⟪pool (fun β : J → ι => Rb ξ h β) b e, e⟫ = ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ := by
      have k : ∀ b : (J → ι) × (J → ι), pp (pr w) b * ⟪pool (fun β : J → ι => Rb ξ h β) b e, e⟫ =
          1 / 2 * (pr w b.2 * (pr w b.1 * ⟪Rb ξ h b.1 e, e⟫)) + 1 / 2 * (pr w b.1 * (pr w b.2 * ⟪Rb ξ h b.2 e, e⟫)) :=
        fun b => by rw [pool_form, pp]; ring
      simp only [k, sum_add_distrib, ← mul_sum, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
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
  have z0 : 0 ≤ 19 / 32 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2) := mul_nonneg (by norm_num) (le_min (by positivity) (by norm_num))
  obtain ⟨I, V, D, Γ, b1, l1⟩ := split_dat (m := m) (n := nv (av ξ)) (H := H) (ζ := 3 / 4) (q := 0.635) (a := 1.146) (t := 1)
    (L := ∑ β : J → ι, pr w β * max (h ^ 2 * top ξ β - 3 / 2) 0) (T.pair (ω := 3 / 2) (by norm_num)) (by norm_num) sH l0 hl h0 hH r3 r4 c0.le c1
    T.noise_mean (by norm_num) (fun e => by have := (T.pair (ω := 3 / 2) (by norm_num)).U_le e; norm_num at this ⊢; exact this)
    (by norm_num) (by norm_num) (fun x => by linarith [C1 x, hH x]) z0 (damp_top w0 w1 hξ hN hS) (fun e => by rw [T.noise_cov]; exact T.below e)
    (fun e => by rw [T.noise_cov]; exact T.missed (fun β => le_max_right _ _) ex e) (by norm_num) one_pos
    (sum_nonneg fun β _ => mul_nonneg (T.p0 β) (le_max_right _ _)) (by unfold Gu; norm_num) (by
      have p1 : 0 < 1 + exp (-γ * h) := by linarith
      have := mul_le_mul_of_nonneg_right r2 p1.le
      have k : 0.41 * ((1 - exp (-γ * h)) / (1 + exp (-γ * h))) * (1 + exp (-γ * h)) = 0.41 * (1 - exp (-γ * h)) := by field_simp
      rw [k] at this
      refine this.trans ?_
      have d : 0 ≤ 1 - exp (-γ * h) := by linarith
      nlinarith)
  have lw : (0.841 : ℝ) ≤ min (1 - 0.635 / 4) (1 + 3 / 4 / 4 * Gl (3 / 2))⁻¹ := le_min (by norm_num) (by unfold Gl; norm_num)
  refine ⟨I, V, D, Γ, fun z => ⟨(mul_le_mul_of_nonneg_right lw (D.st.Gs_nonneg z)).trans (b1 z).1, (b1 z).2⟩, fun X hX => ?_⟩
  obtain ⟨C', ρ, h1, h2, h3, k⟩ := l1 X hX
  exact ⟨C', ρ, h1, h2, h3, fun k' z => by rw [run_law hN]; exact k k' z⟩

variable [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))}

/-- The kernel of the algorithm on a Gaussian target is the kernel of the chain. -/
theorem pa_eq (hN : 2 ≤ Fintype.card J) : Pa ν (fun y => -H (y - m)) (fun i _ => ξ i) h γ =
    rk (ν.prod (stdGaussian E)) (Gm (Kg J ξ h) H (nv (av ξ)) m h (exp (-γ * h)) √(1 - exp (-2 * γ * h))) := by
  have : step (J := J) (fun y => -H (y - m)) (fun i (_ : E) => ξ i) h γ =
      Gm (Kg J ξ h) H (nv (av ξ)) m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) := funext fun o => algo2_eq hN o.2.1 o.1.1 o.1.2 o.2.2
  rw [Pa, this]

/-- The laws of the algorithm are the powers of its kernel. -/
theorem run_pow [IsProbabilityMeasure ν] (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (X : Measure (E × E))
    [IsProbabilityMeasure X] (k : ℕ) :
    run J w ξ H m h γ X k = (Pa ν (fun y => -H (y - m)) (fun i _ => ξ i) h γ ^ k : Kernel (E × E) (E × E)) ∘ₘ X := by
  rw [run_law hN, pa_eq hN, law_eq hν]

end algorithm

end RTS.GsrStep
