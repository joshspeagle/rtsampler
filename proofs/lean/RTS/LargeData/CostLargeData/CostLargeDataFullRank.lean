import RTS.Cost.CostLaw.CostUnderStepRule
import RTS.LargeData.Window.StepRuleManyData

/-!
# The cost law when the noise has full rank (paper: `cor:ld-cost`, `thm:cost-law`)

`thm:cost-law` bounds the cost with the mean excess of the noise over the cut, divided by `tanh (γ h / 2)`, because only the refresh removes this excess in general. If the damping has a lower bound `α` in every direction, it removes the
excess as well, and `tanh (γ h / 2)` can be replaced by `α`. The curvature `h² H` is bounded by a free number `g`, which is close to zero for many data.

* `core_g`: the cost law of `CostHalves.algo2_core` with a free bound `g` of the curvature.
* `law_full`: the bounds without a condition on the noise.
* `law_soft`: the bounds under the rule for many data `BigWinSoft.Soft`, with the numbers `0.707` and `1.361` of `thm:cost-law`.
-/

open Real Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.BigCostBound

open AlgoTwo CutSharp BatchVar CostHalves
open CostLinear (Fin3 to_average)
open CostLaw (unit)
open HalvesRule (exc top half_top)
open BigWinSoft (Soft cut_top)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E} {h γ σ a t L z q α η : ℝ}

/-- **The cost law with a free bound `g` of the curvature `h² H`.** The damping compensates the noise of the score up to the factor `t` and the amount `L`, `σ` bounds the spread of the estimate, and `z` bounds the mean estimate after the cut. -/
theorem core_g {l₀ b g : ℝ} (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (γ0 : 0 ≤ γ)
    (hd : 0 < γ ∨ ∀ e, e ≠ 0 → 0 < ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) 
    (hz : ∀ e, ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ ≤ z * ‖e‖ ^ 2) (hq : q = (1 + 3 / 2 / 8) * z + g)
        (q0 : 0 < q) (q4 : q < 4)
    (kl : l₀ ≤ (1 - q / 4) ^ 2) (kb : (Gu (3 / 2) q + 1) / 8 ≤ b)
    (lo : ∀ e, ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ ≤ t * ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ + L * ‖e‖ ^ 2)
    (t0 : 0 < t) (L0 : 0 ≤ L) (a1 : 1 ≤ a) (ha : t ≤ a * (1 - 3 / 2 / 8 * Gu (3 / 2) q))
    (hL : L * (1 + exp (-γ * h)) ≤ 4 * (1 - q / 4) ^ 2 * (1 - exp (-γ * h)) * (a - 1)) (σ0 : 0 ≤ σ)
    (var : ∀ e, U (pp (pr w)) (fun b : (J → ι) × (J → ι) => cutm (3 / 2) (Rb ξ h b.1)) (fun b => cutm (3 / 2) (Rb ξ h b.2))
      (Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2)) e ≤ σ / 2 * ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ κ : Bool → E → ℝ,
      (∀ mid u, u ≠ 0 → unit I (Cv w ξ) u + l₀ * lam J h γ * unit I (ContinuousLinearMap.id ℝ E) u ≤ κ mid u ∧
        κ mid u ≤ (1 + b * a * σ) * unit I (Cv w ξ) u + lam J h γ * unit I (ContinuousLinearMap.id ℝ E) u) ∧
      ∀ mid X, Fin3 m X → ∀ u, u ≠ 0 → ∃ C, 0 ≤ C ∧ ∀ k : ℕ, 0 < k →
        |∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ∂law3 mid J w ξ (3 / 2) H m h γ X k| ≤ C / k ∧
        |CostHalves.cost mid J w ξ (3 / 2) H I m h γ X u k - κ mid u| ≤ C / √k := by
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  obtain ⟨c, hc⟩ : ∃ c, c = exp (-γ * h) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = √(1 - exp (-2 * γ * h)) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; exact exp_pos _
  have c1 : c ≤ 1 := by rw [hc, exp_le_one_iff]; nlinarith [mul_nonneg γ0 h0.le]
  have e2 : exp (-2 * γ * h) = c ^ 2 := by rw [hc, ← exp_nat_mul]; push_cast; ring_nf
  have d : 0 ≤ 1 - c ^ 2 := by nlinarith
  have cs1 : c ^ 2 + s ^ 2 = 1 := by rw [hs, e2, sq_sqrt d]; ring
  have J0 : (0:ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
  rw [← hc] at hL
  obtain ⟨I, HI, r, hr, main⟩ := halves_law (m := m) (c := c) (s := s) (a := a) (t := t) (L := L) (z := z) (g := g) (q := q)
      (ζ := σ / 2) T
    (by norm_num : (0:ℝ) < 3 / 2) (by norm_num) sH posH h0 cs1 c0.le (by
      rcases hd with h | h
      · left
        rw [hs]
        have : c < 1 := by rw [hc, exp_lt_one_iff]; nlinarith [mul_pos h h0]
        exact (sqrt_pos.mpr (by rw [e2]; nlinarith)).ne'
      · exact Or.inr h) hz hH hq q0 q4 lo a1 t0 L0 ha hL var
  refine ⟨I, HI, fun mid u => (2 * Fintype.card J) * r mid u / ⟪u, I u⟫, fun mid u hu => ?_, fun mid X hX u hu => ?_⟩
  · have V0 := CostLaw.posJ posH HI hu
    obtain ⟨V, hV⟩ : ∃ V, V = ⟪u, I u⟫ := ⟨_, rfl⟩
    obtain ⟨N, hN'⟩ : ∃ N, N = ∑ b : (J → ι) × (J → ι), pp (pr w) b * ⟪I u, nv (av ξ) b⟫ ^ 2 := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F, F = (2 * s / (h * (1 + c))) ^ 2 * ‖I u‖ ^ 2 := ⟨_, rfl⟩
    have n1 : (2 * Fintype.card J) * N = ⟪Cv w ξ (I u), I u⟫ := by
      have k1 := T.noise_cov (I u)
      rw [half_cov w0 w1 hξ hN, real_inner_smul_left] at k1
      have k2 : ∑ b : (J → ι) × (J → ι), pp (pr w) b * (h * ⟪I u, nv (av ξ) b⟫) ^ 2 = h ^ 2 * N := by
        rw [hN', mul_sum]; exact sum_congr rfl fun b _ => by ring
      rw [k2] at k1
      have h2 : h ^ 2 ≠ 0 := by positivity
      field_simp at k1
      linarith
    have n2 : (2 * Fintype.card J) * F = lam J h γ * ‖I u‖ ^ 2 := by
      rw [← lam_eq h0 γ0, ← hc, ← hs, hF]; ring
    have u1 : unit I (Cv w ξ) u = (2 * Fintype.card J) * N / V := by rw [unit, n1, hV]
    have u2 : lam J h γ * unit I (ContinuousLinearMap.id ℝ E) u = (2 * Fintype.card J) * F / V := by
      rw [unit_one, n2, hV]; ring
    have N0 : 0 ≤ N := by rw [hN']; exact sum_nonneg fun b _ => mul_nonneg (mul_nonneg (T.p0 _) (T.p0 _)) (sq_nonneg _)
    have F0 : 0 ≤ F := by rw [hF]; positivity
    have bd := hr mid u
    rw [← hN', ← hF] at bd
    have low : N + l₀ * F ≤ r mid u := by linarith [mul_le_mul_of_nonneg_right kl F0, bd.1]
    have up : r mid u ≤ (1 + b * a * σ) * N + F := by
      have k1 : (Gu (3 / 2) q + 1) / 4 * (σ / 2) ≤ b * σ := by linarith [mul_le_mul_of_nonneg_right kb σ0]
      have k2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ a)) N0
      linarith [bd.2]
    have B0 : (0:ℝ) < 2 * Fintype.card J := by linarith
    have u3 : l₀ * lam J h γ * unit I (ContinuousLinearMap.id ℝ E) u = l₀ * ((2 * Fintype.card J) * F / V) :=
        by rw [mul_assoc, u2]
    rw [u1, u3, u2]
    rw [← hV] at V0
    simp only [← hV]
    constructor
    · calc _ = (2 * Fintype.card J) * (N + l₀ * F) / V := by ring
        _ ≤ _ := by gcongr
    · calc _ ≤ (2 * Fintype.card J) * ((1 + b * a * σ) * N + F) / V := by gcongr
        _ = _ := by ring
  · have V0 := CostLaw.posJ posH HI hu
    obtain ⟨C, C0, hC⟩ := main mid X hX u
    refine ⟨C + 2 * (2 * Fintype.card J) * C / ⟪u, I u⟫, by positivity, fun k hk => ?_⟩
    have k0 : (0:ℝ) < k := by exact_mod_cast hk
    obtain ⟨h1, h2⟩ := hC k
    have el : law3 mid J w ξ (3 / 2) H m h γ X k = sums mid (pr w) (fun β : J → ι => Rb ξ h β) (av ξ) (3 / 2) H m h c s X k := by
      rw [law3_eq hN, hc, hs]
    have x1 : 0 ≤ 2 * (2 * Fintype.card J) * C / ⟪u, I u⟫ := by positivity
    constructor
    · have e1 : ∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ∂law3 mid J w ξ (3 / 2) H m h γ X k =
          (k:ℝ)⁻¹ * ∫ x, ⟪u, x.2⟫ ∂sums mid (pr w) (fun β : J → ι => Rb ξ h β) (av ξ) (3 / 2) H m h c s X k := by
        rw [el, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [real_inner_smul_right])
      rw [e1, abs_mul, abs_of_pos (inv_pos.mpr k0), ← div_eq_inv_mul]
      gcongr; linarith
    · have e1 : ∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ^ 2 ∂law3 mid J w ξ (3 / 2) H m h γ X k =
          (k:ℝ)⁻¹ ^ 2 * ∫ x, ⟪u, x.2⟫ ^ 2 ∂sums mid (pr w) (fun β : J → ι => Rb ξ h β) (av ξ) (3 / 2) H m h c s X k := by
        rw [el, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [real_inner_smul_right]; ring)
      rw [CostHalves.cost, e1]
      refine (to_average V0 (by positivity) C0 hk h2).trans ?_
      gcongr; linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- A damping with the lower bound `α` compensates the noise of the score up to the factor `1 + exc / α`. -/
theorem full_low (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J) (α0 : 0 < α)
    (hα : ∀ e, α * ‖e‖ ^ 2 ≤ ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫) (hη : exc J w ξ h ≤ η) (e : E) :
    ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ ≤ (1 + η / α) * ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ + 0 * ‖e‖ ^ 2 := by
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  have ex : ∀ (β : J → ι) (x : E), ⟪Rb ξ h β x, x⟫ ≤ (3 / 2 + max (h ^ 2 * top ξ β - 3 / 2) 0) * ‖x‖ ^ 2 := fun β x =>
    (half_top h β x).trans (by
      have := le_max_left (h ^ 2 * top ξ β - 3 / 2) 0
      gcongr; linarith)
  have k := T.missed (fun β => le_max_right (h ^ 2 * top ξ β - 3 / 2) 0) ex e
  have k3 : (∑ β : J → ι, pr w β * max (h ^ 2 * top ξ β - 3 / 2) 0) = exc J w ξ h := rfl
  rw [k3] at k
  have L0 : 0 ≤ exc J w ξ h := sum_nonneg fun β _ => mul_nonneg (T.p0 β) (le_max_right _ _)
  have k2 : exc J w ξ h * ‖e‖ ^ 2 ≤ η / α * ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ := by
    calc exc J w ξ h * ‖e‖ ^ 2 ≤ η * ‖e‖ ^ 2 := by gcongr
      _ = η / α * (α * ‖e‖ ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hα e) (div_nonneg (L0.trans hη) α0.le)
  linarith

/-- **The cost law for noise of full rank**, without a condition on the size of the noise. -/
theorem law_full (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (γ0 : 0 < γ) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (α0 : 0 < α)
    (hα : ∀ e, α * ‖e‖ ^ 2 ≤ ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫) (hη : exc J w ξ h ≤ η) (a1 : 1.485 * (1 + η / α) ≤ a) :
    Law J w ξ H m h γ (1 + 0.514 * a) 0.264 := by
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  have L0 : 0 ≤ exc J w ξ h := sum_nonneg fun β _ => mul_nonneg (T.p0 β) (le_max_right _ _)
  have p : 0 ≤ η / α := div_nonneg (L0.trans hη) α0.le
  have g1 : Gu (3 / 2) 1.94125 ≤ 1.73984 := by unfold Gu; norm_num
  have c1 : 0 ≤ 1 - exp (-γ * h) := by
    have : exp (-γ * h) ≤ 1 := by rw [exp_le_one_iff]; nlinarith [mul_pos γ0 h0]
    linarith
  have main := core_g (J := J) (m := m) (t := 1 + η / α) (L := 0) (a := a) (σ := 3 / 2) (z := 3 / 2) (g := 0.16) (q := 1.94125) (l₀ := 0.264) (b := 0.34249)
    w0 w1 hξ hN sH posH h0 γ0.le (Or.inl γ0) hH (Half.top T.p0 T.p1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
    (full_low w0 w1 hξ hN α0 hα hη) (by linarith) le_rfl (by linarith) (by nlinarith) (by
      rw [zero_mul]; exact mul_nonneg (mul_nonneg (by norm_num) c1) (by linarith)) (by norm_num) fun e => spread_cut T (by norm_num) e
  exact Law.mono w0 sH posH (by linarith) (Law.of sH posH main)

/-- **The cost law under the rule for many data.** The curvature `h² H` is at most `1/600`, and the mean excess over the cut is at most `α / 1600`. -/
theorem law_soft (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (γ0 : 0 < γ) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 1 / 600 * ‖x‖ ^ 2) (α0 : 0 < α)
    (hα : ∀ e, α * ‖e‖ ^ 2 ≤ ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫) (soft : Soft J w ξ (α / 1600) h) :
    Law J w ξ H m h γ 1.361 0.707 := by
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  have e : α / 1600 / α = 1 / 1600 := by field_simp
  have lo := full_low (J := J) w0 w1 hξ hN α0 hα soft.2
  rw [e] at lo
  have g1 : Gu (3 / 2) 0.635 ≤ 0.67627 := by unfold Gu; norm_num
  have c1 : 0 ≤ 1 - exp (-γ * h) := by
    have : exp (-γ * h) ≤ 1 := by rw [exp_le_one_iff]; nlinarith [mul_pos γ0 h0]
    linarith
  have main := core_g (J := J) (m := m) (t := 1 + 1 / 1600) (L := 0) (a := 1.146) (σ := 3 / 2) (z := 8 / 15) (g := 1 / 600) (q := 0.635) (l₀ := 0.707) (b := 0.20954)
    w0 w1 hξ hN sH posH h0 γ0.le (Or.inl γ0) hH (cut_top w0 w1 hξ hN soft.1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
    lo (by norm_num) le_rfl (by norm_num) (by linarith) (by
      rw [zero_mul]; exact mul_nonneg (mul_nonneg (by norm_num) c1) (by norm_num)) (by norm_num) fun e => spread_cut T (by norm_num) e
  exact Law.mono w0 sH posH (by norm_num) (Law.of sH posH main)

end RTS.BigCostBound
