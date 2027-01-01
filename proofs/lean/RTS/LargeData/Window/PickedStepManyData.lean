import RTS.LargeData.Window.MeasuredRuleExcess
import RTS.LargeData.Window.WarmUpNearMode
import RTS.LargeData.Window.StepRuleManyData

/-!
# The picked step for many data (paper: `thm:large-data`, `thm:warm-up`)

The warm-up at a point `q₀` near the mode picks a step `ĥ` of the order `1 / N`.

* `step_low`: `ĥ` is at least `β / N`, for every outcome of the batches and every start of the power iteration that is not zero.
* `start_ne`: this start is zero with probability zero.
* `soft_step`: there is a step `hp ≤ β₁ / N` that satisfies the rule for many data, and so do all smaller steps. The probability that `ĥ` is larger than `hp` is exponentially small in the number of batches, with a rate that does
  not depend on the data set.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigWarmStep

open BigDefs BigDataBall BigWinNoise BigWinSoft BigWarmRule BigWarmData WarmRule CutSharp BatchVar HalvesRule
open WarmPower (est est_spec exists_top)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {g : ι → E → E} {m q₀ : E} {H H₀ : E →L[ℝ] E} {κ l ς r ρ γ : ℝ} {R : ℕ}

/-- **The picked step is at least of the order `1 / N`.** -/
theorem step_low (hN : 2 ≤ Fintype.card J) (D : Data g m H κ l ς r) (card0 : 0 < Fintype.card ι) (hq : ‖q₀ - m‖ ≤ r) (hγ : 0 < γ)
    (sH : ∀ x y, ⟪H₀ x, y⟫ = ⟪x, H₀ y⟫) (pH : ∀ x, x ≠ 0 → 0 < ⟪H₀ x, x⟫) {Λ : ℝ} (Λ0 : 0 < Λ) (hΛ : ∀ x, ⟪H₀ x, x⟫ ≤ Fintype.card ι * Λ * ‖x‖ ^ 2)
    {ω : (Fin R → (J → ι) × (J → ι)) × E} (z0 : ω.2 ≠ 0) {β : ℝ} (β0 : 0 < β) (b1 : β * √Λ ≤ 0.4) (b2 : β * (κ * (1 + r)) ≤ 0.4) :
    β ≤ Fintype.card ι * WarmUp.step (fun i => err g i q₀) H₀ γ ω := by
  obtain ⟨N, hNN⟩ : ∃ N : ℝ, N = Fintype.card ι := ⟨_, rfl⟩
  have N1 : 1 ≤ N := by rw [hNN]; exact_mod_cast card0
  have N0 : 0 < N := by linarith
  have w0 := unif_nonneg (ι := ι)
  have w1 := unif_sum (ι := ι) card0
  have hξ := err_mean card0 g q₀
  obtain ⟨Λ', e, he, hHe, hΛ'⟩ := exists_top sH
  have le : Λ' ≤ N * Λ := by
    have := hΛ e
    rwa [hHe, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one, mul_one, ← hNN] at this
  obtain ⟨p, q, -⟩ := est_spec sH pH he hHe hΛ' 10 z0
  have K0 : 0 ≤ β * (κ * (1 + r)) := by have := D.κ1; have := D.r0; positivity
  have sq : (β / N) ^ 2 * (2 * (κ * (1 + r)) ^ 2 * N ^ 2) ≤ 0.4 := by
    calc _ = 2 * (β * (κ * (1 + r))) ^ 2 := by field_simp
      _ ≤ 2 * 0.4 ^ 2 := by gcongr
      _ ≤ 0.4 := by norm_num
  have h := pick_low (γ := γ) (both_nonneg (J := J) w0 w1 hξ hN) (top_nonneg (J := J) w0 w1 hξ hN) hγ p ω.1 (h := β / N) (by positivity) (by
      rw [div_le_div_iff₀ N0 (sqrt_pos.mpr p)]
      have a : √(est H₀ 10 ω.2) ≤ N * √Λ := by
        calc √(est H₀ 10 ω.2) ≤ √(N * Λ) := sqrt_le_sqrt (q.trans le)
          _ = √N * √Λ := sqrt_mul N0.le _
          _ ≤ N * √Λ := by gcongr; exact sqrt_le_iff.mpr ⟨N0.le, by nlinarith⟩
      calc β * √(est H₀ 10 ω.2) ≤ β * (N * √Λ) := by gcongr
        _ = β * √Λ * N := by ring
        _ ≤ 0.4 * N := by gcongr)
    (fun c => le_trans (mul_le_mul_of_nonneg_left (by rw [hNN]; exact both_big hN D hq c) (sq_nonneg _)) sq)
    (fun a => le_trans (mul_le_mul_of_nonneg_left (by rw [hNN]; exact top_big hN D hq a) (sq_nonneg _)) (sq.trans (by norm_num)))
  rw [← hNN]
  rwa [div_le_iff₀ N0, mul_comm] at h

variable [MeasurableSpace E] [BorelSpace E]

/-- The start of the power iteration is not zero. -/
theorem start_ne {B : Type*} [MeasurableSpace B] {Q : Measure B} [IsProbabilityMeasure Q] : (WarmUp.draws R Q E).real {ω | ω.2 = 0} = 0 := by
  have hz : HasLaw (fun ω : (Fin R → B) × E => ω.2) (stdGaussian E) (WarmUp.draws R Q E) := WarmUp.draws_start
  have k : stdGaussian E {(0 : E)} = 0 := GaussianStart.absCont (measure_singleton (0 : E))
  rw [← hz.map_eq, Measure.map_apply_of_aemeasurable hz.aemeasurable (measurableSet_singleton 0)] at k
  rw [measureReal_def]
  exact (ENNReal.toReal_eq_zero_iff _).mpr (Or.inl k)

variable [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]

/-- **The largest step of the rule for many data, and the probability that the picked step is larger.** The numbers `σ = ς / (8 |J|)` and `2 (κ (1 + r))²` bound the mean and the maximum of the largest eigenvalue, in units of `N²`.
The number `κs` bounds the spread. It does not depend on the data set. -/
theorem soft_step (hN : 2 ≤ Fintype.card J) (D : Data g m H κ l ς r) (card0 : 0 < Fintype.card ι) (ρr : ρ ≤ r) (ρς : 16 * (κ * ρ) ^ 2 ≤ ς)
    (hq : ‖q₀ - m‖ ≤ ρ) {γ₁ η β₁ κs : ℝ} (hγ : 0 < γ) (g2 : γ ≤ γ₁) (η0 : 0 < η) (β1 : 0 < β₁) (hβ : 8 / 15 ≤ ς / (8 * Fintype.card J) * β₁ ^ 2)
    (big : γ₁ * β₁ ≤ 3 * η * Fintype.card ι) (κ1 : 1 < κs) (k1 : 2 * (κ * (1 + r)) ^ 2 ≤ κs * (ς / (8 * Fintype.card J)))
    (k2 : β₁ ^ 2 * (2 * (κ * (1 + r)) ^ 2) ≤ κs * η) {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] (hν : ∀ b, ν.real {b} = pp (pr (unif ι)) b)
    (R : ℕ) (H₀ : E →L[ℝ] E) : ∃ hp : ℝ, 0 < hp ∧ Fintype.card ι * hp ≤ β₁ ∧ (∀ h, 0 ≤ h → h ≤ hp → Soft J (unif ι) (fun i => err g i q₀) η h) ∧
      (WarmUp.draws R ν E).real {ω | hp < WarmUp.step (fun i => err g i q₀) H₀ γ ω} ≤ exp (-(R * (1 / 4) ^ 2 / (2 * (κs - 1 + 1 / 4 / 3)))) := by
  obtain ⟨N, hNN⟩ : ∃ N : ℝ, N = Fintype.card ι := ⟨_, rfl⟩
  have N1 : 1 ≤ N := by rw [hNN]; exact_mod_cast card0
  have N0 : 0 < N := by linarith
  have J0 : (0 : ℝ) < Fintype.card J := by exact_mod_cast (show 0 < Fintype.card J by omega)
  have w0 := unif_nonneg (ι := ι)
  have w1 := unif_sum (ι := ι) card0
  have hξ := err_mean card0 g q₀
  have p0 : ∀ a : J → ι, 0 ≤ pr (unif ι) a := pr_nonneg w0
  have p1 : ∑ a : J → ι, pr (unif ι) a = 1 := pr_sum w1
  have pp0 : ∀ c : (J → ι) × (J → ι), 0 ≤ pp (pr (unif ι)) c := fun c => mul_nonneg (p0 _) (p0 _)
  have s0 := both_nonneg (J := J) (ξ := fun i => err g i q₀) w0 w1 hξ hN
  have l0 := top_nonneg (J := J) (ξ := fun i => err g i q₀) w0 w1 hξ hN
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ς / (8 * Fintype.card J) := ⟨_, rfl⟩
  have σ0 : 0 < σ := by rw [hσ]; have := D.ς0; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * (κ * (1 + r)) ^ 2 := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have low := both_mean (J := J) hN D card0 ρr ρς hq
  have hi : ∀ c : (J → ι) × (J → ι), both (fun i => err g i q₀) c ≤ M * N ^ 2 := fun c => by rw [hM, hNN]; exact both_big hN D (hq.trans ρr) c
  have ht : ∀ a : J → ι, top (fun i => err g i q₀) a ≤ M * N ^ 2 := fun a => by rw [hM, hNN]; exact top_big hN D (hq.trans ρr) a
  rw [← hσ, ← hNN] at low
  rw [← hσ] at hβ k1
  rw [← hM] at k1 k2
  rw [← hNN] at big ⊢
  obtain ⟨Sm, hS⟩ : ∃ S, S = ∑ b : (J → ι) × (J → ι), pp (pr (unif ι)) b * both (fun i => err g i q₀) b := ⟨_, rfl⟩
  have pos : 0 < Sm := by rw [hS]; exact lt_of_lt_of_le (by positivity) low
  obtain ⟨hp, hp0, c1, c2, c3⟩ := exists_soft (μ := pr (unif ι)) (s := both (J := J) fun i => err g i q₀) (l := top (J := J) fun i => err g i q₀)
    (z := 8 / 15) (η := η) (by norm_num) η0 (by rw [← hS]; exact pos)
  have hb : N * hp ≤ β₁ := by
    refine le_of_sq_le_sq ?_ β1.le
    refine le_of_mul_le_mul_left ?_ σ0
    calc σ * (N * hp) ^ 2 = hp ^ 2 * (σ * N ^ 2) := by ring
      _ ≤ hp ^ 2 * _ := mul_le_mul_of_nonneg_left low (sq_nonneg _)
      _ ≤ 8 / 15 := c1
      _ ≤ _ := hβ
  have hb2 : hp ^ 2 * (M * N ^ 2) ≤ β₁ ^ 2 * M := by
    calc hp ^ 2 * (M * N ^ 2) = (N * hp) ^ 2 * M := by ring
      _ ≤ _ := by gcongr
  refine ⟨hp, hp0, hb, fun h h0 hh => soft_mono p0 s0 l0 h0 hh c1 c2, ?_⟩
  have small : 0.41 * tanh (γ * hp / 2) ≤ (1 - 1 / 4) * η := by
    have a := (KickStep.tanh_le (x := γ * hp / 2) (by positivity)).2
    have b : γ * hp ≤ 3 * η := by
      refine le_of_mul_le_mul_left ?_ N0
      calc N * (γ * hp) = γ * (N * hp) := by ring
        _ ≤ γ₁ * β₁ := by gcongr; exact hγ.le.trans g2
        _ ≤ N * (3 * η) := by linarith
    linarith
  refine soft_over (WarmUp.draws_batches (N := R) (E := E) hν) p1 s0 l0 hγ (by norm_num) (by norm_num) κ1 hp0 η0 small ?_ _
  rcases c3 with c3 | c3
  · refine Or.inl ⟨by rw [c3]; norm_num, spread_bdd pp0 s0 hi ?_⟩
    calc M * N ^ 2 ≤ κs * σ * N ^ 2 := by gcongr
      _ = κs * (σ * N ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left low (by linarith)
  · refine Or.inr ⟨c3, spread_bdd pp0 (ex2_nonneg _ _) (M := β₁ ^ 2 * M) (fun c => ?_) (by rw [mean_half p1, c3]; exact k2)⟩
    have one : ∀ a : J → ι, ex hp (top (fun i => err g i q₀) a) ≤ β₁ ^ 2 * M := fun a => by
      refine max_le ?_ (by positivity)
      have := (mul_le_mul_of_nonneg_left (ht a) (sq_nonneg hp)).trans hb2
      linarith
    unfold ex2; linarith [one c.1, one c.2]

end RTS.BigWarmStep
