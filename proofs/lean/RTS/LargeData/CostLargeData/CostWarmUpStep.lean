import RTS.LargeData.CostLargeData.CostLargeDataTheorem
import RTS.LargeData.Window.PickedStepManyData

/-!
# The cost of averages with the step of the warm-up (paper: `cor:ld-cost`, `thm:warm-up`)

For many data the warm-up at a point `q₀` near the mode picks a step `ĥ` of the order `1 / N`. Except with a probability that is exponentially small in the number of batches, the cost law holds for every step between `β₀ / N` and `ĥ`, with the
numbers `1.361` and `0.707` of the step rule.

* `good`: all steps up to `ĥ` satisfy the rule for many data `BigWinSoft.Soft`. This is the argument of `BigWarmOf.rate_of`, without the conclusion on the stationary law.
* `main`: the cost law and the error of the average of the algorithm for these steps.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigCostWarm

open BigDefs BigDataBall BigWinNoise BigWinSoft BigWarmData BigWarmStep BatchVar
open BigCost (IsCost Bounds Size Conv AvgErr)
open CutSharp (pp)
open ChainStep (mid)

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {J : Type w} [Fintype J] [DecidableEq J]

/-- **All steps up to the step of the warm-up are small enough.** The constants `β₀`, `β₁` and `C₁` do not depend on the bound `η` of the mean excess. Except with a probability that is exponentially small in the number `R` of batches,
the picked step is at least `β₀ / N`, and every step between `β₀ / N` and the picked step is at most `β₁ / N` and satisfies the rule for many data. The start at `q₀` with a standard normal velocity has moments bounded by `C₁`. -/
theorem good (hN : 2 ≤ Fintype.card J) {κ l ς r γ₀ γ₁ C₀ Λ : ℝ} (γ0 : 0 < γ₀) : ∃ β₀ β₁ C₁ : ℝ, 0 < β₀ ∧ C₀ ≤ C₁ ∧ ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 0 < N₀ ∧
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E}
    {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
    (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ γ, γ₀ ≤ γ → γ ≤ γ₁ → ∀ H₀ : E →L[ℝ] E, (∀ x y, ⟪H₀ x, y⟫ = ⟪x, H₀ y⟫) → (∀ x, x ≠ 0 → 0 < ⟪H₀ x, x⟫) →
    (∀ x, ⟪H₀ x, x⟫ ≤ Fintype.card ι * Λ * ‖x‖ ^ 2) → ∀ R : ℕ,
    (WarmUp.draws R ν E).real {ω | ¬ (β₀ ≤ Fintype.card ι * WarmUp.step (fun i => err g i q₀) H₀ γ ω ∧
      ∀ h, β₀ ≤ Fintype.card ι * h → h ≤ WarmUp.step (fun i => err g i q₀) H₀ γ ω → Fintype.card ι * h ≤ β₁ ∧ Soft J (unif ι) (fun i => err g i q₀) η h ∧
        ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂((dirac q₀).prod (stdGaussian E)) ≤ ENNReal.ofReal C₁)} ≤ exp (-(c * R)) := by
  by_cases hc : 1 ≤ κ ∧ 0 < ς ∧ 0 < r ∧ γ₀ ≤ γ₁
  swap
  · refine ⟨1, 1, C₀, one_pos, le_rfl, fun η _ => ⟨1, one_pos, 1, one_pos, ?_⟩⟩
    intro ι _ _ _ _ g m H D q₀ _ ν _ _ γ g1 g2
    exact absurd ⟨D.κ1, D.ς0, D.r0, g1.trans g2⟩ hc
  obtain ⟨κ1, ς0, r0, γ01⟩ := hc
  have κ0 : 0 < κ := zero_lt_one.trans_le κ1
  have γ10 : 0 < γ₁ := γ0.trans_le γ01
  have J0 : (0 : ℝ) < Fintype.card J := by exact_mod_cast (show 0 < Fintype.card J by omega)
  obtain ⟨ρ, ρr, ρς, N₁, N1, near⟩ := near_start κ1 ς0 r0 C₀
  -- the constants of the warm-up
  obtain ⟨K, hK⟩ : ∃ K, K = κ * (1 + r) := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ς / (8 * Fintype.card J) := ⟨_, rfl⟩
  have σ0 : 0 < σ := by rw [hσ]; positivity
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ', Λ' = max Λ 1 := ⟨_, rfl⟩
  have Λ0 : 0 < Λ' := by rw [hΛ']; exact lt_max_of_lt_right one_pos
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀, β₀ = min (0.4 / √Λ') (0.4 / K) := ⟨_, rfl⟩
  have β0 : 0 < β₀ := by rw [hβ₀]; have := sqrt_pos.mpr Λ0; positivity
  have b1 : β₀ * √Λ' ≤ 0.4 := by rw [← le_div_iff₀ (sqrt_pos.mpr Λ0), hβ₀]; exact min_le_left _ _
  have b2 : β₀ * K ≤ 0.4 := by rw [← le_div_iff₀ K0, hβ₀]; exact min_le_right _ _
  obtain ⟨β₁, hβ₁⟩ : ∃ β₁, β₁ = max β₀ √(8 / 15 / σ) := ⟨_, rfl⟩
  have β01 : β₀ ≤ β₁ := by rw [hβ₁]; exact le_max_left _ _
  have β1 : 0 < β₁ := β0.trans_le β01
  have hβ : 8 / 15 ≤ σ * β₁ ^ 2 := by
    have a : √(8 / 15 / σ) ^ 2 ≤ β₁ ^ 2 := by rw [hβ₁]; gcongr; exact le_max_right _ _
    rw [sq_sqrt (by positivity), div_le_iff₀ σ0] at a; linarith
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = max C₀ (8 * C₀ ^ 4 + (β₁ ^ 4 / 2 + 1) * (Module.finrank ℝ E * (Module.finrank ℝ E + 2))) := ⟨_, rfl⟩
  refine ⟨β₀, β₁, C₁, β0, by rw [hC₁]; exact le_max_left _ _, fun η η0 => ?_⟩
  obtain ⟨κs, hκs⟩ : ∃ κs, κs = 2 * K ^ 2 / σ + β₁ ^ 2 * (2 * K ^ 2) / η + 2 := ⟨_, rfl⟩
  have q1 : 0 ≤ 2 * K ^ 2 / σ := by positivity
  have q2 : 0 ≤ β₁ ^ 2 * (2 * K ^ 2) / η := by positivity
  have κs1 : 1 < κs := by linarith
  have k1 : 2 * K ^ 2 ≤ κs * σ := by rw [← div_le_iff₀ σ0]; linarith
  have k2 : β₁ ^ 2 * (2 * K ^ 2) ≤ κs * η := by rw [← div_le_iff₀ η0]; linarith
  have c0 : 0 < 2 * (κs - 1 + 1 / 4 / 3) := by linarith
  refine ⟨(1 / 4) ^ 2 / (2 * (κs - 1 + 1 / 4 / 3)), by positivity, N₁ + ⌈γ₁ * β₁ / (3 * η)⌉₊, by omega, ?_⟩
  intro ι _ _ _ hn g m H D q₀ hq ν _ hν γ g1 g2 H₀ sH pH tH R
  have card0 : 0 < Fintype.card ι := by omega
  have N0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast card0
  have hγ : 0 < γ := γ0.trans_le g1
  have hq' := near _ _ (by omega) (norm_nonneg _) hq
  have big : γ₁ * β₁ ≤ 3 * η * Fintype.card ι := by
    have : γ₁ * β₁ / (3 * η) ≤ Fintype.card ι := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
    rw [div_le_iff₀ (by positivity)] at this; linarith
  obtain ⟨hp, hp0, pb, soft, tail⟩ := soft_step (J := J) hN D card0 ρr ρς hq' hγ g2 η0 β1 (by rw [← hσ]; exact hβ) big κs1 (by rw [← hK, ← hσ]; exact k1)
    (by rw [← hK]; exact k2) hν R H₀
  have e : -((1 / 4) ^ 2 / (2 * (κs - 1 + 1 / 4 / 3)) * R) = -(R * (1 / 4) ^ 2 / (2 * (κs - 1 + 1 / 4 / 3))) := by ring
  rw [e]
  refine le_trans (measureReal_mono fun ω hω => ?_) ((measureReal_union_le {ω | ω.2 = 0} _).trans (add_le_add start_ne.le tail) |>.trans (by simp))
  by_contra hh
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at hh
  refine hω ⟨step_low hN D card0 (hq'.trans ρr) hγ sH pH Λ0 (fun x => (tH x).trans ?_) hh.1 β0 b1 (by rw [← hK]; exact b2), fun h h1 h2 => ?_⟩
  · have : Λ ≤ Λ' := by rw [hΛ']; exact le_max_left _ _
    gcongr
  · have h0 : 0 < h := (mul_pos_iff_of_pos_left N0).mp (β0.trans_le h1)
    have h3 : h ≤ hp := h2.trans hh.2
    have h4 : Fintype.card ι * h ≤ β₁ := le_trans (by gcongr) pb
    exact ⟨h4, soft h h0.le h3, (start_mom (by exact_mod_cast card0) h0.le h4 hq).trans (ENNReal.ofReal_le_ofReal (by rw [hC₁]; exact le_max_right _ _))⟩

/-- **The cost of averages after the warm-up.** `R` batches at the point `q₀` and ten steps of power iteration with a matrix `H₀` give the step `ĥ`. The constants `β₀`, `c` and `C` do not depend on the data set, `T₀` depends in addition on the
accuracy `δ`, and `N₀` on `δ` and on the horizon `T`. For `N ≥ N₀` data the following holds except with probability `exp (-c R)`. The step `ĥ` is at least `β₀ / N`. For every step `h` between `β₀ / N` and `ĥ`, in particular for `h = ĥ`, the cost
of the reference chain satisfies the bounds of the cost law with the numbers `1.361` and `0.707` of the step rule. It is of the order `N`, and at most `1.361 + C / N` times the cost of the noise. For the run that starts at `q₀` with a
standard normal velocity the cost of the first `K` positions of the reference chain differs from it by at most the factor `C N / K`, and the error of the average of the algorithm is that of the reference chain up to `δ` standard
deviations, except with probability `δ`, for all `K ≤ T N` and all directions. -/
theorem main (hN : 2 ≤ Fintype.card J) {κ l ς r γ₀ γ₁ C₀ Λ : ℝ} (γ0 : 0 < γ₀) : ∃ β₀ c C : ℝ, 0 < β₀ ∧ 0 < c ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, ∃ N₀ : ℕ, 0 < N₀ ∧
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E}
    {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
    (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ γ, γ₀ ≤ γ → γ ≤ γ₁ → ∀ H₀ : E →L[ℝ] E, (∀ x y, ⟪H₀ x, y⟫ = ⟪x, H₀ y⟫) → (∀ x, x ≠ 0 → 0 < ⟪H₀ x, x⟫) →
    (∀ x, ⟪H₀ x, x⟫ ≤ Fintype.card ι * Λ * ‖x‖ ^ 2) → ∀ R : ℕ,
    (WarmUp.draws R ν E).real {ω | ¬ (β₀ ≤ Fintype.card ι * WarmUp.step (fun i => err g i q₀) H₀ γ ω ∧
      ∀ h, β₀ ≤ Fintype.card ι * h → h ≤ WarmUp.step (fun i => err g i q₀) H₀ γ ω → ∃ (I : E →L[ℝ] E) (k : Bool → E → ℝ), IsCost J g m H q₀ h γ I k ∧
        Bounds J g H q₀ h γ I 1.361 0.707 C k ∧ Size J g q₀ h γ I C ∧ Conv g m H q₀ h γ I ν ((dirac q₀).prod (stdGaussian E)) C (k false) ∧
        AvgErr g m H q₀ ν h γ ((dirac q₀).prod (stdGaussian E)) m (fun w => ⟪w, I w⟫) (k false) δ T₀ T)} ≤ exp (-(c * R)) := by
  obtain ⟨β₀, β₁, C₁, β0, CC, good⟩ := good.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (γ₁ := γ₁) (C₀ := C₀) (Λ := Λ) hN γ0
  obtain ⟨f, C, η, C0, η0, N₁, N1, law⟩ := BigCost.law.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₁) hN β0 γ0
  obtain ⟨c, c0, N₂, N2, good⟩ := good η η0
  refine ⟨β₀, c, C, β0, c0, C0, fun δ δ0 => ?_⟩
  obtain ⟨T₀, T0, win⟩ := BigCost.window.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₁) hN β0 γ0 δ0
  refine ⟨T₀, T0, fun T => ?_⟩
  obtain ⟨N₃, N3, win⟩ := win T
  refine ⟨N₁ + N₂ + N₃, by omega, ?_⟩
  intro ι _ _ _ hn g m H D q₀ hq ν _ hν γ g1 g2 H₀ sH pH tH R
  refine (measureReal_mono fun ω hω => ?_).trans (good (by omega) D q₀ hq ν hν γ g1 g2 H₀ sH pH tH R)
  refine fun ⟨w1, w2⟩ => hω ⟨w1, fun h h1 h2 => ?_⟩
  obtain ⟨h4, s, mom⟩ := w2 h h1 h2
  obtain ⟨I, k, k1, -, soft, -, k3, k4⟩ := law (by omega) D q₀ (hq.trans CC) ν hν h γ h1 h4 g1 g2
  exact ⟨I, k, k1, soft s, k3, k4 _ mom, win (by omega) D q₀ (hq.trans CC) ν hν h γ h1 h4 g1 g2 I k k1 _ mom⟩

end RTS.BigCostWarm
