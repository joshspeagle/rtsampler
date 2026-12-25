import RTS.LargeData.Window.PickedStepManyData

/-!
# The warm-up and the window theorem (paper: `thm:large-data`, `thm:warm-up`)

For many data the warm-up at a point `q₀` near the mode picks a step `ĥ` of the order `1 / N`. Except with a probability that is exponentially small in the number of batches, the conclusion of the window theorem holds for every
step between `β₀ / N` and `ĥ`, with the numbers `0.841` and `1.146` of `thm:step-rule`.

* `Window`: the first claim of the window theorem as a statement about the constants.
* `rate_of`: the theorem on the warm-up, from this claim for all bounds of the step and of the start.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigWarmOf

open BigDefs BigWin BigDataBall BigWinNoise BigWinSoft BigWarmData BigWarmStep CutSharp BatchVar
open ChainStep (mid)

universe u v

variable (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (J : Type*) [Fintype J] [DecidableEq J]

/-- The first claim of the window theorem, for steps between `β₀ / N` and `β₁ / N`, friction between `γ₀` and `γ₁`, and starts bounded by `C₀`. -/
def Window (κ l ς r β₀ β₁ γ₀ γ₁ C₀ : ℝ) : Prop :=
  ∃ a₁ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], M / ε ^ 5 ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E}
    {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
    (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ h γ, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ → γ₀ ≤ γ → γ ≤ γ₁ → ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ],
    ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ → Win g m H q₀ ν h γ μ 0.514 a₁ ε (C * log (1 / ε)) T

variable {E J}

/-- **The warm-up for many data**, from the window theorem. The constants `β₀`, `c` and `C` come before the data set. -/
theorem rate_of [Nontrivial E] (hN : 2 ≤ Fintype.card J) {κ l ς r γ₀ γ₁ C₀ Λ : ℝ} (γ0 : 0 < γ₀)
    (win : ∀ β₀ β₁ C₁ : ℝ, 0 < β₀ → Window.{u, v} E J κ l ς r β₀ β₁ γ₀ γ₁ C₁) : ∃ β₀ c C : ℝ, 0 < β₀ ∧ 0 < c ∧ 0 < C ∧ ∀ T : ℝ, ∃ M : ℝ, 0 < M ∧
      ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], M ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E}
      {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
      (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ γ, γ₀ ≤ γ → γ ≤ γ₁ → ∀ H₀ : E →L[ℝ] E, (∀ x y, ⟪H₀ x, y⟫ = ⟪x, H₀ y⟫) → (∀ x, x ≠ 0 → 0 < ⟪H₀ x, x⟫) →
      (∀ x, ⟪H₀ x, x⟫ ≤ Fintype.card ι * Λ * ‖x‖ ^ 2) → ∀ R : ℕ,
      (WarmUp.draws R ν E).real {ω | ¬ (β₀ ≤ Fintype.card ι * WarmUp.step (fun i => err g i q₀) H₀ γ ω ∧
        ∀ h, β₀ ≤ Fintype.card ι * h → h ≤ WarmUp.step (fun i => err g i q₀) H₀ γ ω → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → M / ε ^ 5 ≤ Fintype.card ι →
          Win g m H q₀ ν h γ ((dirac q₀).prod (stdGaussian E)) 0.841 1.146 ε (C * log (1 / ε)) T)} ≤ exp (-(c * R)) := by
  by_cases hc : 1 ≤ κ ∧ 0 < ς ∧ 0 < r ∧ γ₀ ≤ γ₁
  swap
  · refine ⟨1, 1, 1, one_pos, one_pos, one_pos, fun T => ⟨1, one_pos, ?_⟩⟩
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
  obtain ⟨η, η0, N₂, N2, cov⟩ := soft_cov.{u, v} (E := E) (l := l) hN κ1 ς0 r0 β0 β01 C₁
  obtain ⟨κs, hκs⟩ : ∃ κs, κs = 2 * K ^ 2 / σ + β₁ ^ 2 * (2 * K ^ 2) / η + 2 := ⟨_, rfl⟩
  have q1 : 0 ≤ 2 * K ^ 2 / σ := by positivity
  have q2 : 0 ≤ β₁ ^ 2 * (2 * K ^ 2) / η := by positivity
  have κs1 : 1 < κs := by linarith
  have k1 : 2 * K ^ 2 ≤ κs * σ := by rw [← div_le_iff₀ σ0]; linarith
  have k2 : β₁ ^ 2 * (2 * K ^ 2) ≤ κs * η := by rw [← div_le_iff₀ η0]; linarith
  obtain ⟨a₁, C, C0, win⟩ := win β₀ β₁ C₁ β0
  have c0 : 0 < 2 * (κs - 1 + 1 / 4 / 3) := by linarith
  refine ⟨β₀, (1 / 4) ^ 2 / (2 * (κs - 1 + 1 / 4 / 3)), C, β0, by positivity, C0, fun T => ?_⟩
  obtain ⟨M, M0, win⟩ := win T
  refine ⟨((N₁ + N₂ + ⌈γ₁ * β₁ / (3 * η)⌉₊ : ℕ) : ℝ) + M, by positivity, ?_⟩
  intro ι _ _ _ hn g m H D q₀ hq ν _ hν γ g1 g2 H₀ sH pH tH R
  have hn' : N₁ + N₂ + ⌈γ₁ * β₁ / (3 * η)⌉₊ ≤ Fintype.card ι := by
    have : ((N₁ + N₂ + ⌈γ₁ * β₁ / (3 * η)⌉₊ : ℕ) : ℝ) ≤ Fintype.card ι := by linarith
    exact_mod_cast this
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
  refine hω ⟨step_low hN D card0 (hq'.trans ρr) hγ sH pH Λ0 (fun x => (tH x).trans ?_) hh.1 β0 b1 (by rw [← hK]; exact b2), fun h h1 h2 ε ε0 ε1 big' => ?_⟩
  · have : Λ ≤ Λ' := by rw [hΛ']; exact le_max_left _ _
    gcongr
  · have h0 : 0 < h := (mul_pos_iff_of_pos_left N0).mp (β0.trans_le h1)
    have h3 : h ≤ hp := h2.trans hh.2
    have h4 : Fintype.card ι * h ≤ β₁ := le_trans (by gcongr) pb
    have hq1 : √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₁ := hq.trans (by rw [hC₁]; exact le_max_left _ _)
    have big2 : M / ε ^ 5 ≤ Fintype.card ι := le_trans (by gcongr; linarith [Nat.cast_nonneg (α := ℝ) (N₁ + N₂ + ⌈γ₁ * β₁ / (3 * η)⌉₊)]) big'
    refine win_cov (win ε ε0 ε1 big2 D q₀ hq1 ν hν h γ h1 h4 g1 g2 _ ((start_mom (by exact_mod_cast card0) h0.le h4 hq).trans (ENNReal.ofReal_le_ofReal
      (by rw [hC₁]; exact le_max_right _ _)))) fun μs f2 inv => ?_
    exact cov (by omega) D q₀ hq1 ν hν h γ h1 h4 hγ (soft h h0.le h3) μs f2 inv

end RTS.BigWarmOf
