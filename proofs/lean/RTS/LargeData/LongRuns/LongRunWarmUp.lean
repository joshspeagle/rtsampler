import RTS.LargeData.Window.PickedStepManyData
import RTS.LargeData.LongRuns.LongRunTheorem

/-!
# The warm-up and long runs (paper: `prop:long-runs`)

The warm-up at a point `q₀` near the mode picks a step `ĥ` of the order `1 / N`. Except with a probability that is exponentially small in the number of batches, the conclusions of
`BigLong.window` and of `BigLongEver.always` hold for every step between `β₀ / N` and `ĥ`, with the numbers `0.841` and `1.146` of `thm:step-rule`.

* `base`: the size of the step of the warm-up, and the covariance of the stationary law of the reference chain. The proof is the one of `BigWarmOf.rate_of`;
* `warm`: the warm-up and a run of at most `N ^ (q + 1)` steps;
* `warm_ever`: the warm-up and a run of any length with the safeguard.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigLongWarm

open BigDefs BigWin BigDataBall BigWinNoise BigWinSoft BigWarmData BigWarmStep CutSharp BatchVar BigLongAll
open ChainStep (mid)
open NoiseLimit (Fin2)
open GsrMain (Pg)

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {J : Type w} [Fintype J] [DecidableEq J]

/-- **The step of the warm-up.** For `N ≥ N₀` data the following holds except with probability `exp (-c R)`. The step `ĥ` is at least `β₀ / N`. Every step `h` between `β₀ / N` and `ĥ` is
at most `β₁ / N`, the start at `q₀` with a standard normal velocity has fourth moments of at most `C₁`, and the covariance of every stationary law of the reference chain is between `0.841`
and `1.146` times `(N H)⁻¹`. The numbers `β₀`, `β₁`, `C₁`, `c` and `N₀` depend only on the constants of the data set, on `|J|`, `Λ`, `C₀`, the dimension and the bounds of the friction. -/
theorem base (hN : 2 ≤ Fintype.card J) {κ l ς r γ₀ γ₁ C₀ Λ : ℝ} (γ0 : 0 < γ₀) : ∃ β₀ β₁ C₁ c : ℝ, 0 < β₀ ∧ 0 < c ∧ C₀ ≤ C₁ ∧ ∃ N₀ : ℕ,
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E}
    {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
    (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ γ, γ₀ ≤ γ → γ ≤ γ₁ → ∀ H₀ : E →L[ℝ] E, (∀ x y, ⟪H₀ x, y⟫ = ⟪x, H₀ y⟫) → (∀ x, x ≠ 0 → 0 < ⟪H₀ x, x⟫) →
    (∀ x, ⟪H₀ x, x⟫ ≤ Fintype.card ι * Λ * ‖x‖ ^ 2) → ∀ R : ℕ,
    (WarmUp.draws R ν E).real {ω | ¬ (β₀ ≤ Fintype.card ι * WarmUp.step (fun i => err g i q₀) H₀ γ ω ∧
      ∀ h, β₀ ≤ Fintype.card ι * h → h ≤ WarmUp.step (fun i => err g i q₀) H₀ γ ω → Fintype.card ι * h ≤ β₁ ∧
        ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂((dirac q₀).prod (stdGaussian E)) ≤ ENNReal.ofReal C₁ ∧
        ∀ μs : Measure (E × E), Fin2 m μs → Pg ν (fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) m h γ ∘ₘ μs = μs →
          ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∀ y, 0.841 * ⟪y, I y⟫ ≤ Fintype.card ι * ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ∧
            Fintype.card ι * ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ≤ 1.146 * ⟪y, I y⟫)} ≤ exp (-(c * R)) := by
  by_cases hc : 1 ≤ κ ∧ 0 < ς ∧ 0 < r ∧ γ₀ ≤ γ₁
  swap
  · refine ⟨1, 1, C₀, 1, one_pos, one_pos, le_rfl, 0, ?_⟩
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
  have c0 : 0 < 2 * (κs - 1 + 1 / 4 / 3) := by linarith
  refine ⟨β₀, β₁, C₁, (1 / 4) ^ 2 / (2 * (κs - 1 + 1 / 4 / 3)), β0, by positivity, by rw [hC₁]; exact le_max_left _ _, N₁ + N₂ + ⌈γ₁ * β₁ / (3 * η)⌉₊, ?_⟩
  intro ι _ _ _ hn g m H D q₀ hq ν _ hν γ g1 g2 H₀ sH pH tH R
  have hn' : N₁ + N₂ + ⌈γ₁ * β₁ / (3 * η)⌉₊ ≤ Fintype.card ι := hn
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
    have hq1 : √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₁ := hq.trans (by rw [hC₁]; exact le_max_left _ _)
    exact ⟨h4, (start_mom (by exact_mod_cast card0) h0.le h4 hq).trans (ENNReal.ofReal_le_ofReal (by rw [hC₁]; exact le_max_right _ _)),
      cov (by omega) D q₀ hq1 ν hν h γ h1 h4 hγ (soft h h0.le h3)⟩

/-- **The warm-up and a long run.** `R` batches at the point `q₀` and ten steps of power iteration with a symmetric and positive definite matrix `H₀` with eigenvalues at most `N Λ` give
the step `ĥ`. The constants `β₀`, `β₁`, `C` and `c`, and the number `N₀` for an accuracy `ε ≤ 1/2` and a number `q`, depend only on the constants of the data set, on `|J|`, `Λ`, `C₀`, the
dimension and the bounds of the friction. For `N ≥ N₀` data the following holds except with probability `exp (-c R)`. The step `ĥ` is between `β₀ / N` and `β₁ / N`. For every step `h`
between `β₀ / N` and `ĥ` the reference chain has exactly one stationary law. Its mean is the mode, and its covariance is between `0.841` and `1.146` times `(N H)⁻¹`. For
`C log (1 / ε) N ≤ k ≤ N ^ (q + 1)` the position of the algorithm after `k` steps has a coupling with this law in which the distance is less than `ε N ^ (-1/2)`, except with probability `ε`. -/
theorem warm (hN : 2 ≤ Fintype.card J) {κ l ς r γ₀ γ₁ C₀ Λ : ℝ} (γ0 : 0 < γ₀) : ∃ β₀ β₁ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ q : ℕ, ∃ N₀ : ℕ,
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E}
    {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
    (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ γ, γ₀ ≤ γ → γ ≤ γ₁ → ∀ H₀ : E →L[ℝ] E, (∀ x y, ⟪H₀ x, y⟫ = ⟪x, H₀ y⟫) → (∀ x, x ≠ 0 → 0 < ⟪H₀ x, x⟫) →
    (∀ x, ⟪H₀ x, x⟫ ≤ Fintype.card ι * Λ * ‖x‖ ^ 2) → ∀ R : ℕ,
    (WarmUp.draws R ν E).real {ω | ¬ (β₀ ≤ Fintype.card ι * WarmUp.step (fun i => err g i q₀) H₀ γ ω ∧ Fintype.card ι * WarmUp.step (fun i => err g i q₀) H₀ γ ω ≤ β₁ ∧
      ∀ h, β₀ ≤ Fintype.card ι * h → h ≤ WarmUp.step (fun i => err g i q₀) H₀ γ ω →
        Win g m H q₀ ν h γ ((dirac q₀).prod (stdGaussian E)) 0.841 1.146 ε (C * log (1 / ε)) ((Fintype.card ι : ℝ) ^ q))} ≤ exp (-(c * R)) := by
  obtain ⟨β₀, β₁, C₁, c, β0, c0, C01, N₁, base⟩ := base.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (γ₁ := γ₁) (C₀ := C₀) (Λ := Λ) hN γ0
  obtain ⟨a₁, C, C0, win⟩ := BigLong.window.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₁) hN β0 γ0
  refine ⟨β₀, β₁, C, c, β0, C0, c0, fun ε ε0 ε1 q => ?_⟩
  obtain ⟨N₂, win⟩ := win ε ε0 ε1 q
  refine ⟨N₁ + N₂, ?_⟩
  intro ι _ _ _ hn g m H D q₀ hq ν _ hν γ g1 g2 H₀ sH pH tH R
  refine le_trans (measureReal_mono ?_) (base (by omega) D q₀ hq ν hν γ g1 g2 H₀ sH pH tH R)
  intro ω hω good
  refine hω ⟨good.1, (good.2 _ good.1 le_rfl).1, fun h h1 h2 => ?_⟩
  obtain ⟨h3, st, cov⟩ := good.2 h h1 h2
  exact win_cov (win (by omega) D q₀ (hq.trans C01) ν hν h γ h1 h3 g1 g2 _ st).1 cov

/-- **The warm-up and a run of any length with the safeguard.** `R` batches at the point `q₀` and ten steps of power iteration with a symmetric and positive definite matrix `H₀` with
eigenvalues at most `N Λ` give the step `ĥ`. The numbers `β₀`, `C₁`, `C`, `c` and `r₀`, and `A` for an accuracy `ε ≤ 1/2`, depend only on the constants of the data set, on `|J|`, `Λ`, `C₀`,
the dimension and the bounds of the friction. Let the radius `r'` of the safeguard satisfy `r' ≤ r₀` and `N r' ^ 4 ≥ A`. The following holds except with probability `exp (-c R)`. The step
`ĥ` is at least `β₀ / N`. For every step `h` between `β₀ / N` and `ĥ` the state of the algorithm with the safeguard is close to the stationary law of the reference chain at every time
after `C log (1 / ε) N` steps, for the start at `q₀` with a standard normal velocity and for all other starts with fourth moments of at most `C₁`. The algorithm with the safeguard has exactly one
stationary law, and it is close to that of the reference chain, whose covariance is between `0.841` and `1.146` times `(N H)⁻¹`. -/
theorem warm_ever (hN : 2 ≤ Fintype.card J) {κ l ς r γ₀ γ₁ C₀ Λ : ℝ} (γ0 : 0 < γ₀) : ∃ β₀ C₁ C c r₀ : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧ 0 < r₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ A : ℝ, 0 < A ∧
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {g : ι → E → E} {m : E}
    {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
    (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ γ, γ₀ ≤ γ → γ ≤ γ₁ → ∀ H₀ : E →L[ℝ] E, (∀ x y, ⟪H₀ x, y⟫ = ⟪x, H₀ y⟫) → (∀ x, x ≠ 0 → 0 < ⟪H₀ x, x⟫) →
    (∀ x, ⟪H₀ x, x⟫ ≤ Fintype.card ι * Λ * ‖x‖ ^ 2) → ∀ r', 0 < r' → r' ≤ r₀ → A ≤ Fintype.card ι * r' ^ 4 → ∀ R : ℕ,
    (WarmUp.draws R ν E).real {ω | ¬ (β₀ ≤ Fintype.card ι * WarmUp.step (fun i => err g i q₀) H₀ γ ω ∧
      ∀ h, β₀ ≤ Fintype.card ι * h → h ≤ WarmUp.step (fun i => err g i q₀) H₀ γ ω →
        ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂((dirac q₀).prod (stdGaussian E)) ≤ ENNReal.ofReal C₁ ∧
        Ever g m H q₀ ν h γ r' C₁ 0.841 1.146 ε (C * log (1 / ε)))} ≤ exp (-(c * R)) := by
  obtain ⟨β₀, β₁, C₁, c, β0, c0, C01, N₁, base⟩ := base.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (γ₁ := γ₁) (C₀ := C₀) (Λ := Λ) hN γ0
  obtain ⟨a₁, r₀, C, r00, C0, win⟩ := BigLongEver.always.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₁) hN β0 γ0
  refine ⟨β₀, C₁, C, c, min r₀ 1, β0, C0, c0, lt_min r00 one_pos, fun ε ε0 ε1 => ?_⟩
  obtain ⟨A, A0, win⟩ := win ε ε0 ε1
  refine ⟨A + N₁, by positivity, ?_⟩
  intro ι _ _ _ g m H D q₀ hq ν _ hν γ g1 g2 H₀ sH pH tH r' r'0 r'r big R
  have hN₁ : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
  have hc : N₁ ≤ Fintype.card ι := by
    have k1 : (Fintype.card ι : ℝ) * r' ^ 4 ≤ Fintype.card ι * 1 := by
      gcongr; exact pow_le_one₀ r'0.le (r'r.trans (min_le_right _ _))
    have : (N₁ : ℝ) ≤ Fintype.card ι := by linarith
    exact_mod_cast this
  refine le_trans (measureReal_mono ?_) (base hc D q₀ hq ν hν γ g1 g2 H₀ sH pH tH R)
  intro ω hω good
  refine hω ⟨good.1, fun h h1 h2 => ?_⟩
  obtain ⟨h3, st, cov⟩ := good.2 h h1 h2
  exact ⟨st, ever_cov (win D q₀ (hq.trans C01) ν hν h γ h1 h3 g1 g2 r' r'0 (r'r.trans (min_le_left _ _)) (by linarith)).1 cov⟩

end RTS.BigLongWarm
