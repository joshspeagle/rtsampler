import RTS.Accuracy.GrowingNoise.GrowthMinorization

/-!
# The stationary law for score noise of linear growth (paper: `thm:minibatch`)

For every small step the chain has exactly one stationary law. Its moments are bounded uniformly in the step through the weight
`(1 + h |z|²) ^ (θ / h)`, and the palindromic form of the chain has a stationary law with the same positions.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.GrowLaw

open GrowWeight GrowEnergy GrowKernel GrowMinor RandomStep KineticRefresh RefreshExpansion StepSplitting SplitStep StationaryLaw
open ChainStep (mid nv GG Pk)
open HarrisKernel HarrisLaw

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  {ν : Measure β} [IsProbabilityMeasure ν] {γ h : ℝ} {s : E → E} {n : β → E → E} {Kh : ℝ → β → E → E →L[ℝ] E}

/-- Existence, uniqueness, the moment and the palindromic form at one step size, from the drift of a weight and a common part.
-/
theorem one (hγ : 0 < γ) (h0 : 0 < h) (h1 : h ≤ 1) (M : Msr s n (Kh h)) {w : E × E → ℝ} (mw : Measurable w) (w1 : ∀ z, 1 ≤ w z)
    {c D : ℝ} (c0 : 0 < c) (D0 : 0 ≤ D) (ch : c * h < 1)
    (dr : ∀ γ', γ / 2 ≤ γ' → γ' ≤ γ → ∀ z, ∫⁻ y, ∫⁻ x, ENNReal.ofReal (w x) ∂refresh E γ' h y ∂Mk s n ν Kh h z ≤
      ENNReal.ofReal ((1 - c * h) * w z + D * h))
    (sm : ∃ η : Measure (E × E), η ≠ 0 ∧ ∀ z, w z ≤ 8 * (D + 1) / c + 1 → η ≤ (Pk s n ν Kh γ h ∘ₖ Pk s n ν Kh γ h) z) :
    ∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧ Pk s n ν Kh γ h ∘ₘ μ = μ ∧
      (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Pk s n ν Kh γ h ∘ₘ μ' = μ' → μ' = μ) ∧
      ∫⁻ z, ENNReal.ofReal (w z) ∂μ ≤ ENNReal.ofReal (D / c) ∧
      ∃ μ' : Measure (E × E), IsProbabilityMeasure μ' ∧ Qk s n ν Kh γ h ∘ₘ μ' = μ' ∧
        ∫⁻ z, ENNReal.ofReal (w z) ∂μ' ≤ ENNReal.ofReal (D / c + D) ∧
        ∀ f : E → ℝ≥0∞, Measurable f → ∫⁻ z, f z.1 ∂μ' = ∫⁻ z, f z.1 ∂μ := by
  have mk := Pk_markov (ν := ν) M γ
  have mM := Mk_markov (ν := ν) M
  have mQ := Qk_markov (ν := ν) M γ
  have mE : Measurable fun z => ENNReal.ofReal (w z) := mw.ennreal_ofReal
  have w0 : ∀ z, 0 ≤ w z := fun z => zero_le_one.trans (w1 z)
  have q0 : 0 ≤ 1 - c * h := by linarith
  have chp : 0 < c * h := by positivity
  have d1 : ∀ z, ∫⁻ y, ENNReal.ofReal (w y) ∂Pk s n ν Kh γ h z ≤ ENNReal.ofReal ((1 - c * h) * w z + D * h) := fun z => by
    rw [lint_P M γ mE]; exact dr γ (by linarith) le_rfl z
  have d2 : ∀ z, ∫⁻ y, ENNReal.ofReal (w y) ∂(Pk s n ν Kh γ h ∘ₖ Pk s n ν Kh γ h) z ≤
      ENNReal.ofReal ((1 - c * h) ^ 2 * w z + 2 * (D + 1) * h) := fun z => by
    rw [Kernel.lintegral_comp _ _ _ mE]
    calc _ ≤ ∫⁻ x, ENNReal.ofReal (1 - c * h) * ENNReal.ofReal (w x) + ENNReal.ofReal (D * h) ∂Pk s n ν Kh γ h z := by
          refine lintegral_mono fun x => (d1 x).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_add (mul_nonneg q0 (w0 x)) (by positivity), ENNReal.ofReal_mul q0]
      _ = ENNReal.ofReal (1 - c * h) * ∫⁻ x, ENNReal.ofReal (w x) ∂Pk s n ν Kh γ h z + ENNReal.ofReal (D * h) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ mE, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (1 - c * h) * ENNReal.ofReal ((1 - c * h) * w z + D * h) + ENNReal.ofReal (D * h) := by
          gcongr; exact d1 z
      _ = ENNReal.ofReal ((1 - c * h) * ((1 - c * h) * w z + D * h) + D * h) := by
          rw [← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_add (mul_nonneg q0 (add_nonneg (mul_nonneg q0 (w0 z)) (by positivity)))
            (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ c * h * (D * h) := by positivity
          nlinarith
  obtain ⟨η, η0, hη⟩ := sm
  have har : Har (Pk s n ν Kh γ h ∘ₖ Pk s n ν Kh γ h) w ((1 - c * h) ^ 2) (2 * (D + 1) * h) (8 * (D + 1) / c + 1) η := by
    refine ⟨mw, w1, by positivity, by nlinarith, by positivity, d2, ?_, hη, η0⟩
    have e : 1 - (1 - c * h) ^ 2 = c * h * (2 - c * h) := by ring
    have k : 4 * (2 * (D + 1) * h) / (1 - (1 - c * h) ^ 2) ≤ 8 * (D + 1) / c := by
      rw [e, div_le_div_iff₀ (by nlinarith) c0]
      have : 0 ≤ (D + 1) * (c * h) * (1 - c * h) := by positivity
      nlinarith
    linarith
  obtain ⟨μ, pμ, sμ, uμ⟩ := stationary_two har
  -- the moment
  have mom : ∫⁻ z, ENNReal.ofReal (w z) ∂μ ≤ ENNReal.ofReal (D / c) := by
    have := StepDrift.drift_stationary (μ := μ) (G := fun z => ENNReal.ofReal (w z)) mE
      (fun _ => ENNReal.ofReal_ne_top) (q := ENNReal.ofReal (1 - c * h)) (b := ENNReal.ofReal (D * h))
      (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by linarith))
      ENNReal.ofReal_ne_top fun N => ?_
    · refine this.trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ q0, ← ENNReal.ofReal_div_of_pos (by linarith)]
      congr 1; field_simp; ring
    · have mN : Measurable fun z => min (ENNReal.ofReal (w z)) (N : ℝ≥0∞) := mE.min measurable_const
      have : ∫⁻ z, min (ENNReal.ofReal (w z)) (N : ℝ≥0∞) ∂μ =
          ∫⁻ z, ∫⁻ y, min (ENNReal.ofReal (w y)) (N : ℝ≥0∞) ∂Pk s n ν Kh γ h z ∂μ := by
        conv_lhs => rw [← sμ]
        exact Measure.lintegral_bind (Kernel.aemeasurable _) mN.aemeasurable
      rw [this]
      refine lintegral_mono fun z => le_min ?_ ?_
      · refine (lintegral_mono fun y => min_le_left _ _).trans ((d1 z).trans (le_of_eq ?_))
        rw [ENNReal.ofReal_add (mul_nonneg q0 (w0 z)) (by positivity), ENNReal.ofReal_mul q0]
      · refine (lintegral_mono fun y => min_le_right _ _).trans ?_
        rw [lintegral_const, measure_univ, mul_one]
  refine ⟨μ, pμ, sμ, uμ, mom, ?_⟩
  -- the palindromic form
  let O := refresh E (γ / 2) h
  let K := Mk s n ν Kh h
  have mK : IsMarkovKernel K := mM
  have I : ∀ {f : E × E → ℝ≥0∞}, Measurable f → ∫⁻ z, f z ∂((O ∘ₖ K) ∘ₘ μ) =
      ∫⁻ z, ∫⁻ y, ∫⁻ x, f x ∂O y ∂K z ∂μ := fun {f} mf => by
    rw [Measure.lintegral_bind (O ∘ₖ K).aemeasurable mf.aemeasurable]
    exact lintegral_congr fun z => Kernel.lintegral_comp _ _ _ mf
  have P : ∀ {f : E × E → ℝ≥0∞}, Measurable f → ∫⁻ z, ∫⁻ y, f y ∂Pk s n ν Kh γ h z ∂μ = ∫⁻ z, f z ∂μ := fun {f} mf => by
    conv_rhs => rw [← sμ]
    exact (Measure.lintegral_bind (Kernel.aemeasurable _) mf.aemeasurable).symm
  refine ⟨(O ∘ₖ K) ∘ₘ μ, inferInstance, Measure.ext_of_lintegral _ fun f mf => ?_, ?_, fun f mf => ?_⟩
  · let u : E × E → ℝ≥0∞ := fun z => ∫⁻ y, ∫⁻ x, f x ∂O y ∂K z
    have mu : Measurable u := mf.lintegral_kernel.lintegral_kernel
    rw [Measure.lintegral_bind (Kernel.aemeasurable _) mf.aemeasurable, I mf.lintegral_kernel, I mf]
    simp only [lint_Q M γ mf]
    calc _ = ∫⁻ z, ∫⁻ y, u y ∂Pk s n ν Kh γ h z ∂μ := by
          refine lintegral_congr fun z => ?_
          rw [lint_P M γ mu]
          exact lintegral_congr fun y => half_half hγ h0 mu y
      _ = _ := P mu
  · rw [I mE]
    calc _ ≤ ∫⁻ z, ENNReal.ofReal (w z) + ENNReal.ofReal D ∂μ := by
          refine lintegral_mono fun z => (dr (γ / 2) le_rfl (by linarith) z).trans ?_
          rw [← ENNReal.ofReal_add (w0 z) D0]
          refine ENNReal.ofReal_le_ofReal ?_
          have a := mul_le_of_le_one_left (w0 z) (by linarith : 1 - c * h ≤ 1)
          have b := mul_le_of_le_one_right D0 h1
          linarith
      _ = ∫⁻ z, ENNReal.ofReal (w z) ∂μ + ENNReal.ofReal D := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (D / c) + ENNReal.ofReal D := by gcongr
      _ = _ := (ENNReal.ofReal_add (by positivity) D0).symm
  · have mf1 : Measurable fun z : E × E => f z.1 := mf.comp measurable_fst
    have fr : ∀ γ' y, ∫⁻ x, f x.1 ∂refresh E γ' h y = f y.1 := fun γ' y => by
      rw [lint_O γ' h mf1]; simp [mv]
    rw [I mf1, ← P mf1]
    refine lintegral_congr fun z => ?_
    rw [lint_P M γ mf1]
    simp only [O, K, fr]

/-! ### The weight in terms of the norm -/

/-- A smaller energy with a smaller exponent. -/
theorem wt_scale {θ C h N V : ℝ} (h0 : 0 < h) (θ0 : 0 ≤ θ) (C1 : 1 ≤ C) (N0 : 0 ≤ N) (hN : N ≤ C * V) :
    wt (θ / C) h N ≤ wt θ h V := by
  have C0 : 0 < C := by linarith
  have V0 : 0 ≤ V := by
    by_contra c; push Not at c
    have := mul_neg_of_pos_of_neg C0 c; linarith
  have b := one_add_mul_self_le_rpow_one_add (s := h * V) (by have : 0 ≤ h * V := by positivity
                                                              linarith) C1
  unfold wt
  have a0 : 0 ≤ 1 + h * N := by positivity
  have a1 : 0 ≤ 1 + h * V := by positivity
  calc (1 + h * N) ^ (θ / C / h) ≤ ((1 + h * V) ^ C) ^ (θ / C / h) := by
        refine rpow_le_rpow a0 (le_trans ?_ b) (by positivity)
        have := mul_le_mul_of_nonneg_left hN h0.le
        linarith
    _ = _ := by rw [← rpow_mul a1]; congr 1; field_simp

variable {U : E → ℝ} {ε : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The energy controls the norm of the state. -/
theorem norm_le_Vz {cU : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (ε0 : 0 ≤ ε) (cU0 : 0 < cU) (hε : 2 * ε ^ 2 ≤ cU)
    (lo : ∀ y, cU * ‖y‖ ^ 2 ≤ U y) (z : E × E) : ‖z‖ ^ 2 ≤ (2 / cU + 2) * Vz U ε h z := by
  have L := En_lo h0 ε0 hε lo (mid h z) z.2
  obtain ⟨y, hy⟩ : ∃ y, y = mid h z := ⟨_, rfl⟩
  have e : z.1 = y - (h / 2) • z.2 := by rw [hy]; simp [mid]
  have a : ‖z.1‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + ‖z.2‖ ^ 2 := by
    have t : ‖z.1‖ ≤ ‖y‖ + 1 / 2 * ‖z.2‖ := by
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
    have := mul_self_le_mul_self (norm_nonneg _) t
    nlinarith [sq_nonneg (‖y‖ - 1 / 2 * ‖z.2‖), sq_nonneg ‖z.2‖]
  have b : ‖z‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + ‖z.2‖ ^ 2 := by
    rcases max_choice ‖z.1‖ ‖z.2‖ with q | q
    · rw [Prod.norm_def, q]; exact a
    · rw [Prod.norm_def, q]; nlinarith [sq_nonneg ‖y‖]
  rw [← hy] at L
  unfold Vz
  rw [← hy]
  obtain ⟨V, hV⟩ : ∃ V, V = En U ε h y z.2 := ⟨_, rfl⟩
  rw [← hV] at L ⊢
  have c1 : ‖y‖ ^ 2 ≤ V / cU := by rw [le_div_iff₀ cU0]; nlinarith [sq_nonneg ‖z.2‖]
  have c2 : ‖z.2‖ ^ 2 ≤ 2 * V := by nlinarith [mul_nonneg cU0.le (sq_nonneg ‖y‖)]
  calc _ ≤ 2 * (V / cU) + 2 * V := b.trans (by linarith)
    _ = _ := by ring

/-- The chain for all step sizes up to `h₀`: force `s h`, noise `n h`, damping `Kh h`, energy `U h`. -/
structure Fam (U : ℝ → E → ℝ) (s : ℝ → E → E) (n : ℝ → β → E → E) (Kh : ℝ → β → E → E →L[ℝ] E) (ν : Measure β)
    (h₀ δ α ζ Λ cU CU CY Cn ρ₀ : ℝ) : Prop where
  cont : ∀ h, 0 < h → h ≤ h₀ → Continuous (U h)
  msr : ∀ h, 0 < h → h ≤ h₀ → Msr (s h) (n h) (Kh h)
  mod : ∀ h, 0 < h → h ≤ h₀ → Model (U h) (s h) (n h) (Kh h) ν h δ α ζ Λ cU CU CY Cn ρ₀
  loc : ∃ b, ν {b} ≠ 0 ∧ ∃ Cg, 0 ≤ Cg ∧ ∀ ρ, ∃ l, 0 ≤ l ∧ ∃ h', 0 < h' ∧ ∀ h, 0 < h → h ≤ h' → Loc (s h) (n h) Kh h b ρ l Cg

/-- What the chain does for small steps: one stationary law, the weight, the palindromic form. -/
def Law (s : ℝ → E → E) (n : ℝ → β → E → E) (Kh : ℝ → β → E → E →L[ℝ] E) (ν : Measure β) (γ θ h₁ B : ℝ) : Prop :=
  ∀ h, 0 < h → h ≤ h₁ → ∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧ Pk (s h) (n h) ν Kh γ h ∘ₘ μ = μ ∧
    (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Pk (s h) (n h) ν Kh γ h ∘ₘ μ' = μ' → μ' = μ) ∧
    ∫⁻ z, ENNReal.ofReal (wt θ h (‖z‖ ^ 2)) ∂μ ≤ ENNReal.ofReal B ∧
    ∃ μ' : Measure (E × E), IsProbabilityMeasure μ' ∧ Qk (s h) (n h) ν Kh γ h ∘ₘ μ' = μ' ∧
      ∫⁻ z, ENNReal.ofReal (wt θ h (‖z‖ ^ 2)) ∂μ' ≤ ENNReal.ofReal B ∧
      ∀ f : E → ℝ≥0∞, Measurable f → ∫⁻ z, f z.1 ∂μ' = ∫⁻ z, f z.1 ∂μ

set_option maxHeartbeats 1000000 in
/-- **Existence, uniqueness and moments of the stationary law** for score noise that grows linearly, with a bound on the noise
far out (`Model.small`) whose constant `ρ₀` depends on the drift of the force and the damping only. -/
theorem law {δ α Λ cU CY : ℝ} (δ0 : 0 < δ) (δ1 : δ < 1) (α0 : 0 < α) (Λ0 : 0 ≤ Λ) (cU0 : 0 < cU) (CY0 : 0 ≤ CY)
    (hγ : 0 < γ) : ∃ ρ₀, 0 < ρ₀ ∧ ∀ {β : Type u} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] (ν : Measure β)
      [IsProbabilityMeasure ν] (ζ CU Cn h₀ : ℝ), 0 ≤ ζ → 0 ≤ CU → 0 ≤ Cn → 0 < h₀ →
      ∀ (U : ℝ → E → ℝ) (s : ℝ → E → E) (n : ℝ → β → E → E) (Kh : ℝ → β → E → E →L[ℝ] E),
        Fam U s n Kh ν h₀ δ α ζ Λ cU CU CY Cn ρ₀ → ∃ θ, 0 < θ ∧ ∃ h₁, 0 < h₁ ∧ h₁ ≤ h₀ ∧ h₁ ≤ 1 ∧ ∃ B, 0 ≤ B ∧
          Law s n Kh ν γ θ h₁ B := by
  obtain ⟨ε, ε0, ε1, εc, ρ₀, ρ0, F⟩ := drift_z.{u} (E := E) δ0 δ1 α0 Λ0 cU0 CY0 hγ
  refine ⟨ρ₀, ρ0, fun {β} _ _ _ ν hν ζ CU Cn h₀ z0 CU0 Cn0 h00 U s n Kh H => ?_⟩
  obtain ⟨θ, θ0, h₂, h20, h21, c, c0, D, D0, G⟩ := F ζ CU Cn z0 CU0 Cn0
  obtain ⟨b, hb, Cg, Cg0, L⟩ := H.loc
  obtain ⟨C, hC⟩ : ∃ C, C = 2 / cU + 2 := ⟨_, rfl⟩
  have C1 : 1 ≤ C := by rw [hC]; have : 0 ≤ 2 / cU := by positivity
                        linarith
  -- the ball that contains the small set
  obtain ⟨Rw, hRw⟩ : ∃ Rw, Rw = 8 * (D + 1) / c + 1 := ⟨_, rfl⟩
  have Rw1 : 1 ≤ Rw := by rw [hRw]; have : 0 ≤ 8 * (D + 1) / c := by positivity
                          linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * log Rw / θ := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; have := log_nonneg Rw1; positivity
  obtain ⟨ρ', ρ'0, mi⟩ := minor (E := E) (β := β) (ν := ν) hγ (sqrt_nonneg (C * Q)) Cg0
  obtain ⟨l, l0, h₃, h30, hL⟩ := L ρ'
  obtain ⟨h₄, h40, h41, mi⟩ := mi l l0
  refine ⟨θ / C, by positivity, min (min h₀ h₂) (min (min h₃ h₄) (min (1 / (Q + 1)) (1 / (2 * c)))), by positivity,
    (min_le_left _ _).trans (min_le_left _ _), ((min_le_left _ _).trans (min_le_right _ _)).trans h21, D / c + D, by positivity,
    fun h hp hh => ?_⟩
  have a1 : h ≤ h₀ := hh.trans ((min_le_left _ _).trans (min_le_left _ _))
  have a2 : h ≤ h₂ := hh.trans ((min_le_left _ _).trans (min_le_right _ _))
  have a3 : h ≤ h₃ := hh.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have a4 : h ≤ h₄ := hh.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have a5 : h ≤ 1 / (Q + 1) := hh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have a6 : h ≤ 1 / (2 * c) := hh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h1 : h ≤ 1 := a2.trans h21
  have ch : c * h < 1 := by
    have := (le_div_iff₀ (by positivity)).mp a6; linarith
  have hQ1 : Q < 1 / h := by
    have := (le_div_iff₀ (by positivity)).mp a5
    rw [lt_div_iff₀ hp]; linarith
  have Mo := H.mod h hp a1
  have Ms := H.msr h hp a1
  have cU' := H.cont h hp a1
  have V0 : ∀ z, 0 ≤ Vz (U h) ε h z := fun z => le_trans (by positivity) (En_lo hp.le ε0.le εc Mo.lo (mid h z) z.2)
  have nV := norm_le_Vz hp.le h1 ε0.le cU0 εc Mo.lo
  rw [← hC] at nV
  have wle : ∀ z : E × E, wt (θ / C) h (‖z‖ ^ 2) ≤ wt θ h (Vz (U h) ε h z) := fun z =>
    wt_scale hp θ0.le C1 (sq_nonneg _) (nV z)
  obtain ⟨μ, p1, p2, p3, p4, μ', q1, q2, q3, q4⟩ := one (ν := ν) (w := fun z => wt θ h (Vz (U h) ε h z)) hγ hp h1 Ms
    ((wt_meas θ h).comp (Vz_meas cU' hp.le)) (fun z => one_le_wt hp θ0.le (V0 z)) c0 D0 ch
    (G ν h hp a2 (U h) (s h) (n h) Kh cU' Ms Mo) (by
      obtain ⟨η, η0, hη⟩ := mi h hp a4 (s h) (n h) Kh Ms b hb (hL h hp a3)
      refine ⟨η, η0, fun z hz => hη z ?_⟩
      rw [← hRw] at hz
      have e1 := (exp_le_wt hp θ0.le (V0 z)).trans hz
      have e2 : θ / 2 * min (Vz (U h) ε h z) (1 / h) ≤ log Rw := (le_log_iff_exp_le (by linarith)).mpr e1
      have e3 : min (Vz (U h) ε h z) (1 / h) ≤ Q := by
        rw [hQ, le_div_iff₀ θ0]; linarith
      have e4 : Vz (U h) ε h z ≤ Q := by
        rcases min_le_iff.mp e3 with k | k
        · exact k
        · linarith
      refine le_sqrt_of_sq_le ((nV z).trans ?_)
      gcongr)
  refine ⟨μ, p1, p2, p3, ?_, μ', q1, q2, ?_, q4⟩
  · refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (wle z)).trans (p4.trans (ENNReal.ofReal_le_ofReal ?_))
    linarith
  · exact (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (wle z)).trans q3

end RTS.GrowLaw
