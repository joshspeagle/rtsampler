import RTS.Langevin.CoordinateTimes.RunAverageVariance
import RTS.Langevin.CoordinateTimes.AutocorrelationTime
import RTS.Concentration.UTurn.SquaredCoordinateFlow

/-!
# The cost of the average over a run (paper: `thm:chain-times`(v))

* `start_times`: from every start that is invariant under rotations and has `E exp(2|X|) ≤ A`, the variance of the average of
  `n` records times `n` is within `ε + C/n` of `R` times the integrated autocorrelation time of the limit linear chain.
* `run_cost`: with batches of `B` data, `σ² = σ₁²/B`, the variance of the average times the cost `n B` of the run tends to
  `(γₙ + γᵣ)/γₙ σ₁²` for `n → ∞` and `D → ∞`, and then `h → 0`. The relative error does not depend on `B` and `σ₁`.
* `gstart`: the start `x ~ N(0, I_D)` with a uniform direction. `attained`: from this start the refresh-free chain has
  `Var(mean) n B ≤ (1 + ε) σ₁²`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.IatAttain

open Sampler NoisyStep StepNoise StepMoments StepDrift Existence CoordPath CoordNoisy LangevinLimit IatNear IatLag IatCorr IatRun

variable {γn γr : ℝ}

/-- **`thm:chain-times`(v).** -/
theorem start_times (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∃ C₀, 0 ≤ C₀ ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 →
    ∃ R, 0 < R ∧ |R - 1| ≤ C₀ * h ∧ Fl h σ T (R, 0) = (R, 0) ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (Q : Measure Ω)
      [IsProbabilityMeasure Q] (w : ℕ × Fin 2 → Ω → ℝ), LinChain.Noise w Q → ∀ A ε : ℝ, 0 < A → 0 < ε →
      ∃ D₀ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ →
        ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Inv μ →
          ∫⁻ s, ENNReal.ofReal (exp (2 * ‖s.1‖)) ∂μ ≤ ENNReal.ofReal A → ∀ e : E, ‖e‖ = 1 →
            (∀ i, ∫ p, coord h σ d κ ν e i p ∂μ.prod (seqL (NL E)) = 0) ∧ ∀ n : ℕ, n ≠ 0 →
              |n * Var[fun p => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, coord h σ d κ ν e i p; μ.prod (seqL (NL E))] -
                R * iat (acf Q w h σ T R fun x => x)| ≤ ε + C / n := by
  obtain ⟨h0, h00, C₀, C₀0, HS⟩ := setup hγ hr
  refine ⟨h0, h00, C₀, C₀0, fun h σ T S hh => ?_⟩
  obtain ⟨R, H, HR⟩ := HS h σ T S hh
  refine ⟨R, H.hR, HR, H.fix, fun Ω _ Q _ w hw A ε hA hε => ?_⟩
  have a : acf Q w h σ T R (fun x => x) = fun k => (LimitLinear.M h σ T R ^ k) 0 0 :=
    funext fun k => acf_eq H.h0 H.hσ H.hT H.hR H.fix hw k
  rw [a]
  exact run_var H hA hε

/-- The cost of a run for one value of `σ₁`. -/
theorem run_cost_aux (hγ : 0 < γn) (hr : 0 ≤ γr) (σ1 : ℝ) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) : ∃ h1, 0 < h1 ∧ ∀ h σ T,
    Scaled γn γr h σ T → h ≤ h1 → ∃ (D₀ δ : ℝ) (n₀ : ℕ), 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d →
      |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Inv μ →
        ∫⁻ s, ENNReal.ofReal (exp (2 * ‖s.1‖)) ∂μ ≤ ENNReal.ofReal A → ∀ e : E, ‖e‖ = 1 → ∀ n : ℕ, n₀ ≤ n →
          |Var[fun p => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, coord h σ d κ ν e i p; μ.prod (seqL (NL E))] *
            (n * (σ1 ^ 2 / σ ^ 2)) - (γn + γr) / γn * σ1 ^ 2| ≤ ε := by
  obtain ⟨h0, h00, C₀, C₀0, HS⟩ := start_times hγ hr
  obtain ⟨h1, h10, L⟩ := IatMain.limit_cost hγ hr σ1 C₀ (show 0 < ε / 8 by positivity)
  obtain ⟨g, hg⟩ : ∃ g, g = (γn + γr) / γn * σ1 ^ 2 := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by rw [hg]; positivity
  refine ⟨min (min h0 h1) (min (1 / (C₀ + 1)) (ε / (8 * ((C₀ + 1) * (g + 1))))), by positivity, fun h σ T S hh => ?_⟩
  simp only [le_min_iff] at hh
  obtain ⟨⟨hh0, hh1⟩, hh2, hh3⟩ := hh
  obtain ⟨R, R0, R1, F, K⟩ := HS h σ T S hh0
  have a := L h σ T R S hh1 R0 R1 F
  have s0 := S.hσ
  have hp := S.h0
  obtain ⟨B, hB⟩ : ∃ B, B = σ1 ^ 2 / σ ^ 2 := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨t, ht⟩ : ∃ t, t = iat (acf (seqL CoordChain.γ2) CoordLangevin.wseq h σ T R fun x => x) := ⟨_, rfl⟩
  rw [← hB, ← ht, ← hg] at a
  obtain ⟨D₀, δ, C, δ0, C0, V⟩ := K _ _ _ CoordLangevin.noise_seq A (ε / (8 * (B + 1))) hA (by positivity)
  rw [← ht] at V
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (8 * ((B + 1) * C) / ε)
  refine ⟨D₀, δ, n₀ + 1, δ0, fun E _ _ _ _ _ d κ ν P hd hν μ pμ inv hμ e he n hn => ?_⟩
  have n1 : n ≠ 0 := by omega
  have np : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero n1
  have k := (V E d κ ν P hd hν μ pμ inv hμ e he).2 n n1
  rw [← hB, ← hg]
  obtain ⟨v, hv⟩ : ∃ v, v = Var[fun p => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, coord h σ d κ ν e i p;
    μ.prod (seqL (NL E))] := ⟨_, rfl⟩
  rw [← hv] at k ⊢
  -- the bias of the radius
  have bR : |R - 1| * g ≤ ε / 8 := by
    have x : C₀ * h ≤ (C₀ + 1) * (ε / (8 * ((C₀ + 1) * (g + 1)))) := mul_le_mul (by linarith) hh3 hp.le (by positivity)
    calc |R - 1| * g ≤ (C₀ + 1) * (ε / (8 * ((C₀ + 1) * (g + 1)))) * (g + 1) :=
          mul_le_mul (R1.trans x) (by linarith) g0 (by positivity)
      _ = _ := by field_simp
  have R2 : R ≤ 2 := by
    have x : C₀ * h ≤ (C₀ + 1) * (1 / (C₀ + 1)) := mul_le_mul (by linarith) hh2 hp.le (by positivity)
    rw [mul_one_div_cancel (by positivity)] at x
    linarith [(abs_le.mp R1).2]
  have cn : B * (C / n) ≤ ε / 8 := by
    have x : 8 * ((B + 1) * C) / ε ≤ n := hn₀.trans (by exact_mod_cast (by omega : n₀ ≤ n))
    rw [div_le_iff₀ hε] at x
    rw [mul_div_assoc', div_le_iff₀ np]
    nlinarith
  have e1 : B * (ε / (8 * (B + 1))) ≤ ε / 8 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have m1 : B * |n * v - R * t| ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left k B0).trans ?_
    rw [mul_add]; linarith
  have m2 : R * |B * t - g| ≤ ε / 4 := by
    calc R * |B * t - g| ≤ 2 * (ε / 8) := mul_le_mul R2 a (abs_nonneg _) zero_le_two
      _ = _ := by ring
  calc |v * (n * B) - g| = |B * (n * v - R * t) + R * (B * t - g) + (R - 1) * g| := by congr 1; ring
    _ ≤ |B * (n * v - R * t)| + |R * (B * t - g)| + |(R - 1) * g| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = B * |n * v - R * t| + R * |B * t - g| + |R - 1| * g := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg B0, abs_of_pos R0, abs_of_nonneg g0]
    _ ≤ ε := by linarith

/-- **The cost of a run.** `n B` is the number of datum-gradients of `n` steps. -/
theorem run_cost (hγ : 0 < γn) (hr : 0 ≤ γr) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) : ∃ h1, 0 < h1 ∧ ∀ h σ T,
    Scaled γn γr h σ T → h ≤ h1 → ∃ (D₀ δ : ℝ) (n₀ : ℕ), 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d →
      |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Inv μ →
        ∫⁻ s, ENNReal.ofReal (exp (2 * ‖s.1‖)) ∂μ ≤ ENNReal.ofReal A → ∀ e : E, ‖e‖ = 1 → ∀ n : ℕ, n₀ ≤ n →
          ∀ B σ1 : ℝ, 0 < B → σ ^ 2 = σ1 ^ 2 / B →
            |Var[fun p => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, coord h σ d κ ν e i p; μ.prod (seqL (NL E))] * (n * B) -
              (γn + γr) / γn * σ1 ^ 2| ≤ ε * σ1 ^ 2 := by
  obtain ⟨h1, h10, H⟩ := run_cost_aux hγ hr 1 hA hε
  refine ⟨h1, h10, fun h σ T S hh => ?_⟩
  obtain ⟨D₀, δ, n₀, δ0, K⟩ := H h σ T S hh
  refine ⟨D₀, δ, n₀, δ0, fun E _ _ _ _ _ d κ ν P hd hν μ pμ inv hμ e he n hn B σ1 hB hσ => ?_⟩
  have k := K E d κ ν P hd hν μ pμ inv hμ e he n hn
  have s0 := S.hσ
  have eB : B * σ ^ 2 = σ1 ^ 2 := by rw [hσ]; field_simp
  obtain ⟨v, hv⟩ : ∃ v, v = Var[fun p => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, coord h σ d κ ν e i p;
    μ.prod (seqL (NL E))] := ⟨_, rfl⟩
  rw [← hv] at k ⊢
  have e1 : v * (n * B) - (γn + γr) / γn * σ1 ^ 2 = σ1 ^ 2 * (v * (n * (1 ^ 2 / σ ^ 2)) - (γn + γr) / γn * 1 ^ 2) := by
    rw [← eB]; field_simp
  rw [e1, abs_mul, abs_of_nonneg (sq_nonneg σ1), mul_comm ε]
  exact mul_le_mul_of_nonneg_left k (sq_nonneg σ1)

section start

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The start `x ~ N(0, I_D)` with a uniform direction that is independent of `x`. The first component is `x/√D`. -/
noncomputable def gstart : Measure (E × Dir E) :=
  ((stdGaussian E).map fun y => (√(Module.finrank ℝ E : ℝ))⁻¹ • y).prod (unif E)

theorem meas_scale : Measurable fun y : E => (√(Module.finrank ℝ E : ℝ))⁻¹ • y := by fun_prop

theorem gstart_prob [Nontrivial E] : IsProbabilityMeasure (gstart E) := by
  haveI : IsProbabilityMeasure ((stdGaussian E).map fun y => (√(Module.finrank ℝ E : ℝ))⁻¹ • y) :=
    (Measure.isProbabilityMeasure_map_iff (meas_scale E).aemeasurable).mpr inferInstance
  unfold gstart
  infer_instance

theorem gstart_inv [Nontrivial E] : Inv (gstart E) := fun g => by
  haveI : IsProbabilityMeasure ((stdGaussian E).map fun y => (√(Module.finrank ℝ E : ℝ))⁻¹ • y) :=
    (Measure.isProbabilityMeasure_map_iff (meas_scale E).aemeasurable).mpr inferInstance
  have mg : Measurable (g : E → E) := g.continuous.measurable
  have mr : Measurable (rotD g : Dir E → Dir E) := (g.continuous.comp continuous_subtype_val).measurable.subtype_mk
  have e1 : ((stdGaussian E).map fun y => (√(Module.finrank ℝ E : ℝ))⁻¹ • y).map g =
      (stdGaussian E).map fun y => (√(Module.finrank ℝ E : ℝ))⁻¹ • y := by
    conv_rhs => rw [← stdGaussian_map g]
    rw [Measure.map_map mg (meas_scale E), Measure.map_map (meas_scale E) mg]
    congr 1
    funext y
    exact g.map_smul _ y
  have e2 : (rotS g : E × Dir E → E × Dir E) = Prod.map g (rotD g) := rfl
  unfold gstart
  rw [e2, ← Measure.map_prod_map _ _ mg mr, e1, LargeSquare.unif_rot]

/-- `E exp(2|x|/√D)` is bounded uniformly in the dimension. -/
theorem gstart_exp [Nontrivial E] (h16 : 16 ≤ Module.finrank ℝ E) :
    ∫⁻ s, ENNReal.ofReal (exp (2 * ‖s.1‖)) ∂gstart E ≤ ENNReal.ofReal (exp 2 * (6 * exp 4)) := by
  obtain ⟨d, hd⟩ : ∃ d, d = √(Module.finrank ℝ E : ℝ) := ⟨_, rfl⟩
  have hD : d ^ 2 = Module.finrank ℝ E := by rw [hd]; exact sq_sqrt (Nat.cast_nonneg _)
  have d1 : 1 ≤ d := by
    rw [hd]; refine le_sqrt_of_sq_le ?_
    have : (16 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast h16
    linarith
  have d0 : 0 < d := by linarith
  haveI : IsProbabilityMeasure ((stdGaussian E).map fun y => (√(Module.finrank ℝ E : ℝ))⁻¹ • y) :=
    (Measure.isProbabilityMeasure_map_iff (meas_scale E).aemeasurable).mpr inferInstance
  have mf : Measurable fun x : E => ENNReal.ofReal (exp (2 * ‖x‖)) :=
    (measurable_exp.comp (measurable_norm.const_mul 2)).ennreal_ofReal
  have t := lintegral_map (μ := gstart E) mf measurable_fst
  have fs : (gstart E).map Prod.fst = (stdGaussian E).map fun y => (√(Module.finrank ℝ E : ℝ))⁻¹ • y := by
    unfold gstart; rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [fs, lintegral_map mf (meas_scale E), ← hd] at t
  rw [← t]
  obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
  have J := lintegral_J3 (E := E) (d := d) d0.le hD h16 hu hu
  have mJ := measurable_J3 (E := E) d u u
  have pt : ∀ y : E, ENNReal.ofReal (exp (2 * ‖d⁻¹ • y‖)) ≤ ENNReal.ofReal (exp 2) * ENNReal.ofReal (J3 d u u y) := fun y => by
    rw [← ENNReal.ofReal_mul (exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have n1 : ‖d⁻¹ • y‖ ^ 2 ≤ 1 + |Yn d y| := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg d0.le, mul_pow]
      have y1 : d⁻¹ ^ 2 * ‖y‖ ^ 2 = 1 + Yn d y / d := by unfold Yn; field_simp; ring
      rw [y1]
      have : Yn d y / d ≤ |Yn d y| := by
        refine (div_le_div_of_nonneg_right (le_abs_self _) d0.le).trans (div_le_self (abs_nonneg _) d1)
      linarith
    have n2 : 2 * ‖d⁻¹ • y‖ ≤ 2 + |Yn d y| := by nlinarith [sq_nonneg (‖d⁻¹ • y‖ - 1)]
    calc exp (2 * ‖d⁻¹ • y‖) ≤ exp (2 + |Yn d y|) := exp_le_exp.mpr n2
      _ = exp 2 * exp |Yn d y| := exp_add _ _
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        unfold J3
        linarith [exp_pos |⟪u, y⟫|]
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_const_mul _ mJ.ennreal_ofReal, ENNReal.ofReal_mul (exp_pos _).le]
  exact mul_le_mul_right J _

end start

/-- **`cor:attained`.** Without refresh and from the start `x ~ N(0, I_D)` with a uniform direction, the variance of the average
of `n` records times the number `n B` of datum-gradients is close to `σ₁²`. -/
theorem attained (hγ : 0 < γn) {ε : ℝ} (hε : 0 < ε) : ∃ h1, 0 < h1 ∧ ∀ h σ, 0 < h → h ≤ h1 → 0 < σ →
    σ ^ 2 * h = 2 * γn → ∃ N₀ n₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ n : ℕ, n₀ ≤ n → ∀ e : EuclideanSpace ℝ (Fin N), ‖e‖ = 1 →
    ∀ B σ1 : ℝ, 0 < B → σ ^ 2 = σ1 ^ 2 / B →
      (∀ i, ∫ p, coord h σ √(N : ℝ) ((N : ℝ) / ((N : ℝ) - 1)) 0 e i p
        ∂(gstart (EuclideanSpace ℝ (Fin N))).prod (seqL (NL (EuclideanSpace ℝ (Fin N)))) = 0) ∧
      |Var[fun p => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, coord h σ √(N : ℝ) ((N : ℝ) / ((N : ℝ) - 1)) 0 e i p;
        (gstart (EuclideanSpace ℝ (Fin N))).prod (seqL (NL (EuclideanSpace ℝ (Fin N))))] * (n * B) - σ1 ^ 2| ≤
          ε * σ1 ^ 2 := by
  obtain ⟨h1, h10, H⟩ := run_cost hγ le_rfl (show 0 < exp 2 * (6 * exp 4) by positivity) hε
  refine ⟨h1, h10, fun h σ hh hle hσ hs => ?_⟩
  have S : Scaled γn 0 h σ 0 := ⟨hh, hσ, hs, le_rfl, .of_eq (by norm_num)⟩
  obtain ⟨D₀, δ, n₀, δ0, K⟩ := H h σ 0 S hle
  obtain ⟨N₀, hN⟩ := exists_nat_ge (max 16 (|D₀| ^ 2))
  simp only [max_le_iff] at hN
  refine ⟨N₀, n₀, fun N hN' n hn e he B σ1 hB hs' => ?_⟩
  have c : (N₀ : ℝ) ≤ N := by exact_mod_cast hN'
  have n16 : 16 ≤ N := by exact_mod_cast hN.1.trans c
  have fr : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  haveI : Nontrivial (EuclideanSpace ℝ (Fin N)) := Module.finrank_pos_iff.mp (by rw [fr]; omega)
  have P := NfxConc.par (E := EuclideanSpace ℝ (Fin N)) (T := 0) (ν := 0) hh hσ le_rfl (by rw [fr]; exact n16) le_rfl (by simp)
  rw [fr] at P
  have big : D₀ ≤ √(N : ℝ) := (le_abs_self _).trans (le_sqrt_of_sq_le (hN.2.trans c))
  have k := K _ _ _ _ P big (by simpa using δ0.le) _ (gstart_prob _) (gstart_inv _)
    (gstart_exp _ (by rw [fr]; exact n16)) e he n hn B σ1 hB hs'
  haveI := gstart_prob (EuclideanSpace ℝ (Fin N))
  refine ⟨fun i => IatStart.mean_run (gstart_inv _) e i, ?_⟩
  rwa [add_zero, div_self hγ.ne', one_mul] at k

end RTS.IatAttain
