import RTS.HighDim.ExactGradients.CleanStationaryLaws
import RTS.Bias.RadialTargets.CleanBiasGaussian
import RTS.Bias.SmallArcs.SmallArcChain
import RTS.Concentration.LimitMap.CleanFixedOrbit

/-!
# The bias of the refreshed chain at large `D` (paper: `res:largeD-bias`)

Let `b = E|x|²/D - 1` under a stationary law of the refreshed DKD chain with exact gradients on `N(0, I_D)`, and let `h` be the
per-coordinate step.

* `large_dim`: `b / h² = -D/(6(D-1)) + h²/180` up to an error of at most `C (h⁴ + 1/(h² √D))`, for `D ≥ D₀`, `h ≤ h₀` and
  `ϑ₀ ≤ K h ≤ ϑ₁ < π/√2`.
* `limit`: at a fixed step the limit of `b / h²` for `D → ∞` is `(R_c - 1)/h² = -1/6 + h²/180 + O(h⁴)`.
* `fixed_dim`: at fixed `D ≥ 3` and fixed small arc `S = √D K h` of a trajectory, `b / h²` tends to
  `-D/(6(D-1)) + D S²/(6(D-1)³(D+2)) + O(S⁴)` as `h → 0`.
-/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusBias

open Sampler RadialChain RadiusChain RadiusExact RadiusPolar RadiusHyp

/-- The formula of `res:largeD-bias`. -/
noncomputable def law (D h : ℝ) : ℝ := -(D / (6 * (D - 1))) + h ^ 2 / 180

theorem delta_le {h δ : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 4) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) : δ ≤ 1 := by
  by_contra hc
  push Not at hc
  have m := LimitOrbit.mono (show (1 : ℝ) ∈ Ici (0 : ℝ) by norm_num) (show δ ∈ Ici (0 : ℝ) from d0.le) hc
  simp only at m
  rw [hd] at m
  have t2 : (1:ℝ) / 8 ≤ tanh (1 / 2) := by
    rw [tanh_eq_sinh_div_cosh, le_div_iff₀ (cosh_pos _)]
    have s1 : (1 / 2 : ℝ) ≤ sinh (1 / 2) := self_le_sinh_iff.mpr (by norm_num)
    have e1 := cosh_eq (1 / 2 : ℝ)
    have e2 : exp (1 / 2 : ℝ) ≤ 3 := (exp_le_exp.mpr (by norm_num)).trans (exp_one_lt_d9.le.trans (by norm_num))
    have e3 : exp (-(1 / 2) : ℝ) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
    linarith
  nlinarith

/-- The radius `R_c` in the form of `res:largeD-bias`. -/
theorem radius_law : ∃ C : ℝ, 0 ≤ C ∧ ∀ h δ : ℝ, 0 < h → h ≤ 1 / 4 → 0 < δ → 2 * δ * tanh (δ / 2) = h ^ 2 →
    |(δ / sinh δ - 1) / h ^ 2 - (-(1 / 6) + h ^ 2 / 180)| ≤ C * h ^ 4 := by
  obtain ⟨C, hC⟩ := LimitOrbit.radius_series
  refine ⟨1 + |C|, by positivity, fun h δ h0 h1 d0 hd => ?_⟩
  have := hC h δ h0 d0 (delta_le h0 h1 d0 hd) hd
  have h2 : 0 < h ^ 2 := by positivity
  have e : (δ / sinh δ - 1) / h ^ 2 - (-(1 / 6) + h ^ 2 / 180) =
      (δ / sinh δ - (1 - h ^ 2 / 6 + h ^ 4 / 180 + h ^ 6 / 3780) + h ^ 6 / 3780) / h ^ 2 := by field_simp; ring
  rw [e, abs_div, abs_of_pos h2, div_le_iff₀ h2]
  have a1 : |h ^ 6 / 3780| ≤ h ^ 6 := by rw [abs_of_pos (by positivity)]; have : 0 < h ^ 6 := by positivity
                                         linarith
  have a2 : C * h ^ 8 ≤ |C| * h ^ 6 := by
    have b1 : h ^ 8 ≤ h ^ 6 := pow_le_pow_of_le_one h0.le (by linarith) (by norm_num)
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans (mul_le_mul_of_nonneg_left b1 (abs_nonneg _))
  calc _ ≤ C * h ^ 8 + h ^ 6 := (abs_add_le _ _).trans (add_le_add this a1)
    _ ≤ (1 + |C|) * h ^ 4 * h ^ 2 := by nlinarith

/-- The mean of the squared radius, with the rate `D^{-1/2}`. -/
theorem mean_rate {ϑ₀ ϑ₁ : ℝ} (hϑ : 0 < ϑ₀) (h01 : ϑ₀ ≤ ϑ₁) (hϑ₁ : ϑ₁ * √2 < π) :
    ∃ h₀, 0 < h₀ ∧ h₀ ≤ 1 / 8 ∧ ∃ C, 0 ≤ C ∧ ∃ D₀ : ℕ, 480 ≤ D₀ ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E], D₀ ≤ Module.finrank ℝ E → ∀ (h : ℝ) (K : ℕ), 0 < h → h ≤ h₀ →
      ϑ₀ ≤ K * h → K * h ≤ ϑ₁ → ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      (ends (ray E (√(Module.finrank ℝ E) * h) K)).Invariant μ → ∀ δ, 0 < δ → 2 * δ * tanh (δ / 2) = h ^ 2 →
      Integrable (fun x => ‖x‖ ^ 2) μ ∧
        |(∫ x, ‖x‖ ^ 2 ∂μ) / Module.finrank ℝ E - δ / sinh δ| ≤ C * (1 / √(Module.finrank ℝ E)) := by
  obtain ⟨h₀, h00, h18, H⟩ := concentration hϑ h01 hϑ₁
  obtain ⟨C, C0, D₀, h480, hC⟩ := H 1
  refine ⟨h₀, h00, h18, C, C0, D₀, h480, fun E _ _ _ _ _ hE h K h0 hh k0 k1 μ _ inv δ d0 hd => ?_⟩
  have main := hC E hE h K h0 hh k0 k1 μ inv δ d0 hd
  obtain ⟨D, eD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  rw [← eD] at main ⊢
  have D0 : 0 < D := by
    have : (480 : ℝ) ≤ D := by rw [eD]; exact_mod_cast h480.trans hE
    linarith
  simp only [pow_one] at main
  have mX : Measurable fun x : E => ‖x‖ ^ 2 / D - δ / sinh δ := by fun_prop
  have I : Integrable (fun x : E => ‖x‖ ^ 2 / D - δ / sinh δ) μ := by
    refine ⟨mX.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs]
    exact main.trans_lt ENNReal.ofReal_lt_top
  have I2 : Integrable (fun x : E => ‖x‖ ^ 2) μ := by
    have := (I.add (integrable_const (δ / sinh δ))).mul_const D
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, sub_add_cancel]
    exact div_mul_cancel₀ _ D0.ne'
  refine ⟨I2, ?_⟩
  have e3 : (∫ x, ‖x‖ ^ 2 ∂μ) / D - δ / sinh δ = ∫ x, (‖x‖ ^ 2 / D - δ / sinh δ) ∂μ := by
    rw [integral_sub (I2.div_const D) (integrable_const _), integral_div]; simp
  rw [e3]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal I.abs
      (ae_of_all _ fun x => abs_nonneg _)]
  exact main

/-- **`res:largeD-bias`, large dimension.** Every stationary law has the bias of the formula up to `C (h⁴ + 1/(h² √D))`. -/
theorem large_dim {ϑ₀ ϑ₁ : ℝ} (hϑ : 0 < ϑ₀) (h01 : ϑ₀ ≤ ϑ₁) (hϑ₁ : ϑ₁ * √2 < π) :
    ∃ h₀, 0 < h₀ ∧ ∃ C, 0 ≤ C ∧ ∃ D₀ : ℕ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E], D₀ ≤ Module.finrank ℝ E → ∀ (h : ℝ) (K : ℕ), 0 < h → h ≤ h₀ →
      ϑ₀ ≤ K * h → K * h ≤ ϑ₁ → ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      (ends (ray E (√(Module.finrank ℝ E) * h) K)).Invariant μ → Integrable (fun x => ‖x‖ ^ 2) μ ∧
        |((∫ x, ‖x‖ ^ 2 ∂μ) / Module.finrank ℝ E - 1) / h ^ 2 - law (Module.finrank ℝ E) h| ≤
          C * (h ^ 4 + 1 / (h ^ 2 * √(Module.finrank ℝ E))) := by
  obtain ⟨h₀, h00, h18, C₁, C10, D₀, h480, H⟩ := mean_rate hϑ h01 hϑ₁
  obtain ⟨C₂, C20, R⟩ := radius_law
  refine ⟨h₀, h00, C₁ + C₂ + 1, by positivity, D₀, fun E _ _ _ _ _ hE h K h0 hh k0 k1 μ _ inv => ?_⟩
  obtain ⟨δ, ⟨d0, hd⟩, -⟩ := LimitOrbit.exists_unique_rapidity h0
  obtain ⟨I2, a1⟩ := H E hE h K h0 hh k0 k1 μ inv δ d0 hd
  have a2 := R h δ h0 (by linarith) d0 hd
  refine ⟨I2, ?_⟩
  obtain ⟨D, eD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  rw [← eD] at a1 ⊢
  have D480 : (480 : ℝ) ≤ D := by rw [eD]; exact_mod_cast h480.trans hE
  obtain ⟨m, hm⟩ : ∃ m, m = (∫ x, ‖x‖ ^ 2 ∂μ) / D := ⟨_, rfl⟩
  rw [← hm] at a1 ⊢
  have h2 : 0 < h ^ 2 := by positivity
  have q0 : 0 < √D := sqrt_pos.mpr (by linarith)
  have b1 : |(m - δ / sinh δ) / h ^ 2| ≤ C₁ * (1 / (h ^ 2 * √D)) := by
    rw [abs_div, abs_of_pos h2, div_le_iff₀ h2]
    refine a1.trans (le_of_eq ?_)
    field_simp
  have b2 : |1 / (6 * (D - 1))| ≤ 1 / (h ^ 2 * √D) := by
    rw [abs_of_pos (by have : 0 < D - 1 := by linarith
                       positivity)]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have s1 : √D ≤ D := by rw [sqrt_le_left (by linarith)]; nlinarith
    have s2 : h ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have e : (m - 1) / h ^ 2 - law D h = (m - δ / sinh δ) / h ^ 2 + ((δ / sinh δ - 1) / h ^ 2 - (-(1 / 6) + h ^ 2 / 180)) +
      1 / (6 * (D - 1)) := by
    have : D - 1 ≠ 0 := by linarith
    rw [law]; field_simp; ring
  rw [e]
  have p1 : 0 ≤ h ^ 4 := by positivity
  have p2 : 0 ≤ 1 / (h ^ 2 * √D) := by positivity
  calc _ ≤ C₁ * (1 / (h ^ 2 * √D)) + C₂ * h ^ 4 + 1 / (h ^ 2 * √D) :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b1 a2)) b2)
    _ ≤ _ := by nlinarith [mul_nonneg C10 p1, mul_nonneg C20 p2]

/-- **`res:largeD-bias`, limit `D → ∞` at a fixed step.** The limit of `b / h²` is `(R_c - 1)/h² = -1/6 + h²/180 + O(h⁴)`. -/
theorem limit {ϑ₀ ϑ₁ : ℝ} (hϑ : 0 < ϑ₀) (h01 : ϑ₀ ≤ ϑ₁) (hϑ₁ : ϑ₁ * √2 < π) :
    ∃ h₀, 0 < h₀ ∧ ∃ C, 0 ≤ C ∧ ∀ (h : ℝ) (K : ℕ), 0 < h → h ≤ h₀ → ϑ₀ ≤ K * h → K * h ≤ ϑ₁ → ∃ b,
        |b - (-(1 / 6) + h ^ 2 / 180)| ≤ C * h ^ 4 ∧
      ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
        [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)],
        Tendsto (fun i => Module.finrank ℝ (E i)) atTop atTop →
        (∀ i, (ends (ray (E i) (√(Module.finrank ℝ (E i)) * h) K)).Invariant (μ i)) →
        Tendsto (fun i => ((∫ x, ‖x‖ ^ 2 ∂μ i) / Module.finrank ℝ (E i) - 1) / h ^ 2) atTop (𝓝 b) := by
  obtain ⟨h₀, h00, h18, C₁, C10, D₀, h480, H⟩ := mean_rate hϑ h01 hϑ₁
  obtain ⟨C₂, C20, R⟩ := radius_law
  refine ⟨h₀, h00, C₂, C20, fun h K h0 hh k0 k1 => ?_⟩
  obtain ⟨δ, ⟨d0, hd⟩, -⟩ := LimitOrbit.exists_unique_rapidity h0
  refine ⟨(δ / sinh δ - 1) / h ^ 2, R h δ h0 (by linarith) d0 hd, fun E _ _ _ _ _ μ _ dim inv => ?_⟩
  refine Tendsto.div_const (Tendsto.sub_const ?_ _) _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun i => C₁ * (1 / √(Module.finrank ℝ (E i)))) atTop (𝓝 0) := by
    have t1 : Tendsto (fun i => √(Module.finrank ℝ (E i) : ℝ)) atTop atTop :=
      tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp dim)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop t1 |>.const_mul C₁
  refine squeeze_zero' (.of_forall fun i => norm_nonneg _) ?_ lim
  filter_upwards [dim.eventually_ge_atTop D₀] with i hi
  exact (H (E i) hi h K h0 hh k0 k1 (μ i) (inv i) δ d0 hd).2

section fixed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open GaussianStart (L0)
open ShadowDensity (fld)
open ShadowThm (scr)

/-- The chain of `RadiusChain` is the clean chain of `BiasGauss`. -/
theorem kernel_eq (hD : 2 ≤ Module.finrank ℝ E) (S : ℝ) (K : ℕ) : ends (ray E (S / K) K) =
    BiasGauss.Tk (L0 : E → ℝ) (DKD 1) S K := by
  have e : ∀ z : Phase E, ray E (S / K) K z = BiasTame.wend (L0 : E → ℝ) (DKD 1) S K z := fun z => by
    rw [ray, (FlowSteps.run_moves _ K z).1, BiasTame.wend, ← FlowSteps.DKD_scale, CleanSeries.fld_eq hD]; rfl
  rw [ends, BiasGauss.Tk, BiasKernel.ker]
  congr 1
  funext z
  rw [e z]; rfl

/-- **`res:largeD-bias`, fixed dimension.** For small arcs `S` the chain of `K` steps with per-coordinate step `h = S/(K √D)` has
exactly one stationary law when `K` is large, and as `K → ∞` its bias over `h²` is `-D/(6(D-1)) + D S²/(6(D-1)³(D+2))` up to
`C S⁴`. -/
theorem fixed_dim [Nontrivial E] (hD : 3 ≤ Module.finrank ℝ E) : ∃ S₀ C : ℝ, 0 < S₀ ∧ 0 ≤ C ∧ ∀ S : ℝ, 0 < S → S ≤ S₀ →
    (∀ᶠ K : ℕ in atTop, ∃! μ : Measure E, IsProbabilityMeasure μ ∧ (ends (ray E (S / K) K)).Invariant μ) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ μ : Measure E, IsProbabilityMeasure μ → (ends (ray E (S / K) K)).Invariant μ →
      |((∫ x, ‖x‖ ^ 2 ∂μ) / Module.finrank ℝ E - 1) / (S / (K * √(Module.finrank ℝ E))) ^ 2 -
        (-(Module.finrank ℝ E / (6 * ((Module.finrank ℝ E : ℝ) - 1))) + Module.finrank ℝ E * S ^ 2 /
          (6 * ((Module.finrank ℝ E : ℝ) - 1) ^ 3 * ((Module.finrank ℝ E : ℝ) + 2)))| ≤ C * S ^ 4 + ε := by
  obtain ⟨D, eD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  have D3 : (3 : ℝ) ≤ D := by rw [eD]; exact_mod_cast hD
  obtain ⟨S₀, C, p0, H⟩ := CleanSeriesChain.chain_series (E := E) (by omega)
  obtain ⟨c4, hc4⟩ : ∃ c4, c4 = |(2 * D ^ 2 - 13 * D - 9) / (60 * (D - 1) ^ 5 * (D + 2) ^ 2)| := ⟨_, rfl⟩
  have c40 : 0 ≤ c4 := by rw [hc4]; exact abs_nonneg _
  refine ⟨min S₀ 1, D * (|C| + c4), lt_min p0 one_pos, by positivity, fun S hS hS2 => ?_⟩
  have S1 : S ≤ 1 := hS2.trans (min_le_right _ _)
  obtain ⟨C', ρ, M', K₀, ν, a, h1, h2, ca, ⟨A, hA⟩, pe, a0, -, hb⟩ :=
    BiasGauss.gauss_clean (E := E) hD (l := DKD 1) (Or.inl rfl) hS one_pos
  have st : ∀ (K : ℕ) (μ : Measure E), (ends (ray E (S / K) K)).Invariant μ ↔ BiasGauss.Tk (L0 : E → ℝ) (DKD 1) S K ∘ₘ μ = μ :=
      fun K μ => by
    rw [kernel_eq (by omega)]; rfl
  refine ⟨?_, fun ε ε0 => ?_⟩
  · filter_upwards [eventually_ge_atTop K₀] with K hK
    have Er := (h1 K hK).1
    exact ⟨ν K, ⟨Er.prob, (st K _).mpr Er.stat⟩, fun μ ⟨p, i⟩ => Er.uniq μ p ((st K μ).mp i)⟩
  · have key := H S hS (hS2.trans (min_le_left _ _)) (-(1 / 24)) (1 / 12) a ca.measurable ⟨A, 1, fun x => hA x⟩ a0 (fun x => by
        have e := pe x
        rw [BiasPot.int_Pk BiasGauss.tame_L0 S ca.measurable x, BiasSource.src, BiasSource.ph, ShadowWord.const_DKD.1,
            ShadowWord.const_DKD.2] at e
        exact e) ν (fun K => (S / K) ^ 2) 1 one_pos (by
          filter_upwards [eventually_gt_atTop 0] with K hK
          have : (0 : ℝ) < K := by exact_mod_cast hK
          positivity) (fun ε ε0 => hb ε ε0) (ε / D) (by positivity)
    filter_upwards [key, eventually_ge_atTop K₀, eventually_gt_atTop 0] with K k1 hK hK0 μ pμ iμ
    have eμ : μ = ν K := (h1 K hK).1.uniq μ pμ ((st K μ).mp iμ)
    rw [← eD] at k1 ⊢
    rw [← eμ, CleanSeries.series] at k1
    have K0 : (0 : ℝ) < K := by exact_mod_cast hK0
    obtain ⟨m, hm⟩ : ∃ m, m = (∫ x, ‖x‖ ^ 2 ∂μ) / D := ⟨_, rfl⟩
    rw [← hm] at k1 ⊢
    obtain ⟨y, hy⟩ : ∃ y, y = (m - 1) / (S / K) ^ 2 := ⟨_, rfl⟩
    rw [← hy] at k1
    have D1 : D - 1 ≠ 0 := by linarith
    have D2 : D + 2 ≠ 0 := by linarith
    have e1 : (m - 1) / (S / (K * √D)) ^ 2 = D * y := by
      rw [hy, div_pow, mul_pow, sq_sqrt (by linarith)]; field_simp
    have e2 : D * y - (-(D / (6 * (D - 1))) + D * S ^ 2 / (6 * (D - 1) ^ 3 * (D + 2))) =
        D * ((y - 12 * (1 / 12) * (-(1 / (6 * (D - 1))) + S ^ 2 / (6 * (D - 1) ^ 3 * (D + 2)) +
          (2 * D ^ 2 - 13 * D - 9) * S ^ 4 / (60 * (D - 1) ^ 5 * (D + 2) ^ 2))) +
            (2 * D ^ 2 - 13 * D - 9) / (60 * (D - 1) ^ 5 * (D + 2) ^ 2) * S ^ 4) := by
      field_simp; ring
    rw [e1, e2, abs_mul, abs_of_pos (by linarith : 0 < D)]
    have s6 : S ^ 6 ≤ S ^ 4 := pow_le_pow_of_le_one hS.le S1 (by norm_num)
    have k2 : |12 * (1 / 12 : ℝ)| * (C * S ^ 6) + ε / D ≤ |C| * S ^ 4 + ε / D := by
      norm_num
      calc C * S ^ 6 ≤ |C| * S ^ 6 := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| * S ^ 4 := mul_le_mul_of_nonneg_left s6 (abs_nonneg _)
    have k3 : |(2 * D ^ 2 - 13 * D - 9) / (60 * (D - 1) ^ 5 * (D + 2) ^ 2) * S ^ 4| = c4 * S ^ 4 := by
      rw [abs_mul, ← hc4, abs_of_pos (by positivity : (0 : ℝ) < S ^ 4)]
    calc _ ≤ D * ((|C| * S ^ 4 + ε / D) + c4 * S ^ 4) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (k1.trans k2) k3.le)) (by linarith)
      _ = D * (|C| + c4) * S ^ 4 + ε := by field_simp; ring

end fixed

end RTS.RadiusBias
