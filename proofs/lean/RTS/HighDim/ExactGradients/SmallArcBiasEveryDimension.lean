import RTS.HighDim.ExactGradients.HighDimBias
import RTS.Bias.EveryLength.BiasEveryLength

/-!
# The bias of the refreshed chain on `N(0, I_D)` at small arcs in every dimension `D ≥ 2` (paper: `res:largeD-bias`(ii))

`RadiusBias.fixed_dim` has this statement for `D ≥ 3`. The ergodicity at every trajectory length (`ClasMain.clean_every`) removes the restriction.
-/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.RevJDim

open Sampler RadialChain RadiusChain RadiusExact RadiusPolar RadiusHyp RadiusBias
open GaussianStart (L0)
open ShadowDensity (fld)
open ShadowThm (scr)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **`res:largeD-bias`(ii) for `D ≥ 2`.** For small arcs `S` the chain of `K` steps with per-coordinate step `h = S/(K √D)` has exactly one stationary law when `K` is large,
and as `K → ∞` its bias over `h²` is `-D/(6(D-1)) + D S²/(6(D-1)³(D+2))` up to `C S⁴`. -/
theorem fixed_dim [Nontrivial E] (hD : 2 ≤ Module.finrank ℝ E) : ∃ S₀ C : ℝ, 0 < S₀ ∧ 0 ≤ C ∧ ∀ S : ℝ, 0 < S → S ≤ S₀ →
    (∀ᶠ K : ℕ in atTop, ∃! μ : Measure E, IsProbabilityMeasure μ ∧ (ends (ray E (S / K) K)).Invariant μ) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ μ : Measure E, IsProbabilityMeasure μ → (ends (ray E (S / K) K)).Invariant μ →
      |((∫ x, ‖x‖ ^ 2 ∂μ) / Module.finrank ℝ E - 1) / (S / (K * √(Module.finrank ℝ E))) ^ 2 -
        (-(Module.finrank ℝ E / (6 * ((Module.finrank ℝ E : ℝ) - 1))) + Module.finrank ℝ E * S ^ 2 /
          (6 * ((Module.finrank ℝ E : ℝ) - 1) ^ 3 * ((Module.finrank ℝ E : ℝ) + 2)))| ≤ C * S ^ 4 + ε := by
  obtain ⟨D, eD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  have D3 : (2 : ℝ) ≤ D := by rw [eD]; exact_mod_cast hD
  obtain ⟨S₀, C, p0, H⟩ := CleanSeriesChain.chain_series (E := E) (by omega)
  obtain ⟨c4, hc4⟩ : ∃ c4, c4 = |(2 * D ^ 2 - 13 * D - 9) / (60 * (D - 1) ^ 5 * (D + 2) ^ 2)| := ⟨_, rfl⟩
  have c40 : 0 ≤ c4 := by rw [hc4]; exact abs_nonneg _
  refine ⟨min S₀ 1, D * (|C| + c4), lt_min p0 one_pos, by positivity, fun S hS hS2 => ?_⟩
  have S1 : S ≤ 1 := hS2.trans (min_le_right _ _)
  obtain ⟨C', ρ, M', K₀, ν, a, -, h1, ca, ⟨A, hA⟩, pe, a0, -, hb⟩ :=
    ClasMain.clean_every (L := (L0 : E → ℝ)) BiasGauss.tame_L0 hD (BiasGauss.scheme_DKD BiasGauss.tame_L0 hD) hS one_pos
  rw [BiasGauss.pos_L0] at a0
  simp only [BiasGauss.pos_L0] at hb
  have st : ∀ (K : ℕ) (μ : Measure E), (ends (ray E (S / K) K)).Invariant μ ↔ BiasGauss.Tk (L0 : E → ℝ) (DKD 1) S K ∘ₘ μ = μ :=
      fun K μ => by
    rw [kernel_eq (by omega)]; rfl
  refine ⟨?_, fun ε ε0 => ?_⟩
  · filter_upwards [eventually_ge_atTop K₀] with K hK
    have Er := h1 K hK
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
    have eμ : μ = ν K := (h1 K hK).uniq μ pμ ((st K μ).mp iμ)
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

end RTS.RevJDim
