import RTS.LargeData.CostLargeData.AverageCostDefinitions

/-!
# The error of the average of the algorithm (paper: `cor:ld-cost`)

The algorithm and the reference chain use the same random numbers. `AvgErr` says that the error of the average of the algorithm is the error of the average of the reference chain up to the fraction `δ` of the standard deviation
that the cost predicts, for all numbers of steps up to `T N` and all directions at the same time, and that the mean square error of the average of the reference chain is the predicted one up to the factor `1 ± δ`.

* `AvgErr`: the statement.
* `norm_le_sd`, `far_lt`: a distance of the order `N ^ (-1/2)` is a small part of the predicted standard deviation.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigCost

open BigDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `C c` is at least `N`, a vector is bounded by the predicted standard deviation along it, for at most `T N` steps. -/
theorem norm_le_sd {J : Type*} [Fintype J] (J0 : 0 < Fintype.card J) {N C T κ c v : ℝ} {K : ℕ} {w : E} (N0 : 0 < N) (C0 : 0 < C) (κ0 : 0 < κ) (v0 : 0 ≤ v) (c0 : 0 ≤ c) (hc : N ≤ C * c)
    (hw : ‖w‖ ^ 2 ≤ κ * N * v) (K0 : 0 < K) (KT : K ≤ T * N) : ‖w‖ ^ 2 ≤ 2 * Fintype.card J * C * T * κ * N * sd J c v K ^ 2 := by
  have K1 : (0 : ℝ) < K := by exact_mod_cast K0
  have J1 : (0 : ℝ) < Fintype.card J := by exact_mod_cast J0
  rw [sd_sq c0 v0]
  refine hw.trans ?_
  have e : 2 * Fintype.card J * C * T * κ * N * (c * v / (2 * Fintype.card J * K)) = κ * v * (C * c) * (T * N / K) := by field_simp
  rw [e]
  have a : 1 ≤ T * N / K := (one_le_div K1).mpr KT
  calc κ * N * v = κ * v * N * 1 := by ring
    _ ≤ κ * v * (C * c) * (T * N / K) := by gcongr

/-- A distance of the order `N ^ (-1/2)` is a small part of the predicted standard deviation. -/
theorem far_lt {N P δ ε s : ℝ} {w d : E} (N0 : 0 < N) (P0 : 0 < P) (s0 : 0 < s) (δ0 : 0 < δ) (hε : ε ≤ δ / √P) (hw : ‖w‖ ^ 2 ≤ P * N * s ^ 2) (hd : √N * ‖d‖ < ε) : |⟪w, d⟫| < δ * s := by
  refine abs_lt_of_sq_lt_sq ?_ (by positivity)
  have a : 0 ≤ √N * ‖d‖ := by positivity
  have b : (√N * ‖d‖) ^ 2 < (δ / √P) ^ 2 := pow_lt_pow_left₀ (hd.trans_le hε) a (by norm_num)
  rw [mul_pow, sq_sqrt N0.le, div_pow, sq_sqrt P0.le, lt_div_iff₀ P0] at b
  calc ⟪w, d⟫ ^ 2 ≤ (‖w‖ * ‖d‖) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ = ‖w‖ ^ 2 * ‖d‖ ^ 2 := by ring
    _ ≤ P * N * s ^ 2 * ‖d‖ ^ 2 := by gcongr
    _ = N * ‖d‖ ^ 2 * P * s ^ 2 := by ring
    _ < δ ^ 2 * s ^ 2 := by gcongr
    _ = _ := by ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {J : Type*} [Fintype J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]

/-- **The error of the average of the algorithm**, relative to the point `x` and to the variances `V w` along the directions `w`. `c w` is the cost of one effective sample along `w`, and `sd` is the standard deviation that it predicts.
First part: except with probability `δ`, for all `K ≤ T N` and all directions the error of the average of the algorithm is the error of the average of the reference chain up to `δ` standard deviations.
Second part: for `K ≥ T₀ N` the mean square error of the average of the reference chain is the predicted one up to the factor `1 ± δ`. -/
def AvgErr (g : ι → E → E) (m : E) (H : E →L[ℝ] E) (q₀ : E) (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν] (h γ : ℝ) (μ : Measure (E × E)) (x : E) (V c : E → ℝ) (δ T₀ T : ℝ) : Prop :=
  (paths μ ν).real {o | ∃ (K : ℕ) (w : E), 0 < K ∧ K ≤ T * Fintype.card ι ∧ w ≠ 0 ∧
    δ * sd J (c w) (V w) K ≤ |⟪w, avg (alg g h γ) o K - x⟫ - ⟪w, avg (ref g H m q₀ h γ) o K - m⟫|} ≤ δ ∧
  ∀ (K : ℕ) (w : E), T₀ * Fintype.card ι ≤ K → w ≠ 0 → 0 < sd J (c w) (V w) K ∧ MemLp (fun o => ⟪w, avg (ref (J := J) g H m q₀ h γ) o K - m⟫) 2 (paths μ ν) ∧
    (1 - δ) * sd J (c w) (V w) K ^ 2 ≤ ∫ o, ⟪w, avg (ref (J := J) g H m q₀ h γ) o K - m⟫ ^ 2 ∂paths μ ν ∧
      ∫ o, ⟪w, avg (ref (J := J) g H m q₀ h γ) o K - m⟫ ^ 2 ∂paths μ ν ≤ (1 + δ) * sd J (c w) (V w) K ^ 2

end RTS.BigCost
