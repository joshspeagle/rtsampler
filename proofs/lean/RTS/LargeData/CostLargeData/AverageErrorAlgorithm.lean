import RTS.LargeData.CostLargeData.AverageCostDefinitions

/-!
# The error of the average of the algorithm (paper: `cor:ld-cost`)

The algorithm and the reference chain use the same random numbers. `AvgErr` says that the error of the average of the algorithm is the error of the average of the reference chain up to the fraction `δ` of the standard deviation
that the cost predicts, for all numbers of steps up to `T N` and all directions at the same time, and that the mean square error of the average of the reference chain is the predicted one up to the factor `1 ± δ`.

* `AvgErr`: the statement.
* `AvgErr.tail`: a bound for the error of the average of the algorithm.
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

/-- Chebyshev's inequality for a random variable close to one with a known second moment. -/
theorem tail_of {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ} {s δ a : ℝ} (s0 : 0 < s) (da : δ < a) (hY : MemLp Y 2 P)
    (h1 : ∫ o, Y o ^ 2 ∂P ≤ (1 + δ) * s ^ 2) (h2 : P.real {o | δ * s ≤ |X o - Y o|} ≤ δ) : P.real {o | a * s ≤ |X o|} ≤ (1 + δ) / (a - δ) ^ 2 + δ := by
  have d0 : 0 < a - δ := by linarith
  have sub : {o | a * s ≤ |X o|} ⊆ {o | ((a - δ) * s) ^ 2 ≤ Y o ^ 2} ∪ {o | δ * s ≤ |X o - Y o|} := fun o ho => by
    by_contra no
    rw [Set.mem_union, not_or] at no
    obtain ⟨n1, n2⟩ := no
    have n1' : Y o ^ 2 < ((a - δ) * s) ^ 2 := not_le.mp n1
    have n2' : |X o - Y o| < δ * s := not_le.mp n2
    have n3 : |Y o| < (a - δ) * s := abs_lt_of_sq_lt_sq n1' (by positivity)
    have ho' : a * s ≤ |X o| := ho
    have t : |X o| ≤ |X o - Y o| + |Y o| := by simpa using abs_add_le (X o - Y o) (Y o)
    linarith
  have mk := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun o => Y o ^ 2) (.of_forall fun o => sq_nonneg _) hY.integrable_sq (((a - δ) * s) ^ 2)
  have p : P.real {o | ((a - δ) * s) ^ 2 ≤ Y o ^ 2} ≤ (1 + δ) / (a - δ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < s ^ 2)
    calc _ = ((a - δ) * s) ^ 2 * P.real {o | ((a - δ) * s) ^ 2 ≤ Y o ^ 2} := by ring
      _ ≤ _ := mk.trans h1
  calc _ ≤ _ := measureReal_mono sub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add p h2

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

/-- **A bound for the error of the average of the algorithm.** For `T₀ N ≤ K ≤ T N` the error along `w` is larger than `a` standard deviations with probability at most `(1 + δ) / (a - δ)² + δ`. -/
theorem AvgErr.tail {g : ι → E → E} {m : E} {H : E →L[ℝ] E} {q₀ : E} {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] {h γ : ℝ} {μ : Measure (E × E)} [IsProbabilityMeasure μ] {x : E} {V c : E → ℝ}
    {δ T₀ T : ℝ} (A : AvgErr g m H q₀ ν h γ μ x V c δ T₀ T) {K : ℕ} (K0 : 0 < K) (K1 : T₀ * Fintype.card ι ≤ K) (K2 : K ≤ T * Fintype.card ι) {w : E} (hw : w ≠ 0) {a : ℝ} (da : δ < a) :
    (paths μ ν).real {o | a * sd J (c w) (V w) K ≤ |⟪w, avg (alg g h γ) o K - x⟫|} ≤ (1 + δ) / (a - δ) ^ 2 + δ := by
  obtain ⟨p, q⟩ := A
  obtain ⟨s0, mem, -, up⟩ := q K w K1 hw
  refine tail_of _ s0 da mem up (le_trans (measureReal_mono ?_) p)
  intro o ho
  exact ⟨K, w, K0, K2, hw, ho⟩

end RTS.BigCost
