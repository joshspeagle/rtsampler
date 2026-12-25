import RTS.Dynamics.LinearLangevin.LinearChainSmallSteps
import RTS.Dynamics.LinearLangevin.LangevinAutocorrelation

/-!
# The Langevin equation as the limit of linear chains (paper: `thm:limit`(ii))

Stationary linear chains whose step matrix is `1 + h G_h` with `G_h → drift γ`, and whose stationary covariance tends to `T I₂`,
converge in finite-dimensional distributions to the stationary solution of the kinetic Langevin equation.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open scoped NNReal

set_option linter.unusedSectionVars false

namespace RTS.LinChainFdd

open LinChain Langevin LinChainLimit

theorem floor_time {h : ℕ → ℝ} (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun j => (⌊t / h j⌋₊ : ℝ) * h j) atTop (𝓝 t) := by
  have l : Tendsto (fun j => t - h j) atTop (𝓝 t) := by simpa using h0.const_sub t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds (fun j => ?_) fun j => ?_
  · have h1 := Nat.lt_floor_add_one (t / h j)
    rw [div_lt_iff₀ (hpos j)] at h1
    simp only; linarith
  · have h1 := Nat.floor_le (div_nonneg ht (hpos j).le)
    rwa [le_div_iff₀ (hpos j)] at h1

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra Matrix.linfty_opNormOneClass in
theorem flow_limit {γ : ℝ} {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {h : ℕ → ℝ} (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0))
    (hA : Tendsto (fun j => (h j)⁻¹ • (A j - 1)) atTop (𝓝 (drift γ))) {n : ℕ → ℕ} {r : ℝ}
    (hn : Tendsto (fun j => (n j : ℝ) * h j) atTop (𝓝 r)) : Tendsto (fun j => A j ^ n j) atTop (𝓝 (flow γ r)) := by
  haveI : CompleteSpace (Matrix (Fin 2) (Fin 2) ℝ) := FiniteDimensional.complete ℝ _
  exact pow_limit hpos h0 hA hn

/-- The covariance between the times `s` and `t` converges. -/
theorem cov_limit {γ T : ℝ} {A S : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {h : ℕ → ℝ} (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0))
    (hA : Tendsto (fun j => (h j)⁻¹ • (A j - 1)) atTop (𝓝 (drift γ))) (hS : Tendsto S atTop (𝓝 (T • 1))) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (a b : Fin 2) : Tendsto (fun j => K (A j) (S j) ⌊s / h j⌋₊ ⌊t / h j⌋₊ a b) atTop (𝓝 (T * cov γ s t a b)) := by
  have hm : 0 ≤ min s t := le_min hs ht
  have dn : ∀ {r : ℝ}, 0 ≤ r → min s t ≤ r → Tendsto (fun j => ((⌊r / h j⌋₊ - min ⌊s / h j⌋₊ ⌊t / h j⌋₊ : ℕ) : ℝ) * h j) atTop (𝓝 (r - min s t)) :=
    fun {r} hr hle => by
      refine ((floor_time hpos h0 hr).sub (floor_time hpos h0 hm)).congr fun j => ?_
      have e : min ⌊s / h j⌋₊ ⌊t / h j⌋₊ = ⌊min s t / h j⌋₊ := by
        rw [← Nat.floor_mono.map_min, min_div_div_right (hpos j).le]
      rw [e, Nat.cast_sub (Nat.floor_mono (div_le_div_of_nonneg_right hle (hpos j).le)), sub_mul]
  have l1 := flow_limit hpos h0 hA (dn hs (min_le_left s t))
  have l2 := flow_limit hpos h0 hA (dn ht (min_le_right s t))
  have e : T * cov γ s t a b = ∑ q, (∑ p, flow γ (s - min s t) a p * (T • (1 : Matrix (Fin 2) (Fin 2) ℝ)) p q) * flow γ (t - min s t) b q := by
    simp [cov, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two]; ring
  rw [e]
  simp only [K, Matrix.mul_apply, Matrix.transpose_apply]
  exact tendsto_finsetSum _ fun q _ => (tendsto_finsetSum _ fun p _ => (entry l1 a p).mul (entry hS p q)).mul (entry l2 b q)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {B : ℝ≥0 → Ω' → ℝ} {m : ℕ} {w : ℕ × Fin m → Ω → ℝ}

/-- **Convergence of finite-dimensional distributions to the stationary Langevin solution.** The chain starts from its stationary
law `N(0, c cᵀ)` and is read at the steps `⌊τ / h⌋`. -/
theorem fdd_limit {γ σ T : ℝ} (hT : 0 ≤ T) (hσ : σ ^ 2 = 2 * γ * T) (hB : IsBrownianReal B P') {Z : (Fin 2 → ℝ) → Ω' → ℝ → Fin 2 → ℝ}
    (hZ : IsSolution γ σ B P' Z) (hw : Noise w P) {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {b : ℕ → Matrix (Fin 2) (Fin m) ℝ} {r : ℕ → ℕ}
    {c : ∀ j, Matrix (Fin 2) (Fin (r j)) ℝ} {h : ℕ → ℝ} (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0))
    (hA : Tendsto (fun j => (h j)⁻¹ • (A j - 1)) atTop (𝓝 (drift γ))) (st : ∀ j, A j * (c j * (c j)ᵀ) * (A j)ᵀ + b j * (b j)ᵀ = c j * (c j)ᵀ)
    (hS : Tendsto (fun j => c j * (c j)ᵀ) atTop (𝓝 (T • 1))) {ι : Type*} [Fintype ι] {τ : ι → ℝ} (hτ : ∀ k, 0 ≤ τ k) :
    TendstoInDistribution (fun j (p : (Fin 2 → ℝ) × Ω) => WithLp.toLp 2 fun q : ι × Fin 2 => run (A j) (b j) w p.1 p.2 ⌊τ q.1 / h j⌋₊ q.2) atTop
      (fun p : (Fin 2 → ℝ) × Ω' => WithLp.toLp 2 fun q : ι × Fin 2 => Z p.1 p.2 (τ q.1) q.2)
      (fun j => (LinearLaw.block ℝ (c j)).prod P) ((therm T).prod P') := by
  have m1 : ∀ j, AEMeasurable (fun p : (Fin 2 → ℝ) × Ω => (WithLp.toLp 2 fun q : ι × Fin 2 => run (A j) (b j) w p.1 p.2 ⌊τ q.1 / h j⌋₊ q.2 :
      EuclideanSpace ℝ (ι × Fin 2))) ((LinearLaw.block ℝ (c j)).prod P) := fun j => by
    refine (WithLp.measurable_toLp 2 _).comp_aemeasurable (aemeasurable_pi_iff.mpr fun q => ?_)
    exact (measurable_pi_apply q.2).comp_aemeasurable (measurable_run (A j) (b j) hw _ _)
  have m2 : AEMeasurable (fun p : (Fin 2 → ℝ) × Ω' => (WithLp.toLp 2 fun q : ι × Fin 2 => Z p.1 p.2 (τ q.1) q.2 :
      EuclideanSpace ℝ (ι × Fin 2))) ((therm T).prod P') := by
    refine (WithLp.measurable_toLp 2 _).comp_aemeasurable (aemeasurable_pi_iff.mpr fun q => ?_)
    exact (measurable_pi_apply q.2).comp_aemeasurable (aemeasurable_solution hB hZ _ (hτ q.1))
  refine TendstoInDistribution.of_tendsto_charFun m1 m2 fun u => ?_
  have e1 : ∀ x : ι × Fin 2 → ℝ, (inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (ι × Fin 2)) u : ℝ) = ∑ k, ∑ i, u (k, i) * x (k, i) := fun x => by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [RCLike.inner_apply, conj_trivial]
  have c1 : ∀ j, charFun (((LinearLaw.block ℝ (c j)).prod P).map fun p : (Fin 2 → ℝ) × Ω => (WithLp.toLp 2 fun q : ι × Fin 2 =>
      run (A j) (b j) w p.1 p.2 ⌊τ q.1 / h j⌋₊ q.2 : EuclideanSpace ℝ (ι × Fin 2))) u =
      Complex.exp ((-(∑ k, ∑ q, ∑ i, ∑ i', u (k, i) * u (q, i') * K (A j) (c j * (c j)ᵀ) ⌊τ k / h j⌋₊ ⌊τ q / h j⌋₊ i i') / 2 : ℝ)) := fun j => by
    rw [charFun_apply, integral_map (m1 j) (by fun_prop)]
    simp only [e1]
    exact stationary_fdd (A j) (b j) hw (c j) (st j) (fun k => ⌊τ k / h j⌋₊) fun k i => u (k, i)
  have c2 : charFun (((therm T).prod P').map fun p : (Fin 2 → ℝ) × Ω' => (WithLp.toLp 2 fun q : ι × Fin 2 => Z p.1 p.2 (τ q.1) q.2 :
      EuclideanSpace ℝ (ι × Fin 2))) u =
      Complex.exp ((-(∑ k, ∑ q, ∑ i, ∑ i', u (k, i) * u (q, i') * (T * cov γ (τ k) (τ q) i i')) / 2 : ℝ)) := by
    rw [charFun_apply, integral_map m2 (by fun_prop)]
    simp only [e1]
    rw [Langevin.stationary_fdd hT hσ hB hZ hτ fun k i => u (k, i)]
    congr 3
    simp only [mul_sum]
    rw [neg_inj]
    exact sum_congr rfl fun k _ => sum_congr rfl fun q _ => sum_congr rfl fun i _ => sum_congr rfl fun i' _ => by ring
  simp only [c1]
  rw [c2]
  refine (Complex.continuous_exp.tendsto _).comp ((Complex.continuous_ofReal.tendsto _).comp ?_)
  refine (Tendsto.neg ?_).div_const 2
  exact tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun q _ => tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun i' _ =>
    (cov_limit hpos h0 hA hS (hτ k) (hτ q) i i').const_mul _

end RTS.LinChainFdd
