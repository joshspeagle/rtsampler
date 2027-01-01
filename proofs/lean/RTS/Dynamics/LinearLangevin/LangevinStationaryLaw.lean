import RTS.Dynamics.LinearLangevin.LangevinSolutionLaw
import RTS.Dynamics.GaussianEnergy.EnergyErrorLaw

/-!
# The stationary law of the kinetic Langevin equation (paper: `prop:temperatures`, `thm:limit`(iii), `prop:ceiling`)

For positive friction `N(0, T I₂)` with `c² = 2 γ T` is the only stationary law (`stationary`, `temperatures`).
The solution with the start `N(0, T I₂)` and `c² = 2 γ T` is the centered Gaussian process with covariance `T cov γ s t`. The
stationary autocorrelation of `x` is `C(t) = E(t)₁₁`, that of `x²` is `C(t)²`, and the autocorrelation times are `2 γ` and `(1 + γ²) / γ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal

set_option linter.unusedSectionVars false

namespace RTS.Langevin

/-! ### Decay of the flow -/

theorem drift_spectrum {γ : ℝ} (hγ : 0 < γ) : ∀ z ∈ spectrum ℂ ((drift γ)ᵀ.map ((↑) : ℝ → ℂ)), z.re < 0 := by
  intro z hz
  rw [LinearLaw.spectrum_two, Matrix.trace_transpose, Matrix.det_transpose, drift, Matrix.trace_fin_two_of, Matrix.det_fin_two_of] at hz
  have h1 := congrArg Complex.re hz
  have h2 := congrArg Complex.im hz
  simp [sq] at h1 h2
  by_contra hr
  push Not at hr
  have h3 : z.im * (2 * z.re + γ) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h | h
  · rw [h] at h1; nlinarith
  · linarith

/-- With positive friction the flow decays exponentially. -/
theorem flow_decay {γ : ℝ} (hγ : 0 < γ) : ∃ ε > 0, ∃ K ≥ 0, ∀ t, 0 ≤ t → ∀ i j, |flow γ t i j| ≤ K * Real.exp (-(ε * t)) := by
  obtain ⟨ε, hε, K, hK, H⟩ := StableFlow.ode_decay (drift γ)ᵀ (drift_spectrum hγ)
  refine ⟨ε, hε, K, hK, fun t ht i j => ?_⟩
  have h := H (fun t j => flow γ t i j) (fun t => hasDerivAt_pi.mpr fun j => (hasDerivAt_right γ t i j).congr_deriv (by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm])) t ht
  have h0 : ‖fun j => flow γ 0 i j‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j; rw [flow_zero, Matrix.one_apply]; split_ifs <;> simp
  calc |flow γ t i j| ≤ ‖fun j => flow γ t i j‖ := norm_le_pi_norm (fun j => flow γ t i j) j
    _ ≤ _ := h
    _ ≤ K * Real.exp (-(ε * t)) * 1 := mul_le_mul_of_nonneg_left h0 (by positivity)
    _ = _ := mul_one _

theorem flow_tendsto {γ : ℝ} (hγ : 0 < γ) (i j : Fin 2) : Tendsto (fun t => flow γ t i j) atTop (𝓝 0) := by
  obtain ⟨ε, hε, K, hK, H⟩ := flow_decay hγ
  refine squeeze_zero_norm' ?_ (a := fun t => K * Real.exp (-(ε * t))) ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht using H t ht i j
  · have : Tendsto (fun t => -(ε * t)) atTop atBot := tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hε)
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul K

theorem act_tendsto {γ : ℝ} (hγ : 0 < γ) {t : ℝ} (ht : 0 < t) (z : Fin 2 → ℝ) :
    Tendsto (fun k => (LinearLaw.act (E := ℝ) (flow γ t) ^ k) z) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  simp only [LinearLaw.act_pow, LinearLaw.act_apply, Pi.zero_apply, flow_pow]
  have h : ∀ j, Tendsto (fun k : ℕ => flow γ (k * t) i j) atTop (𝓝 0) := fun j =>
    (flow_tendsto hγ i j).comp (tendsto_natCast_atTop_atTop.atTop_mul_const ht)
  have := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) => (h j).smul_const (z j)
  simpa using this

/-! ### The stationary law -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

/-- The law `N(0, T I₂)` of `(x, v)`. -/
noncomputable def therm (T : ℝ) : Measure (Fin 2 → ℝ) := LinearLaw.block ℝ (√T • (1 : Matrix (Fin 2) (Fin 2) ℝ))

instance (T : ℝ) : IsProbabilityMeasure (therm T) := by unfold therm; infer_instance

theorem therm_cov {T : ℝ} (hT : 0 ≤ T) : (√T • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (√T • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ = T • 1 := by
  rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Real.mul_self_sqrt hT]

/-- **The stationary law of the equation is `N(0, T I₂)`, and there is no other.** `μ` is the law of the start, and the
left side says that it is also the law at time `t`. -/
theorem stationary {γ c T : ℝ} (hγ : 0 < γ) (hT : 0 ≤ T) (hc : c ^ 2 = 2 * γ * T) (hB : IsBrownianReal B P)
    {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (hZ : IsSolution γ c B P Z) {t : ℝ} (ht : 0 < t) (μ : Measure (Fin 2 → ℝ))
    [IsProbabilityMeasure μ] : (μ.prod P).map (fun p => Z p.1 p.2 t) = μ ↔ μ = therm T := by
  obtain ⟨m, s, hs⟩ := exists_root hγ.le hT ht.le (T := T)
  have key : flow γ t * ((√T • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (√T • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ) * (flow γ t)ᵀ + s * sᵀ =
      (√T • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (√T • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ := by
    rw [therm_cov hT, hs, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_sub, add_sub_cancel]
  constructor
  · intro h
    rw [transition hc hB hZ ht.le hs μ] at h
    exact LinearLaw.unique _ _ _ (act_tendsto hγ ht) h (LinearLaw.step_block key)
  · rintro rfl
    rw [transition hc hB hZ ht.le hs]
    exact LinearLaw.step_block key

/-- `prop:temperatures`(i), (ii): friction `γₙ + γᵣ` and noise `2 (C γₙ + γᵣ)` give the temperature
`1 + (C - 1) γₙ / (γₙ + γᵣ)`, and `C` without refresh. -/
theorem temperatures {γn γr C : ℝ} (hn : 0 < γn) (hr : 0 ≤ γr) (hC : 0 ≤ C) (hB : IsBrownianReal B P)
    {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (hZ : IsSolution (γn + γr) (√(2 * (C * γn + γr))) B P Z) {t : ℝ} (ht : 0 < t)
    (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] :
    ((μ.prod P).map (fun p => Z p.1 p.2 t) = μ ↔ μ = therm (1 + (C - 1) * (γn / (γn + γr)))) ∧
      (γr = 0 → 1 + (C - 1) * (γn / (γn + γr)) = C) := by
  have h0 : 0 < γn + γr := by linarith
  have e : 1 + (C - 1) * (γn / (γn + γr)) = (C * γn + γr) / (γn + γr) := by field_simp; ring
  refine ⟨?_, fun h => by rw [h, add_zero, div_self hn.ne']; ring⟩
  rw [e]
  refine stationary h0 (by positivity) ?_ hB hZ ht μ
  rw [Real.sq_sqrt (by positivity)]; field_simp

theorem block_cf {m : ℕ} (b : Matrix (Fin 2) (Fin m) ℝ) (w : Fin 2 → ℝ) :
    ∫ z, Complex.exp (((∑ i, w i * z i : ℝ) : ℂ) * Complex.I) ∂LinearLaw.block ℝ b =
      Complex.exp ((-(∑ i, ∑ j, w i * w j * (b * bᵀ) i j) / 2 : ℝ)) := by
  let L : StrongDual ℝ (Fin 2 → ℝ) := ∑ i, w i • ContinuousLinearMap.proj i
  have hL : ∀ z, L z = ∑ i, w i * z i := fun z => by simp [L]
  have hr : ∀ i, LinearLaw.rep L i = w i := fun i => by
    have h1 : L (Pi.single i 1) = LinearLaw.rep L i := by
      rw [rep_real]; simp [Pi.single_apply]
    rw [← h1, hL]; simp [Pi.single_apply]
  have h := LinearLaw.charFunDual_block (E := ℝ) b L
  rw [charFunDual_apply] at h
  simp only [hL, hr] at h
  rw [h]
  congr 3
  rw [neg_inj]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [RCLike.inner_apply, conj_trivial]; ring

/-- **Finite-dimensional laws of the stationary solution**: the centered Gaussian process with covariance `T cov γ s t`. -/
theorem stationary_fdd {γ c T : ℝ} (hT : 0 ≤ T) (hc : c ^ 2 = 2 * γ * T) (hB : IsBrownianReal B P)
    {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (hZ : IsSolution γ c B P Z) {ι : Type*} [Fintype ι] {τ : ι → ℝ} (hτ : ∀ k, 0 ≤ τ k)
    (l : ι → Fin 2 → ℝ) : ∫ p, Complex.exp (((∑ k, ∑ i, l k i * Z p.1 p.2 (τ k) i : ℝ) : ℂ) * Complex.I) ∂((therm T).prod P) =
      Complex.exp ((-(T * ∑ k, ∑ m, ∑ i, ∑ j, l k i * l m j * cov γ (τ k) (τ m) i j) / 2 : ℝ)) := by
  rw [fdd hc hB hZ (therm T) hτ l]
  let w : Fin 2 → ℝ := fun j => ∑ k, ∑ i, l k i * flow γ (τ k) i j
  have e : ∀ z : Fin 2 → ℝ, ∑ k, ∑ i, l k i * (flow γ (τ k) *ᵥ z) i = ∑ j, w j * z j := fun z => by
    simp only [w, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [therm, block_cf, therm_cov hT, ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_add]
  congr 1
  have h1 : ∑ i, ∑ j, w i * w j * (T • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j = T * (w 0 * w 0 + w 1 * w 1) := by
    simp [Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply]; ring
  have h2 : w 0 * w 0 + w 1 * w 1 = ∑ k, ∑ m, ∑ i, ∑ j, l k i * l m j * (flow γ (τ k) * (flow γ (τ m))ᵀ) i j := by
    simp only [w, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply]; ring
  rw [h1, h2]
  have h3 : ∑ k, ∑ m, ∑ i, ∑ j, l k i * l m j * cov γ (τ k) (τ m) i j =
      ∑ k, ∑ m, ∑ i, ∑ j, l k i * l m j * (cov γ (τ k) (τ m) - flow γ (τ k) * (flow γ (τ m))ᵀ) i j +
      ∑ k, ∑ m, ∑ i, ∑ j, l k i * l m j * (flow γ (τ k) * (flow γ (τ m))ᵀ) i j := by
    simp only [← Finset.sum_add_distrib, Matrix.sub_apply]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  rw [h3]; ring

end RTS.Langevin
