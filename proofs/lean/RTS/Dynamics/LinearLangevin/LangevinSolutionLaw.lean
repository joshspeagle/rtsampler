import RTS.Dynamics.LinearLangevin.LangevinEquation

/-!
# The law of the kinetic Langevin equation (paper: `e:langevin`, `eq:aniso-langevin`)

The solution driven by a Brownian motion, from a random start that is independent of it: its characteristic function at
finitely many times, and one time step is a linear chain with Gaussian noise (`transition`). The stationary solution is the Gaussian process with covariance `T E(t - s)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal

set_option linter.unusedSectionVars false

namespace RTS.Langevin

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

/-- `Z z ω` solves the equation from `z` along almost every path of `B`. -/
def IsSolution (γ c : ℝ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ z, Solves γ c (WienerIntegral.path B ω) (fun t => Z z ω t 0) (fun t => Z z ω t 1) ∧ Z z ω 0 = z

theorem good_paths (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Continuous (WienerIntegral.path B ω) ∧ WienerIntegral.path B ω 0 = 0 := by
  filter_upwards [hB.cont, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc h0
  exact ⟨hc.comp continuous_real_toNNReal, by simp [WienerIntegral.path, h0]⟩

/-- A solution exists. -/
theorem exists_isSolution (γ c : ℝ) (hB : IsBrownianReal B P) : ∃ Z, IsSolution γ c B P Z := by
  classical
  have h : ∀ (z : Fin 2 → ℝ) (ω : Ω), ∃ y : ℝ → Fin 2 → ℝ, (Continuous (WienerIntegral.path B ω) ∧ WienerIntegral.path B ω 0 = 0) →
      Solves γ c (WienerIntegral.path B ω) (fun t => y t 0) (fun t => y t 1) ∧ y 0 = z := fun z ω => by
    by_cases hω : Continuous (WienerIntegral.path B ω) ∧ WienerIntegral.path B ω 0 = 0
    · obtain ⟨x, v, h1, h2, h3⟩ := exists_solution γ c hω.1 hω.2 (z 0) (z 1)
      refine ⟨fun t => ![x t, v t], fun _ => ⟨by simpa using h1, ?_⟩⟩
      funext i; fin_cases i <;> simp [h2, h3]
    · exact ⟨0, fun h => absurd h hω⟩
  choose Z hZ using h
  refine ⟨Z, ?_⟩
  filter_upwards [good_paths hB] with ω hω z using hZ z ω hω

/-- The noise that has entered component `i` by time `t`. -/
noncomputable def noise (γ c : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (i : Fin 2) (ω : Ω) : ℝ :=
  c * WienerIntegral.wint (G γ t i) (G' γ t i) t (WienerIntegral.path B ω)

theorem aemeasurable_noise (γ c : ℝ) (hB : IsBrownianReal B P) {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    AEMeasurable (noise γ c B t i) P :=
  (WienerIntegral.aemeasurable_wint hB (hasDerivAt_G γ t i) (continuous_G' γ t i) ht).const_mul c

theorem solution_eq {γ c : ℝ} (hB : IsBrownianReal B P) {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (hZ : IsSolution γ c B P Z) :
    ∀ᵐ ω ∂P, ∀ z t, 0 ≤ t → ∀ i, Z z ω t i = (flow γ t *ᵥ z) i + noise γ c B t i ω := by
  filter_upwards [hZ, good_paths hB] with ω h hω z t ht i
  obtain ⟨h1, h2⟩ := h z
  have h3 := represent γ h1 hω.1 hω.2 ht i
  have e : ![Z z ω t 0, Z z ω t 1] i = Z z ω t i := by fin_cases i <;> rfl
  rw [e, h2] at h3
  rw [h3, noise, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Covariance function of the stationary solution at unit temperature. -/
noncomputable def cov (γ s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := flow γ (s - min s t) * (flow γ (t - min s t))ᵀ

theorem noise_cov (γ s t : ℝ) (i j : Fin 2) : 2 * γ * ∫ r in (0 : ℝ)..min s t, G γ s i r * G γ t j r =
    (cov γ s t - flow γ s * (flow γ t)ᵀ) i j := by
  have h := cov_integral γ (s - min s t) (t - min s t) (min s t) i j
  rw [sub_add_cancel, sub_add_cancel] at h
  rw [Matrix.sub_apply, cov, ← h]
  congr 1
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := min s t)
    (fun r => flow γ (s - min s t + r) i 1 * flow γ (t - min s t + r) j 1) (min s t)
  rw [sub_self, sub_zero] at e
  rw [← e]
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [G]
  congr 3 <;> ring

/-- Characteristic function of the noise at finitely many times. -/
theorem noise_cf {γ c T : ℝ} (hc : c ^ 2 = 2 * γ * T) (hB : IsBrownianReal B P) {ι : Type*} [Fintype ι] {τ : ι → ℝ} (hτ : ∀ k, 0 ≤ τ k)
    (l : ι → Fin 2 → ℝ) : ∫ ω, Complex.exp (((∑ k, ∑ i, l k i * noise γ c B (τ k) i ω : ℝ) : ℂ) * Complex.I) ∂P =
      Complex.exp ((-(T * ∑ k, ∑ m, ∑ i, ∑ j, l k i * l m j * (cov γ (τ k) (τ m) - flow γ (τ k) * (flow γ (τ m))ᵀ) i j) / 2 : ℝ)) := by
  have h := WienerIntegral.law hB (ι := ι × Fin 2) (G := fun p s => l p.1 p.2 * G γ (τ p.1) p.2 s)
    (G' := fun p s => l p.1 p.2 * G' γ (τ p.1) p.2 s) (fun p s => (hasDerivAt_G γ (τ p.1) p.2 s).const_mul _)
    (fun p => continuous_const.mul (continuous_G' γ (τ p.1) p.2)) (t := fun p => τ p.1) (fun p => hτ p.1) c
  have e1 : ∀ ω, c * ∑ p : ι × Fin 2, WienerIntegral.wint (fun s => l p.1 p.2 * G γ (τ p.1) p.2 s)
      (fun s => l p.1 p.2 * G' γ (τ p.1) p.2 s) (τ p.1) (WienerIntegral.path B ω) =
      ∑ k, ∑ i, l k i * noise γ c B (τ k) i ω := fun ω => by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [WienerIntegral.wint, noise, mul_assoc, intervalIntegral.integral_const_mul]
    ring
  simp only [e1] at h
  rw [h]
  congr 3
  rw [hc]
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  rw [neg_inj]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← noise_cov]
  have : ∫ s in (0 : ℝ)..min (τ k) (τ m), l k i * G γ (τ k) i s * (l m j * G γ (τ m) j s) =
      l k i * l m j * ∫ s in (0 : ℝ)..min (τ k) (τ m), G γ (τ k) i s * G γ (τ m) j s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => by ring
  rw [this]; ring

theorem cov_self (γ t : ℝ) : cov γ t t = 1 := by rw [cov, min_self, sub_self, flow_zero]; simp

/-- The covariance of the noise has a square root. -/
theorem exists_root {γ T : ℝ} (hγ : 0 ≤ γ) (hT : 0 ≤ T) {t : ℝ} (ht : 0 ≤ t) :
    ∃ (m : ℕ) (s : Matrix (Fin 2) (Fin m) ℝ), s * sᵀ = T • (1 - flow γ t * (flow γ t)ᵀ) := by
  have hp : (T • (1 - flow γ t * (flow γ t)ᵀ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul]
    · have e : ∀ i j, (T • (1 - flow γ t * (flow γ t)ᵀ)) i j = T * (2 * γ * ∫ r in (0 : ℝ)..t, G γ t i r * G γ t j r) := fun i j => by
        have := noise_cov γ t t i j
        rw [min_self, cov_self] at this
        rw [this, Matrix.smul_apply, smul_eq_mul]
      have c : ∀ i, Continuous (G γ t i) := fun i => continuous_iff_continuousAt.mpr fun s => (hasDerivAt_G γ t i s).continuousAt
      have e2 : star x ⬝ᵥ (T • (1 - flow γ t * (flow γ t)ᵀ)) *ᵥ x =
          T * (2 * γ * ∫ r in (0 : ℝ)..t, (x 0 * G γ t 0 r + x 1 * G γ t 1 r) ^ 2) := by
        have i1 : ∀ i j, IntervalIntegrable (fun r => G γ t i r * G γ t j r) volume 0 t := fun i j =>
          ((c i).mul (c j)).intervalIntegrable _ _
        have e3 : ∫ r in (0 : ℝ)..t, (x 0 * G γ t 0 r + x 1 * G γ t 1 r) ^ 2 =
            x 0 * x 0 * (∫ r in (0 : ℝ)..t, G γ t 0 r * G γ t 0 r) + 2 * (x 0 * x 1) * (∫ r in (0 : ℝ)..t, G γ t 0 r * G γ t 1 r) +
              x 1 * x 1 * (∫ r in (0 : ℝ)..t, G γ t 1 r * G γ t 1 r) := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add ((i1 0 0).const_mul _) ((i1 0 1).const_mul _),
            ← intervalIntegral.integral_add (((i1 0 0).const_mul _).add ((i1 0 1).const_mul _)) ((i1 1 1).const_mul _)]
          exact intervalIntegral.integral_congr fun r _ => by ring
        have sy : ∫ r in (0 : ℝ)..t, G γ t 1 r * G γ t 0 r = ∫ r in (0 : ℝ)..t, G γ t 0 r * G γ t 1 r :=
          intervalIntegral.integral_congr fun r _ => mul_comm _ _
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial, e]
        rw [e3, sy]; ring
      rw [e2]
      have : 0 ≤ ∫ r in (0 : ℝ)..t, (x 0 * G γ t 0 r + x 1 * G γ t 1 r) ^ 2 :=
        intervalIntegral.integral_nonneg ht fun r _ => sq_nonneg _
      positivity
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hp
  refine ⟨m, Matrix.of fun i k => v k i, ?_⟩
  rw [hv]
  ext i j
  simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-! ### Laws -/

/-- The solution as a function of the start and the path, up to a null set. -/
theorem ae_eq {γ c : ℝ} (hB : IsBrownianReal B P) {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (hZ : IsSolution γ c B P Z)
    (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] : ∀ᵐ p ∂(μ.prod P), ∀ t, 0 ≤ t → ∀ i,
      Z p.1 p.2 t i = (flow γ t *ᵥ p.1) i + noise γ c B t i p.2 := by
  have h := (Measure.quasiMeasurePreserving_snd : Measure.QuasiMeasurePreserving Prod.snd (μ.prod P) P).ae (solution_eq hB hZ)
  filter_upwards [h] with p hp t ht i using hp p.1 t ht i

/-- Characteristic function of the solution at finitely many times. -/
theorem fdd {γ c T : ℝ} (hc : c ^ 2 = 2 * γ * T) (hB : IsBrownianReal B P) {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ}
    (hZ : IsSolution γ c B P Z) (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] {τ : ι → ℝ}
    (hτ : ∀ k, 0 ≤ τ k) (l : ι → Fin 2 → ℝ) :
    ∫ p, Complex.exp (((∑ k, ∑ i, l k i * Z p.1 p.2 (τ k) i : ℝ) : ℂ) * Complex.I) ∂(μ.prod P) =
      (∫ z, Complex.exp (((∑ k, ∑ i, l k i * (flow γ (τ k) *ᵥ z) i : ℝ) : ℂ) * Complex.I) ∂μ) *
      Complex.exp ((-(T * ∑ k, ∑ m, ∑ i, ∑ j, l k i * l m j * (cov γ (τ k) (τ m) - flow γ (τ k) * (flow γ (τ m))ᵀ) i j) / 2 : ℝ)) := by
  rw [← noise_cf hc hB hτ l, ← integral_prod_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_eq hB hZ μ] with p hp
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← Finset.sum_add_distrib]
  congr 4
  funext k
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hp (τ k) (hτ k) i, mul_add]

theorem aemeasurable_solution {γ c : ℝ} (hB : IsBrownianReal B P) {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ}
    (hZ : IsSolution γ c B P Z) (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t) :
    AEMeasurable (fun p : (Fin 2 → ℝ) × Ω => Z p.1 p.2 t) (μ.prod P) := by
  have mn : AEMeasurable (fun (p : (Fin 2 → ℝ) × Ω) (i : Fin 2) => (flow γ t *ᵥ p.1) i + noise γ c B t i p.2) (μ.prod P) := by
    refine aemeasurable_pi_iff.mpr fun i => ?_
    have h1 : Measurable fun p : (Fin 2 → ℝ) × Ω => (flow γ t *ᵥ p.1) i := by
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    exact h1.aemeasurable.add ((aemeasurable_noise γ c hB ht i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  refine mn.congr ?_
  filter_upwards [ae_eq hB hZ μ] with p hp
  funext i; exact (hp t ht i).symm

theorem rep_real (L : StrongDual ℝ (Fin 2 → ℝ)) (z : Fin 2 → ℝ) : L z = ∑ i, LinearLaw.rep L i * z i := by
  rw [LinearLaw.rep_apply]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- **One time step of the equation is a linear chain with Gaussian noise.** -/
theorem transition {γ c T : ℝ} (hc : c ^ 2 = 2 * γ * T) (hB : IsBrownianReal B P) {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ}
    (hZ : IsSolution γ c B P Z) {t : ℝ} (ht : 0 ≤ t) {m : ℕ} {s : Matrix (Fin 2) (Fin m) ℝ}
    (hs : s * sᵀ = T • (1 - flow γ t * (flow γ t)ᵀ)) (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] :
    (μ.prod P).map (fun p => Z p.1 p.2 t) = LinearLaw.step (LinearLaw.act (flow γ t)) (LinearLaw.block ℝ s) μ := by
  have mz := aemeasurable_solution hB hZ μ ht
  haveI : IsProbabilityMeasure ((μ.prod P).map fun p => Z p.1 p.2 t) := (Measure.isProbabilityMeasure_map_iff mz).mpr inferInstance
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [LinearLaw.charFunDual_step, LinearLaw.charFunDual_block, charFunDual_apply, integral_map mz (by fun_prop)]
  have h := fdd hc hB hZ μ (ι := Unit) (τ := fun _ => t) (fun _ => ht) (fun _ i => LinearLaw.rep L i)
  simp only [Finset.univ_unique, Finset.sum_singleton, cov_self] at h
  have e1 : ∀ p : (Fin 2 → ℝ) × Ω, L (Z p.1 p.2 t) = ∑ i, LinearLaw.rep L i * Z p.1 p.2 t i := fun p => rep_real L _
  have e2 : charFunDual μ (L.comp (LinearLaw.act (flow γ t))) =
      ∫ z, Complex.exp (((∑ i, LinearLaw.rep L i * (flow γ t *ᵥ z) i : ℝ) : ℂ) * Complex.I) ∂μ := by
    rw [charFunDual_apply]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [ContinuousLinearMap.comp_apply, rep_real L, LinearLaw.act_apply, Matrix.mulVec, dotProduct, smul_eq_mul]
  have e3 : ∑ i, ∑ j, (s * sᵀ) i j * inner ℝ (LinearLaw.rep L i) (LinearLaw.rep L j) =
      T * ∑ i, ∑ j, LinearLaw.rep L i * LinearLaw.rep L j * (1 - flow γ t * (flow γ t)ᵀ) i j := by
    rw [hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]; ring
  simp only [e1]
  rw [h, e2, e3]

end RTS.Langevin
