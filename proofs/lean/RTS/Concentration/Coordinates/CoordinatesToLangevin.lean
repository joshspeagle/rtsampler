import RTS.Concentration.Coordinates.CoordinatesNoFullRefresh
import RTS.Basics.LinearChains.IndependentNoiseExists

/-!
# First `D → ∞`, then `h → 0` (paper: `def:limit`, `thm:limit`, `prop:temperatures`(i),(ii))

* `langevin`: the limit `D → ∞` of `CoordNoisy.coordinates`, read at the steps `⌊τ / h⌋`, converges as `h → 0` to independent
  stationary solutions of the kinetic Langevin equations with friction `γₙ + γᵣ` and noise `2 (C_ii γₙ + γᵣ)`.
* `temperatures`: in these limits a coordinate has the law `N(0, T_i I₂)` with `T_i = (C_ii γₙ + γᵣ)/(γₙ + γᵣ)`.
* `diag_noise`: diagonal covariance matrices satisfy the hypotheses on the noise.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace RTS.CoordLangevin

open Sampler NoisyStep StepMoments StepDrift CoordNoise CoordPath CoordDrift LimitLinear CoordStable CoordStep CoordChain
  CoordNoisy
  Langevin

/-! ### The limit chain as a chain of `LinChain` -/

/-- The inputs of the limit chain as a family of random variables. -/
def wseq (p : ℕ × Fin 2) (t : ℕ → Fin 2 → ℝ) : ℝ := t p.1 p.2

theorem curry_law : (seqL γ2).map (fun t (p : ℕ × Fin 2) => t p.1 p.2) = Measure.infinitePi fun _ : ℕ × Fin 2 =>
    gaussianReal 0 1 := by
  have h := Measure.infinitePi_map_curry_symm (ι := ℕ) (κ := Fin 2) (X := ℝ) fun _ _ => gaussianReal 0 1
  have e : seqL γ2 = Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : Fin 2 => gaussianReal 0 1 := by
    rw [seqL]; congr 1; funext _; rw [Measure.infinitePi_eq_pi]; rfl
  rw [e, ← h]; rfl

theorem noise_seq : LinChain.Noise wseq (seqL γ2) := by
  have mw : ∀ p, Measurable (wseq p) := fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have law : ∀ p, HasLaw (wseq p) (gaussianReal 0 1) (seqL γ2) := fun p => by
    refine ⟨(mw p).aemeasurable, ?_⟩
    have m1 : Measurable fun (t : ℕ → Fin 2 → ℝ) (p : ℕ × Fin 2) => t p.1 p.2 := measurable_pi_iff.mpr mw
    have e : wseq p = (fun x : ℕ × Fin 2 → ℝ => x p) ∘ fun t p => t p.1 p.2 := rfl
    rw [e, ← Measure.map_map (measurable_pi_apply p) m1, curry_law]
    exact Measure.infinitePi_map_eval (fun _ : ℕ × Fin 2 => gaussianReal 0 1) p
  exact ⟨law, (iIndepFun_iff_hasLaw_Pi_infinitePi law (measurable_pi_iff.mpr mw).aemeasurable).2
    ⟨(measurable_pi_iff.mpr mw).aemeasurable, curry_law⟩⟩

theorem run_lin (h σ T R s : ℝ) (z : Fin 2 → ℝ) (t : ℕ → Fin 2 → ℝ) (m : ℕ) :
    LinChain.run (M h σ T R) (N h σ T R s) wseq z t m = CoordPath.run (nx h σ T R s) z t m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change M h σ T R *ᵥ LinChain.run (M h σ T R) (N h σ T R s) wseq z t m + N h σ T R s *ᵥ (fun a => wseq (m, a) t) =
      nx h σ T R s (CoordPath.run (nx h σ T R s) z t m, t m)
    rw [ih, nx, next_eq]; rfl

section limit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {γn γr : ℝ} {h σ T R : ℕ → ℝ}

/-- The law of a solution, started from `μ`, at the times `τ`. -/
noncomputable def solAt (Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ) (P : Measure Ω) (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {m : ℕ} (τ : Fin m → ℝ) : ProbabilityMeasure (Fin m → Fin 2 → ℝ) :=
  ⟨(μ.prod P).map fun p q => Z p.1 p.2 (τ q), inferInstance⟩

/-- The limit `h → 0` for one coordinate. -/
theorem lawAt_limit (H : LimitLinear.Regime γn γr h σ T R) (hn : 0 ≤ γn) (hr : 0 ≤ γr) (hγ : 0 < γn + γr) {c σL : ℝ}
    (hσ : σL ^ 2 = 2 * (γn + γr) * LangevinLimit.temp γn γr c) (hB : IsBrownianReal B P) {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ}
    (hZ : IsSolution (γn + γr) σL B P Z) {r : ℕ → ℕ} {b : ∀ j, Matrix (Fin 2) (Fin (r j)) ℝ}
    (st : ∀ j, M (h j) (σ j) (T j) (R j) * (b j * (b j)ᵀ) * (M (h j) (σ j) (T j) (R j))ᵀ +
      N (h j) (σ j) (T j) (R j) c * (N (h j) (σ j) (T j) (R j) c)ᵀ = b j * (b j)ᵀ) {m : ℕ} {τ : Fin m → ℝ} (hτ : ∀ q, 0 ≤ τ q) :
    Tendsto (fun j => lawAt (nx (h j) (σ j) (T j) (R j) c) γ2 (LinearLaw.block ℝ (b j)) fun q => ⌊τ q / h j⌋₊) atTop
      (𝓝 (solAt Z P (therm (LangevinLimit.temp γn γr c)) τ)) := by
  have L := LangevinLimit.limit H hn hr hγ hσ hB hZ noise_seq st hτ
  let f : WithLp 2 (Fin m × Fin 2 → ℝ) → Fin m → Fin 2 → ℝ := fun x q a => x.ofLp (q, a)
  have cf : Continuous f := continuous_pi fun q => continuous_pi fun a => (continuous_apply (q, a)).comp
    (PiLp.continuous_ofLp 2 _)
  have L2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ L.tendsto cf
  have e2 : solAt Z P (therm (LangevinLimit.temp γn γr c)) τ = ((((therm (LangevinLimit.temp γn γr c)).prod P).map
      fun p : (Fin 2 → ℝ) × Ω => WithLp.toLp 2 fun q : Fin m × Fin 2 => Z p.1 p.2 (τ q.1) q.2).toProbabilityMeasure).map f := by
    refine Subtype.ext ?_
    change _ = (((therm (LangevinLimit.temp γn γr c)).prod P).map
      fun p : (Fin 2 → ℝ) × Ω => WithLp.toLp 2 fun q : Fin m × Fin 2 => Z p.1 p.2 (τ q.1) q.2).map f
    rw [AEMeasurable.map_map_of_aemeasurable cf.measurable.aemeasurable L.aemeasurable_limit]
    rfl
  rw [e2]
  refine L2.congr fun j => ?_
  refine Subtype.ext ?_
  change ((((LinearLaw.block ℝ (b j)).prod (seqL γ2)).map fun p => WithLp.toLp 2 fun q : Fin m × Fin 2 =>
    LinChain.run (M (h j) (σ j) (T j) (R j)) (N (h j) (σ j) (T j) (R j) c) wseq p.1 p.2 ⌊τ q.1 / h j⌋₊ q.2).map f) = _
  rw [AEMeasurable.map_map_of_aemeasurable cf.measurable.aemeasurable (L.forall_aemeasurable j)]
  change ((LinearLaw.block ℝ (b j)).prod (seqL γ2)).map _ = ((LinearLaw.block ℝ (b j)).prod (seqL γ2)).map _
  congr 1
  funext p q a
  exact congrFun (run_lin (h j) (σ j) (T j) (R j) c p.1 p.2 ⌊τ q / h j⌋₊) a

/-- The chains at step `h` whose coordinates have, as `D → ∞`, the limit law `ρ` at the steps `n`: all stationary chains, all
noise matrices with `tr K Kᵀ = D` and `‖K‖² ≤ c` for some `c`, and all orthonormal directions with noise factors that converge
to `s₀`. -/
def HighDim (h σ T : ℝ) {k : ℕ} (s₀ : Fin k → ℝ) {m : ℕ} (n : Fin m → ℕ) (ρ : ProbabilityMeasure (Fin k → Fin m → Fin 2 →
    ℝ)) : Prop :=
  ∀ (c : ℝ) (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ ν : ℕ → ℝ)
    (K : ∀ i, E i →L[ℝ] E i) (μ : ∀ i, Measure (E i × Dir (E i))) [∀ i, IsProbabilityMeasure (μ i)], Chains h σ T c E d κ ν K μ →
    ∀ (e f : ∀ i, Fin k → E i), (∀ i, Orthonormal ℝ (e i)) → (∀ i, Orthonormal ℝ (f i)) →
    ∀ (s : ℕ → Fin k → ℝ), (∀ i j, (K i).adjoint (e i j) = s i j • f i j) → (∀ j, Tendsto (fun i => s i j) atTop (𝓝 (s₀ j))) →
      Tendsto (fun i => jointAt (stepK h σ (d i) (κ i) (ν i) (K i)) (fun j => co (d i) (e i j)) (NL (E i)) (μ i) n) atTop (𝓝 ρ)

/-- **The Langevin limit** (`def:limit`, `thm:limit`(i),(ii) and `prop:temperatures`(i),(ii)). For every sequence of steps `h →
0` in friction scaling there are laws `ρ j` such that `ρ j` is the limit `D → ∞` at step `h j` of `k` coordinates at the steps
`⌊τ_q / h j⌋`, and `ρ j` converges to the law of independent stationary solutions of `x' = v`, `v' = -x - (γₙ + γᵣ) v + (2 (s₀²
γₙ + γᵣ))^(1/2) W'` at the times `τ`, where `s₀ a ^ 2 = C_aa`. The stationary law of number `a` is `N(0, T_a I₂)` with `T_a =
(C_aa γₙ + γᵣ)/(γₙ + γᵣ)`. -/
theorem langevin (hγ : 0 < γn) (hr : 0 ≤ γr) (hB : IsBrownianReal B P) : ∃ h0, 0 < h0 ∧ ∀ (h σ T R : ℕ → ℝ),
    LimitLinear.Regime γn γr h σ T R → (∀ j, h j ≤ h0) → (∀ j, Fl (h j) (σ j) (T j) (R j, 0) = (R j, 0)) →
    ∀ (k : ℕ) (s₀ : Fin k → ℝ) (Z : Fin k → (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ),
      (∀ a, IsSolution (γn + γr) √(2 * (s₀ a ^ 2 * γn + γr)) B P (Z a)) → ∀ (m : ℕ) (τ : Fin m → ℝ), (∀ q, 0 ≤ τ q) →
      ∃ ρ : ℕ → ProbabilityMeasure (Fin k → Fin m → Fin 2 → ℝ), (∀ j, HighDim (h j) (σ j) (T j) s₀ (fun q => ⌊τ q / h j⌋₊)
        (ρ j)) ∧
        Tendsto ρ atTop (𝓝 (ProbabilityMeasure.pi fun a => solAt (Z a) P (therm (LangevinLimit.temp γn γr (s₀ a))) τ)) := by
  obtain ⟨h0, h00, H⟩ := coordinates hγ hr
  refine ⟨h0, h00, fun h σ T R G hh fix k s₀ Z hZ m τ hτ => ?_⟩
  have S : ∀ j, Scaled γn γr (h j) (σ j) (T j) := fun j => ⟨G.h_pos j, G.s_pos j, G.noise j, G.T_nonneg j, G.refresh j⟩
  have ex := fun j a => exists_stat_nx (stable (G.h_pos j) (G.R_pos j) (G.s_pos j) (G.T_nonneg j) (fix j)) (s₀ a)
  choose r b hb hl using ex
  refine ⟨fun j => ProbabilityMeasure.pi fun a => lawAt (nx (h j) (σ j) (T j) (R j) (s₀ a)) γ2 (LinearLaw.block ℝ (b j a))
    fun q => ⌊τ q / h j⌋₊, fun j => ?_, ?_⟩
  · intro c E _ _ _ _ _ d κ ν K μ _ C e f he hf s hs hs₀
    exact H (h j) (σ j) (T j) (S j) (hh j) (R j) (G.R_pos j) (fix j) c E d κ ν K μ C k e f he hf s s₀ hs hs₀
      (fun a => LinearLaw.block ℝ (b j a)) (hl j) m fun q => ⌊τ q / h j⌋₊
  · refine (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.mpr fun a => ?_)
    have g0 : 0 < γn + γr := by linarith
    refine lawAt_limit G hγ.le hr g0 ?_ hB (hZ a) (fun j => hb j a) hτ
    rw [Real.sq_sqrt (by positivity), LangevinLimit.temp]
    field_simp

/-- The law of a solution at time `0` is its initial law. -/
theorem solAt_zero {γ c : ℝ} (hB : IsBrownianReal B P) {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (hZ : IsSolution γ c B P Z)
    (μ : Measure (Fin 2 → ℝ))
    [IsProbabilityMeasure μ] : (μ.prod P).map (fun p => Z p.1 p.2 0) = μ := by
  have e : (fun p : (Fin 2 → ℝ) × Ω => Z p.1 p.2 0) =ᵐ[μ.prod P] Prod.fst := by
    have h := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := P)).ae hZ
    filter_upwards [h] with p hp
    exact (hp p.1).2
  rw [Measure.map_congr e, Measure.map_fst_prod, measure_univ, one_smul]

end limit

/-- **`prop:temperatures`(i),(ii)**: as `D → ∞` and then `h → 0`, `k` coordinates `(x·e_a, √D u·e_a)` of the stationary chain
with noise factors `s₀ a ^ 2 = C_aa` become independent with laws `N(0, T_a I₂)`, `T_a = (C_aa γₙ + γᵣ)/(γₙ + γᵣ)`. -/
theorem temperatures {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∀ (h σ T R : ℕ → ℝ),
    LimitLinear.Regime γn γr h σ T R → (∀ j, h j ≤ h0) → (∀ j, Fl (h j) (σ j) (T j) (R j, 0) = (R j, 0)) → ∀ (k : ℕ)
      (s₀ : Fin k → ℝ),
      ∃ ρ : ℕ → ProbabilityMeasure (Fin k → Fin 1 → Fin 2 → ℝ), (∀ j, HighDim (h j) (σ j) (T j) s₀ (fun _ => 0) (ρ j)) ∧
        Tendsto ρ atTop (𝓝 (ProbabilityMeasure.pi fun a =>
          ⟨(therm ((s₀ a ^ 2 * γn + γr) / (γn + γr))).map fun z _ => z, inferInstance⟩)) := by
  obtain ⟨Ω, _, P, B, _, hB⟩ := BrownianExists.exists_brownian
  obtain ⟨h0, h00, H⟩ := langevin hγ hr hB
  refine ⟨h0, h00, fun h σ T R G hh fix k s₀ => ?_⟩
  have ex := fun a : Fin k => exists_isSolution (γn + γr) √(2 * (s₀ a ^ 2 * γn + γr)) hB
  choose Z hZ using ex
  obtain ⟨ρ, h1, h2⟩ := H h σ T R G hh fix k s₀ Z hZ 1 (fun _ => 0) fun _ => le_rfl
  refine ⟨ρ, fun j => ?_, ?_⟩
  · simpa using h1 j
  · have e : ∀ a, solAt (Z a) P (therm (LangevinLimit.temp γn γr (s₀ a))) (fun _ : Fin 1 => (0 : ℝ)) =
        ⟨(therm ((s₀ a ^ 2 * γn + γr) / (γn + γr))).map fun z _ => z, inferInstance⟩ := fun a => by
      refine Subtype.ext ?_
      change ((therm (LangevinLimit.temp γn γr (s₀ a))).prod P).map (fun p (_ : Fin 1) => Z a p.1 p.2 0) =
        (therm ((s₀ a ^ 2 * γn + γr) / (γn + γr))).map fun z _ => z
      have s := solAt_zero hB (hZ a) (therm (LangevinLimit.temp γn γr (s₀ a)))
      have mz : Measurable fun (z : Fin 2 → ℝ) (_ : Fin 1) => z := measurable_pi_iff.mpr fun _ => measurable_id
      have am : AEMeasurable (fun p : (Fin 2 → ℝ) × Ω => Z a p.1 p.2 0) ((therm (LangevinLimit.temp γn γr (s₀ a))).prod P) :=
        aemeasurable_solution hB (hZ a) _ le_rfl
      refine Eq.trans ?_ (congrArg (fun μ : Measure (Fin 2 → ℝ) => μ.map fun z (_ : Fin 1) => z) s)
      beta_reduce
      rw [AEMeasurable.map_map_of_aemeasurable mz.aemeasurable am]
      rfl
    simp only [e] at h2
    exact h2

/-! ### Diagonal covariance matrices -/

section diagonal

variable {D : ℕ}

/-- Multiplication of the coordinates by `a`. -/
noncomputable def dg (a : Fin D → ℝ) : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => a i * x i
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun r x => by ext i; simp [mul_left_comm] }

theorem dg_apply (a : Fin D → ℝ) (x : EuclideanSpace ℝ (Fin D)) (i : Fin D) : dg a x i = a i * x i := rfl

theorem dg_adjoint (a : Fin D → ℝ) : (dg a).adjoint = dg a := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_).symm
  simp only [PiLp.inner_apply, dg_apply]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

/-- Coordinate directions are eigenvectors. -/
theorem dg_basis (a : Fin D → ℝ) (i : Fin D) : dg a (EuclideanSpace.basisFun (Fin D) ℝ i) = a i • EuclideanSpace.basisFun
    (Fin D) ℝ i := by
  ext j
  simp only [dg_apply, EuclideanSpace.basisFun_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · rw [h]
  · simp [h]

/-- **Diagonal noise covariance** `C` with `0 ≤ C_ii ≤ c` and `∑ C_ii = D`: `K = C^(1/2)` satisfies `Nrm`, and
`Kᵀ e_i = C_ii^(1/2) e_i`. No condition on the number of distinct entries is needed. -/
theorem diag_noise {C : Fin D → ℝ} {c : ℝ} (h0 : ∀ i, 0 ≤ C i) (hc : ∀ i, C i ≤ c) (h1 : ∑ i, C i = D) (cp : 0 ≤ c) :
    Nrm (dg fun i => √(C i)) c ∧ ∀ i, (dg fun i => √(C i)).adjoint (EuclideanSpace.basisFun (Fin D) ℝ i) =
      √(C i) • EuclideanSpace.basisFun (Fin D) ℝ i := by
  refine ⟨⟨?_, ?_⟩, fun i => by rw [dg_adjoint, dg_basis]⟩
  · rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin D) ℝ), finrank_euclideanSpace_fin, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪EuclideanSpace.basisFun (Fin D) ℝ i, (dg fun i => √(C i)).adjoint
      (dg (fun i => √(C i)) (EuclideanSpace.basisFun (Fin D) ℝ i))⟫ = C i
    rw [dg_adjoint, dg_basis, map_smul, dg_basis, smul_smul, inner_smul_right, Real.mul_self_sqrt (h0 i),
      real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin D) ℝ).norm_eq_one, one_pow, mul_one]
  · have b : ‖dg fun i => √(C i)‖ ≤ √c := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul cp, Finset.mul_sum]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
      rw [dg_apply, norm_mul, mul_pow, Real.norm_eq_abs √(C i), sq_abs, Real.sq_sqrt (h0 i)]
      exact mul_le_mul_of_nonneg_right (hc i) (by positivity)
    calc _ ≤ √c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) b 2
      _ = c := Real.sq_sqrt cp

/-- The coordinate `(x_i, √D u_i)` of the state in the directions of the standard basis. -/
theorem co_basis (d : ℝ) (s : EuclideanSpace ℝ (Fin D) × Dir (EuclideanSpace ℝ (Fin D))) (i : Fin D) :
    co d (EuclideanSpace.basisFun (Fin D) ℝ i) s = ![d * s.1 i, d * (s.2 : EuclideanSpace ℝ (Fin D)) i] := by
  simp [co, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

end diagonal

/-- **The hypotheses can hold.** For every bound `c` there is a dimension `N` from which on every sequence of diagonal covariance
matrices with entries in `[0, c]` and `tr C = D` has a sequence of stationary chains as in `Chains`. -/
theorem exists_chains {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 → ∀ c : ℝ,
    0 ≤ c →
    ∃ N : ℕ, 16 ≤ N ∧ ∀ C : ∀ i : ℕ, Fin (N + i) → ℝ, (∀ i j, 0 ≤ C i j ∧ C i j ≤ c) → (∀ i, ∑ j, C i j = ((N + i : ℕ) : ℝ)) →
      ∃ μ, Chains h σ T c (fun i => EuclideanSpace ℝ (Fin (N + i))) (fun i => √((N + i : ℕ) : ℝ))
        (fun i => ((N + i : ℕ) : ℝ) / (((N + i : ℕ) : ℝ) - 1)) (fun i => √(T / ((N + i : ℕ) : ℝ))) (fun i => dg fun j =>
          √(C i j)) μ := by
  obtain ⟨h0, h00, C₀, -, H⟩ := concentrates hγ hr
  refine ⟨h0, h00, fun h σ T S hh c c0 => ?_⟩
  obtain ⟨⟨R, R0, fix⟩, H⟩ := H h σ T S hh
  obtain ⟨-, -, H⟩ := H R R0 fix
  obtain ⟨⟨D₀, ex⟩, -⟩ := H c
  obtain ⟨N, hN⟩ : ∃ N, N = max 16 ⌈D₀ ^ 2⌉₊ := ⟨_, rfl⟩
  have n16 : 16 ≤ N := by rw [hN]; exact le_max_left _ _
  have nD : D₀ ^ 2 ≤ (N : ℝ) := by rw [hN]; exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  refine ⟨N, n16, fun C hC hs => ?_⟩
  have pos : ∀ i : ℕ, (0 : ℝ) < ((N + i : ℕ) : ℝ) := fun i => by exact_mod_cast (by omega : 0 < N + i)
  have par : ∀ i : ℕ, Par (EuclideanSpace ℝ (Fin (N + i))) h σ T √((N + i : ℕ) : ℝ) (((N + i : ℕ) : ℝ) / (((N + i : ℕ) : ℝ) - 1))
      √(T / ((N + i : ℕ) : ℝ)) := fun i => by
    have s1 : √((N + i : ℕ) : ℝ) ^ 2 = ((N + i : ℕ) : ℝ) := Real.sq_sqrt (pos i).le
    have s2 : √(T / ((N + i : ℕ) : ℝ)) ^ 2 = T / ((N + i : ℕ) : ℝ) := Real.sq_sqrt (div_nonneg S.hT (pos i).le)
    refine ⟨S.h0, S.hσ, S.hT, Real.sqrt_nonneg _, ?_, ?_, ?_, Real.sqrt_nonneg _, ?_⟩
    · rw [s1, finrank_euclideanSpace_fin]
    · rw [finrank_euclideanSpace_fin]; omega
    · rw [s1]
    · rw [s1, s2, div_mul_cancel₀ _ (pos i).ne', sub_self, abs_zero]; exact zero_le_one
  have nrm : ∀ i, Nrm (dg fun j => √(C i j)) c := fun i => (diag_noise (fun j => (hC i j).1) (fun j => (hC i j).2) (hs i) c0).1
  have big : ∀ i : ℕ, D₀ ≤ √((N + i : ℕ) : ℝ) := fun i => by
    refine Real.le_sqrt_of_sq_le (nD.trans ?_)
    exact_mod_cast Nat.le_add_right N i
  have e := fun i => ex (EuclideanSpace ℝ (Fin (N + i))) _ _ _ _ (par i) (nrm i) (big i)
  choose μ p hμ using e
  refine ⟨μ, p, par, nrm, ?_, ?_, hμ⟩
  · refine Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp ?_)
    exact tendsto_atTop_mono (fun i => Nat.le_add_left i N) tendsto_id
  · refine tendsto_const_nhds.congr fun i => ?_
    rw [Real.sq_sqrt (pos i).le, Real.sq_sqrt (div_nonneg S.hT (pos i).le), div_mul_cancel₀ _ (pos i).ne']

end RTS.CoordLangevin
