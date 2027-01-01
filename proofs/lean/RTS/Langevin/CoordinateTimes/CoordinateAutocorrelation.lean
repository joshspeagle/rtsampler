import RTS.Langevin.CoordinateTimes.FixedLagCovariances
import RTS.Langevin.CoordinateTimes.AutocorrelationSums
import RTS.Dynamics.LinearLangevin.LinearChainCorrelations

/-!
# Covariances of a coordinate under a rotation-invariant stationary law (paper: `thm:chain-times`)

`coord e k` is the coordinate `x·e` of the chain at time `k`, as a function of the start and of the noise. `cov_id`
writes the mean of `(x_0·e)(x_k·e)` as the mean of `X_0·E[X_k | s_0]` for a law that is invariant under rotations. `acf_eq` is the
autocorrelation of the first component of the stationary limit linear chain.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Matrix
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.IatCorr

open Sampler NoisyStep StepNoise StepMoments StepDrift Existence TextNoiseSym CoordPath LimitLinear CoordStep CoordMoment
  IatPath IatNear IatSpan IatDecay IatLag

section one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {h σ d κ ν : ℝ}

/-- The coordinate `x·e` at time `k`, as a function of the start `(x/√D, u)` and the noise. Here `d = √D`. -/
noncomputable def coord (h σ d κ ν : ℝ) (e : E) (k : ℕ) (p : (E × Dir E) × (ℕ → E × E)) : ℝ :=
  d * ⟪e, (run (Φ h σ d κ ν) p.1 p.2 k).1⟫

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_coord (e : E) (k : ℕ) : Measurable (coord h σ d κ ν e k) := by
  have a : Continuous fun x : E => d * ⟪e, x⟫ := by fun_prop
  exact a.measurable.comp (measurable_fst.comp (measurable_run measurable_Φ k))

variable {μ : Measure (E × Dir E)} [IsProbabilityMeasure μ]

/-- Exponential moments as integrals. -/
theorem int_exp {t B : ℝ} (hB : ∫⁻ s, ENNReal.ofReal (exp (t * ‖s.1‖)) ∂μ ≤ ENNReal.ofReal B) :
    Integrable (fun s : E × Dir E => exp (t * ‖s.1‖)) μ ∧ ∫ s, exp (t * ‖s.1‖) ∂μ ≤ |B| := by
  have m : Measurable fun s : E × Dir E => exp (t * ‖s.1‖) :=
    measurable_exp.comp ((measurable_norm.comp measurable_fst).const_mul t)
  have p : 0 ≤ᵐ[μ] fun s : E × Dir E => exp (t * ‖s.1‖) := .of_forall fun s => (exp_pos _).le
  refine ⟨⟨m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal p).mpr (hB.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae p m.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) (hB.trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))

theorem poly_exp {x : ℝ} (hx : 0 ≤ x) : (1 + x) ^ 2 ≤ exp (2 * x) := by
  have a := add_one_le_exp x
  calc (1 + x) ^ 2 ≤ exp x ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = _ := by rw [← exp_nat_mul]; norm_num

/-- Functions of the start of quadratic growth are integrable. -/
theorem int_poly (ie : Integrable (fun s : E × Dir E => exp (2 * ‖s.1‖)) μ) {G : Type*} [NormedAddCommGroup G]
    {f : E × Dir E → G}
    (mf : AEStronglyMeasurable f μ) (c : ℝ) (hf : ∀ s, ‖f s‖ ≤ c * (1 + ‖s.1‖) ^ 2) (hc : 0 ≤ c) : Integrable f μ :=
  (ie.const_mul c).mono' mf (.of_forall fun s => (hf s).trans (mul_le_mul_of_nonneg_left (poly_exp (norm_nonneg _)) hc))

theorem int_rot (inv : Inv μ) (g : E ≃ₗᵢ[ℝ] E) {f : E × Dir E → ℝ} (mf : AEStronglyMeasurable f μ) :
    ∫ s, f (rotS g s) ∂μ = ∫ s, f s ∂μ := by
  conv_rhs => rw [← inv g]
  rw [integral_map (continuous_rotS g).measurable.aemeasurable (by rwa [inv g])]

/-- **The covariance of a coordinate.** Under a law that is invariant under rotations the mean of `(x_0·e)(x_k·e)` is the mean of
`X_0·E[X_k | s_0]`. -/
theorem cov_id (h0 : 0 < h) (hD : d ^ 2 = Module.finrank ℝ E) (inv : Inv μ)
    (ie : Integrable (fun s : E × Dir E => exp (2 * ‖s.1‖)) μ) {e : E} (he : ‖e‖ = 1) (k : ℕ) :
    ∫ p, coord h σ d κ ν e 0 p * coord h σ d κ ν e k p ∂μ.prod (seqL (NL E)) = ∫ s, ⟪s.1, cm h σ d κ ν k s⟫ ∂μ := by
  have kh : 0 ≤ (k : ℝ) * h := by positivity
  have mc : Measurable (cm (E := E) h σ d κ ν k) := (measurable_cm k).measurable
  -- the mean for one direction
  let b : E → ℝ := fun e' => ∫ s, ⟪e', s.1⟫ * ⟪e', cm h σ d κ ν k s⟫ ∂μ
  have mf : ∀ e' : E, Measurable fun s : E × Dir E => ⟪e', s.1⟫ * ⟪e', cm h σ d κ ν k s⟫ := fun e' =>
    (measurable_const.inner measurable_fst).mul (measurable_const.inner mc)
  have bd : ∀ s : E × Dir E, ‖s.1‖ * (‖s.1‖ + k * h) ≤ (1 + k * h) * (1 + ‖s.1‖) ^ 2 := fun s => by
    have := norm_nonneg s.1
    nlinarith [mul_nonneg kh this, mul_nonneg kh (sq_nonneg ‖s.1‖)]
  have ib : ∀ e' : E, ‖e'‖ = 1 → Integrable (fun s : E × Dir E => ⟪e', s.1⟫ * ⟪e', cm h σ d κ ν k s⟫) μ := fun e' h' => by
    refine int_poly ie (mf e').aestronglyMeasurable (1 + k * h) (fun s => ?_) (by positivity)
    rw [norm_mul]
    have a := norm_inner_le_norm (𝕜 := ℝ) e' s.1
    have a' := (norm_inner_le_norm (𝕜 := ℝ) e' (cm h σ d κ ν k s)).trans
      (mul_le_mul_of_nonneg_left (cm_norm h0 k s) (norm_nonneg _))
    rw [h', one_mul] at a a'
    exact (mul_le_mul a a' (norm_nonneg _) (norm_nonneg _)).trans (bd s)
  have first : ∫ p, coord h σ d κ ν e 0 p * coord h σ d κ ν e k p ∂μ.prod (seqL (NL E)) = d ^ 2 * b e := by
    have ip : Integrable (fun p : (E × Dir E) × (ℕ → E × E) => ⟪e, p.1.1⟫ * ⟪e, (run (Φ h σ d κ ν) p.1 p.2 k).1⟫)
        (μ.prod (seqL (NL E))) := by
      have i0 : Integrable (fun s : E × Dir E => (1 + k * h) * (1 + ‖s.1‖) ^ 2) μ :=
        int_poly ie (by fun_prop) (1 + k * h) (fun s => by rw [Real.norm_of_nonneg (by positivity)]) (by positivity)
      refine (i0.comp_fst (seqL (NL E))).mono' ?_ (.of_forall fun p => ?_)
      · exact ((measurable_const.inner (measurable_fst.comp measurable_fst)).mul
          (measurable_const.inner (measurable_fst.comp (measurable_run measurable_Φ k)))).aestronglyMeasurable
      · rw [norm_mul]
        have a := norm_inner_le_norm (𝕜 := ℝ) e p.1.1
        have a' := (norm_inner_le_norm (𝕜 := ℝ) e (run (Φ h σ d κ ν) p.1 p.2 k).1).trans
          (mul_le_mul_of_nonneg_left (run_radius h0 p.1 p.2 k) (norm_nonneg _))
        rw [he, one_mul] at a a'
        exact (mul_le_mul a a' (norm_nonneg _) (norm_nonneg _)).trans (bd p.1)
    have e1 : ∀ p, coord h σ d κ ν e 0 p * coord h σ d κ ν e k p =
        d ^ 2 * (⟪e, p.1.1⟫ * ⟪e, (run (Φ h σ d κ ν) p.1 p.2 k).1⟫) := fun p => by
      change d * ⟪e, p.1.1⟫ * (d * ⟪e, (run (Φ h σ d κ ν) p.1 p.2 k).1⟫) = _; ring
    simp only [e1]
    rw [integral_const_mul, integral_prod _ ip]
    congr 1
    refine integral_congr_ae (.of_forall fun s => ?_)
    change ∫ ω, ⟪e, s.1⟫ * ⟪e, (run (Φ h σ d κ ν) s ω k).1⟫ ∂seqL (NL E) = _
    rw [integral_const_mul, integral_inner (integrable_run h0 s k)]
    rfl
  -- all directions have the same mean
  have same : ∀ e' : E, ‖e'‖ = 1 → b e' = b e := fun e' h' => by
    obtain ⟨g, hg, -⟩ := exists_refl (a := e') (b := e) (by rw [h', he])
    have t := int_rot inv g (mf e).aestronglyMeasurable
    change _ = b e at t
    rw [← t]
    refine integral_congr_ae (.of_forall fun s => ?_)
    change ⟪e', s.1⟫ * ⟪e', cm h σ d κ ν k s⟫ = ⟪e, g s.1⟫ * ⟪e, cm h σ d κ ν k (rotS g s)⟫
    rw [cm_rot h0, ← hg, g.inner_map_map, g.inner_map_map]
  -- the sum over an orthonormal basis
  let B := stdOrthonormalBasis ℝ E
  have s1 : ∑ i, b (B i) = ∫ s, ⟪s.1, cm h σ d κ ν k s⟫ ∂μ := by
    rw [← integral_finsetSum _ fun i _ => ib (B i) (B.norm_eq_one i)]
    refine integral_congr_ae (.of_forall fun s => ?_)
    change ∑ i, ⟪B i, s.1⟫ * ⟪B i, cm h σ d κ ν k s⟫ = ⟪s.1, cm h σ d κ ν k s⟫
    rw [← B.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  rw [first, ← s1, Finset.sum_congr rfl fun i _ => same (B i) (B.norm_eq_one i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hD]

end one

variable {h σ T R : ℝ}

/-- The autocorrelation of the first component of the stationary limit linear chain. -/
theorem acf_eq (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (hR : 0 < R) (fix : NoisyStep.Fl h σ T (R, 0) = (R, 0)) {Ω : Type*}
    [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {w : ℕ × Fin 2 → Ω → ℝ} (hw : LinChain.Noise w Q) (k : ℕ) :
    LangevinLimit.acf Q w h σ T R (fun x => x) k = (M h σ T R ^ k) 0 0 := by
  have rs := LangevinLimit.root_sq hR
  have st := LimitLinear.stationary h0 hR hσ hT fix
  rw [← rs] at st
  exact (LinChainCorr.corr_chain hw hR zero_le_one rs st k).1

end RTS.IatCorr
