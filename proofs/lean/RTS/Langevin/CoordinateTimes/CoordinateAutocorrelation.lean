import RTS.Langevin.CoordinateTimes.FixedLagCovariances
import RTS.Langevin.CoordinateTimes.AutocorrelationSums
import RTS.Dynamics.LinearLangevin.LinearChainCorrelations

/-!
# Autocorrelations of a coordinate under a rotation-invariant stationary law (paper: `thm:chain-times`)

`coord e k` is the coordinate `x·e` of the chain at time `k`, as a function of the start and of the noise, and `rho μ e k` is
its autocorrelation at lag `k` when the start has the law `μ`. `corr_eq` writes it as `E[X_0·E[X_k | s_0]] / E |X_0|²` for a
stationary law that is invariant under rotations.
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

/-- The autocorrelation of `x·e` at lag `k` when the start has the law `μ`. -/
noncomputable def rho (h σ d κ ν : ℝ) (μ : Measure (E × Dir E)) (e : E) (k : ℕ) : ℝ :=
  Langevin.corr (μ.prod (seqL (NL E))) (coord h σ d κ ν e 0) (coord h σ d κ ν e k)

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

/-- A coordinate has mean zero at every time. -/
theorem coord_mean (inv : Inv μ) (hμ : Stationary h σ d κ ν μ) (e : E) (k : ℕ) :
    ∫ p, coord h σ d κ ν e k p ∂μ.prod (seqL (NL E)) = 0 := by
  have mf : Measurable fun s : E × Dir E => d * ⟪e, s.1⟫ := (measurable_const.inner measurable_fst).const_mul d
  have a := stat_one (N := NL E) measurable_Φ hμ mf.stronglyMeasurable k
  have t := int_rot inv (LinearIsometryEquiv.neg ℝ) mf.aestronglyMeasurable
  have e1 : ∀ s : E × Dir E, d * ⟪e, (rotS (LinearIsometryEquiv.neg ℝ) s).1⟫ = -(d * ⟪e, s.1⟫) := fun s => by
    change d * ⟪e, -s.1⟫ = _
    rw [inner_neg_right]; ring
  simp only [e1, integral_neg] at t
  refine a.trans ?_
  linarith

/-- Covariances do not depend on the time. -/
theorem coord_cov (h0 : 0 < h) (hD : d ^ 2 = Module.finrank ℝ E) (inv : Inv μ) (hμ : Stationary h σ d κ ν μ)
    (ie : Integrable (fun s : E × Dir E => exp (2 * ‖s.1‖)) μ) {e : E} (he : ‖e‖ = 1) (i k : ℕ) :
    cov[coord h σ d κ ν e i, coord h σ d κ ν e (i + k); μ.prod (seqL (NL E))] = ∫ s, ⟪s.1, cm h σ d κ ν k s⟫ ∂μ := by
  have mf : StronglyMeasurable fun q : (E × Dir E) × (E × Dir E) => (d * ⟪e, q.1.1⟫) * (d * ⟪e, q.2.1⟫) :=
    (((measurable_const.inner (measurable_fst.comp measurable_fst)).const_mul d).mul
      ((measurable_const.inner (measurable_fst.comp measurable_snd)).const_mul d)).stronglyMeasurable
  have a := stat_pair (N := NL E) measurable_Φ hμ mf i k
  rw [covariance, coord_mean inv hμ, coord_mean inv hμ, ← cov_id h0 hD inv ie he k]
  simp only [sub_zero]
  exact a

theorem cm_zero (s : E × Dir E) : cm h σ d κ ν 0 s = s.1 := by
  change ∫ _, s.1 ∂seqL (NL E) = s.1
  simp

theorem coord_var (h0 : 0 < h) (hD : d ^ 2 = Module.finrank ℝ E) (inv : Inv μ) (hμ : Stationary h σ d κ ν μ)
    (ie : Integrable (fun s : E × Dir E => exp (2 * ‖s.1‖)) μ) {e : E} (he : ‖e‖ = 1) (i : ℕ) :
    Var[coord h σ d κ ν e i; μ.prod (seqL (NL E))] = ∫ s, ‖s.1‖ ^ 2 ∂μ := by
  rw [← covariance_self (measurable_coord e i).aemeasurable]
  have := coord_cov h0 hD inv hμ ie he i 0
  rw [add_zero] at this
  rw [this]
  exact integral_congr_ae (.of_forall fun s => by simp only [cm_zero, real_inner_self_eq_norm_sq])

/-- **The autocorrelation of a coordinate.** -/
theorem corr_eq (h0 : 0 < h) (hD : d ^ 2 = Module.finrank ℝ E) (inv : Inv μ) (hμ : Stationary h σ d κ ν μ)
    (ie : Integrable (fun s : E × Dir E => exp (2 * ‖s.1‖)) μ) {e : E} (he : ‖e‖ = 1) (k : ℕ) :
    rho h σ d κ ν μ e k = (∫ s, ⟪s.1, cm h σ d κ ν k s⟫ ∂μ) / ∫ s, ‖s.1‖ ^ 2 ∂μ := by
  have c := coord_cov h0 hD inv hμ ie he 0 k
  rw [zero_add] at c
  rw [rho, Langevin.corr, c, coord_var h0 hD inv hμ ie he, coord_var h0 hD inv hμ ie he,
    sqrt_mul_self (integral_nonneg fun _ => by positivity)]

theorem coord_memLp (h0 : 0 < h) (hμ : Stationary h σ d κ ν μ) (ie : Integrable (fun s : E × Dir E => exp (2 * ‖s.1‖)) μ)
    {e : E} (i : ℕ) : MemLp (coord h σ d κ ν e i) 2 (μ.prod (seqL (NL E))) := by
  rw [memLp_two_iff_integrable_sq (measurable_coord e i).aestronglyMeasurable]
  have mf : Measurable fun s : E × Dir E => (d * ⟪e, s.1⟫) ^ 2 :=
    ((measurable_const.inner measurable_fst).const_mul d).pow_const 2
  refine stat_integrable (N := NL E) measurable_Φ hμ mf.stronglyMeasurable (int_poly ie mf.aestronglyMeasurable ((d * ‖e‖) ^ 2)
    (fun s => ?_) (by positivity)) i
  rw [Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have a := abs_real_inner_le_norm e s.1
  calc ⟪e, s.1⟫ ^ 2 = |⟪e, s.1⟫| ^ 2 := (sq_abs _).symm
    _ ≤ (‖e‖ * ‖s.1‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) a 2
    _ = ‖e‖ ^ 2 * ‖s.1‖ ^ 2 := by ring
    _ ≤ ‖e‖ ^ 2 * (1 + ‖s.1‖) ^ 2 := by gcongr; linarith

end one

variable {h σ T R : ℝ}

/-- **The covariance at a fixed lag** tends to `(M^k)₀₀ R`. -/
theorem num_lim (H : Setup h σ T R) (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ D₀ δ : ℝ, 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν →
    D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ →
      Integrable (fun s : E × Dir E => exp (2 * ‖s.1‖)) μ →
      |∫ s, ⟪s.1, cm h σ d κ ν k s⟫ ∂μ - (M h σ T R ^ k) 0 0 * R| ≤ ε := by
  obtain ⟨D₀, δ, δ0, L⟩ := lag H k ε hε
  refine ⟨D₀, δ, δ0, fun E _ _ _ _ _ d κ ν P hd hν μ pμ hμ ie => ?_⟩
  have h0 := H.h0
  have d0 : 0 < d := by linarith [P.d4]
  have kh : 0 ≤ (k : ℝ) * h := by positivity
  have ip : Integrable (fun p : (E × Dir E) × (ℕ → E × E) => ⟪p.1.1, (run (Φ h σ d κ ν) p.1 p.2 k).1⟫)
      (μ.prod (seqL (NL E))) := by
    have i0 : Integrable (fun s : E × Dir E => (1 + k * h) * (1 + ‖s.1‖) ^ 2) μ :=
      int_poly ie (by fun_prop) (1 + k * h) (fun s => by rw [Real.norm_of_nonneg (by positivity)]) (by positivity)
    refine (i0.comp_fst (seqL (NL E))).mono' ?_ (.of_forall fun p => ?_)
    · exact ((measurable_fst.comp measurable_fst).inner
        (measurable_fst.comp (measurable_run measurable_Φ k))).aestronglyMeasurable
    · refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
        ((mul_le_mul_of_nonneg_left (run_radius h0 p.1 p.2 k) (norm_nonneg _)).trans ?_)
      have := norm_nonneg p.1.1
      nlinarith [mul_nonneg kh this, mul_nonneg kh (sq_nonneg ‖p.1.1‖)]
  have e : ∫ s, ⟪s.1, cm h σ d κ ν k s⟫ ∂μ = ∫ p, ⟪p.1.1, (run (Φ h σ d κ ν) p.1 p.2 k).1⟫ ∂μ.prod (seqL (NL E)) := by
    rw [integral_prod _ ip]
    refine integral_congr_ae (.of_forall fun s => ?_)
    exact (integral_inner (integrable_run h0 s k) s.1).symm
  have c : (M h σ T R ^ k) 0 0 * R = ∫ _, (M h σ T R ^ k) 0 0 * R ∂μ.prod (seqL (NL E)) := by simp
  rw [e, c, ← integral_sub ip (integrable_const _), ← Real.norm_eq_abs]
  refine norm_int_le hε.le ((lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_).trans (L E d κ ν P hd hν μ pμ hμ))
  have t := norm_le_pi_norm (d⁻¹ • co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 k) - (M h σ T R ^ k) *ᵥ ![R, 0]) 0
  refine le_trans (le_of_eq ?_) t
  congr 1
  change _ = d⁻¹ * (d * ⟪p.1.1, (run (Φ h σ d κ ν) p.1 p.2 k).1⟫) - ((M h σ T R ^ k) *ᵥ ![R, 0]) 0
  rw [inv_mul_cancel_left₀ d0.ne']
  simp [mulVec, dotProduct, Fin.sum_univ_two]

set_option maxHeartbeats 1000000 in
/-- **Geometric decay of the autocorrelations of a coordinate**, uniformly in the dimension, and the variance of the mean of `K`
records. -/
theorem autocorr (H : Setup h σ T R) : ∃ D₀ δ C θ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧ ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν →
    D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → (∀ (k : ℕ) (s : E × Dir E), ‖cm h σ d κ ν k s‖ ≤ C * θ ^ k * exp ‖s.1‖) ∧
      ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ → Inv μ → ∀ e : E, ‖e‖ = 1 →
        0 < Var[coord h σ d κ ν e 0; μ.prod (seqL (NL E))] ∧ rho h σ d κ ν μ e 0 = 1 ∧
        (∀ k, |rho h σ d κ ν μ e k| ≤ C * θ ^ k) ∧ ∀ K : ℕ, K ≠ 0 →
          |K * Var[fun p => (K : ℝ)⁻¹ * ∑ i ∈ Finset.range K, coord h σ d κ ν e i p; μ.prod (seqL (NL E))] /
            Var[coord h σ d κ ν e 0; μ.prod (seqL (NL E))] - LangevinLimit.iat (rho h σ d κ ν μ e)| ≤ C / K := by
  obtain ⟨D1, δ1, C, θ, δ10, C0, θ0, θ1, dec⟩ := decay H.h0 H.hσ H.hT H.hR H.fix H.half
  obtain ⟨B, D2, HB⟩ := H.exp 2 two_pos
  have R0 := H.hR
  obtain ⟨D3, δ3, δ30, L0⟩ := num_lim H 0 (show 0 < R / 2 by positivity)
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = C * |B| / (R / 2) := ⟨_, rfl⟩
  have C10 : 0 ≤ C1 := by rw [hC1]; positivity
  have t1 : 0 < 1 - θ := by linarith
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = 2 * C1 / (1 - θ) ^ 2 := ⟨_, rfl⟩
  have C20 : 0 ≤ C2 := by rw [hC2]; positivity
  refine ⟨max D1 (max D2 D3), min δ1 δ3, max C (max C1 C2), θ, lt_min δ10 δ30, C0.trans (le_max_left _ _), θ0, θ1,
    fun E _ _ _ _ _ d κ ν P hd hν => ?_⟩
  simp only [max_le_iff] at hd
  simp only [le_min_iff] at hν
  have dc := dec E d κ ν P hd.1 hν.1
  refine ⟨fun k s => (dc k s).trans ?_, fun μ pμ hμ inv e he => ?_⟩
  · have := le_max_left C (max C1 C2)
    gcongr
  obtain ⟨ie, iB⟩ := int_exp (HB E d κ ν P hd.2.1 μ pμ hμ)
  have V1 := L0 E d κ ν P hd.2.2 hν.2 μ pμ hμ ie
  obtain ⟨V, hV⟩ : ∃ V, V = ∫ s, ‖s.1‖ ^ 2 ∂μ := ⟨_, rfl⟩
  have eV : ∫ s, ⟪s.1, cm h σ d κ ν 0 s⟫ ∂μ = V := by
    rw [hV]; exact integral_congr_ae (.of_forall fun s => by simp only [cm_zero, real_inner_self_eq_norm_sq])
  rw [eV, pow_zero, one_apply_eq, one_mul] at V1
  have V0 : R / 2 ≤ V := by linarith [(abs_le.mp V1).1]
  have Vp : 0 < V := by linarith
  have var := fun i => coord_var (e := e) H.h0 P.hD inv hμ ie he i
  have co := fun k => corr_eq (e := e) H.h0 P.hD inv hμ ie he k
  simp only [← hV] at var co
  have bd : ∀ k, |rho h σ d κ ν μ e k| ≤ C1 * θ ^ k := fun k => by
    rw [co, abs_div, abs_of_pos Vp]
    have num : |∫ s, ⟪s.1, cm h σ d κ ν k s⟫ ∂μ| ≤ C * θ ^ k * |B| := by
      rw [← Real.norm_eq_abs]
      have pt : ∀ s : E × Dir E, ‖⟪s.1, cm h σ d κ ν k s⟫‖ ≤ C * θ ^ k * exp (2 * ‖s.1‖) := fun s => by
        have a := norm_nonneg s.1
        have a1 : ‖s.1‖ ≤ exp ‖s.1‖ := by linarith [add_one_le_exp ‖s.1‖]
        refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
          ((mul_le_mul a1 (dc k s) (norm_nonneg _) (exp_pos _).le).trans (le_of_eq ?_))
        rw [two_mul, exp_add]; ring
      refine (norm_integral_le_of_norm_le (ie.const_mul _) (.of_forall pt)).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left iB (by positivity)
    calc _ ≤ C * θ ^ k * |B| / V := div_le_div_of_nonneg_right num Vp.le
      _ ≤ C * θ ^ k * |B| / (R / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) V0
      _ = _ := by rw [hC1]; ring
  have r0 : rho h σ d κ ν μ e 0 = 1 := by rw [co, eV, div_self Vp.ne']
  have m1 : C1 ≤ max C (max C1 C2) := (le_max_left _ _).trans (le_max_right _ _)
  have m2 : C2 ≤ max C (max C1 C2) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨by rw [var]; exact Vp, r0, fun k => (bd k).trans (by gcongr), fun K hK => ?_⟩
  have st : ∀ i k, cov[coord h σ d κ ν e i, coord h σ d κ ν e (i + k); μ.prod (seqL (NL E))] = V * rho h σ d κ ν μ e k :=
    fun i k => by rw [coord_cov H.h0 P.hD inv hμ ie he, co, mul_div_cancel₀ _ Vp.ne']
  have q := IatMean.var_mean (fun i => coord_memLp (e := e) H.h0 hμ ie i) Vp st r0 θ1 θ0.le C10 bd hK
  rw [var 0]
  refine q.trans ?_
  rw [← hC2]
  have K0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  gcongr

/-- **The autocorrelation at a fixed lag** tends to that of the limit linear chain. -/
theorem rho_lim (H : Setup h σ T R) (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ D₀ δ : ℝ, 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν →
    D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ → Inv μ →
      ∀ e : E, ‖e‖ = 1 → |rho h σ d κ ν μ e k - (M h σ T R ^ k) 0 0| ≤ ε := by
  have R0 := H.hR
  obtain ⟨m, hm⟩ : ∃ m, m = (M h σ T R ^ k) 0 0 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = min (R / 2) (ε * (R / 2) / (1 + |m|)) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; exact lt_min (by positivity) (by positivity)
  have η1 : η ≤ R / 2 := by rw [hη]; exact min_le_left _ _
  have η2 : η * (1 + |m|) ≤ ε * (R / 2) := by
    have := min_le_right (R / 2) (ε * (R / 2) / (1 + |m|))
    rwa [← hη, le_div_iff₀ (by positivity)] at this
  obtain ⟨B, D2, HB⟩ := H.exp 2 two_pos
  obtain ⟨D3, δ3, δ30, L0⟩ := num_lim H 0 η0
  obtain ⟨D4, δ4, δ40, L1⟩ := num_lim H k η0
  refine ⟨max D2 (max D3 D4), min δ3 δ4, lt_min δ30 δ40, fun E _ _ _ _ _ d κ ν P hd hν μ pμ hμ inv e he => ?_⟩
  simp only [max_le_iff] at hd
  simp only [le_min_iff] at hν
  obtain ⟨ie, -⟩ := int_exp (HB E d κ ν P hd.1 μ pμ hμ)
  have V1 := L0 E d κ ν P hd.2.1 hν.1 μ pμ hμ ie
  have N1 := L1 E d κ ν P hd.2.2 hν.2 μ pμ hμ ie
  obtain ⟨V, hV⟩ : ∃ V, V = ∫ s, ‖s.1‖ ^ 2 ∂μ := ⟨_, rfl⟩
  have eV : ∫ s, ⟪s.1, cm h σ d κ ν 0 s⟫ ∂μ = V := by
    rw [hV]; exact integral_congr_ae (.of_forall fun s => by simp only [cm_zero, real_inner_self_eq_norm_sq])
  rw [eV, pow_zero, one_apply_eq, one_mul] at V1
  have V0 : R / 2 ≤ V := by linarith [(abs_le.mp V1).1]
  have Vp : 0 < V := by linarith
  rw [← hm] at N1 ⊢
  rw [corr_eq H.h0 P.hD inv hμ ie he, ← hV]
  obtain ⟨n, hn⟩ : ∃ n, n = ∫ s, ⟪s.1, cm h σ d κ ν k s⟫ ∂μ := ⟨_, rfl⟩
  rw [← hn] at N1 ⊢
  rw [div_sub' Vp.ne', abs_div, abs_of_pos Vp, div_le_iff₀ Vp]
  calc |n - V * m| = |(n - m * R) + -((V - R) * m)| := by congr 1; ring
    _ ≤ |n - m * R| + |V - R| * |m| := by refine (abs_add_le _ _).trans (le_of_eq ?_); rw [abs_neg, abs_mul]
    _ ≤ η + η * |m| := add_le_add N1 (mul_le_mul_of_nonneg_right V1 (abs_nonneg _))
    _ = η * (1 + |m|) := by ring
    _ ≤ ε * (R / 2) := η2
    _ ≤ ε * V := mul_le_mul_of_nonneg_left V0 hε.le

/-- Finitely many lags. -/
theorem rho_lims (H : Setup h σ T R) (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ D₀ δ : ℝ, 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν →
    D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ → Inv μ →
      ∀ e : E, ‖e‖ = 1 → ∀ k < n, |rho h σ d κ ν μ e k - (M h σ T R ^ k) 0 0| ≤ ε := by
  induction n with
  | zero => exact ⟨0, 1, one_pos, fun E _ _ _ _ _ d κ ν _ _ _ μ _ _ _ e _ k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    obtain ⟨D1, δ1, δ10, H1⟩ := ih
    obtain ⟨D2, δ2, δ20, H2⟩ := rho_lim H n hε
    refine ⟨max D1 D2, min δ1 δ2, lt_min δ10 δ20, fun E _ _ _ _ _ d κ ν P hd hν μ pμ hμ inv e he k hk => ?_⟩
    simp only [max_le_iff] at hd
    simp only [le_min_iff] at hν
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with l | rfl
    · exact H1 E d κ ν P hd.1 hν.1 μ pμ hμ inv e he k l
    · exact H2 E d κ ν P hd.2 hν.2 μ pμ hμ inv e he

/-- **The integrated autocorrelation time of a coordinate** tends to that of the limit linear chain. -/
theorem iat_lim (H : Setup h σ T R) {ε : ℝ} (hε : 0 < ε) : ∃ D₀ δ : ℝ, 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν →
    D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ → Inv μ →
      ∀ e : E, ‖e‖ = 1 → |LangevinLimit.iat (rho h σ d κ ν μ e) - LangevinLimit.iat fun k => (M h σ T R ^ k) 0 0| ≤ ε := by
  obtain ⟨D1, δ1, C, θ, δ10, C0, θ0, θ1, A⟩ := autocorr H
  obtain ⟨r, r1, r0, C', HC'⟩ := LinChainCorr.entry_bound (CoordStable.stable H.h0 H.hR H.hσ H.hT H.fix)
  have q1 : max θ r < 1 := max_lt θ1 r1
  have q0 : 0 ≤ max θ r := θ0.le.trans (le_max_left _ _)
  have c0 : 0 ≤ max C |C'| := C0.trans (le_max_left _ _)
  obtain ⟨n, δ, δ0, cl⟩ := IatMean.iat_close q1 q0 c0 hε
  obtain ⟨D2, δ2, δ20, L⟩ := rho_lims H n δ0
  refine ⟨max D1 D2, min δ1 δ2, lt_min δ10 δ20, fun E _ _ _ _ _ d κ ν P hd hν μ pμ hμ inv e he => ?_⟩
  simp only [max_le_iff] at hd
  simp only [le_min_iff] at hν
  refine cl _ _ (fun k => ?_) (fun k => ?_) (L E d κ ν P hd.2 hν.2 μ pμ hμ inv e he)
  · refine (((A E d κ ν P hd.1 hν.1).2 μ pμ hμ inv e he).2.2.1 k).trans ?_
    exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ θ0.le (le_max_left _ _) k) (by positivity) c0
  · refine (HC' k 0 0).trans ?_
    exact mul_le_mul ((le_abs_self _).trans (le_max_right _ _)) (pow_le_pow_left₀ r0.le (le_max_right _ _) k) (by positivity) c0

/-- The autocorrelation of the first component of the stationary limit linear chain. -/
theorem acf_eq (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (hR : 0 < R) (fix : NoisyStep.Fl h σ T (R, 0) = (R, 0)) {Ω : Type*}
    [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {w : ℕ × Fin 2 → Ω → ℝ} (hw : LinChain.Noise w Q) (k : ℕ) :
    LangevinLimit.acf Q w h σ T R (fun x => x) k = (M h σ T R ^ k) 0 0 := by
  have rs := LangevinLimit.root_sq hR
  have st := LimitLinear.stationary h0 hR hσ hT fix
  rw [← rs] at st
  exact (LinChainCorr.corr_chain hw hR zero_le_one rs st k).1

end RTS.IatCorr
