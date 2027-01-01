import RTS.Paper.Thermostat.Coefficient
import RTS.Paper.Thermostat.EpochHeat
import RTS.Accuracy.Epochs.SameCoefficientInside

/-!
# The bias on shuffled epochs: definitions, and the chains of the archive (for `prop:epochs`)

The theorems are in `Epochs.lean`. Three definitions in this file occur in their statements: `BiasFirst` says that a bias is `h c + O(h²)`,
`batchHeat` is the number `(1/2) E[(Σ v) · ∇_v φ]`, and `errorDrift` is the vector `(1/N) ∑ (ζ_i · ∇) ζ_i`. The remaining lemmas say that
the epochs of the paper are those of the archive, with the undamped kick (`plain_epoch`, `plain_stage`) and with Algorithm 1
(`friction_epoch`, `friction_stage`), and that independent batches are the chain of `plain_kernel`. `SmoothSetting.shuffled_field` and
`SmoothSetting.heat_eq` write the coefficients of the archive with the definitions above, and the means in them exist
(`SmoothSetting.heat_integrable` for `batchHeat`).
-/

open MeasureTheory Measure ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.Paper.Thermostat

/-- **The mean of `f` under `μ h` is `E_π f + h c + O(h²)`**, for all `h ≤ h₁`. -/
def BiasFirst {E : Type*} [MeasurableSpace E] (μ : ℝ → Measure (State E)) (h₁ : ℝ) (π : Measure E) (f : E → ℝ) (c : ℝ) : Prop :=
  ∃ C : ℝ, ∀ h, 0 < h → h ≤ h₁ → Integrable (fun z => f z.1) (μ h) ∧ |∫ z, f z.1 ∂μ h - (∫ x, f x ∂π + h * c)| ≤ C * h ^ 2

/-- **The heat of the batches**: `(1/2) E[(Σ v) · ∇_v φ]` over `(x, v) ~ π ⊗ N(0, I)`, where `Σ(x) = Σ₁(x) / B` is the covariance matrix of the error
of a batch of independent draws. -/
noncomputable def batchHeat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {ι : Type*} [MeasurableSpace ι] (J : Type*) [Fintype J] (L : E → ℝ) (p : Measure ι) (g : ι → E → E) (φ : State E → ℝ) : ℝ :=
  1 / 2 * ∫ z, ⟪velocityGradient φ z, batchCov J p g z.1 z.2⟫ ∂(posterior L).prod (stdGaussian E)

/-- **The mean over the observations** of the derivative `(ζ_i · ∇) ζ_i` of the error of the observation `i` along itself. It is zero if the errors
do not depend on the position. -/
noncomputable def errorDrift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (L : E → ℝ) (g : ι → E → E) (x : E) : E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, fderiv ℝ (fun y => g i y - score L y) x (g i x - score L x)

/-! ### These chains are those of the archive -/

section Bridge

open EpoWord (wk mx)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- If the means of `f` under two families of distributions differ by `O(h³)`, they have the same coefficient of `h²`. -/
theorem BiasSecond.move [MeasurableSpace E] {μ ν : ℝ → Measure (State E)} {h₁ : ℝ} {π : Measure E} {f : E → ℝ} {b D : ℝ}
    (H : BiasSecond μ h₁ π f b) (near : ∀ h, 0 < h → h ≤ h₁ → Integrable (fun z => f z.1) (ν h) ∧
      |∫ z, f z.1 ∂ν h - ∫ z, f z.1 ∂μ h| ≤ D * h ^ 3) : BiasSecond ν h₁ π f b := by
  obtain ⟨C, hC⟩ := H
  refine ⟨C + D, fun h a a' => ⟨(near h a a').1, ?_⟩⟩
  have t := abs_add_le (∫ z, f z.1 ∂ν h - ∫ z, f z.1 ∂μ h) (∫ z, f z.1 ∂μ h - (∫ x, f x ∂π + h ^ 2 * b))
  rw [sub_add_sub_cancel] at t
  linarith [(hC h a a').2, (near h a a').2]

omit [InnerProductSpace ℝ E] in
/-- If the means of `f` under two families of distributions differ by `O(h²)`, they have the same coefficient of `h`. -/
theorem BiasFirst.move [MeasurableSpace E] {μ ν : ℝ → Measure (State E)} {h₁ : ℝ} {π : Measure E} {f : E → ℝ} {b D : ℝ}
    (H : BiasFirst μ h₁ π f b) (near : ∀ h, 0 < h → h ≤ h₁ → Integrable (fun z => f z.1) (ν h) ∧
      |∫ z, f z.1 ∂ν h - ∫ z, f z.1 ∂μ h| ≤ D * h ^ 2) : BiasFirst ν h₁ π f b := by
  obtain ⟨C, hC⟩ := H
  refine ⟨C + D, fun h a a' => ⟨(near h a a').1, ?_⟩⟩
  have t := abs_add_le (∫ z, f z.1 ∂ν h - ∫ z, f z.1 ∂μ h) (∫ z, f z.1 ∂μ h - (∫ x, f x ∂π + h * b))
  rw [sub_add_sub_cancel] at t
  linarith [(hC h a a').2, (near h a a').2]

omit [InnerProductSpace ℝ E] in
theorem BiasSecond.mono [MeasurableSpace E] {μ : ℝ → Measure (State E)} {h₁ h₂ : ℝ} {π : Measure E} {f : E → ℝ} {b : ℝ}
    (H : BiasSecond μ h₁ π f b) (le : h₂ ≤ h₁) : BiasSecond μ h₂ π f b := let ⟨C, hC⟩ := H; ⟨C, fun h a a' => hC h a (a'.trans le)⟩

omit [InnerProductSpace ℝ E] in
theorem BiasFirst.mono [MeasurableSpace E] {μ : ℝ → Measure (State E)} {h₁ h₂ : ℝ} {π : Measure E} {f : E → ℝ} {b : ℝ}
    (H : BiasFirst μ h₁ π f b) (le : h₂ ≤ h₁) : BiasFirst μ h₂ π f b := let ⟨C, hC⟩ := H; ⟨C, fun h a a' => hC h a (a'.trans le)⟩

omit [InnerProductSpace ℝ E] in
theorem biasFirst_of_order [MeasurableSpace E] {U : Type*} [MeasurableSpace U] {ρ : Measure U} [IsProbabilityMeasure ρ]
    {T : ℝ → State E → U → State E} (mT : ∀ h, Measurable fun q : State E × U => T h q.1 q.2) {k : ℝ → Kernel (State E) (State E)}
    (hk : ∀ h z, k h z = ρ.map (T h z)) {h₁ : ℝ} {μ : ℝ → Measure (State E)} (hμ : ∀ h, 0 < h → h ≤ h₁ → OnlyStationary (T h) ρ (μ h))
    {π : Measure E} {f : E → ℝ} {c b : ℝ} (O : EpoMain.Order12 {0} π k h₁ f c b) : BiasFirst μ h₁ π f c := by
  obtain ⟨D, D0, H⟩ := O
  refine ⟨D * h₁ + |b|, fun h a a' => ?_⟩
  obtain ⟨i, e⟩ := H h a a' (μ h) (hμ h a a').1 ((hμ h a a').stat (mT h) (hk h))
  refine ⟨i, ?_⟩
  have t : ∫ z, f z.1 ∂μ h - (∫ x, f x ∂π + h * c) = (∫ z, f z.1 ∂μ h - (∫ x, f x ∂π + h * c + h ^ 2 * b)) + h ^ 2 * b := by ring
  have b' : |h ^ 2 * b| = h ^ 2 * |b| := by rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
  have d : D * h ^ 3 ≤ D * h₁ * h ^ 2 := by
    calc D * h ^ 3 = D * h ^ 2 * h := by ring
      _ ≤ D * h ^ 2 * h₁ := mul_le_mul_of_nonneg_left a' (mul_nonneg D0 (sq_nonneg h))
      _ = _ := by ring
  rw [t]
  refine (abs_add_le _ _).trans ?_
  rw [b', add_mul]
  linarith

/-- For the standard normal target, the means of `u · x` and `(u · x)²` give the variance of `u · x`. -/
theorem variance_first [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : ℝ → Measure (State E)} {h₁ : ℝ}
    (pr : ∀ h, 0 < h → h ≤ h₁ → IsProbabilityMeasure (μ h)) {u : E} {c c₁ : ℝ} (m2 : ∫ x, ⟪u, x⟫ ^ 2 ∂stdGaussian E = 1)
    (sq : BiasFirst μ h₁ (stdGaussian E) (fun x => ⟪u, x⟫ ^ 2) c) (lin : BiasFirst μ h₁ (stdGaussian E) (fun x => ⟪u, x⟫) c₁) :
    ∃ C : ℝ, ∀ h, 0 < h → h ≤ h₁ → |Var[fun z : State E => ⟪u, z.1⟫; μ h] - (1 + h * c)| ≤ C * h ^ 2 := by
  obtain ⟨C₂, H₂⟩ := sq
  obtain ⟨C₁, H₁⟩ := lin
  have m1 : ∫ x, ⟪u, x⟫ ∂stdGaussian E = 0 := integral_strongDual_stdGaussian (innerSL ℝ u)
  obtain ⟨K, hK⟩ : ∃ K, K = |c₁| + C₁ * h₁ := ⟨_, rfl⟩
  refine ⟨C₂ + K ^ 2, fun h a b => ?_⟩
  have := pr h a b
  obtain ⟨i2, e2⟩ := H₂ h a b
  obtain ⟨i1, e1⟩ := H₁ h a b
  have v := variance_eq_sub ((memLp_two_iff_integrable_sq i1.aestronglyMeasurable).mpr i2)
  simp only [Pi.pow_apply] at v
  rw [v]
  rw [m1, zero_add] at e1
  rw [m2] at e2
  generalize ∫ z : State E, ⟪u, z.1⟫ ^ 2 ∂μ h = A at e2 ⊢
  generalize ∫ z : State E, ⟪u, z.1⟫ ∂μ h = M at e1 ⊢
  have C0 : 0 ≤ C₁ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans e1) (by positivity)
  have bM : |M| ≤ K * h := by
    have t : M = (M - h * c₁) + h * c₁ := by ring
    have q : C₁ * h ^ 2 ≤ C₁ * h₁ * h := by
      calc C₁ * h ^ 2 = C₁ * h * h := by ring
        _ ≤ C₁ * h * h₁ := mul_le_mul_of_nonneg_left b (mul_nonneg C0 a.le)
        _ = _ := by ring
    rw [t]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos a, hK, add_mul]
    linarith
  have sM : M ^ 2 ≤ (K * h) ^ 2 := by rw [← sq_abs M]; exact pow_le_pow_left₀ (abs_nonneg _) bM 2
  have k : (C₂ + K ^ 2) * h ^ 2 = C₂ * h ^ 2 + (K * h) ^ 2 := by ring
  obtain ⟨l, r⟩ := abs_le.mp e2
  have s0 := sq_nonneg M
  rw [k, abs_le]
  constructor <;> linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {J ι : Type*} [Fintype J] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {p : Measure ι} {L : E → ℝ} {g : ι → E → E} {m : ℕ}

omit [Fintype ι] [MeasurableSingletonClass ι] in
theorem SmoothSetting.target (A : SmoothSetting L p g) {γ : ℝ} (hγ : 0 < γ) :
    EpoMain.Target (fun z : E × E => ‖z‖ ^ 2) {0} (posterior L) (score L) γ := by
  obtain ⟨S, hs⟩ := A.force
  obtain ⟨α, ζ, α0, inw⟩ := A.inward
  exact EpoMain.target_space hγ A.smooth (grad_score L) hs α0 inw

omit [MeasurableSpace E] [BorelSpace E] in
theorem SmoothSetting.continuous_error (A : SmoothSetting L p g) (i : ι) : Continuous fun x => g i x - score L x := (A.errors i).1.continuous

omit [MeasurableSpace E] [BorelSpace E] [Fintype ι] [MeasurableSingletonClass ι] in
theorem SmoothSetting.split (_ : SmoothSetting L p g) (i : ι) (x : E) : g i x = score L x + (g i x - score L x) := (add_sub_cancel _ _).symm

omit [MeasurableSpace E] [BorelSpace E] in
theorem SmoothSetting.sum_zero [IsProbabilityMeasure p] (A : SmoothSetting L p g) (uniform : ∀ i, p.real {i} = 1 / Fintype.card ι) (x : E) :
    ∑ i, (g i x - score L x) = 0 := by
  have z := A.mean_zero x
  have : Nonempty ι := nonempty_of_isProbabilityMeasure p
  simp only [uniform, ← smul_sum] at z
  exact (smul_eq_zero.mp z).resolve_left (one_div_ne_zero (by exact_mod_cast Fintype.card_ne_zero))

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace E] [BorelSpace E] in
/-- A bounded smooth field of the position, as a field of the state. -/
theorem bounded_field {ξ : E → E} (h : CutSharp.BD ξ) : StepExpansion.SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => ξ z.1 := by
  refine ⟨h.1.comp contDiff_fst, fun k θ θ0 => ?_⟩
  choose C hC using h.2
  refine ⟨∑ i ∈ range (k + 1), |C i|, sum_nonneg fun _ _ => abs_nonneg _, fun z => ?_⟩
  rw [abs_of_nonneg (DerivNorm.dn_nonneg _ _ _)]
  calc _ ≤ ∑ i ∈ range (k + 1), |C i| := sum_le_sum fun i _ =>
        (BlkGeom.it_lift (ContinuousLinearMap.fst ℝ E E) (ContinuousLinearMap.norm_fst_le ℝ E E) h.1 i z).trans
          ((hC i _).trans (le_abs_self _))
    _ ≤ _ := le_mul_of_one_le_right (sum_nonneg fun _ _ => abs_nonneg _) (Real.one_le_exp (by positivity))

/-- The coefficient of the undamped kick on shuffled data, in the notation of this file. The mean in it exists. -/
theorem SmoothSetting.shuffled_field [IsProbabilityMeasure p] [DecidableEq ι] (A : SmoothSetting L p g) {γ : ℝ} (hγ : 0 < γ) {φ : State E → ℝ}
    (hφ : SlowGrowth φ) (c : ℝ) :
    Integrable (fun z => ⟪velocityGradient φ z, fullField L z - c • errorDrift L g z.1⟫) ((posterior L).prod (stdGaussian E)) ∧
    -∫ z, MinibatchBias.T0 (score L) γ φ z ∂(posterior L).prod (stdGaussian E) +
        ∫ z, fderiv ℝ φ z (0, c • EpoShuffle.dslf (fun i x => g i x - score L x) z.1) ∂(posterior L).prod (stdGaussian E) =
      -∫ z, ⟪velocityGradient φ z, fullField L z - c • errorDrift L g z.1⟫ ∂(posterior L).prod (stdGaussian E) := by
  obtain ⟨i₀, e₀⟩ := full_mean A hγ hφ
  obtain ⟨S, hs⟩ := A.force
  obtain ⟨α, ζ, α0, inw⟩ := A.inward
  have P := GrowTheorem.prd_space one_pos A.smooth (grad_score L) hs α0 inw
  have V0 : ∀ z : E × E, 0 ≤ ‖z‖ ^ 2 := fun _ => sq_nonneg _
  have eg : ∀ z, velocityGradient φ z = ExplGrad.gv φ z := velocityGradient_eq hφ.1
  have sd : StepExpansion.SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => c • errorDrift L g z.1 :=
    ((StepExpansion.SC.sum univ V0 fun i _ => StepSplitting.SC.app (ExplFull.SC_pos V0 (bounded_field (A.errors i))
      ((A.errors i).1.differentiable (by simp))) (bounded_field (A.errors i))).smul _).smul _
  have i₁ := P.int _ (ExplGrad.SC_inner V0 (ExplGrad.SC_gv V0 (slowGrowth_iff.mp hφ).1) sd)
  have e : ∀ z : State E, fderiv ℝ φ z (0, c • EpoShuffle.dslf (fun i x => g i x - score L x) z.1) =
      ⟪ExplGrad.gv φ z, c • errorDrift L g z.1⟫ := fun z => by rw [ExplGrad.gv_inner]; rfl
  rw [e₀]
  simp only [eg] at i₀ ⊢
  simp only [e, inner_sub_right]
  exact ⟨i₀.sub i₁, by rw [integral_sub i₀ i₁]; ring⟩

/-- The mean in the definition of `batchHeat` exists. -/
theorem SmoothSetting.heat_integrable [IsProbabilityMeasure p] (A : SmoothSetting L p g) {φ : State E → ℝ} (hφ : SlowGrowth φ) :
    Integrable (fun z => ⟪velocityGradient φ z, batchCov J p g z.1 z.2⟫) ((posterior L).prod (stdGaussian E)) := by
  obtain ⟨S, hs⟩ := A.force
  obtain ⟨α, ζ, α0, inw⟩ := A.inward
  have P := GrowTheorem.prd_space one_pos A.smooth (grad_score L) hs α0 inw
  have V0 : ∀ z : E × E, 0 ≤ ‖z‖ ^ 2 := fun _ => sq_nonneg _
  have eg : ∀ z, velocityGradient φ z = ExplGrad.gv φ z := velocityGradient_eq hφ.1
  have sd : StepExpansion.SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => batchCov J p g z.1 z.2 := by
    have k := (StepExpansion.SC.sum univ V0 fun i _ => (ExplNoise.SC_smul V0 (ExplGrad.SC_inner V0 (bounded_field (A.errors i))
      (StepSplitting.SC_snd ExplSize.quadN)) (bounded_field (A.errors i))).smul (p.real {i})).smul (2 * Fintype.card J : ℝ)⁻¹
    refine cast (congrArg _ (funext fun z => ?_)) k
    rw [batchCov, cov_errors A.mean_zero, _root_.smul_apply, BatchVar.Cv_apply]
  simp only [eg]
  exact P.int _ (ExplGrad.SC_inner V0 (ExplGrad.SC_gv V0 (slowGrowth_iff.mp hφ).1) sd)

/-- The coefficient of Algorithm 1 on shuffled data, in the notation of this file. -/
theorem SmoothSetting.heat_eq [IsProbabilityMeasure p] (A : SmoothSetting L p g) (uniform : ∀ i, p.real {i} = 1 / Fintype.card ι)
    {φ : State E → ℝ} (hφ : SlowGrowth φ) {c : ℝ} : 1 / 2 * c * ∫ z, fderiv ℝ φ z (0, (2 * Fintype.card J : ℝ)⁻¹ •
        BatchVar.Cv (BatchNoReplace.un ι) (fun i => g i z.1 - score L z.1) z.2) ∂(posterior L).prod (stdGaussian E) = c * batchHeat J L p g φ := by
  have eg : ∀ z, velocityGradient φ z = ExplGrad.gv φ z := velocityGradient_eq hφ.1
  have w : (fun i => p.real {i}) = BatchNoReplace.un ι := funext fun i => by rw [uniform, one_div]; rfl
  have e : ∀ z : State E, fderiv ℝ φ z (0, (2 * Fintype.card J : ℝ)⁻¹ • BatchVar.Cv (BatchNoReplace.un ι) (fun i => g i z.1 - score L z.1) z.2) =
      ⟪velocityGradient φ z, batchCov J p g z.1 z.2⟫ := fun z => by
    rw [eg, ExplGrad.gv_inner, batchCov, cov_errors A.mean_zero, w]; rfl
  simp only [e, batchHeat]
  ring

/-- The variance of the error of a batch along `u`. -/
theorem batch_variance [DecidableEq J] [IsProbabilityMeasure p] (hB : 2 ≤ Fintype.card J) {ζ : ι → E} (mean0 : ∑ i, p.real {i} • ζ i = 0) (u : E) :
    ∑ b : (J → ι) × (J → ι), (batchLaw J p).real {b} * ⟪CutSharp.nv (BatchVar.av ζ) b, u⟫ ^ 2 =
      ⟪u, covMatrix p ζ u⟫ / (2 * Fintype.card J) := by
  have w0 : ∀ i, 0 ≤ p.real {i} := fun _ => measureReal_nonneg
  have T := (CutSharp.half_batch (J := J) (h := 1) w0 (weights_sum (p := p)) mean0 hB).noise_cov u
  have k := CutSharp.half_cov (J := J) (h := 1) w0 (weights_sum (p := p)) mean0 hB u
  have e := T.trans k
  simp only [one_mul, one_pow] at e
  have c : ⟪u, covMatrix p ζ u⟫ = ⟪BatchVar.Cv (fun i => p.real {i}) ζ u, u⟫ := by rw [cov_form mean0, BatchVar.Cv_form]
  have l : ∀ b : (J → ι) × (J → ι), (batchLaw J p).real {b} * ⟪CutSharp.nv (BatchVar.av ζ) b, u⟫ ^ 2 =
      CutSharp.pp (BatchVar.pr fun i => p.real {i}) b * ⟪u, CutSharp.nv (BatchVar.av ζ) b⟫ ^ 2 := fun b => by
    rw [batch_prob, real_inner_comm]
  simp only [l]
  rw [e, c, real_inner_smul_left]
  ring

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- One step of Algorithm 1 in the archive. -/
theorem step_mv (hB : 2 ≤ Fintype.card J) {s : E → E} {ξ g : ι → E → E} (hg : ∀ i x, g i x = s x + ξ i x) (h γ : ℝ)
    (b : (J → ι) × (J → ι)) (z : State E) (ζ : E) :
    step h γ g z (b, ζ) = KineticRefresh.mv (ChainStep.GG s (EpoData.nA ξ) (EpoData.KA (3 / 2) ξ) h b z) (RefreshExpansion.ca γ h)
      (RefreshExpansion.cs γ h) ζ := by
  classical
  have ne : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have e : g = fun i y => s y + ξ i y := funext fun i => funext fun y => hg i y
  rw [step_eq, e]
  exact CutSharp.algo2_step hB s h γ b z.1 z.2 ζ

variable [DecidableEq J] [DecidableEq ι]

omit [DecidableEq J] [DecidableEq ι] [Fintype ι] in
theorem plain_msr {s : E → E} (cs : Continuous s) {ξ : ι → E → E} (cξ : ∀ i, Continuous (ξ i)) :
    GrowKernel.Msr s (fun (b : J ⊕ J → ι) x => BatchVar.av (fun d => ξ d x) b) (fun (_ : J ⊕ J → ι) (_ : E) => (1 : E →L[ℝ] E)) :=
  ⟨cs.measurable, fun b => ((continuous_finsetSum _ fun j _ => cξ (b j)).const_smul ((Fintype.card (J ⊕ J) : ℝ)⁻¹)).measurable,
    fun _ => measurable_snd⟩

omit [DecidableEq J] [DecidableEq ι] in
/-- One step of Algorithm 1 with a fixed batch is measurable. -/
theorem step_batch {g : ι → E → E} (cg : ∀ i, Continuous (g i)) (h γ : ℝ) (b : (J → ι) × (J → ι)) :
    Measurable fun q : State E × E => step h γ g q.1 (b, q.2) :=
  (step_measurable (fun i => (cg i).measurable) h γ).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

/-- **The epochs with the undamped kick** in the archive, for any distribution `q` of the order. -/
theorem plain_epoch [Nonempty J] (q : Measure (Order m J ι)) [IsProbabilityMeasure q] {s : E → E} (cs : Continuous s) {ξ g : ι → E → E}
    (cξ : ∀ i, Continuous (ξ i)) (hg : ∀ i x, g i x = s x + ξ i x) (h γ : ℝ) (z : State E) :
    EpoLaw.epoch s (fun (b : J ⊕ J → ι) x => BatchVar.av (fun d => ξ d x) b) (fun _ _ _ => 1) γ (fun σ => q.real {σ})
      (fun σ => EpoCases.pass (id σ)) h z =
        (q.prod (Measure.pi fun _ : Fin m => stdGaussian E)).map (epoch (undampedStep h γ g) z) := by
  have cg : ∀ i, Continuous (g i) := fun i => (cs.add (cξ i)).congr fun x => (hg i x).symm
  exact epoch_kernel_any q (T := fun (b : J ⊕ J → ι) z ζ => undampedStep h γ g z ((fun j => b (Sum.inl j), fun j => b (Sum.inr j)), ζ))
    (fun b => undampedStep_measurable cg h γ _)
    (fun b z => fixed_kernel (Kh := fun _ _ _ => 1) (plain_msr cs cξ) γ b (undampedStep_measurable cg h γ _)
      (fun z ζ => undampedStep_mv hg (fun x => av_sum _ b) h γ z ζ) z) (fun σ e k => σ (e, k)) (fun σ e z ξ => rfl) z

/-- The distribution of the state after the first `j` steps of an epoch with the undamped kick. -/
theorem plain_stage [Nonempty J] [Nonempty (Order m J ι)] {s : E → E} (cs : Continuous s) {ξ g : ι → E → E} (cξ : ∀ i, Continuous (ξ i))
    (hg : ∀ i x, g i x = s x + ξ i x) (h γ : ℝ) (j : ℕ) (μ : Measure (State E)) :
    EpoRec.stage s (fun (b : J ⊕ J → ι) x => BatchVar.av (fun d => ξ d x) b) (fun _ _ _ => 1) γ (EpoData.pe m (J ⊕ J) ι)
      (fun σ => List.ofFn (EpoShuffle.blk σ)) h j μ = afterSteps (m := m) (undampedStep (J := J) h γ g) j μ := by
  have cg : ∀ i, Continuous (g i) := fun i => (cs.add (cξ i)).congr fun x => (hg i x).symm
  refine bind_eq (upTo_measurable (T := fun (b : J ⊕ J → ι) z ζ => undampedStep h γ g z ((fun j => b (Sum.inl j), fun j => b (Sum.inr j)), ζ))
    (fun b => undampedStep_measurable cg h γ _) (fun σ e k => σ (e, k)) (fun _ _ _ _ => rfl) j) (fun z => ?_) μ
  exact upTo_kernel (T := fun (b : J ⊕ J → ι) z ζ => undampedStep h γ g z ((fun j => b (Sum.inl j), fun j => b (Sum.inr j)), ζ))
    (fun b => undampedStep_measurable cg h γ _)
    (fun b z => fixed_kernel (Kh := fun _ _ _ => 1) (plain_msr cs cξ) γ b (undampedStep_measurable cg h γ _)
      (fun z ζ => undampedStep_mv hg (fun x => av_sum _ b) h γ z ζ) z) (fun σ e k => σ (e, k)) (fun _ _ _ _ => rfl) j z

/-- **The epochs of Algorithm 1** in the archive. -/
theorem friction_epoch [Nonempty (Order m J ι)] (hB : 2 ≤ Fintype.card J) {s : E → E} (cs : Continuous s) {ξ g : ι → E → E}
    (cξ : ∀ i, Continuous (ξ i)) (hg : ∀ i x, g i x = s x + ξ i x) (h γ : ℝ) (z : State E) :
    EpoLaw.epoch s (EpoData.nA ξ) (EpoData.KA (3 / 2) ξ) γ (EpoData.pe m (J ⊕ J) ι) (fun σ => EpoCases.halves (id σ)) h z =
      (epochLaw m J ι E).map (epoch (step h γ g) z) := by
  have cg : ∀ i, Continuous (g i) := fun i => (cs.add (cξ i)).congr fun x => (hg i x).symm
  exact epoch_kernel (T := fun (b : (J → ι) × (J → ι)) z ζ => step h γ g z (b, ζ)) (step_batch cg h γ)
    (fun b z => fixed_kernel (Kh := EpoData.KA (3 / 2) ξ) (algorithm_msr cs cξ h) γ b (step_batch cg h γ b) (fun z ζ => step_mv hB hg h γ b z ζ) z)
    (fun σ e => batchOf σ e) (fun σ e z ξ => rfl) z

/-- The distribution of the state after the first `j` steps of an epoch of Algorithm 1. -/
theorem friction_stage [Nonempty (Order m J ι)] (hB : 2 ≤ Fintype.card J) {s : E → E} (cs : Continuous s) {ξ g : ι → E → E}
    (cξ : ∀ i, Continuous (ξ i)) (hg : ∀ i x, g i x = s x + ξ i x) (h γ : ℝ) (j : ℕ) (μ : Measure (State E)) :
    EpoRec.stage s (EpoData.nA ξ) (EpoData.KA (3 / 2) ξ) γ (EpoData.pe m (J ⊕ J) ι) (fun σ => List.ofFn (batchOf σ)) h j μ =
      afterSteps (m := m) (step (J := J) h γ g) j μ := by
  have cg : ∀ i, Continuous (g i) := fun i => (cs.add (cξ i)).congr fun x => (hg i x).symm
  refine bind_eq (upTo_measurable (T := fun (b : (J → ι) × (J → ι)) z ζ => step h γ g z (b, ζ)) (step_batch cg h γ) (fun σ e => batchOf σ e)
    (fun _ _ _ _ => rfl) j) (fun z => ?_) μ
  exact upTo_kernel (T := fun (b : (J → ι) × (J → ι)) z ζ => step h γ g z (b, ζ)) (step_batch cg h γ)
    (fun b z => fixed_kernel (Kh := EpoData.KA (3 / 2) ξ) (algorithm_msr cs cξ h) γ b (step_batch cg h γ b) (fun z ζ => step_mv hB hg h γ b z ζ) z)
    (fun σ e => batchOf σ e) (fun _ _ _ _ => rfl) j z

omit [DecidableEq J] [DecidableEq ι] in
/-- **Independent batches with the undamped kick** in the archive. -/
theorem plain_kernel [Nonempty J] [IsProbabilityMeasure p] {s : E → E} (cs : Continuous s) {ξ g : ι → E → E} (cξ : ∀ i, Continuous (ξ i))
    (hg : ∀ i x, g i x = s x + ξ i x) (h γ : ℝ) (z : State E) :
    ChainStep.Pk s (fun (b : (J → ι) × (J → ι)) x => CutSharp.nv (BatchVar.av fun i => ξ i x) b) (batchLaw J p) (fun _ _ _ => 1) γ h z =
      (drawLaw J E p).map (undampedStep h γ g z) := by
  classical
  have cg : ∀ i, Continuous (g i) := fun i => (cs.add (cξ i)).congr fun x => (hg i x).symm
  have M : GrowKernel.Msr s (fun (b : (J → ι) × (J → ι)) x => CutSharp.nv (BatchVar.av fun i => ξ i x) b)
      (fun (_ : (J → ι) × (J → ι)) (_ : E) => (1 : E →L[ℝ] E)) := ⟨cs.measurable, (algorithm_msr cs cξ h).2, fun _ => measurable_snd⟩
  have me : Measurable (undampedStep (J := J) h γ g z) := (measurable_of_batches (undampedStep_measurable cg h γ)).comp measurable_prodMk_left
  refine Measure.ext_of_lintegral _ fun f mf => ?_
  have mm : Measurable fun u : Draws J ι E => f (undampedStep h γ g z u) := mf.comp me
  rw [lintegral_map mf me, GrowKernel.lint_Pk (Kh := fun _ _ _ => 1) M γ mf, drawLaw, lintegral_prod _ mm.aemeasurable, lintegral_fintype]
  refine sum_congr rfl fun b _ => ?_
  congr 1
  exact lintegral_congr fun ζ => by
    rw [undampedStep_mv (n := fun (b : (J → ι) × (J → ι)) x => CutSharp.nv (BatchVar.av fun i => ξ i x) b) (b := b) hg
      (fun x => nv_mean (fun i => ξ i x) b)]

end Bridge

end RTS.Paper.Thermostat
