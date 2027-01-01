import RTS.Paper.Thermostat.StationaryLaw
import RTS.Paper.Thermostat.Posterior
import RTS.Paper.Thermostat.NormalPosterior
import RTS.Directional.MiniBatchBias.MiniBatchOnePoisson
import RTS.Accuracy.GrowingNoise.SmallBatchRuns
import RTS.Accuracy.GrowingNoise.GrowthTheorem
import RTS.Accuracy.BiasSize.BochnerPoincare

/-!
# The assumptions of the appendix `app:bias`

The statements on the coefficient of the bias (Theorem 11), on shuffled epochs (Proposition 5) and, in the Online Supplement, on the size of the
bias are about functions `L` with bounded derivatives of order two and higher. This file contains what these statements share.

**Where to look.** `SmoothSetting` holds the assumptions of the appendix `app:bias`, and `SlowGrowth` is the class `𝒮` of functions.
`fullStep` is one step of the chain with full scores, and `step_full` shows that this is Algorithm 1 with exact estimates. `logistic_setting`
proves that a logistic regression with a normal prior satisfies the assumptions.

**Notation.** `score L` is `s = -∇L`. The estimate of the score from the observation `i` is `g i`, its error is `g i x - score L x`, and `p`
is the distribution of an observation in a batch. The norm of `iteratedFDeriv ℝ k f x` is the norm of the derivative of order `k` of the
function `f` at `x`.
-/

open MeasureTheory Measure ProbabilityTheory Finset
open Real (exp log)
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.Paper.Thermostat

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The score `s = -∇L`. -/
noncomputable def score (L : E → ℝ) (x : E) : E := -gradient L x

/-- **The assumptions of the appendix `app:bias`** on the function `L`, on the estimates `g i` of its score `s`, and on the distribution `p` of
an observation in a batch. -/
structure SmoothSetting {ι : Type*} [MeasurableSpace ι] (L : E → ℝ) (p : Measure ι) (g : ι → E → E) : Prop where
  /-- `L` is smooth. -/
  smooth : ContDiff ℝ ∞ L
  /-- Its derivatives of order two and higher are bounded. -/
  bounded : ∀ k, 2 ≤ k → ∃ C, ∀ x, ‖iteratedFDeriv ℝ k L x‖ ≤ C
  /-- `x · s(x) ≤ -α |x|² + β` with constants `α > 0` and `β`. -/
  inward : ∃ α β : ℝ, 0 < α ∧ ∀ x, ⟪x, score L x⟫ ≤ -α * ‖x‖ ^ 2 + β
  /-- The mean of an estimate is the score. -/
  unbiased : ∀ x, ∫ i, g i x ∂p = score L x
  /-- The errors `g_i - s` are smooth, and they are bounded together with all their derivatives. -/
  errors : ∀ i, ContDiff ℝ ∞ (fun x => g i x - score L x) ∧ ∀ k : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ k (fun x => g i x - score L x) x‖ ≤ C

/-- **The class `𝒮`.** The function `φ` of the state `z = (x, v)` is smooth, and `φ` and all its derivatives are
`O(e^{θ (|x|² + |v|²)})` for every `θ > 0`. -/
def SlowGrowth (φ : State E → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ ∀ (k : ℕ) (θ : ℝ), 0 < θ → ∃ A : ℝ, ∀ z, ‖iteratedFDeriv ℝ k φ z‖ ≤ A * exp (θ * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))

/-- **One step of the chain with full scores**: the move to the midpoint `y`, the kick `v⁺ = v + h s(y)`, the second half of the move, and
the refresh with the vector `ξ`. -/
noncomputable def fullStep (L : E → ℝ) (h γ : ℝ) (z : State E) (ξ : E) : State E :=
  driftRefresh h γ (mid h z) (z.2 + h • score L (mid h z)) ξ

end Definitions

/-! ### These definitions are those of the archive -/

section Growth

open DerivNorm (dn dn_nonneg le_dn)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The functions of Theorem 4 belong to the class `𝒮`. -/
theorem ExponentialGrowth.slow {f : E → ℝ} (hf : ExponentialGrowth f) : SlowGrowth fun z : State E => f z.1 := by
  refine ⟨hf.1.comp contDiff_fst, fun k θ θ0 => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k
  refine ⟨|C| * exp (C ^ 2 / (4 * θ)), fun z => ?_⟩
  have e : ‖iteratedFDeriv ℝ k (fun z : State E => f z.1) z‖ ≤ ‖iteratedFDeriv ℝ k f z.1‖ * ∏ _ : Fin k, ‖ContinuousLinearMap.fst ℝ E E‖ := by
    have q := (ContinuousLinearMap.fst ℝ E E).iteratedFDeriv_comp_right hf.1 z (i := k) (by exact_mod_cast le_top)
    have c : (fun z : State E => f z.1) = f ∘ (ContinuousLinearMap.fst ℝ E E) := rfl
    rw [c, q]
    exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
  have n : ∏ _ : Fin k, ‖ContinuousLinearMap.fst ℝ E E‖ ≤ 1 := by
    rw [prod_const]; exact pow_le_one₀ (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ E E)
  have a : ‖iteratedFDeriv ℝ k (fun z : State E => f z.1) z‖ ≤ ‖iteratedFDeriv ℝ k f z.1‖ :=
    e.trans ((mul_le_mul_of_nonneg_left n (norm_nonneg _)).trans_eq (mul_one _))
  have q : C * ‖z.1‖ ≤ C ^ 2 / (4 * θ) + θ * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
    have s : 0 ≤ (C - 2 * θ * ‖z.1‖) ^ 2 / (4 * θ) := by positivity
    have : (C - 2 * θ * ‖z.1‖) ^ 2 / (4 * θ) = C ^ 2 / (4 * θ) - C * ‖z.1‖ + θ * ‖z.1‖ ^ 2 := by field_simp; ring
    have v : 0 ≤ θ * ‖z.2‖ ^ 2 := by positivity
    rw [mul_add]; linarith
  calc _ ≤ C * exp (C * ‖z.1‖) := a.trans (hC z.1)
    _ ≤ |C| * exp (C * ‖z.1‖) := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ |C| * (exp (C ^ 2 / (4 * θ)) * exp (θ * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))) := by
      rw [← Real.exp_add]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr q) (abs_nonneg C)
    _ = _ := by ring

/-- The class `𝒮` is the class of test functions of the archive, which measures growth with the larger one of the numbers `|x|` and
`|v|`. -/
theorem slowGrowth_iff {φ : State E → ℝ} : SlowGrowth φ ↔ StepExpansion.Test (fun z : E × E => ‖z‖ ^ 2) {0} φ := by
  have up : ∀ z : E × E, ‖z‖ ^ 2 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := fun z => by
    rw [Prod.norm_def]
    rcases max_cases ‖z.1‖ ‖z.2‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
  have lo : ∀ z : E × E, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 := fun z => by
    have a := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le z) 2
    have b := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) 2
    linarith
  constructor
  · intro a
    refine ⟨⟨a.1, fun k θ θ0 => ?_⟩, fun u hu z => by rw [Set.mem_singleton_iff.mp hu]; congr 1; exact add_zero z⟩
    choose A hA using fun i => a.2 i (θ / 2) (by positivity)
    refine ⟨∑ i ∈ range (k + 1), |A i|, sum_nonneg fun i _ => abs_nonneg _, fun z => ?_⟩
    rw [abs_of_nonneg (dn_nonneg _ _ _), sum_mul]
    refine sum_le_sum fun i _ => (hA i z).trans
      (mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (abs_nonneg _))
    have := mul_le_mul_of_nonneg_left (lo z) (by positivity : 0 ≤ θ / 2)
    linarith
  · intro a
    refine ⟨a.1.1, fun k θ θ0 => ?_⟩
    obtain ⟨A, A0, hA⟩ := a.1.2 k θ θ0
    refine ⟨A, fun z => ((le_dn le_rfl φ z).trans ((le_abs_self _).trans (hA z))).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (up z) θ0.le)) A0

end Growth

section Score

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem grad_score (L : E → ℝ) (x w : E) : fderiv ℝ L x w = -⟪score L x, w⟫ := by
  rw [score, inner_neg_left, neg_neg]; exact (InnerProductSpace.toDual_symm_apply).symm

/-- The derivatives of the score are those of `L`, with an order that is larger by one. -/
theorem score_smooth {L : E → ℝ} (h : ContDiff ℝ ∞ L) :
    ContDiff ℝ ∞ (score L) ∧ ∀ i x, ‖iteratedFDeriv ℝ i (score L) x‖ ≤ ‖iteratedFDeriv ℝ (i + 1) L x‖ := by
  let T : StrongDual ℝ E →L[ℝ] E := LinearMap.mkContinuous
    { toFun := (InnerProductSpace.toDual ℝ E).symm, map_add' := map_add _, map_smul' := fun r y => by simp } 1 fun y => by simp
  have n : ‖-T‖ ≤ 1 := (norm_neg T).le.trans (LinearMap.mkContinuous_norm_le _ zero_le_one _)
  have c : ContDiff ℝ ∞ (fderiv ℝ L) := h.fderiv_right (by simp)
  have e : score L = fun x => (-T) (fderiv ℝ L x) := rfl
  refine ⟨by rw [e]; exact (-T).contDiff.comp c, fun i x => ?_⟩
  rw [e]
  refine ((-T).norm_iteratedFDeriv_comp_left c.contDiffAt (by exact_mod_cast le_top)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact (mul_le_mul_of_nonneg_right n (norm_nonneg _)).trans_eq (one_mul _)

/-- If the score has bounded derivatives, then so has `L`. -/
theorem bounded_of_score {L : E → ℝ} {S : ℕ → ℝ} (h : ChainBounds.Force (score L) S) (k : ℕ) (hk : 2 ≤ k) :
    ∃ C, ∀ x, ‖iteratedFDeriv ℝ k L x‖ ≤ C := by
  let T : E →L[ℝ] E →L[ℝ] ℝ := ⟨⟨⟨fun u => innerSL ℝ u, map_add _⟩, fun c u => by ext; simp⟩, (innerSL ℝ).continuous⟩
  have e : fderiv ℝ L = fun x => (-T) (score L x) := funext fun x => by
    ext w; rw [grad_score]; rfl
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 + 1 := ⟨k - 2, by omega⟩
  refine ⟨‖-T‖ * S (j + 1), fun x => ?_⟩
  rw [← norm_iteratedFDeriv_fderiv, e]
  refine ((-T).norm_iteratedFDeriv_comp_left h.smooth.contDiffAt (by exact_mod_cast le_top)).trans ?_
  exact mul_le_mul_of_nonneg_left (h.bound _ (by omega) x) (norm_nonneg _)

end Score

namespace SmoothSetting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [MeasurableSpace ι] {L : E → ℝ}
  {p : Measure ι} {g : ι → E → E}

theorem force (A : SmoothSetting L p g) : ∃ S, ChainBounds.Force (score L) S := by
  obtain ⟨c, le⟩ := score_smooth A.smooth
  choose C hC using fun k : ℕ => A.bounded (k + 2) (by omega)
  refine ⟨fun i => C (i - 1), c, fun i hi x => (le i x).trans ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact hC j x

theorem continuous_score (A : SmoothSetting L p g) : Continuous (score L) := (score_smooth A.smooth).1.continuous

theorem continuous (A : SmoothSetting L p g) (i : ι) : Continuous (g i) :=
  ((A.errors i).1.continuous.add A.continuous_score).congr fun x => sub_add_cancel (g i x) (score L x)

theorem mean_zero [Fintype ι] [MeasurableSingletonClass ι] [IsProbabilityMeasure p] (A : SmoothSetting L p g) (x : E) :
    ∑ i, p.real {i} • (g i x - score L x) = 0 := by
  have u := A.unbiased x
  rw [integral_fintype (Integrable.of_finite)] at u
  simp only [smul_sub, sum_sub_distrib, u, ← sum_smul, weights_sum, one_smul, sub_self]

variable [MeasurableSpace E] [BorelSpace E]

/-- The posterior is a probability measure, and functions in `𝒮` are integrable. -/
theorem integrable (A : SmoothSetting L p g) : IsProbabilityMeasure (posterior L) ∧
    ∀ f : E → ℝ, SlowGrowth (fun z : State E => f z.1) → Integrable f (posterior L) := by
  obtain ⟨S, hs⟩ := A.force
  obtain ⟨α, ζ, α0, inw⟩ := A.inward
  have P := GrowTheorem.prd_space one_pos A.smooth (grad_score L) hs α0 inw
  exact ⟨P.prob, fun f hf => HypoBoch.int1 P (slowGrowth_iff.mp hf).1⟩

end SmoothSetting

/-! #### The kernels of the two chains -/

section Kernels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {J ι : Type*} [Fintype J]

/-- **The chain with full scores is Algorithm 1 with exact estimates**, that is, with `g_i = s` for all
observations. -/
theorem step_full [Nonempty J] (L : E → ℝ) (h γ : ℝ) (z : State E) (u : Draws J ι E) :
    step h γ (fun (_ : ι) x => score L x) z u = fullStep L h γ z u.2 := by
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have m : ∀ a : E, halfMean (fun _ : J => a) = a := fun a => by
    rw [halfMean, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ n0, one_smul]
  have c : ∀ a : E, halfCov h (fun _ : J => a) = 0 := fun a => by
    have o : outer (0 : E) = 0 := by ext x; simp [outer]
    simp only [halfCov, m, sub_self, o, sum_const_zero, smul_zero]
  have k : cut (0 : E →L[ℝ] E) = 0 := by
    rw [cut_eq]; exact CutSharp.cutm_eq (fun x y => by simp) fun x => by simp only [zero_apply, inner_zero_left]; positivity
  have b : ∀ a : E, batchMean (fun _ : J => a) (fun _ : J => a) = a := fun a => by
    rw [batchMean, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, ← two_smul ℝ, smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero n0), one_smul]
  have f : damping (0 : E →L[ℝ] E) 0 = 1 := by simp [damping]
  rw [step, kick, c, k, b, f]; rfl

theorem fullStep_mv (L : E → ℝ) (h γ : ℝ) (z : State E) (ξ : E) : fullStep L h γ z ξ =
    KineticRefresh.mv (ChainStep.GG (score L) (fun (_ : Unit) (_ : E) => (0 : E)) (fun _ _ _ => 1) h () z) (RefreshExpansion.ca γ h)
      (RefreshExpansion.cs γ h) ξ := by
  simp only [ChainStep.GG, ChainStep.nv, add_zero]; rfl

variable [MeasurableSpace E] [BorelSpace E]

theorem fullStep_measurable {L : E → ℝ} (c : Continuous (score L)) (h γ : ℝ) :
    Measurable fun q : State E × E => fullStep L h γ q.1 q.2 := by
  have : Continuous fun q : State E × E => fullStep L h γ q.1 q.2 := by
    unfold fullStep driftRefresh mid
    generalize score L = s at c
    fun_prop
  exact this.measurable

/-- The kernel of the chain with full scores. -/
theorem full_kernel {L : E → ℝ} (c : Continuous (score L)) (h γ : ℝ) (z : State E) :
    NfxBias.fullG (score L) γ h z = (stdGaussian E).map (fullStep L h γ z) := by
  have M : GrowKernel.Msr (score L) (fun (_ : Unit) (_ : E) => (0 : E)) (fun (_ : Unit) (_ : E) => (1 : E →L[ℝ] E)) :=
    ⟨c.measurable, fun _ => measurable_const, fun _ => measurable_snd⟩
  refine Measure.ext_of_lintegral _ fun f mf => ?_
  have m : Measurable (fullStep L h γ z) := (fullStep_measurable c h γ).comp measurable_prodMk_left
  rw [lintegral_map mf m, NfxBias.fullG, GrowKernel.lint_Pk (Kh := fun _ _ _ => 1) M γ mf, Fintype.sum_unique,
    dirac_apply_of_mem (show () ∈ ({default} : Set Unit) from rfl), mul_one]
  exact lintegral_congr fun ξ => by rw [fullStep_mv]

variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : Measure ι} [IsProbabilityMeasure p]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The damping matrix is a continuous function of the position. -/
theorem damping_continuous {ξ : ι → E → E} (cξ : ∀ i, Continuous (ξ i)) (κ h : ℝ) (b : (J → ι) × (J → ι)) :
    Continuous (CutSharp.Kx κ (fun (a : J → ι) x => CutSharp.Rb (fun i => ξ i x) 1 a) h b) := by
  classical
  exact GrowScores.Kx_cont (S := fun (a : J → ι) x => CutSharp.Rb (fun i => ξ i x) 1 a) (fun a => GrowScores.Rb_cont cξ a)
    fun a y => GrowBatch.Rb_sy (a := a)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem algorithm_msr {s : E → E} (cs : Continuous s) {ξ : ι → E → E} (cξ : ∀ i, Continuous (ξ i)) (h : ℝ) :
    GrowKernel.Msr s (fun (b : (J → ι) × (J → ι)) x => CutSharp.nv (BatchVar.av fun i => ξ i x) b)
      (CutSharp.Kx (3 / 2) (fun (a : J → ι) x => CutSharp.Rb (fun i => ξ i x) 1 a) h) := by
  refine ⟨cs.measurable, fun b => ?_, fun b => ?_⟩
  · have a : ∀ a : J → ι, Continuous fun y => BatchVar.av (fun i => ξ i y) a := fun a =>
      (continuous_finsetSum _ fun j _ => cξ (a j)).const_smul _
    exact (((a b.1).add (a b.2)).const_smul (1 / 2 : ℝ)).measurable
  · exact (((damping_continuous cξ (3 / 2) h b).comp continuous_fst).clm_apply continuous_snd).measurable

/-- The kernel of Algorithm 1 for the estimates `g i = s + ξ i`. -/
theorem algorithm_kernel (hB : 2 ≤ Fintype.card J) {s : E → E} (cs : Continuous s) {ξ g : ι → E → E} (cξ : ∀ i, Continuous (ξ i))
    (hg : ∀ i x, g i x = s x + ξ i x) (h γ : ℝ) (z : State E) :
    ChainStep.Pk s (fun b x => CutSharp.nv (BatchVar.av fun i => ξ i x) b) (batchLaw J p)
      (CutSharp.Kx (3 / 2) fun (a : J → ι) x => CutSharp.Rb (fun i => ξ i x) 1 a) γ h z = (drawLaw J E p).map (step h γ g z) := by
  classical
  have M : GrowKernel.Msr s (GrowData.nB (J := J) ξ) (GrowData.KB (J := J) (3 / 2) (fun _ => ξ) h) := algorithm_msr cs cξ h
  have e := congrFun (GrowMain.trans_eq (ν := batchLaw J p) (γ := γ) (κ := 3 / 2) (h := h) (ξ := fun _ => ξ) hB M) z
  rw [GrowRuns.trans_move] at e
  have eg : g = fun i y => s y + ξ i y := funext fun i => funext fun y => hg i y
  have es : (step h γ g z : Draws J ι E → State E) = GrowRuns.move h γ (3 / 2) (fun i y => s y + ξ i y) z := funext fun u => by
    rw [step_eq, eg]
  rw [es]; exact e.symm

end Kernels

/-! #### Stationary distributions and the order of the bias -/

section Laws

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] {U : Type*} [MeasurableSpace U] {ρ : Measure U}
  [IsProbabilityMeasure ρ]

omit [InnerProductSpace ℝ E] in
theorem exists_only {T : State E → U → State E} (mT : Measurable fun q : State E × U => T q.1 q.2) {k : Kernel (E × E) (E × E)}
    (hk : ∀ z, k z = ρ.map (T z)) (O : NfxBias.One {0} k) : ∃ μ, OnlyStationary T ρ μ := by
  obtain ⟨⟨μ, pμ, sμ⟩, un⟩ := O
  refine ⟨μ, pμ, fun ν pν => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine Measure.ext_of_lintegral _ fun f mf => un ν μ pν pμ ((stationary_iff mT hk).mp h) sμ f mf fun g hg z => ?_
    rw [Set.mem_singleton_iff.mp hg]; congr 1; exact add_zero z
  · rw [h]; exact (stationary_iff mT hk).mpr sμ

omit [InnerProductSpace ℝ E] in
theorem OnlyStationary.stat {T : State E → U → State E} (mT : Measurable fun q : State E × U => T q.1 q.2) {k : Kernel (E × E) (E × E)}
    (hk : ∀ z, k z = ρ.map (T z)) {μ : Measure (State E)} (h : OnlyStationary T ρ μ) : StepBias.Stat {0} k μ :=
  (stationary_iff mT hk).mp ((h.2 μ h.1).mpr rfl)

omit [InnerProductSpace ℝ E] in
theorem biasSecond_of_order {T : ℝ → State E → U → State E} (mT : ∀ h, Measurable fun q : State E × U => T h q.1 q.2)
    {k : ℝ → Kernel (E × E) (E × E)} (hk : ∀ h z, k h z = ρ.map (T h z)) {h₁ : ℝ} {μ : ℝ → Measure (State E)}
    (hμ : ∀ h, 0 < h → h ≤ h₁ → OnlyStationary (T h) ρ (μ h)) {π : Measure E} {f : E → ℝ} {b : ℝ}
    (O : NfxBias.Order2 {0} π k h₁ f b) : BiasSecond μ h₁ π f b := by
  obtain ⟨D, -, H⟩ := O
  exact ⟨D, fun h a c => H h a c (μ h) (hμ h a c).1 ((hμ h a c).stat (mT h) (hk h))⟩

end Laws

/-! ### The assumptions can hold: logistic regression -/

section Example

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]

/-- The negative log likelihood of the observation `i` in a logistic regression with the covariates `a i` and the label `y i ∈ {-1, 1}`. -/
noncomputable def logisticLoss (a : ι → E) (y : ι → ℝ) (i : ι) (x : E) : ℝ := log (1 + exp (-(y i * ⟪a i, x⟫)))

/-- The functions `L_i` of a logistic regression with the prior `N(0, I / lam)`. -/
noncomputable def logisticPosterior (a : ι → E) (y : ι → ℝ) (lam : ℝ) : ι → E → ℝ :=
  withPrior (logisticLoss a y) fun x => lam / 2 * ‖x‖ ^ 2

variable [Nonempty ι] (a : ι → E) (y : ι → ℝ) (lam : ℝ)

omit [FiniteDimensional ℝ E] in
theorem logistic_total : total (logisticPosterior a y lam) = fun x => ∑ i, LogisticBias.loss (a i) (y i) x + lam / 2 * ‖x‖ ^ 2 :=
  funext fun x => total_withPrior _ _ x

theorem prior_gradient (x : E) : HasGradientAt (fun x : E => lam / 2 * ‖x‖ ^ 2) (lam • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (lam / 2)).congr_fderiv ?_
  ext w
  simp [InnerProductSpace.toDual_apply_apply]
  ring

omit [Fintype ι] [Nonempty ι] in
theorem loss_gradient (i : ι) (x : E) : gradient (logisticLoss a y i) x = -LogisticBias.score (a i) (y i) x := by
  refine ext_inner_right ℝ fun w => ?_
  have : fderiv ℝ (logisticLoss a y i) x w = _ := LogisticBias.loss_grad (a i) (y i) x w
  rw [inner_neg_left, ← this]; exact InnerProductSpace.toDual_symm_apply

/-- The estimate of the score from the observation `i`. -/
theorem logistic_dataScore (i : ι) (x : E) : dataScore (logisticPosterior a y lam) i x =
    (Fintype.card ι : ℝ) • LogisticBias.score (a i) (y i) x - lam • x := by
  have sm : ∀ i, Differentiable ℝ (logisticLoss a y i) := fun i => (LogisticBias.loss_smooth (a i) (y i)).differentiable (by simp)
  rw [logisticPosterior, dataScore_withPrior sm (fun x => (prior_gradient lam x).differentiableAt), loss_gradient,
    (prior_gradient lam x).gradient, smul_neg]
  abel

omit [FiniteDimensional ℝ E] [Nonempty ι] in
theorem logistic_smooth (i : ι) : ContDiff ℝ ∞ (logisticPosterior a y lam i) := by
  have h1 : ContDiff ℝ ∞ (logisticLoss a y i) := LogisticBias.loss_smooth (a i) (y i)
  have h2 : ContDiff ℝ ∞ fun x : E => lam / 2 * ‖x‖ ^ 2 := contDiff_const.mul (contDiff_norm_sq ℝ)
  exact h1.add (h2.div_const _)

theorem logistic_score (x : E) : score (total (logisticPosterior a y lam)) x =
    ∑ i, LogisticBias.score (a i) (y i) x - lam • x := by
  have n0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have k : ∀ i, gradient (logisticPosterior a y lam i) x = -LogisticBias.score (a i) (y i) x + (Fintype.card ι : ℝ)⁻¹ • lam • x :=
    fun i => by
      have := logistic_dataScore a y lam i x
      rw [dataScore, neg_smul, neg_eq_iff_eq_neg] at this
      rw [← inv_smul_smul₀ n0 (gradient _ x), this, smul_neg, smul_sub, inv_smul_smul₀ n0]; abel
  rw [score, gradient_total fun i => (logistic_smooth a y lam i).of_le (by simp)]
  simp only [k, sum_add_distrib, sum_neg_distrib, sum_const, card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ n0]; abel

/-- **A logistic regression with a normal prior satisfies the assumptions of the appendix `app:bias`.** -/
theorem logistic_setting [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : Measure ι} [IsProbabilityMeasure p]
    (uniform : ∀ i, p.real {i} = 1 / Fintype.card ι) (l0 : 0 < lam) :
    SmoothSetting (total (logisticPosterior a y lam)) p (dataScore (logisticPosterior a y lam)) := by
  have n0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have bP : CutSharp.BD fun x => ∑ i, LogisticBias.score (a i) (y i) x := CutSharp.BD.sum fun i _ => LogisticBias.score_bd (a i) (y i)
  have es : score (total (logisticPosterior a y lam)) = fun x => ∑ i, LogisticBias.score (a i) (y i) x - lam • x :=
    funext (logistic_score a y lam)
  obtain ⟨S, hS⟩ := LogisticBias.force bP lam
  obtain ⟨ζ, hζ⟩ := LogisticBias.inward bP l0
  rw [← es] at hS
  refine ⟨ContDiff.sum fun i _ => logistic_smooth a y lam i, bounded_of_score hS, ⟨lam / 2, ζ, by positivity, fun x => ?_⟩, fun x => ?_,
    fun i => ?_⟩
  · rw [es]; exact hζ x
  · rw [integral_fintype (Integrable.of_finite), es]
    simp only [uniform, logistic_dataScore, smul_sub, sum_sub_distrib, one_div, inv_smul_smul₀ n0, sum_const, card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ n0]
  · have e : (fun x => dataScore (logisticPosterior a y lam) i x - score (total (logisticPosterior a y lam)) x) =
        LogisticBias.err (fun i => LogisticBias.score (a i) (y i)) i := funext fun x => by
      rw [logistic_dataScore, logistic_score, LogisticBias.err]; abel
    rw [e]
    exact ((LogisticBias.score_bd (a i) (y i)).smul _).sub bP

end Example

end RTS.Paper.Thermostat
