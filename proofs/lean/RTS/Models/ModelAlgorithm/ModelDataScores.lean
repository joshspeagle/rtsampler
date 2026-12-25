import RTS.Models.ModelAlgorithm.ModelRegion
import RTS.Accuracy.GrowingNoise.ScoresToConditions

/-!
# The scores of the data points of a model (paper: `thm:models`)

`Split` says that the score of a model is a weighted mean of scores `g i` that are smooth and grow slowly relative to `L`. `sc_fst`
turns bounds in the position into the class `StepExpansion.SC`. `Gauge` is the condition on the function `M` of the check. `data`
derives from this the conditions `MdlRunRegion.Data` for the batch noise `GrowData.nB`, the variance estimates `GrowData.SB` and the
damping `GrowData.KB` of the algorithm, for every cut `κ > 0` and every batch of at least four.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MdlRunBatch

open MdlDefs AlgoTwo BatchVar CutSharp GrowCut GrowBatch GrowScores GrowData GrowEnergy GrowKernel GrowTerm StepExpansion
  StepSplitting DerivNorm MdlRunRegion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Type*} [Fintype J] {ι : Type*} [Fintype ι] {L : E → ℝ} {F : E → E} {w : ι → ℝ} {g : ι → E → E} {κ : ℝ}

/-- **A model whose score is a weighted mean.** `g i` is the score computed from the data point `i`. The weights `w i` are
nonnegative with the sum one, the weighted mean of the scores is `-∇L`, and each score is smooth with derivatives that grow more
slowly than every exponential of `L`. -/
structure Split (L : E → ℝ) (F : E → E) (w : ι → ℝ) (g : ι → E → E) : Prop where
  model : Model L F
  w0 : ∀ i, 0 ≤ w i
  w1 : ∑ i, w i = 1
  mean : ∀ x u, fderiv ℝ L x u = -⟪∑ i, w i • g i x, u⟫
  smooth : ∀ i, ContDiff ℝ ∞ (g i)
  slow : ∀ (i : ι) (k : ℕ) (θ : ℝ), 0 < θ → ∃ A : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (g i) x‖ ≤ A * exp (θ * L x)

/-- **The function of a check**: smooth, nonnegative, and at most a multiple of `1 + L`. -/
structure Gauge (L M : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ M
  nonneg : ∀ x, 0 ≤ M x
  le : ∃ c : ℝ, ∀ x, M x ≤ c * (1 + L x)

/-- The potential itself is a gauge. -/
theorem Gauge.self (h : Model L F) : Gauge L L :=
  ⟨h.smooth, fun x => zero_le_one.trans (h.one x), 1, fun x => by linarith⟩

/-- The mean score. -/
noncomputable def ms (w : ι → ℝ) (g : ι → E → E) (x : E) : E := ∑ i, w i • g i x

/-- The error of the score of the data point `i`. -/
noncomputable def er (w : ι → ℝ) (g : ι → E → E) (i : ι) (x : E) : E := g i x - ms w g x

theorem ms_er (w : ι → ℝ) (g : ι → E → E) : (fun i x => ms w g x + er w g i x) = g := by
  funext i x; simp [er]

/-- A smooth function of the position whose derivatives grow more slowly than every exponential of `L`. -/
theorem sc_fst (one : ∀ x, 1 ≤ L x) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ (k : ℕ) (θ : ℝ), 0 < θ → ∃ A : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ A * exp (θ * L x)) :
    SC (Nm L) fun z : E × E => f z.1 := by
  have N0 := MdlCutLaw.Nm_nonneg one
  refine ⟨hf.comp contDiff_fst, fun k => ?_⟩
  refine (Slow.sum (range (k + 1)) N0 fun i _ =>
    slow_fst (f := fun x => ‖iteratedFDeriv ℝ i f x‖) one fun θ hθ => ?_).mono fun z => ?_
  · obtain ⟨A, hA⟩ := hs i θ hθ
    exact ⟨A, fun x => by rw [abs_norm]; exact hA x⟩
  · rw [abs_of_nonneg (dn_nonneg _ _ _), abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _), dn]
    refine sum_le_sum fun i _ => ?_
    have e : iteratedFDeriv ℝ i (fun z : E × E => f z.1) z =
        (iteratedFDeriv ℝ i f z.1).compContinuousLinearMap fun _ => ContinuousLinearMap.fst ℝ E E :=
      ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.fst ℝ E E) hf z (i := i) (by exact_mod_cast le_top)
    rw [e]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [prod_const, card_univ, Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ E E))

section split
variable (P : Split L F w g)
include P

theorem Split.sg (i : ι) : SC (Nm L) fun z : E × E => g i z.1 := sc_fst P.model.one (P.smooth i) (P.slow i)

theorem Split.sm : SC (Nm L) fun z : E × E => ms w g z.1 :=
  SC.sum univ (MdlCutLaw.Nm_nonneg P.model.one) fun i _ => (P.sg i).smul (w i)

theorem Split.se (i : ι) : SC (Nm L) fun z : E × E => er w g i z.1 := by
  have := (P.sg i).add (P.sm.smul (-1))
  simpa only [er, neg_smul, one_smul, ← sub_eq_add_neg] using this

theorem Split.cm : Continuous (ms w g) := continuous_finsetSum _ fun i _ => (P.smooth i).continuous.const_smul _

theorem Split.ce (i : ι) : Continuous (er w g i) := (P.smooth i).continuous.sub P.cm

theorem Split.zero (x : E) : ∑ i, w i • er w g i x = 0 := by
  simp only [er, smul_sub, sum_sub_distrib]; rw [← sum_smul, P.w1, one_smul]; exact sub_self _

end split

variable [DecidableEq J] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [DecidableEq J] in
/-- Measurability of one step. -/
theorem msr (P : Split L F w g) (h : ℝ) : Msr (ms w g) (nB (J := J) (er w g)) (KB κ (fun _ => er w g) h) where
  s := P.cm.measurable
  n := fun b => by
    have a : ∀ a : J → ι, Continuous fun y => av (fun i => er w g i y) a := fun a =>
      (continuous_finsetSum _ fun j _ => P.ce (a j)).const_smul _
    exact (((a b.1).add (a b.2)).const_smul (1 / 2 : ℝ)).measurable
  K := fun b => by
    classical
    have c : Continuous (KB κ (fun _ => er w g) h b) := Kx_cont (fun a => Rb_cont P.ce a) fun a y => Rb_sy
    exact ((c.comp continuous_fst).clm_apply continuous_snd).measurable

variable [MeasurableSpace (J → ι)] {ν : Measure ((J → ι) × (J → ι))}

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The noise of the algorithm**: smooth fields with slow derivatives, mean zero, and unbiased estimates of the covariance. -/
theorem alg (P : Split L F w g) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    Alg (Nm L) {0} (ms w g) (nB (J := J) (er w g)) (SB (er w g)) ν := by
  have V0 := MdlCutLaw.Nm_nonneg P.model.one
  have x := P.se
  have a : ∀ a : J → ι, SC (Nm L) fun z : E × E => av (fun i => er w g i z.1) a := fun a =>
      (SC.sum univ V0 fun j _ => x (a j)).smul _
  have d : ∀ (a' : J → ι) j, SC (Nm L) fun z : E × E => er w g (a' j) z.1 - av (fun i => er w g i z.1) a' := fun a' j => by
    have := (x (a' j)).add ((a a').smul (-1))
    simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using this
  have q : ∀ (a' : J → ι) j, SC (Nm L) fun z : E × E =>
      (innerSL ℝ (er w g (a' j) z.1 - av (fun i => er w g i z.1) a')).smulRight
        (er w g (a' j) z.1 - av (fun i => er w g i z.1) a') := fun a' j =>
    SC.app (SC.clm V0 (StrongDual.smulRightL ℝ E E) (SC.clm V0 (innerSL ℝ) (d a' j))) (d a' j)
  have b : ∀ a' : J → ι, SC (Nm L) fun z : E × E => Rb (fun i => er w g i z.1) 1 a' := fun a' =>
    ((SC.sum univ V0 fun j _ => q a' j).smul (1 ^ 2 / (Fintype.card J * (Fintype.card J - 1)))).smul (1 / 2)
  have B := fun y => batch_ok (E := E) (Γ := (∅ : Set E)) (S := fun (a : J → ι) _ => Rb (fun i => er w g i y) 1 a)
      (v := fun a _ => av (fun i => er w g i y) a)
    (fun _ => half_batch (h := 1) P.w0 P.w1 (P.zero y) hN) one_pos (fun _ => BD.const _) (fun _ => BD.const _)
        (fun _ g hg => absurd hg (Set.notMem_empty g))
    (fun _ g hg => absurd hg (Set.notMem_empty g)) hν
  refine ⟨P.sm, fun b' => ((a b'.1).add (a b'.2)).smul _, fun b' => ((b b'.1).add (b b'.2)).smul _,
    fun g hg y => by rw [Set.mem_singleton_iff.mp hg, add_zero], fun _ g hg y => by rw [Set.mem_singleton_iff.mp hg, add_zero],
    fun _ g hg y => by rw [Set.mem_singleton_iff.mp hg, add_zero], fun y => ?_, fun y v => ?_⟩
  · obtain ⟨M, h₀, R, k⟩ := B y
    exact k.mean 0
  · obtain ⟨M, h₀, R, k⟩ := B y
    exact k.cov 0 v

/-- **The data of the algorithm** for a model whose score is a weighted mean, with every cut `κ > 0` and every gauge `M`. -/
theorem data (P : Split L F w g) {M : E → ℝ} (U : Gauge L M) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b)
    (κ0 : 0 < κ) : Data L M F (ms w g) (nB (J := J) (er w g)) (SB (er w g)) ν (KB κ fun _ => er w g)
      (fun x => ∑ i, ‖er w g i x‖ ^ 2) κ where
  model := P.model
  sM := U.smooth
  M0 := U.nonneg
  leM := U.le
  grad := P.mean
  alg := alg P hN hν
  msr := msr P
  κ0 := κ0
  A0 := fun x => sum_nonneg fun _ _ => sq_nonneg _
  sA := Slow.sum _ (MdlCutLaw.Nm_nonneg P.model.one) fun i _ => (P.se i).slow.pow (MdlCutLaw.Nm_nonneg P.model.one) 2
  damp := fun h h0 b x hA => by
    obtain ⟨M, hM⟩ : ∃ M, M = ∑ i, ‖er w g i x‖ ^ 2 := ⟨_, rfl⟩
    have M0 : 0 ≤ M := by rw [hM]; exact sum_nonneg fun _ _ => sq_nonneg _
    have le : ∀ i, ‖er w g i x‖ ≤ √M := fun i => le_sqrt_of_sq_le (by
      rw [hM]; exact single_le_sum (f := fun i => ‖er w g i x‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))
    refine Kx_near (S := fun a y => Rb (fun i => er w g i y) 1 a) (sum_nonneg fun _ _ => sq_nonneg _) (fun a => Rb_sy)
      (fun a v => Rb_nn hN v) (fun a v => (Rb_top hN le v).trans ?_) hA
    rw [sq_sqrt M0, ← hM]
    gcongr
    linarith

end RTS.MdlRunBatch
