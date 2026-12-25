import RTS.Optimality.PositionCovariance.PositionCovCost
import RTS.Optimality.PositionCovariance.PositionCovExistence
import RTS.Optimality.StrongBatchNoise.StrongNoiseLogistic
import RTS.Optimality.LowerBound.BoundValue

/-!
# Instances of the theorem for errors with a covariance that depends on the position (paper: `thm:strong-general`, `cor:strong-cost`)

* `iso_run`: errors with the covariance `I`. The friction matrix is `(γr + γn) I`, its Poisson equation is that of a constant friction, and
  the theorem is `StrnAlgo.algo`. All hypotheses of `CovaAlgo.algo` hold together.
* `logistic`: logistic regression with the errors of its own scores and a refresh, for every data set. The covariance is that of the scores of
  the data at the position `x`, and `CovaAlgo.low_refresh` is the lower bound of the friction matrix.
* `wave`: the errors `± √D (1 + σ(e_j · x)) e_j` with the logistic function `σ`. Their covariance is the diagonal matrix with the entries
  `(1 + σ(e_j · x))²`. It is at least `I`, and it depends on the position (`wave_varies`). `wave_run`, `wave_law` and `wave_mean` are the
  theorem, the existence of a stationary law and the cost without a refresh.
* `exists_field`: the fields in the bound for the cost exist.
The Poisson equation for `γr + γn Σ(x)` is a hypothesis in `logistic`, `wave_run` and `wave_mean`. `CovaMain` proves it and states them without it.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.CovaInst

open StepExpansion StepBias ChainStep ChainGenerator ChainBounds MinibatchTheorem MinibatchInstances ExplGrad TavgAlgo CutSharp BatchVar
  GrowData GrowKernel StepSplitting DuoMatrix StrnAlgo StrnCase CovaAlgo CurveTaylor
open HypoSize (Target)
open LogisticBias (score err full bd_comp bd_sigmoid)
open ExplThird (tri)
open FricDefs (Solv)

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section iso

variable {ι : Type*} [Fintype ι] {w' : ι → ℝ} {ξ : ι → E → E} {γr γn : ℝ}

omit [FiniteDimensional ℝ E] in
theorem fric_iso (iso : ∀ x e, ∑ i, w' i • ⟪ξ i x, e⟫ • ξ i x = e) (γr γn : ℝ) :
    fric w' ξ γr γn = fun _ => (γr + γn) • ContinuousLinearMap.id ℝ E := by
  funext x; ext a
  rw [fric_apply, iso, ← add_smul]; rfl

variable [MeasurableSpace E] [BorelSpace E] {s : E → E} {U : E → ℝ} {S : ℕ → ℝ} {α ζ : ℝ}

/-- **The Poisson equation for isotropic errors** is that of the constant friction `γr + γn`. -/
theorem solv_iso (g : 0 < γr + γn) (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (iso : ∀ x e, ∑ i, w' i • ⟪ξ i x, e⟫ • ξ i x = e) :
    Solv s (fric w' ξ γr γn) (volume.tilted fun x => -U x) := fun q hq => by
  obtain ⟨φ, t, e⟩ := poisson_space g hU gr hs α0 inw q hq
  exact ⟨φ, t, fun z => by rw [fric_iso iso, genM_one (fun z => sq_nonneg _) t.1, e]⟩

variable {J : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
  {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] {κ : ℝ} {j : ℕ}

/-- **The isotropic case is contained in the theorem.** The statement is `StrnAlgo.algo`, derived from `CovaAlgo.algo`. -/
theorem iso_run (g1 : 0 ≤ γr) (g2 : 0 < γn) (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S)
    (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w' i)
    (w1 : ∑ i, w' i = 1) (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, w' i • ξ i x = 0)
    (iso : ∀ x e, ∑ i, w' i • ⟪ξ i x, e⟫ • ξ i x = e) (hν : ∀ b, ν.real {b} = pp (pr w') b)
    (hj : j = 1 ∨ j = 2 ∧ ∀ x e u, tri w' (fun i => ξ i x) e u = 0) :
    StrongRun.{w} (J := J) ν κ γr γn s ξ (volume.tilted fun x => -U x) j := by
  have g : 0 < γr + γn := by linarith
  have fe := fric_iso iso γr γn
  have q : ∀ x a, ⟪a, fric w' ξ γr γn x a⟫ = (γr + γn) * ‖a‖ ^ 2 := fun x a => by
    rw [fe]; simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq]
  have H := CovaAlgo.algo.{w} g1 g2 hU gr hs α0 inw κ0 hN w0 w1 hξ m0 g (fun x a => (q x a).ge) hν
    (solv_iso g hU gr hs α0 inw iso) hj
  have gen_eq : ∀ {φ : E × E → ℝ}, Test (fun z : E × E => ‖z‖ ^ 2) {0} φ → ∀ z, genM s (fric w' ξ γr γn) φ z = gen s (γr + γn) φ z :=
    fun t z => by rw [fe, genM_one (fun z => sq_nonneg _) t.1]
  intro f hf p A hA
  obtain ⟨⟨φ, t, e⟩, K⟩ := H f hf p A hA
  refine ⟨⟨φ, t, fun z => by rw [← gen_eq t, e]⟩, fun φ t e θ θ0 => ?_⟩
  have := K φ t (fun z => by rw [gen_eq t, e]) θ θ0
  simpa only [q, integral_const_mul, ← mul_assoc] using this

end iso

section wave

/-- The errors `± √D (1 + σ(e_j · x)) e_j` with the logistic function `σ`. -/
noncomputable def wave (i : Ix E) (x : E) : E := (1 + sigmoid ⟪stdOrthonormalBasis ℝ E i.1, x⟫) • axis i x

theorem wave_bd (i : Ix E) : BD (wave (E := E) i) := by
  have a : BD fun x : E => 1 + sigmoid (innerSL ℝ (stdOrthonormalBasis ℝ E i.1) x) := (BD.const 1).add (bd_comp bd_sigmoid _)
  exact a.clm ((1 : ℝ →L[ℝ] ℝ).smulRight (((if i.2 then 1 else -1) * √(Module.finrank ℝ E)) • stdOrthonormalBasis ℝ E i.1))

theorem wave_mean0 (x : E) : ∑ i, wx E i • wave i x = 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun j _ => ?_
  simp [wave, axis, wx]

theorem wave_third (x e u : E) : tri (wx E) (fun i => wave i x) e u = 0 := by
  unfold tri
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [wave, axis, wx, real_inner_smul_left, if_true, Bool.false_eq_true, if_false]
  ring

/-- **The covariance is diagonal** with the entries `(1 + σ(e_j · x))²`. -/
theorem wave_quad [Nontrivial E] (x a : E) : ⟪a, cov (wx E) wave x a⟫ =
    ∑ j, (1 + sigmoid ⟪stdOrthonormalBasis ℝ E j, x⟫) ^ 2 * ⟪stdOrthonormalBasis ℝ E j, a⟫ ^ 2 := by
  have d := dim_pos (E := E)
  have q := sq_sqrt d.le
  rw [cov_quad, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [wave, axis, wx, real_inner_smul_left, if_true, Bool.false_eq_true, if_false, mul_pow, q]
  field_simp; ring

theorem wave_low [Nontrivial E] (x a : E) : 1 * ‖a‖ ^ 2 ≤ ⟪a, cov (wx E) wave x a⟫ := by
  rw [wave_quad, one_mul, ← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right a]
  refine sum_le_sum fun j _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  have := sigmoid_pos ⟪stdOrthonormalBasis ℝ E j, x⟫
  exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)

/-- The covariance depends on the position. -/
theorem wave_varies [Nontrivial E] : ∃ x y : E, cov (wx E) wave x ≠ cov (wx E) wave y := by
  obtain ⟨i⟩ : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0, Module.finrank_pos⟩⟩
  obtain ⟨b, hb⟩ : ∃ b, b = stdOrthonormalBasis ℝ E i := ⟨_, rfl⟩
  have o : ∀ j, ⟪stdOrthonormalBasis ℝ E j, b⟫ = if j = i then 1 else 0 := fun j => by
    rw [hb]; exact (stdOrthonormalBasis ℝ E).inner_eq_ite j i
  refine ⟨0, b, fun h => ?_⟩
  have k : ⟪b, cov (wx E) wave 0 b⟫ = ⟪b, cov (wx E) wave b b⟫ := by rw [h]
  rw [wave_quad, wave_quad] at k
  simp only [o, inner_zero_right, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, if_true] at k
  have := sigmoid_strictMono one_pos
  have := sigmoid_pos 0
  nlinarith

end wave

variable [MeasurableSpace E] [BorelSpace E]
variable {J : Type v} [Fintype J] [DecidableEq J] {κ γr γn : ℝ}

/-- **Fields exist.** For every `f` whose derivatives grow at most exponentially there is a field `X` of the class with
`∇ · X + s · X = f - E_π f`, namely the gradient of a solution of the overdamped Poisson equation. -/
theorem exists_field {U : E → ℝ} {s : E → E} {η lam : ℝ} (T : Target U s η lam) {f : E → ℝ} (hf : OverDeriv.Cx f) :
    ∃ X : E → E, SC (fun z : E × E => ‖z‖ ^ 2) (fun z : E × E => X z.1) ∧
      ∀ x, pdiv s X x = f x - ∫ y, f y ∂volume.tilted fun x => -U x := by
  obtain ⟨w, hw, e⟩ := (InfoValue.of_size T).exists_solution hf
  have cw := hw.smooth
  have V0 : ∀ z : E × E, 0 ≤ ‖z‖ ^ 2 := fun z => sq_nonneg _
  obtain ⟨X, hX⟩ : ∃ X : E → E, X = fun x => ∑ i, fderiv ℝ w x (stdOrthonormalBasis ℝ E i) • stdOrthonormalBasis ℝ E i := ⟨_, rfl⟩
  have d : Differentiable ℝ (fderiv ℝ w) := (cw.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp)
  have dX : ∀ x v, fderiv ℝ X x v = ∑ i, fderiv ℝ (fderiv ℝ w) x v (stdOrthonormalBasis ℝ E i) • stdOrthonormalBasis ℝ E i := fun x v => by
    have h : HasFDerivAt X (∑ i, ((ContinuousLinearMap.apply ℝ ℝ (stdOrthonormalBasis ℝ E i)).comp
        (fderiv ℝ (fderiv ℝ w) x)).smulRight (stdOrthonormalBasis ℝ E i)) x := by
      rw [hX]
      refine HasFDerivAt.fun_sum fun i _ => ?_
      exact (((ContinuousLinearMap.apply ℝ ℝ (stdOrthonormalBasis ℝ E i)).hasFDerivAt).comp x (d x).hasFDerivAt).smul_const _
    rw [h.fderiv]; simp [_root_.sum_apply]
  refine ⟨X, ?_, fun x => ?_⟩
  · rw [hX]
    refine SC.sum _ V0 fun i _ => ?_
    have a : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => fderiv ℝ w z.1 := ExplFull.SC_pos V0 hw.1 (cw.differentiable (by simp))
    exact SC.clm V0 ((1 : ℝ →L[ℝ] ℝ).smulRight (stdOrthonormalBasis ℝ E i))
      (SC.clm V0 (ContinuousLinearMap.apply ℝ ℝ (stdOrthonormalBasis ℝ E i)) a)
  · rw [← e x, pdiv, OverStep.gen, OverStep.lap, ExplNoise.trc, add_comm]
    congr 1
    · rw [hX, inner_sum]
      conv_rhs => rw [← (stdOrthonormalBasis ℝ E).sum_repr' (s x), _root_.map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [inner_smul_right, map_smul, smul_eq_mul, real_inner_comm]; ring
    · refine sum_congr rfl fun i _ => ?_
      rw [dX, inner_sum]
      simp [inner_smul_right, (stdOrthonormalBasis ℝ E).inner_eq_ite]

/-- **Logistic regression with the errors of its own scores**, for every data set `(a i, y i)` and a Gaussian prior of precision `lam`. A batch
consists of independent uniform draws from the data. The covariance of the errors is that of the scores of the data at the position `x`. The
errors at the step `h` are `√(2 B γn / h)` times the errors of the scores. The Poisson equation is the only hypothesis that is left. -/
theorem logistic {I : Type*} [Fintype I] [Nonempty I] (a : I → E) (y : I → ℝ) {lam : ℝ} (l0 : 0 < lam) (g1 : 0 < γr) (g2 : 0 < γn)
    (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) [MeasurableSpace (J → I)] [MeasurableSingletonClass ((J → I) × (J → I))]
    (hS : Solv (full (fun i => score (a i) (y i)) lam)
      (fric (fun _ => (Fintype.card I : ℝ)⁻¹) (err fun i => score (a i) (y i)) γr γn)
      (volume.tilted fun x => -(∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2))) :
    ∃ (ν : Measure ((J → I) × (J → I))) (_ : IsProbabilityMeasure ν), (∀ b, ν.real {b} = pp (pr fun _ => (Fintype.card I : ℝ)⁻¹) b) ∧
      StrongRunM.{w} (J := J) ν κ γr γn (full (fun i => score (a i) (y i)) lam) (err fun i => score (a i) (y i))
        (fric (fun _ => (Fintype.card I : ℝ)⁻¹) (err fun i => score (a i) (y i)) γr γn)
        (volume.tilted fun x => -(∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2)) 1 := by
  have T := logistic_target (E := E) a y l0
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  obtain ⟨w0, w1, bξ, m0⟩ := DuoSize.err_ok fun i => LogisticBias.score_bd (a i) (y i)
  have pr1 : ∑ β : J → I, pr (fun _ : I => (Fintype.card I : ℝ)⁻¹) β = 1 := pr_sum w1
  have pp0 : ∀ b : (J → I) × (J → I), 0 ≤ pp (pr fun _ : I => (Fintype.card I : ℝ)⁻¹) b := fun b =>
    mul_nonneg (prod_nonneg fun j _ => w0 (b.1 j)) (prod_nonneg fun j _ => w0 (b.2 j))
  obtain ⟨ν, hν, h⟩ := law_batch pp0 (by simp only [pp, Fintype.sum_prod_type, ← mul_sum, pr1, mul_one])
  exact ⟨ν, hν, h, algo.{w} g1.le g2 T.smooth T.grad hs α0 inw κ0 hN w0 w1 bξ m0 g1 (low_refresh w0 g2.le) h hS (.inl rfl)⟩

variable [Nontrivial E] {U : E → ℝ} {s : E → E} {η lam : ℝ}

/-- The law of the batch of two halves of independent draws from the errors `wave`. -/
theorem wave_run (T : Target U s η lam) (g1 : 0 ≤ γr) (g2 : 0 < γn) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J)
    (hS : Solv s (fric (wx E) wave γr γn) (volume.tilted fun x => -U x)) :
    ∃ (ν : Measure ((J → Ix E) × (J → Ix E))) (_ : IsProbabilityMeasure ν), (∀ b, ν.real {b} = pp (pr (wx E)) b) ∧
      StrongRunM.{w} (J := J) ν κ γr γn s wave (fric (wx E) wave γr γn) (volume.tilted fun x => -U x) 2 := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  obtain ⟨ν, hν, h⟩ := batch_law (E := E) (J := J)
  have lo : ∀ x a : E, γn * ‖a‖ ^ 2 ≤ ⟪a, fric (wx E) wave γr γn x a⟫ := fun x a => by
    have e : fric (wx E) wave γr γn x a = γr • a + γn • cov (wx E) wave x a := by rw [fric_apply, cov_apply]
    rw [e, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have := mul_le_mul_of_nonneg_left (wave_low x a) g2.le
    nlinarith [mul_nonneg g1 (sq_nonneg ‖a‖)]
  exact ⟨ν, hν, h, algo.{w} g1 g2 T.smooth T.grad hs α0 inw κ0 hN wx_pos wx_sum wave_bd wave_mean0 g2 lo h hS (.inr ⟨rfl, wave_third⟩)⟩

/-- **A stationary law without a refresh** for errors whose covariance depends on the position. No Poisson equation is needed. -/
theorem wave_law (T : Target U s η lam) (g2 : 0 < γn) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) :
    ∃ (ν : Measure ((J → Ix E) × (J → Ix E))) (_ : IsProbabilityMeasure ν), (∀ b, ν.real {b} = pp (pr (wx E)) b) ∧
      ∃ h₂, 0 < h₂ ∧ ∀ h, 0 < h → h ≤ h₂ → ∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧
        Stat {0} (Pk s (nB (J := J) (loud J γn wave h)) ν (KB κ fun _ => loud J γn wave h) 0 h) μ := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  obtain ⟨ν, hν, h⟩ := batch_law (E := E) (J := J)
  refine ⟨ν, hν, h, CovaStat.exists_law le_rfl g2 T.smooth T.grad hs α0 inw κ0 hN wx_pos wx_sum wave_bd wave_mean0 g2 (fun x a => ?_) h⟩
  have e : fric (wx E) wave 0 γn x a = γn • cov (wx E) wave x a := by rw [fric_apply, cov_apply, zero_smul, zero_add]
  rw [e, inner_smul_right]
  have := mul_le_mul_of_nonneg_left (wave_low x a) g2.le
  linarith

/-- **The cost of the posterior mean in the direction `e`** without a refresh, for errors whose covariance depends on the position. For every
field `X` of the class with `∇ · X + s · X = e · x - E_π (e · x)` and every large friction parameter `γn` there is a run from `z₀` for every
small step and every long time, and `k B` times its mean squared error is at most `(2 B γn / h) (E_π [X · Σ X] + ε)`. -/
theorem wave_mean (T : Target U s η lam) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J)
    (hS : ∀ γn, 0 < γn → Solv s (fric (wx E) wave 0 γn) (volume.tilted fun x => -U x)) (e : E) (z₀ : E × E) {X : E → E}
    (sX : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => X z.1)
    (l : ∀ x, pdiv s X x = ⟪e, x⟫ - ∫ y, ⟪e, y⟫ ∂volume.tilted fun x => -U x) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ (ν : Measure ((J → Ix E) × (J → Ix E))) (_ : IsProbabilityMeasure ν), (∀ b, ν.real {b} = pp (pr (wx E)) b) ∧
      ∃ Γ : ℝ, 0 < Γ ∧ ∀ γn, Γ ≤ γn → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ k : ℕ, 0 < k → 1 ≤ δ * (k * h) →
        k * h * h ^ 2 ≤ δ → ∃ (Q : Measure ((E × E) × (ℕ → ((J → Ix E) × (J → Ix E)) × E))) (ℱ : Filtration ℕ inferInstance) (u : _) (z : _),
          IsProbabilityMeasure Q ∧ Run Q ℱ (fun i x => s x + loud J γn wave h i x) ν h 0 κ (dirac z₀) u z ∧
          k * (2 * Fintype.card J) *
              ∫ o, ((∑ i ∈ range k, ⟪e, (z (i + 1) o).1⟫) / k - ∫ x, ⟪e, x⟫ ∂volume.tilted fun x => -U x) ^ 2 ∂Q ≤
            2 * (2 * Fintype.card J) * γn / h * ((∫ x, ⟪X x, cov (wx E) wave x (X x)⟫ ∂volume.tilted fun x => -U x) + ε) := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  obtain ⟨ν, hν, h⟩ := batch_law (E := E) (J := J)
  have gr : ∀ x : E, |⟪e, x⟫| ≤ ‖e‖ * (1 + ‖x‖ ^ 2) ^ 1 := fun x => by
    refine (abs_real_inner_le_norm e x).trans ?_
    gcongr
    nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
  obtain ⟨Γ, Γ0, H⟩ := CovaCost.optimal.{max u v} (J := J) (ν := ν) (j := 2) T.smooth T.grad hs α0 inw κ0 hN wx_pos wx_sum wave_bd wave_mean0
    one_pos wave_low h hS (.inr ⟨rfl, wave_third⟩) (ExplSize.mean_fn (E := E) e).1 gr sX l z₀ ε0
  refine ⟨ν, hν, h, Γ, Γ0, fun γn hγ => ?_⟩
  obtain ⟨δ, δ0, D⟩ := H γn hγ
  refine ⟨δ, δ0, fun h h0 h1 k hk c1 c2 => ?_⟩
  obtain ⟨Q, ℱ, u, z, hQ, R⟩ := run_exists (J := J) (ν := ν) (fun i x => s x + loud J γn wave h i x) h 0 κ (dirac z₀)
  exact ⟨Q, ℱ, u, z, hQ, R, D h h0 h1 k hk c1 c2 Q ℱ u z R⟩

end RTS.CovaInst
