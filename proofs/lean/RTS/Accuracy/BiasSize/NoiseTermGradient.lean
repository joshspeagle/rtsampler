import RTS.Accuracy.BiasSize.PoissonVelocityGradient
import RTS.Models.ModelAlgorithm.ModelStepAlgebra
import RTS.Bias.ShortTrajectories.ShortLengthsFromOne

/-!
# The noise term as a velocity gradient (paper: `prop:bias-size`)

`noise_ibp`: the mean of the noise term of `thm:minibatch` is `E⟨∇_v φ, X⟩` with an explicit field `X`, by integration by parts
in the velocity. `cs_bound`: the Cauchy-Schwarz inequality for such means.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.ExplNoise

open DerivNorm ChainPoisson ChainGenerator StepExpansion RandomStep GaussIBP StepBias StepSplitting SplitStep ExplGrad MdlRunVel MdlRunAlg
open KineticRefresh (SC_dir mv)
open CurveTaylor (dir)
open BiasTerm (nf)
open BiasFormula (Prd noiseTerm)
open GrowTerm (Alg fld_nf)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : E × E → ℝ} {Γ : Set E}
  {Cv γ : ℝ}

/-- The trace. -/
noncomputable def trc (A : E →L[ℝ] E) : ℝ := ∑ i, ⟪stdOrthonormalBasis ℝ E i, A (stdOrthonormalBasis ℝ E i)⟫

/-- Two smooth functions that agree at one position have the same derivatives in the velocity there. -/
theorem fiber_deriv {G G' : E × E → ℝ} (hG : ContDiff ℝ ∞ G) (hG' : ContDiff ℝ ∞ G') {x : E}
    (h : ∀ v, G (x, v) = G' (x, v)) (v c : E) : fderiv ℝ G (x, v) (0, c) = fderiv ℝ G' (x, v) (0, c) := by
  rw [← ((hG.differentiable (by simp)).differentiableAt (x := (x, v))).lineDeriv_eq_fderiv,
    ← ((hG'.differentiable (by simp)).differentiableAt (x := (x, v))).lineDeriv_eq_fderiv, lineDeriv, lineDeriv]
  have : ∀ t : ℝ, ((x, v) : E × E) + t • ((0 : E), c) = (x, v + t • c) := fun t => by simp
  simp only [this, h]

theorem SC_smul (hV : ∀ z, 0 ≤ V z) {f : E × E → ℝ} {Y : E × E → E} (hf : SC V f) (hY : SC V Y) :
    SC V fun z => f z • Y z := by
  have a : SC V fun z => ContinuousLinearMap.lsmul ℝ ℝ (E := E) (f z) := SC.clm hV _ hf
  exact StepSplitting.SC.app a hY

theorem SC_trc (hV : ∀ z, 0 ≤ V z) {A : E × E → E →L[ℝ] E} (hA : SC V A) : SC V fun z => trc (A z) :=
  SC.sum _ hV fun i _ => SC_inner hV (SC.const hV _) (StepSplitting.SC.app hA (SC.const hV _))

theorem int_three {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g k : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hk : Integrable k μ) (a b c : ℝ) :
    ∫ z, (a * f z + b * g z - c * k z) ∂μ = a * ∫ z, f z ∂μ + b * ∫ z, g z ∂μ - c * ∫ z, k z ∂μ := by
  have h1 : Integrable (fun z => a * f z + b * g z) μ := (hf.const_mul a).add (hg.const_mul b)
  rw [integral_sub h1 (hk.const_mul c), integral_add (hf.const_mul a) (hg.const_mul b), integral_const_mul,
    integral_const_mul, integral_const_mul]

section fiber
variable [MeasurableSpace E] [BorelSpace E]

/-- Integration by parts for a derivative along a linear field in the velocity. -/
theorem lin_ibp (Q : Vel V Cv) {ψ : E × E → ℝ} (h : SC V ψ) (x : E) (A : E →L[ℝ] E) :
    Integrable (fun v => (⟪v, A v⟫ - trc A) * ψ (x, v)) (stdGaussian E) ∧
    Integrable (fun v => fderiv ℝ ψ (x, v) (0, A v)) (stdGaussian E) ∧
    ∫ v, fderiv ℝ ψ (x, v) (0, A v) ∂stdGaussian E = ∫ v, (⟪v, A v⟫ - trc A) * ψ (x, v) ∂stdGaussian E := by
  let b := stdOrthonormalBasis ℝ E
  have V0 := Q.nonneg
  have sL : ∀ i, SC V fun z : E × E => ⟪b i, A z.2⟫ := fun i =>
    SC_inner V0 (SC.const V0 _) (SC.clm V0 A (SC_snd Q))
  have sψ : ∀ i, SC V fun z : E × E => ⟪b i, A z.2⟫ * ψ z := fun i => SC_mul V0 (sL i) h
  have k := fun i => vel_ibp Q (sψ i) x (b i)
  have l := vel_ibp Q h x 0
  -- the function itself is integrable in the velocity
  have m : ∀ v, mv (x, 0) 0 1 v = (x, v) := fun v => by simp [mv]
  have i0 : Integrable (fun v => ψ (x, v)) (stdGaussian E) := by
    have := Um_int Q h.1.continuous h.slow' (x, 0) le_rfl zero_le_one zero_le_one le_rfl
    simpa only [m] using this
  have dd : ∀ i v, dir (0, b i) (fun z : E × E => ⟪b i, A z.2⟫ * ψ z) (x, v) =
      ⟪b i, A (b i)⟫ * ψ (x, v) + ⟪b i, A v⟫ * dir (0, b i) ψ (x, v) := fun i v => by
    have h1 : HasFDerivAt (fun z : E × E => ⟪b i, A z.2⟫)
        (((innerSL ℝ (b i)).comp A).comp (ContinuousLinearMap.snd ℝ E E)) (x, v) :=
      (((innerSL ℝ (b i)).comp A).comp (ContinuousLinearMap.snd ℝ E E)).hasFDerivAt
    have h2 : HasFDerivAt ψ (fderiv ℝ ψ (x, v)) (x, v) := (h.1.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h3 : HasFDerivAt (fun z : E × E => ⟪b i, A z.2⟫ * ψ z) _ (x, v) := h1.mul h2
    rw [dir, h3.fderiv]
    simp [dir]; ring
  have ev : ∀ v, fderiv ℝ ψ (x, v) (0, A v) = ∑ i, ⟪b i, A v⟫ * dir (0, b i) ψ (x, v) := fun v => by
    rw [← gv_inner, gv, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, conj_trivial, mul_comm]
  have ew : ∀ v, ⟪v, A v⟫ = ∑ i, ⟪v, b i⟫ * ⟪b i, A v⟫ := fun v => (b.sum_inner_mul_inner v (A v)).symm
  have e1 : ∀ v, fderiv ℝ ψ (x, v) (0, A v) =
      ∑ i, (dir (0, b i) (fun z : E × E => ⟪b i, A z.2⟫ * ψ z) (x, v) - ⟪b i, A (b i)⟫ * ψ (x, v)) := fun v => by
    rw [ev]; exact sum_congr rfl fun i _ => by rw [dd]; ring
  have e2 : ∀ v, (⟪v, A v⟫ - trc A) * ψ (x, v) =
      ∑ i, (⟪v, b i⟫ * (⟪b i, A v⟫ * ψ (x, v)) - ⟪b i, A (b i)⟫ * ψ (x, v)) := fun v => by
    rw [ew, trc, sub_mul, sum_mul, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have j1 : ∀ i, Integrable (fun v => dir (0, b i) (fun z : E × E => ⟪b i, A z.2⟫ * ψ z) (x, v) -
      ⟪b i, A (b i)⟫ * ψ (x, v)) (stdGaussian E) := fun i => (k i).2.1.sub (i0.const_mul _)
  have j2 : ∀ i, Integrable (fun v => ⟪v, b i⟫ * (⟪b i, A v⟫ * ψ (x, v)) - ⟪b i, A (b i)⟫ * ψ (x, v))
      (stdGaussian E) := fun i => (k i).1.sub (i0.const_mul _)
  simp only [e1, e2]
  refine ⟨integrable_finsetSum _ fun i _ => j2 i, integrable_finsetSum _ fun i _ => j1 i, ?_⟩
  rw [integral_finsetSum _ fun i _ => j1 i, integral_finsetSum _ fun i _ => j2 i]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_sub (k i).2.1 (i0.const_mul _), integral_sub (k i).1 (i0.const_mul _), (k i).2.2]

/-- Two derivatives in one velocity direction. -/
theorem two_ibp (Q : Vel V Cv) {ψ : E × E → ℝ} (h : SC V ψ) (x e : E) :
    Integrable (fun v => (⟪e, v⟫ ^ 2 - ‖e‖ ^ 2) * ψ (x, v)) (stdGaussian E) ∧
    Integrable (fun v => dir (0, e) (dir (0, e) ψ) (x, v)) (stdGaussian E) ∧
    ∫ v, dir (0, e) (dir (0, e) ψ) (x, v) ∂stdGaussian E = ∫ v, (⟪e, v⟫ ^ 2 - ‖e‖ ^ 2) * ψ (x, v) ∂stdGaussian E := by
  obtain ⟨i1, i2, i3⟩ := vel_ibp Q (SC_dir Q.nonneg (0, e) h) x e
  obtain ⟨j1, j2, j3⟩ := lin_ibp Q h x ((innerSL ℝ e).smulRight e)
  have a : ∀ v, ⟪v, (innerSL ℝ e).smulRight e v⟫ - trc ((innerSL ℝ e).smulRight e) = ⟪e, v⟫ ^ 2 - ‖e‖ ^ 2 := fun v => by
    have t : trc ((innerSL ℝ e).smulRight e) = ‖e‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← OrthonormalBasis.sum_inner_mul_inner (stdOrthonormalBasis ℝ E) e e, trc]
      refine sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.smulRight_apply, inner_smul_right, innerSL_apply_apply]
    rw [t, ContinuousLinearMap.smulRight_apply, inner_smul_right, innerSL_apply_apply, real_inner_comm e v]; ring
  have d : ∀ v, fderiv ℝ ψ (x, v) (0, (innerSL ℝ e).smulRight e v) = ⟪v, e⟫ * dir (0, e) ψ (x, v) := fun v => by
    have : ((0 : E), (innerSL ℝ e).smulRight e v) = ⟪e, v⟫ • ((0 : E), e) := by simp
    rw [this, map_smul, smul_eq_mul, real_inner_comm]; rfl
  simp only [a, d] at j1 j2 j3
  exact ⟨j1, i2, by rw [← i3, j3]⟩

end fiber

section noise
variable {β : Type*} [Fintype β] [MeasurableSpace β] {s : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E} {ν : Measure β}

/-- The conditions of `StepSplitting.Noise` contain those of `GrowTerm.Alg`. -/
theorem _root_.RTS.StepSplitting.Noise.alg {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R : ℝ} (H : Noise V Γ s n S ν Kh h₀ R) : Alg V Γ s n S ν :=
  ⟨H.scs, H.scn, H.scS, H.ps, H.pn, H.pS, H.mean, H.cov⟩

/-- The part of the field that belongs to one batch. -/
noncomputable def Xb (s : E → E) (n : β → E → E) (S : β → E → E →L[ℝ] E) (b : β) (z : E × E) : E :=
  (1 / 4 : ℝ) • S b z.1 (s z.1) + (1 / 6 * (⟪n b z.1, z.2⟫ ^ 2 - ‖n b z.1‖ ^ 2) -
    1 / 2 * (⟪z.2, S b z.1 z.2⟫ - trc (S b z.1))) • n b z.1

/-- **The field** of the noise term. -/
noncomputable def X (s : E → E) (n : β → E → E) (S : β → E → E →L[ℝ] E) (ν : Measure β) (z : E × E) : E :=
  ∑ b, ν.real {b} • Xb s n S b z

theorem SC_Xb (Q : Vel V Cv) (H : Alg V Γ s n S ν) (b : β) : SC V (Xb s n S b) := by
  have V0 := Q.nonneg
  have a := (StepSplitting.SC.app (H.scS b) H.scs).smul (1 / 4 : ℝ)
  have i1 : SC V fun z : E × E => ⟪n b z.1, z.2⟫ := SC_inner V0 (H.scn b) (SC_snd Q)
  have i2 : SC V fun z : E × E => ⟪n b z.1, z.2⟫ ^ 2 + (-1 : ℝ) • ‖n b z.1‖ ^ 2 := by
    refine SC.add ?_ ((SC_normsq V0 (H.scn b)).smul (-1))
    simp only [pow_two]; exact SC_mul V0 i1 i1
  have i3 : SC V fun z : E × E => ⟪z.2, S b z.1 z.2⟫ + (-1 : ℝ) • trc (S b z.1) :=
    (SC_inner V0 (SC_snd Q) (StepSplitting.SC.app (H.scS b) (SC_snd Q))).add ((SC_trc V0 (H.scS b)).smul (-1))
  have c := (i2.smul (1 / 6 : ℝ)).add (i3.smul (-(1 / 2) : ℝ))
  have := a.add (SC_smul V0 c (H.scn b))
  refine cast (congrArg (SC V) (funext fun z => ?_)) this
  simp only [Xb, smul_eq_mul]
  congr 2; ring

theorem SC_X (Q : Vel V Cv) (H : Alg V Γ s n S ν) : SC V (X s n S ν) :=
  SC.sum _ Q.nonneg fun b _ => (SC_Xb Q H b).smul _

theorem SC_noiseTerm (Q : Vel V Cv) (H : Alg V Γ s n S ν) {φ : E × E → ℝ} (h : SC V φ) :
    SC V (noiseTerm s n S ν φ) := by
  refine SC.sum _ Q.nonneg fun b _ => ?_
  have f := (fld_nf Q.nonneg H b).sc
  have a1 : SC V fun z : E × E => fderiv ℝ φ z (0, S b z.1 (s z.1)) :=
    h.along (SC.up Q.nonneg (StepSplitting.SC.app (H.scS b) H.scs))
  have a2 := ((h.along f).along f).along f
  have a3 : SC V fun z : E × E => fderiv ℝ (along (nf n b) φ) z (0, S b z.1 z.2) :=
    (h.along f).along (SC.up Q.nonneg (StepSplitting.SC.app (H.scS b) (SC_snd Q)))
  have := (((a1.smul (1 / 4 : ℝ)).add (a2.smul (1 / 6 : ℝ))).add (a3.smul (-(1 / 2) : ℝ))).smul (ν.real {b})
  refine cast (congrArg (SC V) (funext fun z => ?_)) this
  simp only [smul_eq_mul]; ring

variable [MeasurableSpace E] [BorelSpace E]

/-- Integration by parts at a fixed position. -/
theorem noise_fiber (Q : Vel V Cv) (H : Alg V Γ s n S ν) {φ : E × E → ℝ} (h : SC V φ) (x : E) :
    ∫ v, noiseTerm s n S ν φ (x, v) ∂stdGaussian E = ∫ v, ⟪gv φ (x, v), X s n S ν (x, v)⟫ ∂stdGaussian E := by
  have V0 := Q.nonneg
  have m : ∀ v, mv (x, 0) 0 1 v = (x, v) := fun v => by simp [mv]
  have fi : ∀ {g : E × E → ℝ}, SC V g → Integrable (fun v => g (x, v)) (stdGaussian E) := fun {g} hg => by
    have := Um_int Q hg.1.continuous hg.slow' (x, 0) le_rfl zero_le_one zero_le_one le_rfl
    simpa only [m] using this
  let ψ : β → E × E → ℝ := fun b => dir (0, n b x) φ
  have sψ : ∀ b, SC V (ψ b) := fun b => SC_dir V0 _ h
  have sn : ∀ b, SC V (nf n b) := fun b => (fld_nf V0 H b).sc
  -- the derivatives along the frozen field
  have f1 : ∀ b v, along (nf n b) φ (x, v) = ψ b (x, v) := fun b v => rfl
  have f2 : ∀ b v, along (nf n b) (along (nf n b) φ) (x, v) = dir (0, n b x) (ψ b) (x, v) := fun b v =>
    fiber_deriv (h.along (sn b)).1 (sψ b).1 (f1 b) v (n b x)
  have f3 : ∀ b v, along (nf n b) (along (nf n b) (along (nf n b) φ)) (x, v) =
      dir (0, n b x) (dir (0, n b x) (ψ b)) (x, v) := fun b v =>
    fiber_deriv ((h.along (sn b)).along (sn b)).1 (SC_dir V0 _ (sψ b)).1 (f2 b) v (n b x)
  have f4 : ∀ b v w, fderiv ℝ (along (nf n b) φ) (x, v) (0, w) = fderiv ℝ (ψ b) (x, v) (0, w) := fun b v w =>
    fiber_deriv (h.along (sn b)).1 (sψ b).1 (f1 b) v w
  have k2 := fun b => two_ibp Q (sψ b) x (n b x)
  have k3 := fun b => lin_ibp Q (sψ b) x (S b x)
  have k1 : ∀ b, Integrable (fun v => fderiv ℝ φ (x, v) (0, S b x (s x))) (stdGaussian E) := fun b =>
    fi (SC_dir V0 (0, S b x (s x)) h)
  have pt : ∀ b v, ⟪gv φ (x, v), Xb s n S b (x, v)⟫ = 1 / 4 * fderiv ℝ φ (x, v) (0, S b x (s x)) +
      1 / 6 * ((⟪n b x, v⟫ ^ 2 - ‖n b x‖ ^ 2) * ψ b (x, v)) - 1 / 2 * ((⟪v, S b x v⟫ - trc (S b x)) * ψ b (x, v)) :=
    fun b v => by
      have : ψ b (x, v) = fderiv ℝ φ (x, v) (0, n b x) := rfl
      rw [Xb, inner_add_right, inner_smul_right, inner_smul_right, gv_inner, gv_inner, this]; ring
  have iL : ∀ b, Integrable (fun v => ν.real {b} * (1 / 4 * fderiv ℝ φ (x, v) (0, S b x (s x)) +
      1 / 6 * dir (0, n b x) (dir (0, n b x) (ψ b)) (x, v) - 1 / 2 * fderiv ℝ (ψ b) (x, v) (0, S b x v)))
      (stdGaussian E) := fun b =>
    ((((k1 b).const_mul _).add ((k2 b).2.1.const_mul _)).sub ((k3 b).2.1.const_mul _)).const_mul _
  have iR : ∀ b, Integrable (fun v => ν.real {b} * (1 / 4 * fderiv ℝ φ (x, v) (0, S b x (s x)) +
      1 / 6 * ((⟪n b x, v⟫ ^ 2 - ‖n b x‖ ^ 2) * ψ b (x, v)) - 1 / 2 * ((⟪v, S b x v⟫ - trc (S b x)) * ψ b (x, v))))
      (stdGaussian E) := fun b =>
    ((((k1 b).const_mul _).add ((k2 b).1.const_mul _)).sub ((k3 b).1.const_mul _)).const_mul _
  have eL : ∀ v, noiseTerm s n S ν φ (x, v) = ∑ b, ν.real {b} * (1 / 4 * fderiv ℝ φ (x, v) (0, S b x (s x)) +
      1 / 6 * dir (0, n b x) (dir (0, n b x) (ψ b)) (x, v) - 1 / 2 * fderiv ℝ (ψ b) (x, v) (0, S b x v)) := fun v => by
    simp only [noiseTerm, f3, f4]
  have eR : ∀ v, ⟪gv φ (x, v), X s n S ν (x, v)⟫ = ∑ b, ν.real {b} * (1 / 4 * fderiv ℝ φ (x, v) (0, S b x (s x)) +
      1 / 6 * ((⟪n b x, v⟫ ^ 2 - ‖n b x‖ ^ 2) * ψ b (x, v)) - 1 / 2 * ((⟪v, S b x v⟫ - trc (S b x)) * ψ b (x, v))) :=
    fun v => by simp only [X, inner_sum, inner_smul_right, pt]
  simp only [eL, eR]
  rw [integral_finsetSum _ fun b _ => iL b, integral_finsetSum _ fun b _ => iR b]
  refine sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, integral_const_mul, int_three (k1 b) (k2 b).2.1 (k3 b).2.1, int_three (k1 b) (k2 b).1 (k3 b).1,
    (k2 b).2.2, (k3 b).2.2]

variable {pr : Measure E}

/-- **The noise term in the mean** is the mean of `⟨∇_v φ, X⟩`. -/
theorem noise_ibp (Q : Vel V Cv) (P : Prd V Γ s pr) (H : Alg V Γ s n S ν) {φ : E × E → ℝ} (h : SC V φ) :
    ∫ z, noiseTerm s n S ν φ z ∂pr.prod (stdGaussian E) = ∫ z, ⟪gv φ z, X s n S ν z⟫ ∂pr.prod (stdGaussian E) := by
  have := P.prob
  rw [integral_prod _ (P.int _ (SC_noiseTerm Q H h)),
    integral_prod _ (P.int _ (SC_inner Q.nonneg (SC_gv Q.nonneg h) (SC_X Q H)))]
  exact integral_congr_ae (.of_forall fun x => noise_fiber Q H h x)

/-- Cauchy-Schwarz for the mean of an inner product. -/
theorem cs_bound (Q : Vel V Cv) (P : Prd V Γ s pr) {A W : E × E → E} (hA : SC V A) (hW : SC V W) :
    |∫ z, ⟪A z, W z⟫ ∂pr.prod (stdGaussian E)| ≤
      √(∫ z, ‖A z‖ ^ 2 ∂pr.prod (stdGaussian E)) * √(∫ z, ‖W z‖ ^ 2 ∂pr.prod (stdGaussian E)) := by
  have := P.prob
  have V0 := Q.nonneg
  have mem : ∀ {Y : E × E → E}, SC V Y → MemLp (fun z => ‖Y z‖) 2 (pr.prod (stdGaussian E)) := fun {Y} hY =>
    (memLp_two_iff_integrable_sq hY.1.continuous.norm.aestronglyMeasurable).mpr (P.int _ (SC_normsq V0 hY))
  obtain ⟨i, k⟩ := GapSmall.cs (mem hA) (mem hW)
  refine le_trans ?_ ((le_abs_self _).trans k)
  refine (abs_integral_le_integral_abs).trans (integral_mono (P.int _ (SC_inner V0 hA hW)).abs i fun z => ?_)
  exact abs_real_inner_le_norm _ _

end noise

end RTS.ExplNoise
