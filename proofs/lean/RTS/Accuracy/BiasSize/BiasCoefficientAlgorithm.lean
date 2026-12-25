import RTS.Accuracy.BiasSize.BiasCoefficientBound
import RTS.Accuracy.Contraction.LogisticContraction

/-!
# The bias coefficient of Algorithm 2 on strongly log-concave targets (paper: `prop:bias-size`)

`space_size`: the bounds for the coefficients of `thm:minibatch` on the whole space and every batch.
`algo_size`: the closed form for Algorithm 2 with two halves of `N` independent draws, `B = 2 N`.
`mean_fn`, `var_fn`: the test functions `⟨e, x⟩` and `⟨e, x - c⟩²` belong to the class, and `E|∇f|²` is `|e|²` and
`4 |e|² E⟨e, x - c⟩²`. `logistic_size`: logistic regression with a Gaussian prior satisfies all hypotheses.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.ExplSize

open KineticRefresh StepExpansion StepSplitting SplitStep MinibatchBias BatchVar ExplGrad ExplNoise ExplThird ExplAlgo ExplFull
  ExplBound MinibatchTheorem MinibatchInstances NfxBias AlgoTwo
open ChainBounds (Force)
open ChainStep (Pk)
open CutSharp (nv Rb pp BatchP Kx half_batch batch_ok bd_av bd_Rb law_batch BD)
open GaussIBP (SC_linear slow_sq)
open LogisticBias (err score loss)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section space
variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  {n : β → E → E} {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν]
  {Kh : ℝ → β → E → E →L[ℝ] E} {M' : ℕ → ℝ} {h₀ R γ m M : ℝ} {U : E → ℝ} {s : E → E} {S : ℕ → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- A strongly log-concave target points inward. -/
theorem inward (hs : ContDiff ℝ ∞ s) (sym : ∀ x a c, ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫) (m0 : 0 < m) (mM : m ≤ M)
    (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) (hi : ∀ x w, -⟪fderiv ℝ s x w, w⟫ ≤ M * ‖w‖ ^ 2) (x : E) :
    ⟪x, s x⟫ ≤ -(m / 2) * ‖x‖ ^ 2 + ‖s 0‖ ^ 2 / (2 * m) := by
  have T : RateTarget.Tgt s m M := RateTarget.tgt_of_hessian (H := fun x => -(fderiv ℝ s x)) m0 mM
    (fun x => by rw [neg_neg]; exact (hs.differentiable (by simp)).differentiableAt.hasFDerivAt)
    (fun x u v => by rw [_root_.neg_apply, _root_.neg_apply, inner_neg_left, inner_neg_right, sym])
    (fun x v => by rw [_root_.neg_apply, inner_neg_left]; exact lo x v)
    (fun x v => by rw [_root_.neg_apply, inner_neg_left]; exact hi x v)
  have a := T.mono x 0
  rw [sub_zero, inner_sub_left, real_inner_comm x (s x)] at a
  have b : ⟪s 0, x⟫ ≤ ‖s 0‖ * ‖x‖ := real_inner_le_norm _ _
  have c : ‖s 0‖ * ‖x‖ ≤ m / 2 * ‖x‖ ^ 2 + ‖s 0‖ ^ 2 / (2 * m) := by
    have : m / 2 * ‖x‖ ^ 2 + ‖s 0‖ ^ 2 / (2 * m) - ‖s 0‖ * ‖x‖ = (m * ‖x‖ - ‖s 0‖) ^ 2 / (2 * m) := by field_simp; ring
    have : 0 ≤ (m * ‖x‖ - ‖s 0‖) ^ 2 / (2 * m) := by positivity
    linarith
  linarith

/-- **The size of the bias coefficient** on the whole space, for every batch. `b₀` is the coefficient of the full-gradient chain
and `b` the coefficient of the mini-batch chain. -/
theorem space_size (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (m0 : 0 < m) (mM : m ≤ M)
    (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) (hi : ∀ x w, -⟪fderiv ℝ s x w, w⟫ ≤ M * ‖w‖ ^ 2) (γ0 : 0 < γ)
    (g1 : √M - √m < γ) (B : BatchP ({0} : Set E) n Sh ν Kh M' h₀ R) :
    ∃ h₁, 0 < h₁ ∧ (∀ h, 0 < h → h ≤ h₁ → One {0} (Pk s n ν Kh γ h) ∧ One {0} (fullG s γ h)) ∧
      ∀ f : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1) → ∃ b₀ b : ℝ,
        Order2 {0} (volume.tilted fun x => -U x) (fullG s γ) h₁ f b₀ ∧
        Order2 {0} (volume.tilted fun x => -U x) (Pk s n ν Kh γ) h₁ f b ∧
        |b - b₀| ≤ fac m M γ * √(∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂volume.tilted fun x => -U x) *
          √(∫ x, ∫ v, ‖X s n Sh ν (x, v)‖ ^ 2 ∂stdGaussian E ∂volume.tilted fun x => -U x) ∧
        |b| ≤ fac m M γ * √(∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂volume.tilted fun x => -U x) *
          √(∫ x, ∫ v, ‖W0 s (x, v) + X s n Sh ν (x, v)‖ ^ 2 ∂stdGaussian E ∂volume.tilted fun x => -U x) := by
  have inw := inward hs.smooth (hess_sym hU gr hs.smooth) m0 mM lo hi
  obtain ⟨h₁, h10, O, F⟩ := NfxBias.space γ0 hU gr hs (half_pos m0) inw B
  obtain ⟨c, G⟩ := good_space γ0 hU gr hs (half_pos m0) inw
  refine ⟨h₁, h10, O, fun f hf => ?_⟩
  obtain ⟨⟨φ, t, e⟩, b₀, o₀, A⟩ := F f hf
  obtain ⟨q, o, -⟩ := A φ t e
  have k := good_size G B (hU.add contDiff_const) (fun x w => by rw [fderiv_add_const, gr]) hs.smooth m0 mM lo hi γ0 g1 t e
  rw [tilt_const] at k
  refine ⟨b₀, _, o₀, o, ?_, ?_⟩
  · rw [sub_sub_cancel_left, abs_neg]; exact k.1
  · rw [q, ← neg_add', abs_neg]; exact k.2

omit [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] [IsProbabilityMeasure ν] in
/-- **The velocity gradient of every solution** of the Poisson equation with right side `f(x) - c` on the whole space. -/
theorem space_grad (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (m0 : 0 < m) (mM : m ≤ M)
    (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) (hi : ∀ x w, -⟪fderiv ℝ s x w, w⟫ ≤ M * ‖w‖ ^ 2) (γ0 : 0 < γ)
    (g1 : √M - √m < γ) {φ : E × E → ℝ} (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) {f : E → ℝ} {c : ℝ}
    (e : ∀ z, ChainGenerator.gen s γ φ z = f z.1 - c) :
    √(∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) ≤
      fac m M γ * √(∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂volume.tilted fun x => -U x) := by
  have sym := hess_sym hU gr hs.smooth
  obtain ⟨c₀, g', W, S', a, κ, K, L, C, c', T, hc, q1, q2⟩ := good_space γ0 hU gr hs (half_pos m0)
    (inward hs.smooth sym m0 mM lo hi)
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
  obtain ⟨θ, θ0, iV⟩ := T.iV
  have Q := quad_of_sys Y
  have P := TargetLaw.prd Q T.base T.smooth T.grad T.pU T.iU (scs T) θ0 iV
  have k := grad_all Q P (scs T) T.ps hs.smooth sym m0 mM lo hi γ0 g1 (test_swap hc q2 h) e
  rwa [tilt_const] at k

end space

section gauss

/-- **The bound is an equality** for the Gaussian target `L = m |x|² / 2` and linear functions, at every `γ`. -/
theorem gauss_eq {m : ℝ} (γ : ℝ) (m0 : 0 < m) (e : E) :
    ∃ φ : E × E → ℝ, (∀ z, ChainGenerator.gen (fun x : E => -(m • x)) γ φ z =
        ⟪e, z.1⟫ - ∫ x, ⟪e, x⟫ ∂volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) ∧
      ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)).prod (stdGaussian E) =
        (m⁻¹) ^ 2 * ∫ x, ‖fderiv ℝ (fun x : E => ⟪e, x⟫) x‖ ^ 2 ∂volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2) := by
  have z0 : ∫ x, ⟪e, x⟫ ∂volume.tilted (fun x : E => -(m / 2 * ‖x‖ ^ 2)) = 0 := by
    rw [integral_tilted]
    have := integral_neg_eq_self (fun x : E => (exp (-(m / 2 * ‖x‖ ^ 2)) / ∫ x : E, exp (-(m / 2 * ‖x‖ ^ 2))) • ⟪e, x⟫) volume
    simp only [norm_neg, inner_neg_right, smul_neg, integral_neg] at this
    linarith
  obtain ⟨a, b⟩ := sharp m0 γ e
  refine ⟨_, fun z => by rw [z0, sub_zero]; exact a z, ?_⟩
  simp only [b, inv_pow, integral_const_mul]
  congr 1
  rw [integral_fun_fst (μ := volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) (ν := stdGaussian E)
    fun x => ‖fderiv ℝ (fun x : E => ⟪e, x⟫) x‖ ^ 2]
  simp

end gauss

section algorithm
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem quadN : Quad (fun z : E × E => ‖z‖ ^ 2) 2 := by
  refine ⟨by fun_prop, fun z => sq_nonneg _, by norm_num, fun z w => ?_, fun z => ?_⟩
  · have := norm_add_le z w
    have := sq_nonneg (‖z‖ - ‖w‖)
    nlinarith [norm_nonneg (z + w), norm_nonneg z, norm_nonneg w]
  · have := norm_snd_le z
    nlinarith [norm_nonneg z.2, norm_nonneg z]

/-- **The bounds for Algorithm 2** with two halves of `N` independent draws, `B = 2 N`, for a target `π ∝ exp (-U)` with the
score `s`. `ξ i x` is the error of the `i`-th score at `x`, `w i` its probability and `κ` the cut. -/
def Size (U : E → ℝ) (s : E → E) (w : ι → ℝ) (ξ : ι → E → E) [MeasurableSpace (J → ι)] (ν : Measure ((J → ι) × (J → ι)))
    (κ γ m M : ℝ) : Prop :=
  ∃ h₁, 0 < h₁ ∧ (∀ h, 0 < h → h ≤ h₁ → One {0} (Pk s (fun b x => nv (av fun i => ξ i x) b) ν
        (Kx κ fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a) γ h) ∧ One {0} (fullG s γ h)) ∧
    ∀ f : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1) → ∃ b₀ b : ℝ,
      Order2 {0} (volume.tilted fun x => -U x) (fullG s γ) h₁ f b₀ ∧
      Order2 {0} (volume.tilted fun x => -U x) (Pk s (fun b x => nv (av fun i => ξ i x) b) ν
        (Kx κ fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a) γ) h₁ f b ∧
      |b - b₀| ≤ fac m M γ * √(∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂volume.tilted fun x => -U x) *
        √(∫ x, (‖Cv w (fun i => ξ i x) (s x)‖ ^ 2 / (16 * (2 * Fintype.card J : ℝ) ^ 2) +
          2 * T3 w (fun i => ξ i x) / (9 * (2 * Fintype.card J : ℝ) ^ 4)) ∂volume.tilted fun x => -U x) ∧
      |b| ≤ fac m M γ * √(∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂volume.tilted fun x => -U x) *
        √(∫ x, (‖dd s w ξ (2 * Fintype.card J) x‖ ^ 2 + 2 * G3 s w ξ (2 * Fintype.card J) x) ∂volume.tilted fun x => -U x)

/-- **The size of the bias coefficient of Algorithm 2.** -/
theorem algo_size {w : ι → ℝ} {ξ : ι → E → E} {U : E → ℝ} {s : E → E} {S : ℕ → ℝ} {γ κ m M : ℝ} (hU : ContDiff ℝ ∞ U)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (m0 : 0 < m) (mM : m ≤ M)
    (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) (hi : ∀ x w, -⟪fderiv ℝ s x w, w⟫ ≤ M * ‖w‖ ^ 2) (γ0 : 0 < γ)
    (g1 : √M - √m < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i))
    (mz : ∀ x, ∑ i, w i • ξ i x = 0) [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
    {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    Size U s w ξ ν κ γ m M := by
  obtain ⟨M', h₀, R, B⟩ := batch_ok (Γ := ({0} : Set E)) (S := fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a)
      (v := fun a x => av (fun i => ξ i x) a)
    (fun x => half_batch (h := 1) w0 w1 (mz x) hN) κ0 (fun a => bd_av hξ a) (fun a => bd_Rb hξ a)
    (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero])
        (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) hν
  obtain ⟨h₁, h10, O, F⟩ := space_size hU gr hs m0 mM lo hi γ0 g1 B
  refine ⟨h₁, h10, O, fun f hf => ?_⟩
  obtain ⟨b₀, b, o₀, o, k1, k2⟩ := F f hf
  refine ⟨b₀, b, o₀, o, ?_, ?_⟩
  · simp only [X_fiber quadN w1 mz hN hν] at k1; exact k1
  · simp only [W_fiber quadN hs.smooth (hess_sym hU gr hs.smooth) w1 mz hN hν] at k2; exact k2

end algorithm

/-! ### Means, variances and logistic regression -/

section examples

omit [MeasurableSpace E] [BorelSpace E] in
theorem SC_fst : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => z.1 :=
  SC_linear (fun _ => sq_nonneg _) (ContinuousLinearMap.fst ℝ E E) (slow_sq (C := 1) (fun _ => sq_nonneg _) zero_le_one fun z => by
    change ‖z.1‖ ^ 2 ≤ 1 * (1 + ‖z‖ ^ 2)
    have := norm_fst_le z
    nlinarith [norm_nonneg z.1])

omit [MeasurableSpace E] [BorelSpace E] in
/-- The mean in the direction `e`. -/
theorem mean_fn (e : E) : Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => ⟪e, z.1⟫) ∧
    ∀ x : E, ‖fderiv ℝ (fun x : E => ⟪e, x⟫) x‖ ^ 2 = ‖e‖ ^ 2 := by
  refine ⟨⟨SC_inner (fun _ => sq_nonneg _) (SC.const (fun _ => sq_nonneg _) e) SC_fst, fun g hg z => ?_⟩, fun x => ?_⟩
  · rw [Set.mem_singleton_iff.mp hg]; simp
  · rw [show fderiv ℝ (fun x : E => ⟪e, x⟫) x = innerSL ℝ e from (innerSL ℝ e).fderiv, innerSL_apply_norm]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The variance in the direction `e`, with `c` the mean of the target. -/
theorem var_fn (e c : E) : Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => ⟪e, z.1 - c⟫ ^ 2) ∧
    ∀ x : E, ‖fderiv ℝ (fun x : E => ⟪e, x - c⟫ ^ 2) x‖ ^ 2 = 4 * ‖e‖ ^ 2 * ⟪e, x - c⟫ ^ 2 := by
  have V0 : ∀ z : E × E, 0 ≤ ‖z‖ ^ 2 := fun _ => sq_nonneg _
  refine ⟨⟨?_, fun g hg z => ?_⟩, fun x => ?_⟩
  · have a : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => ⟪e, z.1 - c⟫ := by
      have := SC_inner V0 (SC.const V0 e) (SC_fst.add (SC.const V0 (-c)))
      refine cast (congrArg (SC _) (funext fun z => ?_)) this
      rw [sub_eq_add_neg]
    have := SC_mul V0 a a
    refine cast (congrArg (SC _) (funext fun z => ?_)) this
    rw [pow_two]
  · rw [Set.mem_singleton_iff.mp hg]; simp
  · have h1 : HasFDerivAt (fun x : E => ⟪e, x - c⟫) (innerSL ℝ e) x :=
      (((innerSL ℝ e).hasFDerivAt (x := x - c)).comp x ((hasFDerivAt_id x).sub_const c)).congr_fderiv (by ext; simp)
    have h2 := h1.pow 2
    rw [h2.fderiv, norm_smul, innerSL_apply_norm, mul_pow, Real.norm_eq_abs, sq_abs]
    simp; ring

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]

/-- **Bounded per-datum scores and a Gaussian prior**, on a strongly log-concave posterior. -/
theorem bounded_size [Nonempty ι] {l : ι → E → ℝ} {r : ι → E → E} (hl : ∀ i, ContDiff ℝ ∞ (l i)) (hr : ∀ i, BD (r i))
    (gr : ∀ i x w, fderiv ℝ (l i) x w = -⟪r i x, w⟫) {lam γ κ m M : ℝ} (γ0 : 0 < γ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (m0 : 0 < m) (mM : m ≤ M)
    (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ (LogisticBias.full r lam) x w, w⟫)
    (hi : ∀ x w, -⟪fderiv ℝ (LogisticBias.full r lam) x w, w⟫ ≤ M * ‖w‖ ^ 2) (g1 : √M - √m < γ)
    [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] :
    ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧
      (∀ b, ν.real {b} = pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b) ∧
      Size (fun x => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) (LogisticBias.full r lam) (fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
        (fun i x => err r i x) ν κ γ m M := by
  have N0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have w0 : ∀ _ : ι, 0 ≤ (Fintype.card ι : ℝ)⁻¹ := fun _ => by positivity
  have w1 : ∑ _ : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by simp [N0]
  have bP : BD fun x => ∑ i, r i x := BD.sum fun i _ => hr i
  have bξ : ∀ i, BD (err r i) := fun i => ((hr i).smul _).sub bP
  obtain ⟨S, hS⟩ := LogisticBias.force bP lam
  have pp0 : ∀ b : (J → ι) × (J → ι), 0 ≤ pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b := fun b =>
    mul_nonneg (prod_nonneg fun j _ => w0 (b.1 j)) (prod_nonneg fun j _ => w0 (b.2 j))
  have pr1 : ∑ β : J → ι, pr (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) β = 1 := pr_sum w1
  have pp1 : ∑ b : (J → ι) × (J → ι), pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b = 1 := by
    simp only [pp, Fintype.sum_prod_type, ← mul_sum, pr1, mul_one]
  obtain ⟨ν, hν, h⟩ := law_batch pp0 pp1
  refine ⟨ν, hν, h, ?_⟩
  refine algo_size (U := fun x => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) ?_ ?_ hS m0 mM lo hi γ0 g1 κ0 hN w0 w1 bξ (fun x => ?_) h
  · exact (ContDiff.sum fun i _ => hl i).add (contDiff_const.mul (contDiff_norm_sq ℝ))
  · intro x w
    have a : HasFDerivAt (fun x => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) (∑ i, fderiv ℝ (l i) x + (lam / 2) • (2 • innerSL ℝ x)) x :=
      (HasFDerivAt.fun_sum fun i _ => ((hl i).differentiable (by simp) x).hasFDerivAt).add
        ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (lam / 2))
    rw [a.fderiv]
    simp only [_root_.add_apply, _root_.sum_apply, Finset.sum_apply, gr, _root_.smul_apply, innerSL_apply_apply,
      LogisticBias.full, inner_sub_left, sum_inner, inner_smul_left]
    simp only [sum_neg_distrib, smul_eq_mul, nsmul_eq_mul, conj_trivial]
    push_cast; ring
  · simp only [err, ← smul_sum, smul_sub, sum_sub_distrib, sum_const, card_univ]
    rw [smul_smul, inv_mul_cancel₀ N0, one_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ N0, one_smul, sub_self]

/-- **Logistic regression with a Gaussian prior** of precision `lam`: the bounds hold with `m = lam` and `M = lam + Λ / 4`, where
`∑ y i ² ⟨a i, v⟩² ≤ Λ |v|²`. -/
theorem logistic_size [Nonempty ι] (a : ι → E) (y : ι → ℝ) {lam Λ γ κ : ℝ} (l0 : 0 < lam) (Λ0 : 0 ≤ Λ)
    (hΛ : ∀ v, ∑ i, ⟪y i • a i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) (γ0 : 0 < γ) (g1 : √(lam + Λ / 4) - √lam < γ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] :
    ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧
      (∀ b, ν.real {b} = pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b) ∧
      Size (fun x => ∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2)
        (LogisticBias.full (fun i => score (a i) (y i)) lam) (fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
        (fun i x => err (fun i => score (a i) (y i)) i x) ν κ γ lam (lam + Λ / 4) := by
  obtain ⟨b, hb⟩ : ∃ b : ι → E, b = fun i => y i • a i := ⟨_, rfl⟩
  have hΛ' : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2 := by rw [hb]; exact hΛ
  have es : LogisticBias.full (fun i => score (a i) (y i)) lam = RateExample.scr lam 0 b := by
    funext x; rw [hb]
    simp only [LogisticBias.full, score, RateExample.scr, sub_zero, inner_smul_left, conj_trivial, smul_smul]
    abel
  have q : ∀ x v, -⟪fderiv ℝ (LogisticBias.full (fun i => score (a i) (y i)) lam) x v, v⟫ = lam * ‖v‖ ^ 2 +
      ∑ i, sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫)) * ⟪b i, v⟫ ^ 2 := fun x v => by
    rw [es, (RateExample.scr_deriv lam 0 b x).fderiv, _root_.neg_apply, inner_neg_left, neg_neg,
      RateExample.hes_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_left]; ring
  refine bounded_size (l := fun i => loss (a i) (y i)) (fun i => LogisticBias.loss_smooth _ _)
    (fun i => LogisticBias.score_bd _ _) (fun i => LogisticBias.loss_grad _ _) γ0 κ0 hN l0 (by linarith) (fun x v => ?_)
    (fun x v => ?_) g1
  · rw [q]
    have : 0 ≤ ∑ i, sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫)) * ⟪b i, v⟫ ^ 2 :=
      sum_nonneg fun i _ => mul_nonneg (RateExample.quarter _).1 (sq_nonneg _)
    linarith
  · rw [q]
    have : ∑ i, sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫)) * ⟪b i, v⟫ ^ 2 ≤ ∑ i, 1 / 4 * ⟪b i, v⟫ ^ 2 :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (RateExample.quarter _).2 (sq_nonneg _)
    rw [← mul_sum] at this
    linarith [hΛ' v]

end examples

end RTS.ExplSize
