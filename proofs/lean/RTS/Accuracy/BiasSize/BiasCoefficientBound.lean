import RTS.Accuracy.BiasSize.AlgorithmNoiseField
import RTS.Accuracy.BiasSize.FullGradientTermGradient
import RTS.Accuracy.Contraction.StronglyLogConcave

/-!
# An explicit bound for the bias coefficient on strongly log-concave targets (paper: `prop:bias-size`)

`fac m M γ` is `1 / m` for `γ² ≥ m + M` and `2 / (√m (γ - √M + √m))` for the other `γ > √M - √m`.
`grad_all`: `E|∇_v φ|² ≤ fac² E|∇f|²` for a solution of the Poisson equation with right side `f(x)`.
`W_fiber`: the second moment over the velocity of the whole field `W = W₀ + X` for two halves of `N` draws, `B = 2 N`:
`|d|² + 2 |G|²` with `d = -Ds s / 4 - Δs / 8 + Σ₁ s / (4 B)` and the third-order tensor `G = D³L / 24 - T₃ / (3 B²)`.
`good_size`: both bounds for a target as in `Good` and every batch, `algo_size`: for Algorithm 2 on the whole space.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.ExplBound

open KineticRefresh StepExpansion StepSplitting SplitStep BiasFormula MinibatchBias BatchVar ExplGrad ExplNoise ExplThird
  ExplAlgo ExplFull TargetLaw MinibatchTheorem MinibatchInstances
open CutSharp (nv Rb pp BatchP noiseP)
open ChainGenerator (gen)
open StepLyap (Vq Vq_nonneg)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section symmetry
variable {U : E → ℝ} {s : E → E}

/-- The derivative of a score is symmetric. -/
theorem hess_sym (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : ContDiff ℝ ∞ s) (x a c : E) :
    ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫ := by
  have e : fderiv ℝ U = fun y => -(innerSL ℝ (s y)) := by
    funext y; ext w; rw [gr]; rfl
  have h : ∀ a c, fderiv ℝ (fderiv ℝ U) x a c = -⟪fderiv ℝ s x a, c⟫ := fun a c => by
    have h1 : HasFDerivAt (fun y => -(innerSL ℝ (s y))) (-((innerSL ℝ).comp (fderiv ℝ s x))) x :=
      (((innerSL ℝ).hasFDerivAt).comp x ((hs.differentiable (by simp)).differentiableAt.hasFDerivAt)).neg
    rw [e, h1.fderiv]; rfl
  have k := (hU.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)).eq a c
  rw [h, h, neg_inj] at k
  rw [k, real_inner_comm]

/-- The second derivative of a smooth map is symmetric. -/
theorem second_swap (hs : ContDiff ℝ ∞ s) (x a c : E) : fderiv ℝ (fderiv ℝ s) x a c = fderiv ℝ (fderiv ℝ s) x c a :=
  (hs.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)).eq a c

theorem third_sym (hs : ContDiff ℝ ∞ s) (sym : ∀ x a c, ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫) (x k a c : E) :
    ⟪fderiv ℝ (fderiv ℝ s) x k a, c⟫ = ⟪a, fderiv ℝ (fderiv ℝ s) x k c⟫ := by
  have d := (((hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt.hasFDerivAt (x := x))
  have h1 : HasFDerivAt (fun y => ⟪fderiv ℝ s y a, c⟫) _ x :=
    (d.clm_apply (hasFDerivAt_const a x)).inner ℝ (hasFDerivAt_const c x)
  have h2 : HasFDerivAt (fun y => ⟪a, fderiv ℝ s y c⟫) _ x :=
    (hasFDerivAt_const a x).inner ℝ (d.clm_apply (hasFDerivAt_const c x))
  have e : (fun y => ⟪fderiv ℝ s y a, c⟫) = fun y => ⟪a, fderiv ℝ s y c⟫ := funext fun y => sym y a c
  rw [e] at h1
  have := congrArg (fun L : E →L[ℝ] ℝ => L k) (h1.unique h2)
  simpa using this

/-- The second derivative on the diagonal as a quadratic form of a symmetric operator. -/
theorem second_form (hs : ContDiff ℝ ∞ s) (sym : ∀ x a c, ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫) (x u v : E) :
    ⟪fderiv ℝ (fderiv ℝ s) x v v, u⟫ = ⟪v, fderiv ℝ (fderiv ℝ s) x u v⟫ := by
  rw [third_sym hs sym, second_swap hs x v u]

theorem second_trace (hs : ContDiff ℝ ∞ s) (sym : ∀ x a c, ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫) (x u : E) :
    trc (fderiv ℝ (fderiv ℝ s) x u) = ⟪lapS s x, u⟫ := by
  rw [trc, lapS, sum_inner]; exact sum_congr rfl fun i _ => (second_form hs sym x u _).symm

end symmetry

section factor

/-- The factor in the bounds. -/
noncomputable def fac (m M γ : ℝ) : ℝ := if m + M ≤ γ ^ 2 then m⁻¹ else 2 / (√m * (γ - √M + √m))

theorem fac_nonneg {m M γ : ℝ} (m0 : 0 < m) (g1 : √M - √m < γ) : 0 ≤ fac m M γ := by
  have : 0 < γ - √M + √m := by linarith
  unfold fac; split_ifs <;> positivity

theorem root_le {a b : ℝ} (h : a ≤ b) (c : ℝ) (c0 : 0 ≤ c) (d : ℝ) (e : b = c ^ 2 * d) : √a ≤ c * √d := by
  refine (sqrt_le_sqrt h).trans (le_of_eq ?_)
  rw [e, sqrt_mul (sq_nonneg _), sqrt_sq c0]

variable {V : E × E → ℝ} {Γ : Set E} {Cv γ : ℝ} {s : E → E} [MeasurableSpace E] [BorelSpace E] {pr : Measure E}

/-- **The velocity gradient of a solution of the Poisson equation** for every `γ > √M - √m`. -/
theorem grad_all (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (hs : ContDiff ℝ ∞ s) (sym : ∀ x a c, ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫) {m M : ℝ} (m0 : 0 < m) (mM : m ≤ M)
    (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) (hi : ∀ x w, -⟪fderiv ℝ s x w, w⟫ ≤ M * ‖w‖ ^ 2) (γ0 : 0 < γ)
    (g1 : √M - √m < γ) {φ : E × E → ℝ} (h : Test V Γ φ) {f : E → ℝ} {c : ℝ} (e : ∀ z, gen s γ φ z = f z.1 - c) :
    √(∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) ≤ fac m M γ * √(∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂pr) := by
  have hs' : ∀ x, HasFDerivAt s (-(-(fderiv ℝ s x))) x := fun x => by
    rw [neg_neg]; exact (hs.differentiable (by simp)).differentiableAt.hasFDerivAt
  have sym' : ∀ x u v, ⟪(-(fderiv ℝ s x)) u, v⟫ = ⟪u, (-(fderiv ℝ s x)) v⟫ := fun x u v => by
    rw [_root_.neg_apply, _root_.neg_apply, inner_neg_left, inner_neg_right, sym]
  have lo' : ∀ x w, m * ‖w‖ ^ 2 ≤ ⟪(-(fderiv ℝ s x)) w, w⟫ := fun x w => by
    rw [_root_.neg_apply, inner_neg_left]; exact lo x w
  have hi' : ∀ x w, ⟪(-(fderiv ℝ s x)) w, w⟫ ≤ M * ‖w‖ ^ 2 := fun x w => by
    rw [_root_.neg_apply, inner_neg_left]; exact hi x w
  have f0 := fac_nonneg m0 g1
  by_cases hg : m + M ≤ γ ^ 2
  · refine root_le (grad_high Q P scs ps hs' sym' m0 mM lo' hi' γ0 hg h e) _ f0 _ ?_
    rw [fac, if_pos hg, inv_pow]
  · have M0 : 0 < M := m0.trans_le mM
    have g2 : γ ≤ √M + √m := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have := sq_sqrt m0.le; have := sq_sqrt M0.le
      have : 0 ≤ √M * √m := by positivity
      nlinarith [not_le.mp hg]
    refine root_le (grad_low Q P scs ps hs' sym' m0 mM lo' hi' g1 g2 h e) _ f0 _ ?_
    rw [fac, if_neg hg, div_pow, mul_pow, sq_sqrt m0.le]; norm_num

/-- **The bound for the mean of `⟨∇_v φ, W⟩`.** -/
theorem size (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (hs : ContDiff ℝ ∞ s) (sym : ∀ x a c, ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫) {m M : ℝ} (m0 : 0 < m) (mM : m ≤ M)
    (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) (hi : ∀ x w, -⟪fderiv ℝ s x w, w⟫ ≤ M * ‖w‖ ^ 2) (γ0 : 0 < γ)
    (g1 : √M - √m < γ) {φ : E × E → ℝ} (h : Test V Γ φ) {f : E → ℝ} {c : ℝ} (e : ∀ z, gen s γ φ z = f z.1 - c)
    {W : E × E → E} (hW : SC V W) :
    |∫ z, ⟪gv φ z, W z⟫ ∂pr.prod (stdGaussian E)| ≤ fac m M γ * √(∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂pr) *
      √(∫ x, ∫ v, ‖W (x, v)‖ ^ 2 ∂stdGaussian E ∂pr) := by
  have := P.prob
  rw [← integral_prod (fun z : E × E => ‖W z‖ ^ 2) (P.int _ (SC_normsq Q.nonneg hW))]
  exact (cs_bound (.of_quad Q) P (SC_gv Q.nonneg h.1) hW).trans
    (mul_le_mul_of_nonneg_right (grad_all Q P scs ps hs sym m0 mM lo hi γ0 g1 h e) (sqrt_nonneg _))

end factor

section fiber
variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J] {w : ι → ℝ} {ξ : ι → E → E} {s : E → E}
  [MeasurableSpace (J → ι)] {ν : Measure ((J → ι) × (J → ι))}

omit [FiniteDimensional ℝ E] in
theorem qf_add [FiniteDimensional ℝ E] (A C : E →L[ℝ] E) (v : E) : qf (A + C) v = qf A v + qf C v := by
  simp only [qf, trc, _root_.add_apply, inner_add_right, sum_add_distrib]; ring

/-- The part of the field that does not depend on the velocity. -/
noncomputable def dd (s : E → E) (w : ι → ℝ) (ξ : ι → E → E) (B : ℝ) (x : E) : E :=
  (-(1 / 4) : ℝ) • fderiv ℝ s x (s x) - (1 / 8 : ℝ) • lapS s x + (4 * B)⁻¹ • Cv w (fun i => ξ i x) (s x)

/-- The sum of the squares of the entries of the third-order tensor `D³L / 24 - T₃ / (3 B²)`, where `s = -∇L`. -/
noncomputable def G3 (s : E → E) (w : ι → ℝ) (ξ : ι → E → E) (B : ℝ) (x : E) : ℝ :=
  ∑ a, ∑ b, ∑ c, (1 / 24 * -⟪fderiv ℝ (fderiv ℝ s) x (stdOrthonormalBasis ℝ E a) (stdOrthonormalBasis ℝ E b),
      stdOrthonormalBasis ℝ E c⟫ -
    (3 * B ^ 2)⁻¹ * ∑ i, w i * (⟪ξ i x, stdOrthonormalBasis ℝ E a⟫ * ⟪ξ i x, stdOrthonormalBasis ℝ E b⟫ *
      ⟪ξ i x, stdOrthonormalBasis ℝ E c⟫)) ^ 2

/-- The whole field for two halves of `N` independent draws, `B = 2 N`. -/
theorem W_in (hs : ContDiff ℝ ∞ s) (sym : ∀ x a c, ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫) (w1 : ∑ i, w i = 1)
    (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (x v u : E) :
    ⟪W0 s (x, v) + X s (fun b x => nv (av fun i => ξ i x) b)
        (fun (b : (J → ι) × (J → ι)) x => (1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2)) ν (x, v), u⟫ =
      ⟪dd s w ξ (2 * Fintype.card J) x, u⟫ + qf ((-(1 / 24) : ℝ) • fderiv ℝ (fderiv ℝ s) x u +
        -(3 * (2 * Fintype.card J : ℝ) ^ 2)⁻¹ • Tk w (fun i => ξ i x) u) v := by
  have k : qf (fderiv ℝ (fderiv ℝ s) x u) v = ⟪fderiv ℝ (fderiv ℝ s) x v v, u⟫ - ⟪lapS s x, u⟫ := by
    rw [qf, second_trace hs sym, ← second_form hs sym]
  rw [inner_add_left, X_in w1 m0 hN hν, qf_add, qf_smul (-(1 / 24)), k, W0, dd]
  simp only [inner_add_left, inner_sub_left, inner_smul_left, conj_trivial]
  ring

variable [MeasurableSpace E] [BorelSpace E] {V : E × E → ℝ} {Cv' : ℝ}

/-- **The second moment of the whole field over the velocity.** -/
theorem W_fiber (Q : Quad V Cv') (hs : ContDiff ℝ ∞ s) (sym : ∀ x a c, ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫)
    (w1 : ∑ i, w i = 1) (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (x : E) :
    ∫ v, ‖W0 s (x, v) + X s (fun b x => nv (av fun i => ξ i x) b) (fun (b : (J → ι) × (J → ι)) x =>
        (1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2)) ν (x, v)‖ ^ 2 ∂stdGaussian E =
      ‖dd s w ξ (2 * Fintype.card J) x‖ ^ 2 + 2 * G3 s w ξ (2 * Fintype.card J) x := by
  rw [quad_moment Q (dd s w ξ (2 * Fintype.card J) x)
    (fun k => (-(1 / 24) : ℝ) • fderiv ℝ (fderiv ℝ s) x (stdOrthonormalBasis ℝ E k) +
      -(3 * (2 * Fintype.card J : ℝ) ^ 2)⁻¹ • Tk w (fun i => ξ i x) (stdOrthonormalBasis ℝ E k))
    (fun v k => W_in hs sym w1 m0 hN hν x v _)
    (fun k u v => by
      simp only [_root_.add_apply, _root_.smul_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, third_sym hs sym, Tk_sym])]
  congr 2
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [normsq_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [_root_.add_apply, _root_.smul_apply, inner_add_left, inner_smul_left, conj_trivial, Tk_in]
  ring

end fiber

section target
variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSpace E] [BorelSpace E] {N : E × E → ℝ} {Γ : Set E}
  {n : β → E → E} {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν]
  {Kh : ℝ → β → E → E →L[ℝ] E} {M' : ℕ → ℝ} {h₀ R γ : ℝ} {r : E → E} {μ : Measure E} {U : E → ℝ} {s : E → E}

/-- **Both terms of the bias coefficient**, for a target as in `Good` and every batch. -/
theorem good_size (G : Good N Γ r μ U s γ) (B : BatchP Γ n Sh ν Kh M' h₀ R) (hU : ContDiff ℝ ∞ U)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : ContDiff ℝ ∞ s) {m M : ℝ} (m0 : 0 < m) (mM : m ≤ M)
    (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) (hi : ∀ x w, -⟪fderiv ℝ s x w, w⟫ ≤ M * ‖w‖ ^ 2) (γ0 : 0 < γ)
    (g1 : √M - √m < γ) {φ : E × E → ℝ} (h : Test N Γ φ) {f : E → ℝ} {c : ℝ} (e : ∀ z, gen s γ φ z = f z.1 - c) :
    |∫ z, noiseTerm s n Sh ν φ z ∂(μ.tilted fun x => -U x).prod (stdGaussian E)| ≤
        fac m M γ * √(∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ.tilted fun x => -U x) *
          √(∫ x, ∫ v, ‖X s n Sh ν (x, v)‖ ^ 2 ∂stdGaussian E ∂μ.tilted fun x => -U x) ∧
      |∫ z, T0 s γ φ z ∂(μ.tilted fun x => -U x).prod (stdGaussian E) +
          ∫ z, noiseTerm s n Sh ν φ z ∂(μ.tilted fun x => -U x).prod (stdGaussian E)| ≤
        fac m M γ * √(∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ.tilted fun x => -U x) *
          √(∫ x, ∫ v, ‖W0 s (x, v) + X s n Sh ν (x, v)‖ ^ 2 ∂stdGaussian E ∂μ.tilted fun x => -U x) := by
  obtain ⟨g', W, S, a, κ, K, L, C, c', T, hc, q1, q2⟩ := G
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
  obtain ⟨θ, θ0, iV⟩ := T.iV
  have Q := quad_of_sys Y
  have P : Prd (Vq a W) Γ s (μ.tilted fun x => -U x) := prd Q T.base T.smooth T.grad T.pU T.iU (scs T) θ0 iV
  obtain ⟨R', l, H, Li, hl⟩ := noiseP T B
  have t := test_swap hc q2 h
  have sym := hess_sym hU gr hs
  have sX := SC_X (.of_quad Q) H.alg
  have sW := SC_W0 (.of_quad Q) (scs T) hs
  have a1 := size Q P (scs T) T.ps hs sym m0 mM lo hi γ0 g1 t e sX
  have a2 := size Q P (scs T) T.ps hs sym m0 mM lo hi γ0 g1 t e (sW.add sX)
  rw [← noise_ibp (.of_quad Q) P H.alg t.1] at a1
  refine ⟨a1, ?_⟩
  rw [full_ibp (.of_quad Q) P H.alg hs sym t γ, noise_ibp (.of_quad Q) P H.alg t.1,
    ← integral_add (P.int _ (SC_inner Q.nonneg (SC_gv Q.nonneg t.1) sW)) (P.int _ (SC_inner Q.nonneg (SC_gv Q.nonneg t.1) sX))]
  simp only [← inner_add_right]
  exact a2

end target

end RTS.ExplBound
