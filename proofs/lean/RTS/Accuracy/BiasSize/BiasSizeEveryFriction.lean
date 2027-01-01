import RTS.Accuracy.BiasSize.PoissonGradientEveryFriction

/-!
# The size of the bias coefficient at every friction (paper: `prop:bias-size`)

`Target U s η lam`: the target `π ∝ exp (-U)` on the whole space with the score `s`, `Hess U ≥ η` and the Poincaré constant `lam`.
`target_low`: `Hess U ≥ m > 0` gives `Target U s m m`.
`space_size`: the bounds for the coefficients of `thm:minibatch` for every batch, with the constant `Cg η lam γ` and the standard
deviation of `f`. `algo_size`: the closed form for Algorithm 2 with two halves of `N` independent draws, `B = 2 N`.
`space_size_low`, `algo_size_low`: `Hess U ≥ m > 0`, with the constant `max (√2 / γ) (1 / √m)`.
`bounded_size`, `logistic_size`: bounded per-datum scores and logistic regression with a Gaussian prior, at every friction.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.HypoSize

open KineticRefresh StepExpansion StepSplitting SplitStep BiasFormula MinibatchBias BatchVar ExplGrad ExplNoise ExplThird ExplAlgo
  ExplFull ExplBound MinibatchTheorem MinibatchInstances NfxBias AlgoTwo TargetLaw HypoGrad
open ChainBounds (Force)
open ChainStep (Pk)
open CutSharp (nv Rb pp BatchP noiseP Kx half_batch batch_ok bd_av bd_Rb law_batch BD)
open LogisticBias (err score loss)
open StepLyap (Vq Vq_nonneg)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section target
variable {β : Type*} [Fintype β] [MeasurableSpace β] {N : E × E → ℝ} {Γ : Set E}
  {n : β → E → E} {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν]
  {Kh : ℝ → β → E → E →L[ℝ] E} {M' : ℕ → ℝ} {h₀ R γ : ℝ} {r : E → E} {μ : Measure E} {U : E → ℝ} {s : E → E}

/-- **Both terms of the bias coefficient** are bounded by a bound `A` of the velocity gradient, for every batch. -/
theorem good_bound (G : Good N Γ r μ U s γ) (B : BatchP Γ n Sh ν Kh M' h₀ R) (hU : ContDiff ℝ ∞ U)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : ContDiff ℝ ∞ s) {φ : E × E → ℝ} (h : Test N Γ φ) {A : ℝ}
    (hA : √(∫ z, ‖gv φ z‖ ^ 2 ∂(μ.tilted fun x => -U x).prod (stdGaussian E)) ≤ A) :
    |∫ z, noiseTerm s n Sh ν φ z ∂(μ.tilted fun x => -U x).prod (stdGaussian E)| ≤
        A * √(∫ x, ∫ v, ‖X s n Sh ν (x, v)‖ ^ 2 ∂stdGaussian E ∂μ.tilted fun x => -U x) ∧
      |∫ z, T0 s γ φ z ∂(μ.tilted fun x => -U x).prod (stdGaussian E) +
          ∫ z, noiseTerm s n Sh ν φ z ∂(μ.tilted fun x => -U x).prod (stdGaussian E)| ≤
        A * √(∫ x, ∫ v, ‖W0 s (x, v) + X s n Sh ν (x, v)‖ ^ 2 ∂stdGaussian E ∂μ.tilted fun x => -U x) := by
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
  have := P.prob
  have cs : ∀ {Z : E × E → E}, SC (Vq a W) Z → |∫ z, ⟪gv φ z, Z z⟫ ∂(μ.tilted fun x => -U x).prod (stdGaussian E)| ≤
      A * √(∫ x, ∫ v, ‖Z (x, v)‖ ^ 2 ∂stdGaussian E ∂μ.tilted fun x => -U x) := fun {Z} hZ => by
    rw [← integral_prod (fun z : E × E => ‖Z z‖ ^ 2) (P.int _ (SC_normsq Q.nonneg hZ))]
    exact (cs_bound (.of_quad Q) P (SC_gv Q.nonneg t.1) hZ).trans (mul_le_mul_of_nonneg_right hA (sqrt_nonneg _))
  refine ⟨by rw [noise_ibp (.of_quad Q) P H.alg t.1]; exact cs sX, ?_⟩
  rw [full_ibp (.of_quad Q) P H.alg hs sym t γ, noise_ibp (.of_quad Q) P H.alg t.1,
    ← integral_add (P.int _ (SC_inner Q.nonneg (SC_gv Q.nonneg t.1) sW)) (P.int _ (SC_inner Q.nonneg (SC_gv Q.nonneg t.1) sX))]
  simp only [← inner_add_right]
  exact cs (sW.add sX)

end target

section space
variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  {n : β → E → E} {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν]
  {Kh : ℝ → β → E → E →L[ℝ] E} {M' : ℕ → ℝ} {h₀ R γ η lam m : ℝ} {U : E → ℝ} {s : E → E} {S : ℕ → ℝ}

/-- **The hypotheses on the target** `π ∝ exp (-U)` with the score `s = -∇U` on the whole space: bounded derivatives of `s` of
order one and higher, an inward drift, `Hess U ≥ η`, and the Poincaré inequality with the constant `lam`. -/
structure Target (U : E → ℝ) (s : E → E) (η lam : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ U
  grad : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫
  force : ∃ S, Force s S
  inward : ∃ α ζ : ℝ, 0 < α ∧ ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ
  hess : ∀ x w, η * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫
  pos : 0 < lam
  poinc : ∀ g : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => g z.1) →
    ∫ x, (g x - ∫ y, g y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) ≤
      (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂volume.tilted fun x => -U x) / lam

/-- `Hess U ≥ m > 0` gives the hypotheses with `η = lam = m`. -/
theorem target_low (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (m0 : 0 < m)
    (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) : Target U s m m :=
  ⟨hU, gr, ⟨S, hs⟩, low_inward hs gr hU m0 lo, lo, m0, fun _ hg => space_poinc hU gr hs m0 lo hg⟩

/-- The velocity gradient of every solution, for the square root. -/
theorem Target.root (T : Target U s η lam) (γ0 : 0 < γ) {φ : E × E → ℝ} (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) {f : E → ℝ}
    {c : ℝ} (e : ∀ z, ChainGenerator.gen s γ φ z = f z.1 - c) :
    √(∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) ≤
      Cg η lam γ * √(∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂volume.tilted fun x => -U x) := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  have k := (space_grad T.smooth T.grad hs α0 inw T.hess T.pos T.poinc γ0 h e).1
  refine (sqrt_le_sqrt k).trans_eq ?_
  rw [sqrt_mul (sq_nonneg _), sqrt_sq (Cg_nonneg γ0)]

/-- **The bounds for the bias coefficients** of a batch, with a constant `C` and the standard deviation of `f`. `b₀` is the
coefficient of the full-gradient chain and `b` the coefficient of the mini-batch chain. -/
def SizeB (U : E → ℝ) (s : E → E) (n : β → E → E) (Sh : β → E → E →L[ℝ] E) (ν : Measure β) [IsProbabilityMeasure ν]
    (Kh : ℝ → β → E → E →L[ℝ] E) (γ C : ℝ) : Prop :=
  ∃ h₁, 0 < h₁ ∧ (∀ h, 0 < h → h ≤ h₁ → One {0} (Pk s n ν Kh γ h) ∧ One {0} (fullG s γ h)) ∧
    ∀ f : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1) → ∃ b₀ b : ℝ,
      Order2 {0} (volume.tilted fun x => -U x) (fullG s γ) h₁ f b₀ ∧
      Order2 {0} (volume.tilted fun x => -U x) (Pk s n ν Kh γ) h₁ f b ∧
      |b - b₀| ≤ C * √(∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂volume.tilted fun x => -U x) *
        √(∫ x, ∫ v, ‖X s n Sh ν (x, v)‖ ^ 2 ∂stdGaussian E ∂volume.tilted fun x => -U x) ∧
      |b| ≤ C * √(∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂volume.tilted fun x => -U x) *
        √(∫ x, ∫ v, ‖W0 s (x, v) + X s n Sh ν (x, v)‖ ^ 2 ∂stdGaussian E ∂volume.tilted fun x => -U x)

/-- **The size of the bias coefficient** on the whole space, for every batch and every friction. -/
theorem space_size (T : Target U s η lam) (γ0 : 0 < γ) (B : BatchP ({0} : Set E) n Sh ν Kh M' h₀ R) :
    SizeB U s n Sh ν Kh γ (Cg η lam γ) := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  obtain ⟨h₁, h10, O, F⟩ := NfxBias.space γ0 T.smooth T.grad hs α0 inw B
  obtain ⟨c, G⟩ := good_space γ0 T.smooth T.grad hs α0 inw
  refine ⟨h₁, h10, O, fun f hf => ?_⟩
  obtain ⟨⟨φ, t, e⟩, b₀, o₀, A⟩ := F f hf
  obtain ⟨q, o, -⟩ := A φ t e
  have k := good_bound G B (T.smooth.add contDiff_const) (fun x w => by rw [fderiv_add_const, T.grad]) hs.smooth t
    (A := Cg η lam γ * √(∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂volume.tilted fun x => -U x))
    (by rw [tilt_const]; exact T.root γ0 t e)
  rw [tilt_const] at k
  refine ⟨b₀, _, o₀, o, ?_, ?_⟩
  · rw [sub_sub_cancel_left, abs_neg]; exact k.1
  · rw [q, ← neg_add', abs_neg]; exact k.2

/-- **The size of the bias coefficient for `Hess U ≥ m > 0`**, for every batch and every friction. -/
theorem space_size_low (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (m0 : 0 < m)
    (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) (γ0 : 0 < γ) (B : BatchP ({0} : Set E) n Sh ν Kh M' h₀ R) :
    SizeB U s n Sh ν Kh γ (max (√2 / γ) (1 / √m)) := by
  rw [← Cg_low m0 γ0]; exact space_size (target_low hU gr hs m0 lo) γ0 B

end space

section algorithm
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]

/-- **The bounds for Algorithm 2** with two halves of `N` independent draws, `B = 2 N`, for a target `π ∝ exp (-U)` with the
score `s`. `ξ i x` is the error of the `i`-th score at `x`, `w i` its probability, `κ` the cut and `C` the constant. -/
def Size (U : E → ℝ) (s : E → E) (w : ι → ℝ) (ξ : ι → E → E) [MeasurableSpace (J → ι)] (ν : Measure ((J → ι) × (J → ι)))
    (κ γ C : ℝ) : Prop :=
  ∃ h₁, 0 < h₁ ∧ (∀ h, 0 < h → h ≤ h₁ → One {0} (Pk s (fun b x => nv (av fun i => ξ i x) b) ν
        (Kx κ fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a) γ h) ∧ One {0} (fullG s γ h)) ∧
    ∀ f : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1) → ∃ b₀ b : ℝ,
      Order2 {0} (volume.tilted fun x => -U x) (fullG s γ) h₁ f b₀ ∧
      Order2 {0} (volume.tilted fun x => -U x) (Pk s (fun b x => nv (av fun i => ξ i x) b) ν
        (Kx κ fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a) γ) h₁ f b ∧
      |b - b₀| ≤ C * √(∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂volume.tilted fun x => -U x) *
        √(∫ x, (‖Cv w (fun i => ξ i x) (s x)‖ ^ 2 / (16 * (2 * Fintype.card J : ℝ) ^ 2) +
          2 * T3 w (fun i => ξ i x) / (9 * (2 * Fintype.card J : ℝ) ^ 4)) ∂volume.tilted fun x => -U x) ∧
      |b| ≤ C * √(∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂volume.tilted fun x => -U x) *
        √(∫ x, (‖dd s w ξ (2 * Fintype.card J) x‖ ^ 2 + 2 * G3 s w ξ (2 * Fintype.card J) x) ∂volume.tilted fun x => -U x)

/-- **The size of the bias coefficient of Algorithm 2** at every friction. -/
theorem algo_size {w : ι → ℝ} {ξ : ι → E → E} {U : E → ℝ} {s : E → E} {γ κ η lam : ℝ} (T : Target U s η lam) (γ0 : 0 < γ)
    (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i))
    (mz : ∀ x, ∑ i, w i • ξ i x = 0) [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
    {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    Size U s w ξ ν κ γ (Cg η lam γ) := by
  obtain ⟨M', h₀, R, B⟩ := batch_ok (Γ := ({0} : Set E)) (S := fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a)
      (v := fun a x => av (fun i => ξ i x) a)
    (fun x => half_batch (h := 1) w0 w1 (mz x) hN) κ0 (fun a => bd_av hξ a) (fun a => bd_Rb hξ a)
    (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero])
        (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) hν
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨h₁, h10, O, F⟩ := space_size T γ0 B
  refine ⟨h₁, h10, O, fun f hf => ?_⟩
  obtain ⟨b₀, b, o₀, o, k1, k2⟩ := F f hf
  refine ⟨b₀, b, o₀, o, ?_, ?_⟩
  · simp only [X_fiber ExplSize.quadN w1 mz hN hν] at k1; exact k1
  · simp only [W_fiber ExplSize.quadN hs.smooth (hess_sym T.smooth T.grad hs.smooth) w1 mz hN hν] at k2; exact k2

/-- **The size of the bias coefficient of Algorithm 2 for `Hess U ≥ m > 0`** at every friction. -/
theorem algo_size_low {w : ι → ℝ} {ξ : ι → E → E} {U : E → ℝ} {s : E → E} {S : ℕ → ℝ} {γ κ m : ℝ} (hU : ContDiff ℝ ∞ U)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (m0 : 0 < m) (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫)
    (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i))
    (mz : ∀ x, ∑ i, w i • ξ i x = 0) [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
    {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    Size U s w ξ ν κ γ (max (√2 / γ) (1 / √m)) := by
  rw [← Cg_low m0 γ0]; exact algo_size (target_low hU gr hs m0 lo) γ0 κ0 hN w0 w1 hξ mz hν

end algorithm

/-! ### Bounded scores and logistic regression -/

section examples
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The potential of bounded per-datum scores and a Gaussian prior is smooth, with the score `full`. -/
theorem full_grad {l : ι → E → ℝ} {r : ι → E → E} (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (gr : ∀ i x w, fderiv ℝ (l i) x w = -⟪r i x, w⟫) (lam : ℝ) :
    ContDiff ℝ ∞ (fun x : E => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) ∧
      ∀ x w, fderiv ℝ (fun x : E => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) x w = -⟪LogisticBias.full r lam x, w⟫ := by
  refine ⟨(ContDiff.sum fun i _ => hl i).add (contDiff_const.mul (contDiff_norm_sq ℝ)), fun x w => ?_⟩
  have a : HasFDerivAt (fun x => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) (∑ i, fderiv ℝ (l i) x + (lam / 2) • (2 • innerSL ℝ x)) x :=
    (HasFDerivAt.fun_sum fun i _ => ((hl i).differentiable (by simp) x).hasFDerivAt).add
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (lam / 2))
  rw [a.fderiv]
  simp only [_root_.add_apply, _root_.sum_apply, Finset.sum_apply, gr, _root_.smul_apply, innerSL_apply_apply,
    LogisticBias.full, inner_sub_left, sum_inner, inner_smul_left]
  simp only [sum_neg_distrib, smul_eq_mul, nsmul_eq_mul, conj_trivial]
  push_cast; ring

/-- **Bounded per-datum scores and a Gaussian prior** with precision `lam`, at every friction. The posterior has `Hess ≥ η` and
the Poincaré constant `p`. -/
theorem bounded_size [Nonempty ι] {l : ι → E → ℝ} {r : ι → E → E} (hr : ∀ i, BD (r i)) {lam γ κ η p : ℝ}
    (T : Target (fun x => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) (LogisticBias.full r lam) η p) (γ0 : 0 < γ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] :
    ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧
      (∀ b, ν.real {b} = pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b) ∧
      Size (fun x => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) (LogisticBias.full r lam) (fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
        (fun i x => err r i x) ν κ γ (Cg η p γ) := by
  have N0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have w0 : ∀ _ : ι, 0 ≤ (Fintype.card ι : ℝ)⁻¹ := fun _ => by positivity
  have w1 : ∑ _ : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by simp [N0]
  have bP : BD fun x => ∑ i, r i x := BD.sum fun i _ => hr i
  have bξ : ∀ i, BD (err r i) := fun i => ((hr i).smul _).sub bP
  have pp0 : ∀ b : (J → ι) × (J → ι), 0 ≤ pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b := fun b =>
    mul_nonneg (prod_nonneg fun j _ => w0 (b.1 j)) (prod_nonneg fun j _ => w0 (b.2 j))
  have pr1 : ∑ β : J → ι, pr (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) β = 1 := pr_sum w1
  have pp1 : ∑ b : (J → ι) × (J → ι), pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b = 1 := by
    simp only [pp, Fintype.sum_prod_type, ← mul_sum, pr1, mul_one]
  obtain ⟨ν, hν, h⟩ := law_batch pp0 pp1
  refine ⟨ν, hν, h, algo_size T γ0 κ0 hN w0 w1 bξ (fun x => ?_) h⟩
  simp only [err, ← smul_sum, smul_sub, sum_sub_distrib, sum_const, card_univ]
  rw [smul_smul, inv_mul_cancel₀ N0, one_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ N0, one_smul, sub_self]

/-- **Log-concave likelihoods with bounded scores and a Gaussian prior** with precision `lam`: the hypotheses hold with
`η = lam`, and the Poincaré constant is `lam`. -/
theorem concave_target {l : ι → E → ℝ} {r : ι → E → E} (hl : ∀ i, ContDiff ℝ ∞ (l i)) (hr : ∀ i, BD (r i))
    (gr : ∀ i x w, fderiv ℝ (l i) x w = -⟪r i x, w⟫) (cc : ∀ i x w, 0 ≤ -⟪fderiv ℝ (r i) x w, w⟫) {lam : ℝ} (l0 : 0 < lam) :
    Target (fun x => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) (LogisticBias.full r lam) lam lam := by
  obtain ⟨S, hS⟩ := LogisticBias.force (BD.sum (s := univ) fun i _ => hr i) lam
  refine target_low (full_grad hl gr lam).1 (full_grad hl gr lam).2 hS l0 fun x w => ?_
  have a : HasFDerivAt (LogisticBias.full r lam) (∑ i, fderiv ℝ (r i) x - lam • ContinuousLinearMap.id ℝ E) x :=
    (HasFDerivAt.fun_sum fun i _ => ((hr i).1.differentiable (by simp) x).hasFDerivAt).sub ((hasFDerivAt_id x).const_smul lam)
  rw [a.fderiv, _root_.sub_apply, _root_.sum_apply, inner_sub_left, sum_inner, _root_.smul_apply, ContinuousLinearMap.id_apply,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  have : 0 ≤ ∑ i, -⟪fderiv ℝ (r i) x w, w⟫ := sum_nonneg fun i _ => cc i x w
  rw [sum_neg_distrib] at this
  linarith

/-- **Logistic regression with a Gaussian prior** of precision `lam`, at every friction `γ > 0`. The constant is
`max (√2 / γ) (1 / √lam)`, whatever the data. -/
theorem logistic_size [Nonempty ι] (a : ι → E) (y : ι → ℝ) {lam γ κ : ℝ} (l0 : 0 < lam) (γ0 : 0 < γ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] :
    ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧
      (∀ b, ν.real {b} = pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b) ∧
      Size (fun x => ∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2)
        (LogisticBias.full (fun i => score (a i) (y i)) lam) (fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
        (fun i x => err (fun i => score (a i) (y i)) i x) ν κ γ (max (√2 / γ) (1 / √lam)) := by
  rw [← Cg_low l0 γ0]
  refine bounded_size (l := fun i => loss (a i) (y i)) (fun i => LogisticBias.score_bd _ _) (concave_target
    (fun i => LogisticBias.loss_smooth _ _) (fun i => LogisticBias.score_bd _ _) (fun i => LogisticBias.loss_grad _ _)
    (fun i x w => ?_) l0) γ0 κ0 hN
  have d : HasFDerivAt (score (a i) (y i)) (((-(sigmoid (-(y i * ⟪a i, x⟫)) * (1 - sigmoid (-(y i * ⟪a i, x⟫)))) * y i ^ 2) •
      innerSL ℝ (a i)).smulRight (a i)) x := by
    have h1 : HasFDerivAt (fun x => -(y i * ⟪a i, x⟫)) (-(y i • innerSL ℝ (a i))) x :=
      ((innerSL ℝ (a i)).hasFDerivAt.const_mul (y i)).neg
    have h2 := ((hasDerivAt_sigmoid (-(y i * ⟪a i, x⟫))).comp_hasFDerivAt x h1).mul_const (y i)
    refine (h2.smul_const (a i)).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, _root_.neg_apply, innerSL_apply_apply, smul_eq_mul]
    congr 1; ring
  rw [d.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
  have q := (RateExample.quarter (-(y i * ⟪a i, x⟫))).1
  have : 0 ≤ sigmoid (-(y i * ⟪a i, x⟫)) * (1 - sigmoid (-(y i * ⟪a i, x⟫))) * (y i ^ 2 * ⟪a i, w⟫ ^ 2) := by positivity
  linarith

end examples

end RTS.HypoSize
