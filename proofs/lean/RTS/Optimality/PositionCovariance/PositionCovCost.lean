import RTS.Optimality.PositionCovariance.PositionCovAlgorithm
import RTS.Optimality.StrongBatchNoise.StrongNoiseCost
import RTS.Accuracy.TwoSided.TwoSidedFrictionMatrix
import RTS.Accuracy.BiasSize.BiasCoefficientAlgorithm
import RTS.Accuracy.GrowingNoise.GrowthTheorem

/-!
# The cost of Algorithm 2 when the covariance of the errors depends on the position (paper: `cor:strong-cost`, `thm:optimal`)

A run of `k` steps with the batch size `B = 2 |J|` uses `k B` gradients of single data points. The error of one of them has the covariance
`Σ₁(x) = (2 B γn / h) Σ(x)`.
* `cost`: `k B` times the mean squared error is at most `(2 B / h) (E [∇_v φ · G ∇_v φ] + ε)` for a small step `h`, a long time `T = k h` and a
  small `T h ^ j`.
* `high`: `E [∇_v φ · G ∇_v φ] ≤ E_π [X · G X] + g⁻¹ E_π |DX|²` for every field `X(x)` with `∇ · X + s · X = f - c` and every lower bound `g`
  of the friction matrix `G`. The inverse matrix is not needed.
* `optimal`: without a refresh, for every such field `X` and every `ε > 0` there is `Γ` such that for every `γn ≥ Γ` the number `k B` times the
  mean squared error is at most `(2 B γn / h) (E_π [X · Σ X] + ε)`, that is `E_π [X · Σ₁ X]` up to `ε`. The field and the bound
  `E_π [X · Σ X]` depend neither on `h` nor on `γn`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.CovaCost

open DerivNorm StepExpansion CurveTaylor RandomStep KineticRefresh StepSplitting StepBias ChainStep ChainBounds MinibatchTheorem BiasFormula ExplGrad
  GrowExpand HypoBoch HypoGrad ExplThird ExplNoise DuoForm DuoMatrix TavgAlgo CutSharp BatchVar GrowData StrnAlgo StrnCost CovaAlgo
open ChainGenerator (gauss_second)
open FricDefs (Solv)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section field

variable {V : E × E → ℝ} {Γ : Set E} {Cq : ℝ} {s : E → E} {G : E → E →L[ℝ] E} {pr : Measure E} {φ : E × E → ℝ} {f : E → ℝ} {c g : ℝ}
  {X : E → E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The square that is completed.** For a symmetric matrix `M ≥ g` the pairing `u · (M X + y)` is bounded without the inverse of `M`. -/
theorem complete {M : E →L[ℝ] E} (sym : ∀ a b, ⟪a, M b⟫ = ⟪b, M a⟫) (g0 : 0 < g) (lo : ∀ a, g * ‖a‖ ^ 2 ≤ ⟪a, M a⟫) (u X y : E) :
    2 * ⟪u, M X + y⟫ ≤ ⟪u, M u⟫ + ⟪X, M X⟫ + 2 * ⟪X, y⟫ + g⁻¹ * ‖y‖ ^ 2 := by
  have k := lo (u - X)
  have q : 2 * ⟪u - X, y⟫ ≤ g * ‖u - X‖ ^ 2 + g⁻¹ * ‖y‖ ^ 2 := by
    have a := real_inner_le_norm (u - X) y
    have b : g * ‖u - X‖ ^ 2 + g⁻¹ * ‖y‖ ^ 2 - 2 * (‖u - X‖ * ‖y‖) = g⁻¹ * (g * ‖u - X‖ - ‖y‖) ^ 2 := by field_simp; ring
    have : 0 ≤ g⁻¹ * (g * ‖u - X‖ - ‖y‖) ^ 2 := by positivity
    linarith
  simp only [map_sub, inner_sub_left, inner_sub_right, inner_add_right] at k q ⊢
  rw [sym X u] at k
  linarith

/-- **The upper bound for a friction matrix** with a lower bound `g` of the matrix in place of its inverse. It holds for every field `X(x)` with
`∇ · X + s · X = f - c`. -/
theorem high (Q : Quad V Cq) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (sG : SC V fun z : E × E => G z.1) (sym : ∀ x a b, ⟪a, G x b⟫ = ⟪b, G x a⟫) (g0 : 0 < g)
    (lo : ∀ x a, g * ‖a‖ ^ 2 ≤ ⟪a, G x a⟫) (h : Test V Γ φ) (e : ∀ z, genM s G φ z = f z.1 - c)
    (tf : SC V fun z : E × E => f z.1) (sX : SC V fun z : E × E => X z.1) (pX : ∀ g ∈ Γ, ∀ x, X (x + g) = X x)
    (l : ∀ x, pdiv s X x = f x - c) :
    ∫ z, ⟪gv φ z, G z.1 (gv φ z)⟫ ∂pr.prod (stdGaussian E) ≤ ∫ x, ⟪X x, G x (X x)⟫ ∂pr +
      g⁻¹ * ∫ x, ∑ i, ‖fderiv ℝ X x (stdOrthonormalBasis ℝ E i)‖ ^ 2 ∂pr := by
  have := P.prob
  have V0 := Q.nonneg
  have sv := SC_gv V0 h.1
  have cX := field_smooth sX
  have sD : SC V fun z : E × E => fderiv ℝ X z.1 := ExplFull.SC_pos V0 sX (cX.differentiable (by simp))
  have sDv : SC V fun z : E × E => fderiv ℝ X z.1 z.2 := SC.app sD (SC_snd Q)
  -- the energy is the pairing with the field `G X + DX v`
  have a := genM_energy Q P scs ps sG h e tf
  have b := genM_field Q P scs ps sG h e tf sX pX
  simp only [l] at b
  have i1 : Integrable (fun z => ⟪gv φ z, G z.1 (gv φ z)⟫) (pr.prod (stdGaussian E)) := P.int _ (SC_inner V0 sv (SC.app sG sv))
  have i2 : Integrable (fun z => ⟪gv φ z, G z.1 (X z.1) + fderiv ℝ X z.1 z.2⟫) (pr.prod (stdGaussian E)) :=
    P.int _ (SC_inner V0 sv ((SC.app sG sX).add sDv))
  have i3 : Integrable (fun z : E × E => ⟪X z.1, G z.1 (X z.1)⟫) (pr.prod (stdGaussian E)) := P.int _ (SC_inner V0 sX (SC.app sG sX))
  have i4 : Integrable (fun z : E × E => ⟪X z.1, fderiv ℝ X z.1 z.2⟫) (pr.prod (stdGaussian E)) := P.int _ (SC_inner V0 sX sDv)
  have i5 : Integrable (fun z : E × E => ‖fderiv ℝ X z.1 z.2‖ ^ 2) (pr.prod (stdGaussian E)) := by
    simp only [← real_inner_self_eq_norm_sq]; exact P.int _ (SC_inner V0 sDv sDv)
  -- the averages over the velocity
  have m1 : ∫ z : E × E, ⟪X z.1, fderiv ℝ X z.1 z.2⟫ ∂pr.prod (stdGaussian E) = 0 := by
    rw [integral_prod _ i4]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    have := lin_mean ((innerSL ℝ (X x)).comp (fderiv ℝ X x))
    simpa using this
  have m2 : ∫ z : E × E, ‖fderiv ℝ X z.1 z.2‖ ^ 2 ∂pr.prod (stdGaussian E) =
      ∫ x, ∑ i, ‖fderiv ℝ X x (stdOrthonormalBasis ℝ E i)‖ ^ 2 ∂pr := by
    rw [integral_prod _ i5]
    refine integral_congr_ae (.of_forall fun x => ?_)
    obtain ⟨-, k⟩ := gauss_second (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)).bilinearComp (fderiv ℝ X x) (fderiv ℝ X x))
    simpa only [ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq] using k
  have j1 : Integrable (fun z : E × E => ⟪gv φ z, G z.1 (gv φ z)⟫ + ⟪X z.1, G z.1 (X z.1)⟫) (pr.prod (stdGaussian E)) := i1.add i3
  have j2 : Integrable (fun z : E × E => ⟪gv φ z, G z.1 (gv φ z)⟫ + ⟪X z.1, G z.1 (X z.1)⟫ + 2 * ⟪X z.1, fderiv ℝ X z.1 z.2⟫)
      (pr.prod (stdGaussian E)) := j1.add (i4.const_mul 2)
  have k := integral_mono (i2.const_mul 2) (j2.add (i5.const_mul g⁻¹)) fun z =>
    complete (sym z.1) g0 (lo z.1) (gv φ z) (X z.1) (fderiv ℝ X z.1 z.2)
  simp only [Pi.add_apply] at k
  rw [integral_const_mul, integral_add j2 (i5.const_mul g⁻¹), integral_add j1 (i4.const_mul 2), integral_add i1 i3, integral_const_mul,
    integral_const_mul, m1, m2, mean_fst P fun x => ⟪X x, G x (X x)⟫] at k
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A function with bounded derivatives, as a function of the state. -/
theorem SC_bd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (V0 : ∀ z, 0 ≤ V z) {A : E → F} (hA : BD A) : SC V fun z : E × E => A z.1 := by
  choose C hC using hA.2
  refine SC_pos V0 hA.1 ((Slow.const V0 (C 0)).mono fun z => ?_) (M := C) fun k _ x => hC k x
  have := hC 0 z.1
  rw [norm_iteratedFDeriv_zero] at this
  rw [abs_of_nonneg (norm_nonneg _)]
  exact this.trans (le_abs_self _)

end field

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]
variable {ν : Measure ((J → ι) × (J → ι))} {κ γr γn : ℝ} {s : E → E} {ξ : ι → E → E} {j : ℕ} {G : E → E →L[ℝ] E}

/-- **The cost with a friction matrix `G`.** The number of gradients of single data points is `k (2 |J|)`. -/
theorem cost {pr : Measure E} (H : StrongRunM.{w} (J := J) ν κ γr γn s ξ G pr j) (pos : ∀ x a, 0 ≤ ⟪a, G x a⟫) {f : E → ℝ}
    (hf : Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1)) {p : ℕ} {A : ℝ} (hA : ∀ x, |f x| ≤ A * (1 + ‖x‖ ^ 2) ^ p)
    {φ : E × E → ℝ} (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) (e : ∀ z, genM s G φ z = f z.1 - ∫ x, f x ∂pr)
    (z₀ : E × E) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ k : ℕ, 0 < k → 1 ≤ δ * (k * h) → k * h * h ^ j ≤ δ →
      ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0)
        (u : ℕ → Ω → ((J → ι) × (J → ι)) × E) (z : ℕ → Ω → E × E),
        Run Q ℱ (fun i y => s y + loud J γn ξ h i y) ν h γr κ (dirac z₀) u z →
        k * (2 * Fintype.card J) * ∫ o, ((∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂pr) ^ 2 ∂Q ≤
          2 * (2 * Fintype.card J) / h * ((∫ z, ⟪gv φ z, G z.1 (gv φ z)⟫ ∂pr.prod (stdGaussian E)) + ε) := by
  obtain ⟨h₂, h20, -, C, C0, D⟩ := (H f hf p A hA).2 φ t e 1 one_pos
  obtain ⟨B, hB⟩ : ∃ B, B = ∫ z, ⟪gv φ z, G z.1 (gv φ z)⟫ ∂pr.prod (stdGaussian E) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; exact integral_nonneg fun z => pos _ _
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * B := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = C * exp (1 * ‖z₀‖ ^ 2) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = 4 * √a * K + 4 * K ^ 2 := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨r, hr⟩ : ∃ r, r = min 1 (min √h₂ (2 * ε / (M + 1))) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have r1 : r ≤ 1 := by rw [hr]; exact min_le_left _ _
  have r2 : r ≤ √h₂ := by rw [hr]; exact (min_le_right _ _).trans (min_le_left _ _)
  have r3 : r * M ≤ 2 * ε := by
    have : r ≤ 2 * ε / (M + 1) := by rw [hr]; exact (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ (by positivity)).mp this
    nlinarith
  have r4 : r ^ 2 ≤ h₂ := by rw [← sq_sqrt h20.le]; gcongr
  refine ⟨r ^ 2, by positivity, fun h h0 hh k hk c1 c2 {Ω m0} Q _ ℱ u z hR => ?_⟩
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, b⟩ := (D h h0 (hh.trans r4)).2 Q ℱ z₀ u z hR k hk
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ o, ((∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂pr) ^ 2 ∂Q := ⟨_, rfl⟩
  have m0' : 0 ≤ m := by rw [hm]; exact integral_nonneg fun o => by positivity
  rw [← hm, ← hB, ← ha, ← hK] at b
  rw [← hm, ← hB]
  have x2 : (√h ^ j) ^ 2 = h ^ j := by rw [← pow_mul, mul_comm, pow_mul, sq_sqrt h0.le]
  have := square (by positivity) (sqrt_nonneg m) a0 K0 (by positivity) r0 r1 b c1 (by rw [x2]; exact c2) (hM ▸ r3)
  rw [sq_sqrt m0', ha] at this
  have e1 : k * (2 * Fintype.card J) * m = 2 * Fintype.card J / h * (k * h * m) := by field_simp
  have e2 : 2 * (2 * Fintype.card J) / h * (B + ε) = 2 * Fintype.card J / h * (2 * B + 2 * ε) := by field_simp
  rw [e1, e2]
  gcongr

variable [MeasurableSingletonClass ((J → ι) × (J → ι))] [IsProbabilityMeasure ν]

/-- **The cost without a refresh.** `Σ(x) = cov w' ξ x` is the covariance of the errors, and `Σ₁ = (2 B γn / h) Σ` is the covariance of the error of
one score at the step `h`. For every field `X(x)` of the class with `∇ · X + s · X = f - E_π f` and every `ε > 0` there is `Γ` such that for every
friction parameter `γn ≥ Γ` the number `k B` of gradients of single data points times the mean squared error is at most
`(2 B γn / h) (E_π [X · Σ X] + ε)`, for a small step `h`, a long time `T = k h` and a small `T h ^ j`. The smallest value of `E_π [X · Σ X]` over
these fields is the constant of the lower bound for all methods whose data are normal scores with the covariance `Σ`. -/
theorem optimal {w' : ι → ℝ} {U : E → ℝ} {S : ℕ → ℝ} {α ζ g₀ : ℝ} (hU : ContDiff ℝ ∞ U)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w' i) (w1 : ∑ i, w' i = 1) (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, w' i • ξ i x = 0)
    (g0 : 0 < g₀) (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, cov w' ξ x a⟫) (hν : ∀ b, ν.real {b} = pp (pr w') b)
    (hS : ∀ γn, 0 < γn → Solv s (fric w' ξ 0 γn) (volume.tilted fun x => -U x))
    (hj : j = 1 ∨ j = 2 ∧ ∀ x e u, tri w' (fun i => ξ i x) e u = 0) {f : E → ℝ}
    (hf : Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1)) {p : ℕ} {A : ℝ} (hA : ∀ x, |f x| ≤ A * (1 + ‖x‖ ^ 2) ^ p)
    {X : E → E} (sX : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => X z.1)
    (l : ∀ x, pdiv s X x = f x - ∫ y, f y ∂volume.tilted fun x => -U x) (z₀ : E × E) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ Γ : ℝ, 0 < Γ ∧ ∀ γn : ℝ, Γ ≤ γn → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ k : ℕ, 0 < k → 1 ≤ δ * (k * h) →
      k * h * h ^ j ≤ δ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0)
        (u : ℕ → Ω → ((J → ι) × (J → ι)) × E) (z : ℕ → Ω → E × E),
        Run Q ℱ (fun i y => s y + loud J γn ξ h i y) ν h 0 κ (dirac z₀) u z →
        k * (2 * Fintype.card J) *
            ∫ o, ((∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂Q ≤
          2 * (2 * Fintype.card J) * γn / h * ((∫ x, ⟪X x, cov w' ξ x (X x)⟫ ∂volume.tilted fun x => -U x) + ε) := by
  have P := GrowTheorem.prd_space one_pos hU gr hs α0 inw
  have qN := ExplSize.quadN (E := E)
  have pp' := P.prob
  obtain ⟨b, hb⟩ : ∃ b, b = ∫ x, ∑ i, ‖fderiv ℝ X x (stdOrthonormalBasis ℝ E i)‖ ^ 2 ∂volume.tilted fun x => -U x := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by rw [hb]; exact integral_nonneg fun x => by positivity
  refine ⟨√(2 * b / (g₀ * ε)) + 1, by positivity, fun γn hγ => ?_⟩
  have G0 : 0 < γn := lt_of_lt_of_le (by positivity) hγ
  have G2 : 2 * b / (g₀ * ε) ≤ γn ^ 2 := by
    have a : √(2 * b / (g₀ * ε)) ≤ γn := by linarith
    calc 2 * b / (g₀ * ε) = √(2 * b / (g₀ * ε)) ^ 2 := (sq_sqrt (by positivity)).symm
      _ ≤ γn ^ 2 := by gcongr
  have fe : ∀ x a, fric w' ξ 0 γn x a = γn • cov w' ξ x a := fun x a => by simp [fric]
  have lo' : ∀ x a, γn * g₀ * ‖a‖ ^ 2 ≤ ⟪a, fric w' ξ 0 γn x a⟫ := fun x a => by
    rw [fe, inner_smul_right, mul_assoc]; exact mul_le_mul_of_nonneg_left (lo x a) G0.le
  have H : StrongRunM.{w} (J := J) ν κ 0 γn s ξ (fric w' ξ 0 γn) (volume.tilted fun x => -U x) j :=
    CovaAlgo.algo le_rfl G0 hU gr hs α0 inw κ0 hN w0 w1 hξ m0 (by positivity) lo' hν (hS γn G0) hj
  obtain ⟨φ, t, e⟩ := (H f hf p A hA).1
  have bG : BD (fric w' ξ 0 γn) := (BD.const _).add ((bd_cov hξ).smul γn)
  have hi := high qN P (scs_space hs) (fun g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) (SC_bd qN.nonneg bG)
    (fun x a b => by rw [fe, fe, inner_smul_right, inner_smul_right, cov_symm]) (by positivity) lo' t e hf.1 sX
    (fun g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) l
  rw [← hb] at hi
  simp only [fe, inner_smul_right, integral_const_mul] at hi
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ x, ⟪X x, cov w' ξ x (X x)⟫ ∂volume.tilted fun x => -U x := ⟨_, rfl⟩
  rw [← hI] at hi ⊢
  have small : (γn * g₀)⁻¹ * b ≤ γn * (ε / 2) := by
    rw [inv_mul_le_iff₀ (by positivity)]
    have := (div_le_iff₀ (by positivity)).mp G2
    linarith
  obtain ⟨δ, δ0, c⟩ := cost H (fun x a => le_trans (by positivity) (lo' x a)) hf hA t e z₀ (by positivity : 0 < γn * (ε / 2))
  refine ⟨δ, δ0, fun h h0 hh k hk c1 c2 {Ω m0} Q _ ℱ u z hR => (c h h0 hh k hk c1 c2 Q ℱ u z hR).trans ?_⟩
  simp only [fe, inner_smul_right, integral_const_mul]
  have e1 : 2 * (2 * Fintype.card J) * γn / h * (I + ε) = 2 * (2 * Fintype.card J) / h * (γn * (I + ε)) := by ring
  rw [e1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

end RTS.CovaCost
