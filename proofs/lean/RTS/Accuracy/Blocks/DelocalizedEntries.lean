import RTS.Accuracy.Blocks.DelocalizedBias

/-!
# Blocks of one coordinate: explicit constants (paper: `thm:delocal`)

The blocks are the coordinates in an orthonormal basis `e`. The conditions on the target and on the errors of the scores are bounds for
sums of entries along rows (`Entries`), and none of them contains the dimension.
* `score_mom`: `E s_k² ≤ M` for a target with `H_kk ≤ M`.
* `root_mom`: the root mean square of a function that is bounded by a linear form of the `|s_k|` and constants.
* `sqs_co`: the quadratic part of the field in one coordinate.
* `entry_bias`: the bias of Algorithm 2 for numbers `a j` that bound the velocity gradient, with explicit constants.
* `entry_weak`: the case of weak interactions, `r < m`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.BlkEntry

open KineticRefresh StepExpansion StepSplitting SplitStep BiasFormula MinibatchBias BatchVar ExplGrad ExplNoise ExplThird ExplAlgo
  ExplFull ExplBound MinibatchTheorem MinibatchInstances NfxBias AlgoTwo TargetLaw BlkGeom BlkAlgo BlkWeight BlkDeloc
open CurveTaylor (dir)
open ChainStep (Pk)
open CutSharp (nv Rb pp Kx BD)
open ExplSize (quadN)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : Type*} [Fintype α]
  {e : OrthonormalBasis α ℝ E} {U : E → ℝ} {s : E → E} {γ m M r : ℝ} {Ω : α → α → ℝ}

/-! ### Moments of the score -/

section moments
variable [MeasurableSpace E] [BorelSpace E]

/-- **The second moment of one component of the score** is the mean of the second derivative of the potential. -/
theorem score_mom (p : Pot U s) {u : E} (hi : ∀ x, -⟪fderiv ℝ s x u, u⟫ ≤ M) :
    Integrable (fun x => ⟪s x, u⟫ ^ 2) (volume.tilted fun x => -U x) ∧ ∫ x, ⟪s x, u⟫ ^ 2 ∂(volume.tilted fun x => -U x) ≤ M := by
  obtain ⟨S, hs⟩ := p.force
  obtain ⟨q, ζ, q0, inw⟩ := p.inward
  have Q := GrowTheorem.prd_space one_pos p.smooth p.grad hs q0 inw
  have := Q.prob
  have scs := HypoBoch.scs_space hs
  have V0 : ∀ z : E × E, 0 ≤ ‖z‖ ^ 2 := fun z => sq_nonneg _
  have t : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => ⟪s z.1, u⟫ :=
    ⟨SC_inner V0 scs (SC.const V0 u), fun g hg z => by rw [Set.mem_singleton_iff.mp hg]; simp⟩
  have d : ∀ z : E × E, dir (u, 0) (fun z : E × E => ⟪s z.1, u⟫) z = ⟪fderiv ℝ s z.1 u, u⟫ := fun z => by
    have a := ((hs.smooth.differentiable (by simp)).differentiableAt (x := z.1)).hasFDerivAt
    have b : HasFDerivAt (fun z : E × E => ⟪s z.1, u⟫) _ z := (a.comp z hasFDerivAt_fst).inner ℝ (hasFDerivAt_const u z)
    rw [dir, b.fderiv]; simp
  have k := pos_ibp (.of_quad quadN) Q scs hs.smooth t u
  have i1 : Integrable (fun x => ⟪s x, u⟫ ^ 2) (volume.tilted fun x => -U x) := by
    simp only [pow_two]; exact HypoBoch.int1 Q (SC_mul V0 t.1 t.1)
  have i2 : Integrable (fun x => ⟪fderiv ℝ s x u, u⟫) (volume.tilted fun x => -U x) := by
    refine HypoBoch.int1 Q ?_
    have := SC_dir V0 (u, 0) t.1
    simp only [show dir (u, 0) (fun z : E × E => ⟪s z.1, u⟫) = fun z => ⟪fderiv ℝ s z.1 u, u⟫ from funext d] at this
    exact this
  refine ⟨i1, ?_⟩
  simp only [d, ← pow_two] at k
  rw [integral_fun_fst (μ := volume.tilted fun x => -U x) (ν := stdGaussian E) fun x => ⟪fderiv ℝ s x u, u⟫,
    integral_fun_fst (μ := volume.tilted fun x => -U x) (ν := stdGaussian E) fun x => ⟪s x, u⟫ ^ 2] at k
  simp only [probReal_univ, one_smul] at k
  rw [show ∫ x, ⟪s x, u⟫ ^ 2 ∂(volume.tilted fun x => -U x) = ∫ x, -⟪fderiv ℝ s x u, u⟫ ∂(volume.tilted fun x => -U x) by
    rw [integral_neg]; linarith]
  refine (integral_mono i2.neg (integrable_const M) hi).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

/-- **The root mean square** of a function `F` with `F ≤ (∑ c k |s_k| + t)² + 2 g²` is at most `(∑ c k) √M + t + √2 g`. -/
theorem root_mom (p : Pot U s) (M0 : 0 < M) (hi : ∀ x k, -⟪fderiv ℝ s x (e k), e k⟫ ≤ M) {F : E → ℝ} {c : α → ℝ} (c0 : ∀ k, 0 ≤ c k)
    {C t g : ℝ} (hc : ∑ k, c k ≤ C) (t0 : 0 ≤ t) (g0 : 0 ≤ g) (h : ∀ x, F x ≤ (∑ k, c k * |⟪s x, e k⟫| + t) ^ 2 + 2 * g ^ 2) :
    √(∫ x, F x ∂volume.tilted fun x => -U x) ≤ C * √M + t + √2 * g := by
  have C0 : 0 ≤ ∑ k, c k := sum_nonneg fun k _ => c0 k
  have CC : 0 ≤ C := C0.trans hc
  have R0 : 0 < √M := sqrt_pos.mpr M0
  have RR : √M ^ 2 = M := sq_sqrt M0.le
  have pos : 0 ≤ C * √M + t + √2 * g := by positivity
  by_cases iF : Integrable F (volume.tilted fun x => -U x)
  swap
  · rw [integral_undef iF, sqrt_zero]; exact pos
  obtain ⟨S, hs⟩ := p.force
  obtain ⟨q, ζ, q0, inw⟩ := p.inward
  have := (GrowTheorem.prd_space one_pos p.smooth p.grad hs q0 inw).prob
  have mom := fun k => score_mom p fun x => hi x k
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ k, c k := ⟨_, rfl⟩
  rw [← hD] at C0 hc
  -- a quadratic form in the components
  have iY : Integrable (fun x => ∑ k, c k * ⟪s x, e k⟫ ^ 2) (volume.tilted fun x => -U x) :=
    integrable_finsetSum _ fun k _ => (mom k).1.const_mul (c k)
  have eY : ∫ x, ∑ k, c k * ⟪s x, e k⟫ ^ 2 ∂(volume.tilted fun x => -U x) ≤ D * M := by
    rw [integral_finsetSum _ fun k _ => (mom k).1.const_mul (c k), hD, sum_mul]
    refine sum_le_sum fun k _ => ?_
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (mom k).2 (c0 k)
  have pt : ∀ x, F x ≤ (D + t / √M) * (∑ k, c k * ⟪s x, e k⟫ ^ 2) + (t * D * √M + t ^ 2 + 2 * g ^ 2) := fun x => by
    refine (h x).trans ?_
    obtain ⟨X, hX⟩ : ∃ X, X = ∑ k, c k * |⟪s x, e k⟫| := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ k, c k * ⟪s x, e k⟫ ^ 2 := ⟨_, rfl⟩
    have a1 : X ^ 2 ≤ D * Y := by
      rw [hX, hD, hY]
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k _ => c0 k) (fun k _ => mul_nonneg (c0 k) (sq_nonneg _)) fun k _ => ?_
      rw [mul_pow, sq_abs]; exact (by ring : _ = _).le
    have a2 : 2 * X ≤ Y / √M + D * √M := by
      rw [hX, hD, hY, mul_sum, sum_div, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      have : 2 * |⟪s x, e k⟫| ≤ ⟪s x, e k⟫ ^ 2 / √M + √M := by
        have e1 : ⟪s x, e k⟫ ^ 2 / √M + √M - 2 * |⟪s x, e k⟫| = (|⟪s x, e k⟫| - √M) ^ 2 / √M := by
          rw [← sq_abs ⟪s x, e k⟫]; field_simp; ring
        have : 0 ≤ (|⟪s x, e k⟫| - √M) ^ 2 / √M := by positivity
        linarith
      have := mul_le_mul_of_nonneg_left this (c0 k)
      calc 2 * (c k * |⟪s x, e k⟫|) = c k * (2 * |⟪s x, e k⟫|) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    rw [← hX, ← hY]
    have a3 := mul_le_mul_of_nonneg_left a2 t0
    have e2 : (D + t / √M) * Y = D * Y + t * (Y / √M) := by ring
    rw [e2]; nlinarith
  have i3 := (iY.const_mul (D + t / √M)).add (integrable_const (μ := volume.tilted fun x => -U x) (t * D * √M + t ^ 2 + 2 * g ^ 2))
  have k := integral_mono iF i3 pt
  rw [integral_add' (iY.const_mul _) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul] at k
  have k2 : ∫ x, F x ∂(volume.tilted fun x => -U x) ≤ (D * √M + t) ^ 2 + 2 * g ^ 2 := by
    have := mul_le_mul_of_nonneg_left eY (by positivity : 0 ≤ D + t / √M)
    have e1 : (D + t / √M) * (D * M) = D ^ 2 * √M ^ 2 + t * D * √M := by
      rw [show D * M = D * √M ^ 2 by rw [RR]]; field_simp
    rw [e1] at this
    nlinarith
  refine sqrt_le_iff.mpr ⟨pos, k2.trans ?_⟩
  have a : (D * √M + t) ^ 2 ≤ (C * √M + t) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (add_le_add (mul_le_mul_of_nonneg_right hc R0.le) le_rfl) 2
  have b : (√2 * g) ^ 2 = 2 * g ^ 2 := by rw [mul_pow, sq_sqrt zero_le_two]
  have c : 0 ≤ 2 * (C * √M + t) * (√2 * g) := by positivity
  nlinarith

end moments

/-! ### One coordinate as a block -/

/-- The projection on one coordinate. -/
noncomputable def co (e : OrthonormalBasis α ℝ E) (j : α) : E →L[ℝ] E := (innerSL ℝ (e j)).smulRight (e j)

theorem co_apply (j : α) (x : E) : co e j x = ⟪e j, x⟫ • e j := rfl

theorem co_norm (j : α) (x : E) : ‖co e j x‖ = |⟪e j, x⟫| := by
  rw [co_apply, norm_smul, e.orthonormal.1 j, mul_one, Real.norm_eq_abs]

theorem co_split : Split (co e) where
  tot x := by simp only [co_apply]; exact e.sum_repr' x
  sym j x y := by
    rw [co_apply, co_apply, inner_smul_left, inner_smul_right, conj_trivial, real_inner_comm (e j) x]; ring
  orth i j x h := by rw [co_apply, co_apply, inner_smul_right, e.orthonormal.2 h, mul_zero, zero_smul]

/-- **The quadratic part of the field in one coordinate**: the sum of the squares of the entries of one matrix. -/
theorem sqs_co {A : E → E →L[ℝ] E} (h : ∀ (c : ℝ) u, A (c • u) = c • A u) (j : α) (sym : ∀ a c, ⟪A (e j) a, c⟫ = ⟪a, A (e j) c⟫) :
    sqs (co e j) A = ∑ a, ∑ b, ⟪A (e j) (e a), e b⟫ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  have k : ∀ k i, ‖A (co e j (b k)) (b i)‖ ^ 2 = ⟪e j, b k⟫ ^ 2 * ‖A (e j) (b i)‖ ^ 2 := fun k i => by
    rw [co_apply, h, _root_.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have t : sqs (co e j) A = ∑ i, ‖A (e j) (b i)‖ ^ 2 := by
    change ∑ k, ∑ i, ‖A (co e j (b k)) (b i)‖ ^ 2 = _
    simp only [k, ← mul_sum, ← sum_mul]
    rw [b.sum_sq_inner_left (e j), e.orthonormal.1, one_pow, one_mul]
  rw [t, show ∑ i, ‖A (e j) (b i)‖ ^ 2 = ∑ i, ∑ a, ⟪A (e j) (b i), e a⟫ ^ 2 from
    sum_congr rfl fun i _ => (e.sum_sq_inner_left _).symm, Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [e.sum_sq_inner_left, ← b.sum_sq_inner_right]
  exact sum_congr rfl fun i _ => by rw [sym]

/-- The sum of the squares is at most the square of the sum of the absolute values. -/
theorem sq_abs_sum {β : Type*} [Fintype β] (F : α → β → ℝ) : ∑ a, ∑ b, F a b ^ 2 ≤ (∑ a, ∑ b, |F a b|) ^ 2 := by
  refine (sum_le_sum fun a _ => ?_).trans (sum_sq_le_sq_sum_of_nonneg fun a _ => sum_nonneg fun b _ => abs_nonneg _)
  have := sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun b => |F a b|) fun b _ => abs_nonneg _
  simpa only [sq_abs] using this

/-! ### The theorem with explicit constants -/

/-- **Bounds for the entries** in the basis `e`, at every point `x`. `H = -Ds` is the Hessian of the potential, `w i` the probability and
`ξ i x` the error of the score `i`, and `B` the size of the batch.
* `H_jj` is between `m` and `M`, `|H_ij| ≤ Ω i j` for `i ≠ j`, and the rows of `Ω` have sums of at most `r` outside the diagonal.
* `∑ a, ∑ b, |∂_a ∂_b ∂_j L| ≤ τ` for every `j`.
* The covariance `Σ₁` of one error has `|(Σ₁)_ij| ≤ B Θ i j`, and the rows of `Θ` have sums of at most `σ`.
* The third moment of one error has `∑ a, ∑ b, |T₃(a, b, j)| ≤ B² t` for every `j`. -/
structure Entries [DecidableEq α] {ι : Type*} [Fintype ι] (e : OrthonormalBasis α ℝ E) (s : E → E) (w : ι → ℝ) (ξ : ι → E → E) (B m M r τ σ t : ℝ)
    (Ω Θ : α → α → ℝ) : Prop where
  lo : ∀ x j, m ≤ -⟪fderiv ℝ s x (e j), e j⟫
  hi : ∀ x j, -⟪fderiv ℝ s x (e j), e j⟫ ≤ M
  nonneg : ∀ i j, 0 ≤ Ω i j
  off : ∀ x i j, i ≠ j → |⟪fderiv ℝ s x (e j), e i⟫| ≤ Ω i j
  row : ∀ i, ∑ j ∈ univ.erase i, Ω i j ≤ r
  third : ∀ x j, ∑ a, ∑ b, |⟪fderiv ℝ (fderiv ℝ s) x (e j) (e a), e b⟫| ≤ τ
  cov : ∀ x i j, |⟪Cv w (fun i => ξ i x) (e j), e i⟫| ≤ B * Θ i j
  covrow : ∀ i, ∑ j, Θ i j ≤ σ
  skew : ∀ x j, ∑ a, ∑ b, |⟪Tk w (fun i => ξ i x) (e j) (e a), e b⟫| ≤ B ^ 2 * t

variable [DecidableEq α] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E → E} {B τ σ t : ℝ} {Θ : α → α → ℝ}

/-- The conditions on the Hessian of `BlkWeight` for blocks of one coordinate. -/
theorem Entries.weak (H : Entries e s w ξ B m M r τ σ t Ω Θ) : Weak (co e) s m M r Ω where
  lo x j u := by
    rw [co_norm, sq_abs, co_apply, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
    nlinarith [H.lo x j, sq_nonneg ⟪e j, u⟫]
  hi x j u := by
    rw [co_norm, sq_abs, co_apply, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
    nlinarith [H.hi x j, sq_nonneg ⟪e j, u⟫]
  nonneg := H.nonneg
  off x i j h u := by
    rw [co_norm, co_norm, co_apply, map_smul, inner_smul_right, abs_mul, real_inner_comm (fderiv ℝ s x (e j)) (e i), mul_comm]
    exact mul_le_mul_of_nonneg_right (H.off x i j h) (abs_nonneg _)
  row := H.row

/-- One component of a linear map of the score. -/
theorem comp_le (T : E →L[ℝ] E) (y : E) (j : α) {q : α → ℝ} (h : ∀ k, |⟪T (e k), e j⟫| ≤ q k) :
    |⟪e j, T y⟫| ≤ ∑ k, q k * |⟪y, e k⟫| := by
  have : T y = ∑ k, ⟪e k, y⟫ • T (e k) := by
    conv_lhs => rw [← e.sum_repr' y]
    rw [_root_.map_sum]; exact sum_congr rfl fun k _ => by rw [map_smul]
  rw [this, inner_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [inner_smul_right, abs_mul, real_inner_comm (T (e k)), real_inner_comm y (e k), mul_comm]
  exact mul_le_mul_of_nonneg_right (h k) (abs_nonneg _)

section bounds
variable [MeasurableSpace E] [BorelSpace E]

/-- **The field of the score noise in one coordinate**: `(E X_j²)^(1/2) ≤ σ √M / 4 + √2 t / 3`. -/
theorem Entries.X_le (H : Entries e s w ξ B m M r τ σ t Ω Θ) (p : Pot U s) (B0 : 0 < B) (M0 : 0 < M) (j : α) :
    √(∫ x, X2 (co e j) s w ξ B x ∂volume.tilted fun x => -U x) ≤ σ / 4 * √M + 0 + √2 * (t / 3) := by
  have t0 : 0 ≤ t := by
    have := (sum_nonneg fun a _ => sum_nonneg fun b _ => abs_nonneg _).trans (H.skew 0 j)
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have Θ0 : ∀ i j, 0 ≤ Θ i j := fun i j => nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (H.cov 0 i j)) B0
  refine root_mom p M0 H.hi (c := fun k => Θ j k / 4) (fun k => div_nonneg (Θ0 j k) (by norm_num))
    (by rw [← sum_div]; exact div_le_div_of_nonneg_right (H.covrow j) (by norm_num)) le_rfl (by positivity) fun x => ?_
  have a := comp_le (e := e) (Cv w fun i => ξ i x) (s x) j (q := fun k => B * Θ j k) fun k => H.cov x j k
  have b : sqs (co e j) (Tk w fun i => ξ i x) ≤ (B ^ 2 * t) ^ 2 := by
    rw [sqs_co (fun c u => by simp only [Tk, inner_smul_right, smul_sum, smul_smul]; exact sum_congr rfl fun i _ => by ring_nf) j
      (Tk_sym (e j))]
    exact (sq_abs_sum _).trans (pow_le_pow_left₀ (sum_nonneg fun a _ => sum_nonneg fun b _ => abs_nonneg _) (H.skew x j) 2)
  have c : ∑ k, B * Θ j k * |⟪s x, e k⟫| = 4 * B * ∑ k, Θ j k / 4 * |⟪s x, e k⟫| := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  rw [c] at a
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ k, Θ j k / 4 * |⟪s x, e k⟫| := ⟨_, rfl⟩
  rw [X2, co_norm, sq_abs, ← hX, add_zero]
  rw [← hX] at a
  have a2 := sq_le_sq' (by linarith [neg_abs_le ⟪e j, Cv w (fun i => ξ i x) (s x)⟫]) ((le_abs_self _).trans a)
  have e1 : (4 * B * X) ^ 2 / (16 * B ^ 2) = X ^ 2 := by field_simp; ring
  have e2 : 2 * (B ^ 2 * t) ^ 2 / (9 * B ^ 4) = 2 * (t / 3) ^ 2 := by field_simp; ring
  rw [← e1, ← e2]
  gcongr

/-- **The whole field in one coordinate**: `(E W_j²)^(1/2) ≤ (M + r + σ) √M / 4 + τ / 8 + √2 (τ / 24 + t / 3)`. -/
theorem Entries.W_le (H : Entries e s w ξ B m M r τ σ t Ω Θ) (p : Pot U s) (B0 : 0 < B) (m0 : 0 < m) (M0 : 0 < M) (j : α) :
    √(∫ x, W2 (co e j) s w ξ B x ∂volume.tilted fun x => -U x) ≤ (M + r + σ) / 4 * √M + τ / 8 + √2 * (τ / 24 + t / 3) := by
  obtain ⟨S, hs⟩ := p.force
  have sym := pot_sym p
  have t0 : 0 ≤ t := by
    have := (sum_nonneg fun a _ => sum_nonneg fun b _ => abs_nonneg _).trans (H.skew 0 j)
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have τ0 : 0 ≤ τ := (sum_nonneg fun a _ => sum_nonneg fun b _ => abs_nonneg _).trans (H.third 0 j)
  have Θ0 : ∀ i j, 0 ≤ Θ i j := fun i j => nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (H.cov 0 i j)) B0
  let O : α → ℝ := fun k => if k = j then M else Ω j k
  have O0 : ∀ k, 0 ≤ O k := fun k => by simp only [O]; split_ifs <;> [exact M0.le; exact H.nonneg j k]
  have Os : ∑ k, O k ≤ M + r := by
    rw [← add_sum_erase _ _ (mem_univ j)]
    refine add_le_add (by simp [O]) (le_trans (le_of_eq ?_) (H.row j))
    exact sum_congr rfl fun k hk => by simp only [O, if_neg (ne_of_mem_erase hk)]
  have hO : ∀ x k, |⟪fderiv ℝ s x (e k), e j⟫| ≤ O k := fun x k => by
    simp only [O]; split_ifs with h
    · rw [h]; exact abs_le.mpr ⟨by linarith [H.hi x j], by linarith [H.lo x j]⟩
    · exact H.off x j k (Ne.symm h)
  refine root_mom p M0 H.hi (c := fun k => (O k + Θ j k) / 4) (fun k => div_nonneg (add_nonneg (O0 k) (Θ0 j k)) (by norm_num))
    (by rw [← sum_div, sum_add_distrib]; exact div_le_div_of_nonneg_right (add_le_add Os (H.covrow j)) (by norm_num))
    (by positivity) (by positivity) fun x => ?_
  have a1 := comp_le (e := e) (Cv w fun i => ξ i x) (s x) j (q := fun k => B * Θ j k) fun k => H.cov x j k
  have a2 := comp_le (e := e) (fderiv ℝ s x) (s x) j (q := O) (hO x)
  have a3 : |⟪e j, lapS s x⟫| ≤ τ := by
    have : ⟪e j, lapS s x⟫ = ∑ a, ⟪fderiv ℝ (fderiv ℝ s) x (e j) (e a), e a⟫ := by
      have k1 := LinearMap.trace_eq_sum_inner ((fderiv ℝ (fderiv ℝ s) x (e j) : E →L[ℝ] E) : E →ₗ[ℝ] E) (stdOrthonormalBasis ℝ E)
      have k2 := LinearMap.trace_eq_sum_inner ((fderiv ℝ (fderiv ℝ s) x (e j) : E →L[ℝ] E) : E →ₗ[ℝ] E) e
      rw [real_inner_comm, ← second_trace hs.smooth sym, trc]
      exact (k1.symm.trans k2).trans (sum_congr rfl fun a _ => real_inner_comm _ _)
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => ?_).trans (H.third x j))
    exact single_le_sum (f := fun b => |⟪fderiv ℝ (fderiv ℝ s) x (e j) (e a), e b⟫|) (fun b _ => abs_nonneg _) (mem_univ a)
  have b : sqs (co e j) (GG s w ξ B x) ≤ (τ / 24 + t / 3) ^ 2 := by
    rw [sqs_co (fun c u => by
        simp only [GG, map_smul, Tk, inner_smul_right, smul_add, smul_sum, smul_smul]
        congr 1
        · rw [mul_comm]
        · exact sum_congr rfl fun i _ => by ring_nf) j (fun a c => by
        simp only [GG, _root_.add_apply, _root_.smul_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          conj_trivial]
        rw [Tk_sym, third_sym hs.smooth sym])]
    refine (sq_abs_sum _).trans (pow_le_pow_left₀ (sum_nonneg fun a _ => sum_nonneg fun b _ => abs_nonneg _) ?_ 2)
    have k : ∀ a b, |⟪GG s w ξ B x (e j) (e a), e b⟫| ≤ 1 / 24 * |⟪fderiv ℝ (fderiv ℝ s) x (e j) (e a), e b⟫| +
        (3 * B ^ 2)⁻¹ * |⟪Tk w (fun i => ξ i x) (e j) (e a), e b⟫| := fun a b => by
      simp only [GG, _root_.add_apply, _root_.smul_apply, inner_add_left, inner_smul_left, conj_trivial]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_neg, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 24),
        abs_of_nonneg (by positivity : 0 ≤ (3 * B ^ 2)⁻¹)]
    refine (sum_le_sum fun a _ => sum_le_sum fun b _ => k a b).trans ?_
    simp only [sum_add_distrib, ← mul_sum]
    have q1 := H.third x j
    have q2 := mul_le_mul_of_nonneg_left (H.skew x j) (by positivity : 0 ≤ (3 * B ^ 2)⁻¹)
    have q3 : (3 * B ^ 2)⁻¹ * (B ^ 2 * t) = t / 3 := by field_simp
    linarith
  -- the vector part
  have d : |⟪e j, dd s w ξ B x⟫| ≤ ∑ k, (O k + Θ j k) / 4 * |⟪s x, e k⟫| + τ / 8 := by
    have q : ∑ k, (O k + Θ j k) / 4 * |⟪s x, e k⟫| = 1 / 4 * ∑ k, O k * |⟪s x, e k⟫| + (4 * B)⁻¹ * ∑ k, B * Θ j k * |⟪s x, e k⟫| := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by field_simp
    have k : ⟪e j, dd s w ξ B x⟫ = -(1 / 4) * ⟪e j, fderiv ℝ s x (s x)⟫ - 1 / 8 * ⟪e j, lapS s x⟫ +
        (4 * B)⁻¹ * ⟪e j, Cv w (fun i => ξ i x) (s x)⟫ := by
      simp only [dd, inner_add_right, inner_sub_right, inner_smul_right]
    have b1 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ (4 * B)⁻¹)
    have b0 : |(4 * B)⁻¹ * ⟪e j, Cv w (fun i => ξ i x) (s x)⟫| = (4 * B)⁻¹ * |⟪e j, Cv w (fun i => ξ i x) (s x)⟫| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (4 * B)⁻¹)]
    rw [← b0] at b1
    rw [k, q]
    obtain ⟨c1, c2⟩ := abs_le.mp b1
    obtain ⟨c3, c4⟩ := abs_le.mp a2
    obtain ⟨c5, c6⟩ := abs_le.mp a3
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [BlkDeloc.W2, co_norm]
  have := pow_le_pow_left₀ (abs_nonneg _) d 2
  linarith

end bounds

section algorithm
variable [MeasurableSpace E] [BorelSpace E] {J : Type*} [Fintype J] [DecidableEq J]

/-- **The leading bias of Algorithm 2 with explicit constants**, for a target with the bounds `Entries`. The numbers `a j` bound the
derivatives `∂φ / ∂v_j` of the solutions for `f`. Apart from `∑ a j` the bounds contain only the numbers of `Entries`. `b₀` is the
coefficient of the full-gradient chain and `b` the one of Algorithm 2. -/
theorem entry_bias {κ : ℝ} (p : Pot U s) (H : Entries e s w ξ (2 * Fintype.card J) m M r τ σ t Ω Θ) (m0 : 0 < m) (M0 : 0 < M)
    (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i)
    (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i)) (mz : ∀ x, ∑ i, w i • ξ i x = 0) [MeasurableSpace (J → ι)]
    [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
    (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    ∃ h₁, 0 < h₁ ∧ (∀ h, 0 < h → h ≤ h₁ → One {0} (Pk s (fun b x => nv (av fun i => ξ i x) b) ν
        (Kx κ fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a) γ h) ∧ One {0} (fullG s γ h)) ∧
    ∀ (f : E → ℝ) (a : α → ℝ), Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1) → Loc (co e) s γ f a → ∃ b₀ b : ℝ,
        Order2 {0} (volume.tilted fun x => -U x) (fullG s γ) h₁ f b₀ ∧
        Order2 {0} (volume.tilted fun x => -U x) (Pk s (fun b x => nv (av fun i => ξ i x) b) ν
          (Kx κ fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a) γ) h₁ f b ∧
        |b - b₀| ≤ (∑ j, a j) * (σ / 4 * √M + √2 / 3 * t) ∧
        |b| ≤ (∑ j, a j) * ((M + r + σ) / 4 * √M + (1 / 8 + √2 / 24) * τ + √2 / 3 * t) := by
  have B0 : (0 : ℝ) < 2 * Fintype.card J := by
    have : (0 : ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
    positivity
  exact delocal_uniform p (co_split (e := e)) γ0 κ0 hN w0 w1 hξ mz hν
    (β₀ := σ / 4 * √M + √2 / 3 * t) (β := (M + r + σ) / 4 * √M + (1 / 8 + √2 / 24) * τ + √2 / 3 * t)
    (fun j => (H.X_le p B0 M0 j).trans_eq (by ring)) (fun j => (H.W_le p B0 m0 M0 j).trans_eq (by ring))

/-- **Weak interactions between the coordinates.** If `r < m` and `γ² ≥ 2 (m + M)`, then every `f` that changes by at most
`∑ l j |x_j - y_j|` has numbers `a j` that bound the derivatives `∂φ / ∂v_j` of its solutions, with the sum at most `(∑ l j) / (m - r)`. -/
theorem entry_weak {B : ℝ} (p : Pot U s) (H : Entries e s w ξ B m M r τ σ t Ω Θ) (m0 : 0 < m) (hr : r < m) (γ0 : 0 < γ)
    (hγ : 2 * (m + M) ≤ γ ^ 2) {f : E → ℝ} {l : α → ℝ} (hf : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => f z.1)
    (l0 : ∀ j, 0 ≤ l j) (hl : ∀ x y, |f y - f x| ≤ ∑ j, l j * |⟪e j, y - x⟫|) :
    ∃ a : α → ℝ, Loc (co e) s γ f a ∧ ∑ j, a j ≤ (∑ j, l j) / (m - r) := by
  obtain ⟨a, ha, -, sa⟩ := weak_loc p (co_split (e := e)) H.weak m0 hr γ0 hγ hf l0 fun x y => by simpa only [co_norm] using hl x y
  exact ⟨a, ha, sa⟩

end algorithm

end RTS.BlkEntry
