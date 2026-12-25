import RTS.Accuracy.Blocks.SeminormGradient
import RTS.Accuracy.Blocks.WeaklyInteractingBlocks

/-!
# The leading bias in terms of the blocks (paper: `thm:delocal`)

The target is `π ∝ exp (-U)` with the score `s = -∇U`, and the space is a sum of orthogonal blocks with the projections `P j`.
* `Loc`: numbers `a j` with `|P_j ∇_v φ| ≤ a j` at every point, for every solution `φ` of the Poisson equation for `f`. `loc_weak` gives them
  for weakly interacting blocks (`BlkWeight.Weak`), and `BlkLocal.loc_local` for local interactions.
* `W2`, `X2`: the mean squares over the velocity of the block `P_j` of the fields `W₀ + X` and `X` of the bias (`W2_eq`, `X2_eq`).
* `delocal`: the bias coefficients of Algorithm 2 are at most `∑ a j` times the root mean squares of the fields in the blocks.
* `delocal_uniform`: if these root mean squares are at most `β`, then `|b| ≤ (∑ a j) β`. The number of blocks enters only through `∑ a j`.
* `weak_loc`: for weakly interacting blocks such numbers exist with `∑ a j ≤ (∑ l j) / (m - r)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.BlkDeloc

open KineticRefresh StepExpansion StepSplitting SplitStep BiasFormula MinibatchBias BatchVar ExplGrad ExplNoise ExplThird ExplAlgo
  ExplFull ExplBound MinibatchTheorem MinibatchInstances NfxBias AlgoTwo TargetLaw BlkGeom BlkAlgo BlkCouple BlkWeight
open ChainStep (Pk)
open CutSharp (nv Rb pp Kx half_batch batch_ok bd_av bd_Rb BD)
open ExplSize (quadN)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {α : Type*} [Fintype α] [DecidableEq α] {P : α → E →L[ℝ] E}
  {U : E → ℝ} {s : E → E} {γ m M r : ℝ} {Ω : α → α → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The score of a smooth potential has a symmetric derivative. -/
theorem pot_sym (p : Pot U s) (x a c : E) : ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫ := by
  obtain ⟨S, hs⟩ := p.force
  exact hess_sym p.smooth p.grad hs.smooth x a c

/-- **Bounds for the velocity gradient in the blocks**: `|P_j ∇_v φ| ≤ a j` at every point, for every solution `φ` of the Poisson equation
for `f`. -/
def Loc (P : α → E →L[ℝ] E) (s : E → E) (γ : ℝ) (f : E → ℝ) (a : α → ℝ) : Prop :=
  (∀ j, 0 ≤ a j) ∧ ∀ (φ : E × E → ℝ) (c : ℝ), Test (fun z : E × E => ‖z‖ ^ 2) {0} φ →
    (∀ z, ChainGenerator.gen s γ φ z = f z.1 - c) → ∀ z j, ‖P j (gv φ z)‖ ≤ a j

/-- The bounds in the blocks give a bound in the weighted sum of the norms of the blocks. -/
theorem Loc.bnd (B : Split P) {f : E → ℝ} {a : α → ℝ} (h : Loc P s γ f a) : BlkGrad.Bnd s γ f (bn a P) := fun φ c t e z u => by
  have k : ⟪gv φ z, u⟫ = ∑ j, ⟪P j (gv φ z), P j u⟫ := by
    conv_lhs => rw [← B.tot u, inner_sum]
    exact sum_congr rfl fun j _ => by rw [B.sym, B.idem]
  rw [k, bn_apply h.1]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h.2 φ c t e z j) (norm_nonneg _))

/-- **Weakly interacting blocks.** Let `f` change by at most `∑ l j |x_j - y_j|`, and let `a j ≥ 0` satisfy
`l j + ∑_{i ≠ j} a i Ω i j ≤ m a j`. If `γ² ≥ 2 (m + M)`, then the numbers `a j` bound the velocity gradient of every solution. -/
theorem loc_weak (p : Pot U s) (B : Split P) (W : Weak P s m M r Ω) (γ0 : 0 < γ) (hγ : 2 * (m + M) ≤ γ ^ 2) {l a : α → ℝ}
    (l0 : ∀ j, 0 ≤ l j) (a0 : ∀ j, 0 ≤ a j) (ha : ∀ j, l j + ∑ i ∈ univ.erase j, a i * Ω i j ≤ m * a j) {f : E → ℝ}
    (hf : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => f z.1) (hl : ∀ x y, |f y - f x| ≤ ∑ j, l j * ‖P j (y - x)‖) :
    Loc P s γ f a := by
  refine ⟨a0, fun φ c t e z j => ?_⟩
  have D := dom_of_weak B W (pot_sym p) hγ a0 l0 ha
  have k := BlkGrad.grad p γ0 D hf hl φ c t e z (P j (gv φ z))
  rw [bn_block B a0, ← B.sym, ← B.idem, B.sym, B.idem, real_inner_self_eq_norm_mul_norm, abs_mul_self] at k
  rcases (norm_nonneg (P j (gv φ z))).eq_or_lt with h | h
  · rw [← h]; exact a0 j
  · exact le_of_mul_le_mul_right k h

/-- The sum of the squares over all blocks. -/
theorem Loc.all (B : Split P) {f : E → ℝ} {a : α → ℝ} (h : Loc P s γ f a) {φ : E × E → ℝ} {c : ℝ}
    (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) (e : ∀ z, ChainGenerator.gen s γ φ z = f z.1 - c) (z : E × E) :
    ‖gv φ z‖ ^ 2 ≤ ∑ j, a j ^ 2 := by
  rw [B.norm_sq]; exact sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h.2 φ c t e z j) 2

/-! ### The field in one block -/

section field
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]

/-- The matrix `∂_u H / 24 - T₃(·, ·, u) / (3 B²)` of the quadratic part of the field, `H = -Ds`. -/
noncomputable def GG (s : E → E) (w : ι → ℝ) (ξ : ι → E → E) (B : ℝ) (x u : E) : E →L[ℝ] E :=
  (-(1 / 24) : ℝ) • fderiv ℝ (fderiv ℝ s) x u + -(3 * B ^ 2)⁻¹ • Tk w (fun i => ξ i x) u

/-- The sum of the squares of the entries of `A (Q e)` for `e` in an orthonormal basis. -/
noncomputable def sqs (Q : E →L[ℝ] E) (A : E → E →L[ℝ] E) : ℝ :=
  ∑ k, ∑ i, ‖A (Q (stdOrthonormalBasis ℝ E k)) (stdOrthonormalBasis ℝ E i)‖ ^ 2

/-- The mean square of the block `Q` of the field `W₀ + X` over the velocity. -/
noncomputable def W2 (Q : E →L[ℝ] E) (s : E → E) (w : ι → ℝ) (ξ : ι → E → E) (B : ℝ) (x : E) : ℝ :=
  ‖Q (dd s w ξ B x)‖ ^ 2 + 2 * sqs Q (GG s w ξ B x)

/-- The mean square of the block `Q` of the field `X` of the score noise over the velocity. -/
noncomputable def X2 (Q : E →L[ℝ] E) (s : E → E) (w : ι → ℝ) (ξ : ι → E → E) (B : ℝ) (x : E) : ℝ :=
  ‖Q (Cv w (fun i => ξ i x) (s x))‖ ^ 2 / (16 * B ^ 2) + 2 * sqs Q (Tk w fun i => ξ i x) / (9 * B ^ 4)

variable {w : ι → ℝ} {ξ : ι → E → E}

theorem W2_eq {Q : E →L[ℝ] E} (hQ : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) (hs : ContDiff ℝ ∞ s)
    (sym : ∀ x a c, ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫) (w1 : ∑ i, w i = 1) (mz : ∀ x, ∑ i, w i • ξ i x = 0)
    (hN : 2 ≤ Fintype.card J) [MeasurableSpace (J → ι)] {ν : Measure ((J → ι) × (J → ι))} (hν : ∀ b, ν.real {b} = pp (pr w) b) (x : E) :
    ∫ v, ‖Q (W0 s (x, v) + X s (fun b x => nv (av fun i => ξ i x) b) (fun (b : (J → ι) × (J → ι)) x =>
        (1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2)) ν (x, v))‖ ^ 2 ∂stdGaussian E =
      W2 Q s w ξ (2 * Fintype.card J) x := by
  refine quad_moment quadN (Q (dd s w ξ (2 * Fintype.card J) x))
    (fun k => GG s w ξ (2 * Fintype.card J) x (Q (stdOrthonormalBasis ℝ E k))) (fun v k => ?_) (fun k u v => ?_)
  · rw [hQ, hQ]; exact W_in hs sym w1 mz hN hν x v _
  · simp only [GG, _root_.add_apply, _root_.smul_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [Tk_sym, third_sym hs sym]

theorem X2_eq {Q : E →L[ℝ] E} (hQ : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) (w1 : ∑ i, w i = 1) (mz : ∀ x, ∑ i, w i • ξ i x = 0)
    (hN : 2 ≤ Fintype.card J) [MeasurableSpace (J → ι)] {ν : Measure ((J → ι) × (J → ι))} (hν : ∀ b, ν.real {b} = pp (pr w) b) (x : E) :
    ∫ v, ‖Q (X s (fun b x => nv (av fun i => ξ i x) b) (fun (b : (J → ι) × (J → ι)) x =>
        (1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2)) ν (x, v))‖ ^ 2 ∂stdGaussian E =
      X2 Q s w ξ (2 * Fintype.card J) x := by
  rw [quad_moment quadN (Q ((4 * (2 * Fintype.card J : ℝ))⁻¹ • Cv w (fun i => ξ i x) (s x)))
    (fun k => -(3 * (2 * Fintype.card J : ℝ) ^ 2)⁻¹ • Tk w (fun i => ξ i x) (Q (stdOrthonormalBasis ℝ E k))) (fun v k => ?_)
    (fun k u v => ?_)]
  · have B0 : (2 * Fintype.card J : ℝ) ≠ 0 := by
      have : (0 : ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
      positivity
    simp only [X2, sqs, map_smul, _root_.smul_apply, norm_smul, mul_pow, norm_neg, norm_inv, Real.norm_eq_abs, sq_abs, inv_pow, ← mul_sum]
    field_simp
    ring
  · rw [hQ, hQ]; exact X_in w1 mz hN hν x v _
  · rw [_root_.smul_apply, _root_.smul_apply, inner_smul_left, inner_smul_right, conj_trivial, Tk_sym]

end field

/-- The mean is at most the root of the mean square. -/
theorem mean_root {β : Type*} [MeasurableSpace β] {μ : Measure β} [IsProbabilityMeasure μ] {g : β → ℝ} (m : AEStronglyMeasurable g μ)
    (i : Integrable (fun z => g z ^ 2) μ) : ∫ z, g z ∂μ ≤ √(∫ z, g z ^ 2 ∂μ) := by
  refine le_sqrt_of_sq_le ?_
  have a := variance_eq_sub ((memLp_two_iff_integrable_sq m).mpr i)
  have b := variance_nonneg g μ
  rw [a] at b
  simp only [Pi.pow_apply] at b
  linarith

/-! ### The theorem -/

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]

/-- **The leading bias of Algorithm 2 in terms of the blocks.** If the numbers `a j` bound the velocity gradient of the solutions for `f` in
the blocks, then the coefficients `b₀` of the full-gradient chain and `b` of Algorithm 2 satisfy `|b - b₀| ≤ ∑ a j (E |X_j|²)^(1/2)` and
`|b| ≤ ∑ a j (E |(W₀ + X)_j|²)^(1/2)`. The largest step `h₁` does not depend on `f` and on `a`. -/
theorem delocal {w : ι → ℝ} {ξ : ι → E → E} {κ : ℝ} (p : Pot U s) (B : Split P) (γ0 : 0 < γ)
    (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i))
    (mz : ∀ x, ∑ i, w i • ξ i x = 0) [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
    {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    ∃ h₁, 0 < h₁ ∧ (∀ h, 0 < h → h ≤ h₁ → One {0} (Pk s (fun b x => nv (av fun i => ξ i x) b) ν
        (Kx κ fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a) γ h) ∧ One {0} (fullG s γ h)) ∧
    ∀ (f : E → ℝ) (a : α → ℝ), Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1) → Loc P s γ f a → ∃ b₀ b : ℝ,
        Order2 {0} (volume.tilted fun x => -U x) (fullG s γ) h₁ f b₀ ∧
        Order2 {0} (volume.tilted fun x => -U x) (Pk s (fun b x => nv (av fun i => ξ i x) b) ν
          (Kx κ fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a) γ) h₁ f b ∧
        |b - b₀| ≤ ∑ j, a j * √(∫ x, X2 (P j) s w ξ (2 * Fintype.card J) x ∂volume.tilted fun x => -U x) ∧
        |b| ≤ ∑ j, a j * √(∫ x, W2 (P j) s w ξ (2 * Fintype.card J) x ∂volume.tilted fun x => -U x) := by
  obtain ⟨h₁, h10, O, F⟩ := BlkGrad.semi_size p γ0 κ0 hN w0 w1 hξ mz hν
  obtain ⟨S, hs⟩ := p.force
  obtain ⟨q, ζ, q0, inw⟩ := p.inward
  have Q := GrowTheorem.prd_space one_pos p.smooth p.grad hs q0 inw
  have := Q.prob
  have V0 : ∀ z : E × E, 0 ≤ ‖z‖ ^ 2 := fun z => sq_nonneg _
  refine ⟨h₁, h10, O, fun f a hf ha => ?_⟩
  have a0 := ha.1
  obtain ⟨b₀, b, o₀, o, sX, sW, -, k1, k2⟩ := F f _ hf (ha.bnd B)
  -- from the seminorm of a field to the mean squares in the blocks
  have k : ∀ {Y : E × E → E} {Z : α → E → ℝ}, SC (fun z : E × E => ‖z‖ ^ 2) Y →
      (∀ j x, ∫ v, ‖P j (Y (x, v))‖ ^ 2 ∂stdGaussian E = Z j x) →
      ∫ z, bn a P (Y z) ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤
        ∑ j, a j * √(∫ x, Z j x ∂volume.tilted fun x => -U x) := fun {Y Z} hY hZ => by
    have i2 : ∀ j, Integrable (fun z => ‖P j (Y z)‖ ^ 2) ((volume.tilted fun x => -U x).prod (stdGaussian E)) := fun j =>
      Q.int _ (SC_normsq V0 (SC.clm V0 (P j) hY))
    have ms : ∀ j, AEStronglyMeasurable (fun z => ‖P j (Y z)‖) ((volume.tilted fun x => -U x).prod (stdGaussian E)) := fun j =>
      ((P j).continuous.comp hY.1.continuous).norm.aestronglyMeasurable
    have i1 : ∀ j, Integrable (fun z => ‖P j (Y z)‖) ((volume.tilted fun x => -U x).prod (stdGaussian E)) := fun j =>
      ((memLp_two_iff_integrable_sq (ms j)).mpr (i2 j)).integrable (by norm_num)
    simp only [bn_apply a0]
    rw [integral_finsetSum _ fun j _ => (i1 j).const_mul (a j)]
    refine sum_le_sum fun j _ => ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((mean_root (ms j) (i2 j)).trans_eq ?_) (a0 j)
    rw [integral_prod _ (i2 j)]
    simp only [hZ]
  exact ⟨b₀, b, o₀, o, k1.trans (k sX fun j x => X2_eq (B.sym j) w1 mz hN hν x),
    k2.trans (k sW fun j x => W2_eq (B.sym j) hs.smooth (pot_sym p) w1 mz hN hν x)⟩

/-- **A bound that contains only the sum of the numbers `a j`.** If the root mean squares of the blocks of the fields `X` and `W₀ + X` are at
most `β₀` and `β`, then `|b - b₀| ≤ (∑ a j) β₀` and `|b| ≤ (∑ a j) β`. -/
theorem delocal_uniform {w : ι → ℝ} {ξ : ι → E → E} {κ : ℝ} (p : Pot U s) (B : Split P)
    (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1)
    (hξ : ∀ i, BD (ξ i)) (mz : ∀ x, ∑ i, w i • ξ i x = 0) [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
    {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] (hν : ∀ b, ν.real {b} = pp (pr w) b) {β₀ β : ℝ}
    (h₀ : ∀ j, √(∫ x, X2 (P j) s w ξ (2 * Fintype.card J) x ∂volume.tilted fun x => -U x) ≤ β₀)
    (hβ : ∀ j, √(∫ x, W2 (P j) s w ξ (2 * Fintype.card J) x ∂volume.tilted fun x => -U x) ≤ β) :
    ∃ h₁, 0 < h₁ ∧ (∀ h, 0 < h → h ≤ h₁ → One {0} (Pk s (fun b x => nv (av fun i => ξ i x) b) ν
        (Kx κ fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a) γ h) ∧ One {0} (fullG s γ h)) ∧
    ∀ (f : E → ℝ) (a : α → ℝ), Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1) → Loc P s γ f a → ∃ b₀ b : ℝ,
        Order2 {0} (volume.tilted fun x => -U x) (fullG s γ) h₁ f b₀ ∧
        Order2 {0} (volume.tilted fun x => -U x) (Pk s (fun b x => nv (av fun i => ξ i x) b) ν
          (Kx κ fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a) γ) h₁ f b ∧
        |b - b₀| ≤ (∑ j, a j) * β₀ ∧ |b| ≤ (∑ j, a j) * β := by
  obtain ⟨h₁, h10, O, F⟩ := delocal p B γ0 κ0 hN w0 w1 hξ mz hν
  refine ⟨h₁, h10, O, fun f a hf ha => ?_⟩
  obtain ⟨b₀, b, o₀, o, k1, k2⟩ := F f a hf ha
  have k : ∀ {Z : α → ℝ} {c : ℝ}, (∀ j, √(Z j) ≤ c) → ∑ j, a j * √(Z j) ≤ (∑ j, a j) * c := fun {Z c} h => by
    rw [sum_mul]; exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (ha.1 j)
  exact ⟨b₀, b, o₀, o, k1.trans (k h₀), k2.trans (k hβ)⟩

omit [Fintype J] [DecidableEq J] [Fintype ι] in
/-- **The numbers for weakly interacting blocks.** If `r < m`, then every `f` that changes by at most `∑ l j |x_j - y_j|` has numbers `a j` with
`m a j = l j + ∑_{i ≠ j} a i Ω i j` that bound the velocity gradient, and their sum is at most `(∑ l j) / (m - r)`, whatever the number of
blocks. -/
theorem weak_loc (p : Pot U s) (B : Split P) (W : Weak P s m M r Ω) (m0 : 0 < m) (hr : r < m) (γ0 : 0 < γ) (hγ : 2 * (m + M) ≤ γ ^ 2)
    {f : E → ℝ} {l : α → ℝ} (hf : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => f z.1) (l0 : ∀ j, 0 ≤ l j)
    (hl : ∀ x y, |f y - f x| ≤ ∑ j, l j * ‖P j (y - x)‖) :
    ∃ a : α → ℝ, Loc P s γ f a ∧ (∀ j, l j + ∑ i ∈ univ.erase j, a i * Ω i j = m * a j) ∧ ∑ j, a j ≤ (∑ j, l j) / (m - r) := by
  obtain ⟨a, a0, ha, sa⟩ := weights W.nonneg W.row m0 hr l0
  exact ⟨a, loc_weak p B W γ0 hγ l0 a0 (fun j => (ha j).le) hf hl, ha, sa⟩

end RTS.BlkDeloc
