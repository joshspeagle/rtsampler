import RTS.Accuracy.Blocks.BlockPoisson

/-!
# The bias of Algorithm 2 for a function of one block (paper: `cor:blocks`)

The target is a product over the block `K` and its complement, the score is `score K s₁ s₂`, and the errors `ξ i x` of the scores may
couple the blocks and may depend on all of `x`. `P` is the orthogonal projection on the block.
* `BlockSize`: the statement, with a constant `C`.
* `GradC U s γ C`: the only hypothesis on the constant, `E |∇_v φ|² ≤ C² Var f` for the solutions of the Poisson equation. `MomC` is the
  bound for `E φ²` that the averages need in addition. `const_target`: the constant `HypoGrad.Cg` satisfies both. A better constant
  has to be inserted there only.
* `sol_bound`: the two bounds for one solution of the Poisson equation of the block.
* `block_size`: the theorem at every friction, with a constant `C` of the block. Only the components in the block enter.
  `block_size_target` is the case `Hess U₁ ≥ η` with a Poincaré constant `lam`, and `block_size_low` the case `Hess U₁ ≥ m > 0`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.BlkSize

open KineticRefresh StepExpansion StepSplitting SplitStep BiasFormula MinibatchBias BatchVar ExplGrad ExplNoise ExplThird ExplAlgo
  ExplFull ExplBound MinibatchTheorem MinibatchInstances NfxBias AlgoTwo TargetLaw HypoGrad HypoSize AnisoCollapse BlkGeom BlkField
  BlkAlgo
open ChainBounds (Force)
open ChainStep (Pk)
open CutSharp (nv Rb pp BatchP noiseP Kx half_batch batch_ok bd_av bd_Rb BD)
open ExplSize (quadN)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Submodule ℝ E}

section constants
variable [MeasurableSpace E] [BorelSpace E]

/-- **A constant for the velocity gradient** of the target `exp (-U)` with the score `s` at the friction `γ`:
`E |∇_v φ|² ≤ C² Var f` for every solution `φ` of the Poisson equation `gen φ = f - c` with a function `f` of the position. -/
def GradC (U : E → ℝ) (s : E → E) (γ C : ℝ) : Prop :=
  0 < C ∧ ∀ (φ : E × E → ℝ) (f : E → ℝ) (c : ℝ), Test (fun z : E × E => ‖z‖ ^ 2) {0} φ →
    (∀ z, ChainGenerator.gen s γ φ z = f z.1 - c) →
    ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤
      C ^ 2 * ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂volume.tilted fun x => -U x

/-- **A constant for the second moment** of the solutions with mean zero: `E φ² ≤ (1 + γ² C²) C² Var f`. -/
def MomC (U : E → ℝ) (s : E → E) (γ C : ℝ) : Prop :=
  ∀ (φ : E × E → ℝ) (f : E → ℝ) (c : ℝ), Test (fun z : E × E => ‖z‖ ^ 2) {0} φ →
    (∀ z, ChainGenerator.gen s γ φ z = f z.1 - c) → ∫ z, φ z ∂(volume.tilted fun x => -U x).prod (stdGaussian E) = 0 →
    ∫ z, φ z ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤ (1 + γ ^ 2 * C ^ 2) * C ^ 2 *
      ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂volume.tilted fun x => -U x

/-- **The constant of `prop:bias-size`** for a target with `Hess U ≥ η` and the Poincaré constant `lam`. -/
theorem const_target {U : E → ℝ} {s : E → E} {γ η lam : ℝ} (T : Target U s η lam) (γ0 : 0 < γ) :
    GradC U s γ (Cg η lam γ) ∧ MomC U s γ (Cg η lam γ) := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  exact ⟨⟨TavgCor.Cg_pos T.pos γ0, fun φ f c t e => (space_grad T.smooth T.grad hs α0 inw T.hess T.pos T.poinc γ0 t e).1⟩,
    fun φ f c t e => (space_grad T.smooth T.grad hs α0 inw T.hess T.pos T.poinc γ0 t e).2⟩

theorem GradC.root {U : E → ℝ} {s : E → E} {γ C : ℝ} (g : GradC U s γ C) {φ : E × E → ℝ} {f : E → ℝ} {c : ℝ}
    (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) (e : ∀ z, ChainGenerator.gen s γ φ z = f z.1 - c) :
    √(∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) ≤
      C * √(∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂volume.tilted fun x => -U x) := by
  refine (sqrt_le_sqrt (g.2 φ f c t e)).trans_eq ?_
  rw [sqrt_mul (sq_nonneg _), sqrt_sq g.1.le]

end constants

section algorithm
variable [MeasurableSpace E] [BorelSpace E] {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]

variable (K) in
/-- **The bounds for Algorithm 2 and functions of the block** `K`, for a target `π ∝ exp (-U)` with the score `s` whose block has the
target `exp (-U₁)` and the score `s₁`. `P` is the orthogonal projection on the block and `B = 2 N` the size of the batch.
`b₀` is the coefficient of the full-gradient chain and `b` the one of Algorithm 2 for `x ↦ f (P x)`. The bounds contain the standard
deviation of `f`, a constant `C`, the projection of the vectors on the block, and tensors with all three indices in the block. -/
def BlockSize (U : E → ℝ) (s : E → E) (U₁ : K → ℝ) (s₁ : K → K) (w : ι → ℝ) (ξ : ι → E → E) [MeasurableSpace (J → ι)]
    (ν : Measure ((J → ι) × (J → ι))) (κ γ C : ℝ) : Prop :=
  ∃ h₁, 0 < h₁ ∧ (∀ h, 0 < h → h ≤ h₁ → One {0} (Pk s (fun b x => nv (av fun i => ξ i x) b) ν
        (Kx κ fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a) γ h) ∧ One {0} (fullG s γ h)) ∧
    ∀ f : K → ℝ, Test (fun z : K × K => ‖z‖ ^ 2) {0} (fun z : K × K => f z.1) → ∃ b₀ b : ℝ,
      Order2 {0} (volume.tilted fun x => -U x) (fullG s γ) h₁ (fun x => f (K.orthogonalProjectionOnto x)) b₀ ∧
      Order2 {0} (volume.tilted fun x => -U x) (Pk s (fun b x => nv (av fun i => ξ i x) b) ν
        (Kx κ fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a) γ) h₁ (fun x => f (K.orthogonalProjectionOnto x)) b ∧
      |b - b₀| ≤ C * √(∫ y, (f y - ∫ y, f y ∂volume.tilted fun y => -U₁ y) ^ 2 ∂volume.tilted fun y => -U₁ y) *
        √(∫ x, (‖K.orthogonalProjectionOnto (Cv w (fun i => ξ i x) (s x))‖ ^ 2 / (16 * (2 * Fintype.card J : ℝ) ^ 2) +
          2 * T3 w (fun i => K.orthogonalProjectionOnto (ξ i x)) / (9 * (2 * Fintype.card J : ℝ) ^ 4)) ∂volume.tilted fun x => -U x) ∧
      |b| ≤ C * √(∫ y, (f y - ∫ y, f y ∂volume.tilted fun y => -U₁ y) ^ 2 ∂volume.tilted fun y => -U₁ y) *
        √(∫ x, (‖dK s₁ s w ξ (2 * Fintype.card J) x‖ ^ 2 +
          2 * G3 s₁ w (fun i _ => K.orthogonalProjectionOnto (ξ i x)) (2 * Fintype.card J) (K.orthogonalProjectionOnto x))
            ∂volume.tilted fun x => -U x)

/-- **The two bounds for one solution** of the Poisson equation of the block. -/
theorem sol_bound {U₁ : K → ℝ} {s₁ : K → K} {U₂ : Kᗮ → ℝ} {s₂ : Kᗮ → Kᗮ} {w : ι → ℝ} {ξ : ι → E → E} {γ C : ℝ}
    (T₁ : Pot U₁ s₁) (g : GradC U₁ s₁ γ C) (T₂ : Pot U₂ s₂) (γ0 : 0 < γ)
    (hN : 2 ≤ Fintype.card J) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i))
    (mz : ∀ x, ∑ i, w i • ξ i x = 0) [MeasurableSpace (J → ι)]
    {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] (hν : ∀ b, ν.real {b} = pp (pr w) b)
    {Sh : (J → ι) × (J → ι) → E → E →L[ℝ] E}
    (eS : Sh = fun (b : (J → ι) × (J → ι)) x => (1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2))
    {Kh : ℝ → (J → ι) × (J → ι) → E → E →L[ℝ] E} {M' : ℕ → ℝ} {h₀ R : ℝ}
    (B : BatchP ({0} : Set E) (fun b x => nv (av fun i => ξ i x) b) Sh ν Kh M' h₀ R) {f : K → ℝ} {φ : K × K → ℝ}
    (t : Test (fun z : K × K => ‖z‖ ^ 2) {0} φ) {c : ℝ} (e : ∀ z, ChainGenerator.gen s₁ γ φ z = f z.1 - c) :
    |∫ z, noiseTerm (score K s₁ s₂) (fun b x => nv (av fun i => ξ i x) b) Sh ν (fun z => φ (PP K z)) z
        ∂(volume.tilted fun x : E => -join K U₁ U₂ x).prod (stdGaussian E)| ≤
      C * √(∫ y, (f y - ∫ y, f y ∂volume.tilted fun y => -U₁ y) ^ 2 ∂volume.tilted fun y => -U₁ y) *
        √(∫ x, (‖K.orthogonalProjectionOnto (Cv w (fun i => ξ i x) (score K s₁ s₂ x))‖ ^ 2 / (16 * (2 * Fintype.card J : ℝ) ^ 2) +
          2 * T3 w (fun i => K.orthogonalProjectionOnto (ξ i x)) / (9 * (2 * Fintype.card J : ℝ) ^ 4))
            ∂volume.tilted fun x : E => -join K U₁ U₂ x) ∧
    |∫ z, T0 (score K s₁ s₂) γ (fun z => φ (PP K z)) z ∂(volume.tilted fun x : E => -join K U₁ U₂ x).prod (stdGaussian E) +
        ∫ z, noiseTerm (score K s₁ s₂) (fun b x => nv (av fun i => ξ i x) b) Sh ν (fun z => φ (PP K z)) z
          ∂(volume.tilted fun x : E => -join K U₁ U₂ x).prod (stdGaussian E)| ≤
      C * √(∫ y, (f y - ∫ y, f y ∂volume.tilted fun y => -U₁ y) ^ 2 ∂volume.tilted fun y => -U₁ y) *
        √(∫ x, (‖dK s₁ (score K s₁ s₂) w ξ (2 * Fintype.card J) x‖ ^ 2 +
          2 * G3 s₁ w (fun i _ => K.orthogonalProjectionOnto (ξ i x)) (2 * Fintype.card J) (K.orthogonalProjectionOnto x))
            ∂volume.tilted fun x : E => -join K U₁ U₂ x) := by
  subst eS
  have p := T₁.join T₂
  obtain ⟨S, hs⟩ := p.force
  obtain ⟨S₁, hs₁⟩ := T₁.force
  obtain ⟨α, ζ, α0, inw⟩ := p.inward
  have sm := hs.smooth
  have h1 := hs₁.smooth
  have scs := HypoBoch.scs_space hs
  have hp : ∀ x, K.orthogonalProjectionOnto (score K s₁ s₂ x) = s₁ (K.orthogonalProjectionOnto x) := fun x => score_proj s₁ s₂ x
  have sym := hess_sym p.smooth p.grad sm
  have P := GrowTheorem.prd_space one_pos p.smooth p.grad hs α0 inw
  have law := law_join T₁ T₂
  obtain ⟨c', G⟩ := good_space γ0 p.smooth p.grad hs α0 inw
  obtain ⟨sX, sW, q1, q2⟩ := coef_in G B (p.smooth.add contDiff_const) (fun x w => by rw [fderiv_add_const, p.grad]) sm (test_lift t)
  rw [tilt_const] at q1 q2
  have sg : SC (fun z : K × K => ‖z‖ ^ 2) (gv φ) := SC_gv quadN.nonneg t.1
  have root := g.root t e
  have B0 : (0 : ℝ) < 2 * Fintype.card J := by
    have : (0 : ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
    positivity
  have sD0 := SC_dd (w := w) scs sm hξ (2 * Fintype.card J)
  constructor
  · rw [q1]
    simp only [gv_lift t.1.1]
    refine (field_bound P law sg sX (d := fun x => (4 * (2 * Fintype.card J : ℝ))⁻¹ • Cv w (fun i => ξ i x) (score K s₁ s₂ x))
      (G := fun x k => -(3 * (2 * Fintype.card J : ℝ) ^ 2)⁻¹ • Tk w (fun i => ξ i x) (stdOrthonormalBasis ℝ K k : E))
      ((SC_Cv scs hξ).smul _) (fun k Y hY => (op_Tk hξ _ Y hY).smul _) (fun x k a c => ?_)
      (fun x v k => X_in w1 mz hN hν x v _)).trans ?_
    · rw [_root_.smul_apply, _root_.smul_apply, inner_smul_left, inner_smul_right, Tk_sym]; rfl
    · refine (mul_le_mul_of_nonneg_right root (sqrt_nonneg _)).trans_eq ?_
      congr 2
      refine integral_congr_ae (.of_forall fun x => ?_)
      beta_reduce
      rw [sum_X, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      generalize (2 * Fintype.card J : ℝ) = b at B0
      generalize ‖K.orthogonalProjectionOnto (Cv w (fun i => ξ i x) (score K s₁ s₂ x))‖ ^ 2 = u
      generalize T3 w (fun i => K.orthogonalProjectionOnto (ξ i x)) = v
      have := B0.ne'
      field_simp
      ring
  · rw [q2]
    simp only [gv_lift t.1.1]
    refine (field_bound P law sg sW (d := fun x => dd (score K s₁ s₂) w ξ (2 * Fintype.card J) x)
      (G := fun x k => (-(1 / 24) : ℝ) • fderiv ℝ (fderiv ℝ (score K s₁ s₂)) x (stdOrthonormalBasis ℝ K k : E) +
        -(3 * (2 * Fintype.card J : ℝ) ^ 2)⁻¹ • Tk w (fun i => ξ i x) (stdOrthonormalBasis ℝ K k : E))
      sD0 (fun k Y hY => ((op_second scs sm _ Y hY).smul _).add ((op_Tk hξ _ Y hY).smul _)) (fun x k a c => ?_)
      (fun x v k => W_in sm sym w1 mz hN hν x v _)).trans ?_
    · simp only [_root_.add_apply, _root_.smul_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Tk_sym,
        third_sym sm sym, conj_trivial]
    · refine (mul_le_mul_of_nonneg_right root (sqrt_nonneg _)).trans_eq ?_
      congr 2
      refine integral_congr_ae (.of_forall fun x => ?_)
      beta_reduce
      rw [sum_W sm h1 hp, P_dd sm h1 hp]

/-- **The bias of Algorithm 2 for a function of one block of a product target**, at every friction `γ > 0`. The constant `C` is a constant
of the block for the velocity gradient. Both factors have to satisfy `Pot`. The errors of the scores may couple the blocks. -/
theorem block_size {U₁ : K → ℝ} {s₁ : K → K} {U₂ : Kᗮ → ℝ} {s₂ : Kᗮ → Kᗮ} {w : ι → ℝ} {ξ : ι → E → E} {γ κ C : ℝ}
    (T₁ : Pot U₁ s₁) (g : GradC U₁ s₁ γ C) (T₂ : Pot U₂ s₂) (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i)
    (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i)) (mz : ∀ x, ∑ i, w i • ξ i x = 0) [MeasurableSpace (J → ι)]
    [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
    (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    BlockSize K (join K U₁ U₂) (score K s₁ s₂) U₁ s₁ w ξ ν κ γ C := by
  have p := T₁.join T₂
  obtain ⟨M', h₀, R, B⟩ := batch_ok (Γ := ({0} : Set E)) (S := fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a)
      (v := fun a x => av (fun i => ξ i x) a)
    (fun x => half_batch (h := 1) w0 w1 (mz x) hN) κ0 (fun a => bd_av hξ a) (fun a => bd_Rb hξ a)
    (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero])
        (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) hν
  obtain ⟨S, hs⟩ := p.force
  obtain ⟨α, ζ, α0, inw⟩ := p.inward
  obtain ⟨h₁, h10, O, F⟩ := NfxBias.space γ0 p.smooth p.grad hs α0 inw B
  refine ⟨h₁, h10, O, fun f hf => ?_⟩
  obtain ⟨φ, t, e, -, t', e'⟩ := lift_sol T₁ T₂ γ0 hf
  obtain ⟨-, b₀, o₀, A⟩ := F (fun x => f (K.orthogonalProjectionOnto x)) (test_lift hf)
  obtain ⟨q, o, -⟩ := A _ t' e'
  obtain ⟨k1, k2⟩ := sol_bound T₁ g T₂ γ0 hN w1 hξ mz hν rfl B t e
  refine ⟨b₀, _, o₀, o, ?_, ?_⟩
  · rw [sub_sub_cancel_left, abs_neg]; exact k1
  · rw [q, ← neg_add', abs_neg]; exact k2

/-- **The same with the constant of `prop:bias-size` for the block**: `Hess U₁ ≥ η`, and `lam` is the Poincaré constant of the block. -/
theorem block_size_target {U₁ : K → ℝ} {s₁ : K → K} {U₂ : Kᗮ → ℝ} {s₂ : Kᗮ → Kᗮ} {w : ι → ℝ} {ξ : ι → E → E} {γ κ η lam : ℝ}
    (T₁ : Target U₁ s₁ η lam) (T₂ : Pot U₂ s₂) (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i)
    (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i)) (mz : ∀ x, ∑ i, w i • ξ i x = 0) [MeasurableSpace (J → ι)]
    [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
    (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    BlockSize K (join K U₁ U₂) (score K s₁ s₂) U₁ s₁ w ξ ν κ γ (Cg η lam γ) :=
  block_size (Pot.of T₁) (const_target T₁ γ0).1 T₂ γ0 κ0 hN w0 w1 hξ mz hν

/-- **The same for a block with `Hess U₁ ≥ m > 0`**, with the constant `max (√2 / γ) (1 / √m)`. -/
theorem block_size_low {U₁ : K → ℝ} {s₁ : K → K} {S : ℕ → ℝ} {U₂ : Kᗮ → ℝ} {s₂ : Kᗮ → Kᗮ} {w : ι → ℝ} {ξ : ι → E → E} {γ κ m : ℝ}
    (hU : ContDiff ℝ ∞ U₁) (gr : ∀ x w, fderiv ℝ U₁ x w = -⟪s₁ x, w⟫) (hs : Force s₁ S) (m0 : 0 < m)
    (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s₁ x w, w⟫) (T₂ : Pot U₂ s₂) (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J)
    (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i)) (mz : ∀ x, ∑ i, w i • ξ i x = 0) [MeasurableSpace (J → ι)]
    [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
    (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    BlockSize K (join K U₁ U₂) (score K s₁ s₂) U₁ s₁ w ξ ν κ γ (max (√2 / γ) (1 / √m)) := by
  rw [← Cg_low m0 γ0]; exact block_size_target (target_low hU gr hs m0 lo) T₂ γ0 κ0 hN w0 w1 hξ mz hν

end algorithm

end RTS.BlkSize
