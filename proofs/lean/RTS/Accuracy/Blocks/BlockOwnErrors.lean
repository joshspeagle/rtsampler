import RTS.Accuracy.Blocks.BlockExample

/-!
# Errors in the block that are uncorrelated with the others (paper: `cor:blocks`)

The bounds of `BlkSize` contain the rest of the model only through `P Σ₁ s`. If the error of the score in the block is a function of the
block, and if it is uncorrelated with the error outside the block, then this vector and all other terms belong to the block.
* `Own`: these two conditions on the errors.
* `OwnSize`, `own_size`: the bias of Algorithm 2 on the whole space for a function of the block has the bounds of `HypoSize.Size` for the
  algorithm on the block alone. No quantity on the right sides contains the other parameters or their number.
* `pairs`, `pairs_size`: each draw consists of one datum for the block and, independently of it, one datum for the other parameters.
  `logistic_pairs` is the case of logistic regression in both groups.
* `joint_cov`: if the data of both groups are drawn together, as in `BlkEx.groups`, then `P Σ₁ s` contains in addition the sum
  `⟨R₂, s₂⟩` over all other parameters.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.BlkOwn

open StepExpansion MinibatchBias BatchVar ExplAlgo ExplFull ExplBound NfxBias AlgoTwo AnisoCollapse BlkGeom BlkField BlkAlgo BlkSize
open ChainStep (Pk)
open CutSharp (nv Rb pp Kx BD law_batch)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Submodule ℝ E}

section own
variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E → E} {ζ : ι → K → K}

/-- **Errors of the block**: the component of the error `ξ i` in the block is a function `ζ i` of the block, and it is uncorrelated with
the component outside the block. -/
structure Own (w : ι → ℝ) (ξ : ι → E → E) (ζ : ι → K → K) : Prop where
  own : ∀ i x, K.orthogonalProjectionOnto (ξ i x) = ζ i (K.orthogonalProjectionOnto x)
  free : ∀ (x : E) (u : Kᗮ), ∑ i, (w i * ⟪ξ i x, (u : E)⟫) • K.orthogonalProjectionOnto (ξ i x) = 0

/-- The covariance of the errors, applied to the score, belongs to the block. -/
theorem Own.cov (o : Own w ξ ζ) (s₁ : K → K) (s₂ : Kᗮ → Kᗮ) (x : E) :
    K.orthogonalProjectionOnto (Cv w (fun i => ξ i x) (score K s₁ s₂ x)) =
      Cv w (fun i => ζ i (K.orthogonalProjectionOnto x)) (s₁ (K.orthogonalProjectionOnto x)) := by
  rw [Cv_apply, _root_.map_sum, Cv_apply, ← add_zero (∑ i, w i • (⟪ζ i _, _⟫ • ζ i _)), ← o.free x (s₂ (Kᗮ.orthogonalProjectionOnto x)),
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, score, inner_add_right, ← o.own, K.inner_orthogonalProjectionOnto_eq_of_mem_right]
  module

theorem Own.field [MeasurableSpace E] [BorelSpace E] (o : Own w ξ ζ) (s₁ : K → K) (s₂ : Kᗮ → Kᗮ) (B : ℝ) (x : E) :
    dK s₁ (score K s₁ s₂) w ξ B x = dd s₁ w ζ B (K.orthogonalProjectionOnto x) := by
  rw [dK, o.cov, dd]

theorem Own.cont (o : Own w ξ ζ) (hξ : ∀ i, BD (ξ i)) (i : ι) : Continuous (ζ i) := by
  have e : ζ i = fun y : K => K.orthogonalProjectionOnto (ξ i (y : E)) := funext fun y => by
    rw [o.own, K.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [e]
  exact K.orthogonalProjectionOnto.continuous.comp ((hξ i).1.continuous.comp continuous_subtype_val)

end own

section algorithm
variable [MeasurableSpace E] [BorelSpace E] {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]

variable (K) in
/-- **The bounds of the block alone** for Algorithm 2 on the whole space with the target `π ∝ exp (-U)`, the score `s` and the errors `ξ`,
and for functions `f` of the block. The right sides are those of `HypoSize.Size` for the target `exp (-U₁)` on the block, the score `s₁`
and the errors `ζ`. They contain no quantity that belongs to the other parameters. -/
def OwnSize {ι' : Type*} [Fintype ι'] (U : E → ℝ) (s : E → E) (U₁ : K → ℝ) (s₁ : K → K) (ξ : ι → E → E) (w : ι' → ℝ) (ζ : ι' → K → K)
    [MeasurableSpace (J → ι)] (ν : Measure ((J → ι) × (J → ι))) (κ γ C : ℝ) : Prop :=
  ∃ h₁, 0 < h₁ ∧ (∀ h, 0 < h → h ≤ h₁ → One {0} (Pk s (fun b x => nv (av fun i => ξ i x) b) ν
        (Kx κ fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a) γ h) ∧ One {0} (fullG s γ h)) ∧
    ∀ f : K → ℝ, Test (fun z : K × K => ‖z‖ ^ 2) {0} (fun z : K × K => f z.1) → ∃ b₀ b : ℝ,
      Order2 {0} (volume.tilted fun x => -U x) (fullG s γ) h₁ (fun x => f (K.orthogonalProjectionOnto x)) b₀ ∧
      Order2 {0} (volume.tilted fun x => -U x) (Pk s (fun b x => nv (av fun i => ξ i x) b) ν
        (Kx κ fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a) γ) h₁ (fun x => f (K.orthogonalProjectionOnto x)) b ∧
      |b - b₀| ≤ C * √(∫ y, (f y - ∫ y, f y ∂volume.tilted fun y => -U₁ y) ^ 2 ∂volume.tilted fun y => -U₁ y) *
        √(∫ y, (‖Cv w (fun i => ζ i y) (s₁ y)‖ ^ 2 / (16 * (2 * Fintype.card J : ℝ) ^ 2) +
          2 * T3 w (fun i => ζ i y) / (9 * (2 * Fintype.card J : ℝ) ^ 4)) ∂volume.tilted fun y => -U₁ y) ∧
      |b| ≤ C * √(∫ y, (f y - ∫ y, f y ∂volume.tilted fun y => -U₁ y) ^ 2 ∂volume.tilted fun y => -U₁ y) *
        √(∫ y, (‖dd s₁ w ζ (2 * Fintype.card J) y‖ ^ 2 + 2 * G3 s₁ w ζ (2 * Fintype.card J) y) ∂volume.tilted fun y => -U₁ y)

/-- **The bias for a function of the block is bounded by quantities of the block**, if the errors in the block are functions of the block
and uncorrelated with the errors outside. The other parameters and their number do not enter. -/
theorem own_size {U₁ : K → ℝ} {s₁ : K → K} {U₂ : Kᗮ → ℝ} {s₂ : Kᗮ → Kᗮ} {w : ι → ℝ} {ξ : ι → E → E} {ζ : ι → K → K} {γ κ C : ℝ}
    (T₁ : Pot U₁ s₁) (g : GradC U₁ s₁ γ C) (T₂ : Pot U₂ s₂) (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i)
    (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i)) (mz : ∀ x, ∑ i, w i • ξ i x = 0) (o : Own w ξ ζ) [MeasurableSpace (J → ι)]
    [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
    (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    OwnSize K (join K U₁ U₂) (score K s₁ s₂) U₁ s₁ ξ w ζ ν κ γ C := by
  obtain ⟨h₁, h10, O, F⟩ := block_size T₁ g T₂ γ0 κ0 hN w0 w1 hξ mz hν
  obtain ⟨S, hs⟩ := T₁.force
  have h1 := hs.smooth
  have cζ := o.cont hξ
  have c1 : Continuous s₁ := h1.continuous
  have c2 : Continuous (fderiv ℝ s₁) := (h1.fderiv_right (m := ∞) (by simp)).continuous
  have c3 : Continuous (fderiv ℝ (fderiv ℝ s₁)) :=
    ((h1.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous
  refine ⟨h₁, h10, O, fun f hf => ?_⟩
  obtain ⟨b₀, b, o₀, o₁, k1, k2⟩ := F f hf
  refine ⟨b₀, b, o₀, o₁, ?_, ?_⟩
  · have m := mean_join T₁ T₂ (f := fun y => ‖Cv w (fun i => ζ i y) (s₁ y)‖ ^ 2 / (16 * (2 * Fintype.card J : ℝ) ^ 2) +
      2 * T3 w (fun i => ζ i y) / (9 * (2 * Fintype.card J : ℝ) ^ 4)) (by simp only [Cv_apply, T3]; fun_prop)
    rw [← m]
    simpa only [o.cov, o.own] using k1
  · have m := mean_join T₁ T₂ (f := fun y => ‖dd s₁ w ζ (2 * Fintype.card J) y‖ ^ 2 + 2 * G3 s₁ w ζ (2 * Fintype.card J) y)
      (by simp only [dd, lapS, Cv_apply, G3]; fun_prop)
    rw [← m]
    simpa only [o.field, o.own, G3] using k2

end algorithm

/-! ### Pairs of data -/

section pairs
variable {ι₁ ι₂ : Type*}

/-- **Pairs of data**: a draw consists of one datum for the block and one datum for the other parameters. -/
noncomputable def pairs (ζ₁ : ι₁ → K → K) (ζ₂ : ι₂ → Kᗮ → Kᗮ) (p : ι₁ × ι₂) (x : E) : E :=
  (ζ₁ p.1 (K.orthogonalProjectionOnto x) : E) + (ζ₂ p.2 (Kᗮ.orthogonalProjectionOnto x) : E)

variable [Fintype ι₁] [Fintype ι₂] {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ} {ζ₁ : ι₁ → K → K} {ζ₂ : ι₂ → Kᗮ → Kᗮ}

/-- A mean over pairs of a function of the first datum. -/
theorem sum_pairs {G : Type*} [AddCommGroup G] [Module ℝ G] (h : ∑ j, w₂ j = 1) (g : ι₁ → G) :
    ∑ p : ι₁ × ι₂, (w₁ p.1 * w₂ p.2) • g p.1 = ∑ i, w₁ i • g i := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only
  rw [← sum_smul, ← mul_sum, h, mul_one]

/-- The two errors of a pair are uncorrelated if the two data are independent. -/
theorem own_pairs (m2 : ∀ x, ∑ j, w₂ j • ζ₂ j x = 0) :
    Own (fun p : ι₁ × ι₂ => w₁ p.1 * w₂ p.2) (pairs ζ₁ ζ₂) fun p => ζ₁ p.1 := by
  have p1 : ∀ (p : ι₁ × ι₂) (x : E), K.orthogonalProjectionOnto (pairs ζ₁ ζ₂ p x) = ζ₁ p.1 (K.orthogonalProjectionOnto x) := fun p x =>
    score_proj (ζ₁ p.1) (ζ₂ p.2) x |> fun h => by rw [← h]; rfl
  refine ⟨p1, fun x u => ?_⟩
  have c : ∀ p : ι₁ × ι₂, ⟪pairs ζ₁ ζ₂ p x, (u : E)⟫ = ⟪ζ₂ p.2 (Kᗮ.orthogonalProjectionOnto x), u⟫ := fun p => by
    rw [pairs, inner_add_left, Submodule.inner_right_of_mem_orthogonal (ζ₁ p.1 _).2 u.2, zero_add]; rfl
  simp only [p1, c]
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun i _ => ?_
  have z : ∑ j, w₂ j * ⟪ζ₂ j (Kᗮ.orthogonalProjectionOnto x), u⟫ = 0 := by
    have := congrArg (fun y => ⟪y, u⟫) (m2 (Kᗮ.orthogonalProjectionOnto x))
    simpa only [sum_inner, inner_smul_left, conj_trivial, inner_zero_left] using this
  simp only [mul_assoc]
  rw [← sum_smul, ← mul_sum, z, mul_zero, zero_smul]

variable [MeasurableSpace E] [BorelSpace E] {J : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace (J → ι₁ × ι₂)]
  [MeasurableSingletonClass ((J → ι₁ × ι₂) × (J → ι₁ × ι₂))]

/-- **Pairs of independent data**: the bias of Algorithm 2 for a function of the block has the bounds of the algorithm that samples the
block alone with its own data. -/
theorem pairs_size {U₁ : K → ℝ} {s₁ : K → K} {U₂ : Kᗮ → ℝ} {s₂ : Kᗮ → Kᗮ} {γ κ C : ℝ} (T₁ : Pot U₁ s₁) (g : GradC U₁ s₁ γ C)
    (T₂ : Pot U₂ s₂) (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w₁ i) (w1 : ∑ i, w₁ i = 1)
    (v0 : ∀ j, 0 ≤ w₂ j) (v1 : ∑ j, w₂ j = 1) (h1 : ∀ i, BD (ζ₁ i)) (h2 : ∀ j, BD (ζ₂ j)) (m1 : ∀ y, ∑ i, w₁ i • ζ₁ i y = 0)
    (m2 : ∀ y, ∑ j, w₂ j • ζ₂ j y = 0) :
    ∃ (ν : Measure ((J → ι₁ × ι₂) × (J → ι₁ × ι₂))) (_ : IsProbabilityMeasure ν),
      (∀ b, ν.real {b} = pp (pr fun p : ι₁ × ι₂ => w₁ p.1 * w₂ p.2) b) ∧
      OwnSize (J := J) K (join K U₁ U₂) (score K s₁ s₂) U₁ s₁ (pairs ζ₁ ζ₂) w₁ ζ₁ ν κ γ C := by
  have W0 : ∀ p : ι₁ × ι₂, 0 ≤ w₁ p.1 * w₂ p.2 := fun p => mul_nonneg (w0 _) (v0 _)
  have W1 : ∑ p : ι₁ × ι₂, w₁ p.1 * w₂ p.2 = 1 := by
    have := sum_pairs (w₁ := w₁) v1 fun _ : ι₁ => (1 : ℝ)
    simpa only [smul_eq_mul, mul_one, w1] using this
  have b1 : ∀ p : ι₁ × ι₂, BD (pairs ζ₁ ζ₂ p) := fun p => by
    have a := BlkEx.bd_two (r₁ := fun _ : Unit => ζ₁ p.1) (r₂ := fun _ : Unit => ζ₂ p.2) (fun _ => h1 _) fun _ => h2 _
    exact (a (.inl ())).add (a (.inr ()))
  have mz : ∀ x, ∑ p : ι₁ × ι₂, (w₁ p.1 * w₂ p.2) • pairs ζ₁ ζ₂ p x = 0 := fun x => by
    have a : ∑ p : ι₁ × ι₂, (w₁ p.1 * w₂ p.2) • (ζ₁ p.1 (K.orthogonalProjectionOnto x) : E) = 0 := by
      rw [sum_pairs v1 fun i => (ζ₁ i (K.orthogonalProjectionOnto x) : E)]
      simpa using congrArg (Subtype.val : K → E) (m1 (K.orthogonalProjectionOnto x))
    have b : ∑ p : ι₁ × ι₂, (w₁ p.1 * w₂ p.2) • (ζ₂ p.2 (Kᗮ.orthogonalProjectionOnto x) : E) = 0 := by
      rw [← (Equiv.prodComm ι₂ ι₁).sum_comp]
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, mul_comm (w₁ _)]
      rw [sum_pairs w1 fun j => (ζ₂ j (Kᗮ.orthogonalProjectionOnto x) : E)]
      simpa using congrArg (Subtype.val : Kᗮ → E) (m2 (Kᗮ.orthogonalProjectionOnto x))
    simp only [pairs, smul_add, sum_add_distrib]
    rw [a, b, add_zero]
  have pp0 : ∀ b : (J → ι₁ × ι₂) × (J → ι₁ × ι₂), 0 ≤ pp (pr fun p : ι₁ × ι₂ => w₁ p.1 * w₂ p.2) b := fun b =>
    mul_nonneg (prod_nonneg fun j _ => W0 (b.1 j)) (prod_nonneg fun j _ => W0 (b.2 j))
  have pr1 : ∑ β : J → ι₁ × ι₂, pr (fun p : ι₁ × ι₂ => w₁ p.1 * w₂ p.2) β = 1 := pr_sum W1
  have pp1 : ∑ b : (J → ι₁ × ι₂) × (J → ι₁ × ι₂), pp (pr fun p : ι₁ × ι₂ => w₁ p.1 * w₂ p.2) b = 1 := by
    simp only [pp, Fintype.sum_prod_type (γ := ℝ), ← mul_sum, pr1, mul_one]
  obtain ⟨ν, hν, h⟩ := law_batch pp0 pp1
  refine ⟨ν, hν, h, ?_⟩
  have r := own_size T₁ g T₂ γ0 κ0 hN W0 W1 b1 mz (own_pairs m2) h
  have q1 : ∀ y e : K, Cv (fun p : ι₁ × ι₂ => w₁ p.1 * w₂ p.2) (fun p => ζ₁ p.1 y) e = Cv w₁ (fun i => ζ₁ i y) e := fun y e => by
    rw [Cv_apply, Cv_apply, sum_pairs v1 fun i => ⟪ζ₁ i y, e⟫ • ζ₁ i y]
  have q2 : ∀ g : ι₁ → ℝ, ∑ p : ι₁ × ι₂, w₁ p.1 * w₂ p.2 * g p.1 = ∑ i, w₁ i * g i := fun g => sum_pairs v1 g
  have q3 : ∀ y, T3 (fun p : ι₁ × ι₂ => w₁ p.1 * w₂ p.2) (fun p => ζ₁ p.1 y) = T3 w₁ fun i => ζ₁ i y := fun y => by
    unfold T3
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by
      rw [q2 fun i => ⟪ζ₁ i y, stdOrthonormalBasis ℝ K a⟫ * ⟪ζ₁ i y, stdOrthonormalBasis ℝ K b⟫ * ⟪ζ₁ i y, stdOrthonormalBasis ℝ K c⟫]
  have q4 : ∀ (B : ℝ) y, G3 s₁ (fun p : ι₁ × ι₂ => w₁ p.1 * w₂ p.2) (fun p => ζ₁ p.1) B y = G3 s₁ w₁ ζ₁ B y := fun B y => by
    unfold G3
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by
      rw [q2 fun i => ⟪ζ₁ i y, stdOrthonormalBasis ℝ K a⟫ * ⟪ζ₁ i y, stdOrthonormalBasis ℝ K b⟫ * ⟪ζ₁ i y, stdOrthonormalBasis ℝ K c⟫]
  have q5 : ∀ (B : ℝ) y, dd s₁ (fun p : ι₁ × ι₂ => w₁ p.1 * w₂ p.2) (fun p => ζ₁ p.1) B y = dd s₁ w₁ ζ₁ B y := fun B y => by
    rw [dd, dd, q1]
  unfold OwnSize at r ⊢
  simpa only [q1, q3, q4, q5] using r

omit [Fintype ι₂] [MeasurableSpace E] [BorelSpace E] in
/-- The errors of uniform draws from finitely many data with bounded scores. -/
theorem uniform_err {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nonempty ι₁] {r : ι₁ → F → F}
    (hr : ∀ i, BD (r i)) :
    ∑ _ : ι₁, (Fintype.card ι₁ : ℝ)⁻¹ = 1 ∧ (∀ i, BD (LogisticBias.err r i)) ∧
      ∀ x, ∑ i, (Fintype.card ι₁ : ℝ)⁻¹ • LogisticBias.err r i x = 0 := by
  have N0 : (Fintype.card ι₁ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have bP : BD fun x => ∑ i, r i x := BD.sum fun i _ => hr i
  refine ⟨by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ N0], fun i => ((hr i).smul _).sub bP, fun x => ?_⟩
  simp only [LogisticBias.err, ← smul_sum, smul_sub, sum_sub_distrib, sum_const, card_univ]
  rw [smul_smul, inv_mul_cancel₀ N0, one_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ N0, one_smul, sub_self]

/-- **Logistic regression in both groups with pairs of data.** The bias of Algorithm 2 for a function of the first group has the bounds of
the logistic regression of this group alone, whatever the data and the number of the parameters of the second group. -/
theorem logistic_pairs [Nonempty ι₁] [Nonempty ι₂] (a₁ : ι₁ → K) (y₁ : ι₁ → ℝ) (a₂ : ι₂ → Kᗮ) (y₂ : ι₂ → ℝ) {lam γ κ : ℝ}
    (l0 : 0 < lam) (γ0 : 0 < γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) :
    ∃ (ν : Measure ((J → ι₁ × ι₂) × (J → ι₁ × ι₂))) (_ : IsProbabilityMeasure ν),
      OwnSize (J := J) K (join K (fun x => ∑ i, log (1 + exp (-(y₁ i * ⟪a₁ i, x⟫))) + lam / 2 * ‖x‖ ^ 2)
          fun x => ∑ j, log (1 + exp (-(y₂ j * ⟪a₂ j, x⟫))) + lam / 2 * ‖x‖ ^ 2)
        (score K (LogisticBias.full (fun i => LogisticBias.score (a₁ i) (y₁ i)) lam)
          (LogisticBias.full (fun j => LogisticBias.score (a₂ j) (y₂ j)) lam))
        (fun x => ∑ i, log (1 + exp (-(y₁ i * ⟪a₁ i, x⟫))) + lam / 2 * ‖x‖ ^ 2)
        (LogisticBias.full (fun i => LogisticBias.score (a₁ i) (y₁ i)) lam)
        (pairs (LogisticBias.err fun i => LogisticBias.score (a₁ i) (y₁ i)) (LogisticBias.err fun j => LogisticBias.score (a₂ j) (y₂ j)))
        (fun _ => (Fintype.card ι₁ : ℝ)⁻¹) (LogisticBias.err fun i => LogisticBias.score (a₁ i) (y₁ i)) ν κ γ
        (max (√2 / γ) (1 / √lam)) := by
  have T := HypoSize.concave_target (l := fun i => LogisticBias.loss (a₁ i) (y₁ i)) (fun i => LogisticBias.loss_smooth _ _)
    (fun i => LogisticBias.score_bd _ _) (fun i => LogisticBias.loss_grad _ _) (fun i x w => TavgCor.logistic_concave _ _ x w) l0
  have P := BlkEx.pot_bounded (l := fun j => LogisticBias.loss (a₂ j) (y₂ j)) (fun j => LogisticBias.loss_smooth _ _)
    (fun j => LogisticBias.score_bd _ _) (fun j => LogisticBias.loss_grad _ _) l0
  obtain ⟨u1, u2, u3⟩ := uniform_err (r := fun i => LogisticBias.score (a₁ i) (y₁ i)) fun i => LogisticBias.score_bd _ _
  obtain ⟨v1, v2, v3⟩ := uniform_err (r := fun j => LogisticBias.score (a₂ j) (y₂ j)) fun j => LogisticBias.score_bd _ _
  obtain ⟨ν, hν, -, h⟩ := pairs_size (J := J) (Pot.of T) (const_target T γ0).1 P γ0 κ0 hN (fun _ => by positivity) u1
    (fun _ => by positivity) v1 u2 v2 u3 v3
  rw [HypoGrad.Cg_low l0 γ0] at h
  exact ⟨ν, hν, h⟩

end pairs

/-! ### Draws from all data -/

/-- **Draws from all data of both groups with equal probabilities**: the vector `P Σ₁ s` for the errors of `BlkEx.groups`. With the sums
`R₁` and `R₂` of the scores of the two groups it is the vector of the first group, `n ∑ ⟨r₁ i, s₁⟩ r₁ i - ⟨R₁, s₁⟩ R₁`, minus `⟨R₂, s₂⟩ R₁`. -/
theorem joint_cov {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Nonempty (ι₁ ⊕ ι₂)] (r₁ : ι₁ → K → K) (r₂ : ι₂ → Kᗮ → Kᗮ) (s₁ : K → K)
    (s₂ : Kᗮ → Kᗮ) (x : E) :
    K.orthogonalProjectionOnto (Cv (fun _ : ι₁ ⊕ ι₂ => (Fintype.card (ι₁ ⊕ ι₂) : ℝ)⁻¹) (fun i => LogisticBias.err (BlkEx.two r₁ r₂) i x)
        (score K s₁ s₂ x)) =
      (Fintype.card (ι₁ ⊕ ι₂) : ℝ) • ∑ i, ⟪r₁ i (K.orthogonalProjectionOnto x), s₁ (K.orthogonalProjectionOnto x)⟫ •
          r₁ i (K.orthogonalProjectionOnto x) -
        (⟪∑ i, r₁ i (K.orthogonalProjectionOnto x), s₁ (K.orthogonalProjectionOnto x)⟫ +
          ⟪∑ j, r₂ j (Kᗮ.orthogonalProjectionOnto x), s₂ (Kᗮ.orthogonalProjectionOnto x)⟫) • ∑ i, r₁ i (K.orthogonalProjectionOnto x) := by
  have N0 : (Fintype.card (ι₁ ⊕ ι₂) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨n, hn⟩ : ∃ n, n = (Fintype.card (ι₁ ⊕ ι₂) : ℝ) := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ N0
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ i, BlkEx.two r₁ r₂ i x := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = score K s₁ s₂ x := ⟨_, rfl⟩
  have c : (∑ _ : ι₁ ⊕ ι₂, (1 : ℝ)) = n := by simp [hn]
  -- the covariance of uniform draws
  have e : Cv (fun _ : ι₁ ⊕ ι₂ => n⁻¹) (fun i => LogisticBias.err (BlkEx.two r₁ r₂) i x) u =
      n • ∑ i, ⟪BlkEx.two r₁ r₂ i x, u⟫ • BlkEx.two r₁ r₂ i x - ⟪R, u⟫ • R := by
    have q : ∀ i, n⁻¹ • (⟪LogisticBias.err (BlkEx.two r₁ r₂) i x, u⟫ • LogisticBias.err (BlkEx.two r₁ r₂) i x) =
        n • (⟪BlkEx.two r₁ r₂ i x, u⟫ • BlkEx.two r₁ r₂ i x) - ⟪BlkEx.two r₁ r₂ i x, u⟫ • R - ⟪R, u⟫ • BlkEx.two r₁ r₂ i x +
          (1 : ℝ) • ((n⁻¹ * ⟪R, u⟫) • R) := fun i => by
      have : LogisticBias.err (BlkEx.two r₁ r₂) i x = n • BlkEx.two r₁ r₂ i x - R := by rw [LogisticBias.err, hn, hR]
      rw [this, inner_sub_left, inner_smul_left, conj_trivial]
      match_scalars <;> field_simp
      ring
    rw [Cv_apply, sum_congr rfl fun i _ => q i, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← smul_sum, ← sum_smul, ← smul_sum,
      ← sum_smul, c, ← hR, ← sum_inner, ← hR, smul_smul, ← mul_assoc, mul_inv_cancel₀ n0, one_mul]
    abel
  have p1 : ∀ i, K.orthogonalProjectionOnto (BlkEx.two r₁ r₂ (.inl i) x) = r₁ i (K.orthogonalProjectionOnto x) := fun i =>
    K.orthogonalProjectionOnto_mem_subspace_eq_self _
  have p2 : ∀ j, K.orthogonalProjectionOnto (BlkEx.two r₁ r₂ (.inr j) x) = 0 := fun j =>
    K.orthogonalProjectionOnto_apply_of_mem_orthogonal (r₂ j _).2
  have i1 : ∀ a : K, ⟪(a : E), u⟫ = ⟪a, s₁ (K.orthogonalProjectionOnto x)⟫ := fun a => by
    rw [hu, score, inner_add_right, Submodule.inner_right_of_mem_orthogonal a.2 (s₂ _).2, add_zero]; rfl
  have i2 : ∀ a : Kᗮ, ⟪(a : E), u⟫ = ⟪a, s₂ (Kᗮ.orthogonalProjectionOnto x)⟫ := fun a => by
    rw [hu, score, inner_add_right, Submodule.inner_left_of_mem_orthogonal (s₁ _).2 a.2, zero_add]; rfl
  have hR' : R = ((∑ i, r₁ i (K.orthogonalProjectionOnto x) : K) : E) + ((∑ j, r₂ j (Kᗮ.orthogonalProjectionOnto x) : Kᗮ) : E) := by
    rw [hR, Fintype.sum_sum_type, Submodule.coe_sum, Submodule.coe_sum]; rfl
  have pR : K.orthogonalProjectionOnto R = ∑ i, r₁ i (K.orthogonalProjectionOnto x) := by
    rw [hR, _root_.map_sum, Fintype.sum_sum_type]; simp only [p1, p2, sum_const_zero, add_zero]
  rw [← hu, ← hn, e, map_sub, map_smul, map_smul, pR, _root_.map_sum, Fintype.sum_sum_type]
  simp only [map_smul, p1, p2, smul_zero, sum_const_zero, add_zero]
  rw [hR', inner_add_left, i1, i2]
  congr 2
  exact sum_congr rfl fun i _ => by rw [← i1]; rfl

end RTS.BlkOwn
