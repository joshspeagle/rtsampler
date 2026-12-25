import RTS.Models.Posteriors.UnknownNoiseRegression
import RTS.Models.Posteriors.HierarchicalNonCentered

/-!
# Models in other coordinates (paper: `prop:models`)

Samplers often use rescaled or standardized parameters, and the algorithm depends on this choice. This module shows that the potentials of the
other modules stay models.
* `affine`: if `L` is a model with the field `F`, then `x ↦ L (A x + b)` is a model with the field `x ↦ A⁻¹ F (A x + b)`, under a condition on `A` and `F`
  that involves the inner product. `sm_affine` is the corresponding statement for the losses.
* `linear_map`: for `F x = x`, as for convex potentials and generalized linear models, every invertible linear map `A` is allowed.
* `rescale`: for fields that multiply every coordinate by a nonnegative number, every rescaling of the coordinates is allowed. The fields of networks and of
  hierarchical models are of this kind (`diag_net`, `diag_hier`). `rescale_noise` is the same for the models of `MdlNetSigma` with unknown noise levels.
* `logistic_standard`: hierarchical logistic regression where all parameters have standard normal priors.
-/

open Real Finset Filter Topology WithLp
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlNetScale

open MdlDefs MdlNetBase MdlNetBlock MdlNetPrior MdlHierField MdlNetSigmaField

section affine
variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {L : E' → ℝ} {F : E' → E'}

theorem slow_self (h : Model L F) : Sm L L := Sm.of_iter (fun x => zero_le_one.trans (h.one x)) h.smooth fun i θ hθ => by
  obtain ⟨A, hA⟩ := h.slow i θ hθ
  exact ⟨max A 0, le_max_right _ _, fun x => by
    rw [abs_norm]; exact (hA x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)⟩

theorem slow_norm (h : Model L F) : Sl L fun x => ‖x‖ := fun θ hθ => by
  obtain ⟨A, hA⟩ := h.pos θ hθ
  exact ⟨max A 0, le_max_right _ _, fun x => by
    rw [abs_norm]; exact (hA x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)⟩

theorem slow_symm (h : Model L F) (A : E ≃L[ℝ] E') (b : E') : Sl (fun x => L (A x + b)) fun x => ‖x‖ := by
  have hV : ∀ x, 0 ≤ L (A x + b) := fun x => zero_le_one.trans (h.one _)
  have h1 : Sl (fun x => L (A x + b)) fun x => ‖A x + b‖ := fun θ hθ => by
    obtain ⟨B, B0, hB⟩ := slow_norm h θ hθ
    exact ⟨B, B0, fun x => hB _⟩
  refine ((Sl.const hV ‖(A.symm : E' →L[ℝ] E)‖).mul (h1.add (Sl.const hV ‖b‖))).mono fun x => ?_
  rw [abs_norm]
  have h2 : ‖x‖ ≤ ‖(A.symm : E' →L[ℝ] E)‖ * (‖A x + b‖ + ‖b‖) := by
    have h3 := (A.symm : E' →L[ℝ] E).le_opNorm (A x)
    have h4 : (A.symm : E' →L[ℝ] E) (A x) = x := A.symm_apply_apply x
    rw [h4] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h5 := norm_sub_le (A x + b) b
    rwa [add_sub_cancel_right] at h5
  exact h2.trans (le_abs_self _)

/-- **Slow functions in other coordinates.** -/
theorem sm_affine (h : Model L F) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E' → G} (hf : Sm L f) (A : E ≃L[ℝ] E') (b : E') :
    Sm (fun x => L (A x + b)) fun x => f (A x + b) := by
  have hV : ∀ x, 0 ≤ L (A x + b) := fun x => zero_le_one.trans (h.one _)
  refine Sm.comp hV hf.1 ((Sm.lin hV (slow_symm h A b) (A : E →L[ℝ] E')).add (Sm.const hV b)) fun i θ hθ => ?_
  obtain ⟨B, B0, hB⟩ := hf.iter i θ hθ
  exact ⟨B, B0, fun x => hB _⟩

/-- **Models in other coordinates.** The coordinates are `x` with `y = A x + b`. The condition says that `A⁻¹` does not turn the field away from the
direction of the position. -/
theorem affine [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (h : Model L F) (A : E ≃L[ℝ] E') (b : E') {c : ℝ} (c0 : 0 < c)
    (hc : ∀ y, c * ⟪y, F y⟫ ≤ ⟪A.symm y, A.symm (F y)⟫) : Model (fun x => L (A x + b)) fun x => A.symm (F (A x + b)) := by
  obtain ⟨M, M1, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ y, ‖A.symm y‖ ≤ M * ‖y‖ :=
    ⟨1 + ‖(A.symm : E' →L[ℝ] E)‖, le_add_of_nonneg_right (norm_nonneg _), fun y =>
      ((A.symm : E' →L[ℝ] E).le_opNorm y).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y))⟩
  have M0 : 0 < M := by linarith
  have sq : ∀ y, ‖A.symm (F y)‖ ^ 2 ≤ M ^ 2 * ‖F y‖ ^ 2 := fun y => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hM _) 2
  have top : Tendsto (fun x => A x + b) (cocompact E) (cocompact E') :=
    (A.toHomeomorph.trans (Homeomorph.addRight b)).isClosedEmbedding.tendsto_cocompact
  have sL := sm_affine h (slow_self h) A b
  have df : ∀ x, fderiv ℝ (fun x => L (A x + b)) x (A.symm (F (A x + b))) = fderiv ℝ L (A x + b) (F (A x + b)) := fun x => by
    have h1 : HasFDerivAt (fun x => L (A x + b)) ((fderiv ℝ L (A x + b)).comp (A : E →L[ℝ] E')) x :=
      (h.smooth.differentiable (by simp) (A x + b)).hasFDerivAt.comp x ((A : E →L[ℝ] E').hasFDerivAt.add_const b)
    rw [h1.fderiv]
    simp
  refine ⟨sL.1, fun x => h.one _, fun i θ hθ => ?_, fun θ hθ => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨B, -, hB⟩ := sL.iter i θ hθ
    exact ⟨B, fun x => (le_abs_self _).trans (hB x)⟩
  · obtain ⟨B, -, hB⟩ := slow_symm h A b θ hθ
    exact ⟨B, fun x => (le_abs_self _).trans (hB x)⟩
  · obtain ⟨ℓ, hℓ⟩ := h.lip
    refine ⟨M * (|ℓ| * ‖(A : E →L[ℝ] E')‖), fun x y => ?_⟩
    rw [← map_sub]
    refine (hM _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hℓ _ _).trans ?_) M0.le
    rw [add_sub_add_right_eq_sub, ← map_sub, mul_assoc]
    exact mul_le_mul (le_abs_self ℓ) ((A : E →L[ℝ] E').le_opNorm _) (norm_nonneg _) (abs_nonneg _)
  · obtain ⟨K, hK⟩ := h.size
    exact ⟨M ^ 2 * K, fun x => (sq _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hK _) (sq_nonneg M))⟩
  · obtain ⟨α, α0, hα⟩ := h.inw
    refine ⟨α / M ^ 2, by positivity, tendsto_atTop_mono (fun x => ?_) (hα.comp top)⟩
    rw [df]
    have h1 := mul_le_mul_of_nonneg_left (sq (A x + b)) (show 0 ≤ α / M ^ 2 by positivity)
    have h2 : α / M ^ 2 * (M ^ 2 * ‖F (A x + b)‖ ^ 2) = α * ‖F (A x + b)‖ ^ 2 := by field_simp
    change fderiv ℝ L (A x + b) (F (A x + b)) - α * ‖F (A x + b)‖ ^ 2 ≤ _
    linarith
  · obtain ⟨β, β0, hβ⟩ := h.out
    have h0 : Tendsto (fun x => c * (⟪A x + b, F (A x + b)⟫ - β * ‖F (A x + b)‖ ^ 2) + -((M ^ 2 * ‖b‖) ^ 2 / (2 * (c * β)))) (cocompact E) atTop :=
      tendsto_atTop_add_const_right _ _ ((hβ.comp top).const_mul_atTop c0)
    refine ⟨c * β / (2 * M ^ 2), by positivity, tendsto_atTop_mono (fun x => ?_) h0⟩
    generalize hy : A x + b = y
    have ex : x = A.symm y - A.symm b := by rw [← map_sub, ← hy, add_sub_cancel_right, A.symm_apply_apply]
    have h1 := mul_le_mul_of_nonneg_left (sq y) (show 0 ≤ c * β / (2 * M ^ 2) by positivity)
    have h2 : c * β / (2 * M ^ 2) * (M ^ 2 * ‖F y‖ ^ 2) = c * β / 2 * ‖F y‖ ^ 2 := by field_simp
    have h3 : ⟪A.symm b, A.symm (F y)⟫ ≤ M ^ 2 * ‖b‖ * ‖F y‖ := by
      refine (real_inner_le_norm _ _).trans ((mul_le_mul (hM _) (hM _) (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring)))
    have h4 : M ^ 2 * ‖b‖ * ‖F y‖ ≤ c * β / 2 * ‖F y‖ ^ 2 + (M ^ 2 * ‖b‖) ^ 2 / (2 * (c * β)) := by
      have h5 : c * β / 2 * ‖F y‖ ^ 2 + (M ^ 2 * ‖b‖) ^ 2 / (2 * (c * β)) - M ^ 2 * ‖b‖ * ‖F y‖ =
          (c * β * ‖F y‖ - M ^ 2 * ‖b‖) ^ 2 / (2 * (c * β)) := by field_simp; ring
      have h6 : 0 ≤ (c * β * ‖F y‖ - M ^ 2 * ‖b‖) ^ 2 / (2 * (c * β)) := by positivity
      linarith
    have h7 : ⟪x, A.symm (F y)⟫ = ⟪A.symm y, A.symm (F y)⟫ - ⟪A.symm b, A.symm (F y)⟫ := by
      conv_lhs => rw [ex]
      rw [inner_sub_left]
    rw [h7]
    linarith [hc y]

/-- **Every invertible linear map is allowed for the field** `F x = x`, for example the whitening of a generalized linear model. -/
theorem linear_map [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (h : Model L fun y => y) (A : E ≃L[ℝ] E') (b : E') :
    ∃ F' : E → E, Model (fun x => L (A x + b)) F' := by
  have a0 : 0 < 1 + ‖(A : E →L[ℝ] E')‖ := by positivity
  refine ⟨_, affine h A b (c := 1 / (1 + ‖(A : E →L[ℝ] E')‖) ^ 2) (by positivity) fun y => ?_⟩
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg y) ?_ 2
  have h1 := (A : E →L[ℝ] E').le_opNorm (A.symm y)
  have h2 : (A : E →L[ℝ] E') (A.symm y) = y := A.apply_symm_apply y
  rw [h2] at h1
  nlinarith [norm_nonneg (A.symm y)]

end affine

section diagonal
variable {J : Type*} [Fintype J] {L : EuclideanSpace ℝ J → ℝ} {F : EuclideanSpace ℝ J → EuclideanSpace ℝ J}

/-- The field multiplies every coordinate by a nonnegative number. -/
def Diag (F : EuclideanSpace ℝ J → EuclideanSpace ℝ J) : Prop := ∀ y, ∃ a : J → ℝ, (∀ j, 0 ≤ a j) ∧ ∀ j, F y j = a j * y j

/-- Multiplication of every coordinate `x j` by `q j > 0`. -/
noncomputable def mulq (q : J → ℝ) (q0 : ∀ j, 0 < q j) : EuclideanSpace ℝ J ≃L[ℝ] EuclideanSpace ℝ J :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => toLp 2 fun j => q j * x j
      invFun := fun x => toLp 2 fun j => (q j)⁻¹ * x j
      map_add' := fun x y => by ext j; simp [mul_add]
      map_smul' := fun k x => by ext j; simp [mul_left_comm]
      left_inv := fun x => by ext j; simp [inv_mul_cancel_left₀ (q0 j).ne']
      right_inv := fun x => by ext j; simp [mul_inv_cancel_left₀ (q0 j).ne'] }

/-- The condition of `affine` for a rescaling of the coordinates. -/
theorem mulq_inner {q : J → ℝ} (q0 : ∀ j, 0 < q j) {a : J → ℝ} (a0 : ∀ j, 0 ≤ a j) {y w : EuclideanSpace ℝ J} (hw : ∀ j, w j = a j * y j) :
    1 / (1 + ∑ j, q j ^ 2) * ⟪y, w⟫ ≤ ⟪(mulq q q0).symm y, (mulq q q0).symm w⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have e1 : ∀ z : EuclideanSpace ℝ J, (mulq q q0).symm z j = (q j)⁻¹ * z j := fun z => rfl
  simp only [RCLike.inner_apply, conj_trivial]
  rw [e1, e1, hw]
  have h1 : q j ^ 2 ≤ 1 + ∑ j, q j ^ 2 := by linarith [single_le_sum (f := fun j => q j ^ 2) (fun j _ => sq_nonneg _) (mem_univ j)]
  have h2 : 1 / (1 + ∑ j, q j ^ 2) ≤ 1 / q j ^ 2 := one_div_le_one_div_of_le (by have := q0 j; positivity) h1
  have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (a0 j) (sq_nonneg (y j)))
  calc _ = 1 / (1 + ∑ j, q j ^ 2) * (a j * y j ^ 2) := by ring
    _ ≤ 1 / q j ^ 2 * (a j * y j ^ 2) := h3
    _ = _ := by rw [one_div, ← inv_pow]; ring

/-- **Rescaled parameters.** If the field multiplies every coordinate by a nonnegative number, the potential is still a model in the coordinates `x`
with `y j = q j * x j + b j`, for all numbers `q j > 0` and `b j`. Slow functions stay slow. -/
theorem rescale (h : Model L F) (hF : Diag F) {q : J → ℝ} (q0 : ∀ j, 0 < q j) (b : J → ℝ) :
    (∃ F', Model (fun x : EuclideanSpace ℝ J => L (toLp 2 fun j => q j * x j + b j)) F') ∧ ∀ f : EuclideanSpace ℝ J → ℝ, Sm L f →
      Sm (fun x : EuclideanSpace ℝ J => L (toLp 2 fun j => q j * x j + b j)) fun x => f (toLp 2 fun j => q j * x j + b j) := by
  have Q0 : 0 ≤ ∑ j, q j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  refine ⟨⟨_, affine h (mulq q q0) (toLp 2 b) (c := 1 / (1 + ∑ j, q j ^ 2)) (by positivity) fun y => ?_⟩,
    fun f hf => sm_affine h hf (mulq q q0) (toLp 2 b)⟩
  obtain ⟨a, a0, ha⟩ := hF y
  exact mulq_inner q0 a0 ha

/-- The field `F x = x` of convex potentials and generalized linear models is of this kind. -/
theorem diag_id : Diag fun y : EuclideanSpace ℝ J => y := fun _ => ⟨fun _ => 1, fun _ => zero_le_one, fun _ => (one_mul _).symm⟩

/-- The fields of layered models, for example of networks, are of this kind. -/
theorem diag_net {l : ℕ} {lay : J → ℕ} (hl : ∀ j, lay j ≤ l) {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) : Diag (fld (blk lay) l ε) := fun y => by
  obtain ⟨a, ha, h⟩ := MdlNetNoise.fld_mul hl ε0 ε1 y
  exact ⟨a, fun j => (ha j).1, h⟩

/-- The fields of hierarchical models are of this kind. -/
theorem diag_hier {A R G : Type*} [Fintype A] [Fintype R] [Fintype G] {ε b : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) (b0 : 0 ≤ b) :
    Diag (hfld ε b : Par A R G → Par A R G) := fun y => ⟨mlt ε b y, fun j => (mlt_mem ε0 ε1 b0 y j).1, hfld_eq ε b y⟩

section noise
variable {H : Type*} [Fintype H]

/-- The rescaling of the parameters and of the logarithms of the noise levels. -/
noncomputable def mulqr (q : J → ℝ) (q0 : ∀ j, 0 < q j) (r : H → ℝ) (r0 : ∀ g, 0 < r g) :
    WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ H) ≃L[ℝ] WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ H) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).trans ((mulq q q0).prodCongr (mulq r r0))).trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm

theorem mulqr_symm {q : J → ℝ} (q0 : ∀ j, 0 < q j) {r : H → ℝ} (r0 : ∀ g, 0 < r g) (z : WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ H)) :
    (mulqr q q0 r r0).symm z = toLp 2 ((mulq q q0).symm z.fst, (mulq r r0).symm z.snd) := rfl

/-- The condition of `affine` for the field of the models with unknown noise levels. -/
theorem mulqr_inner (hF : Diag F) {q : J → ℝ} (q0 : ∀ j, 0 < q j) {r : H → ℝ} (r0 : ∀ g, 0 < r g)
    (z : WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ H)) : min (1 / (1 + ∑ j, q j ^ 2)) (1 / (1 + ∑ g, r g ^ 2)) * ⟪z, nfld F z⟫ ≤
      ⟪(mulqr q q0 r r0).symm z, (mulqr q q0 r r0).symm (nfld F z)⟫ := by
  obtain ⟨a, a0, ha⟩ := hF z.fst
  obtain ⟨a', a0', ha'⟩ := snd_mul (F := F) z
  have f0 := (fac_pos (F := F) z).le
  have h1 : ∀ j, (nfld F z).fst j = (fac F z * a j) * z.fst j := fun j => by
    change fac F z * F z.fst j = _
    rw [ha, mul_assoc]
  have i1 := mulq_inner q0 (fun j => mul_nonneg f0 (a0 j)) h1
  have i2 := mulq_inner r0 (fun g => (a0' g).1) ha'
  have p1 : 0 ≤ ⟪z.fst, (nfld F z).fst⟫ := by
    rw [PiLp.inner_apply]
    refine sum_nonneg fun j _ => ?_
    rw [h1]
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith [mul_nonneg (mul_nonneg f0 (a0 j)) (sq_nonneg (z.fst j))]
  have p2 : 0 ≤ ⟪z.snd, (nfld F z).snd⟫ := by
    rw [PiLp.inner_apply]
    refine sum_nonneg fun g _ => ?_
    rw [ha']
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith [mul_nonneg (a0' g).1 (sq_nonneg (z.snd g))]
  rw [mulqr_symm, mulqr_symm, WithLp.prod_inner_apply, WithLp.prod_inner_apply, mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) p1).trans i1) ((mul_le_mul_of_nonneg_right (min_le_right _ _) p2).trans i2)

/-- The factor in `mulqr_inner` is positive. -/
theorem mulqr_pos (q : J → ℝ) (r : H → ℝ) : 0 < min (1 / (1 + ∑ j, q j ^ 2)) (1 / (1 + ∑ g, r g ^ 2)) := by
  have Q0 : 0 ≤ ∑ j, q j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  have R0 : 0 ≤ ∑ g, r g ^ 2 := sum_nonneg fun g _ => sq_nonneg _
  exact lt_min (by positivity) (by positivity)

/-- **Rescaled parameters in models with unknown noise levels.** The parameters are `q j * x j + b j`, and the logarithms of the noise levels are
`r g * λ g + d g`. Slow functions stay slow. -/
theorem rescale_noise {L : WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ H) → ℝ} (h : Model L (nfld F)) (hF : Diag F) {q : J → ℝ}
    (q0 : ∀ j, 0 < q j) {r : H → ℝ} (r0 : ∀ g, 0 < r g) (b : J → ℝ) (d : H → ℝ) :
    (∃ F', Model (fun z : WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ H) =>
      L (toLp 2 (toLp 2 fun j => q j * z.fst j + b j, toLp 2 fun g => r g * z.snd g + d g))) F') ∧
    ∀ f : WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ H) → ℝ, Sm L f →
      Sm (fun z : WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ H) =>
        L (toLp 2 (toLp 2 fun j => q j * z.fst j + b j, toLp 2 fun g => r g * z.snd g + d g)))
          fun z => f (toLp 2 (toLp 2 fun j => q j * z.fst j + b j, toLp 2 fun g => r g * z.snd g + d g)) :=
  ⟨⟨_, affine h (mulqr q q0 r r0) (toLp 2 (toLp 2 b, toLp 2 d)) (mulqr_pos q r) (mulqr_inner hF q0 r0)⟩,
    fun f hf => sm_affine h hf (mulqr q q0 r r0) (toLp 2 (toLp 2 b, toLp 2 d))⟩

end noise

end diagonal

/-- **Hierarchical logistic regression in standardized parameters.** The coefficient of the covariate `k` in the group `j` is
`μ k + exp (t + r τ k) z (j, k)`, and all parameters `μ k`, `z (j, k)` and `τ k` have the prior `N(0, 1)`. So the logarithms of the scales have the
prior `N(t, r²)`. -/
theorem logistic_standard {S K J : Type*} [Fintype S] [Fintype K] [Fintype J] (a : S → K → ℝ) (g : S → J) (y : S → ℝ) (t : ℝ) {r : ℝ}
    (r0 : 0 < r) : ∃ F, Model (fun x : Par K (J × K) K =>
      1 + ∑ s, log (1 + exp (-(y s * ∑ k, a s k * (mu x k + exp (r * ta x k + t) * ze x (g s, k))))) + ‖x‖ ^ 2 / 2) F := by
  obtain ⟨ε₀, h0, h⟩ := MdlHier.logistic_groups a g y t (w := r ^ 2) (by positivity)
  have h1 := h (min ε₀ 1) (lt_min h0 one_pos) (min_le_left _ _)
  obtain ⟨⟨F, hF⟩, -⟩ := rescale h1 (diag_hier (lt_min h0 one_pos) (min_le_right _ _) zero_le_one)
    (q := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) fun _ => r)) (by rintro (k | j | k); exacts [one_pos, one_pos, r0])
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun _ => t))
  refine ⟨F, (congrArg (fun L => Model L F) ?_).mp hF⟩
  funext x
  have e1 : ‖x‖ ^ 2 / 2 = ∑ k, mu x k ^ 2 / 2 + ∑ j, ze x j ^ 2 / 2 + ∑ k, ta x k ^ 2 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fintype.sum_sum_type, mu, ze, ta, ← sum_div]
    ring
  rw [e1]
  simp only [mu, ze, ta, Sum.elim_inl, Sum.elim_inr, one_mul, add_zero, add_sub_cancel_right]
  have e2 : ∀ k : K, (r * x.ofLp (.inr (.inr k))) ^ 2 / (2 * r ^ 2) = x.ofLp (.inr (.inr k)) ^ 2 / 2 := fun k => by field_simp
  simp only [e2]

end RTS.MdlNetScale
