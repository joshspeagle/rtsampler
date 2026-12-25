import RTS.Models.PoissonModels.PoissonUnboundedDerivatives

/-!
# Examples for `MdlCut.poisson` (family `MdlCut*`, see `MdlCutTrunc`)

The potential `1 + ‖x‖² / 2 + b ‖x‖⁴` with `b ≥ 0` satisfies `MdlDefs.Model` with the field `F x = x` (`model`).
For `b = 0` the target is the standard Gaussian (`gaussian`). For `b > 0` the second derivatives of the potential are unbounded.
`poisson_pot` and `mean_zero_pot` apply the theorems of this family to it.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlCutEx

open DerivNorm ChainGenerator StepExpansion MinibatchInstances MdlDefs MdlCutTrunc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : ℝ}

/-- The potential. -/
noncomputable def pot (b : ℝ) (x : E) : ℝ := 1 + ‖x‖ ^ 2 / 2 + b * (‖x‖ ^ 2 * ‖x‖ ^ 2)

theorem pot_ge (hb : 0 ≤ b) (x : E) : 1 + ‖x‖ ^ 2 / 2 ≤ pot b x := by
  unfold pot; linarith [mul_nonneg hb (mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖x‖))]

theorem pot_smooth (b : ℝ) : ContDiff ℝ ∞ (pot (E := E) b) :=
  (contDiff_const.add ((contDiff_norm_sq ℝ).div_const 2)).add
    (contDiff_const.mul ((contDiff_norm_sq ℝ).mul (contDiff_norm_sq ℝ)))

theorem pot_deriv (b : ℝ) (x w : E) : fderiv ℝ (pot b) x w = (1 + 4 * b * ‖x‖ ^ 2) * ⟪x, w⟫ := by
  have d : HasFDerivAt (fun x : E => ‖x‖ ^ 2) (2 • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have p : HasDerivAt (fun u : ℝ => 1 + u / 2 + b * (u * u)) (1 / 2 + b * (1 * ‖x‖ ^ 2 + ‖x‖ ^ 2 * 1)) (‖x‖ ^ 2) :=
    (((hasDerivAt_id' (‖x‖ ^ 2)).div_const 2).const_add 1).add
      (((hasDerivAt_id' (‖x‖ ^ 2)).mul (hasDerivAt_id' (‖x‖ ^ 2))).const_mul b)
  have q := p.comp_hasFDerivAt x d
  have q' : HasFDerivAt (pot b) _ x := q
  rw [q'.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The derivatives of the potential grow more slowly than its exponentials. -/
theorem sub_pot (hb : 0 ≤ b) (k : ℕ) : Sub (pot (E := E) b) (dn k (pot b)) := by
  have W0 : ∀ x : E, 0 ≤ pot b x := fun x => by linarith [pot_ge hb x, sq_nonneg ‖x‖]
  have cS : ContDiff ℝ ∞ fun x : E => ‖x‖ ^ 2 := contDiff_norm_sq ℝ
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (k + 1) * 2 ^ k := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have n1 : Sub (pot (E := E) b) fun x => ‖x‖ := Sub.lin one_pos W0 fun x => by
    rw [abs_norm]; nlinarith [sq_nonneg (‖x‖ - 1), pot_ge hb x]
  have s1 : Sub (pot (E := E) b) (dn k fun y : E => ‖y‖ ^ 2) :=
    ((Sub.const W0 c).mul (((Sub.const W0 1).add n1).pow W0 2)).mono fun x => by
      rw [abs_of_nonneg (dn_nonneg _ _ _)]
      exact (hc ▸ dn_sq k x).trans (le_abs_self _)
  refine ((Sub.const W0 1).add (((Sub.const W0 (1 / 2)).mul s1).add
    ((Sub.const W0 b).mul ((Sub.const W0 c).mul (s1.mul s1))))).mono fun x => ?_
  have e : pot (E := E) b = fun y => 1 + ((1 / 2 : ℝ) • ‖y‖ ^ 2 + b • (‖y‖ ^ 2 * ‖y‖ ^ 2)) := funext fun y => by
    simp only [pot, smul_eq_mul]; ring
  have a1 : dn k (fun y : E => ‖y‖ ^ 2 * ‖y‖ ^ 2) x ≤ c * (dn k (fun y : E => ‖y‖ ^ 2) x * dn k (fun y : E => ‖y‖ ^ 2) x) :=
    hc ▸ dn_mul cS cS k x
  have a2 := dn_add (contDiff_const (c := (1 : ℝ))) ((cS.const_smul (1 / 2 : ℝ)).add ((cS.mul cS).const_smul b)) k x
  have a3 := dn_add (cS.const_smul (1 / 2 : ℝ)) ((cS.mul cS).const_smul b) k x
  have a4 := dn_smul cS (1 / 2 : ℝ) k x
  have a5 := dn_smul (cS.mul cS) b k x
  rw [dn_cst, norm_one] at a2
  rw [abs_of_pos one_half_pos] at a4
  rw [abs_of_nonneg hb] at a5
  have a6 := mul_le_mul_of_nonneg_left a1 hb
  rw [abs_of_nonneg (dn_nonneg _ _ _)]
  refine le_trans ?_ (le_abs_self _)
  rw [e]
  linarith

variable [FiniteDimensional ℝ E]

/-- **An instance of `Model`**: the potential `1 + ‖x‖² / 2 + b ‖x‖⁴` with the field `F x = x`. -/
theorem model (hb : 0 ≤ b) : Model (pot b) fun x : E => x := by
  have top : Tendsto (fun x : E => ‖x‖ ^ 2 / 2) (cocompact E) atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := E))).atTop_div_const two_pos
  refine ⟨pot_smooth b, fun x => by linarith [pot_ge hb x, sq_nonneg ‖x‖], fun i θ hθ => ?_, fun θ hθ => ?_,
    ⟨1, fun x y => by rw [one_mul]⟩, ⟨2, fun x => by linarith [pot_ge hb x]⟩,
    ⟨1 / 2, one_half_pos, tendsto_atTop_mono (fun x => ?_) top⟩, ⟨1 / 2, one_half_pos, tendsto_atTop_mono (fun x => ?_) top⟩⟩
  · obtain ⟨A, -, hA⟩ := sub_pot (E := E) hb i θ hθ
    exact ⟨A, fun x => ((le_dn le_rfl _ _).trans (le_abs_self _)).trans (hA x)⟩
  · refine ⟨1 / θ, fun x => le_trans ?_ (le_exp hθ (pot b x))⟩
    nlinarith [sq_nonneg (‖x‖ - 1), pot_ge hb x]
  · rw [pot_deriv, real_inner_self_eq_norm_sq]
    linarith [mul_nonneg hb (mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖x‖))]
  · rw [real_inner_self_eq_norm_sq]; linarith

/-- The standard Gaussian. -/
theorem gaussian : Model (fun x : E => 1 + ‖x‖ ^ 2 / 2) fun x => x := by
  have := model (E := E) le_rfl
  have e : pot (E := E) 0 = fun x => 1 + ‖x‖ ^ 2 / 2 := funext fun x => by rw [pot, zero_mul, add_zero]
  rwa [e] at this

/-- The force of the potential. -/
theorem force_pot (b : ℝ) (x w : E) : fderiv ℝ (pot b) x w = -⟪(-(1 + 4 * b * ‖x‖ ^ 2)) • x, w⟫ := by
  rw [pot_deriv, inner_smul_left, conj_trivial]; ring

variable [MeasurableSpace E] [BorelSpace E] {γ : ℝ}

/-- `MdlCut.poisson` for this potential. -/
theorem poisson_pot (hL : Limit E) (hb : 0 ≤ b) (hγ : 0 < γ) :
    Solvable (Nm (pot b)) {0} (volume.tilted fun x : E => -pot b x) (fun x => (-(1 + 4 * b * ‖x‖ ^ 2)) • x) γ :=
  MdlCut.poisson hL (model hb) (force_pot b) hγ

/-- `MdlCutLaw.mean_zero` for this potential. -/
theorem mean_zero_pot (hb : 0 ≤ b) (γ : ℝ) {φ : E × E → ℝ} (hφ : SC (Nm (pot b)) φ) :
    ∫ z, gen (fun x => (-(1 + 4 * b * ‖x‖ ^ 2)) • x) γ φ z ∂MdlCutLaw.law (pot b) = 0 :=
  MdlCutLaw.mean_zero (model hb) (force_pot b) (by fun_prop) γ hφ

end RTS.MdlCutEx
