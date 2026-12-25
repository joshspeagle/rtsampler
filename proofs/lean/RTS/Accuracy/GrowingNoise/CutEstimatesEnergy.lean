import RTS.Accuracy.GrowingNoise.HalfBatchCovariance

/-!
# The damping from two cut estimates in terms of the estimates (paper: `thm:minibatch`)

`Kx_diss` gives the energy conditions of `GrowEnergy.Model` for the damping `CutSharp.Kx`. `Kx_near` compares it with
`1 - h² S / 2` where the cut does not act. The remaining lemmas give continuity in the state and the value for a half batch of
equal draws.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.GrowScores

open AlgoTwo BatchVar CutSharp GrowCut GrowBatch GrowEnergy GrowKernel GrowMinor GrowLaw GrowExpand GrowTerm StepExpansion
    StepSplitting
  ChainBounds MinibatchTheorem

section damping

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Ω : Type*} {κ h A : ℝ} {S : Ω → E → E →L[ℝ] E} {b : Ω × Ω} {y : E}

theorem Kx_eq : Kx κ S h b y = 1 - Y (cutm κ (h ^ 2 • S b.1 y)) (cutm κ (h ^ 2 • S b.2 y)) := rfl

omit [FiniteDimensional ℝ E] in
theorem smul_sy {B : E →L[ℝ] E} (sB : Sy B) (c : ℝ) : Sy (c • B) := fun x z => by
  change ⟪c • B x, z⟫ = ⟪x, c • B z⟫
  rw [real_inner_smul_left, real_inner_smul_right, sB]

omit [FiniteDimensional ℝ E] in
theorem smul_form {B : E →L[ℝ] E} (c : ℝ) (x : E) : ⟪(c • B) x, x⟫ = c * ⟪B x, x⟫ := by
  change ⟪c • B x, x⟫ = _
  rw [real_inner_smul_left]

/-- The conditions on the damping that the energy estimate uses. -/
theorem Kx_diss (sS : ∀ a, Sy (S a y)) (nS : ∀ a x, 0 ≤ ⟪S a y x, x⟫) (tS : ∀ a x, ⟪S a y x, x⟫ ≤ A * ‖x‖ ^ 2) (A0 : 0 ≤ A)
    (κ0 : 0 < κ) (κ1 : κ + κ ^ 2 / 16 < 2) (v : E) :
    ‖v - Kx κ S h b y v‖ ^ 2 ≤ (κ + κ ^ 2 / 16) / 2 * ⟪v, v - Kx κ S h b y v⟫ ∧
      ‖v - Kx κ S h b y v‖ ^ 2 ≤ (1 + κ / 16) / 2 * A * h ^ 2 * ⟪v, v - Kx κ S h b y v⟫ ∧ ‖Kx κ S h b y v‖ ≤ ‖v‖ := by
  have sR : ∀ a, Sy (h ^ 2 • S a y) := fun a => smul_sy (sS a) _
  have nR : ∀ a x, 0 ≤ ⟪(h ^ 2 • S a y) x, x⟫ := fun a x => by rw [smul_form]; exact mul_nonneg (sq_nonneg _) (nS a x)
  have nC : ∀ a x, 0 ≤ ⟪cutm κ (h ^ 2 • S a y) x, x⟫ := fun a => cutm_nn (sR a) (nR a) κ0.le
  have tC : ∀ a x, ⟪cutm κ (h ^ 2 • S a y) x, x⟫ ≤ min κ (h ^ 2 * A) * ‖x‖ ^ 2 := fun a x => by
    rcases le_total κ (h ^ 2 * A) with k | k
    · rw [min_eq_left k]; exact cutm_top x
    · rw [min_eq_right k]
      refine (cutm_le_self (sR a) x).trans ?_
      rw [smul_form, mul_assoc]; gcongr; exact tS a x
  obtain ⟨p, hp⟩ : ∃ p, p = min κ (h ^ 2 * A) := ⟨_, rfl⟩
  have p0 : 0 ≤ p := by rw [hp]; positivity
  have p1 : p ≤ κ := by rw [hp]; exact min_le_left _ _
  have p2 : p ≤ h ^ 2 * A := by rw [hp]; exact min_le_right _ _
  rw [← hp] at tC
  have e : v - Kx κ S h b y v = Y (cutm κ (h ^ 2 • S b.1 y)) (cutm κ (h ^ 2 • S b.2 y)) v := by
    rw [Kx_eq]; exact sub_sub_cancel _ _
  have k := Y_sq cutm_sym cutm_sym (nC b.1) (nC b.2) (tC b.1) (tC b.2) v
  have k0 := (Y_bound cutm_sym cutm_sym (nC b.1) (nC b.2) (tC b.1) (tC b.2) v).1
  rw [← e, real_inner_comm] at k k0
  have q1 : (p + p ^ 2 / 16) / 2 ≤ (κ + κ ^ 2 / 16) / 2 := by gcongr
  have q2 : (p + p ^ 2 / 16) / 2 ≤ (1 + κ / 16) / 2 * A * h ^ 2 := by
    have : p ^ 2 ≤ κ * p := by nlinarith
    calc _ ≤ (1 + κ / 16) / 2 * p := by linarith
      _ ≤ (1 + κ / 16) / 2 * (h ^ 2 * A) := by gcongr
      _ = _ := by ring
  have l1 := k.trans (mul_le_mul_of_nonneg_right q1 k0)
  refine ⟨l1, k.trans (mul_le_mul_of_nonneg_right q2 k0), ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  obtain ⟨u, hu⟩ : ∃ u, u = v - Kx κ S h b y v := ⟨_, rfl⟩
  have e2 : Kx κ S h b y v = v - u := by rw [hu]; abel
  rw [← hu] at l1 k0
  rw [e2, norm_sub_sq_real]
  nlinarith

/-- Below the cut the damping is a polynomial in the two estimates. -/
theorem Kx_below (sS : ∀ a, Sy (S a y)) (tS : ∀ a x, ⟪S a y x, x⟫ ≤ A * ‖x‖ ^ 2) (hA : h ^ 2 * A ≤ κ) :
    Kx κ S h b y - (1 - (h ^ 2 / 2) • ((1 / 2 : ℝ) • (S b.1 y + S b.2 y))) =
      (-(h ^ 4 / 32) : ℝ) • (S b.1 y - S b.2 y).comp (S b.1 y - S b.2 y) := by
  have c : ∀ a, cutm κ (h ^ 2 • S a y) = h ^ 2 • S a y := fun a => by
    refine cutm_eq (smul_sy (sS a) _) fun x => ?_
    rw [smul_form]
    calc _ ≤ h ^ 2 * (A * ‖x‖ ^ 2) := by gcongr; exact tS a x
      _ = h ^ 2 * A * ‖x‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  rw [Kx_eq, c, c]
  ext x
  change x - (1 / 2 : ℝ) • Xm (h ^ 2 • S b.1 y) (h ^ 2 • S b.2 y) x -
      (x - (h ^ 2 / 2) • ((1 / 2 : ℝ) • (S b.1 y x + S b.2 y x))) =
    (-(h ^ 4 / 32) : ℝ) • (S b.1 y (S b.1 y x - S b.2 y x) - S b.2 y (S b.1 y x - S b.2 y x))
  rw [Xm_apply]
  change x - (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (h ^ 2 • S b.1 y x + h ^ 2 • S b.2 y x) + (1 / 16 : ℝ) •
    (h ^ 2 • S b.1 y (h ^ 2 • S b.1 y x - h ^ 2 • S b.2 y x) - h ^ 2 • S b.2 y (h ^ 2 • S b.1 y x - h ^ 2 • S b.2 y x))) - _ = _
  simp only [map_sub, _root_.map_smul]
  module

theorem Kx_near (A0 : 0 ≤ A) (sS : ∀ a, Sy (S a y)) (nS : ∀ a x, 0 ≤ ⟪S a y x, x⟫) (tS : ∀ a x, ⟪S a y x, x⟫ ≤ A * ‖x‖ ^ 2)
    (hA : h ^ 2 * A ≤ κ) :
    ‖Kx κ S h b y - (1 - (h ^ 2 / 2) • ((1 / 2 : ℝ) • (S b.1 y + S b.2 y)))‖ ≤ h ^ 4 * A ^ 2 := by
  have n : ∀ a, ‖S a y‖ ≤ A := fun a => nn_norm A0 (sS a) (nS a) (tS a)
  have n2 : ‖S b.1 y - S b.2 y‖ ≤ 2 * A := (norm_sub_le _ _).trans (by linarith [n b.1, n b.2])
  rw [Kx_below sS tS hA, norm_smul, norm_neg, norm_of_nonneg (by positivity)]
  have k : ‖(S b.1 y - S b.2 y).comp (S b.1 y - S b.2 y)‖ ≤ 2 * A * (2 * A) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul n2 n2 (norm_nonneg _) (by positivity))
  have h4 : 0 ≤ h ^ 4 * A ^ 2 := by positivity
  calc _ ≤ h ^ 4 / 32 * (2 * A * (2 * A)) := by gcongr
    _ = h ^ 4 * A ^ 2 / 8 := by ring
    _ ≤ _ := by linarith

theorem cutm_cont {X : Type*} [TopologicalSpace X] {F : X → E →L[ℝ] E} (hF : Continuous F) (sF : ∀ x, Sy (F x)) :
    Continuous fun x => cutm κ (F x) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => cutm_lip (sF z) (sF x)) ?_
  have : Filter.Tendsto (fun z => ‖F z - F x‖) (nhds x) (nhds 0) := tendsto_iff_norm_sub_tendsto_zero.mp hF.continuousAt
  simpa using this.const_mul (Module.finrank ℝ E : ℝ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem mix_cont [NormedSpace ℝ E] {F G : E → E →L[ℝ] E} (hF : Continuous F) (hG : Continuous G) : Continuous fun y =>
    (1 : E →L[ℝ] E) - (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (F y + G y) + (1 / 16 : ℝ) • ((F y - G y).comp (F y - G y))) := by
  have c : Continuous fun y => (F y - G y).comp (F y - G y) := (hF.sub hG).clm_comp (hF.sub hG)
  have d : Continuous fun y => F y + G y := hF.add hG
  have e : Continuous fun y => (1 / 2 : ℝ) • (F y + G y) + (1 / 16 : ℝ) • ((F y - G y).comp (F y - G y)) :=
    (continuous_const_smul (1 / 2 : ℝ)).comp d |>.add ((continuous_const_smul (1 / 16 : ℝ)).comp c)
  exact continuous_const.sub ((continuous_const_smul (1 / 2 : ℝ)).comp e)

theorem Kx_cont (cS : ∀ a, Continuous (S a)) (sS : ∀ a y, Sy (S a y)) : Continuous (Kx κ S h b) := by
  have c : ∀ a, Continuous fun y => cutm κ (h ^ 2 • S a y) := fun a =>
    cutm_cont (F := fun y => h ^ 2 • S a y) ((cS a).const_smul (h ^ 2)) fun y => smul_sy (sS a y) _
  have c1 := c b.1
  have c2 := c b.2
  exact mix_cont c1 c2

end damping

section estimate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]

omit [DecidableEq J] [Fintype ι] in
theorem Rb_cont {X : Type*} [TopologicalSpace X] {ξ : ι → X → E} (hξ : ∀ i, Continuous (ξ i)) (a : J → ι) :
    Continuous fun y => Rb (fun i => ξ i y) 1 a := by
  have d : ∀ j, Continuous fun y => ξ (a j) y - av (fun i => ξ i y) a := fun j =>
    (hξ _).sub ((continuous_finsetSum _ fun j _ => hξ (a j)).const_smul _)
  have q : ∀ j, Continuous fun y => (innerSL ℝ (ξ (a j) y - av (fun i => ξ i y) a)).smulRight
      (ξ (a j) y - av (fun i => ξ i y) a) :=
    fun j => ((StrongDual.smulRightL ℝ E E).continuous.comp ((innerSL ℝ).continuous.comp (d j))).clm_apply (d j)
  have e : (fun y => Rb (fun i => ξ i y) 1 a) = fun y => (1 / 2 : ℝ) • ((1 ^ 2 / (Fintype.card J * (Fintype.card J - 1)) : ℝ) •
      ∑ j, (innerSL ℝ (ξ (a j) y - av (fun i => ξ i y) a)).smulRight (ξ (a j) y - av (fun i => ξ i y) a)) := rfl
  rw [e]
  exact ((continuous_finsetSum _ fun j _ => q j).const_smul (1 ^ 2 / (Fintype.card J * (Fintype.card J - 1)) : ℝ)).const_smul
      (1 / 2 : ℝ)

theorem Rb_equal (ξ : ι → E) (i : ι) : Rb ξ 1 (fun _ : J => i) = 0 := by
  by_cases hN : Fintype.card J = 0
  · have : IsEmpty J := Fintype.card_eq_zero_iff.mp hN
    ext x
    change (1 / 2 : ℝ) • Zh ξ 1 (fun _ : J => i) x = 0
    rw [Zh_apply, univ_eq_empty, sum_empty, smul_zero, smul_zero]
  have N0 : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast hN
  have a : av ξ (fun _ : J => i) = ξ i := by
    rw [av, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ N0, one_smul]
  ext x
  change (1 / 2 : ℝ) • Zh ξ 1 (fun _ : J => i) x = 0
  rw [Zh_apply]; simp [a]

end estimate

end RTS.GrowScores
