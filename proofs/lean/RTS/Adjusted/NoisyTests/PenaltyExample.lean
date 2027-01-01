import RTS.Adjusted.NoisyTests.PenaltyEveryProposal
import RTS.Basics.MarkovChains.SquaredJumpSharp
import RTS.Dynamics.ProductTargets.AcceptanceOfGaussian

/-!
# An example for `prop:f-batch-tests`(ii), where the constant of the penalty test is attained

The target puts mass `1/2` on each of `±(1, …, 1)` in `ℝ^D`, and the proposal is `x' = -x`. Every coordinate has variance one, the
log ratio is zero, and a test with `b` datum-gradients accepts with probability `a = 2Φ(-S/2)`, `S² = 4Dσ₁²/b`. The chain has
the expected squared jump `4a` and the asymptotic variance `(1 - a)/a` in every coordinate. At `S = S*` both bounds of
`AnyProposal.penalty` hold with equality, for every `D`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.ExPenalty

open TestChain AnyProposal EssSharp

/-- `a(s) = 2Φ(-s/2)` is the acceptance probability at log ratio zero. -/
theorem accN_zero (s : ℝ≥0) : Penalty.accN s 0 = ENNReal.ofReal (2 * Tuning.Phi (-(s : ℝ) / 2)) := by
  have c : ∀ x, gaussianReal 0 1 (Set.Iic x) = ENNReal.ofReal (Tuning.Phi x) := fun x => (ofReal_cdf _ _).symm
  have up : ENNReal.ofReal (2 * Tuning.Phi (-(s : ℝ) / 2)) = 2 * gaussianReal 0 1 (Set.Iic (-(s : ℝ) / 2)) := by
    rw [c, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
  rw [up, Penalty.accN_eq]
  simp only [zero_add]
  have F := FluctAll.fluct_gaussian s
  change Acceptance.meanAcc _ = _
  rw [F.meanAcc_eq, two_mul]
  rcases eq_or_ne s 0 with rfl | hs
  · simp only [NNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, gaussianReal_zero_var, neg_zero,
      FluctAll.half]
    rw [Measure.dirac_apply' _ measurableSet_Iio, Measure.dirac_apply' _ measurableSet_Iic]
    simp [ENNReal.inv_two_add_inv_two]
  have s0 : 0 < (s : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hs
  have h1 : gaussianReal ((s : ℝ) ^ 2 / 2) (s ^ 2) (Set.Iic 0) = gaussianReal 0 1 (Set.Iic (-(s : ℝ) / 2)) := by
    have : gaussianReal ((s : ℝ) ^ 2 / 2) (s ^ 2) = (gaussianReal 0 1).map fun x => (s : ℝ) ^ 2 / 2 + s * x := by
      rw [show (fun x : ℝ => (s : ℝ) ^ 2 / 2 + s * x) = ((s : ℝ) ^ 2 / 2 + ·) ∘ ((s : ℝ) * ·) from rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_const_add]
      congr 1
      · simp
      · ext; simp
    rw [this, Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 1; ext x
    simp only [Set.mem_preimage, Set.mem_Iic]
    rw [le_div_iff₀ two_pos]
    constructor <;> intro h <;> nlinarith
  have h2 : gaussianReal ((s : ℝ) ^ 2 / 2) (s ^ 2) (Set.Iio 0) = gaussianReal ((s : ℝ) ^ 2 / 2) (s ^ 2) (Set.Iic 0) := by
    have := noAtoms_gaussianReal (μ := (s : ℝ) ^ 2 / 2) (v := s ^ 2) (pow_ne_zero 2 hs)
    exact measure_congr Iio_ae_eq_Iic
  rw [h2, h1]

theorem Phi_zero : Tuning.Phi 0 = 1 / 2 := by
  have h : ENNReal.ofReal (Tuning.Phi 0) = gaussianReal 0 1 (Set.Iic 0) := ofReal_cdf _ _
  rw [FluctAll.half] at h
  have := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (Tuning.Phi_pos 0).le] at this
  rw [this]; simp

variable {D : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin D)

/-- `(1, …, 1)`. -/
noncomputable def e1 : Eu := WithLp.toLp 2 fun _ => 1

theorem e1_apply (i : Fin D) : (e1 : Eu) i = 1 := rfl

theorem norm_e1 : ‖(e1 : Eu)‖ ^ 2 = D := by rw [EuclideanSpace.real_norm_sq_eq]; simp [e1_apply]

/-- Mass `1/2` on each of `±(1, …, 1)`. -/
noncomputable def two : Measure Eu := (2⁻¹ : ℝ≥0∞) • (Measure.dirac e1 + Measure.dirac (-e1))

instance : IsProbabilityMeasure (two : Measure Eu) := ⟨by simp [two, ← two_mul, ENNReal.mul_inv_cancel, one_add_one_eq_two,
  ENNReal.inv_mul_cancel]⟩

theorem lintegral_two (f : Eu → ℝ≥0∞) : ∫⁻ x, f x ∂two = 2⁻¹ * (f e1 + f (-e1)) := by
  rw [two, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul]

theorem integral_two (f : Eu → ℝ) : ∫ x, f x ∂two = (f e1 + f (-e1)) / 2 := by
  rw [two, integral_smul_measure, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)), integral_dirac,
    integral_dirac]
  simp; ring

theorem ae_two {p : Eu → Prop} (h1 : p e1) (h2 : p (-e1)) : ∀ᵐ x ∂two, p x := by
  rw [ae_iff, two, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply, Measure.dirac_apply]
  simp [h1, h2]

/-- The proposal `x' = -x`. -/
noncomputable def refl : Kernel Eu Eu := Kernel.deterministic (fun x => -x) measurable_neg

instance : IsMarkovKernel (refl : Kernel Eu Eu) := by unfold refl; infer_instance

theorem lintegral_pair {g : Eu × Eu → ℝ≥0∞} (hg : Measurable g) : ∫⁻ z, g z ∂(two ⊗ₘ refl) = 2⁻¹ * (g (e1, -e1) + g (-e1, e1)) := by
  rw [Measure.lintegral_compProd hg]
  have : ∀ x : Eu, ∫⁻ y, g (x, y) ∂refl x = g (x, -x) := fun x => by
    exact Kernel.lintegral_deterministic' measurable_neg (hg.comp measurable_prodMk_left)
  simp only [this]
  rw [lintegral_two (fun x => g (x, -x)), neg_neg]

theorem flip : FlipSymmetric ((two ⊗ₘ (refl : Kernel Eu Eu)).restrict Set.univ) Prod.swap fun _ => (0 : ℝ) := by
  rw [Measure.restrict_univ]
  refine ⟨measurable_swap, measurable_const, Prod.swap_swap, fun _ => neg_zero.symm, fun f hf => ?_⟩
  have m : Measurable fun z : Eu × Eu => f z.swap * ENNReal.ofReal (exp (-0)) := (hf.comp measurable_swap).mul_const _
  rw [lintegral_pair m, lintegral_pair hf]
  simp only [Prod.swap_prod_mk, neg_zero, exp_zero, ENNReal.ofReal_one, mul_one]
  rw [add_comm]

/-- The noise level `σ₁ |x' - x| b^{-1/2}`. -/
noncomputable def sd (σ2 b : ℝ) (z : Eu × Eu) : ℝ≥0 := (√(σ2 / b) * ‖z.2 - z.1‖).toNNReal

theorem measurable_sd (σ2 b : ℝ) : Measurable (sd (D := D) σ2 b) := by
  have : Measurable fun z : Eu × Eu => √(σ2 / b) * ‖z.2 - z.1‖ := by fun_prop
  exact this.real_toNNReal

theorem sd_coe (σ2 b : ℝ) (z : Eu × Eu) : (sd σ2 b z : ℝ) = √(σ2 / b) * ‖z.2 - z.1‖ := Real.coe_toNNReal _ (by positivity)

theorem sd_swap (σ2 b : ℝ) (z : Eu × Eu) : sd σ2 b z.swap = sd σ2 b z := by
  rw [sd, sd, Prod.fst_swap, Prod.snd_swap, norm_sub_rev]

variable {σ2 b : ℝ}

theorem sd_sq (σ0 : 0 < σ2) (b0 : 0 < b) (z : Eu × Eu) : σ2 * ‖z.2 - z.1‖ ^ 2 ≤ (sd σ2 b z : ℝ) ^ 2 * b := by
  rw [sd_coe, mul_pow, sq_sqrt (by positivity)]
  exact le_of_eq (by field_simp)

/-- The noise level of the proposed move: `S = 2(Dσ₁²/b)^{1/2}`. -/
theorem sd_pair (σ0 : 0 < σ2) (b0 : 0 < b) {x : Eu} (hx : ‖x‖ ^ 2 = D) : (sd σ2 b (x, -x) : ℝ) = 2 * √(D * σ2 / b) := by
  rw [sd_coe]
  have n : ‖-x - x‖ = 2 * √D := by
    rw [show -x - x = (-2 : ℝ) • x by rw [neg_smul, two_smul]; abel, norm_smul, ← hx, sqrt_sq (norm_nonneg _)]; simp
  change √(σ2 / b) * ‖-x - x‖ = _
  rw [n, mul_div_assoc, sqrt_mul (Nat.cast_nonneg D)]; ring

/-- The chain. -/
noncomputable def P (σ2 b : ℝ) : Kernel Eu Eu := mh refl (pen Set.univ (sd σ2 b) fun _ => 0)
  (measurable_pen MeasurableSet.univ (measurable_sd σ2 b) measurable_const)

instance : IsMarkovKernel (P (D := D) σ2 b) := isMarkov_mh (pen_le_one _)

/-- The acceptance probability. -/
noncomputable def acp (D : ℕ) (σ2 b : ℝ) : ℝ := 2 * Tuning.Phi (-√(D * σ2 / b))

theorem acp_pos : 0 < acp D σ2 b := mul_pos two_pos (Tuning.Phi_pos _)

theorem acp_lt (hD : 0 < D) (σ0 : 0 < σ2) (b0 : 0 < b) : acp D σ2 b < 1 := by
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have := Tuning.Phi_strictMono (show -√(D * σ2 / b) < 0 by rw [neg_lt_zero]; positivity)
  rw [Phi_zero] at this
  unfold acp; linarith

theorem pen_pair (σ0 : 0 < σ2) (b0 : 0 < b) {x : Eu} (hx : ‖x‖ ^ 2 = D) :
    pen Set.univ (sd σ2 b) (fun _ => 0) (x, -x) = ENNReal.ofReal (acp D σ2 b) := by
  rw [pen, Set.indicator_univ, accN_zero, sd_pair σ0 b0 hx, acp]
  congr 3; ring

theorem P_apply (σ0 : 0 < σ2) (b0 : 0 < b) {x : Eu} (hx : ‖x‖ ^ 2 = D) : P σ2 b x =
    ENNReal.ofReal (acp D σ2 b) • Measure.dirac (-x) + (1 - ENNReal.ofReal (acp D σ2 b)) • Measure.dirac x := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have m : Measurable fun y : Eu => pen Set.univ (sd σ2 b) (fun _ => 0) (x, y) * g y +
      (1 - pen Set.univ (sd σ2 b) (fun _ => 0) (x, y)) * g x := by
    have := (measurable_pen MeasurableSet.univ (measurable_sd (D := D) σ2 b) (measurable_const (a := (0 : ℝ)))).comp
      (measurable_prodMk_left (x := x))
    exact (this.mul hg).add ((measurable_const.sub this).mul_const _)
  have k : ∫⁻ y, (pen Set.univ (sd σ2 b) (fun _ => 0) (x, y) * g y + (1 - pen Set.univ (sd σ2 b) (fun _ => 0) (x, y)) * g x) ∂refl x =
      _ := Kernel.lintegral_deterministic' measurable_neg m
  rw [P, lintegral_mh (pen_le_one _) x hg, k, pen_pair σ0 b0 hx, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hg, lintegral_dirac' _ hg]
  rfl

/-- `(P f)(x) = (1 - 2a) f(x)` for every coordinate `f`. -/
theorem eigenvalue (hD : 0 < D) (σ0 : 0 < σ2) (b0 : 0 < b) (i : Fin D) :
    ∀ᵐ x ∂(two : Measure Eu), ∫ z, z i ∂P σ2 b x = (1 - 2 * acp D σ2 b) * x i := by
  have a0 := acp_pos (D := D) (σ2 := σ2) (b := b)
  have a1 := acp_lt hD σ0 b0
  have key : ∀ x : Eu, ‖x‖ ^ 2 = D → ∫ z, z i ∂P σ2 b x = (1 - 2 * acp D σ2 b) * x i := fun x hx => by
    have t1 : (1 : ℝ≥0∞) - ENNReal.ofReal (acp D σ2 b) = ENNReal.ofReal (1 - acp D σ2 b) := by
      rw [ENNReal.ofReal_sub _ a0.le, ENNReal.ofReal_one]
    rw [P_apply σ0 b0 hx, t1, integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure, integral_dirac,
      integral_dirac, ENNReal.toReal_ofReal a0.le, ENNReal.toReal_ofReal (by linarith)]
    simp only [PiLp.neg_apply, smul_eq_mul]; ring
  exact ae_two (key e1 norm_e1) (key (-e1) (by rw [norm_neg, norm_e1]))

theorem reversible (σ0 : 0 < σ2) (b0 : 0 < b) : (P (D := D) σ2 b).IsReversible two :=
  reversible_on (hA := measurable_pen MeasurableSet.univ (measurable_sd σ2 b) measurable_const) MeasurableSet.univ flip
    (pen_le_one _) (fun _ hz => absurd (Set.mem_univ _) hz) (pen_balance (fun _ => Iff.rfl) (fun _ => neg_zero.symm) (sd_swap σ2 b))

theorem memLp_coord (i : Fin D) : MemLp (fun x : Eu => x i) 2 two := by
  have m : AEStronglyMeasurable (fun x : Eu => x i) two := Measurable.aestronglyMeasurable (by fun_prop)
  refine MemLp.of_bound m 1 (ae_two ?_ ?_) <;> simp [e1_apply]

theorem var_coord (i : Fin D) : Var[fun x : Eu => x i; two] = 1 := by
  rw [variance_eq_integral (memLp_coord i).aestronglyMeasurable.aemeasurable, integral_two, integral_two]
  simp [e1_apply]

/-- The jump and the asymptotic variance of every coordinate. -/
theorem jump_avar (hD : 0 < D) (σ0 : 0 < σ2) (b0 : 0 < b) (i : Fin D) :
    ejump (P σ2 b) two i = ENNReal.ofReal (4 * acp D σ2 b) ∧
      Tendsto (fun n : ℕ => Var[fun ω : ℕ → Eu => ∑ k ∈ range n, ω k i; pathLaw (P σ2 b) two] / n) atTop
        (𝓝 ((1 - acp D σ2 b) / acp D σ2 b)) := by
  have a0 := acp_pos (D := D) (σ2 := σ2) (b := b)
  have a1 := acp_lt hD σ0 b0
  have inv : (P (D := D) σ2 b).Invariant two := (reversible σ0 b0).invariant
  have hm : ∫ x : Eu, x i ∂two = 0 := by rw [integral_two]; simp
  obtain ⟨J, T, -⟩ := eigen (exists_chain (P σ2 b) two) inv (memLp_coord i) hm
    (l := 1 - 2 * acp D σ2 b) (abs_lt.mpr ⟨by linarith, by linarith⟩) (eigenvalue hD σ0 b0 i)
  rw [var_coord] at J T
  constructor
  · have L : MemLp (fun z : Eu × Eu => z.2 i - z.1 i) 2 (two ⊗ₘ P σ2 b) :=
      ((memLp_coord i).comp_measurePreserving (ReversibleChain.mp_snd inv)).sub
        ((memLp_coord i).comp_measurePreserving ReversibleChain.mp_fst)
    rw [ejump, ← ofReal_integral_eq_lintegral_ofReal L.integrable_sq (.of_forall fun _ => sq_nonneg _), J]
    congr 1; ring
  · have e : 1 * (1 + (1 - 2 * acp D σ2 b)) / (1 - (1 - 2 * acp D σ2 b)) = (1 - acp D σ2 b) / acp D σ2 b := by
      field_simp; ring
    rw [e] at T; exact T

/-- `AnyProposal.penalty` applies to this chain, and its conclusion is an inequality between explicit numbers. -/
theorem penalty_applies (hD : 0 < D) (σ0 : 0 < σ2) (b0 : 0 < b) :
    ∃ w κ : ℝ, 0 < w ∧ 4 * Tuning.Phi (-w / 2) = w * Tuning.phi (w / 2) ∧ κ = 2 * w ^ 2 * Tuning.Phi (-w / 2) ∧ 0 < κ ∧
      4 * acp D σ2 b ≤ κ * b / (D * σ2) ∧ (4 - 4 * acp D σ2 b) * (D * σ2) / κ ≤ (1 - acp D σ2 b) / acp D σ2 b * b ∧
      4 / κ * (D * σ2) - b ≤ (4 - 4 * acp D σ2 b) * (D * σ2) / κ := by
  have a0 := acp_pos (D := D) (σ2 := σ2) (b := b)
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨w, κ, w0, hw, hκ, κ0, -, H⟩ := penalty (μ := two) (q := (refl : Kernel Eu Eu)) MeasurableSet.univ (fun _ => Iff.rfl) flip
    (measurable_sd σ2 b) (sd_swap σ2 b) (B := fun _ => b) measurable_const (fun _ => b0.le) (integrable_const _) σ0 (sd_sq σ0 b0)
  have J := fun i => (jump_avar (D := D) hD σ0 b0 i).1
  have mb : ∫ _, b ∂(two ⊗ₘ (refl : Kernel Eu Eu)) = b := by simp
  rw [mb] at H
  obtain ⟨h1, h2⟩ := H ⟨0, hD⟩ fun j => ((J _).trans (J j).symm).le
  have h3 := h2 (var_coord _) (exists_chain (P σ2 b) two) (jump_avar hD σ0 b0 _).2
  have eJ : (ejump (P σ2 b) two ⟨0, hD⟩).toReal = 4 * acp D σ2 b := by rw [J, ENNReal.toReal_ofReal (by positivity)]
  change 0 < (ejump (P σ2 b) two ⟨0, hD⟩).toReal ∧ (4 - (ejump (P σ2 b) two ⟨0, hD⟩).toReal) * _ / _ ≤ _ ∧
    _ ≤ (4 - (ejump (P σ2 b) two ⟨0, hD⟩).toReal) * _ / _ at h3
  rw [eJ] at h3
  change ejump (P σ2 b) two ⟨0, hD⟩ ≤ _ at h1
  rw [J] at h1
  exact ⟨w, κ, w0, hw, hκ, κ0, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1, h3.2.1, h3.2.2⟩

/-- At `S = S*`, that is `b = 4Dσ₁²/S*²`, both bounds of `AnyProposal.penalty` are equalities, for every `D ≥ 1`. -/
theorem attained (hD : 0 < D) (σ0 : 0 < σ2) {w : ℝ} (w0 : 0 < w) (hb : b = 4 * (D * σ2) / w ^ 2) :
    acp D σ2 b = 2 * Tuning.Phi (-w / 2) ∧ 4 * acp D σ2 b = 2 * w ^ 2 * Tuning.Phi (-w / 2) * b / (D * σ2) ∧
      (4 - 4 * acp D σ2 b) * (D * σ2) / (2 * w ^ 2 * Tuning.Phi (-w / 2)) = (1 - acp D σ2 b) / acp D σ2 b * b := by
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have p0 := Tuning.Phi_pos (-w / 2)
  have e : acp D σ2 b = 2 * Tuning.Phi (-w / 2) := by
    have : D * σ2 / b = (w / 2) ^ 2 := by rw [hb]; field_simp; ring
    rw [acp, this, sqrt_sq (by positivity)]; congr 2; ring
  refine ⟨e, ?_, ?_⟩ <;> rw [e, hb] <;> field_simp <;> ring

/-! ### The rule of the penalty test as a balanced rule -/

/-- `a_s(y) = min {1, e^{-y - s²/2}}`, as a function of `s²` and `y`. -/
noncomputable def rule (v : ℝ≥0) (y : ℝ) : ℝ := min 1 (exp (-(y + v / 2)))

theorem acc_rule (v : ℝ≥0) (w : ℝ) : AnyRule.acc (rule v) v w = (Penalty.accN (NNReal.sqrt v) w).toReal := by
  have m : Measurable (rule v) := by unfold rule; fun_prop
  have l : Measurable fun ξ : ℝ => w + √(v : ℝ) * ξ := by fun_prop
  have m' : Measurable fun ξ : ℝ => rule v (w + √(v : ℝ) * ξ) := m.comp l
  have p : 0 ≤ᵐ[gaussianReal 0 1] fun ξ : ℝ => rule v (w + √(v : ℝ) * ξ) := .of_forall fun _ => le_min zero_le_one (exp_pos _).le
  rw [acc_eq _ v w m, Penalty.accN, integral_eq_lintegral_of_nonneg_ae p m'.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun ξ => ?_
  rw [Penalty.m, rule, Real.coe_sqrt, sq_sqrt v.coe_nonneg]
  congr 4; ring

/-- The rule of the penalty test satisfies detailed balance on average, as `AnyProposal.any_rule` assumes. -/
theorem rule_balance (v : ℝ≥0) (w : ℝ) : AnyRule.acc (rule v) v w = exp (-w) * AnyRule.acc (rule v) v (-w) := by
  rw [acc_rule, acc_rule, ← accN_balance (NNReal.sqrt v) w, ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le, mul_comm]

section

variable {X : Type*} [MeasurableSpace X] {s : X × X → ℝ≥0}

theorem measurable_rule_sq (hs : Measurable s) : Measurable (Function.uncurry fun z => rule (s z ^ 2)) := by
  unfold Function.uncurry rule; fun_prop

omit [MeasurableSpace X] in
/-- The penalty test is the case of the rule `rule`. -/
theorem rul_rule (T : Set (X × X)) (s : X × X → ℝ≥0) (Λ : X × X → ℝ) :
    rul T (fun z => rule (s z ^ 2)) (fun z => s z ^ 2) Λ = pen T s Λ := by
  refine congrArg T.indicator (funext fun z => ?_)
  rw [acc_rule, NNReal.sqrt_sq, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (accN_le_one _ _))]

omit [MeasurableSpace X] in
theorem rule_sq_balance (hs : ∀ z, s z.swap = s z) (z : X × X) (w : ℝ) : AnyRule.acc (rule (s z ^ 2)) (s z ^ 2) w =
    exp (-w) * AnyRule.acc (rule (s z.swap ^ 2)) (s z ^ 2) (-w) := by rw [hs]; exact rule_balance _ w

end

/-- `AnyProposal.any_rule` applies to the same chain. -/
theorem any_rule_applies (hD : 0 < D) (σ0 : 0 < σ2) (b0 : 0 < b) :
    4 * acp D σ2 b ≤ 4 / 3.01 * b / (D * σ2) ∧ 3.01 * (D * σ2) - b ≤ (1 - acp D σ2 b) / acp D σ2 b * b := by
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have ms := measurable_sd (D := D) σ2 b
  have J := fun i => (jump_avar (D := D) hD σ0 b0 i).1
  have mb : ∫ _, b ∂(two ⊗ₘ (refl : Kernel Eu Eu)) = b := by simp
  have eP : mh (refl : Kernel Eu Eu) _ (measurable_rul MeasurableSet.univ (measurable_rule_sq ms) (ms.pow_const 2)
      (measurable_const (a := (0 : ℝ)))) = P σ2 b := mh_congr (rul_rule _ _ _)
  have H := any_rule (μ := two) (q := (refl : Kernel Eu Eu)) MeasurableSet.univ (fun _ => Iff.rfl) flip (ms.pow_const 2)
    (fun z => by rw [sd_swap]) (B := fun _ => b) measurable_const (fun _ => b0.le) (integrable_const _) σ0
    (fun z => by rw [NNReal.coe_pow]; exact sd_sq σ0 b0 z) (measurable_rule_sq ms) (fun _ _ => le_min zero_le_one (exp_pos _).le)
    (fun _ _ => min_le_left _ _) (fun z _ _ => rule_sq_balance (sd_swap σ2 b) z) (i := ⟨0, hD⟩)
  rw [mb, eP] at H
  obtain ⟨-, h1, h2⟩ := H fun j => ((J _).trans (J j).symm).le
  rw [J] at h1
  have B0 : 0 ≤ 4 / 3.01 * b / (D * σ2) := by positivity
  exact ⟨(ENNReal.ofReal_le_ofReal_iff B0).mp h1, h2 (var_coord _) (exists_chain (P σ2 b) two) (jump_avar hD σ0 b0 _).2⟩

end RTS.ExPenalty
