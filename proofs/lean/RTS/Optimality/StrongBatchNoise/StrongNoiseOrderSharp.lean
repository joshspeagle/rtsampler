import RTS.Optimality.PositionCovariance.IsotropicErrors
import RTS.Optimality.PositionCovariance.PositionCovBias
import RTS.Optimality.PositionCovariance.PositionCovExistence
import RTS.Accuracy.BiasSize.BiasCoefficientAlgorithm
import RTS.Directional.MiniBatchBias.LogisticRegressionBias

/-!
# The order `√h` of the bias is attained (paper: `thm:strong-general`)

The target is the standard Gaussian on the line, `f x = x³`, and the errors of the scores are `2` and `-1/2` with the probabilities
`1/5` and `4/5`. They have mean zero, variance one and the third moment `3/2`. The solution `phi` of the Poisson equation is a cubic
polynomial with `∂_v³ phi = -4 / (1 + 2 γ²)`, so the coefficient of `√h` in `CovaBias.algo_lead` is not zero. `value` gives the bias
up to `O(h)`, and `sharp` concludes that it is at least a multiple of `√h`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.StrnSharp

open StepExpansion StepBias ChainStep ChainGenerator ChainBounds MinibatchTheorem BiasTerm BatchVar GrowData StrnExpand StrnAlgo
  StrnThird ExplGrad
open CutSharp (BD pp law_batch)
open GaussIBP (SC_linear slow_sq)

/-! ### The solution of the Poisson equation -/

/-- The third coefficient of the solution. -/
noncomputable def dd (γ : ℝ) : ℝ := -2 / (3 * (1 + 2 * γ ^ 2))

/-- The solution of the Poisson equation for `x³` and the standard Gaussian. -/
noncomputable def phi (γ : ℝ) (z : ℝ × ℝ) : ℝ :=
  (6 * γ * dd γ - γ) / 3 * z.1 ^ 3 + -1 * (z.1 ^ 2 * z.2) + 3 * γ * dd γ * (z.1 * z.2 ^ 2) + dd γ * z.2 ^ 3 +
    (6 * γ ^ 3 * dd γ - 6 * γ * dd γ) * z.1 + 6 * γ ^ 2 * dd γ * z.2

/-- Its first derivative in the velocity. -/
noncomputable def phi₁ (γ : ℝ) (z : ℝ × ℝ) : ℝ :=
  -1 * z.1 ^ 2 + 6 * γ * dd γ * (z.1 * z.2) + 3 * dd γ * z.2 ^ 2 + 6 * γ ^ 2 * dd γ

/-- Its second derivative in the velocity. -/
noncomputable def phi₂ (γ : ℝ) (z : ℝ × ℝ) : ℝ := 6 * γ * dd γ * z.1 + 6 * dd γ * z.2

theorem dd_eq (γ : ℝ) : 3 * (1 + 2 * γ ^ 2) * dd γ = -2 := by
  have : 1 + 2 * γ ^ 2 ≠ 0 := by positivity
  unfold dd; field_simp

theorem dd_neg (γ : ℝ) : dd γ < 0 := by
  unfold dd; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

theorem d0 (γ : ℝ) (z : ℝ × ℝ) (p q : ℝ) : fderiv ℝ (phi γ) z (p, q) = ((6 * γ * dd γ - γ) * z.1 ^ 2 - 2 * (z.1 * z.2) +
    3 * γ * dd γ * z.2 ^ 2 + (6 * γ ^ 3 * dd γ - 6 * γ * dd γ)) * p + phi₁ γ z * q := by
  have x : HasFDerivAt (fun y : ℝ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have v : HasFDerivAt (fun y : ℝ × ℝ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have H := (((((x.pow 3).const_mul ((6 * γ * dd γ - γ) / 3)).add (((x.pow 2).mul v).const_mul (-1))).add
    ((x.mul (v.pow 2)).const_mul (3 * γ * dd γ))).add ((v.pow 3).const_mul (dd γ))).add
    (x.const_mul (6 * γ ^ 3 * dd γ - 6 * γ * dd γ)) |>.add (v.const_mul (6 * γ ^ 2 * dd γ))
  have H' : HasFDerivAt (phi γ) _ z := H
  rw [H'.fderiv, phi₁]
  simp
  ring

theorem d1 (γ : ℝ) (z : ℝ × ℝ) (p q : ℝ) : fderiv ℝ (phi₁ γ) z (p, q) =
    (-2 * z.1 + 6 * γ * dd γ * z.2) * p + phi₂ γ z * q := by
  have x : HasFDerivAt (fun y : ℝ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have v : HasFDerivAt (fun y : ℝ × ℝ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have H := ((((x.pow 2).const_mul (-1)).add ((x.mul v).const_mul (6 * γ * dd γ))).add ((v.pow 2).const_mul (3 * dd γ))).add_const
    (6 * γ ^ 2 * dd γ)
  have H' : HasFDerivAt (phi₁ γ) _ z := H
  rw [H'.fderiv, phi₂]
  simp
  ring

theorem d2 (γ : ℝ) (z : ℝ × ℝ) (p q : ℝ) : fderiv ℝ (phi₂ γ) z (p, q) = 6 * γ * dd γ * p + 6 * dd γ * q := by
  have x : HasFDerivAt (fun y : ℝ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have v : HasFDerivAt (fun y : ℝ × ℝ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have H' : HasFDerivAt (phi₂ γ) _ z := (x.const_mul (6 * γ * dd γ)).add (v.const_mul (6 * dd γ))
  rw [H'.fderiv]
  simp

theorem smooth₀ (γ : ℝ) : ContDiff ℝ ∞ (phi γ) := by unfold phi; fun_prop
theorem smooth₁ (γ : ℝ) : ContDiff ℝ ∞ (phi₁ γ) := by unfold phi₁; fun_prop
theorem smooth₂ (γ : ℝ) : ContDiff ℝ ∞ (phi₂ γ) := by unfold phi₂; fun_prop

/-- The Laplacian on the line. -/
theorem lap (γ : ℝ) (z : ℝ × ℝ) : lapV (phi γ) z = phi₂ γ z := by
  have dF : DifferentiableAt ℝ (fderiv ℝ (phi γ)) z :=
    (((smooth₀ γ).fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  have a : ∀ e : ℝ, fderiv ℝ (fderiv ℝ (phi γ)) z (0, e) (0, e) = e ^ 2 * phi₂ γ z := fun e => by
    have k : fderiv ℝ (fun y => fderiv ℝ (phi γ) y (0, e)) z (0, e) = fderiv ℝ (fderiv ℝ (phi γ)) z (0, e) (0, e) := by
      rw [fderiv_clm_apply dF (differentiableAt_const _)]; simp
    have g : (fun y => fderiv ℝ (phi γ) y (0, e)) = fun y => e * phi₁ γ y := funext fun y => by rw [d0]; ring
    rw [← k, g, fderiv_const_mul ((smooth₁ γ).differentiable (by simp)).differentiableAt, _root_.smul_apply, d1, smul_eq_mul]; ring
  unfold lapV
  simp only [a]
  rw [← sum_mul]
  have := ExplAlgo.normsq_sum (1 : ℝ)
  have b : ∑ i, stdOrthonormalBasis ℝ ℝ i ^ 2 = 1 := by
    rw [show (1 : ℝ) = ‖(1 : ℝ)‖ ^ 2 by simp, this]
    exact sum_congr rfl fun i _ => by simp
  rw [b, one_mul]

/-- **The Poisson equation.** -/
theorem poisson (γ : ℝ) (z : ℝ × ℝ) : gen (fun x : ℝ => -x) γ (phi γ) z = z.1 ^ 3 := by
  have e := dd_eq γ
  rw [gen, lap, d0, phi₁, phi₂]
  simp only [smul_eq_mul]
  linear_combination (-(z.1 * z.2 ^ 2)) * e

/-! ### Test functions -/

local notation "Nq" => (fun z : ℝ × ℝ => ‖z‖ ^ 2)

theorem n0 : ∀ z : ℝ × ℝ, 0 ≤ Nq z := fun _ => sq_nonneg _

theorem scx : SC Nq fun z : ℝ × ℝ => z.1 := ExplSize.SC_fst

theorem scv : SC Nq fun z : ℝ × ℝ => z.2 :=
  SC_linear n0 (ContinuousLinearMap.snd ℝ ℝ ℝ) (slow_sq (C := 1) n0 zero_le_one fun z => by
    change ‖z.2‖ ^ 2 ≤ 1 * (1 + ‖z‖ ^ 2)
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) 2
    linarith)

theorem test_cube : Test Nq {0} fun z : ℝ × ℝ => z.1 ^ 3 := by
  refine ⟨cast (congrArg (SC Nq) (funext fun z => ?_)) (SC_mul n0 scx (SC_mul n0 scx scx)), fun g hg z => ?_⟩
  · ring
  · rw [Set.mem_singleton_iff.mp hg]; simp

theorem test_phi (γ : ℝ) : Test Nq {0} (phi γ) := by
  refine ⟨cast (congrArg (SC Nq) (funext fun z => ?_))
    ((((((SC_mul n0 scx (SC_mul n0 scx scx)).smul ((6 * γ * dd γ - γ) / 3)).add ((SC_mul n0 (SC_mul n0 scx scx) scv).smul (-1))).add
      ((SC_mul n0 scx (SC_mul n0 scv scv)).smul (3 * γ * dd γ))).add ((SC_mul n0 scv (SC_mul n0 scv scv)).smul (dd γ))).add
      (scx.smul (6 * γ ^ 3 * dd γ - 6 * γ * dd γ)) |>.add (scv.smul (6 * γ ^ 2 * dd γ))), fun g hg z => ?_⟩
  · simp only [phi, smul_eq_mul]; ring
  · rw [Set.mem_singleton_iff.mp hg]; exact congrArg (phi γ) (add_zero z)

/-! ### The errors of the scores -/

/-- The probabilities `1/5` and `4/5`. -/
noncomputable def wb (i : Bool) : ℝ := if i then 1 / 5 else 4 / 5

/-- The errors `2` and `-1/2`. -/
noncomputable def xb (i : Bool) (_ : ℝ) : ℝ := if i then 2 else -(1 / 2)

/-- The third derivative of the solution along the errors is a constant. -/
theorem cub_phi (γ : ℝ) (z : ℝ × ℝ) : cub wb xb (phi γ) z = 9 * dd γ := by
  have a1 : ∀ i, along (nf xb i) (phi γ) = fun y => xb i 0 * phi₁ γ y := fun i => funext fun y => by
    change fderiv ℝ (phi γ) y (0, xb i 0) = _; rw [d0]; ring
  have a2 : ∀ i, along (nf xb i) (phi₁ γ) = fun y => xb i 0 * phi₂ γ y := fun i => funext fun y => by
    change fderiv ℝ (phi₁ γ) y (0, xb i 0) = _; rw [d1]; ring
  have a3 : ∀ i y, along (nf xb i) (phi₂ γ) y = xb i 0 * (6 * dd γ) := fun i y => by
    change fderiv ℝ (phi₂ γ) y (0, xb i 0) = _; rw [d2]; ring
  have t : ∀ i, along (nf xb i) (along (nf xb i) (along (nf xb i) (phi γ))) z = xb i 0 ^ 3 * (6 * dd γ) := fun i => by
    have b : along (nf xb i) (along (nf xb i) (phi γ)) = fun y => xb i 0 * (xb i 0 * phi₂ γ y) := funext fun y => by
      rw [a1, along_mul _ _ (smooth₁ γ), a2]
    rw [b, along_mul _ _ (contDiff_const.mul (smooth₂ γ)), along_mul _ _ (smooth₂ γ), a3]; ring
  simp only [cub, t, Fintype.sum_bool, wb, xb, if_true, Bool.false_eq_true, if_false]
  ring

/-- The mean of an odd function under the standard Gaussian. -/
theorem mean_cube : ∫ x : ℝ, x ^ 3 ∂volume.tilted (fun x : ℝ => -(x ^ 2 / 2)) = 0 := by
  rw [integral_tilted]
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun x => (exp (-(x ^ 2 / 2)) / ∫ x : ℝ, exp (-(x ^ 2 / 2))) • x ^ 3 := ⟨_, rfl⟩
  have o : ∀ x, F (-x) = -F x := fun x => by rw [hF]; simp only [smul_eq_mul, neg_sq]; ring
  have i := integral_neg_eq_self F volume
  simp only [o] at i
  rw [integral_neg, hF] at i
  linarith

variable {J : Type*} [Fintype J] [DecidableEq J] {κ γr γn : ℝ}

variable (J) in
/-- The stationary laws of the chain for the standard Gaussian on the line, with the errors `2` and `-1/2` of the scores. -/
def Law (ν : Measure ((J → Bool) × (J → Bool))) (κ γr γn h : ℝ) (μ : Measure (ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ Stat {0} (Pk (fun x => -x) (nB (J := J) (loud J γn xb h)) ν (KB κ fun _ => loud J γn xb h) γr h) μ

/-- **The bias of `x³`** for this target and these errors is `- 2 (2 γn)^(3/2) / (√B (1 + 2 γ²)) √h + O(h)` with `B = 2 |J|` and
`γ = γr + γn`. Stationary laws exist. -/
theorem value (g1 : 0 ≤ γr) (g2 : 0 < γn) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) :
    ∃ (ν : Measure ((J → Bool) × (J → Bool))) (_ : IsProbabilityMeasure ν), (∀ b, ν.real {b} = pp (pr wb) b) ∧
      ∃ h₂, 0 < h₂ ∧ ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → (∃ μ, Law J ν κ γr γn h μ) ∧ ∀ μ, Law J ν κ γr γn h μ →
        |∫ z, z.1 ^ 3 ∂μ - ∫ x, x ^ 3 ∂(volume.tilted fun x : ℝ => -(x ^ 2 / 2)) +
          √h * (2 * (2 * γn * √(2 * γn)) / (√(2 * Fintype.card J) * (1 + 2 * (γr + γn) ^ 2)))| ≤ C * h := by
  have w0 : ∀ i, 0 ≤ wb i := fun i => by unfold wb; split_ifs <;> norm_num
  have w1 : ∑ i, wb i = 1 := by simp only [Fintype.sum_bool, wb, if_true, Bool.false_eq_true, if_false]; norm_num
  have m0 : ∀ x, ∑ i, wb i • xb i x = 0 := fun x => by
    simp only [Fintype.sum_bool, wb, xb, if_true, Bool.false_eq_true, if_false, smul_eq_mul]; norm_num
  have iso : ∀ x e, ∑ i, wb i • ⟪xb i x, e⟫ • xb i x = e := fun x e => by
    simp only [Fintype.sum_bool, wb, xb, if_true, Bool.false_eq_true, if_false, smul_eq_mul, RCLike.inner_apply, conj_trivial]; ring
  have bd : ∀ i, BD (xb i) := fun i => BD.const _
  have pr1 : ∑ β : J → Bool, pr wb β = 1 := pr_sum w1
  obtain ⟨ν, hν, hb⟩ := law_batch (μ := fun b : (J → Bool) × (J → Bool) => pp (pr wb) b)
    (fun b => mul_nonneg (prod_nonneg fun j _ => w0 (b.1 j)) (prod_nonneg fun j _ => w0 (b.2 j)))
    (by simp only [pp, Fintype.sum_prod_type, ← mul_sum, pr1, mul_one])
  refine ⟨ν, hν, hb, ?_⟩
  -- the target
  have hU : ContDiff ℝ ∞ fun x : ℝ => x ^ 2 / 2 := by fun_prop
  have gr : ∀ x w : ℝ, fderiv ℝ (fun x : ℝ => x ^ 2 / 2) x w = -⟪(fun x : ℝ => -x) x, w⟫ := fun x w => by
    have : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by simpa using ((hasDerivAt_id x).pow 2).div_const 2
    rw [this.hasFDerivAt.fderiv]
    simp [RCLike.inner_apply]
  obtain ⟨S, hs⟩ := LogisticBias.force (E := ℝ) (BD.const (0 : ℝ)) 1
  have hs' : Force (fun x : ℝ => -x) S := by simpa using hs
  have inw : ∀ x : ℝ, ⟪x, (fun x : ℝ => -x) x⟫ ≤ -1 * ‖x‖ ^ 2 + 0 := fun x => by
    simp [RCLike.inner_apply, sq]
  have e : ∀ z : ℝ × ℝ, gen (fun x : ℝ => -x) (γr + γn) (phi (γr + γn)) z =
      z.1 ^ 3 - ∫ x, x ^ 3 ∂volume.tilted fun x : ℝ => -(x ^ 2 / 2) := fun z => by rw [poisson, mean_cube, sub_zero]
  have gb : ∀ x : ℝ, |x ^ 3| ≤ 1 * (1 + ‖x‖ ^ 2) ^ 2 := fun x => by
    rw [abs_pow, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|x| - 1), abs_nonneg x, sq_nonneg (|x| * (|x| - 1)), sq_nonneg |x|]
  have g0 : 0 < γr + γn := by linarith
  have lo := fun x a => (CovaInst.quad_iso (γr := γr) (γn := γn) iso x a).ge
  obtain ⟨h₁, h10, EX⟩ := CovaStat.exists_law (J := J) g1 g2 hU gr hs' one_pos inw κ0 hN w0 w1 bd m0 g0 lo hb
  obtain ⟨h₂, h20, C, C0, H⟩ := CovaBias.algo_lead (J := J) (f := fun x : ℝ => x ^ 3) g1 g2 hU gr hs' one_pos inw κ0 hN w0 w1 bd m0 g0 lo hb
    (CovaInst.solv_iso g0 hU gr hs' one_pos inw iso) test_cube gb (test_phi (γr + γn)) fun z => by rw [CovaInst.gen_iso iso (test_phi _), e]
  simp only [cub_phi] at H
  have pb : IsProbabilityMeasure (volume.tilted fun x : ℝ => -(x ^ 2 / 2)) := by
    refine isProbabilityMeasure_tilted ?_
    have := integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    exact this.congr (.of_forall fun x => by beta_reduce; congr 1; ring)
  refine ⟨min h₁ h₂, by positivity, C, C0, fun h k0 k1 => ⟨EX h k0 (k1.trans (min_le_left _ _)), fun μ hμ => ?_⟩⟩
  have := H h k0 (k1.trans (min_le_right _ _)) μ hμ.1 hμ.2
  rw [integral_const, probReal_univ, one_smul] at this
  refine (le_of_eq ?_).trans this
  have N0 : (0 : ℝ) < Fintype.card J := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this
  have B0 : √(2 * (Fintype.card J : ℝ)) ≠ 0 := by positivity
  have c0 : 1 + 2 * (γr + γn) ^ 2 ≠ 0 := by positivity
  rw [← sub_neg_eq_add]
  congr 2
  rw [dd]; field_simp; ring

/-- **The bias is at least a multiple of `√h`**: the condition on the third moments in the second part of the theorem cannot be
dropped. -/
theorem sharp (g1 : 0 ≤ γr) (g2 : 0 < γn) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) :
    ∃ (ν : Measure ((J → Bool) × (J → Bool))) (_ : IsProbabilityMeasure ν), (∀ b, ν.real {b} = pp (pr wb) b) ∧
      ∃ c₀, 0 < c₀ ∧ ∃ h₂, 0 < h₂ ∧ ∀ h, 0 < h → h ≤ h₂ → (∃ μ, Law J ν κ γr γn h μ) ∧ ∀ μ, Law J ν κ γr γn h μ →
        c₀ * √h ≤ |∫ z, z.1 ^ 3 ∂μ - ∫ x, x ^ 3 ∂volume.tilted fun x : ℝ => -(x ^ 2 / 2)| := by
  obtain ⟨ν, hν, hb, h₂, h20, C, C0, H⟩ := value (J := J) g1 g2 κ0 hN
  obtain ⟨b, hb'⟩ : ∃ b, b = 2 * (2 * γn * √(2 * γn)) / (√(2 * Fintype.card J) * (1 + 2 * (γr + γn) ^ 2)) := ⟨_, rfl⟩
  have N0 : (0 : ℝ) < Fintype.card J := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this
  have b0 : 0 < b := by rw [hb']; positivity
  refine ⟨ν, hν, hb, b / 2, by positivity, min h₂ ((b / 2 / (C + 1)) ^ 2), by positivity, fun h k0 k1 =>
    ⟨(H h k0 (k1.trans (min_le_left _ _))).1, fun μ hμ => ?_⟩⟩
  have := (H h k0 (k1.trans (min_le_left _ _))).2 μ hμ
  rw [← hb'] at this
  have s0 : 0 < √h := sqrt_pos.mpr k0
  have s1 : √h * (C + 1) ≤ b / 2 := by
    have p : 0 ≤ b / 2 / (C + 1) := by positivity
    have : √h ≤ b / 2 / (C + 1) := by rw [← sqrt_sq p]; exact sqrt_le_sqrt (k1.trans (min_le_right _ _))
    exact (le_div_iff₀ (by positivity)).mp this
  have s2 : C * h ≤ b / 2 * √h := by
    calc C * h ≤ (C + 1) * h := by gcongr; linarith
      _ = (C + 1) * (√h * √h) := by rw [mul_self_sqrt k0.le]
      _ = √h * (C + 1) * √h := by ring
      _ ≤ _ := by gcongr
  have a := (abs_le.mp this).2
  refine le_trans ?_ (neg_le_abs _)
  linarith

end RTS.StrnSharp
