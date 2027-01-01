import RTS.Dynamics.GaussianEnergy.TrajectoryAgainstRotation
import RTS.Dynamics.GaussianEnergy.EnergyErrorLimit

/-!
# Normal moments, a central limit theorem and the energy error of a trajectory (paper: `thm:energy`(iii), for MARTS)
-/

open MeasureTheory ProbabilityTheory Filter Topology Real

namespace RTS.EnergyLaw

open RadialStep Trajectory

/-! ### Moments -/

theorem gaussian_fourth : ∫ x, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : (fun x : ℝ => gaussianPDFReal 0 1 x • x ^ 4) = fun x =>
      (√(2 * π))⁻¹ * (fun y : ℝ => y ^ (4 : ℝ) * exp (-(1 / 2) * y ^ (2 : ℝ))) |x| := by
    funext x
    have h4 : |x| ^ (4 : ℝ) = x ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, Even.pow_abs (by decide)]
    have h2 : |x| ^ (2 : ℝ) = x ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, sq_abs]
    simp only [gaussianPDFReal, smul_eq_mul, h4, h2, NNReal.coe_one, mul_one, sub_zero]
    rw [show -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by ring]; ring
  rw [e, integral_const_mul, integral_comp_abs (f := fun y : ℝ => y ^ (4 : ℝ) *
    exp (-(1 / 2) * y ^ (2 : ℝ))), integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num)
    (by norm_num)]
  have g : Gamma ((4 + 1) / 2) = 3 / 4 * √π := by
    rw [show ((4 : ℝ) + 1) / 2 = (1 / 2 + 1) + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_add_one (by norm_num), Gamma_one_half_eq]; ring
  have p : (1 / 2 : ℝ) ^ (-((4 : ℝ) + 1) / 2) = 4 * √2 := by
    rw [one_div, inv_rpow (by norm_num), ← rpow_neg (by norm_num),
      show -(-((4 : ℝ) + 1) / 2) = 2 + 1 / 2 by norm_num, rpow_add (by norm_num), ← sqrt_eq_rpow]
    norm_num
  rw [g, p, sqrt_mul (by norm_num)]
  have : 0 < √π := sqrt_pos.mpr pi_pos
  field_simp

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

theorem memLp_sq {X : Ω → ℝ} (h : HasLaw X (gaussianReal 0 1) P) :
    MemLp (fun ω => X ω ^ 2) 2 P := by
  have a : MemLp X 4 P := by
    have := memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by norm_num)
    rw [← h.map_eq] at this
    exact (memLp_map_measure_iff (by fun_prop) h.aemeasurable).mp this
  rw [memLp_two_iff_integrable_sq (h.aemeasurable.pow_const 2).aestronglyMeasurable]
  have := a.integrable_norm_pow (p := 4) (by norm_num)
  refine this.congr (.of_forall fun ω => ?_)
  simp only [norm_eq_abs, Even.pow_abs (show Even 4 by decide)]; ring

theorem mean_sq {X : Ω → ℝ} (h : HasLaw X (gaussianReal 0 1) P) : ∫ ω, X ω ^ 2 ∂P = 1 := by
  have a := h.integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)
  have v := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral aemeasurable_id] at v
  simp only [id, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at v
  exact a.trans v

theorem var_sq {X : Ω → ℝ} (h : HasLaw X (gaussianReal 0 1) P) : Var[fun ω => X ω ^ 2; P] = 2 := by
  have a := h.integral_comp (f := fun x : ℝ => x ^ 4) (by fun_prop)
  rw [variance_eq_sub (memLp_sq h), mean_sq h]
  have e : ∫ ω, ((fun ω => X ω ^ 2) ^ 2) ω ∂P = 3 := by
    rw [← gaussian_fourth, ← a]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [Pi.pow_apply, Function.comp]; ring
  rw [e]; norm_num

/-! ### The central limit theorem -/

variable {X : ℕ → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (hi : iIndepFun X P)
include hX

include hi

omit hX hi in
/-- The central limit theorem for independent, identically distributed `Y_k` of mean 1 and
variance 2. -/
theorem clt_two {Y : ℕ → Ω → ℝ} (h2 : MemLp (Y 0) 2 P) (hm : ∫ ω, Y 0 ω ∂P = 1)
    (hv : Var[Y 0; P] = 2) (hYi : iIndepFun Y P) (hid : ∀ k, IdentDistrib (Y k) (Y 0) P P) :
    TendstoInDistribution (fun (n : ℕ) ω => (∑ k ∈ Finset.range n, Y k ω - n) / √(2 * n)) atTop
      (id : ℝ → ℝ) (fun _ => P) (gaussianReal 0 1) := by
  have hY : HasLaw (fun x : ℝ => √2 * x) (gaussianReal 0 Var[Y 0; P].toNNReal)
      (gaussianReal 0 1) := by
    have := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (√2)
    have e : gaussianReal 0 Var[Y 0; P].toNNReal =
        gaussianReal (√2 * 0) (.mk (√2 ^ 2) (sq_nonneg _) * 1) := by
      rw [hv]
      congr 1
      · simp
      · ext; simp
    rw [e]; exact this
  have clt := tendstoInDistribution_inv_sqrt_mul_sum_sub hY h2 hYi hid
  rw [hm] at clt
  have c2 := clt.continuous_comp (g := fun x => (√2)⁻¹ * x) (by fun_prop)
  have h2 : √2 ≠ 0 := by positivity
  have hZ : ((fun x => (√2)⁻¹ * x) ∘ fun x : ℝ => √2 * x) = id := by
    funext x; simp [Function.comp, h2]
  rw [hZ] at c2
  convert c2 using 1
  funext n ω
  simp only [Function.comp, mul_one]
  rw [sqrt_mul (by norm_num), div_eq_inv_mul, mul_inv, mul_assoc]

end

/-! ### The energy error of a trajectory -/

/-- `t = D^{-1/8}` with `D = n + 1`. -/
noncomputable def tt (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(1 / 8) : ℝ)

theorem tt_pos (n : ℕ) : 0 < tt n := by unfold tt; positivity

theorem tt_pow (n : ℕ) : tt n ^ 8 = 1 / ((n : ℝ) + 1) := by
  rw [tt, ← rpow_natCast, ← rpow_mul (by positivity)]
  norm_num [rpow_neg_one]

theorem nn_tt (n : ℕ) : nn (tt n) = n := by rw [nn, tt_pow]; simp

theorem tt_tendsto : Tendsto tt atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

/-- The energy error of a trajectory of `K` steps from `V = (m̃₀ + κ) + i q₀`. -/
noncomputable def WW (ℓ t : ℝ) (K : ℕ) (V : ℂ) : ℝ :=
  ∑ k ∈ Finset.range K, nn t *
    EnergyIdentity.Gam (del ℓ t (((Phi ℓ t)^[k] V).re - kap ℓ) ((Phi ℓ t)^[k] V).im)
      (bet ℓ t (((Phi ℓ t)^[k] V).re - kap ℓ) ((Phi ℓ t)^[k] V).im)

end RTS.EnergyLaw
