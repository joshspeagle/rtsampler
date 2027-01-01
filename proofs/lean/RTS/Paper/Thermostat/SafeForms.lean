import RTS.Paper.Thermostat.Calibration
import RTS.Paper.Thermostat.MeanEigenvalues

/-!
# The condition of the automatic step as inequalities between quadratic forms

Nothing in this file is needed to read the statements. `SafeForms` is the condition (27) of the paper in terms of quadratic forms. If the
step `h` satisfies it, then all smaller steps satisfy it (`SafeForms.smaller`), and the conclusion of the step rule holds
(`SafeForms.calibrated`). If the noise is not zero, there is a largest such step (`SafeForms.exists_largest`). The errors have any law with
finite second moments.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J ι : Type*} [Fintype J] [MeasurableSpace ι] {p : Measure ι} [IsProbabilityMeasure p] {H Hinv : E →L[ℝ] E} {ζ : ι → E}
    {γ h hp : ℝ}

/-- The mean of `x · X₁ x` at the step one. -/
noncomputable def heatForm (J : Type*) [Fintype J] (p : Measure ι) (ζ : ι → E) (x : E) : ℝ :=
  ∫ β : J → ι, ⟪halfCov 1 (fun j => ζ (β j)) x, x⟫ ∂(Measure.pi fun _ : J => p)

/-- The mean of `x · X̂₁ x` at the step `h`. -/
noncomputable def cutForm (J : Type*) [Fintype J] (p : Measure ι) (ζ : ι → E) (h : ℝ) (x : E) : ℝ :=
  ∫ β : J → ι, ⟪cut (halfCov h fun j => ζ (β j)) x, x⟫ ∂(Measure.pi fun _ : J => p)

omit [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure p] [FiniteDimensional ℝ E] in
theorem heatForm_scale (h : ℝ) (x : E) : ∫ β : J → ι, ⟪halfCov h (fun j => ζ (β j)) x, x⟫ ∂(Measure.pi fun _ : J => p) = h ^ 2 *
    heatForm J p ζ x := by
  rw [heatForm, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun β => ?_)
  beta_reduce
  rw [halfCov_scale h]
  exact real_inner_smul_left _ _ _

omit [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure p] in
theorem meanEigenvalue_mean (h : ℝ) : ∫ b, meanEigenvalue h ζ b ∂batchLaw J p = h ^ 2 * ∫ b, meanEigenvalue 1 ζ b ∂batchLaw J p := by
  rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun b => meanEigenvalue_scale h ζ b)

/-- **The condition (27) in terms of quadratic forms**: `E λ̄ ≤ (4/3) · 0.4` and `E X₁ ≼ 1.03 E X̂₁ + (4/3) · 0.41 tanh (γh/2) I`. -/
def SafeForms (J : Type*) [Fintype J] (p : Measure ι) (ζ : ι → E) (γ h : ℝ) : Prop :=
  h ^ 2 * ∫ b, meanEigenvalue 1 ζ b ∂batchLaw J p ≤ 4 / 3 * 0.4 ∧
    ∀ x, h ^ 2 * heatForm J p ζ x ≤ 1.03 * cutForm J p ζ h x + 4 / 3 * (0.41 * tanh (γ * h / 2)) * ‖x‖ ^ 2

/-- **Smaller steps satisfy the condition (27)** if one step does. -/
theorem SafeForms.smaller (mζ : Measurable ζ) (hγ : 0 < γ) (safe : SafeForms J p ζ γ hp) (h0 : 0 < h) (le : h ≤ hp) :
    SafeForms J p ζ γ h := by
  obtain ⟨a, b⟩ := safe
  have p0 : 0 < hp := h0.trans_le le
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = h / hp := ⟨_, rfl⟩
  have θ0 : 0 ≤ θ := by rw [hθ]; positivity
  have θ1 : θ ≤ 1 := by rw [hθ]; exact (div_le_one p0).mpr le
  have e : h = θ * hp := by rw [hθ, div_mul_cancel₀ _ p0.ne']
  have θ2 : θ ^ 2 ≤ θ := by nlinarith
  have θ3 : θ ^ 2 ≤ 1 := θ2.trans θ1
  constructor
  · rw [e, mul_pow, mul_assoc]; nlinarith [sq_nonneg θ]
  · intro x
    have k : θ ^ 2 * cutForm J p ζ hp x ≤ cutForm J p ζ h x := by
      rw [cutForm, cutForm, ← integral_const_mul]
      refine integral_mono ((((cut_integrable mζ hp).apply_continuousLinearMap x).inner_const x).const_mul _)
        (((cut_integrable mζ h).apply_continuousLinearMap x).inner_const x) fun β => ?_
      beta_reduce
      rw [halfCov_scale h, halfCov_scale hp, e]
      exact SafeStep.cut_shrink (halfCov_sym 1 _) θ0 θ1 hp x
    have u0 : 0 < γ * hp / 2 := by positivity
    have t : θ * tanh (γ * hp / 2) ≤ tanh (γ * h / 2) := by
      have := AlgoRuleStep.tanh_scale θ0 θ1 u0.le
      rwa [show θ * (γ * hp / 2) = γ * h / 2 by rw [e]; ring] at this
    have t0 := (SafeStep.tanh_pos u0).le
    have t2 : θ ^ 2 * tanh (γ * hp / 2) ≤ tanh (γ * h / 2) := (mul_le_mul_of_nonneg_right θ2 t0).trans t
    have b' := mul_le_mul_of_nonneg_left (b x) (sq_nonneg θ)
    have t3 := mul_le_mul_of_nonneg_right t2 (sq_nonneg ‖x‖)
    have e2 : h ^ 2 * heatForm J p ζ x = θ ^ 2 * (hp ^ 2 * heatForm J p ζ x) := by rw [e]; ring
    rw [e2]
    linarith

/-- **Part (i) of Theorem 7** for one step that satisfies the condition (27), and for errors with any law with finite second moments. -/
theorem SafeForms.calibrated (setting : Setting J p H Hinv ζ γ) (mζ : Measurable ζ) (hζ : MemLp ζ 2 p) (m : E) (h0 : 0 < h)
    (safe : SafeForms J p ζ γ h)
    (cur : h ^ 2 * largestEigenvalue H ≤ 1 / 2) : ∃ μ, Calibrated J p H Hinv m ζ γ h 0.716 1.267 1.767 μ := by
  obtain ⟨a, b⟩ := safe
  have hγ := setting.friction
  have tp : 0 ≤ tanh (γ * h / 2) := (SafeStep.tanh_pos (by positivity)).le
  obtain ⟨μ, k⟩ := calibrated_of_forms (q := 17 / 15) (t := 1.03) (L := 4 / 3 * (0.41 * tanh (γ * h / 2))) (a := 1.2661) setting mζ hζ m h0
      (by norm_num)
    (by norm_num) (fun x => by
      have k1 := (halfCov_cut_mean (J := J) mζ hζ h x).1
      rw [meanEigenvalue_mean] at k1
      have k2 := form_le_largest setting.symm (sq_nonneg h) cur x
      have k3 := mul_le_mul_of_nonneg_right a (sq_nonneg ‖x‖)
      linarith) (by norm_num) (by positivity) (fun x => by rw [heatForm_scale]; exact b x) (by unfold CutSharp.Gu; norm_num)
    (by rw [show (4 / 3 * (0.41 * tanh (γ * h / 2)) : ℝ) = 4 / 3 * 0.41 * tanh (γ * h / 2) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) tp)
  exact ⟨μ, k.mono setting (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### The largest step -/

theorem cutForm_continuous (mζ : Measurable ζ) (x : E) : Continuous fun h => cutForm J p ζ h x := by
  refine continuous_of_dominated (bound := fun _ => 3 / 2 * ‖x‖ * ‖x‖)
      (fun h => ((cut_integrable mζ h).apply_continuousLinearMap x).inner_const x |>.aestronglyMeasurable)
    (fun h => .of_forall fun β => ?_) (integrable_const _) (.of_forall fun β => ?_)
  · refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact ((cut _).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (AnyError.cap_norm (halfCov_sym h _) (halfCov_nonneg h _)) (norm_nonneg _))
  · have e : (fun h : ℝ => ⟪cut (halfCov h fun j => ζ (β j)) x, x⟫) = fun h : ℝ =>
        ∑ i, min (h ^ 2 * AlgoTwo.ev (halfCov 1 fun j => ζ (β j)) i) (3 / 2) * ⟪AlgoTwo.eb (halfCov 1 fun j => ζ (β j)) i, x⟫ ^ 2 :=
            funext fun h => by
      rw [halfCov_scale h]; exact SafeStep.cut_form (halfCov_sym 1 _) h x
    rw [e]; fun_prop

/-- The noise is not zero, so the mean of `λ̄` is positive. -/
theorem meanEigenvalue_pos (setting : Setting J p H Hinv ζ γ) (mζ : Measurable ζ) (hζ : MemLp ζ 2 p) (noise : 0 < ∫ i, ‖ζ i‖ ^ 2 ∂p) :
    0 < ∫ b, meanEigenvalue 1 ζ b ∂batchLaw J p := by
  by_contra k
  have T := halfLaw (J := J) mζ hζ setting.mean_zero setting.batch 1
  have c : (0 : ℝ) < (Fintype.card J : ℝ) := by have := setting.batch; exact_mod_cast (by omega : 0 < Fintype.card J)
  have z : ∀ x : E, ∫ i, ⟪x, ζ i⟫ ^ 2 ∂p = 0 := fun x => by
    have a := (mean_le_meanEigenvalue (J := J) hζ 1 x).trans (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp k) (sq_nonneg _))
    rw [T.unb x] at a
    obtain ⟨-, -, -, s⟩ := sum_squares (J := J) (hζ.const_inner x) (by
      rw [integral_inner (hζ.integrable one_le_two), setting.mean_zero, inner_zero_right])
    have e : ∫ β : J → ι, (1 * ⟪x, halfMean fun j => ζ (β j)⟫) ^ 2 ∂(Measure.pi fun _ : J => p) =
        (Fintype.card J : ℝ)⁻¹ * ∫ i, ⟪x, ζ i⟫ ^ 2 ∂p := by
      have : ∀ β : J → ι, (1 * ⟪x, halfMean fun j => ζ (β j)⟫) ^ 2 = ((Fintype.card J : ℝ)⁻¹) ^ 2 * (∑ j, ⟪x, ζ (β j)⟫) ^ 2 := fun β => by
        rw [halfMean, real_inner_smul_right, inner_sum]; ring
      simp only [this]
      rw [integral_const_mul, s]; field_simp
    rw [e] at a
    have n : 0 ≤ ∫ i, ⟪x, ζ i⟫ ^ 2 ∂p := integral_nonneg fun i => sq_nonneg _
    have : 0 < (Fintype.card J : ℝ)⁻¹ := by positivity
    nlinarith
  refine absurd noise (not_lt.mpr (le_of_eq ?_))
  have e : ∀ i, ‖ζ i‖ ^ 2 = ∑ j, ⟪stdOrthonormalBasis ℝ E j, ζ i⟫ ^ 2 := fun i => ((stdOrthonormalBasis ℝ E).sum_sq_inner_right (ζ i)).symm
  simp only [e]
  rw [integral_finsetSum _ fun j _ => (hζ.const_inner _).integrable_sq]
  simp [z]

omit [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure p] in
theorem cutForm_nonneg (h : ℝ) (x : E) : 0 ≤ cutForm J p ζ h x := integral_nonneg fun β => by
  beta_reduce; rw [halfCov_scale h]; exact SafeStep.cut_nonneg (halfCov_sym 1 _) (halfCov_nonneg 1 _) h x

/-- **The step `h₊` exists** for every posterior and every noise of the setting that is not zero. -/
theorem SafeForms.exists_largest (setting : Setting J p H Hinv ζ γ) (mζ : Measurable ζ) (hζ : MemLp ζ 2 p) (noise : 0 < ∫ i, ‖ζ i‖ ^ 2 ∂p) :
    ∃ hp, IsGreatest {h | 0 < h ∧ SafeForms J p ζ γ h} hp := by
  have hγ := setting.friction
  have M0 := meanEigenvalue_pos setting mζ hζ noise
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ b, meanEigenvalue 1 ζ b ∂batchLaw J p := ⟨_, rfl⟩
  have forms : ∀ h, SafeForms J p ζ γ h ↔ h ^ 2 * M ≤ 4 / 3 * 0.4 ∧
      ∀ x, h ^ 2 * heatForm J p ζ x ≤ 1.03 * cutForm J p ζ h x + 4 / 3 * (0.41 * tanh (γ * h / 2)) * ‖x‖ ^ 2 := fun h => by rw [hM]; rfl
  rw [← hM] at M0
  have cl : IsClosed {h | SafeForms J p ζ γ h} := by
    have th : Continuous fun h : ℝ => tanh (γ * h / 2) := continuous_tanh.comp (by fun_prop)
    simp only [forms, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_le (by fun_prop) continuous_const).inter (isClosed_iInter fun x => isClosed_le (by fun_prop)
      ((continuous_const.mul (cutForm_continuous mζ x)).add ((continuous_const.mul (continuous_const.mul th)).mul continuous_const)))
  -- a small step satisfies the condition
  obtain ⟨h₀, h00, small⟩ := small_step M (c := 4 / 3 * 0.4) (r := 4 / 3 * 0.41) (by norm_num) (by norm_num) hγ
  obtain ⟨a, b⟩ := small h₀ h00 le_rfl
  have safe : SafeForms J p ζ γ h₀ := (forms h₀).mpr ⟨a, fun x => by
    have hx : heatForm J p ζ x ≤ M * ‖x‖ ^ 2 := by rw [hM]; exact mean_le_meanEigenvalue hζ 1 x
    have k1 := mul_le_mul_of_nonneg_left hx (sq_nonneg h₀)
    have k2 := mul_le_mul_of_nonneg_right b (sq_nonneg ‖x‖)
    linarith [cutForm_nonneg (J := J) (p := p) (ζ := ζ) h₀ x]⟩
  have bdd : BddAbove {h | 0 < h ∧ SafeForms J p ζ γ h} := ⟨√(4 / 3 * 0.4 / M), fun h hh =>
    (Real.le_sqrt' hh.1).mpr ((le_div_iff₀ M0).mpr ((forms h).mp hh.2).1)⟩
  refine ⟨sSup {h | 0 < h ∧ SafeForms J p ζ γ h}, ⟨h00.trans_le (le_csSup bdd ⟨h00, safe⟩), ?_⟩, fun h hh => le_csSup bdd hh⟩
  exact cl.closure_subset_iff.mpr (show {h | 0 < h ∧ SafeForms J p ζ γ h} ⊆ {h | SafeForms J p ζ γ h} from fun h hh => hh.2)
      (csSup_mem_closure ⟨h₀, h00, safe⟩ bdd)

end RTS.Paper.Thermostat
