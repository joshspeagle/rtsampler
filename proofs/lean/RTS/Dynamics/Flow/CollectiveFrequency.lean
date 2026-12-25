import RTS.Dynamics.GaussianEnergy.EnergyIdentity
import RTS.Basics.Gaussian.ChiSquareAdaptiveRun

/-!
# The collective frequency (paper: `thm:omega-L`)

`ν` is the spectral measure, so `C(S) = ∫ cos(ω S) dν(ω)`. Its existence is an input.
-/

open MeasureTheory ProbabilityTheory Real

namespace RTS.Frequency

theorem cos_taylor_nonneg {x : ℝ} (hx : 0 ≤ x) :
    |cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ x ^ 6 / 720 := by
  have g1 : ∀ s : ℝ, 0 ≤ s → |cos s - 1| ≤ 1 / 2 * s ^ 2 := fun s _ => by
    rw [abs_le]; constructor <;> nlinarith [one_sub_sq_div_two_le_cos (x := s), cos_le_one s]
  have g2 : ∀ s : ℝ, 0 ≤ s → |sin s - s| ≤ 1 / 6 * s ^ 3 := fun s hs => by
    have := EnergyIdentity.abs_le_of_deriv (g := fun s => sin s - s) (g' := fun s => cos s - 1)
      (by simp) (fun s => (hasDerivAt_sin s).fun_sub (hasDerivAt_id' s)) g1 hs
    norm_num at this ⊢; linarith
  have g3 : ∀ s : ℝ, 0 ≤ s → |cos s - 1 + s ^ 2 / 2| ≤ 1 / 24 * s ^ 4 := fun s hs => by
    have := EnergyIdentity.abs_le_of_deriv (g := fun s => cos s - 1 + s ^ 2 / 2)
      (g' := fun s => -(sin s - s)) (by simp)
      (fun s => (((hasDerivAt_cos s).sub_const 1).fun_add
        ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by push_cast; ring))
      (fun s hs => by rw [abs_neg]; exact g2 s hs) hs
    norm_num at this ⊢; linarith
  have g4 : ∀ s : ℝ, 0 ≤ s → |sin s - s + s ^ 3 / 6| ≤ 1 / 120 * s ^ 5 := fun s hs => by
    have := EnergyIdentity.abs_le_of_deriv (g := fun s => sin s - s + s ^ 3 / 6)
      (g' := fun s => cos s - 1 + s ^ 2 / 2) (by simp)
      (fun s => (((hasDerivAt_sin s).fun_sub (hasDerivAt_id' s)).fun_add
        ((hasDerivAt_pow 3 s).div_const 6)).congr_deriv (by push_cast; ring)) g3 hs
    norm_num at this ⊢; linarith
  have := EnergyIdentity.abs_le_of_deriv (g := fun s => cos s - 1 + s ^ 2 / 2 - s ^ 4 / 24)
    (g' := fun s => -(sin s - s + s ^ 3 / 6)) (by simp)
    (fun s => ((((hasDerivAt_cos s).sub_const 1).fun_add ((hasDerivAt_pow 2 s).div_const 2)).fun_sub
      ((hasDerivAt_pow 4 s).div_const 24)).congr_deriv (by push_cast; ring))
    (fun s hs => by rw [abs_neg]; exact g4 s hs) hx
  have e : cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24) = cos x - 1 + x ^ 2 / 2 - x ^ 4 / 24 := by ring
  rw [e]; norm_num at this ⊢; linarith

theorem cos_taylor (x : ℝ) : |cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ x ^ 6 / 720 := by
  have h := cos_taylor_nonneg (abs_nonneg x)
  rwa [cos_abs, sq_abs, Even.pow_abs (by decide), Even.pow_abs (by decide)] at h

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem integrable_cos (S : ℝ) : Integrable (fun ω => cos (ω * S)) ν :=
  Integrable.of_bound (C := 1) (by fun_prop) (.of_forall fun ω => abs_cos_le_one _)

theorem integrable_low (h6 : Integrable (fun ω : ℝ => ω ^ 6) ν) :
    Integrable (fun ω : ℝ => ω ^ 2) ν ∧ Integrable (fun ω : ℝ => ω ^ 4) ν := by
  have i : Integrable (fun ω : ℝ => 1 + ω ^ 6) ν := (integrable_const 1).add h6
  constructor <;> refine i.mono' (by fun_prop) (.of_forall fun ω => ?_) <;>
    rw [norm_eq_abs, abs_of_nonneg (by positivity)]
  · nlinarith [sq_nonneg (ω ^ 2 - 1), sq_nonneg ω, mul_nonneg (sq_nonneg ω) (sq_nonneg (ω ^ 2 - 1))]
  · nlinarith [sq_nonneg (ω ^ 2 - 1), sq_nonneg ω, mul_nonneg (sq_nonneg ω) (sq_nonneg (ω ^ 2 - 1))]

/-- `thm:omega-L`(i): the expansion, with the sixth moment controlling the remainder. -/
theorem expansion (h6 : Integrable (fun ω : ℝ => ω ^ 6) ν) (S : ℝ) :
    |∫ ω, cos (ω * S) ∂ν - (1 - (∫ ω, ω ^ 2 ∂ν) * S ^ 2 / 2 + (∫ ω, ω ^ 4 ∂ν) * S ^ 4 / 24)| ≤
      S ^ 6 * (∫ ω, ω ^ 6 ∂ν) / 720 := by
  obtain ⟨h2, h4⟩ := integrable_low h6
  have j2 : Integrable (fun ω : ℝ => 1 - S ^ 2 / 2 * ω ^ 2) ν :=
    (integrable_const 1).sub (h2.const_mul _)
  have e : ∫ ω, (1 - S ^ 2 / 2 * ω ^ 2 + S ^ 4 / 24 * ω ^ 4) ∂ν =
      1 - (∫ ω, ω ^ 2 ∂ν) * S ^ 2 / 2 + (∫ ω, ω ^ 4 ∂ν) * S ^ 4 / 24 := by
    rw [integral_add (f := fun ω => 1 - S ^ 2 / 2 * ω ^ 2) (g := fun ω => S ^ 4 / 24 * ω ^ 4)
        j2 (h4.const_mul _),
      integral_sub (f := fun _ => (1 : ℝ)) (g := fun ω => S ^ 2 / 2 * ω ^ 2) (integrable_const 1)
        (h2.const_mul _), integral_const_mul, integral_const_mul]
    simp; ring
  have := norm_integral_le_of_norm_le (h6.const_mul (S ^ 6 / 720))
    (f := fun ω => cos (ω * S) - (1 - S ^ 2 / 2 * ω ^ 2 + S ^ 4 / 24 * ω ^ 4))
    (.of_forall fun ω => by
      have := cos_taylor (ω * S)
      rw [norm_eq_abs]
      convert this using 1
      · congr 1; ring
      · ring)
  rw [integral_sub (integrable_cos S) (by exact j2.add (h4.const_mul _)), e, integral_const_mul,
    norm_eq_abs] at this
  exact this.trans_eq (by ring)

/-- `thm:omega-L`(ii): the anharmonicity ratio is the squared coefficient of variation of `ω²`. -/
theorem anharmonicity (h4 : Integrable (fun ω : ℝ => ω ^ 4) ν) {Ω : ℝ} (hΩ : 0 < Ω)
    (h : ∫ ω, ω ^ 2 ∂ν = Ω ^ 2) :
    ∫ ω, (ω ^ 2 - Ω ^ 2) ^ 2 ∂ν = Ω ^ 4 * ((∫ ω, ω ^ 4 ∂ν) / Ω ^ 4 - 1) ∧
      Var[fun ω => ω ^ 2; ν] / (∫ ω, ω ^ 2 ∂ν) ^ 2 = (∫ ω, ω ^ 4 ∂ν) / Ω ^ 4 - 1 := by
  have h2 : Integrable (fun ω : ℝ => ω ^ 2) ν := by
    refine ((integrable_const 1).add h4).mono' (by fun_prop) (.of_forall fun ω => ?_)
    rw [norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply]; nlinarith [sq_nonneg (ω ^ 2 - 1)]
  have e1 : ∫ ω, (ω ^ 2 - Ω ^ 2) ^ 2 ∂ν = Ω ^ 4 * ((∫ ω, ω ^ 4 ∂ν) / Ω ^ 4 - 1) := by
    have : ∀ ω : ℝ, (ω ^ 2 - Ω ^ 2) ^ 2 = ω ^ 4 - (2 * Ω ^ 2 * ω ^ 2 - Ω ^ 4) := fun ω => by ring
    simp_rw [this]
    rw [integral_sub h4 (by exact (h2.const_mul _).sub (integrable_const _)),
      integral_sub (h2.const_mul _) (integrable_const _), integral_const_mul, h]
    simp; field_simp; ring
  refine ⟨e1, ?_⟩
  rw [variance_eq_integral (X := fun ω : ℝ => ω ^ 2) (by fun_prop), h, e1]
  field_simp

/-- `thm:omega-L`(iii). -/
theorem frequency_bounds (h4 : Integrable (fun ω : ℝ => ω ^ 4) ν) {Ω : ℝ} (hΩ : 0 < Ω)
    (h : ∫ ω, ω ^ 2 ∂ν = Ω ^ 2) :
    (∀ S, 0 ≤ S → |∫ ω, cos (ω * S) ∂ν - cos (Ω * S)| ≤
        Ω * S * √((∫ ω, ω ^ 4 ∂ν) / Ω ^ 4 - 1)) ∧
      1 - ∫ ω, cos (ω * (2 * π / Ω)) ∂ν ≤ 2 * π ^ 2 * ((∫ ω, ω ^ 4 ∂ν) / Ω ^ 4 - 1) := by
  obtain ⟨e1, -⟩ := anharmonicity h4 hΩ h
  have key : ∀ ω : ℝ, |(|ω| - Ω)| ≤ |ω ^ 2 - Ω ^ 2| / Ω := fun ω => by
    rw [le_div_iff₀ hΩ, ← sq_abs ω, show |ω| ^ 2 - Ω ^ 2 = (|ω| - Ω) * (|ω| + Ω) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ |ω| + Ω)]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg ω]) (abs_nonneg _)
  have mem : MemLp (fun ω : ℝ => ω ^ 2 - Ω ^ 2) 2 ν := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
    refine ((h4.const_mul 2).add (integrable_const (2 * Ω ^ 4))).mono' (by fun_prop)
      (.of_forall fun ω => ?_)
    rw [norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply]; nlinarith [sq_nonneg (ω ^ 2 + Ω ^ 2)]
  constructor
  · intro S hS
    have hb : ∀ ω : ℝ, ‖cos (ω * S) - cos (Ω * S)‖ ≤ S / Ω * |ω ^ 2 - Ω ^ 2| := fun ω => by
      have e : cos (ω * S) = cos (|ω| * S) := by
        rw [← cos_abs (ω * S), abs_mul, abs_of_nonneg hS]
      rw [e, norm_eq_abs]
      refine (abs_cos_sub_cos_le _ _).trans ?_
      rw [← sub_mul, abs_mul, abs_of_nonneg hS]
      have := mul_le_mul_of_nonneg_right (key ω) hS
      exact this.trans_eq (by ring)
    have := norm_integral_le_of_norm_le ((mem.integrable one_le_two).abs.const_mul (S / Ω))
      (.of_forall hb)
    rw [integral_sub (integrable_cos S) (integrable_const _), integral_const_mul] at this
    simp only [integral_const, probReal_univ, one_smul, norm_eq_abs] at this
    refine this.trans ?_
    have h5 := integral_abs_le_sqrt mem
    rw [e1, sqrt_mul (by positivity), show Ω ^ 4 = (Ω ^ 2) ^ 2 by ring, sqrt_sq (by positivity)]
      at h5
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
    field_simp
  · have hb : ∀ ω : ℝ, 1 - cos (ω * (2 * π / Ω)) ≤ 2 * π ^ 2 / Ω ^ 4 * (ω ^ 2 - Ω ^ 2) ^ 2 :=
      fun ω => by
        have p := pi_pos
        have e : cos (ω * (2 * π / Ω)) = cos (2 * π * (|ω| - Ω) / Ω) := by
          rw [← cos_abs (ω * _), abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * π / Ω),
            ← cos_sub_two_pi]
          congr 1; field_simp
        have c := one_sub_sq_div_two_le_cos (x := 2 * π * (|ω| - Ω) / Ω)
        have k2 : (|ω| - Ω) ^ 2 ≤ (ω ^ 2 - Ω ^ 2) ^ 2 / Ω ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (key ω) 2
          rwa [sq_abs, div_pow, sq_abs] at this
        rw [e]
        have k3 : (2 * π * (|ω| - Ω) / Ω) ^ 2 / 2 = 2 * π ^ 2 / Ω ^ 2 * (|ω| - Ω) ^ 2 := by
          field_simp
        have k4 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ 2 * π ^ 2 / Ω ^ 2)
        have k5 : 2 * π ^ 2 / Ω ^ 2 * ((ω ^ 2 - Ω ^ 2) ^ 2 / Ω ^ 2) =
          2 * π ^ 2 / Ω ^ 4 * (ω ^ 2 - Ω ^ 2) ^ 2 := by field_simp
        linarith
    have := integral_mono ((integrable_const (1 : ℝ)).sub (integrable_cos _))
      (mem.integrable_sq.const_mul (2 * π ^ 2 / Ω ^ 4)) hb
    rw [integral_const_mul, e1] at this
    simp only [Pi.sub_apply] at this
    rw [integral_sub (integrable_const _) (integrable_cos _)] at this
    simp only [integral_const, probReal_univ, one_smul] at this
    refine this.trans_eq ?_
    field_simp

end RTS.Frequency
