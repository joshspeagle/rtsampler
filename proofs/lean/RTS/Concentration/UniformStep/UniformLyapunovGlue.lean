import RTS.Concentration.UniformStep.UniformCoreDecrease
import RTS.Concentration.UniformStep.FarDriftOneStep
import RTS.Concentration.UniformStep.UniformLocalPowers

/-!
# Bounds for a Lyapunov function outside a neighbourhood of the fixed point (`lem:unif-glue`, used for `thm:uniform`)
-/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.DstarGlue

open Sampler NoisyStep DstarNear StepMoments DstarState DstarFlow DstarQuad DstarFarDrift

/-! ### Bounds on `Vc`, `cosh` and `Db` -/

theorem Vc_bdd {e M₂ : ℝ} (he : 0 ≤ e) {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) : |Vc e M₂ z| ≤ 1 + e := by
  obtain ⟨R, Q⟩ := z
  simp only at hz
  have R0 : 0 ≤ R := (sq_nonneg Q).trans hz
  have h1 : |Vb e (R, Q)| ≤ 1 + e := by
    have x1 : 1 + R ≤ exp R := by linarith [add_one_le_exp R]
    have x2 : (1 + R) * exp (-R) ≤ 1 := by
      rw [exp_neg, ← div_eq_mul_inv]; exact (div_le_one (exp_pos R)).mpr x1
    have x0 := exp_pos (-R)
    have a1 : |(R - Q ^ 2) * exp (-R)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (by linarith), abs_of_pos x0]
      refine le_trans ?_ x2
      gcongr; linarith [sq_nonneg Q]
    have a2 : |Q * (R - 1) * exp (-(2 * R))| ≤ 1 := by
      have q1 : |Q| ≤ 1 + R := abs_le_of_sq_le_sq (by nlinarith) (by linarith)
      have q2 : |R - 1| ≤ 1 + R := abs_le.mpr ⟨by linarith, by linarith⟩
      have e2 : exp (-(2 * R)) = exp (-R) * exp (-R) := by rw [← exp_add]; congr 1; ring
      rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), e2]
      calc |Q| * |R - 1| * (exp (-R) * exp (-R)) ≤ (1 + R) * (1 + R) * (exp (-R) * exp (-R)) := by gcongr
        _ = ((1 + R) * exp (-R)) * ((1 + R) * exp (-R)) := by ring
        _ ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
    simp only [Vb]
    refine (abs_add_le _ _).trans (add_le_add (by rwa [abs_neg]) ?_)
    rw [abs_mul, abs_of_nonneg he]; exact mul_le_of_le_one_right he a2
  rw [Vc, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans h1

theorem half_cosh_le {y : ℝ} (hy : 1 ≤ y) : cosh y / 2 ≤ sinh y := by
  have h1 : 3 * exp (-y) ≤ exp y := by
    have a1 : (3 : ℝ) ≤ exp (2 * y) := by linarith [add_one_le_exp (2 * y)]
    have a2 : exp y = exp (2 * y) * exp (-y) := by rw [← exp_add]; congr 1; ring
    rw [a2]; exact mul_le_mul_of_nonneg_right a1 (exp_pos _).le
  rw [cosh_eq, sinh_eq]; linarith

theorem cosh_le_two {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ 1) : cosh y ≤ 2 := by
  have h1 : cosh y ≤ cosh 1 := cosh_le_cosh.mpr (by rw [abs_of_nonneg h0, abs_of_nonneg zero_le_one]; exact hy)
  have h2 := exp_one_lt_d9
  have h3 : exp (-1) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  rw [cosh_eq 1] at h1; linarith

theorem Db_ge {γn e M c₇ q R Q : ℝ} (hγ : 0 < γn) (e0 : 0 < e) (hc : c₇ = min γn (e / 2) * exp (-(2 * M))) (R0 : 0 ≤ R)
    (R1 : R ≤ M) (hq : q ≤ (R - 1) ^ 2 + Q ^ 2) : c₇ * q ≤ Db γn e (R, Q) := by
  have x1 : exp (-(2 * M)) ≤ exp (-R) := exp_le_exp.mpr (by linarith)
  have x2 : exp (-(2 * M)) ≤ exp (-(2 * R)) := exp_le_exp.mpr (by linarith)
  have m1 : min γn (e / 2) ≤ γn := min_le_left _ _
  have m2 : min γn (e / 2) ≤ e / 2 := min_le_right _ _
  have m0 : 0 < min γn (e / 2) := lt_min hγ (by positivity)
  have y0 := exp_pos (-(2 * M))
  have z1 : min γn (e / 2) * exp (-(2 * M)) ≤ γn * exp (-R) := mul_le_mul m1 x1 y0.le hγ.le
  have z2 : min γn (e / 2) * exp (-(2 * M)) ≤ e / 2 * exp (-(2 * R)) := mul_le_mul m2 x2 y0.le (by positivity)
  have c0 : 0 ≤ c₇ := by rw [hc]; positivity
  have w1 := mul_le_mul_of_nonneg_right z1 (sq_nonneg Q)
  have w2 := mul_le_mul_of_nonneg_right z2 (sq_nonneg (R - 1))
  have w3 := mul_le_mul_of_nonneg_left hq c0
  rw [← hc] at w1 w2
  simp only [Db]
  linarith

end RTS.DstarGlue
