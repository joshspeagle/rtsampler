import RTS.HighDim.ProductQuartic.ProductBiasSmallAngle
import RTS.HighDim.ProductQuartic.ProductBiasSolution

/-!
# Certified values for the product quartic (paper: `res:product-quartic`(ii))

For the density proportional to `exp(-x²/2 - x⁴/4)` integration by parts expresses every even moment by the second moment `m`
(`even_moment`). The integral of the square of a polynomial is not negative, which gives linear inequalities for `m` with integer
coefficients (`square`). Two of them enclose `m` in an interval of length `7 · 10⁻⁹` (`m_bounds`), and `quartic_coef` gives
the value of the
limiting bias coefficient with an error below `10⁻⁸`. No quadrature is used.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal

namespace RTS.MeanMoment

open Sampler MartsLimit MeanStart MeanResponse MeanDuhamel MeanShadow MeanPhi MeanIbp MeanAmplitude MeanSol MeanCoef
open PairLaw (mu En)
open MeanFree (Po)

/-- The second moment of the coordinate density of the product quartic. -/
noncomputable def m2 : ℝ := ∫ x, x ^ 2 ∂pr L4

theorem fam_x (k : ℕ) : Fam L4 fun _ y => y.1 ^ k := by
  refine Fam.npow po4 (Fam.lin po4 continuous_fst (A := 1) (B := 1) zero_le_one fun z => ?_) k
  rw [En, abs_le]
  simp only [L4]
  constructor <;> nlinarith [sq_nonneg (z.1 - 1), sq_nonneg (z.1 + 1), sq_nonneg (z.1 ^ 2), sq_nonneg z.2]

theorem int_x (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (pr L4) := pr_int po4 (f := fun x => x ^ k) (fam_x k)

/-- The recursion of the moments. -/
theorem moment_rec (k : ℕ) : ∫ x, x ^ (k + 4) ∂pr L4 = ((k : ℝ) + 1) * ∫ x, x ^ k ∂pr L4 - ∫ x, x ^ (k + 2) ∂pr L4 := by
  have i := ibp po4 (u := fun x => x ^ (k + 1)) (u' := fun x => ((k : ℝ) + 1) * x ^ k)
    (fun x => (hasDerivAt_pow (k + 1) x).congr_deriv (by push_cast; simp)) (fam_x (k + 1)) ((fam_x k).const_mul _)
  have e : ∀ x : ℝ, ((k : ℝ) + 1) * x ^ k - x ^ (k + 1) * l4 x = ((k : ℝ) + 1) * x ^ k - (x ^ (k + 2) + x ^ (k + 4)) :=
    fun x => by
    simp only [l4]; ring
  simp only [e] at i
  have s1 := integral_sub ((int_x k).const_mul ((k : ℝ) + 1)) ((int_x (k + 2)).add (int_x (k + 4)))
  have s2 := integral_add (int_x (k + 2)) (int_x (k + 4))
  simp only [Pi.add_apply] at s1 s2
  rw [s1, s2, integral_const_mul] at i
  linarith

/-- The integers `a`, `b` with `E x^{2i} = a + b m`. -/
def cf : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | (i + 2) => ((2 * i + 1) * (cf i).1 - (cf (i + 1)).1, (2 * i + 1) * (cf i).2 - (cf (i + 1)).2)

theorem even_moment (i : ℕ) : ∫ x, x ^ (2 * i) ∂pr L4 = ((cf i).1 : ℝ) + (cf i).2 * m2 := by
  have pr' := prob_pr po4
  induction i using Nat.twoStepInduction with
  | zero => simp [cf]
  | one => simp [cf, m2]
  | more i h1 h2 =>
    have r := moment_rec (2 * i)
    rw [show 2 * (i + 2) = 2 * i + 4 by ring, r, h1, show 2 * i + 2 = 2 * (i + 1) by ring, h2]
    simp only [cf]; push_cast; ring

/-- **The mean of the square of a polynomial** as a linear function of the second moment. -/
theorem square (N s : ℕ) (w : ℕ → ℤ) :
    0 ≤ ((∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, w i * w j * (cf (i + j + s)).1 : ℤ) : ℝ) +
      ((∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, w i * w j * (cf (i + j + s)).2 : ℤ) : ℝ) * m2 := by
  have e : ∀ x : ℝ, (x ^ s * ∑ i ∈ Finset.range N, (w i : ℝ) * x ^ (2 * i)) ^ 2 =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (w i : ℝ) * w j * x ^ (2 * (i + j + s)) := fun x => by
    rw [mul_pow, sq (∑ i ∈ Finset.range N, (w i : ℝ) * x ^ (2 * i)), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have I : ∀ i j : ℕ, Integrable (fun x : ℝ => (w i : ℝ) * w j * x ^ (2 * (i + j + s))) (pr L4) := fun i j =>
    (int_x _).const_mul _
  have p : 0 ≤ ∫ x, (x ^ s * ∑ i ∈ Finset.range N, (w i : ℝ) * x ^ (2 * i)) ^ 2 ∂pr L4 := integral_nonneg fun _ => sq_nonneg _
  simp only [e] at p
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => I i j] at p
  have q : ∀ i ∈ Finset.range N, ∫ x, ∑ j ∈ Finset.range N, (w i : ℝ) * w j * x ^ (2 * (i + j + s)) ∂pr L4 =
      ∑ j ∈ Finset.range N, (w i : ℝ) * w j * ((cf (i + j + s)).1 + (cf (i + j + s)).2 * m2) := fun i _ => by
    rw [integral_finsetSum _ fun j _ => I i j]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, even_moment]
  rw [Finset.sum_congr rfl q] at p
  refine p.trans_eq ?_
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The coefficients of the two polynomials. -/
def wu : ℕ → ℤ := fun i => [-8222, 194754, -733091, 1000000, -626647, 194519, -28923, 1634].getD i 0
def wl : ℕ → ℤ := fun i => [47273, -404417, 973188, -1000000, 510361, -135012, 17621, -892].getD i 0

/-- **The second moment**, certified. -/
theorem m_bounds : 0.4679199157 < m2 ∧ m2 < 0.4679199222 := by
  have u := square 8 0 wu
  have v := square 8 1 wl
  have u1 : ∑ i ∈ Finset.range 8, ∑ j ∈ Finset.range 8, wu i * wu j * (cf (i + j + 0)).1 = 6959556344809248 := by decide +kernel
  have u2 : ∑ i ∈ Finset.range 8, ∑ j ∈ Finset.range 8, wu i * wu j * (cf (i + j + 0)).2 = -14873391824696537 :=
    by decide +kernel
  have v1 : ∑ i ∈ Finset.range 8, ∑ j ∈ Finset.range 8, wl i * wl j * (cf (i + j + 1)).1 = -17814448914597986 :=
    by decide +kernel
  have v2 : ∑ i ∈ Finset.range 8, ∑ j ∈ Finset.range 8, wl i * wl j * (cf (i + j + 1)).2 = 38071576602432102 := by decide +kernel
  rw [u1, u2] at u
  rw [v1, v2] at v
  push_cast at u v
  constructor <;> linarith

/-- The mean of `L₁''` and the variance of `L₁`. -/
theorem quartic_values : ∫ x, m4 x ∂pr L4 = 1 + 3 * m2 ∧ Var[L4; pr L4] = (5 + m2 - m2 ^ 2) / 16 := by
  have pr' := prob_pr po4
  have M : ∀ i : ℕ, ∫ x, x ^ (2 * i) ∂pr L4 = ((cf i).1 : ℝ) + (cf i).2 * m2 := even_moment
  have h4 := M 2
  have h6 := M 3
  have h8 := M 4
  norm_num [cf] at h4 h6 h8
  have J := int_x
  constructor
  · have s := integral_add (integrable_const (1 : ℝ) (μ := pr L4)) ((J 2).const_mul 3)
    simp only [m4]
    rw [s, integral_const, probReal_univ, one_smul, integral_const_mul, m2]
  · have Mm : MemLp L4 2 (pr L4) := (memLp_two_iff_integrable_sq po4.cL.aestronglyMeasurable).mpr
      (pr_int po4 (f := fun x => L4 x ^ 2) (Fam.npow po4 (Fam.pot po4) 2))
    rw [variance_eq_sub Mm]
    have e1 : ∫ x, L4 x ∂pr L4 = 1 / 2 * m2 + 1 / 4 * ∫ x, x ^ 4 ∂pr L4 := by
      have s := integral_add ((J 2).const_mul (1 / 2)) ((J 4).const_mul (1 / 4))
      rw [integral_const_mul, integral_const_mul] at s
      rw [m2, ← s]; refine integral_congr_ae (.of_forall fun x => ?_); simp only [L4]; ring
    have e2 : ∫ x, (L4 ^ 2) x ∂pr L4 = 1 / 4 * ∫ x, x ^ 4 ∂pr L4 + 1 / 4 * ∫ x, x ^ 6 ∂pr L4 + 1 / 16 * ∫ x, x ^ 8 ∂pr L4 := by
      have s1 := integral_add (((J 4).const_mul (1 / 4)).add ((J 6).const_mul (1 / 4))) ((J 8).const_mul (1 / 16))
      have s2 := integral_add ((J 4).const_mul (1 / 4)) ((J 6).const_mul (1 / 4))
      simp only [Pi.add_apply] at s1
      rw [s2, integral_const_mul, integral_const_mul, integral_const_mul] at s1
      rw [← s1]; refine integral_congr_ae (.of_forall fun x => ?_); simp only [Pi.pow_apply, L4]; ring
    rw [e2, e1, h4, h6, h8]; ring

/-- **The limiting coefficient for the product quartic**, in closed form and certified: `δ = -0.234755048 ± 2 · 10⁻⁹`, and
`δ / Var L₁ = -0.71558423 ± 10⁻⁸`. -/
theorem quartic_value : ∃ δ : ℝ, δ = -((1 + 3 * m2) * (19 - m2 + m2 ^ 2)) / 192 ∧
    δ = (∫ x, m4 x ∂pr L4) * (Var[L4; pr L4] / 12 - 1 / 8) ∧
    |δ + 0.234755048| < 0.000000002 ∧ |Var[L4; pr L4] - 0.3280606793| < 0.0000000001 ∧ |δ / Var[L4; pr L4] + 0.71558423| <
    0.00000001 := by
  obtain ⟨a, b⟩ := m_bounds
  obtain ⟨e1, e2⟩ := quartic_values
  rw [e1, e2]
  generalize m2 = m at *
  have q1 : 0 ≤ (m - 0.4679199157) * (56 - 2 * (m + 0.4679199157) + 3 * (m ^ 2 + m * 0.4679199157 + 0.4679199157 ^ 2)) :=
    mul_nonneg (by linarith) (by nlinarith)
  have q2 : 0 ≤ (0.4679199222 - m) * (56 - 2 * (m + 0.4679199222) + 3 * (m ^ 2 + m * 0.4679199222 + 0.4679199222 ^ 2)) :=
    mul_nonneg (by linarith) (by nlinarith)
  have v1 : 0 ≤ (m - 0.4679199157) * (1 - m - 0.4679199157) := mul_nonneg (by linarith) (by linarith)
  have v2 : 0 ≤ (0.4679199222 - m) * (1 - m - 0.4679199222) := mul_nonneg (by linarith) (by linarith)
  have V1 : 0.32806067926 < (5 + m - m ^ 2) / 16 := by nlinarith
  have V2 : (5 + m - m ^ 2) / 16 < 0.32806067929 := by nlinarith
  have D1 : -0.2347550490021 < -((1 + 3 * m) * (19 - m + m ^ 2)) / 192 := by nlinarith
  have D2 : -((1 + 3 * m) * (19 - m + m ^ 2)) / 192 < -0.2347550471027 := by nlinarith
  refine ⟨_, rfl, by ring, ?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · generalize -((1 + 3 * m) * (19 - m + m ^ 2)) / 192 = δ at *
    generalize (5 + m - m ^ 2) / 16 = V at *
    have V0 : 0 < V := by linarith
    have e : δ / V + 0.71558423 = (δ + 0.71558423 * V) / V := by field_simp
    rw [e, abs_lt, lt_div_iff₀ V0, div_lt_iff₀ V0]
    constructor <;> nlinarith

/-- **`res:product-quartic`(ii) for the quartic**: the coefficient of the clean potential bias at small angle converges to the
certified
value. -/
theorem quartic_coef : ∃ ψ p q : ℝ → ℝ, Sol L4 l4 ψ p q ∧
    Tendsto (fun n : ℕ => -∫ z, Ph L4 n z * deriv (deriv fun θ => ∑ i, ψ ((fl l4 n θ z).1 i)) 0 ∂rh L4 n) atTop
      (𝓝 (-((1 + 3 * m2) * (19 - m2 + m2 ^ 2)) / 192)) := by
  obtain ⟨ψ, p, q, S⟩ := quartic_sol
  obtain ⟨δ, h1, h2, -⟩ := quartic_value
  refine ⟨ψ, p, q, S, ?_⟩
  rw [← h1, h2]
  exact coef_limit po4 S

end RTS.MeanMoment
