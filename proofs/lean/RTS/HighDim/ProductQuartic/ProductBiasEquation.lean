import RTS.HighDim.ProductQuartic.ProductBiasSmallAngle
import RTS.Dynamics.PolarGaussian.SphereMoments

/-!
# The equation behind the bias coefficient of a product target (paper: `res:product-quartic`(ii), `thm:clean-general`)

`poisson`: for `ψ_L = ∑ ψ₁(x_i)` the mean over the direction of the second derivative along the ray, `D E_u[(A+B)² ψ_L]`,
equals `L - E L`.
This is the equation `Δψ - ∇L·∇ψ = L - E L` of `thm:clean-general`, written for the actual flow.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace RTS.MeanLang

open Sampler MartsLimit MeanStart MeanResponse MeanDuhamel MeanIbp MeanCoef
open SamplerRun (sv LD co)
open MeanFree (Po)

variable {L l l1 ψ p q : ℝ → ℝ} {n : ℕ}

/-- **The equation for `ψ_L`.** -/
theorem poisson (P : Po L l l1) (S : Sol L l ψ p q) (hn : 1 ≤ n) (x : Sp n) :
    ∫ u, deriv (deriv fun θ => ∑ i, ψ ((fl l n θ (x, u)).1 i)) 0 ∂unif (Sp n) = ∑ i, (L (x i) - ∫ t, L t ∂pr L) := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have D0 : (n : ℝ) + 1 ≠ 0 := by positivity
  have fr : (Module.finrank ℝ (Sp n) : ℝ) = (n : ℝ) + 1 := by simp
  have int : ∀ {f : Dir (Sp n) → ℝ}, Continuous f → Integrable f (unif (Sp n)) := fun c =>
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨e, he⟩ : ∃ e : Fin (n + 1) → Sp n, e = fun i => EuclideanSpace.single i 1 := ⟨_, rfl⟩
  have ue : ∀ (u : Dir (Sp n)) i, (u : Sp n) i = ⟪(u : Sp n), e i⟫ := fun u i => by
    rw [he]; simp [EuclideanSpace.inner_single_right]
  have ee : ∀ i, ⟪e i, e i⟫ = 1 := fun i => by rw [he]; simp
  have pt : ∀ u : Dir (Sp n), deriv (deriv fun θ => ∑ i, ψ ((fl l n θ (x, u)).1 i)) 0 =
      (∑ i, ((n : ℝ) + 1) * q (x i) * (⟪(u : Sp n), e i⟫ * ⟪(u : Sp n), e i⟫) - ((n : ℝ) + 1) / n * ∑ i, l (x i) * p (x i)) +
        ((n : ℝ) + 1) / n * (⟪(u : Sp n), sv l x⟫ * ⟪(u : Sp n), sv p x⟫) := fun u => by
    have s := mul_self_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    have a1 : ∀ g : ℝ → ℝ, ∑ i, √((n : ℝ) + 1) * (u : Sp n) i * g (x i) = √((n : ℝ) + 1) * ⟪(u : Sp n), sv g x⟫ := fun g => by
      rw [SamplerRun.inner_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [sv]; ring
    have a2 : ∑ i, q (x i) * (√((n : ℝ) + 1) * (u : Sp n) i) ^ 2 =
      ∑ i, ((n : ℝ) + 1) * q (x i) * (⟪(u : Sp n), e i⟫ * ⟪(u : Sp n), e i⟫) :=
      Finset.sum_congr rfl fun i _ => by rw [← ue, mul_pow, sq (√((n : ℝ) + 1)), s]; ring
    rw [second P S hn, Av_eq, Av_eq, Av_eq, Av_eq]
    simp only [co, pw]
    rw [a1 l, a1 p, a2]
    generalize ⟪(u : Sp n), sv l x⟫ = b
    generalize ⟪(u : Sp n), sv p x⟫ = d
    generalize ∑ i, ((n : ℝ) + 1) * q (x i) * (⟪(u : Sp n), e i⟫ * ⟪(u : Sp n), e i⟫) = Q
    generalize ∑ i, l (x i) * p (x i) = T
    have k : ((n : ℝ) + 1) / n * (√((n : ℝ) + 1) * b / ((n : ℝ) + 1)) * (√((n : ℝ) + 1) * d / ((n : ℝ) + 1)) = b * d / n := by
      calc _ = (√((n : ℝ) + 1) * √((n : ℝ) + 1)) * (b * d) / (n * ((n : ℝ) + 1)) := by field_simp
        _ = _ := by rw [s]; field_simp
    rw [k]; field_simp
  have I1 : Integrable (fun u : Dir (Sp n) => ∑ i, ((n : ℝ) + 1) * q (x i) * (⟪(u : Sp n), e i⟫ * ⟪(u : Sp n), e i⟫))
    (unif (Sp n)) :=
    int (by fun_prop)
  have I2 : Integrable (fun u : Dir (Sp n) => ⟪(u : Sp n), sv l x⟫ * ⟪(u : Sp n), sv p x⟫) (unif (Sp n)) := int (by fun_prop)
  have s1 := integral_add (I1.sub (integrable_const (((n : ℝ) + 1) / n * ∑ i, l (x i) * p (x i))))
    (I2.const_mul (((n : ℝ) + 1) / n))
  have s2 := integral_sub I1 (integrable_const (((n : ℝ) + 1) / n * ∑ i, l (x i) * p (x i)))
  simp only [Pi.sub_apply] at s1
  simp only [pt]
  rw [s1, s2, integral_const, probReal_univ, one_smul, integral_const_mul, SphereMoments.second_pair, fr,
    integral_finsetSum _ fun i _ => int (by fun_prop)]
  have s3 : ∀ i, ∫ u : Dir (Sp n), ((n : ℝ) + 1) * q (x i) * (⟪(u : Sp n), e i⟫ * ⟪(u : Sp n), e i⟫) ∂unif (Sp n) = q (x i) :=
    fun i => by
    rw [integral_const_mul, SphereMoments.second_pair, ee, fr]; field_simp
  have s4 : ⟪sv l x, sv p x⟫ = ∑ i, l (x i) * p (x i) := by
    rw [SamplerRun.inner_sum]; rfl
  simp only [s3]
  rw [s4]
  have : ∀ i, L (x i) - ∫ t, L t ∂pr L = q (x i) - l (x i) * p (x i) := fun i => (S.eq (x i)).symm
  simp only [this]
  rw [Finset.sum_sub_distrib]
  field_simp; ring

end RTS.MeanLang
