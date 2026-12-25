import RTS.Bias.NoisySchemes.NoiseShiftWithRecords
import RTS.Bias.NoisySchemes.LongTrajectoryNoiseConstant

/-!
# The noise shift of KDK and RDKD (paper: `prop:noisy-scheme`)

`one_scheme`: one palindromic step with end kicks of arc `α₀` and inner word `T₀`, with the noise constant `(2 α₀)³ + ∑
λ_e³`. This is `1` for DKD, `1/4` for KDK with independent half-kicks and `1` for KDK with one evaluation per position.
`rdkd_scheme`: RDKD with merged kicks, with the constant `13/16`. `gauss_rdkd`: RDKD on the Gaussian target, which shows that
the hypotheses can hold. There the coefficient of the clean part is `1/4` of that of DKD.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.NmixCases

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity ShadowWord BiasKernel BiasMain BiasTame BiasSource BiasRun
    BiasDrift MixtWord BiasPot
open BiasErgodic BiasHarris BiasAbstract MixtBias MixtLimit BiasGauss
open NmixWord NmixMerge NmixLocal NmixSum NmixChain NmixScheme NmixConst
open BiasNoise (Pot covL)
open GaussianStart (L0)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E]

local notation "nn" => (cod E : ℝ)

variable {L : E → ℝ} {m b M Γ γ S Sg lam : ℝ}

/-- **One composition.** Both versions of the score evaluations: with `α₀ = 0` every kick has its own noise, and otherwise
the end kicks that meet share one evaluation. -/
theorem one_scheme (hrot : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E) {α₀ : ℝ}
    {T₀ : List Sub}
    (hT : Stp α₀ T₀) (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → Erg (Xk L (fun _ : Unit => α₀) (fun _ => T₀) S K σ (dirac ())) (wt lam) C ρ M' (μ K σ) ∧
        ∀ g : E ≃ₗᵢ[ℝ] E, (μ K σ).map g = μ K σ) ∧ Pot L S lam (src L (fw α₀ T₀) S) a ∧
      (∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * (∫ x, a x * f x ∂pos L +
          nn⁻¹ * σ ^ 2 / 12 * ((2 * α₀) ^ 3 + cub T₀) * covL L f)| ≤ ε * (S / K) ^ 2) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ (n : ℕ) (o : Option Unit), n + o.toList.length ≤ K → ∀ r,
          0 ≤ r → r ≤ 1 →
        ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
          |∫ x, rc L (fun _ : Unit => α₀) (fun _ => T₀) (dirac ()) S K σ n o r f x ∂μ K σ -
            ∫ x, rc L (fun _ : Unit => α₀) (fun _ => T₀) (dirac ()) S K 0 n o r f x ∂μ K 0 -
              (S / K) ^ 2 * (nn⁻¹ * σ ^ 2 / 12 * ((2 * α₀) ^ 3 + cub T₀) * covL L f)| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨C, ρ, M', K₀, μ, a, h1, h2, h3, h4⟩ := noisy_scheme (dirac ()) (α := fun _ : Unit => α₀) (T := fun _ => T₀) hrot h hD
      (fun _ => hT) S0 Sg0 l0
  have p1 : (dirac ()).real {()} = 1 := by
    have := sum_p (dirac ())
    rwa [Finset.univ_unique, Finset.sum_singleton] at this
  have k : kb (fun _ : Unit => α₀) (fun _ => T₀) (dirac ()) = (2 * α₀) ^ 3 + cub T₀ := by
    rw [kb_eq _ fun _ => hT, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton]
    change (dirac ()).real {()} * (dirac ()).real {()} * _ = _
    rw [p1]; ring
  rw [k] at h3 h4
  refine ⟨C, ρ, M', K₀, μ, a (), h1, h2 (), fun ε ε0 => ?_, h4⟩
  obtain ⟨K₁, H⟩ := h3 ε ε0
  refine ⟨K₁, fun K hK σ σ0 σ1 f mf hf => ?_⟩
  have := H K hK σ σ0 σ1 f mf hf
  rw [Finset.univ_unique, Finset.sum_singleton] at this
  change |_ - _ - (S / K : ℝ) ^ 2 * ((dirac ()).real {()} * ∫ x, a () x * f x ∂pos L + _)| ≤ _ at this
  rwa [p1, one_mul] at this

/-- **RDKD with merged kicks.** Every step is DKD or KDK with probability `1/2`, and half-kicks that meet share one
evaluation. -/
theorem rdkd_scheme (hrot : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E)
    (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (l0 : 0 < lam) :
    haveI := coin_prob (p := 1 / 2) (by norm_num) (by norm_num)
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a a' : E → ℝ,
      (∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → Erg (Xk L ra rT S K σ (coin (1 / 2))) (wt lam) C ρ M' (μ K σ) ∧
        ∀ g : E ≃ₗᵢ[ℝ] E, (μ K σ).map g = μ K σ) ∧ Pot L S lam (src L (DKD 1) S) a ∧ Pot L S lam (src L (KDK 1) S) a' ∧
      (∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * (1 / 2 * ∫ x, a x * f x ∂pos L + 1 / 2 * ∫ x, a' x * f x ∂pos L +
          nn⁻¹ * σ ^ 2 / 12 * (13 / 16) * covL L f)| ≤ ε * (S / K) ^ 2) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ (n : ℕ) (o : Option Bool), n + o.toList.length ≤ K → ∀ r,
          0 ≤ r → r ≤ 1 →
        ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
          |∫ x, rc L ra rT (coin (1 / 2)) S K σ n o r f x ∂μ K σ - ∫ x, rc L ra rT (coin (1 / 2)) S K 0 n o r f x ∂μ K 0 -
            (S / K) ^ 2 * (nn⁻¹ * σ ^ 2 / 12 * (13 / 16) * covL L f)| ≤ ε * (S / K) ^ 2 := by
  haveI := coin_prob (p := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C, ρ, M', K₀, μ, a, h1, h2, h3, h4⟩ := noisy_scheme (coin (1 / 2)) hrot h hD stp_rdkd S0 Sg0 l0
  have p1 := (coin_true (p := 1 / 2) (by norm_num)).1
  have p2 := (coin_true (p := 1 / 2) (by norm_num)).2 (by norm_num)
  have e1 : src L (fw (ra true) (rT true)) S = src L (DKD 1) S := funext fun x => src_rdkd L true S x
  have e2 : src L (fw (ra false) (rT false)) S = src L (KDK 1) S := funext fun x => src_rdkd L false S x
  have b1 := h2 true
  have b2 := h2 false
  rw [e1] at b1
  rw [e2] at b2
  rw [kb_rdkd] at h3 h4
  refine ⟨C, ρ, M', K₀, μ, a true, a false, h1, b1, b2, fun ε ε0 => ?_, h4⟩
  obtain ⟨K₁, H⟩ := h3 ε ε0
  refine ⟨K₁, fun K hK σ σ0 σ1 f mf hf => ?_⟩
  have := H K hK σ σ0 σ1 f mf hf
  rw [Fintype.sum_bool, p1, p2, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this
  exact this

/-- **RDKD on the Gaussian target**, at every `S > 0`: the clean part of the bias is `1/4` of that of DKD, and the noise
constant is `13/16` at the trajectory ends and at all records. -/
theorem gauss_rdkd (hD : 3 ≤ Module.finrank ℝ E) (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (l0 : 0 < lam) :
    haveI := coin_prob (p := 1 / 2) (by norm_num) (by norm_num)
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → Erg (Xk (L0 : E → ℝ) ra rT S K σ (coin (1 / 2))) (wt lam) C ρ M' (μ K σ) ∧
        ∀ g : E ≃ₗᵢ[ℝ] E, (μ K σ).map g = μ K σ) ∧ Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      (∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * (1 / 4 * ∫ x, a x * f x ∂stdGaussian E +
          nn⁻¹ * σ ^ 2 / 12 * (13 / 16) * covL L0 f)| ≤ ε * (S / K) ^ 2) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ (n : ℕ) (o : Option Bool), n + o.toList.length ≤ K → ∀ r,
          0 ≤ r → r ≤ 1 →
        ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
          |∫ x, rc L0 ra rT (coin (1 / 2)) S K σ n o r f x ∂μ K σ - ∫ x, rc L0 ra rT (coin (1 / 2)) S K 0 n o r f x ∂μ K 0 -
            (S / K) ^ 2 * (nn⁻¹ * σ ^ 2 / 12 * (13 / 16) * covL L0 f)| ≤ ε * (S / K) ^ 2 := by
  haveI := coin_prob (p := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C, ρ, M', K₀, μ, a, a', h1, e2, e3, h3, h4⟩ := rdkd_scheme (L := (L0 : E → ℝ)) rot_L0 tame_L0 hD S0 Sg0 l0
  have ek : a' = fun x => -(1 / 2) * a x := by
    refine same rot_L0 tame_L0 hD S0 l0 e3 ⟨continuous_const.mul e2.cont, ?_, fun x => ?_, ?_⟩
    · obtain ⟨A, hA⟩ := e2.bd
      refine ⟨1 / 2 * A, fun x => ?_⟩
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hA x) (by norm_num)
    · rw [integral_const_mul, src_gauss (KDK 1), const_KDK.2, ← e2.eq x]; ring
    · rw [integral_const_mul, e2.mean, mul_zero]
  refine ⟨C, ρ, M', K₀, μ, a, h1, e2, fun ε ε0 => ?_, h4⟩
  obtain ⟨K₁, H⟩ := h3 ε ε0
  refine ⟨K₁, fun K hK σ σ0 σ1 f mf hf => ?_⟩
  have r := H K hK σ σ0 σ1 f mf hf
  rw [pos_L0] at r
  have e : 1 / 2 * ∫ x, a x * f x ∂stdGaussian E + 1 / 2 * ∫ x, a' x * f x ∂stdGaussian E = 1 / 4 * ∫ x,
      a x * f x ∂stdGaussian E := by
    rw [ek]
    simp only [mul_assoc]
    rw [integral_const_mul]; ring
  rwa [e] at r

end RTS.NmixCases
