import RTS.Bias.RandomLength.RandomSchemeEveryTarget
import RTS.Bias.NoisySchemes.ScoreEvaluationMean

/-!
# The noise shift of other splittings for every regular target (paper: `prop:noisy-scheme`)

Every statement holds for every regular target in dimension `D ≥ 2` and every trajectory length `S > 0`.

* `noisy_any`: the chains whose steps are drawn from finitely many palindromic steps, with noisy scores and shared end kicks,
  are uniformly ergodic, the bias of the stationary law is `h² ∑ p_j ⟨a_j, f⟩ + κ̄ η Cov(f, L) + o(h²)`, and the noise shifts
  the means of all records inside a trajectory by the same `κ̄ η Cov(f, L)` up to `o(h²)`. If the target is radial, then the
  stationary laws are invariant under rotations.
* `one_any`: one palindromic step, with the noise constant `(2 α₀)³ + ∑ λ_e³`.
* `rdkd_noisy_any`: RDKD with merged kicks, with the constant `13/16`.
* `gauss_rdkd_any`: RDKD on the standard Gaussian in every dimension `D ≥ 2`.
* `logistic_rdkd`: RDKD on logistic regression with a Gaussian prior, a target without any symmetry.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.NanyScheme

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity ShadowWord BiasKernel BiasMain BiasTame BiasSource BiasRun
    BiasDrift MixtWord BiasPot
open BiasErgodic BiasHarris BiasAbstract MixtBias MixtLimit BiasGauss
open NmixWord NmixMerge NmixLocal NmixSum NmixChain NmixScheme NmixConst NmixMain NanyErg NanyMix
open BiasNoise (Pot covL)
open GaussianStart (L0)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

variable {L : E → ℝ} {m b M Γ γ S Sg lam : ℝ}

section general

variable [Nontrivial E] {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] (P : Measure J)
    [IsProbabilityMeasure P] {α : J → ℝ} {T : J → List Sub}

/-- **`prop:noisy-scheme`(i), (ii), (iv)** for every regular target in dimension `D ≥ 2` and every `S > 0`. Every step draws its
scheme with probability `P {j}`, independently of everything else, and end kicks that meet share one evaluation. The last clause
is the invariance under rotations for radial targets. -/
theorem noisy_any (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) (S0 : 0 < S) (Sg0 : 0 ≤ Sg)
    (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : J → E → ℝ,
      (∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → Erg (Xk L α T S K σ P) (wt lam) C ρ M' (μ K σ)) ∧
      (∀ j, Pot L S lam (src L (fw (α j) (T j)) S) (a j)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * (∑ j, P.real {j} * ∫ x, a j x * f x ∂pos L +
          nn⁻¹ * σ ^ 2 / 12 * kb α T P * covL L f)| ≤ ε * (S / K) ^ 2) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ (n : ℕ) (o : Option J), n + o.toList.length ≤ K → ∀ r,
          0 ≤ r → r ≤ 1 →
        ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
          |∫ x, rc L α T P S K σ n o r f x ∂μ K σ - ∫ x, rc L α T P S K 0 n o r f x ∂μ K 0 -
            (S / K) ^ 2 * (nn⁻¹ * σ ^ 2 / 12 * kb α T P * covL L f)| ≤ ε * (S / K) ^ 2) ∧
      ((∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) → ∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ g : E ≃ₗᵢ[ℝ] E, (μ K σ).map g = μ K σ) := by
  obtain ⟨q, K₁, C, ρ, M₁, K₀, H⟩ := erg_any (Sg := Sg) P h hD hT S0 Sg0 l0
  have H' : ∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → Drift (Xk L α T S K σ P) (wt lam) q K₁ ∧
      ∃ μ, Erg (Xk L α T S K σ P) (wt lam) C ρ M₁ μ ∧
        ((∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) → ∀ g : E ≃ₗᵢ[ℝ] E, μ.map g = μ) := fun K hK σ σ0 σ1 =>
    H K hK σ (by rw [abs_of_nonneg σ0]; exact σ1)
  choose! μ hμ using fun K hK σ σ0 σ1 => (H' K hK σ σ0 σ1).2
  choose a ha using fun j => pot_any h hD (stp_scheme h hD (hT j)) S0 l0
  have B : ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
      |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * (∑ j, P.real {j} * ∫ x, a j x * f x ∂pos L +
        nn⁻¹ * σ ^ 2 / 12 * kb α T P * covL L f)| ≤ ε * (S / K) ^ 2 := fun ε ε0 =>
    bias_x P h hD hT S0 Sg0 l0 (fun K hK σ σ0 σ1 => (H' K hK σ σ0 σ1).1) (fun K hK σ σ0 σ1 => (hμ K hK σ σ0 σ1).1) ha ε0
  exact ⟨C, ρ, M₁, K₀, μ, a, fun K hK σ σ0 σ1 => (hμ K hK σ σ0 σ1).1, ha, fun ε ε0 => eventually_atTop.mp (B ε ε0),
    fun ε ε0 => eventually_atTop.mp (record_shift P h hD hT S0 Sg0 l0 ha B ε0), fun hrot K hK σ σ0 σ1 g =>
      (hμ K hK σ σ0 σ1).2 hrot g⟩

end general

/-- **One palindromic step** (`prop:noisy-scheme`(iii)) with end kicks of arc `α₀` and inner word `T₀`, for every regular target.
The noise constant is `(2 α₀)³ + ∑ λ_e³`. This is `1` for DKD (`stp_dkd`, `cub_dkd`), `1/4` for KDK with independent half-kicks
(`stp_kdk`, `cub_kdk`) and `1` for KDK with one evaluation per position (`stp_cached`). -/
theorem one_any (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {α₀ : ℝ} {T₀ : List Sub} (hT : Stp α₀ T₀) (S0 : 0 < S)
    (Sg0 : 0 ≤ Sg) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg →
        Erg (Xk L (fun _ : Unit => α₀) (fun _ => T₀) S K σ (dirac ())) (wt lam) C ρ M' (μ K σ)) ∧
      Pot L S lam (src L (fw α₀ T₀) S) a ∧
      (∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * (∫ x, a x * f x ∂pos L +
          nn⁻¹ * σ ^ 2 / 12 * ((2 * α₀) ^ 3 + cub T₀) * covL L f)| ≤ ε * (S / K) ^ 2) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ (n : ℕ) (o : Option Unit), n + o.toList.length ≤ K → ∀ r,
          0 ≤ r → r ≤ 1 →
        ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
          |∫ x, rc L (fun _ : Unit => α₀) (fun _ => T₀) (dirac ()) S K σ n o r f x ∂μ K σ -
            ∫ x, rc L (fun _ : Unit => α₀) (fun _ => T₀) (dirac ()) S K 0 n o r f x ∂μ K 0 -
              (S / K) ^ 2 * (nn⁻¹ * σ ^ 2 / 12 * ((2 * α₀) ^ 3 + cub T₀) * covL L f)| ≤ ε * (S / K) ^ 2) ∧
      ((∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) → ∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ g : E ≃ₗᵢ[ℝ] E, (μ K σ).map g = μ K σ) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, ρ, M', K₀, μ, a, h1, h2, h3, h4, h5⟩ := noisy_any (dirac ()) (α := fun _ : Unit => α₀) (T := fun _ => T₀) h hD
      (fun _ => hT) S0 Sg0 l0
  have p1 : (dirac ()).real {()} = 1 := by
    have := sum_p (dirac ())
    rwa [Finset.univ_unique, Finset.sum_singleton] at this
  have k : kb (fun _ : Unit => α₀) (fun _ => T₀) (dirac ()) = (2 * α₀) ^ 3 + cub T₀ := by
    rw [kb_eq _ fun _ => hT, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton]
    change (dirac ()).real {()} * (dirac ()).real {()} * _ = _
    rw [p1]; ring
  rw [k] at h3 h4
  refine ⟨C, ρ, M', K₀, μ, a (), h1, h2 (), fun ε ε0 => ?_, h4, h5⟩
  obtain ⟨K₁, H⟩ := h3 ε ε0
  refine ⟨K₁, fun K hK σ σ0 σ1 f mf hf => ?_⟩
  have := H K hK σ σ0 σ1 f mf hf
  rw [Finset.univ_unique, Finset.sum_singleton] at this
  change |_ - _ - (S / K : ℝ) ^ 2 * ((dirac ()).real {()} * ∫ x, a () x * f x ∂pos L + _)| ≤ _ at this
  rwa [p1, one_mul] at this

/-- **RDKD with merged kicks**, for every regular target. Every step is DKD or KDK with probability `1/2`, and half-kicks that
meet share one evaluation. -/
theorem rdkd_noisy_any (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (l0 : 0 < lam) :
    haveI := coin_prob (p := 1 / 2) (by norm_num) (by norm_num)
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a a' : E → ℝ,
      (∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → Erg (Xk L ra rT S K σ (coin (1 / 2))) (wt lam) C ρ M' (μ K σ)) ∧
      Pot L S lam (src L (DKD 1) S) a ∧ Pot L S lam (src L (KDK 1) S) a' ∧
      (∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * (1 / 2 * ∫ x, a x * f x ∂pos L + 1 / 2 * ∫ x, a' x * f x ∂pos L +
          nn⁻¹ * σ ^ 2 / 12 * (13 / 16) * covL L f)| ≤ ε * (S / K) ^ 2) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ (n : ℕ) (o : Option Bool), n + o.toList.length ≤ K → ∀ r,
          0 ≤ r → r ≤ 1 →
        ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
          |∫ x, rc L ra rT (coin (1 / 2)) S K σ n o r f x ∂μ K σ - ∫ x, rc L ra rT (coin (1 / 2)) S K 0 n o r f x ∂μ K 0 -
            (S / K) ^ 2 * (nn⁻¹ * σ ^ 2 / 12 * (13 / 16) * covL L f)| ≤ ε * (S / K) ^ 2) ∧
      ((∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) → ∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ g : E ≃ₗᵢ[ℝ] E, (μ K σ).map g = μ K σ) := by
  haveI := coin_prob (p := 1 / 2) (by norm_num) (by norm_num)
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, ρ, M', K₀, μ, a, h1, h2, h3, h4, h5⟩ := noisy_any (coin (1 / 2)) h hD stp_rdkd S0 Sg0 l0
  have p1 := (coin_true (p := 1 / 2) (by norm_num)).1
  have p2 := (coin_true (p := 1 / 2) (by norm_num)).2 (by norm_num)
  have e1 : src L (fw (ra true) (rT true)) S = src L (DKD 1) S := funext fun x => src_rdkd L true S x
  have e2 : src L (fw (ra false) (rT false)) S = src L (KDK 1) S := funext fun x => src_rdkd L false S x
  have b1 := h2 true
  have b2 := h2 false
  rw [e1] at b1
  rw [e2] at b2
  rw [kb_rdkd] at h3 h4
  refine ⟨C, ρ, M', K₀, μ, a true, a false, h1, b1, b2, fun ε ε0 => ?_, h4, h5⟩
  obtain ⟨K₁, H⟩ := h3 ε ε0
  refine ⟨K₁, fun K hK σ σ0 σ1 f mf hf => ?_⟩
  have := H K hK σ σ0 σ1 f mf hf
  rw [Fintype.sum_bool, p1, p2, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this
  exact this

/-- **RDKD on the Gaussian target** in every dimension `D ≥ 2`, at every `S > 0`: the clean part of the bias is `1/4` of that of
DKD, and the noise constant is `13/16` at the trajectory ends and at all records. -/
theorem gauss_rdkd_any (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (l0 : 0 < lam) :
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
  obtain ⟨C, ρ, M', K₀, μ, a, a', h1, e2, e3, h3, h4, h5⟩ := rdkd_noisy_any (L := (L0 : E → ℝ)) tame_L0 hD S0 Sg0 l0
  have ek : a' = fun x => -(1 / 2) * a x := by
    have := pot_gauss hD S0 l0 e2 e3
    rwa [const_KDK.2, show (12 : ℝ) * -(1 / 24) = -(1 / 2) by norm_num] at this
  refine ⟨C, ρ, M', K₀, μ, a, fun K hK σ σ0 σ1 => ⟨h1 K hK σ σ0 σ1, h5 rot_L0 K hK σ σ0 σ1⟩, e2, fun ε ε0 => ?_, h4⟩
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

/-- **RDKD on logistic regression with a Gaussian prior**: `L x = ⟨x, A x⟩/2 + ∑ log(1 + e^{⟨v_i, x⟩}) + C₀` for a symmetric
positive definite `A` and any vectors `v_i`. This is a regular target, in general without any symmetry. -/
theorem logistic_rdkd (hD : 2 ≤ Module.finrank ℝ E) {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (lm0 : 0 < lm)
    (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) {ι : Type*} [Fintype ι] (v : ι → E) :
    haveI := coin_prob (p := 1 / 2) (by norm_num) (by norm_num)
    ∃ L : E → ℝ, (∃ C₀ : ℝ, ∀ x, L x = ⟪x, A x⟫ / 2 + ∑ i, log (1 + exp ⟪v i, x⟫) + C₀) ∧ IsProbabilityMeasure (pos L) ∧
      ∀ S lam Sg : ℝ, 0 < S → 0 < lam → 0 ≤ Sg →
        ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a a' : E → ℝ,
          (∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → Erg (Xk L ra rT S K σ (coin (1 / 2))) (wt lam) C ρ M' (μ K σ)) ∧
          Pot L S lam (src L (DKD 1) S) a ∧ Pot L S lam (src L (KDK 1) S) a' ∧
          ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
            |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * (1 / 2 * ∫ x, a x * f x ∂pos L +
              1 / 2 * ∫ x, a' x * f x ∂pos L + nn⁻¹ * σ ^ 2 / 12 * (13 / 16) * covL L f)| ≤ ε * (S / K) ^ 2 := by
  haveI := coin_prob (p := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C₀, m, b, M, Γ, γ, h⟩ := GapMix.logistic sA lm0 hA v
  refine ⟨_, ⟨C₀, fun x => by simp only [add_zero]⟩, h.prob, fun S lam Sg S0 l0 Sg0 => ?_⟩
  obtain ⟨C, ρ, M', K₀, μ, a, a', h1, h2, h3, h4, -⟩ := rdkd_noisy_any h hD S0 Sg0 l0
  exact ⟨C, ρ, M', K₀, μ, a, a', h1, h2, h3, h4⟩

end RTS.NanyScheme
