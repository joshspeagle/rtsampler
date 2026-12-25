import RTS.Bias.NoisySchemes.NoiseShiftEveryTarget
import RTS.Adjusted.OffShell.BlockConstants

/-!
# The block of three steps in every dimension `D ≥ 2` (paper: `cor:block`(ii), (iii), (v))

`ShelBlock.clean`, `ShelBlock.noisy`, `ShelConst.gauss_noisy_coin` and `ShelConst.third` are stated for `D ≥ 3`. The same
statements follow in every dimension `D ≥ 2` from `prop:random-scheme` (`NanyMix.random_any`) and `prop:noisy-scheme`
(`NanyScheme.one_any`, `NanyScheme.noisy_any`), as in the proof in the paper: with `β₂ = 0` the right side of the equation
for the function `a` is zero, so `a = 0`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.RevKBlock

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity ShadowWord ShadowGauss BiasKernel BiasMain BiasTame BiasSource
  BiasRun BiasDrift BiasGauss MixtWord BiasPot
open BiasErgodic BiasHarris BiasAbstract MixtBias MixtLimit
open NmixWord NmixMerge NmixLocal NmixSum NmixChain NmixScheme NmixConst NanyMix NanyScheme
open ShelBlock (inner3 block stp_block const_block src_beta pot_zero pal_block pos_block dsum_block ksum_block)
open ShelConst (kb_coin)
open BiasNoise (Pot covL)
open GaussianStart (L0)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **`cor:block`(ii)** for `D ≥ 2`: on the standard normal target a palindromic composition with nonnegative arcs and `β₂ = 0`
has the bias `o(h²)`, for every trajectory length `S > 0`. -/
theorem clean (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hp : Pos l) (hl : l.reverse = l) (hd : dsum l = 1) (hk : ksum l = 1)
    (hb : beta l = 0) {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E,
      (∀ K ≥ K₀, Erg (Tk L0 l S K) (wt lam) C ρ M' (μ K) ∧ ∀ g : E ≃ₗᵢ[ℝ] E, (μ K).map g = μ K) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂stdGaussian E| ≤ ε * (S / K) ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, ρ, M', K₀, μ, a, e1, e2, e3, e4⟩ := random_any (L := (L0 : E → ℝ)) (l := fun _ : Unit => l) (dirac ()) tame_L0 hD
    (fun _ => hp) (fun _ => hl) (fun _ => hd) (fun _ => hk) S0 l0
  have a0 : a () = fun _ => 0 := by
    have := e2 ()
    rw [src_beta hb] at this
    exact pot_same tame_L0 hD S0 l0 this (pot_zero S)
  refine ⟨C, ρ, M', K₀, μ, fun K hK => ⟨?_, e4 rot_L0 K hK⟩, fun ε ε0 => ?_⟩
  · have := e1 K hK
    rwa [MixtMain.Mk_same (dirac ()) tame_L0 (fun _ => rfl) S K] at this
  · filter_upwards [e3 ε ε0] with K h f mf hf
    have := h f mf hf
    rw [pos_L0] at this
    simpa [a0] using this

/-- The block of three steps satisfies the hypotheses of `clean`. -/
theorem clean_block (hD : 2 ≤ Module.finrank ℝ E) {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E,
      (∀ K ≥ K₀, Erg (Tk L0 block S K) (wt lam) C ρ M' (μ K) ∧ ∀ g : E ≃ₗᵢ[ℝ] E, (μ K).map g = μ K) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂stdGaussian E| ≤ ε * (S / K) ^ 2 :=
  clean hD pos_block pal_block dsum_block ksum_block const_block.2 S0 l0

/-- **`cor:block`(iii)** for `D ≥ 2`: the block with noisy scores, where the two end kicks of neighbouring blocks share one
evaluation. For the arc one the noise constant is `1/12`, at the trajectory ends and at all records. -/
theorem noisy [Nontrivial E] (hD : 2 ≤ Module.finrank ℝ E) {S Sg lam : ℝ} (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E,
      (∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg →
        Erg (Xk (L0 : E → ℝ) (fun _ : Unit => 1 / 6) (fun _ => inner3) S K σ (dirac ())) (wt lam) C ρ M' (μ K σ) ∧
        ∀ g : E ≃ₗᵢ[ℝ] E, (μ K σ).map g = μ K σ) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂stdGaussian E -
          (S / K) ^ 2 * ((cod E : ℝ)⁻¹ * σ ^ 2 / 12 * (1 / 12) * covL L0 f)| ≤ ε * (S / K) ^ 2) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ (n : ℕ) (o : Option Unit), n + o.toList.length ≤ K → ∀ r,
          0 ≤ r → r ≤ 1 → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
          |∫ x, rc L0 (fun _ : Unit => 1 / 6) (fun _ => inner3) (dirac ()) S K σ n o r f x ∂μ K σ -
            ∫ x, rc L0 (fun _ : Unit => 1 / 6) (fun _ => inner3) (dirac ()) S K 0 n o r f x ∂μ K 0 -
              (S / K) ^ 2 * ((cod E : ℝ)⁻¹ * σ ^ 2 / 12 * (1 / 12) * covL L0 f)| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨C, ρ, M', K₀, μ, a, h1, h2, h3, h4, h5⟩ := one_any (L := (L0 : E → ℝ)) tame_L0 hD stp_block S0 Sg0 l0
  have c : (2 * (1 / 6 : ℝ)) ^ 3 + cub inner3 = 1 / 12 := by simp only [inner3, cub]; norm_num
  rw [c] at h3 h4
  have h2' : Pot (L0 : E → ℝ) S lam (src L0 block S) a := h2
  rw [src_beta const_block.2] at h2'
  have a0 : a = fun _ => 0 := pot_same tame_L0 hD S0 l0 h2' (pot_zero S)
  refine ⟨C, ρ, M', K₀, μ, fun K hK σ σ0 σ1 => ⟨h1 K hK σ σ0 σ1, h5 rot_L0 K hK σ σ0 σ1⟩, fun ε ε0 => ?_, h4⟩
  obtain ⟨K₁, H⟩ := h3 ε ε0
  refine ⟨K₁, fun K hK σ σ0 σ1 f mf hf => ?_⟩
  have := H K hK σ σ0 σ1 f mf hf
  rw [pos_L0, a0] at this
  simpa using this

/-- **DKD with probability `p` and KDK otherwise, with noisy scores**, for `D ≥ 2`. On the Gaussian the clean part of the bias
is `(3 p - 1)/2` times that of DKD, and the noise constant is `1 - 3p(1-p)/4`. -/
theorem gauss_noisy_coin [Nontrivial E] {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (hD : 2 ≤ Module.finrank ℝ E) {S Sg lam : ℝ}
    (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (l0 : 0 < lam) :
    haveI := MixtBias.coin_prob p0 p1
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → Erg (Xk (L0 : E → ℝ) ra rT S K σ (MixtBias.coin p)) (wt lam) C ρ M' (μ K σ) ∧
        ∀ g : E ≃ₗᵢ[ℝ] E, (μ K σ).map g = μ K σ) ∧ Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * ((3 * p - 1) / 2 * ∫ x, a x * f x ∂stdGaussian E +
          (cod E : ℝ)⁻¹ * σ ^ 2 / 12 * (1 - 3 / 4 * (p * (1 - p))) * covL L0 f)| ≤ ε * (S / K) ^ 2 := by
  haveI := MixtBias.coin_prob p0 p1
  obtain ⟨C, ρ, M', K₀, μ, a, h1, h2, h3, -, h5⟩ :=
    noisy_any (L := (L0 : E → ℝ)) (MixtBias.coin p) tame_L0 hD stp_rdkd S0 Sg0 l0
  have q1 := (coin_true p0).1
  have q2 := (coin_true p0).2 p1
  have e1 : src (L0 : E → ℝ) (fw (ra true) (rT true)) S = src L0 (DKD 1) S := funext fun x => src_rdkd L0 true S x
  have e2 : src (L0 : E → ℝ) (fw (ra false) (rT false)) S = src L0 (KDK 1) S := funext fun x => src_rdkd L0 false S x
  have b1 := h2 true
  have b2 := h2 false
  rw [e1] at b1
  rw [e2] at b2
  rw [kb_coin p0 p1] at h3
  have ek : a false = fun x => -(1 / 2) * a true x := by
    have := pot_gauss hD S0 l0 b1 b2
    rwa [const_KDK.2, show (12 : ℝ) * -(1 / 24) = -(1 / 2) by norm_num] at this
  refine ⟨C, ρ, M', K₀, μ, a true, fun K hK σ σ0 σ1 => ⟨h1 K hK σ σ0 σ1, h5 rot_L0 K hK σ σ0 σ1⟩, b1, fun ε ε0 => ?_⟩
  obtain ⟨K₁, H⟩ := h3 ε ε0
  refine ⟨K₁, fun K hK σ σ0 σ1 f mf hf => ?_⟩
  have r := H K hK σ σ0 σ1 f mf hf
  rw [Fintype.sum_bool, q1, q2, pos_L0] at r
  have e : p * ∫ x, a true x * f x ∂stdGaussian E + (1 - p) * ∫ x, a false x * f x ∂stdGaussian E =
      (3 * p - 1) / 2 * ∫ x, a true x * f x ∂stdGaussian E := by
    rw [ek]
    simp only [mul_assoc]
    rw [integral_const_mul]; ring
  rwa [e] at r

/-- **`cor:block`(v)** for `D ≥ 2`: DKD with probability `1/3` and KDK with probability `2/3`. The clean part of the bias is
`o(h²)`, and the noise constant is `5/6`. -/
theorem third [Nontrivial E] (hD : 2 ≤ Module.finrank ℝ E) {S Sg lam : ℝ} (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (l0 : 0 < lam) :
    haveI := MixtBias.coin_prob (p := 1 / 3) (by norm_num) (by norm_num)
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E,
      (∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → Erg (Xk (L0 : E → ℝ) ra rT S K σ (MixtBias.coin (1 / 3))) (wt lam) C ρ M' (μ K σ) ∧
        ∀ g : E ≃ₗᵢ[ℝ] E, (μ K σ).map g = μ K σ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂stdGaussian E -
          (S / K) ^ 2 * ((cod E : ℝ)⁻¹ * σ ^ 2 / 12 * (5 / 6) * covL L0 f)| ≤ ε * (S / K) ^ 2 := by
  haveI := MixtBias.coin_prob (p := 1 / 3) (by norm_num) (by norm_num)
  obtain ⟨C, ρ, M', K₀, μ, a, h1, -, h3⟩ := gauss_noisy_coin (E := E) (p := 1 / 3) (by norm_num) (by norm_num) hD S0 Sg0 l0
  refine ⟨C, ρ, M', K₀, μ, h1, fun ε ε0 => ?_⟩
  obtain ⟨K₁, H⟩ := h3 ε ε0
  refine ⟨K₁, fun K hK σ σ0 σ1 f mf hf => ?_⟩
  have r := H K hK σ σ0 σ1 f mf hf
  rwa [show (3 * (1 / 3 : ℝ) - 1) / 2 = 0 by norm_num, zero_mul, zero_add,
    show (1 : ℝ) - 3 / 4 * (1 / 3 * (1 - 1 / 3)) = 5 / 6 by norm_num] at r

/-- The plane satisfies the hypotheses: at `D = 2` the block has the bias `o(h²)` at `S = 1`. -/
theorem plane : ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2)),
      (∀ K ≥ K₀, Erg (Tk L0 block 1 K) (wt 1) C ρ M' (μ K) ∧ ∀ g : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
        (μ K).map g = μ K) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, Measurable f → (∀ x, |f x| ≤ wt 1 x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ (Fin 2))| ≤ ε * (1 / K) ^ 2 :=
  clean_block (by simp) one_pos one_pos

end RTS.RevKBlock
