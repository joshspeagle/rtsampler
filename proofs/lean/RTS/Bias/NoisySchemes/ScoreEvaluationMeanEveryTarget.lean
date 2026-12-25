import RTS.Bias.NoisySchemes.NoiseShiftEveryTarget

/-!
# The mean over all score evaluations of RDKD for every regular target (paper: `prop:noisy-scheme`(iv))

`reads_any`: for every regular target in dimension `D ≥ 2` and every `S > 0` the noise shifts the mean over all score evaluations
of RDKD by `(13/16) η Cov(f, L)` up to `o(h²)`. The mean number of evaluations of a trajectory is `(5K + 1)/4` from every start.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.NanyReads

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity ShadowWord BiasKernel BiasMain BiasTame BiasSource BiasRun
open BiasDrift MixtWord BiasPot BiasErgodic BiasHarris BiasAbstract MixtBias MixtLimit
open NmixWord NmixMerge NmixLocal NmixSum NmixChain NmixRecord NmixScheme NmixConst NmixReads NanyScheme
open BiasNoise (Pot covL)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

variable {L : E → ℝ} {m b M Γ γ S Sg lam : ℝ}

/-- **The mean over all score evaluations of RDKD** (`prop:noisy-scheme`(iv)) for every regular target in dimension `D ≥ 2`. The
stationary laws `μ K σ` are those of `NanyScheme.rdkd_noisy_any`, because they are unique. The sum of `f` over all score
evaluations of a trajectory, divided by the mean number `(5K + 1)/4` of evaluations, has the noise shift `(13/16) η Cov(f, L)`,
uniformly in the noise level and in `f`. -/
theorem reads_any (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (l0 : 0 < lam) :
    haveI := coin_prob (p := 1 / 2) (by norm_num) (by norm_num)
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E,
      (∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → Erg (Xk L ra rT S K σ (coin (1 / 2))) (wt lam) C ρ M' (μ K σ) ∧
        ∀ x, rd L (coin (1 / 2)) S K σ (fun _ => 1) x = (5 * K + 1) / 4) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |(∫ x, rd L (coin (1 / 2)) S K σ f x ∂μ K σ) / ((5 * K + 1) / 4) -
            (∫ x, rd L (coin (1 / 2)) S K 0 f x ∂μ K 0) / ((5 * K + 1) / 4) -
          (S / K) ^ 2 * (nn⁻¹ * σ ^ 2 / 12 * (13 / 16) * covL L f)| ≤ ε * (S / K) ^ 2 := by
  haveI := coin_prob (p := 1 / 2) (by norm_num) (by norm_num)
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, ρ, M', K₀, μ, a, a', h1, e2, e3, h3, h4, -⟩ := rdkd_noisy_any h hD S0 Sg0 l0
  have p1 := (coin_true (p := 1 / 2) (by norm_num)).1
  have p2 : (coin (1 / 2)).real {false} = 1 / 2 := by
    rw [(coin_true (p := 1 / 2) (by norm_num)).2 (by norm_num)]; norm_num
  obtain ⟨K₂, hK₂⟩ := exists_nat_ge S
  have T1 : ∀ K : ℕ, max K₂ 1 ≤ K → 0 < K ∧ S / K ≤ 1 := fun K hK => by
    have k2 : K₂ ≤ K := (le_max_left _ _).trans hK
    have k0 : 0 < K := (le_max_right _ _).trans hK
    refine ⟨k0, ?_⟩
    rw [div_le_one (by exact_mod_cast k0)]
    exact hK₂.trans (by exact_mod_cast k2)
  refine ⟨C, ρ, M', max K₀ (max K₂ 1), μ, fun K hK σ σ0 σ1 => ⟨h1 K ((le_max_left _ _).trans hK) σ σ0 σ1, fun x => ?_⟩,
    fun ε ε0 => ?_⟩
  · obtain ⟨K0, t1⟩ := T1 K ((le_max_right _ _).trans hK)
    exact rd_one _ h p1 p2 S0 K0 t1 σ x
  obtain ⟨K₁, H⟩ := h4 ε ε0
  refine ⟨max (max K₁ K₀) (max K₂ 1), fun K hK σ σ0 σ1 f mf hf => ?_⟩
  have k1 : K₁ ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans hK)
  have k0 : K₀ ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans hK)
  obtain ⟨K0, t1⟩ := T1 K ((le_max_right _ _).trans hK)
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have t0 : 0 ≤ S / K := by positivity
  have I : ∀ σ', 0 ≤ σ' → σ' ≤ Sg → ∀ (n : ℕ) (o : Option Bool), n + o.toList.length ≤ K → ∀ r, 0 ≤ r → r ≤ 1 →
      Integrable (rc L ra rT (coin (1 / 2)) S K σ' n o r f) (μ K σ') := by
    intro σ' s0 s1 n o hn r r0 r1
    have hn' : ((n + o.toList.length : ℕ) : ℝ) * (S / K) ≤ S := by
      have q : ((n + o.toList.length : ℕ) : ℝ) ≤ K := by exact_mod_cast hn
      calc ((n + o.toList.length : ℕ) : ℝ) * (S / K) ≤ K * (S / K) := mul_le_mul_of_nonneg_right q t0
        _ = S := by field_simp
    obtain ⟨b1, b2⟩ := rc_bd (α := ra) (T := rT) (P := coin (1 / 2)) h stp_rdkd σ' t0 t1 (mul_nonneg t0 r0)
      (mul_le_one₀ t1 r0 r1) hn' l0.le mf hf
    exact ((h1 K k0 σ' s0 s1).int.const_mul (exp (lam * (S + 2)))).mono' b1.aestronglyMeasurable
      (.of_forall fun x => (b2 x).2)
  have R := (rd_shift (μ₁ := μ K σ) (μ₀ := μ K 0) (D := (S / K) ^ 2 * (nn⁻¹ * σ ^ 2 / 12 * (13 / 16) * covL L f))
    (δ := ε * (S / K) ^ 2) (σ := σ) (σ' := 0) _ h p1 p2 S0 K0 t1 l0.le mf hf fun n o hn r r0 r1 =>
      ⟨I σ σ0 σ1 n o hn r r0 r1, I 0 le_rfl Sg0 n o hn r r0 r1, by
        rw [one_mul, one_mul]; exact H K k1 σ σ0 σ1 n o hn r r0 r1 f mf hf⟩).2.2
  have N0 : (0 : ℝ) < (5 * K + 1) / 4 := by positivity
  generalize (5 * (K : ℝ) + 1) / 4 = N at R N0 ⊢
  generalize (S / K) ^ 2 * (nn⁻¹ * σ ^ 2 / 12 * (13 / 16) * covL L f) = D at R ⊢
  generalize ∫ x, rd L (coin (1 / 2)) S K σ f x ∂μ K σ = A at R ⊢
  generalize ∫ x, rd L (coin (1 / 2)) S K 0 f x ∂μ K 0 = B at R ⊢
  have e : A / N - B / N - D = (A - B - N * D) / N := by field_simp
  rw [e, abs_div, abs_of_pos N0, div_le_iff₀ N0]
  exact R.trans (le_of_eq (mul_comm _ _))

end RTS.NanyReads
