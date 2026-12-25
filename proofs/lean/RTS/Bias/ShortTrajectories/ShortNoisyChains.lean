import RTS.Bias.ShortTrajectories.ShortNoisyTrajectories
import RTS.Bias.ShortTrajectories.ShortNoisyDoeblin
import RTS.Bias.ShortTrajectories.ShortErgodicity
import RTS.Bias.NoisyChain.TemperingEveryRecord

/-!
# Score noise for the whole class of regular targets, short lengths (paper: `res:tempering`(i), `res:state-noise`, `thm:gauss`, `prop:detemper`)

* `good_noise`: the mean size of the noise vectors of a trajectory is bounded with probability at least one half, uniformly in the number of steps.
* `erg_noise`: the chains with noise are geometrically ergodic with constants that do not depend on the number of steps, on the noise level in its class,
  and on the factor of the score in `[1/2, 2]`.
* `uerg`: hence `BiasSigma.UErgN` holds for every regular target, every class of bounded Lipschitz noise levels, and every length `S ≤ S₀`.
* `const_noise`, `const_step`, `detemper_step`, `state_step`, `grad_step`, `noisy_bias`: the theorems of `BiasSigma` and `BiasTemper` without a hypothesis on ergodicity.
* `gauss_step`: the standard Gaussian in dimension `D ≥ 2`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.GapNoise

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity ShadowGauss BiasHarris BiasAbstract BiasKernel BiasMain BiasTame BiasSource BiasPath BiasRun BiasDrift BiasRadial
  BiasGauss BiasNoise BiasOne BiasExp GaussianStart GapNoisePath GapNoiseDoeblin GapErg

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

local notation "nn" => (cod E : ℝ)

variable (E) in
/-- The mean size of the noise vectors is bounded with probability at least one half. -/
theorem good_noise : ∃ N : ℝ, 0 ≤ N ∧ ∀ K : ℕ, 0 < K → ∃ Gd : Set (Fin K → E), MeasurableSet Gd ∧ ENNReal.ofReal (1 / 2) ≤ noise E K Gd ∧
    ∀ ω ∈ Gd, ∑ k, ‖ω k‖ ≤ N * K := by
  obtain ⟨Q, Q0, H⟩ := noise_small (E := E) (u := 0) (v := 1) one_pos (show (0:ℝ) < 1 / 2 by norm_num)
  refine ⟨(1 + Q) / 2, by positivity, fun K hK => ?_⟩
  have K0 : (0:ℝ) < K := by exact_mod_cast hK
  have mB : MeasurableSet {ω : Fin K → E | Q < 1 / K * ∑ k, (0 + 1 * ‖ω k‖) ^ 2} := measurableSet_lt measurable_const (by fun_prop)
  refine ⟨{ω : Fin K → E | Q < 1 / K * ∑ k, (0 + 1 * ‖ω k‖) ^ 2}ᶜ, mB.compl, ?_, fun ω hω => ?_⟩
  · rw [prob_compl_eq_one_sub mB]
    refine le_trans (le_of_eq ?_) (tsub_le_tsub_left (H K hK) 1)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  · have h1 : 1 / K * ∑ k, (0 + 1 * ‖ω k‖) ^ 2 ≤ Q := not_lt.mp hω
    simp only [zero_add, one_mul] at h1
    rw [one_div, inv_mul_le_iff₀ K0] at h1
    have h2 : ∑ k, ‖ω k‖ ≤ ∑ k : Fin K, (1 + ‖ω k‖ ^ 2) / 2 := Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (‖ω k‖ - 1)]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
    linarith

/-- **Geometric ergodicity with score noise**, for every regular target, all short lengths and every weight. The constants do not depend on the number of
steps, on the admissible noise level and on the factor `a ∈ [1/2, 2]`. -/
theorem erg_noise (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : Pos l) (hd : dsum l = 1) (hk : ksum l = 1) {sb Ls : ℝ}
    (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) : ∃ S₀, 0 < S₀ ∧ S₀ ≤ 1 ∧ ∀ S, 0 < S → S ≤ S₀ → ∀ lam, 0 < lam →
      ∃ q K₁ C ρ M' : ℝ, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ sg : E → ℝ, Lev sg sb Ls → ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 2 →
        Drift (ker ((unif E).prod (noise E K)) (nF (scr L) sg a l S K)) (wt lam) q K₁ ∧
          ∃ μ, Erg (ker ((unif E).prod (noise E K)) (nF (scr L) sg a l S K)) (wt lam) C ρ M' μ := by
  obtain ⟨κ, κ0, -, dob⟩ := doeblin_noise (E := E) hD
  obtain ⟨N, N0, HN⟩ := good_noise E
  obtain ⟨S₀, μ, δ, S0', S1, μ0, δ0, F⟩ := noisy_short h hD hl hd sb0 Ls0 N0 κ0
  refine ⟨S₀, S0', S1, fun S S0 hS lam l0 => ?_⟩
  obtain ⟨q, K₁, q0, q1, k1, K₀, D⟩ := drift h hl hd hk hD S0 sb0 l0
  obtain ⟨R, r, hR, r2, hr⟩ := radius (E := E) q1 k1 l0
  obtain ⟨n, ε, n1, ε0, dob'⟩ := dob r (μ * S) δ (1 / 2) (by linarith) (by positivity) δ0 (by norm_num)
  obtain ⟨C, ρ, e⟩ := erg_of (X := E) q0 q1 k1 ε0 n1 hR
  refine ⟨q, K₁, C, ρ, K₁ / (1 - q), max K₀ 1, fun K hK sg hsg a a1 a2 => ?_⟩
  have K0 : 0 < K := (le_max_right _ _).trans hK
  have d := D K ((le_max_left _ _).trans hK) sg hsg.meas hsg.bd a a1 a2
  have mF : Measurable (nF (scr L) sg a l S K) := meas_nF h.contScr.continuous.measurable hsg.meas a l S K
  haveI : IsMarkovKernel (ker ((unif E).prod (noise E K)) (nF (scr L) sg a l S K)) := markov_ker mF
  obtain ⟨Gd, mG, pG, hG⟩ := HN K K0
  obtain ⟨ν, ν1, ν2⟩ := dob' (Fin K → E) (noise E K) S (fun ω x u => nF (scr L) sg a l S K (x, (u, ω))) Gd S0 (by linarith) mF mG pG
    fun ω hω => F S S0 hS K K0 sg hsg a (by linarith) a2 ω (hG ω hω) r
  exact ⟨d, e _ _ d ⟨ν, ν1, fun z hz => ν2 z (hr z hz)⟩⟩

/-- **Uniform ergodicity with noise for the whole class at short lengths.** The bound `S₀` depends on the target and on the class of noise levels, and not on the weight. -/
theorem uerg (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {sb Ls : ℝ} (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) :
    ∃ S₀, 0 < S₀ ∧ S₀ ≤ 1 ∧ ∀ S, 0 < S → S ≤ S₀ → ∀ lam, 0 < lam → UErgN L S lam fun sg => Lev sg sb Ls := by
  obtain ⟨S₁, S10, S11, H₁⟩ := erg_small h hD (scheme_DKD h hD)
  obtain ⟨S₂, S20, S21, H₂⟩ := erg_noise h hD pos_DKD DKD_sums.1 DKD_sums.2 sb0 Ls0
  refine ⟨min S₁ S₂, lt_min S10 S20, (min_le_left _ _).trans S11, fun S S0 hS lam l0 => ⟨?_, H₂ S S0 (hS.trans (min_le_right _ _)) lam l0⟩⟩
  obtain ⟨q, K₁, C, ρ, M', -, -, D, Er, -⟩ := H₁ S S0 (hS.trans (min_le_left _ _)) lam l0
  exact ⟨q, K₁, C, ρ, M', D, Er⟩

/-! ### The theorems on score noise without a hypothesis on ergodicity -/

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem lev_const {Sg σ : ℝ} (hσ : |σ| ≤ Sg) : Lev (fun _ : E => σ) Sg 0 := ⟨measurable_const, fun _ => hσ, fun _ _ => by simp⟩

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem lev_mul {g : E → ℝ} {sb Ls Sg σ : ℝ} (hg : Lev g sb Ls) (hσ : |σ| ≤ Sg) : Lev (fun x => σ * g x) (Sg * sb) (Sg * Ls) := by
  have Sg0 : 0 ≤ Sg := (abs_nonneg _).trans hσ
  refine ⟨hg.meas.const_mul σ, fun x => ?_, fun x y => ?_⟩
  · rw [abs_mul]; exact mul_le_mul hσ (hg.bd x) (abs_nonneg _) Sg0
  · rw [← mul_sub, abs_mul, mul_assoc]; exact mul_le_mul hσ (hg.lip x y) (abs_nonneg _) Sg0

/-- **A constant noise level tempers the target** (`thm:gauss`, `res:tempering`(i)), for every regular target and every short length. -/
theorem const_noise (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {Sg : ℝ} (Sg0 : 0 ≤ Sg) :
    ∃ S₀, 0 < S₀ ∧ S₀ ≤ 1 ∧ ∀ S, 0 < S → S ≤ S₀ → ∀ lam, 0 < lam →
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Erg (Nc L S K σ) (wt lam) C ρ M' (μ K σ)) ∧ Pot L S lam (src L (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, |σ| ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L - nn⁻¹ / 12 * σ ^ 2 * (S / K) ^ 2 * covL L f| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨S₀, S0, S1, H⟩ := uerg h hD Sg0 le_rfl
  exact ⟨S₀, S0, S1, fun S s0 hS lam l0 => BiasNoise.const_noise h hD s0 l0 Sg0 (H S s0 hS lam l0) fun _ => lev_const⟩

/-- **Weak noise tempers the target at every record** (`res:tempering`(i)), for every regular target and every short length. -/
theorem const_step (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {Sg X : ℝ} (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) :
    ∃ S₀, 0 < S₀ ∧ S₀ ≤ 1 ∧ ∀ S, 0 < S → S ≤ S₀ → ∀ lam, 0 < lam →
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Erg (Nr L S K σ (1 + χ * (S / K) ^ 2) K) (wt lam) C ρ M' (μ K σ χ)) ∧ Pot L S lam (src L (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂Nr L S K σ (1 + χ * (S / K) ^ 2) k x ∂μ K σ χ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, rcd L a (k * (S / K)) x * f x ∂pos L -
          (nn⁻¹ / 12 * σ ^ 2 - χ) * (S / K) ^ 2 * covL L f| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨S₀, S0, S1, H⟩ := uerg h hD Sg0 le_rfl
  exact ⟨S₀, S0, S1, fun S s0 hS lam l0 => BiasNoise.const_step h hD s0 l0 Sg0 X0 (H S s0 hS lam l0) fun _ => lev_const⟩

/-- **The factor `1 + c σ² h²/12` removes the leading noise term at every record** (`prop:detemper`(ii)), for every regular target and every short length. -/
theorem detemper_step (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {Sg : ℝ} (Sg0 : 0 ≤ Sg) :
    ∃ S₀, 0 < S₀ ∧ S₀ ≤ 1 ∧ ∀ S, 0 < S → S ≤ S₀ → ∀ lam, 0 < lam →
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Erg (Nr L S K σ (1 + nn⁻¹ * σ ^ 2 * (S / K) ^ 2 / 12) K) (wt lam) C ρ M' (μ K σ)) ∧ Pot L S lam (src L (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, |σ| ≤ Sg → ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂Nr L S K σ (1 + nn⁻¹ * σ ^ 2 * (S / K) ^ 2 / 12) k x ∂μ K σ - ∫ y, f y ∂pos L -
          (S / K) ^ 2 * ∫ x, rcd L a (k * (S / K)) x * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨S₀, S0, S1, H⟩ := uerg h hD Sg0 le_rfl
  exact ⟨S₀, S0, S1, fun S s0 hS lam l0 => BiasNoise.detemper_step h hD s0 l0 Sg0 (H S s0 hS lam l0) fun _ => lev_const⟩

/-- **A noise level that depends on the position, at every record** (`res:state-noise`(ii)), for every regular target and every short length.
The bound `S₀` depends on the target and on the class of the noise level `g`. -/
theorem state_step (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {sb Ls : ℝ} (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) :
    ∃ S₀, 0 < S₀ ∧ S₀ ≤ 1 ∧ ∀ S, 0 < S → S ≤ S₀ → ∀ lam, 0 < lam → ∀ (g ψ : E → ℝ) (G : E → E), Lev g sb Ls → (∀ x, HasGradientAt ψ (G x) x) → Continuous G →
    ∀ A : ℝ, (∀ x, |ψ x| ≤ A * wt lam x) →
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a aw : E → ℝ,
      (∀ K ≥ K₀, Erg (Nsk L g S K K) (wt lam) C ρ M' (μ K)) ∧
      Pot L S lam (src L (DKD 1) S) a ∧ Pot L S lam (wsrc L S (rest L g G)) aw ∧
      (∃ C' : ℝ, ∀ B : ℝ, 0 < B → (∀ x, |wsrc L S (rest L g G) x| ≤ B * wt lam x) → ∀ x, |aw x| ≤ B * C' * wt lam x) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂Nsk L g S K k x ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, rcd L a (k * (S / K)) x * f x ∂pos L -
          nn⁻¹ / 12 * (S / K) ^ 2 * (cv L f ψ + ∫ x, rcw L (rest L g G) aw (k * (S / K)) x * f x ∂pos L)| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨S₀, S0, S1, H⟩ := uerg h hD sb0 Ls0
  exact ⟨S₀, S0, S1, fun S s0 hS lam l0 g ψ G hg hψ cG A bψ => BiasNoise.state_step h hD s0 l0 sb0 Ls0 hg (H S s0 hS lam l0)
    (fun σ hσ => by simpa only [one_mul] using lev_mul hg hσ) hψ cG bψ⟩

/-- **If `g² ∇L` is a gradient `∇ψ`, the noise adds `(c h²/12) Cov(f, ψ)` to every record**, for every regular target and every short length. -/
theorem grad_step (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {sb Ls : ℝ} (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) :
    ∃ S₀, 0 < S₀ ∧ S₀ ≤ 1 ∧ ∀ S, 0 < S → S ≤ S₀ → ∀ lam, 0 < lam → ∀ (g ψ : E → ℝ), Lev g sb Ls → (∀ x, HasGradientAt ψ (g x ^ 2 • gradient L x) x) →
    ∀ A : ℝ, (∀ x, |ψ x| ≤ A * wt lam x) →
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, Erg (Nsk L g S K K) (wt lam) C ρ M' (μ K)) ∧ Pot L S lam (src L (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂Nsk L g S K k x ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, rcd L a (k * (S / K)) x * f x ∂pos L -
          nn⁻¹ / 12 * (S / K) ^ 2 * cv L f ψ| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨S₀, S0, S1, H⟩ := uerg h hD sb0 Ls0
  exact ⟨S₀, S0, S1, fun S s0 hS lam l0 g ψ hg hψ A bψ => BiasNoise.grad_step h hD s0 l0 sb0 Ls0 hg (H S s0 hS lam l0)
    (fun σ hσ => by simpa only [one_mul] using lev_mul hg hσ) hψ bψ⟩

/-- **The expansion of the stationary law** for the noise level `σ g(x)` and the score factor `1 + χ h²`, for every regular target and every short length. -/
theorem noisy_bias (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {sb Ls Sg X : ℝ} (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) :
    ∃ S₀, 0 < S₀ ∧ S₀ ≤ 1 ∧ ∀ S, 0 < S → S ≤ S₀ → ∀ lam, 0 < lam → ∀ g : E → ℝ, Lev g sb Ls →
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → ℝ → Measure E, ∃ a aₙ : E → ℝ,
      (∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Erg (Nk L g S K σ χ K) (wt lam) C ρ M' (μ K σ χ)) ∧
      BiasNoise.Pot L S lam (src L (DKD 1) S) a ∧ BiasNoise.Pot L S lam (nsrc L S fun x => g x ^ 2) aₙ ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ χ - ∫ y, f y ∂pos L - (S / K) ^ 2 * (∫ x, a x * f x ∂pos L + nn⁻¹ / 12 * σ ^ 2 * ∫ x, aₙ x * f x ∂pos L - χ * covL L f)| ≤
          ε * (S / K) ^ 2 := by
  obtain ⟨S₀, S0, S1, H⟩ := uerg h hD (mul_nonneg Sg0 sb0) (mul_nonneg Sg0 Ls0)
  exact ⟨S₀, S0, S1, fun S s0 hS lam l0 g hg => BiasNoise.noisy_bias h hD s0 l0 Sg0 X0 sb0 Ls0 hg (H S s0 hS lam l0) fun _ => lev_mul hg⟩

/-- **The standard Gaussian** in dimension `D ≥ 2` at short lengths. This is also an instance of all hypotheses of the theorems above. -/
theorem gauss_step (hD : 2 ≤ Module.finrank ℝ E) {Sg X : ℝ} (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) :
    ∃ S₀, 0 < S₀ ∧ S₀ ≤ 1 ∧ ∀ S, 0 < S → S ≤ S₀ → ∀ lam, 0 < lam →
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Erg (Nr (L0 : E → ℝ) S K σ (1 + χ * (S / K) ^ 2) K) (wt lam) C ρ M' (μ K σ χ)) ∧
      Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂Nr (L0 : E → ℝ) S K σ (1 + χ * (S / K) ^ 2) k x ∂μ K σ χ - ∫ y, f y ∂stdGaussian E -
          (S / K) ^ 2 * ∫ x, rcd L0 a (k * (S / K)) x * f x ∂stdGaussian E - (nn⁻¹ / 12 * σ ^ 2 - χ) * (S / K) ^ 2 * covL L0 f| ≤ ε * (S / K) ^ 2 := by
  have := const_step (tame_L0 (E := E)) hD Sg0 X0
  rwa [pos_L0] at this

end RTS.GapNoise
