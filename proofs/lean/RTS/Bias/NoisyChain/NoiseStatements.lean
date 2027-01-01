import RTS.Bias.NoisyChain.NoiseTheoremWording

/-!
# The noise theorems in the words of the paper (paper: `lem:noisy-weights`(ii), `prop:noisy-records`)

* `UE`: the paper calls the chains of a target *uniformly ergodic* at `S` for a set of noise levels if they have stationary laws and the means decay
  geometrically with constants that do not depend on the number of steps, on the noise level in the set and on a factor of the scores between `1/2` and `2`.
* `solve`, `records`: the Poisson equation and the records of the chains with the scores `(1 + χ h²) (s(x) + θ g(x) ζ)` (`prop:noisy-records`).
* `weights_conv`: `E[e^{-W_k} F(z_k)] → F(z(k h))` for every continuous `F`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

set_option linter.unusedSectionVars false

namespace RTS.BiasNoise

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity ShadowGauss BiasHarris BiasAbstract BiasKernel BiasLimit BiasTame BiasOne BiasRun BiasPath
  BiasSource BiasMain BiasPot BiasErgodic BiasExp BiasGauss BiasDrift BiasRadial GaussianStart

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

variable {L : E → ℝ} {g ψ : E → ℝ} {G : E → E} {m b M Γ γ sb Ls S Sg X lam : ℝ}

variable [Nontrivial E]

/-- **Uniformly ergodic at `S` for the noise levels in `Q`**, as in the paper. The chains have stationary laws, and the means decay geometrically with constants
that depend neither on the number of steps, nor on the noise level in `Q`, nor on a factor `r` of the scores between `1/2` and `2`. The chain with exact
trajectories decays to the target. -/
def UE (L : E → ℝ) (S lam : ℝ) (Q : (E → ℝ) → Prop) : Prop :=
  (∃ C ρ : ℝ, Dec (Pk L S) (wt lam) C ρ (pos L)) ∧ ∃ C ρ : ℝ, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ sg : E → ℝ, Q sg → ∀ r : ℝ, 1 / 2 ≤ r → r ≤ 2 →
    ∃ μ, Dec (ker ((unif E).prod (noise E K)) (nF (scr L) sg r (DKD 1) S K)) (wt lam) C ρ μ

theorem UE.mono {Q Q' : (E → ℝ) → Prop} (U : UE L S lam Q) (h : ∀ sg, Q' sg → Q sg) : UE L S lam Q' := by
  obtain ⟨p, C, ρ, K₀, H⟩ := U
  exact ⟨p, C, ρ, K₀, fun K hK sg hg => H K hK sg (h sg hg)⟩

/-- Uniform ergodicity with the drift condition gives the property of the paper. -/
theorem ue_of {Q : (E → ℝ) → Prop} (U : UErgN L S lam Q) : UE L S lam Q := by
  obtain ⟨⟨_, _, C, ρ, _, -, e⟩, _, _, C', ρ', _, K₀, H⟩ := U
  refine ⟨⟨C, ρ, e.prob, e.stat, e.C0, e.r0, e.r1, e.dec⟩, C', ρ', K₀, fun K hK sg hg r r1 r2 => ?_⟩
  obtain ⟨-, μ, e'⟩ := H K hK sg hg r r1 r2
  exact ⟨μ, e'.prob, e'.stat, e'.C0, e'.r0, e'.r1, e'.dec⟩

/-- **`prop:noisy-records`(i)**: the Poisson equation of the chain with exact trajectories has exactly one solution, the sum of `P_Sⁿ q`, with the printed bound. -/
theorem solve (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) {C ρ : ℝ} (d : Dec (Pk L S) (wt lam) C ρ (pos L))
    {q : E → ℝ} (cq : Continuous q) {A : ℝ} (A0 : 0 < A) (hq : ∀ x, |q x| ≤ A * wt lam x) (q0 : ∫ x, q x ∂pos L = 0) :
    ∃ b : E → ℝ, Pot L S lam q b ∧ (∀ x, |b x| ≤ A * C / (1 - ρ) * wt lam x) ∧ (∀ x, HasSum (fun n => ∫ y, q y ∂(Pk L S ^ n) x) (b x)) ∧
      ∀ b' : E → ℝ, Pot L S lam q b' → b' = b := by
  haveI := markov_Pk h S
  obtain ⟨q₁, K₁, -, -, -, D⟩ := drift_flow h hD S0 l0
  have Er := erg_of_decay D d
  obtain ⟨b, cb, bb, eb, b0, sb⟩ := potential h D Er cq A0 hq q0
  have pb : Pot L S lam q b := ⟨cb, ⟨_, bb⟩, eb, b0⟩
  exact ⟨b, pb, fun x => (bb x).trans (le_of_eq (by ring)), sb, fun b' pb' => pb'.unique h D Er pb⟩

/-- **`prop:noisy-records`(ii)**: the scores `(1 + χ h²) (s(x) + θ g(x) ζ)` with `|θ| ≤ Θ`, `|χ| ≤ X`. Here `an` is `ã = a + (c θ²/12) a_g - χ (L - π L)` and `qn` at the time
`T` is `E_u[φ(z_T) - φ(z_0)] + (c θ²/12) E_u ∫₀^T g² s·u - χ (L - P_T L)`. -/
theorem records (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) {Θ : ℝ} (T0 : 0 ≤ Θ) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb)
    (Ls0 : 0 ≤ Ls) (hg : Lev g sb Ls) (U : UE L S lam fun sg => ∃ θ : ℝ, |θ| ≤ Θ ∧ sg = fun x => θ * g x) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → ℝ → Measure E, ∃ a aₙ : E → ℝ,
      (∀ K ≥ K₀, ∀ θ χ : ℝ, |θ| ≤ Θ → |χ| ≤ X → Erg (Nk L g S K θ χ K) (wt lam) C ρ M' (μ K θ χ)) ∧
      Pot L S lam (src L (DKD 1) S) a ∧ Pot L S lam (nsrc L S fun x => g x ^ 2) aₙ ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ θ χ : ℝ, |θ| ≤ Θ → |χ| ≤ X → ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂Nk L g S K θ χ k x ∂μ K θ χ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, (∫ y, an L a aₙ (nn⁻¹ / 12 * θ ^ 2) χ y ∂Pk L (k * (S / K)) x +
          qn L (k * (S / K)) g (nn⁻¹ / 12 * θ ^ 2) χ x) * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨p, q⟩ := id U
  have U' : UErgN L S lam fun sg => ∃ θ : ℝ, |θ| ≤ Θ ∧ sg = fun x => θ * g x := uerg_of_decay h hD S0 l0 (sb := Θ * sb) (Ls := Θ * Ls) (by positivity)
    (fun sg ⟨θ, hθ, e⟩ => by rw [e]; exact lev_smul hg hθ sb0 Ls0) p q
  obtain ⟨C, ρ, M', K₀, μ, a, aₙ, h1, pa, pn, h2⟩ := noisy_bias h hD S0 l0 T0 X0 sb0 Ls0 hg U' fun σ hσ => ⟨σ, hσ, rfl⟩
  exact ⟨C, ρ, M', K₀, μ, a, aₙ, h1, pa, pn, fun ε ε0 => step_bias h hD S0 l0 T0 X0 sb0 Ls0 hg pa pn h2 ε0⟩

theorem markov_Nr (h : Tame L m b M Γ γ) (S : ℝ) (K : ℕ) (σ r : ℝ) : IsMarkovKernel (Nr L S K σ r K) := by
  have e : Nr L S K σ r K = ker ((unif E).prod (noise E K)) (nF (scr L) (fun _ => σ) r (DKD 1) S K) := by
    rw [Nr, nF, DKD_scale (S / K)]
    congr 2
    funext ζ x
    rw [gn, smul_smul, mul_comm]
  rw [e]
  exact markov_ker (meas_nF h.contScr.continuous.measurable measurable_const r (DKD 1) S K)

/-- **`lem:noisy-weights`(ii)**: `E[e^{-W_k} F(z_k)]` tends to `F` at the end of the flow over the arc `k h`, for every continuous `F`, uniformly in the start on
bounded sets, in `k ≤ K`, in the noise level and in the factor `1 + O(h²)`. -/
theorem weights_conv (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {R : ℝ} (S0 : 0 < S) (X0 : 0 ≤ X) (R0 : 0 ≤ R) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls)
    {F : Phase E → ℝ} (cF : Continuous F) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ S ≤ K₀ ∧ ∀ K ≥ K₀, ∀ sg a, Par (E := E) sg a (S / K) sb Ls → |a - 1| ≤ X * (S / K) ^ 2 → ∀ k ≤ K, ∀ z : Phase E, ‖z.1‖ ≤ R →
      |EW L sg a (S / K) k F z - F (fl L (k * (S / K)) z)| ≤ ε := by
  obtain ⟨F', cF', gF', eF⟩ := cut cF (R + S)
  obtain ⟨K₀, k0, s0, H⟩ := avg_conv h hD S0 X0 R0 sb0 Ls0 cF' gF' ε0
  refine ⟨K₀, k0, s0, fun K hK sg a p ha k hk z hz => ?_⟩
  obtain ⟨T0, TS⟩ := len_le (S := S) (k0.trans hK) S0.le hk
  have r := H K hK sg a p ha k hk z hz
  have e1 : EW L sg a (S / K) k F' z = EW L sg a (S / K) k F z := by
    unfold EW
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only []
    rw [eF _ ((disp_run p.t0 k ω z).trans (by linarith))]
  rwa [e1, eF _ ((fl_norm h T0 z).trans (by linarith))] at r

end RTS.BiasNoise
