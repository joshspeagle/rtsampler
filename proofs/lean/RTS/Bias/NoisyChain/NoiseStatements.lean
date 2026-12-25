import RTS.Bias.NoisyChain.NoiseTheoremWording

/-!
# The noise theorems in the words of the paper (paper: `thm:gauss`, `res:tempering`(i), `prop:detemper`(ii), `res:state-noise`(ii), `lem:noisy-weights`(ii),
`prop:noisy-records`)

* `UE`: the paper calls the chains of a target *uniformly ergodic* at `S` for a set of noise levels if they have stationary laws and the means decay
  geometrically with constants that do not depend on the number of steps, on the noise level in the set and on a factor of the scores between `1/2` and `2`.
* `ker_neg`, `UE.sym`: a noise level and its negative give the same chain, because `ζ` and `-ζ` have the same law.
* `ue_radial`: radial targets of the class have the property in dimension `D ≥ 3` at every `S > 0` for all radial noise levels with common bounds.
* `gauss`: the theorem on the standard Gaussian, for `0 ≤ σ ≤ σ̄`, at every record and at the trajectory ends. `tempering`: the same for every target of the
  class whose chains are uniformly ergodic. `detemper`: the scores multiplied by `1 + η`. `state`: a noise level that depends on the position.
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

/-- The noises of a trajectory and their negatives have the same law. -/
theorem noise_neg (K : ℕ) : MeasurePreserving (fun ω : Fin K → E => fun i => -ω i) (noise E K) (noise E K) :=
  measurePreserving_pi (fun _ => stdGaussian E) (fun _ => stdGaussian E) fun _ => ⟨measurable_neg, AvgGauss.map_neg⟩

/-- **A noise level and its negative give the same chain.** -/
theorem ker_neg {s : E → E} (ms : Measurable s) {sg : E → ℝ} (mg : Measurable sg) (a : ℝ) (l : List Sub) (S : ℝ) (K : ℕ) :
    ker ((unif E).prod (noise E K)) (nF s (fun x => -sg x) a l S K) = ker ((unif E).prod (noise E K)) (nF s sg a l S K) := by
  have m1 := meas_nF ms mg a l S K
  have m2 : Measurable (nF s (fun x => -sg x) a l S K) := meas_nF ms (show Measurable fun x => -sg x from mg.neg) a l S K
  have mp : MeasurePreserving (Prod.map (id : Dir E → Dir E) fun ω : Fin K → E => fun i => -ω i) ((unif E).prod (noise E K)) ((unif E).prod (noise E K)) :=
    (MeasurePreserving.id (unif E)).prod (noise_neg K)
  have e : ∀ (x : E) (θ : Dir E × (Fin K → E)), nF s (fun x => -sg x) a l S K (x, θ) = nF s sg a l S K (x, Prod.map id (fun ω : Fin K → E => fun i => -ω i) θ) := by
    intro x θ
    have key : ∀ (T : List Sub) (n : ℕ) (ω : Fin n → E) (z : Phase E),
        run (gn s (fun x => -sg x) a) (moves T ω) z = run (gn s sg a) (moves T fun i => -ω i) z := by
      intro T n
      induction n with
      | zero => intro ω z; rw [moves_zero, moves_zero]; rfl
      | succ n ih =>
        intro ω z
        have e1 : gn s (fun x => -sg x) a (ω 0) = gn s sg a (-ω 0) := by funext y; simp only [gn, neg_smul, smul_neg]
        rw [(run_succ (g := gn s (fun x => -sg x) a) T ω z).1, (run_succ (g := gn s sg a) T (fun i => -ω i) z).1, e1]
        exact ih _ _
    simp only [nF, endp, Prod.map, id]
    rw [key]
  refine Kernel.ext fun x => ?_
  rw [ker_apply m1, ker_apply m2]
  conv_rhs => rw [← mp.map_eq]
  rw [Measure.map_map (show Measurable fun θ => nF s sg a l S K (x, θ) from m1.comp measurable_prodMk_left) mp.measurable]
  congr 1
  funext θ
  exact e x θ

/-- **Uniformly ergodic at `S` for the noise levels in `Q`**, as in the paper. The chains have stationary laws, and the means decay geometrically with constants
that depend neither on the number of steps, nor on the noise level in `Q`, nor on a factor `r` of the scores between `1/2` and `2`. The chain with exact
trajectories decays to the target. -/
def UE (L : E → ℝ) (S lam : ℝ) (Q : (E → ℝ) → Prop) : Prop :=
  (∃ C ρ : ℝ, Dec (Pk L S) (wt lam) C ρ (pos L)) ∧ ∃ C ρ : ℝ, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ sg : E → ℝ, Q sg → ∀ r : ℝ, 1 / 2 ≤ r → r ≤ 2 →
    ∃ μ, Dec (ker ((unif E).prod (noise E K)) (nF (scr L) sg r (DKD 1) S K)) (wt lam) C ρ μ

theorem UE.mono {Q Q' : (E → ℝ) → Prop} (U : UE L S lam Q) (h : ∀ sg, Q' sg → Q sg) : UE L S lam Q' := by
  obtain ⟨p, C, ρ, K₀, H⟩ := U
  exact ⟨p, C, ρ, K₀, fun K hK sg hg => H K hK sg (h sg hg)⟩

/-- The negatives of the noise levels can be added. -/
theorem UE.sym (h : Tame L m b M Γ γ) {Q : (E → ℝ) → Prop} (mQ : ∀ sg, Q sg → Measurable sg) (U : UE L S lam Q) :
    UE L S lam fun sg => Q sg ∨ Q fun x => -sg x := by
  obtain ⟨p, C, ρ, K₀, H⟩ := U
  refine ⟨p, C, ρ, K₀, fun K hK sg hg r r1 r2 => ?_⟩
  rcases hg with hg | hg
  · exact H K hK sg hg r r1 r2
  · obtain ⟨μ, hμ⟩ := H K hK _ hg r r1 r2
    have e := ker_neg (K := K) h.contScr.continuous.measurable (mQ _ hg) r (DKD 1) S
    simp only [neg_neg] at e
    exact ⟨μ, by rwa [e]⟩

/-- Uniform ergodicity with the drift condition gives the property of the paper. -/
theorem ue_of {Q : (E → ℝ) → Prop} (U : UErgN L S lam Q) : UE L S lam Q := by
  obtain ⟨⟨_, _, C, ρ, _, -, e⟩, _, _, C', ρ', _, K₀, H⟩ := U
  refine ⟨⟨C, ρ, e.prob, e.stat, e.C0, e.r0, e.r1, e.dec⟩, C', ρ', K₀, fun K hK sg hg r r1 r2 => ?_⟩
  obtain ⟨-, μ, e'⟩ := H K hK sg hg r r1 r2
  exact ⟨μ, e'.prob, e'.stat, e'.C0, e'.r0, e'.r1, e'.dec⟩

/-- **Radial targets of the class in dimension `D ≥ 3`**: uniform ergodicity at every `S > 0` for all radial noise levels with a common bound and a common
Lipschitz constant. -/
theorem ue_radial (hrot : ∀ (j : E ≃ₗᵢ[ℝ] E) x, L (j x) = L x) (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E) (S0 : 0 < S) (sb0 : 0 ≤ sb)
    (Ls0 : 0 ≤ Ls) (l0 : 0 < lam) : UE L S lam fun sg => Lev sg sb Ls ∧ ∀ (j : E ≃ₗᵢ[ℝ] E) x, sg (j x) = sg x :=
  ue_of (uerg_radial hrot h hD S0 sb0 Ls0 l0)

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

/-- The constant noise levels `0 ≤ σ ≤ σ̄`. -/
def Cst (Sg : ℝ) (sg : E → ℝ) : Prop := ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ Sg ∧ sg = fun _ => σ

theorem uerg_cst (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (U : UE L S lam (Cst Sg)) :
    UErgN L S lam fun sg => Cst Sg sg ∨ Cst Sg fun x => -sg x := by
  have mQ : ∀ sg : E → ℝ, Cst Sg sg → Measurable sg := fun sg ⟨σ, _, _, e⟩ => by rw [e]; exact measurable_const
  obtain ⟨p, q⟩ := U.sym h mQ
  refine uerg_of_decay h hD S0 l0 Sg0 (Ls := 0) (fun sg hg => ?_) p q
  rcases hg with ⟨σ, s0, s1, e⟩ | ⟨σ, s0, s1, e⟩
  · rw [e]; exact ⟨measurable_const, fun _ => by rwa [abs_of_nonneg s0], fun _ _ => by simp⟩
  · have e' : sg = fun _ => -σ := funext fun x => by have := congrFun e x; linarith
    rw [e']; exact ⟨measurable_const, fun _ => by rwa [abs_neg, abs_of_nonneg s0], fun _ _ => by simp⟩

theorem cst_abs {σ : ℝ} (hσ : |σ| ≤ Sg) : Cst Sg (fun _ : E => σ) ∨ Cst Sg fun _ : E => -σ := by
  rcases abs_cases σ with ⟨e, s⟩ | ⟨e, s⟩
  · exact .inl ⟨σ, s, by rwa [e] at hσ, rfl⟩
  · exact .inr ⟨-σ, by linarith, by rwa [e] at hσ, rfl⟩

/-- The means at the last record are those of the stationary law. -/
theorem at_end {T : ℕ → Kernel E E} {K : ℕ} [IsMarkovKernel (T K)] {C ρ M' : ℝ} {μ : Measure E} (e : Erg (T K) (wt lam) C ρ M' μ) (K0 : 0 < K)
    {a : E → ℝ} (pa : Pot L S lam (src L (DKD 1) S) a) {f : E → ℝ} (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x) {c d : ℝ} {P : Measure E}
    (H : |∫ x, ∫ y, f y ∂T K x ∂μ - ∫ y, f y ∂P - (S / K) ^ 2 * ∫ x, rcd L a (K * (S / K)) x * f x ∂P - c| ≤ d) :
    |∫ y, f y ∂μ - ∫ y, f y ∂P - (S / K) ^ 2 * ∫ x, a x * f x ∂P - c| ≤ d := by
  have K0' : (K : ℝ) ≠ 0 := by exact_mod_cast K0.ne'
  rwa [last_record e mf hf, mul_div_cancel₀ _ K0', rcd_end pa] at H

theorem markov_Nr (h : Tame L m b M Γ γ) (S : ℝ) (K : ℕ) (σ r : ℝ) : IsMarkovKernel (Nr L S K σ r K) := by
  have e : Nr L S K σ r K = ker ((unif E).prod (noise E K)) (nF (scr L) (fun _ => σ) r (DKD 1) S K) := by
    rw [Nr, nF, DKD_scale (S / K)]
    congr 2
    funext ζ x
    rw [gn, smul_smul, mul_comm]
  rw [e]
  exact markov_ker (meas_nF h.contScr.continuous.measurable measurable_const r (DKD 1) S K)

/-- **`res:tempering`(i)**: a regular target in dimension `D ≥ 2` whose chains are uniformly ergodic at `S` for the constant noise levels `0 ≤ σ ≤ σ̄`. The chain
with `K` steps has exactly one stationary law, the means decay geometrically with constants that depend neither on `K` nor on `σ`, and with `h = S/K`,
`η = σ² c h²/12` and the solution `a` of `a - P_S a = E_u[φ(z_S) - φ(z_0)]`, `E_π a = 0`, uniformly in `k ≤ K`, in `σ` and in `|f| ≤ e^{λ|x|}`,
`E f(x_k) = E_π f + h² ⟨a_{kh}, f⟩ + η Cov(f, L) + o(h²)`. At the trajectory ends `a_S = a`. -/
theorem tempering (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (U : UE L S lam (Cst Sg)) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, 0 ≤ σ → σ ≤ Sg → Erg (Nr L S K σ 1 K) (wt lam) C ρ M' (μ K σ)) ∧ Pot L S lam (src L (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        (∀ k ≤ K, |∫ x, ∫ y, f y ∂Nr L S K σ 1 k x ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, rcd L a (k * (S / K)) x * f x ∂pos L -
          σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12 * covL L f| ≤ ε * (S / K) ^ 2) ∧
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L - σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12 * covL L f| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨C, ρ, M', K₀, μ, a, h1, pa, h2⟩ := const_step h hD S0 l0 Sg0 (X := 0) le_rfl (uerg_cst h hD S0 l0 Sg0 U) fun σ hσ => cst_abs hσ
  have one : ∀ K : ℕ, 1 + (0 : ℝ) * (S / K) ^ 2 = 1 := fun K => by ring
  have h1' : ∀ K ≥ K₀, ∀ σ : ℝ, 0 ≤ σ → σ ≤ Sg → Erg (Nr L S K σ 1 K) (wt lam) C ρ M' (μ K σ 0) := fun K hK σ s0 s1 => by
    have := h1 K hK σ 0 (by rwa [abs_of_nonneg s0]) (by simp)
    rwa [one] at this
  refine ⟨C, ρ, M', K₀, fun K σ => μ K σ 0, a, h1', pa, fun ε ε0 => ?_⟩
  obtain ⟨K₁, H⟩ := h2 ε ε0
  refine ⟨max (max K₀ K₁) 1, fun K hK σ s0 s1 f mf hf => ?_⟩
  have k1 : K₀ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have k2 : K₁ ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have k3 : 0 < K := (le_max_right _ _).trans hK
  have e : (nn⁻¹ / 12 * σ ^ 2 - 0) * (S / K) ^ 2 * covL L f = σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12 * covL L f := by ring
  have R : ∀ k ≤ K, |∫ x, ∫ y, f y ∂Nr L S K σ 1 k x ∂μ K σ 0 - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, rcd L a (k * (S / K)) x * f x ∂pos L -
      σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12 * covL L f| ≤ ε * (S / K) ^ 2 := fun k hk => by
    have r := H K k2 σ 0 (by rwa [abs_of_nonneg s0]) (by simp) k hk f mf hf
    rwa [one, e] at r
  haveI := markov_Nr h S K σ 1
  exact ⟨R, at_end (T := fun k => Nr L S K σ 1 k) (h1' K k1 σ s0 s1) k3 pa mf hf (R K le_rfl)⟩

/-- **`thm:gauss`**: the standard Gaussian in dimension `D ≥ 3`, every `S > 0`. -/
theorem gauss (hD : 3 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, 0 ≤ σ → σ ≤ Sg → Erg (Nr (L0 : E → ℝ) S K σ 1 K) (wt lam) C ρ M' (μ K σ)) ∧ Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        (∀ k ≤ K, |∫ x, ∫ y, f y ∂Nr (L0 : E → ℝ) S K σ 1 k x ∂μ K σ - ∫ y, f y ∂stdGaussian E -
          (S / K) ^ 2 * ∫ x, rcd L0 a (k * (S / K)) x * f x ∂stdGaussian E - σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12 * covL L0 f| ≤ ε * (S / K) ^ 2) ∧
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * ∫ x, a x * f x ∂stdGaussian E - σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12 * covL L0 f| ≤
          ε * (S / K) ^ 2 := by
  have U : UE (L0 : E → ℝ) S lam (Cst Sg) := (ue_radial rot_L0 tame_L0 hD S0 Sg0 le_rfl l0).mono fun sg ⟨σ, s0, s1, e⟩ => by
    rw [e]; exact rad_const Sg σ (by rwa [abs_of_nonneg s0])
  have := tempering tame_L0 (by omega) S0 l0 Sg0 U
  rwa [pos_L0] at this

/-- **`prop:detemper`(ii)**: with the scores multiplied by `1 + η`, `η = σ² c h²/12`, the noise term of order `h²` is absent. -/
theorem detemper (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (U : UE L S lam (Cst Sg)) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, 0 ≤ σ → σ ≤ Sg → Erg (Nr L S K σ (1 + σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12) K) (wt lam) C ρ M' (μ K σ)) ∧
      Pot L S lam (src L (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        (∀ k ≤ K, |∫ x, ∫ y, f y ∂Nr L S K σ (1 + σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12) k x ∂μ K σ - ∫ y, f y ∂pos L -
          (S / K) ^ 2 * ∫ x, rcd L a (k * (S / K)) x * f x ∂pos L| ≤ ε * (S / K) ^ 2) ∧
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨C, ρ, M', K₀, μ, a, h1, pa, h2⟩ := detemper_step h hD S0 l0 Sg0 (uerg_cst h hD S0 l0 Sg0 U) fun σ hσ => cst_abs hσ
  have e : ∀ (K : ℕ) (σ : ℝ), 1 + nn⁻¹ * σ ^ 2 * (S / K) ^ 2 / 12 = 1 + σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12 := fun K σ => by ring
  simp only [e] at h1 h2
  refine ⟨C, ρ, M', K₀, μ, a, fun K hK σ s0 s1 => h1 K hK σ (by rwa [abs_of_nonneg s0]), pa, fun ε ε0 => ?_⟩
  obtain ⟨K₁, H⟩ := h2 ε ε0
  refine ⟨max (max K₀ K₁) 1, fun K hK σ s0 s1 f mf hf => ?_⟩
  have k1 : K₀ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have k2 : K₁ ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have k3 : 0 < K := (le_max_right _ _).trans hK
  have as : |σ| ≤ Sg := by rwa [abs_of_nonneg s0]
  have R := fun k (hk : k ≤ K) => H K k2 σ as k hk f mf hf
  haveI := markov_Nr h S K σ (1 + σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12)
  refine ⟨R, ?_⟩
  have r := at_end (T := fun k => Nr L S K σ (1 + σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12) k) (c := 0) (d := ε * (S / K) ^ 2) (h1 K k1 σ as) k3 pa mf hf
    (by rw [sub_zero]; exact R K le_rfl)
  rwa [sub_zero] at r

/-- **`res:state-noise`(ii)**: the scores `s(x) + g(x) ζ` with a bounded Lipschitz function `g`, for a target whose chains are uniformly ergodic at `S` for the noise
levels `θ g`, `|θ| ≤ 1`. Here `g² ∇L = ∇ψ + w` and `w = rest L g ∇ψ`. -/
theorem state (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (hg : Lev g sb Ls)
    (U : UE L S lam fun sg => ∃ θ : ℝ, |θ| ≤ 1 ∧ sg = fun x => θ * g x) (hψ : ∀ x, HasGradientAt ψ (G x) x) (cG : Continuous G)
    {A : ℝ} (bψ : ∀ x, |ψ x| ≤ A * wt lam x) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a aw : E → ℝ,
      (∀ K ≥ K₀, Erg (Nsk L g S K K) (wt lam) C ρ M' (μ K)) ∧
      Pot L S lam (src L (DKD 1) S) a ∧ Pot L S lam (wsrc L S (rest L g G)) aw ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂Nsk L g S K k x ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, rcd L a (k * (S / K)) x * f x ∂pos L -
          nn⁻¹ / 12 * (S / K) ^ 2 * (cv L f ψ + ∫ x, rcw L (rest L g G) aw (k * (S / K)) x * f x ∂pos L)| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨p, q⟩ := id U
  have U' : UErgN L S lam fun sg => ∃ θ : ℝ, |θ| ≤ 1 ∧ sg = fun x => θ * g x := uerg_of_decay h hD S0 l0 (sb := 1 * sb) (Ls := 1 * Ls) (by linarith)
    (fun sg ⟨θ, hθ, e⟩ => by rw [e]; exact lev_smul hg hθ sb0 Ls0) p q
  obtain ⟨C, ρ, M', K₀, μ, a, aw, h1, pa, pw', -, h2⟩ := state_step h hD S0 l0 sb0 Ls0 hg U' (fun σ hσ => ⟨σ, hσ, rfl⟩) hψ cG bψ
  exact ⟨C, ρ, M', K₀, μ, a, aw, h1, pa, pw', h2⟩

/-- **The bound of the correction** in `res:state-noise`(ii): the constant belongs to the chain with exact trajectories, so it does not depend on the noise level
or on the decomposition. -/
theorem corr_bound (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (U : ∃ C ρ : ℝ, Dec (Pk L S) (wt lam) C ρ (pos L)) :
    ∃ C' : ℝ, ∀ w : E → E, Continuous w → ∀ aw : E → ℝ, Pot L S lam (wsrc L S w) aw → ∀ B : ℝ, 0 < B → (∀ x, |wsrc L S w x| ≤ B * wt lam x) →
      ∀ x, |aw x| ≤ C' * B * wt lam x := by
  haveI := markov_Pk h S
  obtain ⟨C, ρ, d⟩ := U
  obtain ⟨q, K₁, -, -, -, D⟩ := drift_flow h hD S0 l0
  refine ⟨C / (1 - ρ), fun w cw aw pw' B B0 hB x => ?_⟩
  have := pw'.bound h D (erg_of_decay D d) (wsrc_cont h S cw) B0 hB x
  rwa [mul_comm B] at this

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
