import RTS.Bias.EveryLength.BiasEveryLength
import RTS.Bias.ShortTrajectories.FlowContractsL2
import RTS.Bias.NoisyChain.NoiseStatements

/-!
# The results at every trajectory length in the words of the paper (paper: `thm:every-length`, `thm:gauss-clean`, `thm:gauss`, `res:state-noise`(ii), `prop:detemper`(ii))

* `fixed`: `thm:every-length`(i), a fixed number of steps of a composition with nonnegative arcs, and exact trajectories of the length `S`.
* `random`: `thm:every-length`(ii), a random number of steps, for all factors of the scores between `1/2` and `2`, and exact trajectories of a random length.
* `contract`: the refreshed flow contracts the mean-zero functions of `L²(π)` for every regular target and every length.
* `clean`: `thm:gauss-clean`(i), (iii) for every regular target.
* `ue_level`, `ue_const`: the hypothesis `BiasNoise.UE` of the theorems on the noise bias holds at every trajectory length.
* `tempering`, `detemper`, `state`, `corr`, `records`: the theorems on the noise bias without this hypothesis.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.ClasPaper

open Sampler FlowMap FlowSteps ShadowThm ShadowWord ShadowDensity ShadowGauss GaussianStart BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain BiasTame BiasOne BiasSource BiasPath BiasRun BiasDrift
  BiasErgodic BiasGauss BiasPot BiasExp BiasClean BiasRadial BiasEqui GapErg GapExp GapFirst GapRecord GapBias GapNoise VaryMix VaryErg VaryAvg VaryBias VaryTemper ZigNoise ZigErg ZigBias ZigTemper ClasErg ClasUErg ClasMain

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

variable {L g ψ : E → ℝ} {G : E → E} {m b M Γ γ sb Ls Gs S Sg X lam : ℝ} {l : List Sub} {p : ℕ → ℕ → ℝ} {ν : Measure ℝ}

/-! ### `thm:every-length` -/

/-- **`thm:every-length`(i)**: `K` steps of a composition with nonnegative arcs per trajectory, and exact trajectories of the length `S`. -/
theorem fixed (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) (l0 : 0 < lam) (hl : Pos l) (hd : dsum l = 1) (hk : ksum l = 1) :
    (∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 2 →
      ∃ μ, Erg (ker ((unif E).prod (noise E K)) (nF (scr L) sg a l S K)) (wt lam) C ρ M' μ) ∧
    ∃ C ρ M' : ℝ, Erg (Pk L S) (wt lam) C ρ M' (pos L) := by
  obtain ⟨q₁, K₁, C, ρ, M', K₀, HK⟩ := erg_word h hD hl hd hk S0 sb0 Ls0 Gs0 l0
  obtain ⟨q₂, K₂, C', ρ', M'', -, E'⟩ := erg_flow_every h hD S0 l0
  exact ⟨⟨C, ρ, M', K₀, fun K hK sg hsg a a1 a2 => (HK K hK sg hsg a a1 a2).2⟩, C', ρ', M'', E'⟩

/-- A trajectory with the factor `a` of the scores of `L` is one with the factor `a / a₁` of the scores of `a₁ L`. -/
theorem Vk_scale (h : Tame L m b M Γ γ) (sg : E → ℝ) (a C t : ℝ) {a₁ : ℝ} (a10 : a₁ ≠ 0) (q : ℕ → ℝ) (K : ℕ) :
    Vk L sg a t q K = Vk (fun x => a₁ * L x + C) (fun x => a₁ * sg x) (a / a₁) t q K := by
  have e : Xt L sg a t = Xt (fun x => a₁ * L x + C) (fun x => a₁ * sg x) (a / a₁) t := by
    unfold Xt; rw [gn_scale h sg a C a10]
  unfold Vk; rw [e]

/-- **`thm:every-length`(ii)**: a random number of steps per trajectory. The laws of the lengths converge to a law other than the point mass at zero. -/
theorem random (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) (l0 : 0 < lam) (H : Law S p ν) (ne : ν ≠ dirac 0) :
    (∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 2 → ∃ μ, Erg (Vk L sg a (S / K) (p K) K) (wt lam) C ρ M' μ) ∧
    ∃ C ρ M' : ℝ, Erg (Pv L ν) (wt lam) C ρ M' (pos L) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨T, Ts, T0⟩ := pos_len H ne
  refine ⟨?_, by obtain ⟨-, -, C, ρ, M', -, e⟩ := erg_any_flow h hD S0 l0 H Ts T0; exact ⟨C, ρ, M', e⟩⟩
  have loc : ∀ a₁ ∈ Icc (1 / 2 : ℝ) 2, ∃ C ρ M' a₀ : ℝ, ∃ K₀ : ℕ, 0 < a₀ ∧ (∀ K ≥ K₀, ∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ a : ℝ, |a / a₁ - 1| ≤ a₀ →
      ∃ μ, Erg (Vk L sg a (S / K) (p K) K) (wt lam) C ρ M' μ) := fun a₁ ha₁ => by
    have p1 : 0 < a₁ := by linarith [ha₁.1]
    obtain ⟨C₀, h₁⟩ := tame_scale h p1
    obtain ⟨q₁, K₁, C, ρ, M', a₀, K₀, a00, -, HK⟩ := erg_any h₁ hD (sb := a₁ * sb) (Ls := a₁ * Ls) (Gs := a₁ * Gs) S0 (by positivity) (by positivity) (by positivity) l0 H Ts T0
    refine ⟨C, ρ, M', a₀, K₀, a00, fun K hK sg hsg a ha => ?_⟩
    rw [Vk_scale h sg a C₀ _ p1.ne']
    exact (HK K hK _ (lev2_mul hsg (by rw [abs_of_pos p1])) _ ha).2
  choose! C ρ M' a₀ K₀ a00 HL using loc
  obtain ⟨t, tB, ht⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)).elim_nhds_subcover (fun a₁ => {a : ℝ | |a / a₁ - 1| < a₀ a₁}) fun a₁ ha₁ => by
    have p1 : a₁ ≠ 0 := by have := ha₁.1; intro h0; rw [h0] at this; norm_num at this
    refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
    change |a₁ / a₁ - 1| < a₀ a₁
    rw [div_self p1, sub_self, abs_zero]; exact a00 a₁ ha₁
  have tn : t.Nonempty := by
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.mp (ht (show (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 by constructor <;> norm_num))
    exact ⟨i, hi⟩
  obtain ⟨j, jt, hj⟩ := t.exists_mem_eq_sup' tn ρ
  have cst : Lev2 (fun _ : E => (0 : ℝ)) sb Ls Gs :=
    ⟨⟨measurable_const, fun _ => by simpa using sb0, fun _ _ => by simp only [sub_self, abs_zero]; positivity⟩,
      fun _ => 0, fun x => by simpa using hasGradientAt_const x (0 : ℝ), fun _ _ => by simp only [sub_self, norm_zero]; positivity⟩
  have own : ∀ a₁ ∈ Icc (1 / 2 : ℝ) 2, |a₁ / a₁ - 1| ≤ a₀ a₁ := fun a₁ ha₁ => by
    have p1 : a₁ ≠ 0 := by have := ha₁.1; intro h0; rw [h0] at this; norm_num at this
    rw [div_self p1, sub_self, abs_zero]; exact (a00 a₁ ha₁).le
  have rr : t.sup' tn ρ < 1 := by rw [hj]; exact (HL j (tB j jt) (K₀ j) le_rfl _ cst j (own j (tB j jt))).choose_spec.r1
  refine ⟨t.sup' tn C, t.sup' tn ρ, t.sup' tn M', t.sup' tn K₀, fun K hK sg hsg a a1 a2 => ?_⟩
  obtain ⟨a₁, ha₁, ha⟩ := mem_iUnion₂.mp (ht ⟨a1, a2⟩)
  obtain ⟨μ, e⟩ := HL a₁ (tB a₁ ha₁) K ((Finset.le_sup' K₀ ha₁).trans hK) sg hsg a (le_of_lt ha)
  exact ⟨μ, erg_up e (Finset.le_sup' C ha₁) (Finset.le_sup' ρ ha₁) rr (Finset.le_sup' M' ha₁)⟩

/-! ### Exact gradients -/

/-- **The refreshed flow contracts the mean-zero functions of `L²(π)`** for every regular target and every trajectory length. -/
theorem contract (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ f : E → ℝ, MemLp f 2 (pos L) → ∫ x, f x ∂pos L = 0 →
      ∫ x, (∫ u, f (fl L S (x, u)).1 ∂unif E) ^ 2 ∂pos L ≤ ρ ^ 2 * ∫ x, f x ^ 2 ∂pos L := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨-, -, C, ρ, M', -, e⟩ := erg_flow_every h hD S0 one_pos
  exact ⟨ρ, e.r0, e.r1, fun f hf f0 => GapL2.flow_contract h hD zero_le_one e hf f0⟩

/-- **`thm:gauss-clean`(i), (iii) for every regular target** in dimension `D ≥ 2`, every palindromic composition with nonnegative arcs and every `S > 0`. The stationary laws of a radial target are
invariant under rotations. -/
theorem clean (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hl : Scheme L l) (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, Erg (Tk L l S K) (wt lam) C ρ M' (μ K) ∧ ((∀ (j : E ≃ₗᵢ[ℝ] E) x, L (j x) = L x) → ∀ j : E ≃ₗᵢ[ℝ] E, (μ K).map j = μ K)) ∧ Erg (Pk L S) (wt lam) C ρ M' (pos L) ∧
      Continuous a ∧ (∃ A, ∀ x, |a x| ≤ A * wt lam x) ∧ (∀ x, a x - ∫ y, a y ∂Pk L S x = src L l S x) ∧ ∫ x, a x ∂pos L = 0 ∧
      (∀ x, HasSum (fun n => ∫ y, src L l S y ∂(Pk L S ^ n) x) (a x)) ∧
      (∀ a' : E → ℝ, Measurable a' → (∃ A, ∀ x, |a' x| ≤ A * wt lam x) → (∀ x, a' x - ∫ y, a' y ∂Pk L S x = src L l S x) → ∫ x, a' x ∂pos L = 0 → a' = a) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, ρ, M', K₀, μ, a, Er, HK, ca, ⟨A, hA⟩, eqa, ma, sa, lim⟩ := clean_every h hD hl S0 l0
  obtain ⟨q, K₁, C', ρ', M'', Dr, Er'⟩ := erg_flow_every h hD S0 l0
  haveI := markov_Pk h S
  refine ⟨C, ρ, M', K₀, μ, a, fun K hK => ⟨HK K hK, fun hrot j => ?_⟩, Er, ca, ⟨A, hA⟩, eqa, ma, sa, fun a' ma' ⟨A', hA'⟩ eqa' m0' => ?_, lim⟩
  · have ms := h.contScr.continuous.measurable
    have hs : Rot (scr L) := scr_rot (h.smooth.differentiable (by norm_num)) hrot
    have eq : Equi (Tk L l S K) := by
      rw [← ker_clean h l S K]; exact equi_nF ms hs measurable_const (fun _ _ => rfl) 1 l S K
    haveI := markov_Tk h l S K
    haveI := (HK K hK).prob
    have mj := j.continuous.measurable
    exact (HK K hK).uniq _ ((Measure.isProbabilityMeasure_map_iff mj.aemeasurable).mpr inferInstance) (stat_rot eq (HK K hK).stat j)
  · exact solve_unique Er' Dr ma' ca.measurable hA' hA eqa' eqa m0' ma

/-! ### Noisy gradients -/

/-- **Uniform ergodicity in the words of the paper** at every trajectory length, for the noise levels `θ g` with `|θ| ≤ Θ`. -/
theorem ue_level (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) (hg : Lev2 g sb Ls Gs) {Θ : ℝ} (T0 : 0 ≤ Θ) :
    BiasNoise.UE L S lam fun sg => ∃ θ : ℝ, |θ| ≤ Θ ∧ sg = fun x => θ * g x := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine (BiasNoise.ue_of (uerg_every h hD S0 (sb := Θ * sb) (Ls := Θ * Ls) (Gs := Θ * Gs) (by positivity) (by positivity) (by positivity) l0)).mono ?_
  rintro sg ⟨θ, hθ, rfl⟩
  exact lev2_mul hg hθ

/-- Uniform ergodicity for the constant noise levels. -/
theorem ue_const (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) : BiasNoise.UE L S lam (BiasNoise.Cst (E := E) Sg) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine (BiasNoise.ue_of (uerg_every h hD S0 Sg0 le_rfl le_rfl l0)).mono ?_
  rintro sg ⟨σ, σ0, hσ, rfl⟩
  exact lev2_const (by rwa [abs_of_nonneg σ0])

/-- **`thm:gauss`**: weak noise tempers every regular target at every trajectory length, at every step of the trajectory. -/
theorem tempering (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, 0 ≤ σ → σ ≤ Sg → Erg (BiasNoise.Nr L S K σ 1 K) (wt lam) C ρ M' (μ K σ)) ∧ BiasNoise.Pot L S lam (src L (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        (∀ k ≤ K, |∫ x, ∫ y, f y ∂BiasNoise.Nr L S K σ 1 k x ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, BiasNoise.rcd L a (k * (S / K)) x * f x ∂pos L -
          σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12 * BiasNoise.covL L f| ≤ ε * (S / K) ^ 2) ∧
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L - σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12 * BiasNoise.covL L f| ≤ ε * (S / K) ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact BiasNoise.tempering h hD S0 l0 Sg0 (ue_const h hD S0 l0 Sg0)

/-- **`prop:detemper`(ii)** at every trajectory length. -/
theorem detemper (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, 0 ≤ σ → σ ≤ Sg → Erg (BiasNoise.Nr L S K σ (1 + σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12) K) (wt lam) C ρ M' (μ K σ)) ∧
      BiasNoise.Pot L S lam (src L (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        (∀ k ≤ K, |∫ x, ∫ y, f y ∂BiasNoise.Nr L S K σ (1 + σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12) k x ∂μ K σ - ∫ y, f y ∂pos L -
          (S / K) ^ 2 * ∫ x, BiasNoise.rcd L a (k * (S / K)) x * f x ∂pos L| ≤ ε * (S / K) ^ 2) ∧
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact BiasNoise.detemper h hD S0 l0 Sg0 (ue_const h hD S0 l0 Sg0)

/-- **`res:state-noise`(ii)** at every trajectory length: the noise level `g` is bounded with a bounded Lipschitz gradient, `g² ∇L = ∇ψ + w`. The correction `aw` is bounded by `w` with a
constant of the chain with exact trajectories. -/
theorem state (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) (hg : Lev2 g sb Ls Gs)
    (hψ : ∀ x, HasGradientAt ψ (G x) x) (cG : Continuous G) {A : ℝ} (bψ : ∀ x, |ψ x| ≤ A * wt lam x) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a aw : E → ℝ,
      (∀ K ≥ K₀, Erg (BiasNoise.Nsk L g S K K) (wt lam) C ρ M' (μ K)) ∧
      BiasNoise.Pot L S lam (src L (DKD 1) S) a ∧ BiasNoise.Pot L S lam (BiasNoise.wsrc L S (BiasNoise.rest L g G)) aw ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂BiasNoise.Nsk L g S K k x ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, BiasNoise.rcd L a (k * (S / K)) x * f x ∂pos L -
          nn⁻¹ / 12 * (S / K) ^ 2 * (BiasNoise.cv L f ψ + ∫ x, BiasNoise.rcw L (BiasNoise.rest L g G) aw (k * (S / K)) x * f x ∂pos L)| ≤ ε * (S / K) ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact BiasNoise.state h hD S0 l0 sb0 Ls0 hg.lev (ue_level h hD S0 l0 sb0 Ls0 Gs0 hg zero_le_one) hψ cG bψ

/-- **The bound of the correction** with one constant for all noise levels. -/
theorem corr (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ C' : ℝ, ∀ w : E → E, Continuous w → ∀ aw : E → ℝ, BiasNoise.Pot L S lam (BiasNoise.wsrc L S w) aw → ∀ B : ℝ, 0 < B → (∀ x, |BiasNoise.wsrc L S w x| ≤ B * wt lam x) →
      ∀ x, |aw x| ≤ C' * B * wt lam x := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact BiasNoise.corr_bound h hD S0 l0 (ue_const h hD S0 l0 (Sg := 0) le_rfl).1

/-- **`prop:noisy-records`** at every trajectory length: its hypothesis holds for the noise levels `θ g`, `|θ| ≤ Θ`. -/
theorem records (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) {Θ : ℝ} (T0 : 0 ≤ Θ) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) (hg : Lev2 g sb Ls Gs) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → ℝ → Measure E, ∃ a aₙ : E → ℝ,
      (∀ K ≥ K₀, ∀ θ χ : ℝ, |θ| ≤ Θ → |χ| ≤ X → Erg (BiasExp.Nk L g S K θ χ K) (wt lam) C ρ M' (μ K θ χ)) ∧
      BiasNoise.Pot L S lam (src L (DKD 1) S) a ∧ BiasNoise.Pot L S lam (BiasExp.nsrc L S fun x => g x ^ 2) aₙ ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ θ χ : ℝ, |θ| ≤ Θ → |χ| ≤ X → ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂BiasExp.Nk L g S K θ χ k x ∂μ K θ χ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, (∫ y, BiasNoise.an L a aₙ (nn⁻¹ / 12 * θ ^ 2) χ y ∂Pk L (k * (S / K)) x +
          BiasExp.qn L (k * (S / K)) g (nn⁻¹ / 12 * θ ^ 2) χ x) * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact BiasNoise.records h hD S0 l0 T0 X0 sb0 Ls0 hg.lev (ue_level h hD S0 l0 sb0 Ls0 Gs0 hg T0)

end RTS.ClasPaper
