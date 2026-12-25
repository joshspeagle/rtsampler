import RTS.Langevin.CoordinateTimes.CoordinateAutocorrelation
import RTS.Concentration.FixedStep.ConcentrationSequences
import RTS.Concentration.Coordinates.CoordinatesToLangevin

/-!
# Autocorrelation time of the noisy chain in high dimension (paper: `thm:chain-times`)

The chain is that of `thm:concentration`, with step `h`, gradient noise `σ² = 2 γₙ/h` and partial refresh `ν² D → T`. States are
`(x/√D, u)`, and `coord e k` is `x·e` at time `k`.

* `chain_times`: the mean of the position from any start and the autocorrelations of `x·e` under every rotation-invariant
  stationary law decay geometrically with constants that do not depend on `D`. The integrated autocorrelation time converges to
  that of the limit linear chain as `D → ∞`, and `K Var(mean of K records)/Var(x·e)` is within `C/K` of it.
* `seq_times`: the limit along sequences of chains, and `exists_times`: such sequences exist.
* `cost`: at the batch size `B` with `σ² = σ₁²/B` the datum-gradients `B · iat` for one effective sample of `x·e` tend to
  `(γₙ + γᵣ)/γₙ σ₁²` for `D → ∞` and then `h → 0`, with a relative error that does not depend on `B` and `σ₁`. `cost_free` is
  the value `σ₁²` without refresh.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.IatMain

open Sampler NoisyStep StepMoments StepDrift Existence CoordPath CoordNoisy LangevinLimit IatNear IatLag IatCorr

variable {γn γr : ℝ}

/-- **`thm:chain-times`(i)-(iii).** -/
theorem chain_times (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∃ C₀, 0 ≤ C₀ ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 →
    ∃ R, 0 < R ∧ |R - 1| ≤ C₀ * h ∧ Fl h σ T (R, 0) = (R, 0) ∧
      -- (i), (iii)
      (∃ D₀ δ C θ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d →
        |ν ^ 2 * d ^ 2 - T| ≤ δ →
          (∃ μ : Measure (E × Dir E), IsProbabilityMeasure μ ∧ Stationary h σ d κ ν μ ∧ Inv μ) ∧
          (∀ (k : ℕ) (s : E × Dir E), ‖∫ ω, (run (Φ h σ d κ ν) s ω k).1 ∂seqL (NL E)‖ ≤ C * θ ^ k * exp ‖s.1‖) ∧
          ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ → Inv μ → ∀ e : E, ‖e‖ = 1 →
            0 < Var[coord h σ d κ ν e 0; μ.prod (seqL (NL E))] ∧ rho h σ d κ ν μ e 0 = 1 ∧
            (∀ k, |rho h σ d κ ν μ e k| ≤ C * θ ^ k) ∧ ∀ K : ℕ, K ≠ 0 →
              |K * Var[fun p => (K : ℝ)⁻¹ * ∑ i ∈ Finset.range K, coord h σ d κ ν e i p; μ.prod (seqL (NL E))] /
                Var[coord h σ d κ ν e 0; μ.prod (seqL (NL E))] - iat (rho h σ d κ ν μ e)| ≤ C / K) ∧
      -- (ii)
      ∀ (Ω : Type) [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q] (w : ℕ × Fin 2 → Ω → ℝ), LinChain.Noise w Q →
        ∀ ε : ℝ, 0 < ε → ∃ D₀ δ : ℝ, 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d →
        |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ → Inv μ →
          ∀ e : E, ‖e‖ = 1 → |iat (rho h σ d κ ν μ e) - iat (acf Q w h σ T R fun x => x)| ≤ ε := by
  obtain ⟨h0, h00, C₀, C₀0, HS⟩ := setup hγ hr
  refine ⟨h0, h00, C₀, C₀0, fun h σ T S hh => ?_⟩
  obtain ⟨R, H, HR⟩ := HS h σ T S hh
  refine ⟨R, H.hR, HR, H.fix, ?_, fun Ω _ Q _ w hw ε hε => ?_⟩
  · obtain ⟨D1, δ, C, θ, δ0, C0, θ0, θ1, A⟩ := autocorr H
    obtain ⟨D2, ex⟩ := H.ex
    refine ⟨max D1 D2, δ, C, θ, δ0, C0, θ0, θ1, fun E _ _ _ _ _ d κ ν P hd hν => ?_⟩
    simp only [max_le_iff] at hd
    exact ⟨ex E d κ ν P hd.2, A E d κ ν P hd.1 hν⟩
  · obtain ⟨D₀, δ, δ0, L⟩ := iat_lim H hε
    refine ⟨D₀, δ, δ0, fun E _ _ _ _ _ d κ ν P hd hν μ pμ hμ inv e he => ?_⟩
    have a : acf Q w h σ T R (fun x => x) = fun k => (LimitLinear.M h σ T R ^ k) 0 0 :=
      funext fun k => acf_eq H.h0 H.hσ H.hT H.hR H.fix hw k
    rw [a]
    exact L E d κ ν P hd hν μ pμ hμ inv e he

/-- **`thm:chain-times`(ii) along sequences** of dimensions `D → ∞` with `ν² D → T`. -/
theorem seq_times (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 →
    ∃ R, 0 < R ∧ Fl h σ T (R, 0) = (R, 0) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q] (w : ℕ × Fin 2 → Ω → ℝ), LinChain.Noise w Q →
      ∀ (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)] [∀ n, FiniteDimensional ℝ (E n)]
        [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)] (ν : ℕ → ℝ) (μ : ∀ n, Measure (E n × Dir (E n))),
        NfxConc.Seq h σ T E ν μ → (∀ᶠ n in atTop, Inv (μ n)) → ∀ e : ∀ n, E n, (∀ n, ‖e n‖ = 1) →
          Tendsto (fun n => iat (rho h σ √(Module.finrank ℝ (E n) : ℝ)
            ((Module.finrank ℝ (E n) : ℝ) / ((Module.finrank ℝ (E n) : ℝ) - 1)) (ν n) (μ n) (e n)))
            atTop (𝓝 (iat (acf Q w h σ T R fun x => x))) := by
  obtain ⟨h0, h00, C₀, C₀0, H⟩ := chain_times hγ hr
  refine ⟨h0, h00, fun h σ T S hh => ?_⟩
  obtain ⟨R, R0, -, F, -, L⟩ := H h σ T S hh
  refine ⟨R, R0, F, fun Ω _ Q _ w hw E _ _ _ _ _ ν μ Sq inv e he => Metric.tendsto_atTop'.mpr fun ε hε => ?_⟩
  obtain ⟨D₀, δ, δ0, L'⟩ := L Ω Q w hw (ε / 2) (by positivity)
  have ev : ∀ᶠ n in atTop, |ν n ^ 2 * √(Module.finrank ℝ (E n) : ℝ) ^ 2 - T| ≤ δ :=
    (Sq.err.eventually (gt_mem_nhds δ0)).mono fun n hn => hn.le
  obtain ⟨n₀, hn⟩ := eventually_atTop.mp ((Sq.par S.h0 S.hσ S.hT D₀).and (ev.and (Sq.law.and inv)))
  refine ⟨n₀, fun n hn' => ?_⟩
  obtain ⟨⟨P, hd⟩, hν, ⟨pμ, hμ⟩, iv⟩ := hn n hn'.le
  rw [Real.dist_eq]
  exact (L' (E n) _ _ _ P hd hν (μ n) pμ hμ iv (e n) (he n)).trans_lt (by linarith)

/-- **Such sequences exist**, for every small step and both without refresh (`T = 0`) and with partial refresh. -/
theorem exists_times (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 →
    ∃ R, 0 < R ∧ Fl h σ T (R, 0) = (R, 0) ∧ ∃ (ν : ℕ → ℝ)
      (μ : ∀ n, Measure (EuclideanSpace ℝ (Fin n) × Dir (EuclideanSpace ℝ (Fin n)))),
      NfxConc.Seq h σ T (fun n => EuclideanSpace ℝ (Fin n)) ν μ ∧ (∀ᶠ n in atTop, Inv (μ n)) ∧
      ∀ e : ∀ n, EuclideanSpace ℝ (Fin (n + 1)), (∀ n, ‖e n‖ = 1) →
        Tendsto (fun n => iat (rho h σ √((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1))
          (ν (n + 1)) (μ (n + 1)) (e n)))
          atTop (𝓝 (iat (acf (seqL CoordChain.γ2) CoordLangevin.wseq h σ T R fun x => x))) := by
  obtain ⟨h0, h00, H⟩ := seq_times hγ hr
  refine ⟨h0, h00, fun h σ T S hh => ?_⟩
  obtain ⟨R, R0, F, L⟩ := H h σ T S hh
  obtain ⟨ν, μ, Sq, inv⟩ := NfxConc.exists_seq S.h0 S.hσ S.hT
  refine ⟨R, R0, F, ν, μ, Sq, inv, fun e he => ?_⟩
  have sh := tendsto_add_atTop_nat 1
  have Sq' : NfxConc.Seq h σ T (fun n => EuclideanSpace ℝ (Fin (n + 1))) (fun n => ν (n + 1)) fun n => μ (n + 1) :=
    ⟨Sq.dim.comp sh, fun n => Sq.nonneg _, Sq.refr.comp sh, sh.eventually Sq.law⟩
  have t := L _ _ _ CoordLangevin.noise_seq _ _ _ Sq' (sh.eventually inv) e he
  simpa only [finrank_euclideanSpace_fin] using t

/-- `σ₁²/σ²` times the autocorrelation time of the limit linear chain, for small steps. -/
theorem limit_cost (hγ : 0 < γn) (hr : 0 ≤ γr) (σ1 C₀ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ h1, 0 < h1 ∧ ∀ h σ T R, Scaled γn γr h σ T →
    h ≤ h1 → 0 < R → |R - 1| ≤ C₀ * h → Fl h σ T (R, 0) = (R, 0) →
      |σ1 ^ 2 / σ ^ 2 * iat (acf (seqL CoordChain.γ2) CoordLangevin.wseq h σ T R fun x => x) - (γn + γr) / γn * σ1 ^ 2| ≤ ε := by
  by_contra hc
  push Not at hc
  choose h σ T R S hh R0 R1 F big using fun n : ℕ => hc (1 / ((n : ℝ) + 1)) (by positivity)
  have hl : Tendsto h atTop (𝓝 0) :=
    squeeze_zero (fun n => (S n).h0.le) hh tendsto_one_div_add_atTop_nhds_zero_nat
  have Rl : Tendsto R atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => R1 n) ?_)
    simpa using hl.const_mul C₀
  have Rg : LimitLinear.Regime γn γr h σ T R :=
    ⟨fun n => (S n).h0, hl, fun n => (S n).hσ, fun n => (S n).noise, fun n => (S n).hT, fun n => (S n).refresh, R0, Rl⟩
  have lim := (discrete_times Rg (by linarith) F CoordLangevin.noise_seq).2.1
  have e : ∀ n, σ1 ^ 2 / σ n ^ 2 * iat (acf (seqL CoordChain.γ2) CoordLangevin.wseq (h n) (σ n) (T n) (R n) fun x => x) =
      σ1 ^ 2 / (2 * γn) * (h n * iat (acf (seqL CoordChain.γ2) CoordLangevin.wseq (h n) (σ n) (T n) (R n) fun x => x)) :=
      fun n => by
    have a := (S n).noise
    have b := (S n).hσ
    have c := (S n).h0
    rw [← a]; field_simp
  have lim2 := lim.const_mul (σ1 ^ 2 / (2 * γn))
  simp only [← e] at lim2
  rw [show σ1 ^ 2 / (2 * γn) * (2 * (γn + γr)) = (γn + γr) / γn * σ1 ^ 2 by field_simp] at lim2
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp lim2) ε hε
  have := hn n le_rfl
  rw [Real.dist_eq] at this
  exact absurd (big n) (not_lt.mpr this.le)

/-- The cost for one value of `σ₁`. -/
theorem cost_aux (hγ : 0 < γn) (hr : 0 ≤ γr) (σ1 : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ h1, 0 < h1 ∧
    ∀ h σ T, Scaled γn γr h σ T → h ≤ h1 → ∃ D₀ δ : ℝ, 0 < δ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
      [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E),
        IsProbabilityMeasure μ → Stationary h σ d κ ν μ → Inv μ → ∀ e : E, ‖e‖ = 1 →
          |σ1 ^ 2 / σ ^ 2 * iat (rho h σ d κ ν μ e) - (γn + γr) / γn * σ1 ^ 2| ≤ ε := by
  obtain ⟨h0, h00, C₀, C₀0, H⟩ := chain_times hγ hr
  obtain ⟨h1, h10, L⟩ := limit_cost hγ hr σ1 C₀ (show 0 < ε / 2 by positivity)
  refine ⟨min h0 h1, lt_min h00 h10, fun h σ T S hh => ?_⟩
  obtain ⟨R, R0, R1, F, -, Lim⟩ := H h σ T S (hh.trans (min_le_left _ _))
  have a := L h σ T R S (hh.trans (min_le_right _ _)) R0 R1 F
  have s0 := S.hσ
  obtain ⟨b, hb⟩ : ∃ b, b = σ1 ^ 2 / σ ^ 2 := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by rw [hb]; positivity
  obtain ⟨D₀, δ, δ0, K⟩ := Lim _ _ _ CoordLangevin.noise_seq (ε / (2 * (b + 1))) (by positivity)
  refine ⟨D₀, δ, δ0, fun E _ _ _ _ _ d κ ν P hd hν μ pμ hμ inv e he => ?_⟩
  have k := K E d κ ν P hd hν μ pμ hμ inv e he
  rw [← hb] at a ⊢
  obtain ⟨x, hx⟩ : ∃ x, x = iat (rho h σ d κ ν μ e) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = iat (acf (seqL CoordChain.γ2) CoordLangevin.wseq h σ T R fun x => x) := ⟨_, rfl⟩
  rw [← hx, ← hy] at k
  rw [← hy] at a
  rw [← hx]
  have t : b * |x - y| ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left k b0).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc |b * x - (γn + γr) / γn * σ1 ^ 2| = |b * (x - y) + (b * y - (γn + γr) / γn * σ1 ^ 2)| := by congr 1; ring
    _ ≤ |b * (x - y)| + |b * y - (γn + γr) / γn * σ1 ^ 2| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (by rwa [abs_mul, abs_of_nonneg b0]) a
    _ = ε := by ring

/-- **`thm:chain-times`(iv)**: with batches of `B` data, `σ² = σ₁²/B`, one effective sample of a coordinate costs
`B · iat → (γ/γₙ) σ₁²` datum-gradients, for `D → ∞` and then `h → 0`. -/
theorem cost (hγ : 0 < γn) (hr : 0 ≤ γr) {ε : ℝ} (hε : 0 < ε) : ∃ h1, 0 < h1 ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h1 →
    ∃ D₀ δ : ℝ, 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
      [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E),
        IsProbabilityMeasure μ → Stationary h σ d κ ν μ → Inv μ → ∀ e : E, ‖e‖ = 1 → ∀ B σ1 : ℝ, 0 < B → σ ^ 2 = σ1 ^ 2 / B →
          |B * iat (rho h σ d κ ν μ e) - (γn + γr) / γn * σ1 ^ 2| ≤ ε * σ1 ^ 2 := by
  obtain ⟨h1, h10, H⟩ := cost_aux hγ hr 1 hε
  refine ⟨h1, h10, fun h σ T S hh => ?_⟩
  obtain ⟨D₀, δ, δ0, K⟩ := H h σ T S hh
  refine ⟨D₀, δ, δ0, fun E _ _ _ _ _ d κ ν P hd hν μ pμ hμ inv e he B σ1 hB hσ => ?_⟩
  have k := K E d κ ν P hd hν μ pμ hμ inv e he
  have s0 := S.hσ
  have eB : B * σ ^ 2 = σ1 ^ 2 := by rw [hσ]; field_simp
  obtain ⟨x, hx⟩ : ∃ x, x = iat (rho h σ d κ ν μ e) := ⟨_, rfl⟩
  rw [← hx] at k ⊢
  have e1 : B * x - (γn + γr) / γn * σ1 ^ 2 = σ1 ^ 2 * (1 ^ 2 / σ ^ 2 * x - (γn + γr) / γn * 1 ^ 2) := by
    rw [← eB]; field_simp
  rw [e1, abs_mul, abs_of_nonneg (sq_nonneg σ1), mul_comm ε]
  exact mul_le_mul_of_nonneg_left k (sq_nonneg σ1)

/-- **Without refresh the cost tends to `σ₁²`**, the value of the lower bound. The chains exist in every large dimension. -/
theorem cost_free (hγ : 0 < γn) {ε : ℝ} (hε : 0 < ε) : ∃ h1, 0 < h1 ∧ ∀ h, 0 < h → h ≤ h1 → ∀ D₁ : ℝ,
    ∃ (σ : ℝ) (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N) × Dir (EuclideanSpace ℝ (Fin N)))),
      σ ^ 2 * h = 2 * γn ∧ D₁ ≤ √(N : ℝ) ∧ Par (EuclideanSpace ℝ (Fin N)) h σ 0 √(N : ℝ) ((N : ℝ) / ((N : ℝ) - 1)) 0 ∧
      IsProbabilityMeasure μ ∧ Stationary h σ √(N : ℝ) ((N : ℝ) / ((N : ℝ) - 1)) 0 μ ∧ Inv μ ∧
      ∀ e : EuclideanSpace ℝ (Fin N), ‖e‖ = 1 → ∀ B σ1 : ℝ, 0 < B → σ ^ 2 = σ1 ^ 2 / B →
        |B * iat (rho h σ √(N : ℝ) ((N : ℝ) / ((N : ℝ) - 1)) 0 μ e) - σ1 ^ 2| ≤ ε * σ1 ^ 2 := by
  obtain ⟨h1, h10, H⟩ := cost hγ le_rfl hε
  refine ⟨h1, h10, fun h hh hle D₁ => ?_⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = √(2 * γn / h) := ⟨_, rfl⟩
  have s0 : 0 < σ := by rw [hσ]; positivity
  have s1 : σ ^ 2 * h = 2 * γn := by rw [hσ, sq_sqrt (by positivity)]; field_simp
  have S : Scaled γn 0 h σ 0 := ⟨hh, s0, s1, le_rfl, by norm_num⟩
  obtain ⟨D₀, δ, δ0, K⟩ := H h σ 0 S hle
  obtain ⟨D2, ex⟩ := exists_stationary (T := 0) hh s0 le_rfl
  obtain ⟨N, hN⟩ := exists_nat_ge (max 16 (max (|D₁| ^ 2) (max (|D₀| ^ 2) (|D2| ^ 2))))
  simp only [max_le_iff] at hN
  obtain ⟨n1, n2, n3, n4⟩ := hN
  have P := NfxConc.par (E := EuclideanSpace ℝ (Fin N)) (T := 0) (ν := 0) hh s0 le_rfl
    (by rw [finrank_euclideanSpace_fin]; exact_mod_cast n1) le_rfl (by simp)
  rw [finrank_euclideanSpace_fin] at P
  have big : ∀ x : ℝ, |x| ^ 2 ≤ N → x ≤ √(N : ℝ) := fun x hx => (le_abs_self x).trans (le_sqrt_of_sq_le hx)
  obtain ⟨μ, pμ, hμ, inv⟩ := ex _ _ _ _ P (big _ n4)
  refine ⟨σ, N, μ, s1, big _ n2, P, pμ, hμ, inv, fun e he B σ1 hB hs => ?_⟩
  have k := K _ _ _ _ P (big _ n3) (by simpa using δ0.le) μ pμ hμ inv e he B σ1 hB hs
  rwa [add_zero, div_self hγ.ne', one_mul] at k

end RTS.IatMain
