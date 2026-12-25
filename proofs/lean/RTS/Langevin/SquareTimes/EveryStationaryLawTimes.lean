import RTS.Langevin.SquareTimes.SquareObservableCost

/-!
# The coordinate itself under every stationary law (paper: `thm:observable-times`(ii), (iii))

`thm:chain-times` is about stationary laws that are invariant under rotations. The four observables contain `x·e`, so its autocorrelation
time converges under every stationary law as well (`coordinate_times`), with the cost `(γ/γₙ) σ₁²` in the limit (`coordinate_cost`). With
`ObsCost.observable_costs` this gives the largest cost of `x₁`, `x₁²` and `|x|²` for `γᵣ = 0` under every stationary law (`largest_all`).
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Matrix
open scoped RealInnerProductSpace ENNReal

namespace RTS.ObsAll

open Sampler NoisyStep StepMoments StepDrift LimitLinear CoordPath CoordNoisy IatPath IatNear IatLag LangevinLimit RadiusCorr ObsState ObsErg
  ObsTimes ObsLim ObsCommon ObsMain ObsCost
open CoordChain (nx γ2)
open CoordLangevin (wseq)
open Langevin (corr)

/-- `x·e`. -/
def co_e (y : Y4) : ℝ := y.2.2

theorem co_e_meas : Measurable co_e := by unfold co_e; fun_prop

theorem co_e_le (y : Y4) : |co_e y| ≤ 1 + ‖y‖ ^ 2 := by
  have := (comp_le y).1
  rw [co_e]; nlinarith [sq_nonneg (‖y‖ - 1), norm_nonneg y]

theorem co_e_four (y : Y4) : co_e y ^ 4 ≤ 16 * (1 + (‖y‖ ^ 4) ^ 2) := by
  have := pow_le_pow_left₀ (abs_nonneg _) (comp_le y).1 4
  have e : co_e y ^ 4 = |y.2.2| ^ 4 := by rw [co_e, ← abs_pow, abs_of_nonneg (by positivity)]
  rw [e]
  nlinarith [sq_nonneg (‖y‖ ^ 4 - 1), sq_nonneg (‖y‖ ^ 4)]

section defs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The coordinate `x·e` of `x = √D X`. -/
noncomputable def fX (d : ℝ) (e : E) (s : E × Dir E) : ℝ := d * ⟪e, s.1⟫

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Its autocorrelations are those of `thm:chain-times`. -/
theorem cor_fX (h σ d κ ν : ℝ) (μ : Measure (E × Dir E)) (e : E) : cor h σ d κ ν μ (fX d e) = IatCorr.rho h σ d κ ν μ e := rfl

end defs

variable {γn γr : ℝ}

/-- **`x·e` at two times.** -/
theorem pair_x (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 → ∀ R, 0 < R →
    Fl h σ T (R, 0) = (R, 0) →
    ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
      [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ ν : ℕ → ℝ) (μ : ∀ i, Measure (E i × Dir (E i)))
      [∀ i, IsProbabilityMeasure (μ i)] (e : ∀ i, E i), Sq h σ T E d κ ν μ e → ∀ k : ℕ,
        Tendsto (fun i => pairL ((μ i).prod (seqL (NL (E i)))) (ob h σ R (d i) (κ i) (ν i) co_e (e i) 0)
          (ob h σ R (d i) (κ i) (ν i) co_e (e i) k)) atTop
          (𝓝 (pairL ((LinearLaw.block ℝ (root R)).prod (seqL γ2))
            (fun p => LinChain.run (M h σ T R) (N h σ T R 1) wseq p.1 p.2 0 0)
            fun p => LinChain.run (M h σ T R) (N h σ T R 1) wseq p.1 p.2 k 0)) := by
  obtain ⟨h0, h00, H⟩ := coordinates hγ hr
  refine ⟨h0, h00, fun h σ T S hh R R0 fix E _ _ _ _ _ d κ ν μ _ e s k => ?_⟩
  have orth : ∀ i, Orthonormal ℝ fun _ : Fin 1 => e i := fun i => ⟨fun _ => s.unit i, fun a b hab => absurd (Subsingleton.elim a b) hab⟩
  have t := H h σ T S hh R R0 fix 1 E d κ ν (fun i => 1) μ ⟨s.prob, s.par, fun i => CoordNoise.nrm_one, s.dim, s.refr, s.stat⟩ 1
    (fun i _ => e i) (fun i _ => e i) orth orth (fun _ _ => 1) (fun _ => 1) (fun i j => by simp [ContinuousLinearMap.one_def])
    (fun j => tendsto_const_nhds) (fun _ => LinearLaw.block ℝ (root R)) (fun _ => (LimitWhole.stationary_iff S R0 fix _).mpr rfl) 2 ![0, k]
  let g' : (Fin 2 → Fin 2 → ℝ) → ℝ × ℝ := fun x => (x 0 0, x 1 0)
  have cg' : Continuous g' := by fun_prop
  let g : (Fin 1 → Fin 2 → Fin 2 → ℝ) → ℝ × ℝ := fun x => g' (x 0)
  have cg : Continuous g := by fun_prop
  have t' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ t cg
  have mr : ∀ i, Measurable fun (p : (E i × Dir (E i)) × (ℕ → E i × E i)) (_ : Fin 1) (q : Fin 2) =>
      CoordStep.co (d i) (e i) (run (Φ h σ (d i) (κ i) (ν i)) p.1 p.2 (![0, k] q)) := fun i =>
    measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun q => CoordMoment.measurable_co.comp (measurable_run measurable_Φ _)
  have e0 : ∀ i, (jointAt (CoordDrift.stepK h σ (d i) (κ i) (ν i) 1) (fun _ : Fin 1 => CoordStep.co (d i) (e i)) (NL (E i)) (μ i) ![0, k]).map g =
      pairL ((μ i).prod (seqL (NL (E i)))) (ob h σ R (d i) (κ i) (ν i) co_e (e i) 0) (ob h σ R (d i) (κ i) (ν i) co_e (e i) k) := fun i =>
    ProbabilityMeasure.toMeasure_injective (Measure.map_map cg.measurable (mr i))
  have mn : Measurable fun (p : (Fin 2 → ℝ) × (ℕ → Fin 2 → ℝ)) (q : Fin 2) => run (nx h σ T R 1) p.1 p.2 (![0, k] q) :=
    measurable_pi_iff.mpr fun q => measurable_run CoordChain.measurable_nx _
  have e1 : (ProbabilityMeasure.pi fun _ : Fin 1 => lawAt (nx h σ T R 1) γ2 (LinearLaw.block ℝ (root R)) ![0, k]).map g =
      pairL ((LinearLaw.block ℝ (root R)).prod (seqL γ2)) (fun p => LinChain.run (M h σ T R) (N h σ T R 1) wseq p.1 p.2 0 0)
        fun p => LinChain.run (M h σ T R) (N h σ T R 1) wseq p.1 p.2 k 0 := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    change (Measure.pi fun _ : Fin 1 => (lawAt (nx h σ T R 1) γ2 (LinearLaw.block ℝ (root R)) ![0, k] :
      Measure (Fin 2 → Fin 2 → ℝ))).map (g' ∘ Function.eval 0) = _
    rw [← Measure.map_map cg'.measurable (measurable_pi_apply 0), (measurePreserving_eval (fun _ : Fin 1 =>
      (lawAt (nx h σ T R 1) γ2 (LinearLaw.block ℝ (root R)) ![0, k] : Measure (Fin 2 → Fin 2 → ℝ))) 0).map_eq]
    change (((LinearLaw.block ℝ (root R)).prod (seqL γ2)).map fun p (q : Fin 2) => run (nx h σ T R 1) p.1 p.2 (![0, k] q)).map g' =
      ((LinearLaw.block ℝ (root R)).prod (seqL γ2)).map _
    rw [Measure.map_map cg'.measurable mn]
    congr 1
    funext p
    simp only [Function.comp_apply, g', CoordLangevin.run_lin]
    rfl
  rw [e1] at t'
  exact t'.congr e0

/-- **`thm:observable-times`(ii) for `x₁`.** -/
theorem coordinate_times (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ (h₀ C₀ : ℝ) (Rs : ℝ → ℝ), 0 < h₀ ∧ 0 ≤ C₀ ∧
    ∀ h σ T, Scaled γn γr h σ T → h ≤ h₀ → Setup h σ T (Rs h) ∧ |Rs h - 1| ≤ C₀ * h ∧
      Times h σ T (fun E _ _ => fX (E := E)) (fun _ => 1) (acf (seqL γ2) wseq h σ T (Rs h) fun x => x) := by
  obtain ⟨h1, C₀, Rs, h10, C00, H⟩ := observable_times hγ hr
  obtain ⟨h2, h20, Hc⟩ := ObsStrict.cb_ne (γr := γr) hγ C₀
  obtain ⟨h3, h30, HP⟩ := pair_x hγ hr
  refine ⟨min h1 (min h2 h3), C₀, Rs, lt_min h10 (lt_min h20 h30), C00, fun h σ T S hh => ?_⟩
  simp only [le_min_iff] at hh
  obtain ⟨hh1, hh2, hh3⟩ := hh
  obtain ⟨SR, hR, -⟩ := H h σ T S hh1
  have HC : Common h σ T (Rs h) := common_all SR (Hc h σ T (Rs h) S hh2 SR.hR hR)
  refine ⟨SR, hR, ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℕ → (Fin 2 → ℝ) × (ℕ → Fin 2 → ℝ) → ℝ, X = fun k p =>
    LinChain.run (M h σ T (Rs h)) (N h σ T (Rs h) 1) wseq p.1 p.2 k 0 := ⟨_, rfl⟩
  have mX : ∀ k, Measurable (X k) := fun k => by
    rw [hX]; simp only [CoordLangevin.run_lin]
    exact (measurable_pi_apply 0).comp (measurable_run CoordChain.measurable_nx k)
  have cX : ∀ k, corr ((LinearLaw.block ℝ (root (Rs h))).prod (seqL γ2)) (X 0) (X k) =
      acf (seqL γ2) wseq h σ T (Rs h) (fun x => x) k := fun k => by rw [hX]; rfl
  have x1 : Var[X 0; (LinearLaw.block ℝ (root (Rs h))).prod (seqL γ2)] ≠ 0 := var_ne (by
    have rs := root_sq SR.hR
    have st := LimitLinear.stationary SR.h0 SR.hR SR.hσ SR.hT SR.fix
    rw [← rs] at st
    rw [hX, (LinChainCorr.corr_chain CoordLangevin.noise_seq SR.hR zero_le_one rs st 0).1]; simp)
  have K : ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
      [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ ν : ℕ → ℝ) (μ : ∀ i, Measure (E i × Dir (E i))) (e : ∀ i, E i),
      Sq h σ T E d κ ν μ e → ∀ k,
        Tendsto (fun i => ac h σ (Rs h) (d i) (κ i) (ν i) co_e (μ i) (e i) k) atTop (𝓝 (acf (seqL γ2) wseq h σ T (Rs h) (fun x => x) k)) ∧
          Tendsto (fun i => Var[ob h σ (Rs h) (d i) (κ i) (ν i) co_e (e i) 0; (μ i).prod (seqL (NL (E i)))]) atTop
            (𝓝 Var[X 0; (LinearLaw.block ℝ (root (Rs h))).prod (seqL γ2)]) := by
    intro E _ _ _ _ _ d κ ν μ e s k
    haveI := s.prob
    rw [← cX]
    refine conv SR HC co_e_meas co_e_le co_e_four mX x1 s k ?_
    rw [hX]
    exact HP h σ T S hh3 (Rs h) SR.hR SR.fix E d κ ν μ e s k
  have := times_of SR HC co_e_meas co_e_le (lt_of_le_of_ne (variance_nonneg _ _) x1.symm) K
    (g := fun E _ _ => fX (E := E)) (a := fun _ => 1) (b := fun _ => 0) (fun _ _ => one_pos) (fun E _ _ d e s => by
      rw [one_mul, add_zero]; rfl)
  simpa only [one_pow] using this

theorem lim_x (hγ : 0 < γn) (hr : 0 ≤ γr) (C₀ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ h1, 0 < h1 ∧ ∀ h σ T R, Scaled γn γr h σ T → h ≤ h1 →
    0 < R → |R - 1| ≤ C₀ * h → Fl h σ T (R, 0) = (R, 0) →
      |h * iat (acf (seqL γ2) wseq h σ T R fun x => x) - 2 * (γn + γr)| ≤ ε := by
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
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp lim) ε hε
  have := hn n le_rfl
  rw [Real.dist_eq] at this
  exact absurd (big n) (not_lt.mpr this.le)

/-- **`thm:observable-times`(iii) for `x₁`**, under every stationary law. -/
theorem coordinate_cost (hγ : 0 < γn) (hr : 0 ≤ γr) {ε : ℝ} (hε : 0 < ε) : ∃ h1, 0 < h1 ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h1 →
    ∃ D₀ δ : ℝ, 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
      [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E),
        IsProbabilityMeasure μ → Stationary h σ d κ ν μ → ∀ e : E, ‖e‖ = 1 → ∀ B σ1 : ℝ, 0 < B → σ ^ 2 = σ1 ^ 2 / B →
          |B * iat (cor h σ d κ ν μ (fX d e)) - (γn + γr) / γn * σ1 ^ 2| ≤ ε * σ1 ^ 2 := by
  obtain ⟨h₀, C₀, Rs, h00, C00, H⟩ := coordinate_times hγ hr
  obtain ⟨h2, h20, He⟩ := lim_x hγ hr C₀ (mul_pos hε hγ)
  refine ⟨min h₀ h2, lt_min h00 h20, fun h σ T S hh => ?_⟩
  obtain ⟨SR, hR, ⟨-, -, -, -, -, -, -, -, -, -, -, -, T1⟩⟩ := H h σ T S (hh.trans (min_le_left _ _))
  have l1 := He h σ T (Rs h) S (hh.trans (min_le_right _ _)) SR.hR hR SR.fix
  obtain ⟨D₁, δ₁, δ10, K1⟩ := T1 _ (div_pos (mul_pos hε hγ) S.h0)
  refine ⟨D₁, δ₁, δ10, ?_⟩
  intro E _ _ _ _ _ d κ ν P hd hν μ pμ hμ e he B σ1 hB hs1
  have := cost_of hγ S.h0 S.hσ S.noise hB hs1 (K1 E d κ ν P hd hν μ pμ hμ e he) l1
  rwa [mul_div_mul_left _ _ two_ne_zero] at this

/-- **The largest of the three costs for `γᵣ = 0`**, under every stationary law. -/
theorem largest_all (hγ : 0 < γn) {ε : ℝ} (hε : 0 < ε) : ∃ h1, 0 < h1 ∧ ∀ h σ, 0 < h → 0 < σ → σ ^ 2 * h = 2 * γn → h ≤ h1 →
    ∃ D₀ δ : ℝ, 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
      [BorelSpace E] (d κ ν : ℝ), Par E h σ 0 d κ ν → D₀ ≤ d → ν ^ 2 * d ^ 2 ≤ δ → ∀ μ : Measure (E × Dir E),
        IsProbabilityMeasure μ → Stationary h σ d κ ν μ → ∀ e : E, ‖e‖ = 1 → ∀ B σ1 : ℝ, 0 < B → σ ^ 2 = σ1 ^ 2 / B →
          |max (B * iat (cor h σ d κ ν μ (fX d e))) (max (B * iat (cor h σ d κ ν μ (fE d e))) (B * iat (cor h σ d κ ν μ (fR d e)))) -
            max 1 ((1 + γn ^ 2) / (2 * γn ^ 2)) * σ1 ^ 2| ≤ ε * σ1 ^ 2 := by
  obtain ⟨h1, h10, H1⟩ := coordinate_cost hγ le_rfl hε
  obtain ⟨h2, h20, H2⟩ := observable_costs hγ le_rfl hε
  refine ⟨min h1 h2, lt_min h10 h20, fun h σ h0 hσ noise hh => ?_⟩
  have S : Scaled γn 0 h σ 0 := ⟨h0, hσ, noise, le_rfl, by norm_num⟩
  obtain ⟨D₁, δ₁, δ10, K1⟩ := H1 h σ 0 S (hh.trans (min_le_left _ _))
  obtain ⟨D₂, δ₂, δ20, K2⟩ := H2 h σ 0 S (hh.trans (min_le_right _ _))
  refine ⟨max D₁ D₂, min δ₁ δ₂, lt_min δ10 δ20, ?_⟩
  intro E _ _ _ _ _ d κ ν P hd hν μ pμ hμ e he B σ1 hB hs
  have hν' : |ν ^ 2 * d ^ 2 - 0| ≤ min δ₁ δ₂ := by rw [sub_zero, abs_of_nonneg (by positivity)]; exact hν
  have a := K1 E d κ ν P ((le_max_left _ _).trans hd) (hν'.trans (min_le_left _ _)) μ pμ hμ e he B σ1 hB hs
  obtain ⟨b, c⟩ := K2 E d κ ν P ((le_max_right _ _).trans hd) (hν'.trans (min_le_right _ _)) μ pμ hμ e he B σ1 hB hs
  simp only [add_zero] at a b c
  rw [show 2 * γn * γn = 2 * γn ^ 2 by ring] at b
  have m := max_close a (max_close b c)
  have s0 := sq_nonneg σ1
  rw [← max_mul_of_nonneg _ _ s0, ← max_mul_of_nonneg _ _ s0, div_self hγ.ne', show γn / (2 * γn) = 1 / 2 by field_simp] at m
  have e1 : max (1 : ℝ) (max ((1 + γn ^ 2) / (2 * γn ^ 2)) (1 / 2)) = max 1 ((1 + γn ^ 2) / (2 * γn ^ 2)) := by
    have : (1 : ℝ) / 2 ≤ (1 + γn ^ 2) / (2 * γn ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [sq_nonneg γn]
    rw [max_eq_left this]
  rwa [e1] at m

end RTS.ObsAll
