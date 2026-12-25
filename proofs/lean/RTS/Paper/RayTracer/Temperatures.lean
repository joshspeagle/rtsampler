import RTS.Paper.RayTracer.Lemmas
import RTS.Paper.RayTracer.CoordinateLimit
import RTS.Dynamics.LinearLangevin.LangevinFullRefresh

/-!
# Temperatures of the coordinates (`prop:temperatures`, Proposition 8)

The paper:

> `T_i = (γ_r + γ_n C_i)/(γ_r + γ_n)`. (20)
>
> **Proposition 8 (Temperatures of the coordinates).** Let `π = N(0, I)`, and let the errors in (5) be normal with the covariance `σ² C` in place of
> `σ² I`, where `C` is a diagonal matrix with bounded entries whose average is one. Run Algorithm 1 without full refreshes at a fixed `γ_n > 0` and
> `γ_r ≥ 0`. Let `D → ∞`, with a limit `C_i` for the `i`-th entry, and then `h → 0`. Under stationary distributions the pair `(x_i, v_i)` converges in
> distribution to `N(0, T_i I)` with the `T_i` of (20), and any finite number of coordinates become independent.

**Where to look.** `noisyDiagonal` is the score with these errors, `temperature` is `T_i`, `pairs` reads `k` of the pairs `(x_i, v_i)` from a state, and
`temperatures` is the proposition. Algorithm 1 and its stationary distributions are in `Algorithm.lean`.

**Notation.** `EuclideanSpace ℝ (Fin D)` is `ℝ^D`. One pass through the loop of Algorithm 1 is `pass h γr ŝ`. If `z` has the distribution `μ`, then
`f(z)` has the distribution `μ.map f`. Convergence in `ProbabilityMeasure` is the convergence in distribution. `ProbabilityMeasure.pi` is the product of
distributions, so the limit in the last line says that the `k` pairs are independent.

**Differences from the paper.**
* "`D → ∞` and then `h → 0`" is written out: for a sequence of steps `h j → 0` the distributions of the `k` pairs converge to a distribution `ρ j` for
  `D → ∞` at the step `h j`, and the distributions `ρ j` converge to the limit of the proposition for `j → ∞`. The coordinates may change with `D`.
* The theorem also says that the stationary distributions exist for `h ≤ h₀` in all large dimensions.

**The conditions can hold**, for example if all entries of `C` are one. The proposition gives the stationary distributions.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.Paper.RayTracer

/-! ### Definitions for the statement -/

section Definitions

/-- **The score of `N(0, I)` with errors of the covariance `σ² C`**, where `C` is the diagonal matrix with the entries `C i`: `ŝ(y) = -y + σ C^{1/2} ζ`. -/
noncomputable def noisyDiagonal {D : ℕ} (σ : ℝ) (C : Fin D → ℝ) (ζ y : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  -y + σ • WithLp.toLp 2 fun i => √(C i) * ζ i

/-- **The conditions on the matrix `C`**: its entries are between zero and `A`, and their average is one. -/
structure Shares {D : ℕ} (A : ℝ) (C : Fin D → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ C i
  le : ∀ i, C i ≤ A
  average : ∑ i, C i = D

/-- **The temperature** `T_i = (γ_r + γ_n C_i)/(γ_r + γ_n)` of equation (20). -/
noncomputable def temperature (γn γr c : ℝ) : ℝ := (γr + γn * c) / (γr + γn)

/-- **The distribution `N(0, T I)` of a pair**: two independent normal numbers with the mean zero and the variance `T`. -/
noncomputable def normalPair (T : ℝ) : ProbabilityMeasure (ℝ × ℝ) := ⟨(gaussianReal 0 T.toNNReal).prod (gaussianReal 0 T.toNNReal), inferInstance⟩

/-- **The pairs `(x_i, v_i)`** of a state for the `k` coordinates `i = c 0, …, c (k - 1)`. -/
def pairs {D k : ℕ} (c : Fin k → Fin D) (z : State (EuclideanSpace ℝ (Fin D))) (a : Fin k) : ℝ × ℝ := (z.1 (c a), z.2 (c a))

end Definitions

/-! ### From the archive to these definitions -/

section Bridge

set_option linter.unusedSectionVars false

open CoordDrift (stepK)
open CoordLangevin (dg HighDim)
open NoisyStep (Fl)

theorem pairs_meas {D k : ℕ} (c : Fin k → Fin D) : Measurable (pairs c) := by unfold pairs; fun_prop

/-- The parameters of the paper in the units of the archive. -/
theorem scaled_of {γn γr h σ : ℝ} (gr : 0 ≤ γr) (h0 : 0 < h) (hσ : 0 < σ) (e : noiseFriction σ h = γn) :
    PaperRefresh.Scaled γn γr h σ (2 * γr * h) := ⟨h0, hσ, sq_of_friction e, by positivity, rfl⟩

/-- Along steps `h j → 0` the limits `D → ∞` have circular orbits whose radius converges to one. -/
theorem orbits {γn γr : ℝ} (gn : 0 < γn) (gr : 0 ≤ γr) : ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h σ : ℕ → ℝ, (∀ j, 0 < h j) → (∀ j, h j ≤ h₀) →
    Tendsto h atTop (𝓝 0) → (∀ j, 0 < σ j) → (∀ j, noiseFriction (σ j) (h j) = γn) →
      ∃ R : ℕ → ℝ, PaperRefresh.Regime γn γr h σ (fun j => 2 * γr * h j) R ∧ ∀ j, Fl (h j) (σ j) (2 * γr * h j) (R j, 0) = (R j, 0) := by
  obtain ⟨h₀, h00, C, -, H⟩ := PaperRefresh.halving gn gr
  refine ⟨h₀, h00, fun h σ h0 hh hl s0 hn => ?_⟩
  have S : ∀ j, PaperRefresh.Scaled γn γr (h j) (σ j) (2 * γr * h j) := fun j => scaled_of gr (h0 j) (s0 j) (hn j)
  choose R R0 R1 fix _ using fun j => H (h j) (σ j) (2 * γr * h j) (h0 j) (hh j) (s0 j) (S j).noise (S j).hT rfl
  refine ⟨R, PaperRefresh.regime_of gr S hl R0 ?_, fix⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) R1 ?_)
  simpa using hl.const_mul C

/-- The pairs from the records of the archive at one time. -/
def readPairs {k : ℕ} (q : Fin k → Fin 1 → Fin 2 → ℝ) (a : Fin k) : ℝ × ℝ := (q a 0 0, q a 0 1)

theorem readPairs_cont {k : ℕ} : Continuous (readPairs (k := k)) := by unfold readPairs; fun_prop

/-- Two independent normal numbers in the notation of the archive. -/
theorem normalPair_eq {T : ℝ} (hT : 0 ≤ T) : (Langevin.therm T).map (fun z : Fin 2 → ℝ => (z 0, z 1)) = (normalPair T : Measure (ℝ × ℝ)) := by
  have g : (stdGaussian ℝ).map (fun x => √T * x) = gaussianReal 0 T.toNNReal := by
    rw [Langevin.stdGaussian_line, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (by simp [Real.sq_sqrt hT, Real.coe_toNNReal _ hT])
  have p := (measurePreserving_finTwoArrow (stdGaussian ℝ)).map_eq
  have a : (fun ξ : Fin 2 → ℝ => (LinearLaw.act (E := ℝ) (√T • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ξ 0,
      LinearLaw.act (E := ℝ) (√T • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ξ 1)) = Prod.map (fun x => √T * x) (fun x => √T * x) ∘ MeasurableEquiv.finTwoArrow := by
    funext ξ
    simp [LinearLaw.act_apply, Fin.sum_univ_two, MeasurableEquiv.finTwoArrow]
  rw [Langevin.therm, LinearLaw.block, Measure.map_map (by fun_prop) (by fun_prop)]
  change (Measure.pi fun _ : Fin 2 => stdGaussian ℝ).map (fun ξ : Fin 2 → ℝ => (LinearLaw.act (E := ℝ) (√T • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ξ 0,
      LinearLaw.act (E := ℝ) (√T • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ξ 1)) = _
  rw [a, ← Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _), p, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), g]
  rfl

/-- The limit distribution of the archive for `h → 0` in the form of the paper. -/
theorem limit_pairs {k : ℕ} {T : Fin k → ℝ} (hT : ∀ a, 0 ≤ T a) :
    (ProbabilityMeasure.pi fun a : Fin k => (⟨(Langevin.therm (T a)).map fun z (_ : Fin 1) => z, inferInstance⟩ :
      ProbabilityMeasure (Fin 1 → Fin 2 → ℝ))).map readPairs = ProbabilityMeasure.pi fun a => normalPair (T a) := by
  refine Subtype.ext ?_
  change (Measure.pi fun a : Fin k => (Langevin.therm (T a)).map fun z (_ : Fin 1) => z).map
    (fun (q : Fin k → Fin 1 → Fin 2 → ℝ) a => (fun w : Fin 1 → Fin 2 → ℝ => (w 0 0, w 0 1)) (q a)) = Measure.pi fun a => (normalPair (T a) : Measure (ℝ × ℝ))
  have mz : Measurable fun (z : Fin 2 → ℝ) (_ : Fin 1) => z := measurable_pi_iff.mpr fun _ => measurable_id
  have mw : Measurable fun w : Fin 1 → Fin 2 → ℝ => (w 0 0, w 0 1) := by fun_prop
  have : ∀ a, IsProbabilityMeasure (((Langevin.therm (T a)).map fun z (_ : Fin 1) => z).map fun w : Fin 1 → Fin 2 → ℝ => (w 0 0, w 0 1)) := fun a =>
    (Measure.isProbabilityMeasure_map_iff mw.aemeasurable).mpr ((Measure.isProbabilityMeasure_map_iff mz.aemeasurable).mpr inferInstance)
  rw [Measure.pi_map_pi (f := fun _ : Fin k => fun w : Fin 1 → Fin 2 → ℝ => (w 0 0, w 0 1)) fun _ => mw.aemeasurable]
  congr 1
  funext a
  rw [Measure.map_map mw mz, ← normalPair_eq (hT a)]
  rfl

/-- Stationary distributions of the paper as stationary distributions of the archive. -/
theorem stationary_diagonal {D : ℕ} (hD : 2 ≤ D) {h : ℝ} (h0 : 0 < h) (γr σ : ℝ) (C : Fin D → ℝ) {μ : Measure (State (EuclideanSpace ℝ (Fin D)))} :
    StationaryLaw (pass h γr (noisyDiagonal σ C)) (normalDraws (EuclideanSpace ℝ (Fin D))) μ ↔
      ∃ μ' : Measure (Sampler.Phase (EuclideanSpace ℝ (Fin D))), IsProbabilityMeasure μ' ∧
        CoordPath.Stat (stepK h σ √(dim (EuclideanSpace ℝ (Fin D))) (dim (EuclideanSpace ℝ (Fin D)) / (dim (EuclideanSpace ℝ (Fin D)) - 1))
          √(2 * γr * h / dim (EuclideanSpace ℝ (Fin D))) (dg fun i => √(C i))) (StepMoments.NL (EuclideanSpace ℝ (Fin D))) μ' ∧ μ = μ'.map ofScaled :=
  stationary_scaled (E := EuclideanSpace ℝ (Fin D)) (by rw [finrank_euclideanSpace_fin]; exact hD) h0 γr σ
    (K := dg fun i => √(C i)) (dg fun i => √(C i)).continuous.measurable

/-- **The limit `D → ∞` at a fixed step** for the pairs of the paper. -/
theorem high_dimension {h σ γr : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (gr : 0 ≤ γr) {k : ℕ} {s : Fin k → ℝ} {ρ : ProbabilityMeasure (Fin k → Fin 1 → Fin 2 → ℝ)}
    (H : HighDim h σ (2 * γr * h) (fun a => √(s a)) (fun _ : Fin 1 => 0) ρ) {A : ℝ} {D : ℕ → ℕ} {C : ∀ n, Fin (D n) → ℝ} {c : ∀ n, Fin k → Fin (D n)}
    {μ : ∀ n, ProbabilityMeasure (State (EuclideanSpace ℝ (Fin (D n))))} (hD : Tendsto D atTop atTop) (hC : ∀ n, Shares A (C n))
    (hc : ∀ n, Function.Injective (c n)) (hs : ∀ a, Tendsto (fun n => C n (c n a)) atTop (𝓝 (s a)))
    (st : ∀ n, StationaryLaw (pass h γr (noisyDiagonal σ (C n))) (normalDraws _) (μ n : Measure (State (EuclideanSpace ℝ (Fin (D n)))))) :
    Tendsto (fun n => (μ n).map (pairs (c n))) atTop (𝓝 (ρ.map readPairs)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hD.eventually_ge_atTop 16)
  rw [← tendsto_add_atTop_iff_nat N]
  have D16 : ∀ n, 16 ≤ D (n + N) := fun n => hN _ (Nat.le_add_left N n)
  have fr : ∀ n, Module.finrank ℝ (EuclideanSpace ℝ (Fin (D (n + N)))) = D (n + N) := fun n => finrank_euclideanSpace_fin
  have A0 : 0 ≤ A := ((hC N).nonneg ⟨0, by have := D16 0; rw [zero_add] at this; omega⟩).trans ((hC N).le _)
  choose μ' p st' e using fun n => (stationary_diagonal (by have := D16 n; omega) h0 γr σ (C (n + N))).mp (st (n + N))
  let E : ℕ → Type := fun n => EuclideanSpace ℝ (Fin (D (n + N)))
  have dl : Tendsto (fun n => √(dim (E n))) atTop atTop := by
    refine Real.tendsto_sqrt_atTop.comp ?_
    have : Tendsto (fun n => ((D (n + N) : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (hD.comp (tendsto_add_atTop_nat N))
    exact this.congr fun n => by rw [dim, fr]
  have ch : CoordNoisy.Chains h σ (2 * γr * h) A E (fun n => √(dim (E n))) (fun n => dim (E n) / (dim (E n) - 1)) (fun n => √(2 * γr * h / dim (E n)))
      (fun n => dg fun i => √(C (n + N) i)) μ' :=
    ⟨p, fun n => par_of (E := E n) (by rw [fr]; exact D16 n) h0 hσ gr rfl,
      fun n => (CoordLangevin.diag_noise (hC (n + N)).nonneg (hC (n + N)).le (hC (n + N)).average A0).1, dl,
      tendsto_const_nhds.congr fun n => (refresh_level (E := E n) (by rw [fr]; have := D16 n; omega) h0 gr).symm, st'⟩
  have orth : ∀ n, Orthonormal ℝ fun a => EuclideanSpace.basisFun (Fin (D (n + N))) ℝ (c (n + N) a) := fun n =>
    (EuclideanSpace.basisFun (Fin (D (n + N))) ℝ).orthonormal.comp _ (hc (n + N))
  have L := H A E _ _ _ _ μ' ch (fun n a => EuclideanSpace.basisFun (Fin (D (n + N))) ℝ (c (n + N) a))
    (fun n a => EuclideanSpace.basisFun (Fin (D (n + N))) ℝ (c (n + N) a)) orth orth (fun n a => √(C (n + N) (c (n + N) a)))
    (fun n a => (CoordLangevin.diag_noise (hC (n + N)).nonneg (hC (n + N)).le (hC (n + N)).average A0).2 (c (n + N) a))
    fun a => (Real.continuous_sqrt.tendsto _).comp ((hs a).comp (tendsto_add_atTop_nat N))
  refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ L readPairs_cont).congr fun n => Subtype.ext ?_
  have mJ : Measurable fun (q : Sampler.Phase (E n) × (ℕ → E n × E n)) (a : Fin k) (_ : Fin 1) =>
      CoordStep.co √(dim (E n)) (EuclideanSpace.basisFun (Fin (D (n + N))) ℝ (c (n + N) a)) q.1 := by
    refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun _ => ?_
    exact (CoordMoment.measurable_co (E := E n)).comp measurable_fst
  change (((μ' n).prod (CoordPath.seqL (StepMoments.NL (E n)))).map fun q a (_ : Fin 1) =>
    CoordStep.co √(dim (E n)) (EuclideanSpace.basisFun (Fin (D (n + N))) ℝ (c (n + N) a)) q.1).map readPairs = (μ (n + N) : Measure _).map (pairs (c (n + N)))
  rw [e n, Measure.map_map readPairs_cont.measurable mJ, Measure.map_map (pairs_meas _) ofScaled_meas]
  have q : (readPairs ∘ fun (q : Sampler.Phase (E n) × (ℕ → E n × E n)) (a : Fin k) (_ : Fin 1) =>
      CoordStep.co √(dim (E n)) (EuclideanSpace.basisFun (Fin (D (n + N))) ℝ (c (n + N) a)) q.1) = (pairs (c (n + N)) ∘ ofScaled) ∘ Prod.fst := by
    funext q a
    simp only [Function.comp, readPairs, pairs, CoordLangevin.co_basis, ofScaled]
    simp
    exact ⟨Or.inl (fr n), Or.inl (fr n)⟩
  rw [q, ← Measure.map_map ((pairs_meas _).comp ofScaled_meas) measurable_fst, (measurePreserving_fst (μ := μ' n)).map_eq]

end Bridge

/-! ### The proposition -/

/-- **Proposition 8 (Temperatures of the coordinates).** -/
theorem temperatures {γn γr : ℝ} (gn : 0 < γn) (gr : 0 ≤ γr) : ∃ h₀ : ℝ, 0 < h₀ ∧
    -- For every step `h ≤ h₀` there are stationary distributions in all large dimensions.
    (∀ h σ A : ℝ, 0 < h → h ≤ h₀ → 0 < σ → noiseFriction σ h = γn → ∃ D₀ : ℕ, ∀ (D : ℕ) (C : Fin D → ℝ), D₀ ≤ D → Shares A C →
      ∃ μ, StationaryLaw (pass h γr (noisyDiagonal σ C)) (normalDraws (EuclideanSpace ℝ (Fin D))) μ) ∧
    -- Let `h j → 0` be step sizes at the fixed `γ_n`, and let `s 0, …, s (k - 1)` be the limits of `k` entries of `C`.
    ∀ h σ : ℕ → ℝ, (∀ j, 0 < h j) → (∀ j, h j ≤ h₀) → Tendsto h atTop (𝓝 0) → (∀ j, 0 < σ j) → (∀ j, noiseFriction (σ j) (h j) = γn) →
      ∀ (k : ℕ) (s : Fin k → ℝ), (∀ a, 0 ≤ s a) → ∃ ρ : ℕ → ProbabilityMeasure (Fin k → ℝ × ℝ),
        -- For `D → ∞` at the step `h j` the distribution of the `k` pairs `(x_i, v_i)` under stationary distributions converges to `ρ j`,
        (∀ (j : ℕ) (A : ℝ) (D : ℕ → ℕ) (C : ∀ n, Fin (D n) → ℝ) (c : ∀ n, Fin k → Fin (D n))
            (μ : ∀ n, ProbabilityMeasure (State (EuclideanSpace ℝ (Fin (D n))))), Tendsto D atTop atTop → (∀ n, Shares A (C n)) →
          (∀ n, Function.Injective (c n)) → (∀ a, Tendsto (fun n => C n (c n a)) atTop (𝓝 (s a))) →
          (∀ n, StationaryLaw (pass (h j) γr (noisyDiagonal (σ j) (C n))) (normalDraws _) (μ n : Measure (State (EuclideanSpace ℝ (Fin (D n)))))) →
            Tendsto (fun n => (μ n).map (pairs (c n))) atTop (𝓝 (ρ j))) ∧
        -- and for `h j → 0` the distributions `ρ j` converge to the distribution of `k` independent pairs with the distributions `N(0, T_i I)`.
        Tendsto ρ atTop (𝓝 (ProbabilityMeasure.pi fun a => normalPair (temperature γn γr (s a)))) := by
  obtain ⟨h₁, h10, H⟩ := PaperRefresh.temperatures gn gr
  obtain ⟨h₂, h20, O⟩ := orbits gn gr
  obtain ⟨h₃, h30, C₀, -, X⟩ := PaperRefresh.concentrates gn gr
  refine ⟨min h₁ (min h₂ h₃), lt_min h10 (lt_min h20 h30), fun h σ A h0 hh hσ hn => ?_, fun h σ h0 hh hl hσ hn k s s0 => ?_⟩
  · have S := scaled_of gr h0 hσ hn
    obtain ⟨⟨R, R0, fix⟩, Y⟩ := X h σ _ S (hh.trans ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨-, -, Y⟩ := Y R R0 fix
    obtain ⟨⟨D₀, ex⟩, -⟩ := Y A
    refine ⟨max 16 ⌈D₀ ^ 2⌉₊, fun D C hD hC => ?_⟩
    have D16 : 16 ≤ D := (le_max_left _ _).trans hD
    have fr : Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) = D := finrank_euclideanSpace_fin
    have A0 : 0 ≤ A := (hC.nonneg ⟨0, by omega⟩).trans (hC.le _)
    have big : D₀ ≤ √(dim (EuclideanSpace ℝ (Fin D))) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [dim, fr]
      exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hD)
    obtain ⟨μ, p, st⟩ := ex (EuclideanSpace ℝ (Fin D)) _ _ _ _ (par_of (by rw [fr]; exact D16) h0 hσ gr rfl)
      (CoordLangevin.diag_noise hC.nonneg hC.le hC.average A0).1 big
    exact ⟨_, (stationary_diagonal (by omega) h0 γr σ C).mpr ⟨μ, p, st, rfl⟩⟩
  · obtain ⟨R, G, fix⟩ := O h σ h0 (fun j => (hh j).trans ((min_le_right _ _).trans (min_le_left _ _))) hl hσ hn
    obtain ⟨ρ, ρ1, ρ2⟩ := H h σ _ R (fun j => scaled_of gr (h0 j) (hσ j) (hn j)) G (fun j => (hh j).trans (min_le_left _ _)) fix k fun a => √(s a)
    refine ⟨fun j => (ρ j).map readPairs, fun j A D C c μ hD hC hc hs st =>
      high_dimension (h0 j) (hσ j) gr (ρ1 j) hD hC hc hs st, ?_⟩
    have t := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ρ2 readPairs_cont
    have T : ∀ a, (√(s a) ^ 2 * γn + γr) / (γn + γr) = temperature γn γr (s a) := fun a => by
      rw [Real.sq_sqrt (s0 a), temperature, add_comm γr γn]; ring_nf
    simp only [T] at t
    have T0 : ∀ a, 0 ≤ temperature γn γr (s a) := fun a => div_nonneg (add_nonneg gr (mul_nonneg gn.le (s0 a))) (add_nonneg gr gn.le)
    rwa [limit_pairs T0] at t

end RTS.Paper.RayTracer
