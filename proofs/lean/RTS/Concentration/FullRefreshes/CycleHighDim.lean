import RTS.Concentration.FullRefreshes.CycleFixedStepLimit
import RTS.Concentration.FullRefreshes.CycleConcentration

/-!
# The refreshed chain in high dimension for every law of the number of steps (paper: `ass:F`, `ass:C`(ii))

* `ChainsR`: stationary refreshed chains along dimensions that grow. `HighDimR`: their common limit `D → ∞`.
* `high`: in friction scaling with `h ≤ h₀` the limit exists for every stationary chain and equals the law of the refreshed limit
  chain. The hypotheses can hold, because stationary chains exist from some dimension on.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix Filter Topology
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.CoordRefreshHigh

open Sampler NoisyStep StepMoments StepDrift CoordNoise CoordProb CoordPath CoordDrift CoordConcentration LimitLinear CoordStable
  CoordChain CoordCycleChain CoordRefreshStep CoordRefreshLimit CoordRecord

/-- Stationary chains with full refreshes at step `h`, with noise matrices `K i`, along dimensions `D = d² → ∞`. A trajectory has
`k a` steps, where the control `a` has the law `Λ`. -/
structure ChainsR {A : Type} [MeasurableSpace A] (h σ c : ℝ) (k : A → ℕ) (Λ : Measure A) (E : ℕ → Type)
    [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (d κ : ℕ → ℝ) (K : ∀ i, E i →L[ℝ] E i) (μ : ∀ i, Measure (E i)) : Prop where
  par : ∀ i, Par (E i) h σ 0 (d i) (κ i) 0
  nrm : ∀ i, Nrm (K i) c
  lim : Tendsto d atTop atTop
  stat : ∀ i, Stat (cycK h σ (d i) (κ i) (K i) k) (cycN Λ (E i)) (μ i)

/-- The refreshed chains at step `h` have the limit law `ρ` as `D → ∞`. The law `ρ` describes `n + 1` consecutive trajectories
of `r` coordinates: the positions at the ends, and the pairs `(√D x·e, √D u·e)` at the steps `nq`, stopped at the end of the
trajectory. All stationary chains are included, all noise matrices with `tr K Kᵀ = D` and `‖K‖² ≤ c` for some `c`, and all
orthonormal directions with noise factors that converge to `s₀`. -/
def HighDimR {A : Type} [MeasurableSpace A] (h σ : ℝ) (k : A → ℕ) (Λ : Measure A) [IsProbabilityMeasure Λ] {r m : ℕ}
    (s₀ : Fin r → ℝ)
    (nq : Fin m → ℕ) (n : ℕ) (ρ : ProbabilityMeasure (Fin (n + 1) → (Fin r → ℝ) × (Fin r → Fin m → Fin 2 → ℝ))) : Prop :=
  ∀ (c : ℝ) (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ : ℕ → ℝ) (K : ∀ i, E i →L[ℝ] E i) (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)], ChainsR h σ c k Λ E d κ K μ → ∀ [∀ i, Nontrivial (E i)] (e f : ∀ i, Fin r → E i),
      (∀ i, Orthonormal ℝ (e i)) → (∀ i, Orthonormal ℝ (f i)) → ∀ (s : ℕ → Fin r → ℝ), (∀ i j, (K i).adjoint (e i j) =
        s i j • f i j) →
      (∀ j, Tendsto (fun i => s i j) atTop (𝓝 (s₀ j))) →
        Tendsto (fun i => recLaw (cycK h σ (d i) (κ i) (K i) k) (pos (d i) (e i)) (recK h σ (d i) (κ i) (K i) k (e i) nq)
          (cycN Λ (E i)) (μ i) n) atTop (𝓝 ρ)

theorem nontriv {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h σ T d κ ν : ℝ}
    (P : Par E h σ T d κ ν) : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_lt_of_le (by norm_num) P.h16)

/-- Concentration gives the moment bounds of `Near`. -/
theorem near_of {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E]
    {h σ R d κ C₂ C₆ : ℝ} {K : E →L[ℝ] E} (P : Par E h σ 0 d κ 0) (hR : 0 < R) (C20 : 0 ≤ C₂) {J : ℕ} {ρ : Measure (E × Dir E)}
    [IsProbabilityMeasure ρ]
    (h2 : ∀ j ≤ J, ∫⁻ s, ENNReal.ofReal (dist (obs s) (R, 0) ^ 2) ∂((law (stepK h σ d κ 0 K) (NL E))^[j] ρ) ≤ ENNReal.ofReal
      (C₂ * (1 / d) ^ 2))
    (h6 : ∀ j ≤ J, ∫⁻ s, ENNReal.ofReal (dist (obs s) (R, 0) ^ 6) ∂((law (stepK h σ d κ 0 K) (NL E))^[j] ρ) ≤ ENNReal.ofReal
      (C₆ * (1 / d) ^ 6)) :
    Near h σ R (8 * (1 + 2 * R ^ 2) + 16 * C₂) C₆ d κ K J ρ := by
  refine ⟨fun j hj => ?_, h6⟩
  haveI := prob_iter (Φ := stepK h σ d κ 0 K) (N := NL E) (μ := ρ) measurable_stepK j
  have pt : ∀ s : E × Dir E, ENNReal.ofReal ((1 + ‖s.1‖) ^ 4) ≤ ENNReal.ofReal (8 * (1 + 2 * R ^ 2)) +
      ENNReal.ofReal 16 * ENNReal.ofReal (dist (obs s) (R, 0) ^ 2) := fun s => by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a1 : |‖s.1‖ ^ 2 - R| ≤ dist (obs s) (R, 0) := by
      rw [← Real.dist_eq]; exact le_max_left _ _
    obtain ⟨x, hx⟩ : ∃ x, x = ‖s.1‖ := ⟨_, rfl⟩
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = dist (obs s) (R, 0) := ⟨_, rfl⟩
    rw [← hx, ← hδ] at a1
    rw [← hx, ← hδ]
    have a2 : (x ^ 2 - R) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a1 2
    have a3 : (1 + x) ^ 4 ≤ 8 * (1 + x ^ 4) := by
      nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1), sq_nonneg (x ^ 2 - 1), sq_nonneg (x ^ 2 - x)]
    nlinarith [sq_nonneg (x ^ 2 - 2 * R)]
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add_right (mul_le_mul_right (h2 j hj) _) _).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have d4 := P.d4
  have b1 : (1 / d) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
  have := mul_le_mul_of_nonneg_left b1 C20
  linarith

/-- The numbers of steps that are allowed at step `h`. -/
def Steps (h a b : ℝ) : Type := {n : ℕ // a ≤ n * h ∧ n * h ≤ b}

instance (h a b : ℝ) : MeasurableSpace (Steps h a b) := Subtype.instMeasurableSpace
instance (h a b : ℝ) : MeasurableSingletonClass (Steps h a b) := Subtype.instMeasurableSingletonClass

theorem finite_steps {h a b : ℝ} (hh : 0 < h) : Finite (Steps h a b) := by
  have f : ({n : ℕ | a ≤ n * h ∧ n * h ≤ b}).Finite := Set.Finite.subset (Finset.range (⌊b / h⌋₊ + 1)).finite_toSet fun
    n hn => by
    refine Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)))
    rw [le_div_iff₀ hh]; exact hn.2
  exact f.to_subtype

section transfer

variable {A : Type} [MeasurableSpace A] {h σ d κ a b : ℝ} {k : A → ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : E →L[ℝ] E} {Λ : Measure A} [IsProbabilityMeasure Λ]
    {μ : Measure E} [IsProbabilityMeasure μ]

/-- The number of steps as an element of `Steps`. -/
def idx (ka : ∀ i, a ≤ k i * h) (kb : ∀ i, k i * h ≤ b) (i : A) : Steps h a b := ⟨k i, ka i, kb i⟩

theorem measurable_idx (mk : Measurable k) (ka : ∀ i, a ≤ k i * h) (kb : ∀ i, k i * h ≤ b) : Measurable (idx ka kb) :=
    mk.subtype_mk

/-- Only the law of the number of steps matters for stationarity. -/
theorem stat_idx [Nontrivial E] (mk : Measurable k) (ka : ∀ i, a ≤ k i * h) (kb : ∀ i, k i * h ≤ b) :
    Stat (cycK h σ d κ K (Subtype.val : Steps h a b → ℕ)) (cycN (Λ.map (idx ka kb)) E) μ ↔ Stat (cycK h σ d κ K k)
      (cycN Λ E) μ := by
  have mi := measurable_idx mk ka kb
  haveI : IsProbabilityMeasure (Λ.map (idx ka kb)) := (Measure.isProbabilityMeasure_map_iff mi.aemeasurable).mpr inferInstance
  have mT : Measurable (Prod.map (idx ka kb) id : A × (Dir E × (ℕ → E × E)) → _) := mi.prodMap measurable_id
  have e : (cycN Λ E).map (Prod.map (idx ka kb) id) = cycN (Λ.map (idx ka kb)) E := by
    rw [cycN, ← Measure.map_prod_map _ _ mi measurable_id, Measure.map_id]; rfl
  rw [← e]
  exact stat_map (Φ := cycK h σ d κ K (Subtype.val : Steps h a b → ℕ)) (measurable_cyc measurable_subtype_coe) mT

end transfer

/-- **The refreshed chain in high dimension** (`ass:F`, first limit). -/
theorem high {γn a b : ℝ} (hγ : 0 < γn) (ha : 0 < a) (hb : 0 ≤ b) : ∃ h0, 0 < h0 ∧ ∃ C₀, 0 ≤ C₀ ∧
    ∀ h σ : ℝ, 0 < h → h ≤ h0 → 0 < σ → σ ^ 2 * h = 2 * γn → ∃ R, 0 < R ∧ |R - 1| ≤ C₀ * h ∧ Fl h σ 0 (R, 0) = (R, 0) ∧
      ∀ (A : Type) [MeasurableSpace A] (k : A → ℕ), Measurable k → (∀ i, a ≤ k i * h) → (∀ i, k i * h ≤ b) →
      ∀ (Λ : Measure A) [IsProbabilityMeasure Λ],
        (∀ c : ℝ, ∃ D₀, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
          [BorelSpace E] (d κ : ℝ) (K : E →L[ℝ] E), Par E h σ 0 d κ 0 → Nrm K c → D₀ ≤ d →
            ∃ μ : Measure E, IsProbabilityMeasure μ ∧ Stat (cycK h σ d κ K k) (cycN Λ E) μ) ∧
        ∀ (r : ℕ) (s₀ : Fin r → ℝ) (ν : Measure (Fin r → ℝ)) [IsProbabilityMeasure ν], Stat (Gh h σ R s₀ k) (inL Λ r) ν →
          ∀ (m : ℕ) (nq : Fin m → ℕ) (n : ℕ),
            HighDimR h σ k Λ s₀ nq n (recLaw (Gh h σ R s₀ k) id (gh h σ R s₀ k nq) (inL Λ r) ν n) := by
  obtain ⟨h0, h00, C₀, C00, H⟩ := CoordCycleConc.refreshed hγ ha hb
  refine ⟨h0, h00, C₀, C00, fun h σ hh hh0 hσ hn => ?_⟩
  obtain ⟨R, R0, R1, fix, H⟩ := H h σ hh hh0 hσ hn
  refine ⟨R, R0, R1, fix, ?_⟩
  intro A _ k mk ka kb Λ _
  haveI : Nonempty A := Λ.nonempty_of_neZero
  haveI : Finite (Steps h a b) := finite_steps hh
  haveI : Fintype (Steps h a b) := Fintype.ofFinite _
  haveI : Nonempty (Steps h a b) := ⟨idx ka kb (Classical.arbitrary A)⟩
  have mi := measurable_idx mk ka kb
  haveI : IsProbabilityMeasure (Λ.map (idx ka kb)) := (Measure.isProbabilityMeasure_map_iff mi.aemeasurable).mpr inferInstance
  have H' := H (Steps h a b) Subtype.val (fun i => i.2.1) (fun i => i.2.2)
  refine ⟨fun c => ?_, ?_⟩
  · obtain ⟨D₀, ex⟩ := (H' c).1
    refine ⟨D₀, ?_⟩
    intro E _ _ _ _ _ d κ K P hK hd
    haveI := nontriv P
    obtain ⟨μ, hμ, st⟩ := ex E d κ K P hK hd (Λ.map (idx ka kb))
    exact ⟨μ, hμ, (stat_idx mk ka kb).mp st⟩
  · intro r s₀ ν _ hν m nq n c E _ _ _ _ _ d κ K μ _ C _ e f he hf s hs hs₀
    obtain ⟨J, hJ⟩ : ∃ J, J = ⌊b / h⌋₊ := ⟨_, rfl⟩
    have k0 : ∀ n : ℕ, a ≤ n * h → n ≠ 0 := fun n hn h0 => by rw [h0, Nat.cast_zero, zero_mul] at hn; linarith
    have kJ : ∀ n : ℕ, n * h ≤ b → n ≤ J := fun n hn => by
      rw [hJ]; refine Nat.le_floor ?_; rwa [le_div_iff₀ hh]
    obtain ⟨C₂, C20, D2, H2⟩ := (H' c).2 2 two_ne_zero J
    obtain ⟨C₆, C60, D6, H6⟩ := (H' c).2 6 (by norm_num) J
    have B0 : 0 ≤ 8 * (1 + 2 * R ^ 2) + 16 * C₂ := by positivity
    obtain ⟨B₂, B20, D₀, H3⟩ := CoordRefreshMoment.endpoint_moment hh hσ R0 fix (A := Steps h a b) (k := Subtype.val)
      (fun i => k0 _ i.2.1) (fun i => kJ _ i.2.2) c B0 C60
    have st : ∀ i, Stat (cycK h σ (d i) (κ i) (K i) (Subtype.val : Steps h a b → ℕ)) (cycN (Λ.map (idx ka kb)) (E i)) (μ i) :=
      fun i =>
      (stat_idx mk ka kb).mpr (C.stat i)
    have near : ∀ i, D2 ≤ d i → D6 ≤ d i → Near h σ R (8 * (1 + 2 * R ^ 2) + 16 * C₂) C₆ (d i) (κ i) (K i) J
      ((μ i).prod (unif (E i))) :=
      fun i i2 i6 => near_of (C.par i) R0 C20
        (H2 (E i) (d i) (κ i) (K i) (C.par i) (C.nrm i) i2 (Λ.map (idx ka kb)) (μ i) inferInstance (st i)).2
        (H6 (E i) (d i) (κ i) (K i) (C.par i) (C.nrm i) i6 (Λ.map (idx ka kb)) (μ i) inferInstance (st i)).2
    refine limit_D hh hσ R0 fix B0 C60 B20 C.par C.nrm C.lim mk (fun i => k0 _ (ka i)) (fun i => kJ _ (kb i)) ?_ he hf hs hs₀
      (fun j => ?_)
      C.stat hν nq n
    · filter_upwards [C.lim.eventually_ge_atTop D2, C.lim.eventually_ge_atTop D6] with i i2 i6 using near i i2 i6
    · filter_upwards [C.lim.eventually_ge_atTop D2, C.lim.eventually_ge_atTop D6, C.lim.eventually_ge_atTop D₀] with i i2 i6 i0
      exact H3 (E i) (d i) (κ i) (K i) (C.par i) (C.nrm i) i0 (Λ.map (idx ka kb)) (μ i) (st i) (near i i2 i6) (e i j)
        ((he i).1 j)

end RTS.CoordRefreshHigh
