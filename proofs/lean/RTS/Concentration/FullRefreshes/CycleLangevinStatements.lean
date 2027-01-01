import RTS.Concentration.FullRefreshes.CycleToLangevin
import RTS.Concentration.Coordinates.CoordinatesToLangevin

/-!
# The Langevin limit with full velocity refreshes (paper: `ass:F`, `ass:C`(ii), `thm:records`, `prop:temperatures`(iii))

* `langevin_refreshed`: first `D → ∞`, then `h → 0` with `σ² h = 2 γₙ` fixed. The coordinates of the stationary chain with full
  refreshes at angles in `[ϑ₀, ϑ₁]` converge to stationary solutions of the Langevin equation with full velocity refreshes.
* `temperatures`: for a fixed angle the positions at the refreshes become independent `N(0, 1 + (C_aa - 1) Υ(ϑ))`.
* `temperatures_one`: for `C_aa = 1` they become independent `N(0, 1)` for every law of the angles.
* `exists_chainsR`: the hypotheses can hold.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace RTS.CoordRefreshedMain

open Langevin Sampler NoisyStep StepDrift CoordNoise CoordProb CoordPath CoordStable CoordCycleChain CoordRefreshLimit
  CoordRefreshSecond CoordRecord
  CoordBrownian CoordLangevinCycle CoordRefreshHigh CoordRefreshTraj CoordRefreshed LimitLinear

section steps
variable {ϑ ϑ₀ ϑ₁ h : ℝ}

theorem steps_lower (hh : 0 < h) (h1 : h ≤ ϑ₀ / 2) (h2 : ϑ₀ ≤ ϑ) : ϑ₀ / 2 ≤ ⌊ϑ / h⌋₊ * h := by
  have k := Nat.lt_floor_add_one (ϑ / h)
  rw [div_lt_iff₀ hh] at k
  linarith

theorem steps_upper (hh : 0 < h) (h0 : 0 ≤ ϑ) (h1 : ϑ ≤ ϑ₁) : ⌊ϑ / h⌋₊ * h ≤ ϑ₁ := by
  have k := Nat.floor_le (div_nonneg h0 hh.le)
  rw [le_div_iff₀ hh] at k
  linarith

end steps

/-- **`ass:F` as a theorem.** Let `γₙ > 0` and `0 < ϑ₀ ≤ ϑ₁`. There is `h₀` such that the following holds for all steps `h j ≤
h₀` with `h j → 0` and noise `σ j ^ 2 h j = 2 γₙ`. The angle `ang a` of a trajectory has any law on `[ϑ₀, ϑ₁]`, and the
trajectory has `⌊ang a / h⌋` steps. The Langevin chain, in which `r` coordinates solve `x' = v`, `v' = -x - γₙ v + (2 γₙ)^(1/2)
s₀ W'` with independent Brownian motions from fresh independent `N(0, 1)` velocities, has exactly one stationary law `ν`. For
all times `τ` there are laws `ρ j` such that `ρ j` is the limit `D → ∞` at step `h j` of `n + 1` consecutive trajectories of `r`
coordinates with `s₀ a ^ 2 = C_aa`, and `ρ j` converges to the law of `n + 1` consecutive trajectories of the stationary
Langevin chain. -/
theorem langevin_refreshed {γn ϑ₀ ϑ₁ : ℝ} (hγ : 0 < γn) (hϑ : 0 < ϑ₀) (h01 : ϑ₀ ≤ ϑ₁) : ∃ h0, 0 < h0 ∧ ∀ h σ : ℕ → ℝ,
    (∀ j, 0 < h j) → (∀ j, h j ≤ h0) → Tendsto h atTop (𝓝 0) → (∀ j, 0 < σ j) → (∀ j, σ j ^ 2 * h j = 2 * γn) →
    ∀ (A : Type) [MeasurableSpace A] (ang : A → ℝ), Measurable ang → (∀ a, ϑ₀ ≤ ang a) → (∀ a, ang a ≤ ϑ₁) →
    ∀ (Λ : Measure A) [IsProbabilityMeasure Λ] (r : ℕ) (s₀ : Fin r → ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ), Good B P →
    ∃ ν : Measure (Fin r → ℝ), ∃ _ : IsProbabilityMeasure ν, Stat (Gc γn (fun a => √(2 * γn) * s₀ a) B ang) (inB Λ P r) ν ∧
      (∀ ν' : Measure (Fin r → ℝ), IsProbabilityMeasure ν' → Stat (Gc γn (fun a => √(2 * γn) * s₀ a) B ang) (inB Λ P r) ν' →
        ν' = ν) ∧
      ∀ (m : ℕ) (τ : Fin m → ℝ), (∀ q, 0 ≤ τ q) → ∀ n : ℕ,
        ∃ ρ : ℕ → ProbabilityMeasure (Fin (n + 1) → (Fin r → ℝ) × (Fin r → Fin m → Fin 2 → ℝ)),
          (∀ j, HighDimR (h j) (σ j) (fun a => ⌊ang a / h j⌋₊) Λ s₀ (fun q => ⌊τ q / h j⌋₊) n (ρ j)) ∧
          Tendsto ρ atTop (𝓝 (recLaw (Gc γn (fun a => √(2 * γn) * s₀ a) B ang) id (gc γn (fun a => √(2 * γn) * s₀ a) B ang τ)
            (inB Λ P r) ν n)) := by
  obtain ⟨h1, h10, C₀, C00, Hi⟩ := high hγ (half_pos hϑ) (by linarith : 0 ≤ ϑ₁)
  refine ⟨min h1 (ϑ₀ / 2), lt_min h10 (half_pos hϑ), fun h σ hp hle hl σp hn A _ ang ma a0 a1 Λ _ r s₀ Ω _ P _ B hB => ?_⟩
  have key := fun j => Hi (h j) (σ j) (hp j) ((hle j).trans (min_le_left _ _)) (σp j) (hn j)
  choose R R0 R1 fix rest using key
  have G : LimitLinear.Regime γn 0 h σ (fun _ => 0) R := by
    refine ⟨hp, hl, σp, hn, fun _ => le_rfl, RefreshFactor.Near.tendsto hp hl fun j => .of_eq (by norm_num), R0, ?_⟩
    have := hl.const_mul C₀
    rw [mul_zero] at this
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) R1 this)
  have mk : ∀ j, Measurable fun a => ⌊ang a / h j⌋₊ := fun j => Nat.measurable_floor.comp (ma.div_const _)
  have ka : ∀ j a, ϑ₀ / 2 ≤ ⌊ang a / h j⌋₊ * h j := fun j a => steps_lower (hp j) ((hle j).trans (min_le_right _ _)) (a0 a)
  have kb : ∀ j a, ⌊ang a / h j⌋₊ * h j ≤ ϑ₁ := fun j a => steps_upper (hp j) (hϑ.le.trans (a0 a)) (a1 a)
  have k0 : ∀ j a, ⌊ang a / h j⌋₊ ≠ 0 := fun j a h0 => by
    have := ka j a
    rw [h0, Nat.cast_zero, zero_mul] at this; linarith
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = 1 + ∑ a, s₀ a ^ 2 := ⟨_, rfl⟩
  have S1 : 1 ≤ S₀ := by rw [hS₀]; linarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => sq_nonneg (s₀ a)]
  have hS : ∀ a, s₀ a ^ 2 ≤ S₀ := fun a => by
    rw [hS₀]; linarith [Finset.single_le_sum (f := fun a => s₀ a ^ 2) (fun a _ => sq_nonneg (s₀ a)) (Finset.mem_univ a)]
  -- the stationary laws of the limit chains
  have ex : ∀ j, ∃ ν : Measure (Fin r → ℝ), IsProbabilityMeasure ν ∧ Stat (Gh (h j) (σ j) (R j) s₀ fun a => ⌊ang a / h j⌋₊)
    (inL Λ r) ν := fun j => by
    obtain ⟨q, q0, q1, hq⟩ := entry_unif (hp j) (R0 j) (σp j) (fix j) ⌊ϑ₁ / h j⌋₊
    refine (exists_nu (hp j) (R0 j) (σp j) (fix j) (mk j) hS S1 (sq_nonneg q) (by nlinarith) fun a => ?_).1
    have := hq _ (k0 j a) (Nat.floor_le_floor ((div_le_div_iff_of_pos_right (hp j)).mpr (a1 a)))
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  choose ν pν st using ex
  -- they are tight
  obtain ⟨c, c0, c1, hc⟩ := contraction hγ G fix hϑ
  have tν : ∀ a, Tight atTop ν fun _ x => x a := fun a => by
    refine tight_of_lintegral (B := 2 * ENNReal.ofReal (S₀ * 2 / (1 - c)))
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
      (fun j => (measurable_pi_apply a).norm.aemeasurable) ?_
    filter_upwards [hc, (tendsto_order.mp G.R_lim).2 2 (by norm_num)] with j hj Rj
    have b := (exists_nu (Λ := Λ) (r := r) (hp j) (R0 j) (σp j) (fix j) (mk j) hS S1 c0 c1 fun a =>
      hj _ (Nat.floor_le_floor ((div_le_div_iff_of_pos_right (hp j)).mpr (a0 a)))).2 (ν j) (pν j) (st j) a
    simp only [Real.norm_eq_abs, sq_abs]
    refine b.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Rj.le (by linarith)) (by linarith)
  have hc2 : ∀ a, (√(2 * γn) * s₀ a) ^ 2 = 2 * γn * s₀ a ^ 2 := fun a => by rw [mul_pow, Real.sq_sqrt (by positivity)]
  obtain ⟨⟨ν₀, pν₀, st₀⟩, un⟩ := exists_unique (Λ := Λ) (r := r) hB hγ ma hϑ a0 (fun a => sq_nonneg (s₀ a)) hc2
  refine ⟨ν₀, pν₀, st₀, fun ν' h1 h2 => un ν' ν₀ h1 pν₀ h2 st₀, fun m τ hτ n => ?_⟩
  exact ⟨fun j => recLaw (Gh (h j) (σ j) (R j) s₀ fun a => ⌊ang a / h j⌋₊) id
    (gh (h j) (σ j) (R j) s₀ (fun a => ⌊ang a / h j⌋₊) fun q => ⌊τ q / h j⌋₊) (inL Λ r) (ν j) n,
    fun j => (rest j A _ (mk j) (ka j) (kb j) Λ).2 r s₀ (ν j) (st j) m _ n, limit_h hB hγ G ma hϑ a0 st tν st₀ hτ n⟩

/-! ### Positions at the refreshes -/

/-- A probability law as an element of the space of probability laws. -/
noncomputable def mkP {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν] : ProbabilityMeasure S :=
    ⟨ν, inferInstance⟩

/-- The refreshed chains at step `h` have the limit law `ρ`, as `D → ∞`, for the positions `√D x·e_a` at a refresh. -/
def EndLaw {A : Type} [MeasurableSpace A] (h σ : ℝ) (k : A → ℕ) (Λ : Measure A) [IsProbabilityMeasure Λ] {r : ℕ} (s₀ : Fin r → ℝ)
    (ρ : ProbabilityMeasure (Fin r → ℝ)) : Prop :=
  ∀ (c : ℝ) (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ : ℕ → ℝ) (K : ∀ i, E i →L[ℝ] E i) (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)], ChainsR h σ c k Λ E d κ K μ → ∀ (e f : ∀ i, Fin r → E i),
      (∀ i, Orthonormal ℝ (e i)) → (∀ i, Orthonormal ℝ (f i)) → ∀ (s : ℕ → Fin r → ℝ), (∀ i j, (K i).adjoint (e i j) =
        s i j • f i j) →
      (∀ j, Tendsto (fun i => s i j) atTop (𝓝 (s₀ j))) →
        Tendsto (fun i => mkP ((μ i).map (pos (d i) (e i)))) atTop (𝓝 ρ)

/-- The endpoint of the first trajectory in the space of records. -/
theorem cont_first (r : ℕ) : Continuous fun y : Fin 1 → (Fin r → ℝ) × (Fin r → Fin 0 → Fin 2 → ℝ) => (y 0).1 :=
  continuous_fst.comp (continuous_apply 0)

/-- Under a stationary law the endpoint of a transition has the same law. -/
theorem first_law {S Θ F₁ F₂ : Type*} [MeasurableSpace S] [MeasurableSpace Θ] [MeasurableSpace F₁] [MeasurableSpace F₂]
    {Φ : S × Θ → S}
    {N : Measure Θ} [IsProbabilityMeasure N] {μ : Measure S} [IsProbabilityMeasure μ] (hΦ : Measurable Φ) {a : S → F₁}
      (ma : Measurable a)
    {b : S × Θ → F₂} (mb : Measurable b) (hμ : Stat Φ N μ) :
    ((recLaw Φ a b N μ 0 : ProbabilityMeasure (Fin 1 → F₁ × F₂)) : Measure (Fin 1 → F₁ × F₂)).map (fun y => (y 0).1) =
      μ.map a := by
  have m0 : Measurable fun y : Fin 1 → F₁ × F₂ => (y 0).1 := measurable_fst.comp (measurable_pi_apply 0)
  change ((μ.prod (seqL N)).map _).map _ = _
  rw [Measure.map_map m0 (measurable_rec hΦ ma mb 0)]
  have l := run_law (N := N) (μ := μ) hΦ 1
  have m1 : Measurable fun p : S × (ℕ → Θ) => (run Φ p.1 p.2 1, p.2 1) :=
    (measurable_run hΦ 1).prodMk ((measurable_pi_apply 1).comp measurable_snd)
  have l1 := congrArg (fun ν : Measure (S × Θ) => ν.map fun q => a q.1) l
  beta_reduce at l1
  have ma1 : Measurable fun q : S × Θ => a q.1 := ma.comp measurable_fst
  rw [Measure.map_map ma1 m1, Function.iterate_one, show law Φ N μ = μ from hμ] at l1
  refine l1.trans ?_
  have e : (fun q : S × Θ => a q.1) = a ∘ Prod.fst := rfl
  rw [e, ← Measure.map_map ma measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

/-- The limit of the records gives the limit of the endpoints. -/
theorem endLaw_of {A : Type} [MeasurableSpace A] {h σ : ℝ} {k : A → ℕ} (mk : Measurable k) {Λ : Measure A}
    [IsProbabilityMeasure Λ] {r : ℕ}
    {s₀ : Fin r → ℝ} {ρ : ProbabilityMeasure (Fin 1 → (Fin r → ℝ) × (Fin r → Fin 0 → Fin 2 → ℝ))}
    (H : HighDimR h σ k Λ s₀ (Fin.elim0 : Fin 0 → ℕ) 0 ρ) : EndLaw h σ k Λ s₀ (ρ.map fun y => (y 0).1) := by
  intro c E _ _ _ _ _ d κ K μ _ C e f he hf s hs hs₀
  haveI : ∀ i, Nontrivial (E i) := fun i => nontriv (C.par i)
  have L := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (H c E d κ K μ C e f he hf s hs hs₀) (cont_first r)
  refine L.congr fun i => Subtype.ext ?_
  exact first_law (measurable_cyc mk) (measurable_pos _) (measurable_recK mk _ _) (C.stat i)

/-- **The positions at the refreshes** for angles in `[ϑ₀, ϑ₁]` with any law: they converge to every stationary law of the
Langevin chain, and there is exactly one. -/
theorem endpoints {γn ϑ₀ ϑ₁ : ℝ} (hγ : 0 < γn) (hϑ : 0 < ϑ₀) (h01 : ϑ₀ ≤ ϑ₁) : ∃ h0, 0 < h0 ∧ ∀ h σ : ℕ → ℝ,
    (∀ j, 0 < h j) → (∀ j, h j ≤ h0) → Tendsto h atTop (𝓝 0) → (∀ j, 0 < σ j) → (∀ j, σ j ^ 2 * h j = 2 * γn) →
    ∀ (A : Type) [MeasurableSpace A] (ang : A → ℝ), Measurable ang → (∀ a, ϑ₀ ≤ ang a) → (∀ a, ang a ≤ ϑ₁) →
    ∀ (Λ : Measure A) [IsProbabilityMeasure Λ] (r : ℕ) (s₀ : Fin r → ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ), Good B P → ∀ (ν : Measure (Fin r → ℝ)) [IsProbabilityMeasure ν],
      Stat (Gc γn (fun a => √(2 * γn) * s₀ a) B ang) (inB Λ P r) ν →
        ∃ ρ : ℕ → ProbabilityMeasure (Fin r → ℝ), (∀ j, EndLaw (h j) (σ j) (fun a => ⌊ang a / h j⌋₊) Λ s₀ (ρ j)) ∧
          Tendsto ρ atTop (𝓝 (mkP ν)) := by
  obtain ⟨h0, h00, H⟩ := langevin_refreshed hγ hϑ h01
  refine ⟨h0, h00, fun h σ hp hle hl σp hn A _ ang ma a0 a1 Λ _ r s₀ Ω _ P _ B hB ν _ st => ?_⟩
  obtain ⟨ν₀, pν₀, st₀, un, L⟩ := H h σ hp hle hl σp hn A ang ma a0 a1 Λ r s₀ Ω P B hB
  obtain rfl := un ν inferInstance st
  obtain ⟨ρ, h1, h2⟩ := L 0 (Fin.elim0 : Fin 0 → ℝ) (fun q => q.elim0) 0
  have mk : ∀ j, Measurable fun a => ⌊ang a / h j⌋₊ := fun j => Nat.measurable_floor.comp (ma.div_const _)
  refine ⟨fun j => (ρ j).map fun y => (y 0).1, fun j => endLaw_of (mk j) ?_, ?_⟩
  · have := h1 j
    rwa [show (fun q : Fin 0 => ⌊(Fin.elim0 : Fin 0 → ℝ) q / h j⌋₊) = (Fin.elim0 : Fin 0 → ℕ) from funext fun q =>
      q.elim0] at this
  · have L2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h2 (cont_first r)
    have e : ((recLaw (Gc γn (fun a => √(2 * γn) * s₀ a) B ang) id (gc γn (fun a => √(2 * γn) * s₀ a) B ang
      (Fin.elim0 : Fin 0 → ℝ))
        (inB Λ P r) ν 0).map fun y => (y 0).1) = mkP ν := by
      refine Subtype.ext ?_
      exact (first_law (measurable_Gc hB hγ ma) measurable_id (measurable_gc hB hγ ma) st).trans Measure.map_id
    rwa [e] at L2

/-- **`prop:temperatures`(iii)**: with full refreshes at the fixed angle `ϑ > 0`, as `D → ∞` and then `h → 0`, the positions of
`r` coordinates at the refreshes become independent with laws `N(0, 1 + (C_aa - 1) Υ(ϑ))`, `C_aa = s₀ a ^ 2`. -/
theorem temperatures {γn ϑ : ℝ} (hγ : 0 < γn) (hϑ : 0 < ϑ) : ∃ h0, 0 < h0 ∧ ∀ h σ : ℕ → ℝ,
    (∀ j, 0 < h j) → (∀ j, h j ≤ h0) → Tendsto h atTop (𝓝 0) → (∀ j, 0 < σ j) → (∀ j, σ j ^ 2 * h j = 2 * γn) → ∀ (r : ℕ)
      (s₀ : Fin r → ℝ),
      ∃ ρ : ℕ → ProbabilityMeasure (Fin r → ℝ), (∀ j, EndLaw (h j) (σ j) (fun _ : Unit => ⌊ϑ / h j⌋₊) (Measure.dirac ()) s₀
        (ρ j)) ∧
        Tendsto ρ atTop (𝓝 (mkP (Measure.pi fun a => Reference.gauss ℝ √(1 + (s₀ a ^ 2 - 1) * dilution γn ϑ)))) := by
  obtain ⟨Ω, _, P, B, _, hB⟩ := exists_good
  obtain ⟨h0, h00, H⟩ := endpoints hγ hϑ le_rfl
  refine ⟨h0, h00, fun h σ hp hle hl σp hn r s₀ => ?_⟩
  have hc2 : ∀ a, (√(2 * γn) * s₀ a) ^ 2 = 2 * γn * s₀ a ^ 2 := fun a => by rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact H h σ hp hle hl σp hn Unit (fun _ => ϑ) measurable_const (fun _ => le_rfl) (fun _ => le_rfl)
    (Measure.dirac ()) r s₀ Ω P B hB _
    (stat_angle hB hγ hϑ (fun a => sq_nonneg (s₀ a)) hc2)

/-- **Unit temperature**: for `C_aa = 1` the positions at the refreshes become independent standard normal variables, for every
law of the angles on `[ϑ₀, ϑ₁]`. -/
theorem temperatures_one {γn ϑ₀ ϑ₁ : ℝ} (hγ : 0 < γn) (hϑ : 0 < ϑ₀) (h01 : ϑ₀ ≤ ϑ₁) : ∃ h0, 0 < h0 ∧ ∀ h σ : ℕ → ℝ,
    (∀ j, 0 < h j) → (∀ j, h j ≤ h0) → Tendsto h atTop (𝓝 0) → (∀ j, 0 < σ j) → (∀ j, σ j ^ 2 * h j = 2 * γn) →
    ∀ (A : Type) [MeasurableSpace A] (ang : A → ℝ), Measurable ang → (∀ a, ϑ₀ ≤ ang a) → (∀ a, ang a ≤ ϑ₁) →
    ∀ (Λ : Measure A) [IsProbabilityMeasure Λ] (r : ℕ) (s₀ : Fin r → ℝ), (∀ a, s₀ a ^ 2 = 1) →
      ∃ ρ : ℕ → ProbabilityMeasure (Fin r → ℝ), (∀ j, EndLaw (h j) (σ j) (fun a => ⌊ang a / h j⌋₊) Λ s₀ (ρ j)) ∧
        Tendsto ρ atTop (𝓝 (mkP (Measure.pi fun _ => Reference.gauss ℝ 1))) := by
  obtain ⟨Ω, _, P, B, _, hB⟩ := exists_good
  obtain ⟨h0, h00, H⟩ := endpoints hγ hϑ h01
  refine ⟨h0, h00, fun h σ hp hle hl σp hn A _ ang ma a0 a1 Λ _ r s₀ hs => ?_⟩
  have hc2 : ∀ a, (√(2 * γn) * s₀ a) ^ 2 = 2 * γn := fun a => by rw [mul_pow, Real.sq_sqrt (by positivity), hs, mul_one]
  exact H h σ hp hle hl σp hn A ang ma a0 a1 Λ r s₀ Ω P B hB _ (stat_one hB hγ ma (fun a => hϑ.trans_le (a0 a)) hc2)

/-! ### The hypotheses can hold -/

/-- Stationary refreshed chains exist in all dimensions from some `N` on, for every sequence of diagonal noise covariances with
entries in `[0, c]` and trace `D`. In particular isotropic noise is included. -/
theorem exists_chainsR {γn a b : ℝ} (hγ : 0 < γn) (ha : 0 < a) (hb : 0 ≤ b) : ∃ h0, 0 < h0 ∧ ∀ h σ : ℝ, 0 < h → h ≤ h0 → 0 < σ →
    σ ^ 2 * h = 2 * γn → ∀ (A : Type) [MeasurableSpace A] (k : A → ℕ), Measurable k → (∀ i, a ≤ k i * h) → (∀ i, k i * h ≤ b) →
    ∀ (Λ : Measure A) [IsProbabilityMeasure Λ] (c : ℝ), 0 ≤ c → ∃ N : ℕ, 16 ≤ N ∧ ∀ C : ∀ i : ℕ, Fin (N + i) → ℝ,
      (∀ i j, 0 ≤ C i j ∧ C i j ≤ c) → (∀ i, ∑ j, C i j = ((N + i : ℕ) : ℝ)) →
        ∃ μ : ∀ i : ℕ, Measure (EuclideanSpace ℝ (Fin (N + i))), (∀ i, IsProbabilityMeasure (μ i)) ∧
          ChainsR h σ c k Λ (fun i => EuclideanSpace ℝ (Fin (N + i))) (fun i => √((N + i : ℕ) : ℝ))
            (fun i => ((N + i : ℕ) : ℝ) / (((N + i : ℕ) : ℝ) - 1)) (fun i => CoordLangevin.dg fun j => √(C i j)) μ := by
  obtain ⟨h0, h00, C₀, -, H⟩ := high hγ ha hb
  refine ⟨h0, h00, fun h σ hh hle hσ hn A _ k mk ka kb Λ _ c c0 => ?_⟩
  obtain ⟨R, -, -, -, H⟩ := H h σ hh hle hσ hn
  obtain ⟨D₀, ex⟩ := (H A k mk ka kb Λ).1 c
  obtain ⟨N, hN⟩ : ∃ N, N = max 16 ⌈D₀ ^ 2⌉₊ := ⟨_, rfl⟩
  have n16 : 16 ≤ N := by rw [hN]; exact le_max_left _ _
  have nD : D₀ ^ 2 ≤ (N : ℝ) := by rw [hN]; exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  refine ⟨N, n16, fun C hC hs => ?_⟩
  have pos : ∀ i : ℕ, (0 : ℝ) < ((N + i : ℕ) : ℝ) := fun i => by exact_mod_cast (by omega : 0 < N + i)
  have par : ∀ i : ℕ, Par (EuclideanSpace ℝ (Fin (N + i))) h σ 0 √((N + i : ℕ) : ℝ)
    (((N + i : ℕ) : ℝ) / (((N + i : ℕ) : ℝ) - 1)) 0 :=
    fun i => by
      have s1 : √((N + i : ℕ) : ℝ) ^ 2 = ((N + i : ℕ) : ℝ) := Real.sq_sqrt (pos i).le
      refine ⟨hh, hσ, le_rfl, Real.sqrt_nonneg _, ?_, ?_, ?_, le_rfl, by norm_num⟩
      · rw [s1, finrank_euclideanSpace_fin]
      · rw [finrank_euclideanSpace_fin]; omega
      · rw [s1]
  have nrm : ∀ i, Nrm (CoordLangevin.dg fun j => √(C i j)) c := fun i =>
    (CoordLangevin.diag_noise (fun j => (hC i j).1) (fun j => (hC i j).2) (hs i) c0).1
  have big : ∀ i : ℕ, D₀ ≤ √((N + i : ℕ) : ℝ) := fun i => by
    refine Real.le_sqrt_of_sq_le (nD.trans ?_)
    exact_mod_cast Nat.le_add_right N i
  have e := fun i => ex (EuclideanSpace ℝ (Fin (N + i))) _ _ _ (par i) (nrm i) (big i)
  choose μ p hμ using e
  refine ⟨μ, p, par, nrm, ?_, hμ⟩
  refine Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp ?_)
  exact tendsto_atTop_mono (fun i => Nat.le_add_left i N) tendsto_id

end RTS.CoordRefreshedMain
