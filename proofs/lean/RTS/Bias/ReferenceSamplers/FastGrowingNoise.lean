import RTS.Bias.ReferenceSamplers.StrongNoiseDirection

/-!
# Levels without mass under a stationary law (used for `app:state` and `res:state-noise`)

* `level_null`: if a function `L` of the state changes by at most `δ` per step, and `G(L)` increases by at least `κ` on average
  wherever `L ≥ R`, then a stationary law gives no mass to `{L ≥ R}`. The proof cuts `G` at a level `M` and uses that the
  annuli around the levels `M, M + 2δ, M + 4δ, …` are disjoint.
* `next`: one refresh-free DKD step with the exact kick, a score `g`, and a noise level `σ(y)` at the midpoint `y`.
-/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.TextDirEscape

open Sampler ProductStart

/-! ### Two facts about stationary chains -/

section chain

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {γ : Measure Ω} [IsProbabilityMeasure γ] {μ : Measure Z}
  [IsProbabilityMeasure μ] {nx : Z → Ω → Z}

theorem balance (mn : Measurable fun p : Z × Ω => nx p.1 p.2) (st : (μ.prod γ).map (fun p => nx p.1 p.2) = μ)
    {f : Z → ℝ} (mf : Measurable f)
    {C : ℝ} (hf : ∀ z, |f z| ≤ C) : ∫ z, ∫ ω, f (nx z ω) ∂γ ∂μ = ∫ z, f z ∂μ := by
  have h1 : Integrable (fun p : Z × Ω => f (nx p.1 p.2)) (μ.prod γ) :=
    Integrable.of_bound (mf.comp mn).aestronglyMeasurable C (.of_forall fun p => hf _)
  rw [← integral_prod (fun p : Z × Ω => f (nx p.1 p.2)) h1]
  conv_rhs => rw [← st]
  rw [integral_map mn.aemeasurable mf.aestronglyMeasurable]

/-- If the chain moves from every state of `N'` into `N` with positive probability and `N` is null, then `N'` is null. -/
theorem null_back (mn : Measurable fun p : Z × Ω => nx p.1 p.2) (st : (μ.prod γ).map (fun p => nx p.1 p.2) = μ) {N N' : Set Z}
    (mN : MeasurableSet N) (h : ∀ z ∈ N', 0 < γ {ω | nx z ω ∈ N}) (h0 : μ N = 0) : μ N' = 0 := by
  rw [← st, Measure.map_apply mn mN, Measure.measure_prod_null (mn mN)] at h0
  refine measure_mono_null (fun z hz => ?_) (ae_iff.mp h0)
  exact (h z hz).ne'

variable {L : Z → ℝ} {δ R κ A M₀ : ℝ} {G : ℝ → ℝ}

/-- The balance of `G` cut at the level `M`. -/
theorem cut_balance (mn : Measurable fun p : Z × Ω => nx p.1 p.2) (st : (μ.prod γ).map (fun p => nx p.1 p.2) = μ)
    (mL : Measurable L)
    (hL : ∀ z ω, |L (nx z ω) - L z| ≤ δ) (mG : Monotone G) (Gp : ∀ t, 0 ≤ G t) (G0 : ∀ t < R, G t = 0)
    (hG : ∀ z, R ≤ L z → G (L z) + κ ≤ ∫ ω, G (L (nx z ω)) ∂γ) {M : ℝ} (hA : G M - G (M - 2 * δ) ≤ A * M) :
    κ * μ.real {z | R ≤ L z ∧ L z < M - δ} ≤ A * M * μ.real {z | M - δ ≤ L z ∧ L z < M + δ} := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Z → ℝ, φ = fun z => G (min (L z) M) := ⟨_, rfl⟩
  have mφ : Measurable φ := by rw [hφ]; exact mG.measurable.comp (mL.min measurable_const)
  have φ0 : ∀ z, 0 ≤ φ z := fun z => by rw [hφ]; exact Gp _
  have φM : ∀ z, φ z ≤ G M := fun z => by rw [hφ]; exact mG (min_le_right _ _)
  have φb : ∀ z, |φ z| ≤ G M := fun z => by rw [abs_of_nonneg (φ0 z)]; exact φM z
  have iφ : ∀ z, Integrable (fun ω => φ (nx z ω)) γ := fun z =>
    Integrable.of_bound (mφ.comp (mn.comp measurable_prodMk_left)).aestronglyMeasurable (G M) (.of_forall fun ω => φb _)
  have mB : MeasurableSet {z | R ≤ L z ∧ L z < M - δ} := (measurableSet_le measurable_const mL).inter
    (measurableSet_lt mL measurable_const)
  have mS : MeasurableSet {z | M - δ ≤ L z ∧ L z < M + δ} := (measurableSet_le measurable_const mL).inter
    (measurableSet_lt mL measurable_const)
  have pt : ∀ z, {z | R ≤ L z ∧ L z < M - δ}.indicator (fun _ => κ) z - {z | M - δ ≤ L z ∧ L z < M + δ}.indicator (fun _ => A *
    M) z ≤
      ∫ ω, φ (nx z ω) ∂γ - φ z := fun z => by
    have b := fun ω => abs_le.mp (hL z ω)
    rcases lt_or_ge (L z) (M - δ) with h1 | h1
    · have nS : z ∉ {z | M - δ ≤ L z ∧ L z < M + δ} := fun h => absurd h.1 (not_le.mpr h1)
      have e1 : ∀ ω, φ (nx z ω) = G (L (nx z ω)) := fun ω => by rw [hφ]; simp only; rw [min_eq_left (by linarith [(b ω).2])]
      have e2 : φ z = G (L z) := by
        have δ0 : 0 ≤ δ := by
          rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω⟩⟩
          · exact absurd (measure_univ (μ := γ)) (by rw [univ_eq_empty_iff.mpr hΩ, measure_empty]; exact zero_ne_one)
          · exact (abs_nonneg _).trans (hL z ω)
        rw [hφ]; simp only; rw [min_eq_left (by linarith)]
      rw [indicator_of_notMem nS, sub_zero]
      by_cases h2 : R ≤ L z
      · rw [indicator_of_mem (show z ∈ {z | R ≤ L z ∧ L z < M - δ} from ⟨h2, h1⟩), e2]
        simp only [e1]
        linarith [hG z h2]
      · rw [indicator_of_notMem (show z ∉ {z | R ≤ L z ∧ L z < M - δ} from fun h => h2 h.1), e2, G0 _ (not_le.mp h2), sub_zero]
        exact integral_nonneg fun ω => φ0 _
    · have nB : z ∉ {z | R ≤ L z ∧ L z < M - δ} := fun h => absurd h.2 (not_lt.mpr h1)
      rw [indicator_of_notMem nB, zero_sub]
      by_cases h2 : L z < M + δ
      · rw [indicator_of_mem (show z ∈ {z | M - δ ≤ L z ∧ L z < M + δ} from ⟨h1, h2⟩)]
        have low : G (M - 2 * δ) ≤ ∫ ω, φ (nx z ω) ∂γ := by
          have : ∫ _, G (M - 2 * δ) ∂γ ≤ ∫ ω, φ (nx z ω) ∂γ := by
            refine integral_mono (integrable_const _) (iφ z) fun ω => ?_
            rw [hφ]
            have δ0 : 0 ≤ δ := (abs_nonneg _).trans (hL z ω)
            exact mG (le_min (by linarith [(b ω).1]) (by linarith))
          simpa using this
        linarith [φM z]
      · rw [indicator_of_notMem (show z ∉ {z | M - δ ≤ L z ∧ L z < M + δ} from fun h => h2 h.2), neg_zero]
        have h3 := not_lt.mp h2
        have e1 : ∀ ω, φ (nx z ω) = G M := fun ω => by rw [hφ]; simp only; rw [min_eq_right (by linarith [(b ω).1])]
        simp only [e1, integral_const, probReal_univ, one_smul]
        linarith [φM z]
  have mI : Measurable fun z => ∫ ω, φ (nx z ω) ∂γ :=
    ((mφ.comp mn).stronglyMeasurable.integral_prod_right' (ν := γ)).measurable
  have iI : Integrable (fun z => ∫ ω, φ (nx z ω) ∂γ) μ :=
    Integrable.of_bound mI.aestronglyMeasurable (G M) (.of_forall fun z => by
      refine (norm_integral_le_of_norm_le_const (.of_forall fun ω => φb (nx z ω))).trans ?_
      simp)
  have iφz : Integrable φ μ := Integrable.of_bound mφ.aestronglyMeasurable (G M) (.of_forall φb)
  have tot := integral_mono (((integrable_const κ).indicator mB).sub ((integrable_const (A * M)).indicator mS)) (iI.sub iφz) pt
  simp only [Pi.sub_apply] at tot
  rw [integral_sub ((integrable_const κ).indicator mB) ((integrable_const (A * M)).indicator mS), integral_sub iI iφz,
    balance mn st mφ φb, sub_self, integral_indicator_const _ mB, integral_indicator_const _ mS, smul_eq_mul, smul_eq_mul] at tot
  linarith

/-- **An upper level set with an upward drift is null.** -/
theorem level_null (mn : Measurable fun p : Z × Ω => nx p.1 p.2) (st : (μ.prod γ).map (fun p => nx p.1 p.2) = μ)
    (mL : Measurable L)
    (δ0 : 0 < δ) (κ0 : 0 < κ) (A0 : 0 < A) (hL : ∀ z ω, |L (nx z ω) - L z| ≤ δ) (mG : Monotone G) (Gp : ∀ t, 0 ≤ G t)
    (G0 : ∀ t < R, G t = 0) (hG : ∀ z, R ≤ L z → G (L z) + κ ≤ ∫ ω, G (L (nx z ω)) ∂γ)
    (hA : ∀ M, M₀ ≤ M → G M - G (M - 2 * δ) ≤ A * M) : μ {z | R ≤ L z} = 0 := by
  by_contra hne
  obtain ⟨N, hN⟩ : ∃ N, N = max M₀ 1 := ⟨_, rfl⟩
  have N1 : 1 ≤ N := hN ▸ le_max_right _ _
  have NM : M₀ ≤ N := hN ▸ le_max_left _ _
  let M : ℕ → ℝ := fun k => N + 2 * δ * k
  have Mp : ∀ k, 0 < M k := fun k => by have : 0 ≤ 2 * δ * (k : ℝ) := by positivity
                                        change 0 < N + _; linarith
  let B : ℕ → Set Z := fun k => {z | R ≤ L z ∧ L z < M k - δ}
  let A' : ℕ → Set Z := fun k => {z | M k - δ ≤ L z ∧ L z < M k + δ}
  have mA : ∀ k, MeasurableSet (A' k) := fun k => (measurableSet_le measurable_const mL).inter
    (measurableSet_lt mL measurable_const)
  have step : ∀ k, κ * μ.real (B k) ≤ A * M k * μ.real (A' k) := fun k =>
    cut_balance mn st mL hL mG Gp G0 hG (hA (M k) (NM.trans (by have : 0 ≤ 2 * δ * (k : ℝ) := by positivity
                                                                change N ≤ N + _; linarith)))
  have dis : Pairwise (Function.onFun Disjoint A') := by
    refine (pairwise_disjoint_on A').mpr fun i j hij => ?_
    refine Set.disjoint_left.mpr fun z hi hj => ?_
    have h1 : L z < N + 2 * δ * i + δ := hi.2
    have h2 : N + 2 * δ * j - δ ≤ L z := hj.1
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    nlinarith
  have sum : Summable fun k => μ.real (A' k) := summable_measure_toReal mA dis
  have mono : Monotone B := fun i j hij z hz => ⟨hz.1, hz.2.trans_le (by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    change N + 2 * δ * i - δ ≤ N + 2 * δ * j - δ; gcongr)⟩
  have un : ⋃ k, B k = {z | R ≤ L z} := by
    ext z; simp only [mem_iUnion]; constructor
    · rintro ⟨k, hk⟩; exact hk.1
    · intro hz
      obtain ⟨k, hk⟩ := exists_nat_gt ((L z + δ - N) / (2 * δ))
      refine ⟨k, hz, ?_⟩
      rw [div_lt_iff₀ (by positivity)] at hk
      change L z < N + 2 * δ * k - δ; linarith
  obtain ⟨p, hp⟩ : ∃ p, p = μ.real {z | R ≤ L z} := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; exact ENNReal.toReal_pos hne (measure_ne_top _ _)
  have lim : Tendsto (fun k => μ.real (B k)) atTop (𝓝 p) := by
    have := tendsto_measure_iUnion_atTop (μ := μ) mono
    rw [un] at this
    rw [hp]; exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
  have ev : ∀ᶠ k : ℕ in atTop, κ * p / (2 * A * (N + 2 * δ)) * (1 / ((k : ℝ) + 1)) ≤ μ.real (A' k) := by
    filter_upwards [lim.eventually (lt_mem_nhds (half_lt_self p0))] with k hk
    have h1 : κ * (p / 2) ≤ A * M k * μ.real (A' k) := (mul_le_mul_of_nonneg_left hk.le κ0.le).trans (step k)
    have h2 : M k ≤ (N + 2 * δ) * ((k : ℝ) + 1) := by
      have : 0 ≤ N * (k : ℝ) := by positivity
      change N + 2 * δ * k ≤ _; nlinarith
    have m0 : 0 ≤ μ.real (A' k) := measureReal_nonneg
    have h3 : κ * (p / 2) ≤ A * ((N + 2 * δ) * ((k : ℝ) + 1)) * μ.real (A' k) := h1.trans (by gcongr)
    have k0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_mul_div_comm, mul_one, div_le_iff₀ (by positivity)]
    linarith
  have S2 : Summable fun k : ℕ => κ * p / (2 * A * (N + 2 * δ)) * (1 / ((k : ℝ) + 1)) := by
    refine sum.of_norm_bounded_eventually_nat ?_
    filter_upwards [ev] with k hk
    rw [norm_of_nonneg (by positivity)]; exact hk
  have S3 : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) := (summable_mul_left_iff (by positivity)).mp S2
  have S4 : Summable fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ)) := by simpa using S3
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp S4)

end chain

/-! ### The step -/

section step

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The midpoint of a step of arc `h`. -/
noncomputable def mid (h : ℝ) (z : Phase E) : E := z.1 + (h / 2) • (z.2 : E)

/-- The new direction: the exact kick with the noisy score `g(y) + σ(y)ζ` at the midpoint `y` and the bending constant `c`. -/
noncomputable def turn (h c : ℝ) (g : E → E) (σ : E → ℝ) (z : Phase E) (ζ : E) : Dir E :=
  KK ((c * h) • (g (mid h z) + σ (mid h z) • ζ)) z.2

/-- One refresh-free DKD step. -/
noncomputable def next (h c : ℝ) (g : E → E) (σ : E → ℝ) (z : Phase E) (ζ : E) : Phase E :=
  (mid h z + (h / 2) • (turn h c g σ z ζ : E), turn h c g σ z ζ)

/-- `next` is the splitting `DKD` of `Sampler` with the noisy field `c (g + σζ)`. -/
theorem next_run (h c : ℝ) (g : E → E) (σ : E → ℝ) (z : Phase E) (ζ : E) :
    next h c g σ z ζ = run (fun b y => c • (g y + σ y • b)) ((DKD h).map fun m => (m, ζ)) z := by
  have e : (c * h) • (g (mid h z) + σ (mid h z) • ζ) = h • c • (g (mid h z) + σ (mid h z) • ζ) := by rw [smul_smul, mul_comm]
  simp only [next, turn, e]; rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {h c : ℝ} {g : E → E} {σ : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem measurable_mid [SecondCountableTopology E] (h : ℝ) : Measurable (mid h : Phase E → E) := by unfold mid; fun_prop

theorem measurable_turn (mg : Measurable g) (mσ : Measurable σ) : Measurable fun p : Phase E × E => turn h c g σ p.1 p.2 := by
  have m1 : Measurable fun p : Phase E × E => mid h p.1 := (measurable_mid h).comp measurable_fst
  have m2 : Measurable fun p : Phase E × E => (c * h) • (g (mid h p.1) + σ (mid h p.1) • p.2) :=
    ((mg.comp m1).add ((mσ.comp m1).smul measurable_snd)).const_smul _
  have m3 : Measurable fun p : Phase E × E => p.1.2 := measurable_snd.comp measurable_fst
  have a : ∀ F : E × Dir E → Dir E, Measurable F →
      Measurable fun p : Phase E × E => F ((c * h) • (g (mid h p.1) + σ (mid h p.1) • p.2), p.1.2) := fun F mF =>
        mF.comp (m2.prodMk m3)
  exact a (fun q => KK q.1 q.2) measurable_KK

theorem measurable_next (mg : Measurable g) (mσ : Measurable σ) : Measurable fun p : Phase E × E => next h c g σ p.1 p.2 := by
  have m1 : Measurable fun p : Phase E × E => mid h p.1 := (measurable_mid h).comp measurable_fst
  have m2 := measurable_turn (h := h) (c := c) mg mσ
  exact (m1.add ((measurable_subtype_coe.comp m2).const_smul (h / 2))).prodMk m2

end step

end RTS.TextDirEscape
