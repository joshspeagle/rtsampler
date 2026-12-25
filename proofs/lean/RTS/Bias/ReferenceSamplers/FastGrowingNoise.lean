import RTS.Bias.ReferenceSamplers.StrongNoiseDirection

/-!
# The ray tracer has no stationary law when the noise level grows fast (used for `app:state` and `res:state-noise`)

One refresh-free DKD step with the exact kick, a score `g` that grows at most linearly, and a noise level `σ(y)` at the
midpoint `y`.

* `level_null`: if a function `L` of the state changes by at most `δ` per step, and `G(L)` increases by at least `κ` on average
  wherever `L ≥ R`, then a stationary law gives no mass to `{L ≥ R}`. The proof cuts `G` at a level `M` and uses that the
  annuli around the levels `M, M + 2δ, M + 4δ, …` are disjoint.
* `radial`: if `σ(y)/|y|⁴ → ∞` in every direction, the chain has no stationary law, for every step size and every dimension
  `D ≥ 2`.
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

theorem mid_next (h c : ℝ) (g : E → E) (σ : E → ℝ) (z : Phase E) (ζ : E) :
    mid h (next h c g σ z ζ) = mid h z + h • (turn h c g σ z ζ : E) := by
  simp only [mid, next, add_assoc, ← add_smul, add_halves]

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

/-- The mean of the new direction along `b` when the noise dominates. -/
theorem mean_along (hD : 2 ≤ Module.finrank ℝ E) {v : E → Dir E} (mv : Measurable v) (e₀ : Dir E) {η : ℝ}
    (hη : ∫ ζ, ‖(v ζ : E) - dir e₀ ζ‖ ∂stdGaussian E ≤ η) (b : E) : |∫ ζ, ⟪b, (v ζ : E)⟫ ∂stdGaussian E| ≤ ‖b‖ * η := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have md := dir_meas (E := E) e₀
  have bd : ∀ (f : E → Dir E), Measurable f → Integrable (fun ζ => ⟪b, (f ζ : E)⟫) (stdGaussian E) := fun f mf =>
    Integrable.of_bound (by fun_prop) ‖b‖ (.of_forall fun ζ => by
      have := abs_real_inner_le_norm b (f ζ : E); rwa [norm_dir, mul_one] at this)
  have i1 : Integrable (fun ζ => ‖(v ζ : E) - dir e₀ ζ‖) (stdGaussian E) :=
    Integrable.of_bound (by fun_prop) 2 (.of_forall fun ζ => by
      have := norm_sub_le (v ζ : E) (dir e₀ ζ : E)
      rw [norm_dir, norm_dir] at this; rw [norm_norm]; linarith)
  have e : ∫ ζ, ⟪b, (v ζ : E)⟫ ∂stdGaussian E = ∫ ζ, ⟪b, (v ζ : E) - dir e₀ ζ⟫ ∂stdGaussian E := by
    simp only [inner_sub_right]
    rw [integral_sub (bd v mv) (bd _ md), TextDirFar.noise_mean, sub_zero]
  rw [e]
  calc |∫ ζ, ⟪b, (v ζ : E) - dir e₀ ζ⟫ ∂stdGaussian E| ≤ ∫ ζ, ‖b‖ * ‖(v ζ : E) - dir e₀ ζ‖ ∂stdGaussian E := by
        rw [← norm_eq_abs]
        exact norm_integral_le_of_norm_le (i1.const_mul _) (.of_forall fun ζ => abs_real_inner_le_norm _ _)
    _ = ‖b‖ * ∫ ζ, ‖(v ζ : E) - dir e₀ ζ‖ ∂stdGaussian E := integral_const_mul _ _
    _ ≤ _ := by gcongr

/-- The mean of a monotone `G ≥ (·)² - R²` after a step whose direction is nearly that of the noise. -/
theorem radial_gain (hD : 2 ≤ Module.finrank ℝ E) {v : E → Dir E} (mv : Measurable v) (e₀ : Dir E) {η : ℝ}
    (hη : ∫ ζ, ‖(v ζ : E) - dir e₀ ζ‖ ∂stdGaussian E ≤ η) {y : E} (h0 : 0 < h) (small : ‖y‖ * η ≤ h / 4)
    {G : ℝ → ℝ} (mG : Monotone G)
    (Gp : ∀ t, 0 ≤ G t) {R : ℝ} (Gn : ∀ t, 0 ≤ t → t ^ 2 - R ^ 2 ≤ G t) :
    ‖y‖ ^ 2 - R ^ 2 + h ^ 2 / 2 ≤ ∫ ζ, G ‖y + h • (v ζ : E)‖ ∂stdGaussian E := by
  have Y := (abs_le.mp ((mean_along hD mv e₀ hη y).trans small)).1
  have sq : ∀ ζ, ‖y + h • (v ζ : E)‖ ^ 2 = ‖y‖ ^ 2 + 2 * h * ⟪y, (v ζ : E)⟫ + h ^ 2 := fun ζ => by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, norm_dir, mul_one, norm_of_nonneg h0.le]; ring
  have iY : Integrable (fun ζ => ⟪y, (v ζ : E)⟫) (stdGaussian E) :=
    Integrable.of_bound (by fun_prop) ‖y‖ (.of_forall fun ζ => by
      have := abs_real_inner_le_norm y (v ζ : E); rwa [norm_dir, mul_one] at this)
  have j1 : Integrable (fun ζ => ‖y‖ ^ 2 + 2 * h * ⟪y, (v ζ : E)⟫) (stdGaussian E) := (integrable_const _).add (iY.const_mul _)
  have j2 : Integrable (fun ζ => ‖y‖ ^ 2 + 2 * h * ⟪y, (v ζ : E)⟫ + h ^ 2) (stdGaussian E) := j1.add (integrable_const _)
  have iG : Integrable (fun ζ => G ‖y + h • (v ζ : E)‖) (stdGaussian E) := by
    refine Integrable.of_bound (mG.measurable.comp (by fun_prop)).aestronglyMeasurable (G (‖y‖ + h)) (.of_forall fun ζ => ?_)
    rw [norm_of_nonneg (Gp _)]
    refine mG ((norm_add_le _ _).trans ?_)
    rw [norm_smul, norm_dir, mul_one, norm_of_nonneg h0.le]
  have low : ∫ ζ, (‖y‖ ^ 2 + 2 * h * ⟪y, (v ζ : E)⟫ + h ^ 2 - R ^ 2) ∂stdGaussian E ≤ ∫ ζ, G ‖y + h • (v ζ : E)‖ ∂stdGaussian E
    :=
    integral_mono (j2.sub (integrable_const _)) iG fun ζ => by
      have := Gn _ (norm_nonneg (y + h • (v ζ : E)))
      rw [sq] at this; exact this
  rw [integral_sub j2 (integrable_const _), integral_add j1 (integrable_const _), integral_add (integrable_const _)
    (iY.const_mul _),
    integral_const_mul] at low
  simp only [integral_const, probReal_univ, one_smul] at low
  nlinarith [mul_le_mul_of_nonneg_left Y (by positivity : 0 ≤ 2 * h)]

/-! ### Noise that grows in every direction -/

/-- **No stationary law when the noise level grows faster than `|y|⁴`.** The score grows at most linearly, the step `h > 0` is
arbitrary and the dimension is at least two. -/
theorem radial (hD : 2 ≤ Module.finrank ℝ E) {K : ℝ} (h0 : 0 < h) (c0 : 0 < c) (K0 : 0 ≤ K) (mg : Measurable g)
    (hg : ∀ y, ‖g y‖ ≤ K * (1 + ‖y‖)) (mσ : Measurable σ) (σ0 : ∀ y, σ y ≠ 0)
    (grow : ∀ C : ℝ, ∃ R : ℝ, ∀ y, R ≤ ‖y‖ → C * ‖y‖ ^ 4 ≤ σ y) (μ : Measure (Phase E)) [IsProbabilityMeasure μ] :
    (μ.prod (stdGaussian E)).map (fun p => next h c g σ p.1 p.2) ≠ μ := by
  intro st
  have hE : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e₀⟩ := SphereMoments.dir_nonempty (E := E)
  have mn := measurable_next (h := h) (c := c) mg mσ
  have mt := measurable_turn (h := h) (c := c) mg mσ
  obtain ⟨k, hk⟩ : ∃ k, k = 1 + 24 / h := ⟨_, rfl⟩
  have k1 : 1 ≤ k := by rw [hk]; linarith [show 0 < 24 / h by positivity]
  have k0 : 0 < k := by linarith
  have kh : 12 * h / k ≤ h ^ 2 / 2 := by
    rw [div_le_iff₀ k0, hk]
    have : h ^ 2 / 2 * (1 + 24 / h) = h ^ 2 / 2 + 12 * h := by field_simp; ring
    rw [this]; linarith [sq_nonneg h]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 8 * Module.finrank ℝ E * k ^ 4 / (c * h) + 4 * k ^ 2 := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨R₁, hR₁⟩ := grow (Q * (16 * (1 + K) ^ 4))
  obtain ⟨R, hR⟩ : ∃ R, R = max R₁ 1 := ⟨_, rfl⟩
  have R1 : 1 ≤ R := hR ▸ le_max_right _ _
  have RR : R₁ ≤ R := hR ▸ le_max_left _ _
  let G : ℝ → ℝ := fun t => max (max t 0 ^ 2 - R ^ 2) 0
  have mG : Monotone G := fun a b hab => max_le_max (by gcongr) le_rfl
  have Gn : ∀ t, 0 ≤ t → t ^ 2 - R ^ 2 ≤ G t := fun t t0 => by
    change _ ≤ max (max t 0 ^ 2 - R ^ 2) 0; rw [max_eq_left t0]; exact le_max_left _ _
  have Ge : ∀ t, R ≤ t → G t = t ^ 2 - R ^ 2 := fun t ht => by
    change max (max t 0 ^ 2 - R ^ 2) 0 = _
    rw [max_eq_left (by linarith : 0 ≤ t), max_eq_left (by nlinarith)]
  have Gz : ∀ t < R, G t = 0 := fun t ht => by
    change max (max t 0 ^ 2 - R ^ 2) 0 = 0
    refine max_eq_right ?_
    have : max t 0 ≤ R := max_le ht.le (by linarith)
    nlinarith [le_max_right t 0]
  have null0 : μ {z | R ≤ ‖mid h z‖} = 0 := by
    refine level_null (L := fun z => ‖mid h z‖) (G := G) (δ := h) (κ := h ^ 2 / 2) (A := 4 * h) (M₀ := max R (2 * h)) mn st
      (measurable_mid h).norm h0 (by positivity) (by positivity) (fun z ζ => ?_) mG (fun t => le_max_right _ _)
      Gz (fun z hz => ?_) (fun M hM => ?_)
    · rw [mid_next]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [add_sub_cancel_left, norm_smul, norm_dir, mul_one, norm_of_nonneg h0.le]
    · simp only [mid_next]
      have y1 : 1 ≤ ‖mid h z‖ := R1.trans hz
      obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 + K) * (1 + ‖mid h z‖) := ⟨_, rfl⟩
      have ρy : ‖mid h z‖ ≤ ρ := by rw [hρ]; nlinarith [norm_nonneg (mid h z)]
      have ρ1 : 1 ≤ ρ := y1.trans ρy
      have hs : ‖g (mid h z)‖ ≤ ρ := (hg _).trans (by rw [hρ]; nlinarith [norm_nonneg (mid h z)])
      have hσ : Q * ρ ^ 4 ≤ σ (mid h z) := by
        refine le_trans ?_ (hR₁ _ (RR.trans hz))
        have : ρ ≤ (1 + K) * (2 * ‖mid h z‖) := by rw [hρ]; gcongr; linarith
        calc Q * ρ ^ 4 ≤ Q * ((1 + K) * (2 * ‖mid h z‖)) ^ 4 := by gcongr
          _ = _ := by ring
      have F := TextDirFar.far hD (by positivity : 0 < c * h) k1 ρ1 hs (hQ ▸ hσ) z.2 e₀
      have small : ‖mid h z‖ * (6 / (k * ρ)) ≤ h / 4 := by
        have e1 : ‖mid h z‖ * (6 / (k * ρ)) ≤ 6 / k := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) k0]; nlinarith [mul_le_mul_of_nonneg_left ρy k0.le]
        have e2 : 12 * h / k = 2 * h * (6 / k) := by ring
        rw [e2] at kh
        refine e1.trans (le_of_mul_le_mul_left (a := 2 * h) (by linarith [show 2 * h * (h / 4) = h ^ 2 / 2 by ring])
          (by positivity))
      rw [Ge _ hz]
      exact radial_gain hD (mt.comp measurable_prodMk_left) e₀ F h0 small mG (fun t => le_max_right _ _) Gn
    · have M1 : R ≤ M := (le_max_left _ _).trans hM
      have M2 : 2 * h ≤ M := (le_max_right _ _).trans hM
      rw [Ge _ M1]
      nlinarith [Gn (M - 2 * h) (by linarith), sq_nonneg h]
  -- the set of midpoints with `|y|² ≥ R² - n h²` is null for every `n`
  have null : ∀ n : ℕ, μ {z | R ^ 2 - n * h ^ 2 ≤ ‖mid h z‖ ^ 2} = 0 := fun n => by
    induction n with
    | zero =>
      refine measure_mono_null (fun z hz => ?_) null0
      simp only [CharP.cast_eq_zero, zero_mul, sub_zero, mem_setOf_eq] at hz ⊢
      exact (abs_le_of_sq_le_sq' hz (norm_nonneg _)).2
    | succ n ih =>
      refine null_back mn st (measurableSet_le measurable_const ((measurable_mid h).norm.pow_const 2)) (fun z hz => ?_) ih
      obtain ⟨e, he, hye⟩ : ∃ e : E, ‖e‖ = 1 ∧ mid h z = ‖mid h z‖ • e := by
        by_cases h1 : mid h z = 0
        · exact ⟨e₀, norm_dir e₀, by rw [h1]; simp⟩
        · exact ⟨‖mid h z‖⁻¹ • mid h z, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h1)],
            by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h1), one_smul]⟩
      refine (TextDirFar.reach hD (by positivity : 0 < c * h) (σ0 (mid h z)) (g (mid h z)) z.2 he).trans_le
        (measure_mono fun ζ hζ => ?_)
      simp only [mem_setOf_eq] at hz hζ ⊢
      rw [mid_next, norm_add_sq_real, inner_smul_right, norm_smul, norm_dir, mul_one, norm_of_nonneg h0.le]
      have : 0 ≤ ⟪mid h z, (turn h c g σ z ζ : E)⟫ := by
        rw [hye, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
        exact mul_nonneg (norm_nonneg _) (by change 1 / 2 < ⟪(turn h c g σ z ζ : E), e⟫ at hζ; linarith)
      push_cast at hz
      nlinarith [mul_nonneg h0.le this]
  obtain ⟨n, hn⟩ := exists_nat_ge (R ^ 2 / h ^ 2)
  rw [div_le_iff₀ (by positivity)] at hn
  have : μ univ = 0 := measure_mono_null (fun z _ => by
    change R ^ 2 - n * h ^ 2 ≤ ‖mid h z‖ ^ 2
    linarith [sq_nonneg ‖mid h z‖]) (null n)
  rw [measure_univ] at this
  exact one_ne_zero this

end step

end RTS.TextDirEscape
