import RTS.Langevin.CoordinateTimes.GeneralStart

/-!
# The chain from a general start stays near the fixed point (paper: `thm:chain-times`)

`far`: from any start with `E exp(2|X|) ≤ A`, the pair `(|X_i|², X_i·u_i)` is within `η` of the fixed point `(R, 0)` of the limit
map up to a small probability, at every time `i ≥ J`, uniformly in the dimension.
`lagG`: if this holds at the times `0, …, k` then `(X_0·X_k, X_0·u_k)` is close in the mean to `M^k (R, 0)`.
`lagS`: the combination, for the pair of times `i, i + k` with `i ≥ J`.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix Filter Topology
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.IatFar

open Sampler NoisyStep StepNoise StepMoments StepDrift Existence TextNoiseSym CoordPath CoordExist LimitLinear
  CoordStep CoordMoment
  CoordNoisy IatPath IatNear IatSpan IatDecay IatLag IatCorr IatStart

variable {h σ T R : ℝ}

theorem meas_far (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (R η : ℝ) : MeasurableSet {s : E × Dir E | η ≤ dist (obs s) (R, 0)} :=
  measurableSet_le measurable_const (measurable_obs.dist measurable_const)

theorem far_mono {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {η η' : ℝ} (hη : η ≤ η') :
    {s : E × Dir E | η' ≤ dist (obs s) (R, 0)} ⊆ {s | η ≤ dist (obs s) (R, 0)} := fun _ hs => hη.trans hs

/-- **At all later times the chain is close to the fixed point**, up to a small probability. -/
theorem far (H : Setup h σ T R) {η A ε : ℝ} (hη : 0 < η) (hA : 0 < A) (hε : 0 < ε) : ∃ J : ℕ, ∃ D₀ δ : ℝ, 0 < δ ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ),
    Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ →
      ∫⁻ s, ENNReal.ofReal (exp (2 * ‖s.1‖)) ∂μ ≤ ENNReal.ofReal A → ∀ i, J ≤ i →
        (law (Φ h σ d κ ν) (NL E))^[i] μ {s | η ≤ dist (obs s) (R, 0)} ≤ ENNReal.ofReal ε := by
  obtain ⟨b, D1, b0, dr⟩ := drift_all H.h0 H.hσ H.hT two_pos
  obtain ⟨M, hM⟩ : ∃ M, M = |log (2 * (b * A) / ε)| / 2 := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have eM : b * A * exp (-(2 * M)) ≤ ε / 2 := by
    have x0 : 0 < 2 * (b * A) / ε := by positivity
    have a : exp (-(2 * M)) ≤ ε / (2 * (b * A)) := by
      calc exp (-(2 * M)) ≤ exp (-log (2 * (b * A) / ε)) := by
            refine exp_le_exp.mpr (neg_le_neg ?_)
            rw [hM]; linarith [le_abs_self (log (2 * (b * A) / ε))]
        _ = _ := by rw [exp_neg, exp_log x0, inv_div]
    calc b * A * exp (-(2 * M)) ≤ b * A * (ε / (2 * (b * A))) := mul_le_mul_of_nonneg_left a (by positivity)
      _ = _ := by field_simp
  obtain ⟨J, HJ⟩ := tail H.h0 H.hσ H.hT H.hR H.fix H.half hη M0
  obtain ⟨A1, A10, T1⟩ := HJ J
  obtain ⟨D2, δ, D20, δ0, S2⟩ := small A10 (show 0 < ε / 2 by positivity)
  refine ⟨J, max D1 D2, δ, δ0, fun E _ _ _ _ _ d κ ν P hd hν μ pμ hμ i hi => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  haveI := prob_law' (h := h) (σ := σ) (d := d) (κ := κ) (ν := ν) (μ := μ) j
  obtain ⟨μ', hμ'⟩ : ∃ μ', μ' = (law (Φ h σ d κ ν) (NL E))^[j] μ := ⟨_, rfl⟩
  haveI : IsProbabilityMeasure μ' := by rw [hμ']; infer_instance
  have mex : Measurable fun s : E × Dir E => ENNReal.ofReal (exp (2 * ‖s.1‖)) :=
    (measurable_exp.comp ((measurable_norm.comp measurable_fst).const_mul 2)).ennreal_ofReal
  have ex : ∫⁻ s, ENNReal.ofReal (exp (2 * ‖s.1‖)) ∂μ' ≤ ENNReal.ofReal (b * A) := by
    rw [hμ', lint_iter' mex j]
    refine (lintegral_mono fun s => (dr E d κ ν P hd.1 s j).trans_eq (ENNReal.ofReal_mul b0.le)).trans ?_
    rw [lintegral_const_mul _ mex, ENNReal.ofReal_mul b0.le]
    exact mul_le_mul_right hμ _
  have mb := meas_far E R η
  let big : Set (E × Dir E) := {s | M ≤ ‖s.1‖}
  have mg : MeasurableSet big := measurableSet_le measurable_const (measurable_norm.comp measurable_fst)
  have pg : μ' big ≤ ENNReal.ofReal (ε / 2) := by
    have pt : ∀ s : E × Dir E, big.indicator (1 : E × Dir E → ℝ≥0∞) s ≤
        ENNReal.ofReal (exp (-(2 * M))) * ENNReal.ofReal (exp (2 * ‖s.1‖)) := fun s => by
      by_cases hs : s ∈ big
      · rw [Set.indicator_of_mem hs, Pi.one_apply, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (one_le_exp ?_)
        have : M ≤ ‖s.1‖ := hs
        linarith
      · rw [Set.indicator_of_notMem hs]; exact bot_le
    rw [← lintegral_indicator_one mg]
    refine (lintegral_mono pt).trans ?_
    rw [lintegral_const_mul _ mex]
    refine (mul_le_mul_right ex _).trans ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have e : (law (Φ h σ d κ ν) (NL E))^[J + j] μ = (law (Φ h σ d κ ν) (NL E))^[J] μ' := by
    rw [hμ', Function.iterate_add_apply]
  have mi : Measurable ({s : E × Dir E | η ≤ dist (obs s) (R, 0)}.indicator (1 : E × Dir E → ℝ≥0∞)) :=
    measurable_one.indicator mb
  rw [e, ← lintegral_indicator_one mb, lint_iter' mi J]
  have pt : ∀ s : E × Dir E, ∫⁻ ω, {s : E × Dir E | η ≤ dist (obs s) (R, 0)}.indicator 1 (run (Φ h σ d κ ν) s ω J) ∂seqL (NL E) ≤
      ENNReal.ofReal (ε / 2) + big.indicator 1 s := fun s => by
    have ms : MeasurableSet {ω : ℕ → E × E | η ≤ dist (obs (run (Φ h σ d κ ν) s ω J)) (R, 0)} :=
      (measurable_from measurable_Φ s J) mb
    have e1 : ∫⁻ ω, {s : E × Dir E | η ≤ dist (obs s) (R, 0)}.indicator 1 (run (Φ h σ d κ ν) s ω J) ∂seqL (NL E) =
        seqL (NL E) {ω | η ≤ dist (obs (run (Φ h σ d κ ν) s ω J)) (R, 0)} := by
      rw [← lintegral_indicator_one ms]
      rfl
    rw [e1]
    by_cases hs : s ∈ big
    · rw [Set.indicator_of_mem hs]
      exact prob_le_one.trans le_add_self
    · rw [Set.indicator_of_notMem hs, add_zero]
      have hs' : ‖s.1‖ ≤ M := (not_le.mp hs).le
      exact (T1 E d κ ν P s hs' J le_rfl le_rfl).trans (ENNReal.ofReal_le_ofReal (S2 d _ hd.2 hν))
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_indicator_one mg]
  refine (add_le_add_right pg _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- An elementary bound: `Y ≤ t Y² + 1/(4t)`. -/
theorem young {t Y : ℝ} (ht : 0 < t) : Y ≤ t * Y ^ 2 + 1 / (4 * t) := by
  have q : 0 ≤ (2 * t * Y - 1) ^ 2 / (4 * t) := by positivity
  have : (2 * t * Y - 1) ^ 2 / (4 * t) = t * Y ^ 2 - Y + 1 / (4 * t) := by field_simp; ring
  linarith

set_option maxHeartbeats 2000000 in
/-- **Covariances at a fixed lag**, for a start that is close to the fixed point together with its next `k` states. -/
theorem lagG (H : Setup h σ T R) {B : ℝ} (B0 : 0 < B) (k : ℕ) : ∀ ε : ℝ, 0 < ε → ∃ η t D₀ δ : ℝ, 0 < η ∧ 0 < t ∧ 0 < δ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ →
      ∫⁻ s, ENNReal.ofReal (exp ‖s.1‖) ∂μ ≤ ENNReal.ofReal B →
      (∀ j ≤ k, (law (Φ h σ d κ ν) (NL E))^[j] μ {s | η ≤ dist (obs s) (R, 0)} ≤ ENNReal.ofReal t) →
      ∫⁻ p, ENNReal.ofReal ‖d⁻¹ • co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 k) - (M h σ T R ^ k) *ᵥ ![R, 0]‖ ∂μ.prod (seqL (NL E)) ≤
        ENNReal.ofReal ε := by
  have h0 := H.h0
  have R0 := H.hR
  induction k with
  | zero =>
    intro ε hε
    -- `dist (obs s) (R, 0) ≤ Y` with `Y² ≤ c exp ‖X‖`
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 + R) ^ 2 * (24 * exp 1) := ⟨_, rfl⟩
    have c0 : 0 < c := by rw [hc]; positivity
    obtain ⟨a, ha⟩ : ∃ a, a = ε / (4 * (c * B)) := ⟨_, rfl⟩
    have a0 : 0 < a := by rw [ha]; positivity
    refine ⟨ε / 4, a * ε, 0, 1, by positivity, by positivity, one_pos, fun E _ _ _ _ _ d κ ν P _ _ μ pμ ex cl => ?_⟩
    have d0 : 0 < d := by linarith [P.d4]
    have e : ∀ p : (E × Dir E) × (ℕ → E × E), ‖d⁻¹ • co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 0) - (M h σ T R ^ 0) *ᵥ ![R, 0]‖ =
        dist (obs p.1) (R, 0) := fun p => by
      have v : d⁻¹ • co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 0) - (M h σ T R ^ 0) *ᵥ ![R, 0] =
          ![(obs p.1).1 - R, (obs p.1).2 - 0] := by
        rw [pow_zero, one_mulVec]
        funext i
        fin_cases i
        · change d⁻¹ * (d * ⟪p.1.1, p.1.1⟫) - R = ‖p.1.1‖ ^ 2 - R
          rw [real_inner_self_eq_norm_sq, inv_mul_cancel_left₀ d0.ne']
        · change d⁻¹ * (d * ⟪p.1.1, (p.1.2 : E)⟫) - 0 = ⟪p.1.1, (p.1.2 : E)⟫ - 0
          rw [inv_mul_cancel_left₀ d0.ne']
      rw [v, two_norm, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [e]
    have mf : Measurable fun s : E × Dir E => ENNReal.ofReal (dist (obs s) (R, 0)) :=
      (measurable_obs.dist measurable_const).ennreal_ofReal
    have t := lintegral_map (μ := μ.prod (seqL (NL E))) mf measurable_fst
    rw [Measure.map_fst_prod, measure_univ, one_smul] at t
    rw [← t]
    have mb := meas_far E R (ε / 4)
    have mex : Measurable fun s : E × Dir E => ENNReal.ofReal (exp ‖s.1‖) :=
      (measurable_exp.comp (measurable_norm.comp measurable_fst)).ennreal_ofReal
    have mi : Measurable ({s : E × Dir E | ε / 4 ≤ dist (obs s) (R, 0)}.indicator (1 : E × Dir E → ℝ≥0∞)) :=
      measurable_one.indicator mb
    have pt : ∀ s : E × Dir E, ENNReal.ofReal (dist (obs s) (R, 0)) ≤ ENNReal.ofReal (ε / 4) +
        (ENNReal.ofReal (a * c) * ENNReal.ofReal (exp ‖s.1‖) +
          ENNReal.ofReal (1 / (4 * a)) * {s : E × Dir E | ε / 4 ≤ dist (obs s) (R, 0)}.indicator 1 s) := fun s => by
      by_cases hs : s ∈ {s : E × Dir E | ε / 4 ≤ dist (obs s) (R, 0)}
      · refine le_add_left ?_
        rw [Set.indicator_of_mem hs, Pi.one_apply, mul_one, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have n0 := norm_nonneg s.1
        obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 + R) * (1 + ‖s.1‖) ^ 2 := ⟨_, rfl⟩
        have dY : dist (obs s) (R, 0) ≤ Y := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
          have o1 : (obs s).1 = ‖s.1‖ ^ 2 := rfl
          have o2 : |(obs s).2| ≤ ‖s.1‖ := by
            have := abs_real_inner_le_norm s.1 (s.2 : E)
            rwa [show ‖(s.2 : E)‖ = 1 from norm_eq_of_mem_sphere s.2, mul_one] at this
          rw [o1, hY]
          refine max_le (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (o2.trans (by nlinarith))
        have Y2 : Y ^ 2 ≤ c * exp ‖s.1‖ := by
          have f := four_le_exp n0
          calc Y ^ 2 = (1 + R) ^ 2 * (1 + ‖s.1‖) ^ 4 := by rw [hY]; ring
            _ ≤ (1 + R) ^ 2 * (24 * exp 1 * exp ‖s.1‖) := mul_le_mul_of_nonneg_left f (by positivity)
            _ = _ := by rw [hc]; ring
        calc dist (obs s) (R, 0) ≤ a * Y ^ 2 + 1 / (4 * a) := dY.trans (young a0)
          _ ≤ a * (c * exp ‖s.1‖) + 1 / (4 * a) := by gcongr
          _ = _ := by ring
      · rw [Set.indicator_of_notMem hs, mul_zero, add_zero]
        exact le_add_right (ENNReal.ofReal_le_ofReal (not_le.mp hs).le)
    refine (lintegral_mono pt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_add_left (mex.const_mul _),
      lintegral_const_mul _ mex, lintegral_const_mul _ mi, lintegral_indicator_one mb]
    refine (add_le_add_right (add_le_add (mul_le_mul_right ex _) (mul_le_mul_right (cl 0 le_rfl) _)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a1 : a * c * B = ε / 4 := by rw [ha]; field_simp
    have a2 : 1 / (4 * a) * (a * ε) = ε / 4 := by field_simp
    rw [a1, a2]; linarith
  | succ k ih =>
    intro ε hε
    obtain ⟨mm, hmm⟩ : ∃ mm, mm = CoordStable.rate (M h σ T R) 1 := ⟨_, rfl⟩
    have mm0 : 0 ≤ mm := by rw [hmm]; exact CoordStable.rate_nonneg _ _
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 + k * h) ^ 4 * (24 * exp 1) := ⟨_, rfl⟩
    have cc : 0 < c := by rw [hc]; positivity
    obtain ⟨K, η, D3, K0, η0, H3⟩ := near_lin H.h0 H.hσ H.hT H.hR (show 0 < ε / (8 * (c * B)) by positivity)
    obtain ⟨t, ht⟩ : ∃ t, t = ε / (8 * ((K + 1) * (c * B))) := ⟨_, rfl⟩
    have t0 : 0 < t := by rw [ht]; positivity
    obtain ⟨t', ht'⟩ : ∃ t', t' = ε * (4 * t) / (8 * (K + 1)) := ⟨_, rfl⟩
    have t'0 : 0 < t' := by rw [ht']; positivity
    obtain ⟨D4, δ4, D40, δ40, S4⟩ := small (B := K * (c * B)) (c := ε / 8) (by positivity) (by positivity)
    obtain ⟨η5, t5, D5, δ5, η50, t50, δ50, H5⟩ := ih (ε / (2 * (mm + 1))) (by positivity)
    refine ⟨min η η5, min t' t5, max D3 (max D4 D5), min η (min δ4 δ5), lt_min η0 η50, lt_min t'0 t50,
      lt_min η0 (lt_min δ40 δ50),
      fun E _ _ _ _ _ d κ ν P hd hν μ pμ ex cl => ?_⟩
    simp only [max_le_iff] at hd
    simp only [le_min_iff] at hν
    obtain ⟨hd3, hd4, hd5⟩ := hd
    obtain ⟨hν3, hν4, hν5⟩ := hν
    have d0 : 0 < d := by linarith [P.d4]
    have IH := H5 E d κ ν P hd5 hν5 μ pμ ex fun j hj =>
      ((measure_mono (far_mono (min_le_right _ _))).trans (cl j (by omega))).trans
        (ENNReal.ofReal_le_ofReal (min_le_right _ _))
    have cl1 := ((measure_mono (far_mono (min_le_left η η5))).trans (cl k (by omega))).trans
        (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    have s4 := S4 d _ hd4 hν4
    have mr : ∀ j, Measurable fun p : (E × Dir E) × (ℕ → E × E) => run (Φ h σ d κ ν) p.1 p.2 j := measurable_run measurable_Φ
    let bad : Set (E × Dir E) := {s | η ≤ dist (obs s) (R, 0)}
    have mb : MeasurableSet bad := meas_far E R η
    let G : (E × Dir E) × (ℕ → E × E) → ℝ≥0∞ := fun p => ENNReal.ofReal (‖co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 (k + 1)) -
      M h σ T R *ᵥ co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 k)‖ / d)
    have mco : ∀ j, Measurable fun p : (E × Dir E) × (ℕ → E × E) => co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 j) := fun j => by
      have a : Continuous fun q : E × (E × Dir E) => co d q.1 q.2 := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · change Continuous fun q : E × (E × Dir E) => d * ⟪q.1, q.2.1⟫
          fun_prop
        · change Continuous fun q : E × (E × Dir E) => d * ⟪q.1, (q.2.2 : E)⟫
          fun_prop
      exact a.measurable.comp ((measurable_fst.comp measurable_fst).prodMk (mr j))
    have cM : Continuous fun z : Fin 2 → ℝ => M h σ T R *ᵥ z := Continuous.matrix_mulVec continuous_const continuous_id
    have mG : Measurable G := (((mco (k + 1)).sub (cM.measurable.comp (mco k))).norm.div_const d).ennreal_ofReal
    have pt : ∀ p : (E × Dir E) × (ℕ → E × E),
        ENNReal.ofReal ‖d⁻¹ • co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 (k + 1)) - (M h σ T R ^ (k + 1)) *ᵥ ![R, 0]‖ ≤
        G p + ENNReal.ofReal mm *
          ENNReal.ofReal ‖d⁻¹ • co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 k) - (M h σ T R ^ k) *ᵥ ![R, 0]‖ := fun p => by
      rw [← ENNReal.ofReal_mul mm0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨a, ha⟩ : ∃ a, a = co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 (k + 1)) := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 k) := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v, v = (M h σ T R ^ k) *ᵥ ![R, 0] := ⟨_, rfl⟩
      have e : d⁻¹ • a - (M h σ T R ^ (k + 1)) *ᵥ ![R, 0] = d⁻¹ • (a - M h σ T R *ᵥ b) + M h σ T R *ᵥ (d⁻¹ • b - v) := by
        rw [hv, pow_succ', ← mulVec_mulVec, mulVec_sub, mulVec_smul, smul_sub]; abel
      rw [← ha, ← hb, ← hv, e]
      refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) (by rw [hmm]; exact mulVec_le' _ _))
      rw [norm_smul, norm_inv, Real.norm_of_nonneg d0.le, inv_mul_eq_div]
    -- the first part
    have first : ∫⁻ p, G p ∂μ.prod (seqL (NL E)) ≤ ENNReal.ofReal (ε / 2) := by
      let bd : (E × Dir E) × (ℕ → E × E) → ℝ≥0∞ := fun p =>
        ENNReal.ofReal ((ε / (8 * (c * B)) + K / d + K * t) * c) * ENNReal.ofReal (exp ‖p.1.1‖) +
          ENNReal.ofReal (K / (4 * t)) * bad.indicator 1 (run (Φ h σ d κ ν) p.1 p.2 k)
      have mex : Measurable fun s : E × Dir E => ENNReal.ofReal (exp ‖s.1‖) :=
        (measurable_exp.comp (measurable_norm.comp measurable_fst)).ennreal_ofReal
      have m2 : Measurable fun p : (E × Dir E) × (ℕ → E × E) => ENNReal.ofReal (exp ‖p.1.1‖) := mex.comp measurable_fst
      have m3 : Measurable fun p : (E × Dir E) × (ℕ → E × E) =>
          bad.indicator (1 : E × Dir E → ℝ≥0∞) (run (Φ h σ d κ ν) p.1 p.2 k) := (measurable_one.indicator mb).comp (mr k)
      have mbd : Measurable bd := (m2.const_mul _).add (m3.const_mul _)
      have inner : ∀ s : E × Dir E, ∫⁻ ω, G (s, ω) ∂seqL (NL E) ≤ ∫⁻ ω, bd (s, ω) ∂seqL (NL E) := fun s => by
        let G' : (E × Dir E) × (E × E) → ℝ≥0∞ := fun q =>
          ENNReal.ofReal (‖co d s.1 (Φ h σ d κ ν q) - M h σ T R *ᵥ co d s.1 q.1‖ / d)
        have mG' : Measurable G' := ((((measurable_co (d := d) (e := s.1)).comp measurable_Φ).sub
          (cM.measurable.comp ((measurable_co (d := d) (e := s.1)).comp measurable_fst))).norm.div_const d).ennreal_ofReal
        have e := lint_noise (F := Φ h σ d κ ν) (N := NL E) measurable_Φ s k mG'
        have e2 : ∀ ω, G (s, ω) = G' (run (Φ h σ d κ ν) s ω k, ω k) := fun ω => rfl
        simp only [e2]
        rw [e]
        refine lintegral_mono fun ω => ?_
        obtain ⟨s', hs'⟩ : ∃ s', s' = run (Φ h σ d κ ν) s ω k := ⟨_, rfl⟩
        have r1 : ‖s'.1‖ ≤ ‖s.1‖ + k * h := by rw [hs']; exact run_radius h0 s ω k
        have NLs := H3 E d κ ν P hd3 hν3 s.1 s'
        change ∫⁻ w, G' (run (Φ h σ d κ ν) s ω k, w) ∂NL E ≤ ENNReal.ofReal ((ε / (8 * (c * B)) + K / d + K * t) * c) *
          ENNReal.ofReal (exp ‖s.1‖) + ENNReal.ofReal (K / (4 * t)) * bad.indicator 1 (run (Φ h σ d κ ν) s ω k)
        rw [← hs']
        refine NLs.trans ?_
        obtain ⟨a, ha⟩ : ∃ a, a = ε / (8 * (c * B)) + K / d := ⟨_, rfl⟩
        have a0 : 0 ≤ a := by rw [ha]; positivity
        rw [← ha]
        have n0 := norm_nonneg s.1
        have n1 := norm_nonneg s'.1
        have kh : 0 ≤ (k : ℝ) * h := by positivity
        obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 + ‖s.1‖ + k * h) ^ 2 := ⟨_, rfl⟩
        have Y1 : 1 ≤ Y := by rw [hY]; nlinarith
        have yY : ‖s.1‖ * (1 + ‖s'.1‖) ≤ Y := by
          rw [hY, sq]
          exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        have Y2 : Y ^ 2 ≤ c * exp ‖s.1‖ := by
          have f := four_le_exp n0
          have q : 1 + ‖s.1‖ + k * h ≤ (1 + k * h) * (1 + ‖s.1‖) := by nlinarith
          calc Y ^ 2 = (1 + ‖s.1‖ + k * h) ^ 4 := by rw [hY]; ring
            _ ≤ ((1 + k * h) * (1 + ‖s.1‖)) ^ 4 := pow_le_pow_left₀ (by positivity) q 4
            _ = (1 + k * h) ^ 4 * (1 + ‖s.1‖) ^ 4 := by ring
            _ ≤ (1 + k * h) ^ 4 * (24 * exp 1 * exp ‖s.1‖) := mul_le_mul_of_nonneg_left f (by positivity)
            _ = _ := by rw [hc]; ring
        have Y3 : Y ≤ Y ^ 2 := by nlinarith
        have Y4 : Y ≤ t * Y ^ 2 + 1 / (4 * t) := young t0
        by_cases B' : s' ∈ bad
        · rw [Set.indicator_of_mem B', Pi.one_apply, mul_one, mul_one, ← ENNReal.ofReal_add a0 K0,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ‖s.1‖ * (1 + ‖s'.1‖) * (a + K) ≤ Y * (a + K) := mul_le_mul_of_nonneg_right yY (by positivity)
            _ = a * Y + K * Y := by ring
            _ ≤ a * Y ^ 2 + K * (t * Y ^ 2 + 1 / (4 * t)) :=
              add_le_add (mul_le_mul_of_nonneg_left Y3 a0) (mul_le_mul_of_nonneg_left Y4 K0)
            _ = (a + K * t) * Y ^ 2 + K / (4 * t) := by ring
            _ ≤ (a + K * t) * (c * exp ‖s.1‖) + K / (4 * t) := by gcongr
            _ = _ := by ring
        · rw [Set.indicator_of_notMem B', mul_zero, mul_zero, add_zero, add_zero, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have Kt : 0 ≤ K * t := by positivity
          calc ‖s.1‖ * (1 + ‖s'.1‖) * a ≤ Y * a := mul_le_mul_of_nonneg_right yY a0
            _ ≤ Y ^ 2 * (a + K * t) := mul_le_mul Y3 (by linarith) a0 (by positivity)
            _ ≤ (c * exp ‖s.1‖) * (a + K * t) := mul_le_mul_of_nonneg_right Y2 (by positivity)
            _ = _ := by ring
      have q1 : ∫⁻ p : (E × Dir E) × (ℕ → E × E), ENNReal.ofReal (exp ‖p.1.1‖) ∂μ.prod (seqL (NL E)) ≤ ENNReal.ofReal B := by
        have t := lintegral_map (μ := μ.prod (seqL (NL E))) mex measurable_fst
        rw [Measure.map_fst_prod, measure_univ, one_smul] at t
        rw [← t]
        exact ex
      have q2 : ∫⁻ p : (E × Dir E) × (ℕ → E × E), bad.indicator 1 (run (Φ h σ d κ ν) p.1 p.2 k) ∂μ.prod (seqL (NL E)) ≤
          ENNReal.ofReal t' := by
        have t := lintegral_map (μ := μ.prod (seqL (NL E))) 
          (measurable_one.indicator mb : Measurable (bad.indicator (1 : E × Dir E → ℝ≥0∞)))
          (mr k)
        rw [law_state, lintegral_indicator_one mb] at t
        rw [← t]
        exact cl1
      calc ∫⁻ p, G p ∂μ.prod (seqL (NL E)) = ∫⁻ s, ∫⁻ ω, G (s, ω) ∂seqL (NL E) ∂μ := lintegral_prod _ mG.aemeasurable
        _ ≤ ∫⁻ s, ∫⁻ ω, bd (s, ω) ∂seqL (NL E) ∂μ := lintegral_mono inner
        _ = ∫⁻ p, bd p ∂μ.prod (seqL (NL E)) := (lintegral_prod _ mbd.aemeasurable).symm
        _ ≤ ENNReal.ofReal ((ε / (8 * (c * B)) + K / d + K * t) * c) * ENNReal.ofReal B +
            ENNReal.ofReal (K / (4 * t)) * ENNReal.ofReal t' := by
          change ∫⁻ p, (ENNReal.ofReal ((ε / (8 * (c * B)) + K / d + K * t) * c) * ENNReal.ofReal (exp ‖p.1.1‖) +
            ENNReal.ofReal (K / (4 * t)) * bad.indicator 1 (run (Φ h σ d κ ν) p.1 p.2 k)) ∂μ.prod (seqL (NL E)) ≤ _
          rw [lintegral_add_left (m2.const_mul _), lintegral_const_mul _ m2, lintegral_const_mul _ m3]
          exact add_le_add (mul_le_mul_right q1 _) (mul_le_mul_right q2 _)
        _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have a1 : ε / (8 * (c * B)) * c * B = ε / 8 := by field_simp
          have a2 : K * t * c * B ≤ ε / 8 := by
            calc K * t * c * B ≤ (K + 1) * t * c * B := by gcongr; linarith
              _ = ε / 8 := by rw [ht]; field_simp
          have a3 : K / d * c * B ≤ ε / 8 := by
            refine le_trans ?_ s4
            calc K / d * c * B = K * (c * B) * (1 / d) := by ring
              _ ≤ _ := by gcongr; linarith [abs_nonneg (ν ^ 2 * d ^ 2 - T)]
          have a4 : K / (4 * t) * t' ≤ ε / 8 := by
            calc K / (4 * t) * t' ≤ (K + 1) / (4 * t) * t' := by gcongr; linarith
              _ = ε / 8 := by rw [ht']; field_simp
          calc _ = ε / (8 * (c * B)) * c * B + K / d * c * B + K * t * c * B + K / (4 * t) * t' := by ring
            _ ≤ ε / 2 := by linarith
    have m4 : Measurable fun p : (E × Dir E) × (ℕ → E × E) =>
        ENNReal.ofReal ‖d⁻¹ • co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 k) - (M h σ T R ^ k) *ᵥ ![R, 0]‖ :=
      (((mco k).const_smul d⁻¹).sub measurable_const).norm.ennreal_ofReal
    refine (lintegral_mono pt).trans ?_
    rw [lintegral_add_left mG, lintegral_const_mul _ m4]
    refine (add_le_add first (mul_le_mul_right IH _)).trans ?_
    rw [← ENNReal.ofReal_mul mm0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : mm * (ε / (2 * (mm + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

end RTS.IatFar
