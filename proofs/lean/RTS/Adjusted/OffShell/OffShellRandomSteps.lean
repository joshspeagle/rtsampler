import RTS.Adjusted.OffShell.OffShellSign

/-!
# Independent choices of the steps, off the shell (paper: `prop:off-shell`(iii))

Every step draws its composition `l j` with probability `P {j}`, independently. `bbar` is the mean of the constants `β₂`.

* `prob`: `w2/h²` is close to `β̄ (r² - m(θ))` with probability close to one if `h = θ/K` is small.
* `reject`, `accept`: the acceptance rate, averaged over the choices, is at most `ε` for small steps in high dimension if
  `β̄ (r² - m(θ)) > 0`, and at least `1 - ε` if it is negative.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShelRand

open Sampler FlowSteps MixtLimit ShelLim ShelFlow ShelSign

variable {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] (P : Measure J) [IsProbabilityMeasure P]
  (l : J → List Sub)

/-- The mean of the constants `β₂`. -/
noncomputable def bbar : ℝ := ∑ j, P.real {j} * ShadowWord.beta (l j)

/-- `m` is Lipschitz on bounded times. -/
theorem lip_m (r θ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ s h, 0 ≤ s → 0 ≤ h → s + h ≤ θ → |ShelFlow.mt r s - ShelFlow.mt r (s + h)| ≤ C * h := by
  have c : Continuous fun t => 2 * qq r t * ShelFlow.mt r t :=
    (continuous_const.mul (continuous_iff_continuousAt.mpr fun t => (dq r t).continuousAt)).mul
      (continuous_iff_continuousAt.mpr fun t => (dm r t).continuousAt)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := θ)).exists_bound_of_continuousOn c.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s h s0 h0 hs => ?_⟩
  have b : ∀ t ∈ Icc s (s + h), ‖2 * qq r t * ShelFlow.mt r t‖ ≤ max C 0 := fun t ht =>
    (hC t ⟨s0.trans ht.1, ht.2.trans hs⟩).trans (le_max_left _ _)
  have := (convex_Icc s (s + h)).norm_image_sub_le_of_norm_hasDerivWithin_le (fun t _ => (dm r t).hasDerivWithinAt) b
    (right_mem_Icc.mpr (by linarith)) (left_mem_Icc.mpr (by linarith))
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, show s - (s + h) = -h by ring, abs_neg, abs_of_nonneg h0] at this

/-- The law of large numbers for the sum in `ShelSign.list`. -/
theorem sum_dev (r : ℝ) {θ : ℝ} (θ0 : 0 < θ) {ε : ℝ} (ε0 : 0 < ε) : ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
    (Measure.pi fun _ : Fin K => P) {ω | ε ≤ |∑ k : Fin K, ShadowWord.beta (l (ω k)) *
      (ShelFlow.mt r (k * (θ / K)) - ShelFlow.mt r ((k + 1) * (θ / K))) - bbar P l * (r ^ 2 - ShelFlow.mt r θ)|} ≤
        ENNReal.ofReal ε := by
  obtain ⟨C, C0, hC⟩ := lip_m r θ
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ j, |ShadowWord.beta (l j)| := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; exact Finset.sum_nonneg fun j _ => abs_nonneg _
  have Bj : ∀ j, |ShadowWord.beta (l j)| ≤ B := fun j => by
    rw [hB]; exact Finset.single_le_sum (f := fun j => |ShadowWord.beta (l j)|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((B * C * θ) ^ 2 / ε ^ 3))
  refine ⟨max K₀ 1, fun K hK => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast (le_max_right _ _).trans hK
  have hK1 := hK₀ K ((le_max_left _ _).trans hK)
  let X : Fin K → J → ℝ := fun k j => ShadowWord.beta (l j) *
    (ShelFlow.mt r (k * (θ / K)) - ShelFlow.mt r ((k + 1) * (θ / K)))
  have Xb : ∀ k j, |X k j| ≤ B * (C * (θ / K)) := fun k j => by
    have k1 : ((k : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast k.2
    have t0 : 0 < θ / K := by positivity
    have := hC (k * (θ / K)) (θ / K) (by positivity) t0.le (by
      calc (k : ℝ) * (θ / K) + θ / K = (k + 1) * (θ / K) := by ring
        _ ≤ K * (θ / K) := mul_le_mul_of_nonneg_right k1 t0.le
        _ = θ := by field_simp)
    rw [show ((k : ℕ) : ℝ) * (θ / K) + θ / K = (k + 1) * (θ / K) by ring] at this
    simp only [X, abs_mul]
    exact mul_le_mul (Bj j) this (abs_nonneg _) B0
  have mX : ∀ k, MemLp (X k) 2 P := fun k => MemLp.of_discrete
  have mS : MemLp (∑ k, fun ω : Fin K → J => X k (ω k)) 2 (Measure.pi fun _ : Fin K => P) := MemLp.of_discrete
  have var : Var[∑ k, fun ω : Fin K → J => X k (ω k); Measure.pi fun _ : Fin K => P] ≤ (B * C * θ) ^ 2 / K := by
    rw [variance_sum_pi mX]
    calc _ ≤ ∑ _k : Fin K, (B * (C * (θ / K))) ^ 2 := Finset.sum_le_sum fun k _ => by
          refine (variance_le_expectation_sq (measurable_of_countable _).aestronglyMeasurable).trans ?_
          calc ∫ j, (X k ^ 2) j ∂P ≤ ∫ _, (B * (C * (θ / K))) ^ 2 ∂P := by
                refine integral_mono Integrable.of_finite (integrable_const _) fun j => ?_
                simp only [Pi.pow_apply]
                rw [← sq_abs (X k j)]
                exact pow_le_pow_left₀ (abs_nonneg _) (Xb k j) 2
            _ = _ := by simp
      _ = (B * C * θ) ^ 2 / K := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have mean : (Measure.pi fun _ : Fin K => P)[∑ k, fun ω : Fin K → J => X k (ω k)] = bbar P l * (r ^ 2 - ShelFlow.mt r θ) := by
    have e : (∑ k, fun ω : Fin K → J => X k (ω k)) = fun ω => ∑ k, X k (ω k) := by funext ω; simp
    rw [e, integral_finsetSum _ fun k _ => Integrable.of_finite]
    have : ∀ k : Fin K, ∫ ω : Fin K → J, X k (ω k) ∂(Measure.pi fun _ : Fin K => P) =
        bbar P l * (ShelFlow.mt r (k * (θ / K)) - ShelFlow.mt r ((k + 1) * (θ / K))) := fun k => by
      rw [coin_mean P k (X k), bbar, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [X]; ring
    simp only [this]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ => ShelFlow.mt r (k * (θ / K)) - ShelFlow.mt r ((k + 1) * (θ / K))) K]
    have := Finset.sum_range_sub' (fun k : ℕ => ShelFlow.mt r (k * (θ / K))) K
    push_cast at this
    rw [this, zero_mul, (at_zero r).2, show (K : ℝ) * (θ / K) = θ by field_simp]
  have ch := meas_ge_le_variance_div_sq mS ε0
  rw [mean] at ch
  have es : {ω : Fin K → J | ε ≤ |∑ k : Fin K, ShadowWord.beta (l (ω k)) *
      (ShelFlow.mt r (k * (θ / K)) - ShelFlow.mt r ((k + 1) * (θ / K))) - bbar P l * (r ^ 2 - ShelFlow.mt r θ)|} =
      {ω | ε ≤ |(∑ k, fun ω : Fin K → J => X k (ω k)) ω - bbar P l * (r ^ 2 - ShelFlow.mt r θ)|} := by
    ext ω; simp only [mem_setOf_eq, Finset.sum_apply, X]
  rw [es]
  refine ch.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ (by positivity)]
  refine var.trans ?_
  rw [div_le_iff₀ (by positivity)] at hK1 ⊢
  linarith

variable {l}

/-- **Random lists.** With probability at least `1 - ε` over the choices, `w2` differs from `h² β̄ (r² - m(θ))` by less than
`ε h²`, for small steps. -/
theorem prob (hl : ∀ j, Comp (l j)) {r θ : ℝ} (r0 : 0 ≤ r) (θ0 : 0 < θ) {ε : ℝ} (ε0 : 0 < ε) : ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
    (Measure.pi fun _ : Fin K => P) {ω | ε * (θ / K) ^ 2 ≤
      |w2 (steps l ω) r (θ / K) - (θ / K) ^ 2 * (bbar P l * (r ^ 2 - ShelFlow.mt r θ))|} ≤ ENNReal.ofReal ε := by
  obtain ⟨K₁, H1⟩ := list hl r0 θ0 (show 0 < ε / 4 by positivity)
  obtain ⟨K₂, H2⟩ := sum_dev P l r θ0 (show 0 < ε / 2 by positivity)
  refine ⟨max (max K₁ K₂) 1, fun K hK => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast (le_max_right _ _).trans hK
  have t0 : 0 < (θ / K) ^ 2 := by positivity
  have h1 := H1 K ((le_max_left _ _).trans ((le_max_left _ _).trans hK))
  refine le_trans (measure_mono fun ω hω => ?_) ((H2 K ((le_max_right _ _).trans ((le_max_left _ _).trans hK))).trans
    (ENNReal.ofReal_le_ofReal (by linarith)))
  have a := h1 ω
  rw [mem_setOf_eq] at hω ⊢
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ k : Fin K, ShadowWord.beta (l (ω k)) *
    (ShelFlow.mt r (k * (θ / K)) - ShelFlow.mt r ((k + 1) * (θ / K))) := ⟨_, rfl⟩
  rw [← hT] at a ⊢
  have b := abs_sub_le (w2 (steps l ω) r (θ / K)) ((θ / K) ^ 2 * T) ((θ / K) ^ 2 * (bbar P l * (r ^ 2 - ShelFlow.mt r θ)))
  rw [← mul_sub, abs_mul, abs_of_pos t0] at b
  by_contra hc
  rw [not_le] at hc
  have := mul_lt_mul_of_pos_left hc t0
  nlinarith

section rates

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
/-- Finitely many thresholds. -/
theorem uniform {ι : Type*} [Finite ι] {Q : ι → ℝ → ℕ → Prop} (H : ∀ i, ∃ η : ℝ, 0 < η ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧ Q i η D₀)
    (mono : ∀ i η η' D D', η' ≤ η → D ≤ D' → Q i η D → Q i η' D') : ∃ η : ℝ, 0 < η ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ i, Q i η D₀ := by
  choose η η0 D hD hQ using H
  obtain ⟨e, h1, h2⟩ := ((eventually_all.mpr fun i => Ioc_mem_nhdsGT (η0 i)).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  obtain ⟨d, h3, h4⟩ := ((eventually_all.mpr fun i => eventually_ge_atTop (D i)).and (eventually_ge_atTop 2)).exists
  exact ⟨e, h2, d, h4, fun i => mono i _ _ _ _ (h1 i).2 (h3 i) (hQ i)⟩

/-- **Rejection with random steps.** If `β̄ (r² - m(θ)) > 0`, the acceptance rate averaged over the choices is at most `ε`, for
small steps and then in high dimension. -/
theorem reject (hl : ∀ j, Comp (l j)) {r θ : ℝ} (r0 : 0 ≤ r) (θ0 : 0 < θ) (hs : 0 < bbar P l * (r ^ 2 - ShelFlow.mt r θ))
    {ε : ℝ} (ε0 : 0 < ε) : ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∃ η : ℝ, 0 < η ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (x : E) (h : ℝ), |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ η →
        |h / √(Module.finrank ℝ E : ℝ) - θ / K| ≤ η →
          ∫⁻ ω, rate ((steps l ω).map (scale h)) x ∂(Measure.pi fun _ : Fin K => P) ≤ ENNReal.ofReal ε := by
  obtain ⟨c, hc⟩ : ∃ c, c = bbar P l * (r ^ 2 - ShelFlow.mt r θ) := ⟨_, rfl⟩
  rw [← hc] at hs
  obtain ⟨K₀, H⟩ := prob P hl r0 θ0 (show 0 < min c (ε / 2) from lt_min hs (by positivity))
  refine ⟨max K₀ 1, fun K hK => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast (le_max_right _ _).trans hK
  have t0 : 0 < (θ / K) ^ 2 := by positivity
  have h1 := H K ((le_max_left _ _).trans hK)
  obtain ⟨B, hB⟩ : ∃ B : Set (Fin K → J), B = {ω | w2 (steps l ω) r (θ / K) ≤ 0} := ⟨_, rfl⟩
  have mB : MeasurableSet B := Set.toFinite B |>.measurableSet
  have hB' : (Measure.pi fun _ : Fin K => P) B ≤ ENNReal.ofReal (ε / 2) := by
    refine le_trans (measure_mono fun ω hω => ?_) (h1.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    rw [hB, mem_setOf_eq] at hω
    rw [mem_setOf_eq, ← hc]
    have a : 0 < (θ / K) ^ 2 * c := by positivity
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    have := mul_le_mul_of_nonneg_right (min_le_left c (ε / 2)) t0.le
    linarith
  obtain ⟨η, η0, D₀, hD₀, Q⟩ := uniform (ι := Fin K → J) (Q := fun ω η D₀ => ω ∉ B → ∀ (E : Type) [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (x : E) (h : ℝ), |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ η →
        |h / √(Module.finrank ℝ E : ℝ) - θ / K| ≤ η → rate ((steps l ω).map (scale h)) x ≤ ENNReal.ofReal (ε / 2)) (fun ω => by
      by_cases hω : ω ∈ B
      · exact ⟨1, one_pos, 2, le_rfl, fun h => absurd hω h⟩
      · have : 0 < w2 (steps l ω) r (θ / K) := by rw [hB, mem_setOf_eq, not_le] at hω; exact hω
        obtain ⟨η, η0, D₀, hD₀, Q⟩ := ShelLim.reject (steps l ω) this (half_pos ε0)
        exact ⟨η, η0, D₀, hD₀, fun _ => Q⟩)
    fun ω η η' D D' h1 h2 h3 hω E _ _ _ _ _ hD x h hx hh => h3 hω E (h2.trans hD) x h (hx.trans h1) (hh.trans h1)
  refine ⟨η, η0, D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD x h hx hh
  haveI := FarRate.nontriv (hD₀.trans hD)
  have pt : ∀ ω : Fin K → J, rate ((steps l ω).map (scale h)) x ≤ B.indicator 1 ω + ENNReal.ofReal (ε / 2) := fun ω => by
    by_cases hω : ω ∈ B
    · rw [indicator_of_mem hω]; exact (rate_le _ _).trans le_self_add
    · rw [indicator_of_notMem hω, zero_add]; exact Q ω hω E hD x h hx hh
  calc _ ≤ ∫⁻ ω, (B.indicator 1 ω + ENNReal.ofReal (ε / 2)) ∂(Measure.pi fun _ : Fin K => P) := lintegral_mono pt
    _ = (Measure.pi fun _ : Fin K => P) B + ENNReal.ofReal (ε / 2) := by
      rw [lintegral_add_right _ measurable_const, lintegral_indicator_one mB]; simp
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by gcongr
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- **Acceptance with random steps.** If `β̄ (r² - m(θ)) < 0`, the acceptance rate averaged over the choices is at least `1 - ε`,
for small steps and then in high dimension. -/
theorem accept (hl : ∀ j, Comp (l j)) {r θ : ℝ} (r0 : 0 ≤ r) (θ0 : 0 < θ) (hs : bbar P l * (r ^ 2 - ShelFlow.mt r θ) < 0)
    {ε : ℝ} (ε0 : 0 < ε) : ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∃ η : ℝ, 0 < η ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (x : E) (h : ℝ), |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ η →
        |h / √(Module.finrank ℝ E : ℝ) - θ / K| ≤ η →
          1 - ENNReal.ofReal ε ≤ ∫⁻ ω, rate ((steps l ω).map (scale h)) x ∂(Measure.pi fun _ : Fin K => P) := by
  obtain ⟨c, hc⟩ : ∃ c, c = bbar P l * (r ^ 2 - ShelFlow.mt r θ) := ⟨_, rfl⟩
  rw [← hc] at hs
  obtain ⟨K₀, H⟩ := prob P hl r0 θ0 (show 0 < min (-c) (ε / 2) from lt_min (by linarith) (by positivity))
  refine ⟨max K₀ 1, fun K hK => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast (le_max_right _ _).trans hK
  have t0 : 0 < (θ / K) ^ 2 := by positivity
  have h1 := H K ((le_max_left _ _).trans hK)
  obtain ⟨B, hB⟩ : ∃ B : Set (Fin K → J), B = {ω | 0 ≤ w2 (steps l ω) r (θ / K)} := ⟨_, rfl⟩
  have mB : MeasurableSet B := Set.toFinite B |>.measurableSet
  have hB' : (Measure.pi fun _ : Fin K => P) B ≤ ENNReal.ofReal (ε / 2) := by
    refine le_trans (measure_mono fun ω hω => ?_) (h1.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    rw [hB, mem_setOf_eq] at hω
    rw [mem_setOf_eq, ← hc]
    have a : 0 < (θ / K) ^ 2 * -c := mul_pos t0 (by linarith)
    rw [abs_of_pos (by linarith)]
    have := mul_le_mul_of_nonneg_right (min_le_left (-c) (ε / 2)) t0.le
    linarith
  obtain ⟨η, η0, D₀, hD₀, Q⟩ := uniform (ι := Fin K → J) (Q := fun ω η D₀ => ω ∉ B → ∀ (E : Type) [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (x : E) (h : ℝ), |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ η →
        |h / √(Module.finrank ℝ E : ℝ) - θ / K| ≤ η → 1 - ENNReal.ofReal (ε / 2) ≤ rate ((steps l ω).map (scale h)) x) (fun ω => by
      by_cases hω : ω ∈ B
      · exact ⟨1, one_pos, 2, le_rfl, fun h => absurd hω h⟩
      · have : w2 (steps l ω) r (θ / K) < 0 := by rw [hB, mem_setOf_eq, not_le] at hω; exact hω
        obtain ⟨η, η0, D₀, hD₀, Q⟩ := ShelLim.accept (steps l ω) this (half_pos ε0)
        exact ⟨η, η0, D₀, hD₀, fun _ => Q⟩)
    fun ω η η' D D' h1 h2 h3 hω E _ _ _ _ _ hD x h hx hh => h3 hω E (h2.trans hD) x h (hx.trans h1) (hh.trans h1)
  refine ⟨η, η0, D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD x h hx hh
  have pt : ∀ ω : Fin K → J, Bᶜ.indicator (fun _ => 1 - ENNReal.ofReal (ε / 2)) ω ≤ rate ((steps l ω).map (scale h)) x := fun ω => by
    by_cases hω : ω ∈ B
    · rw [indicator_of_notMem (by simpa using hω)]; exact zero_le
    · rw [indicator_of_mem (by simpa using hω)]; exact Q ω hω E hD x h hx hh
  have cB : 1 - ENNReal.ofReal (ε / 2) ≤ (Measure.pi fun _ : Fin K => P) Bᶜ := by
    rw [prob_compl_eq_one_sub mB]; exact tsub_le_tsub_left hB' _
  calc 1 - ENNReal.ofReal ε ≤ (1 - ENNReal.ofReal (ε / 2)) * (1 - ENNReal.ofReal (ε / 2)) := by
        rcases le_or_gt (ε / 2) 1 with he | he
        · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_sub _ (by positivity),
            ← ENNReal.ofReal_mul (by linarith)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith)
        · rw [tsub_eq_zero_of_le (ENNReal.one_le_ofReal.mpr (by linarith))]; exact zero_le
    _ ≤ (1 - ENNReal.ofReal (ε / 2)) * (Measure.pi fun _ : Fin K => P) Bᶜ := by gcongr
    _ = ∫⁻ ω, Bᶜ.indicator (fun _ => 1 - ENNReal.ofReal (ε / 2)) ω ∂(Measure.pi fun _ : Fin K => P) := by
      rw [lintegral_indicator mB.compl, setLIntegral_const]
    _ ≤ _ := lintegral_mono pt

end rates

end RTS.ShelRand
