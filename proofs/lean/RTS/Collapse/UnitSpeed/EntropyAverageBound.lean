import RTS.Basics.LinearChains.StationaryChainLimits

/-!
# An average under every stationary law from an exponential bound under a reference law
(finite-step unit-speed thermostat, `thm:unit-speed`)

`Π` need not be stationary. If `∫ e^ψ (P f) dΠ ≤ e^L ∫ f dΠ` for every `f ≥ 0`, where `P` is the transition operator, then every
stationary law `μ ≪ Π` satisfies `∫ ψ dμ ≤ L`.
-/

open MeasureTheory Measure Filter Topology Real
open scoped ENNReal

namespace RTS.SphereDirectionalEntropy

open CoordPath

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]

/-- Expected sum of `ψ` over the next `n` states, the current one included. -/
noncomputable def Un (Φ : S × Ω → S) (N : Measure Ω) (ψ : S → ℝ) : ℕ → S → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun s => ψ s + ∫ w, Un Φ N ψ n (Φ (s, w)) ∂N

/-- Expected exponential of that sum. -/
noncomputable def Jn (Φ : S × Ω → S) (N : Measure Ω) (ψ : S → ℝ) : ℕ → S → ℝ≥0∞
  | 0 => fun _ => 1
  | n + 1 => fun s => ENNReal.ofReal (exp (ψ s)) * Op Φ N (Jn Φ N ψ n) s

variable {Φ : S × Ω → S} {N : Measure Ω} [IsProbabilityMeasure N]

theorem bdd_int {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν] {g : α → ℝ} (mg : Measurable g) {K : ℝ}
    (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ K) : Integrable g ν ∧ 0 ≤ ∫ x, g x ∂ν ∧ ∫ x, g x ∂ν ≤ K := by
  have i : Integrable g ν := (integrable_const K).mono' mg.aestronglyMeasurable (.of_forall fun x => by
    rw [norm_of_nonneg (h0 x)]; exact h1 x)
  exact ⟨i, integral_nonneg h0, (integral_mono i (integrable_const K) h1).trans_eq (by simp)⟩

/-- Jensen's inequality for the exponential. -/
theorem jensen {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν] {g : α → ℝ} (mg : Measurable g) {K : ℝ}
    (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ K) : ENNReal.ofReal (exp (∫ x, g x ∂ν)) ≤ ∫⁻ x, ENNReal.ofReal (exp (g x)) ∂ν := by
  have i := (bdd_int (ν := ν) mg h0 h1).1
  have i2 : Integrable (fun x => exp (g x)) ν := (integrable_const (exp K)).mono' (by fun_prop) (.of_forall fun x => by
    rw [norm_of_nonneg (exp_pos _).le]; exact exp_le_exp.mpr (h1 x))
  rw [← ofReal_integral_eq_lintegral_ofReal i2 (.of_forall fun x => (exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (.of_forall fun _ => trivial) i i2)

variable {ψ : S → ℝ} {K : ℝ}

theorem Un_meas (mΦ : Measurable Φ) (mψ : Measurable ψ) (n : ℕ) : Measurable (Un Φ N ψ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact mψ.add ((ih.comp mΦ).stronglyMeasurable.integral_prod_right').measurable

theorem Un_bdd (mΦ : Measurable Φ) (mψ : Measurable ψ) (h0 : ∀ s, 0 ≤ ψ s) (h1 : ∀ s, ψ s ≤ K) (n : ℕ) (s : S) :
    0 ≤ Un Φ N ψ n s ∧ Un Φ N ψ n s ≤ n * K := by
  induction n generalizing s with
  | zero => simp [Un]
  | succ n ih =>
    have m : Measurable fun w => Un Φ N ψ n (Φ (s, w)) := (Un_meas mΦ mψ n).comp (mΦ.comp measurable_prodMk_left)
    obtain ⟨-, a, b⟩ := bdd_int (ν := N) m (fun w => (ih _).1) (fun w => (ih _).2)
    have := h0 s; have := h1 s
    refine ⟨add_nonneg (h0 s) a, ?_⟩
    change ψ s + ∫ w, Un Φ N ψ n (Φ (s, w)) ∂N ≤ _
    push_cast; linarith

theorem Jn_meas (mΦ : Measurable Φ) (mψ : Measurable ψ) (n : ℕ) : Measurable (Jn Φ N ψ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (ENNReal.measurable_ofReal.comp (measurable_exp.comp mψ)).mul (measurable_Op mΦ ih)

theorem exp_Un_le (mΦ : Measurable Φ) (mψ : Measurable ψ) (h0 : ∀ s, 0 ≤ ψ s) (h1 : ∀ s, ψ s ≤ K) (n : ℕ) (s : S) :
    ENNReal.ofReal (exp (Un Φ N ψ n s)) ≤ Jn Φ N ψ n s := by
  induction n generalizing s with
  | zero => simp [Un, Jn]
  | succ n ih =>
    have m : Measurable fun w => Un Φ N ψ n (Φ (s, w)) := (Un_meas mΦ mψ n).comp (mΦ.comp measurable_prodMk_left)
    change ENNReal.ofReal (exp (ψ s + ∫ w, Un Φ N ψ n (Φ (s, w)) ∂N)) ≤ ENNReal.ofReal (exp (ψ s)) * Op Φ N (Jn Φ N ψ n) s
    rw [exp_add, ENNReal.ofReal_mul (exp_pos _).le]
    refine mul_le_mul_right ?_ _
    exact (jensen m (fun w => (Un_bdd mΦ mψ h0 h1 n _).1) (fun w => (Un_bdd mΦ mψ h0 h1 n _).2)).trans
      (lintegral_mono fun w => ih _)

variable {μ Q : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]

theorem Jn_le (mΦ : Measurable Φ) (mψ : Measurable ψ) {L : ℝ} (dom : ∀ f : S → ℝ≥0∞, Measurable f →
    ∫⁻ s, ENNReal.ofReal (exp (ψ s)) * Op Φ N f s ∂Q ≤ ENNReal.ofReal (exp L) * ∫⁻ s, f s ∂Q) (n : ℕ) :
    ∫⁻ s, Jn Φ N ψ n s ∂Q ≤ ENNReal.ofReal (exp (n * L)) := by
  induction n with
  | zero => simp [Jn]
  | succ n ih =>
    refine (dom _ (Jn_meas mΦ mψ n)).trans ((mul_le_mul_right ih _).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; push_cast; ring

theorem Un_mean (mΦ : Measurable Φ) (st : Stat Φ N μ) (mψ : Measurable ψ) (h0 : ∀ s, 0 ≤ ψ s) (h1 : ∀ s, ψ s ≤ K) (n : ℕ) :
    ∫ s, Un Φ N ψ n s ∂μ = n * ∫ s, ψ s ∂μ := by
  induction n with
  | zero => simp [Un]
  | succ n ih =>
    have m := Un_meas (N := N) mΦ mψ n
    have b := Un_bdd (N := N) mΦ mψ h0 h1 n
    have i1 : Integrable (fun p : S × Ω => Un Φ N ψ n (Φ p)) (μ.prod N) :=
      (bdd_int (m.comp mΦ) (fun p => (b _).1) (fun p => (b _).2)).1
    have e : ∫ s, ∫ w, Un Φ N ψ n (Φ (s, w)) ∂N ∂μ = ∫ s, Un Φ N ψ n s ∂μ := by
      conv_rhs => rw [← st]
      rw [law, integral_map mΦ.aemeasurable m.aestronglyMeasurable, integral_prod _ i1]
    change ∫ s, (ψ s + ∫ w, Un Φ N ψ n (Φ (s, w)) ∂N) ∂μ = _
    rw [integral_add (bdd_int mψ h0 h1).1 i1.integral_prod_left, e, ih]; push_cast; ring

/-- The bound for a bounded function. -/
theorem entropy_bdd (mΦ : Measurable Φ) (st : Stat Φ N μ) (ac : μ ≪ Q) (mψ : Measurable ψ) (h0 : ∀ s, 0 ≤ ψ s)
    (h1 : ∀ s, ψ s ≤ K) {L : ℝ} (dom : ∀ f : S → ℝ≥0∞, Measurable f →
      ∫⁻ s, ENNReal.ofReal (exp (ψ s)) * Op Φ N f s ∂Q ≤ ENNReal.ofReal (exp L) * ∫⁻ s, f s ∂Q) : ∫ s, ψ s ∂μ ≤ L := by
  have K0 : 0 ≤ K := by
    obtain ⟨s⟩ : Nonempty S := nonempty_of_isProbabilityMeasure μ
    exact (h0 s).trans (h1 s)
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  obtain ⟨η, hη⟩ : ∃ η, η = ε / (2 * (K + 1)) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  -- small sets of `Q` are small sets of `μ`
  have fin : ∫⁻ s, μ.rnDeriv Q s ∂Q ≠ ∞ := (lintegral_rnDeriv_lt_top μ Q).ne
  obtain ⟨δ, δ0, hδ⟩ := exists_pos_setLIntegral_lt_of_measure_lt fin (ε := ENNReal.ofReal η) (by simpa using η0)
  have small : ∀ A, MeasurableSet A → Q A < δ → μ A < ENNReal.ofReal η := fun A mA hA => by
    have := hδ A hA
    rwa [← withDensity_apply _ mA, withDensity_rnDeriv_eq μ Q ac] at this
  -- a number of steps for which the exceptional set is small
  obtain ⟨n, n0, hn⟩ : ∃ n : ℕ, 0 < n ∧ ENNReal.ofReal (exp (-(n * (ε / 2)))) < δ := by
    have t : Tendsto (fun n : ℕ => ENNReal.ofReal (exp (-(n * (ε / 2))))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_exp_neg_atTop_nhds_zero.comp ?_)
      exact tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    obtain ⟨n, h, h'⟩ := ((t.eventually_lt_const δ0).and (eventually_gt_atTop 0)).exists
    exact ⟨n, h', h⟩
  have np : (0 : ℝ) < n := by exact_mod_cast n0
  have m := Un_meas (N := N) mΦ mψ n
  have b := Un_bdd (N := N) mΦ mψ h0 h1 n
  let A : Set S := {s | n * (L + ε / 2) ≤ Un Φ N ψ n s}
  have mA : MeasurableSet A := measurableSet_le measurable_const m
  have QA : Q A ≤ ENNReal.ofReal (exp (-(n * (ε / 2)))) := by
    have mk := mul_meas_ge_le_lintegral (μ := Q) (ENNReal.measurable_ofReal.comp (measurable_exp.comp m))
      (ENNReal.ofReal (exp (n * (L + ε / 2))))
    have sub : A ⊆ {s | ENNReal.ofReal (exp (n * (L + ε / 2))) ≤ ENNReal.ofReal (exp (Un Φ N ψ n s))} := fun s hs =>
      ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hs)
    have h2 : ENNReal.ofReal (exp (n * (L + ε / 2))) * Q A ≤ ENNReal.ofReal (exp (n * L)) :=
      (mul_le_mul_right (measure_mono sub) _).trans (mk.trans ((lintegral_mono fun s => exp_Un_le mΦ mψ h0 h1 n s).trans
        (Jn_le mΦ mψ dom n)))
    have e : ENNReal.ofReal (exp (-(n * (ε / 2)))) = ENNReal.ofReal (exp (n * L)) / ENNReal.ofReal (exp (n * (L + ε / 2))) := by
      rw [← ENNReal.ofReal_div_of_pos (exp_pos _), ← exp_sub]; congr 2; ring
    rw [e, ENNReal.le_div_iff_mul_le (.inl (by simpa using exp_pos _)) (.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h2
  have μA : μ.real A ≤ η := by
    have := (small A mA (QA.trans_lt hn)).le
    exact ENNReal.toReal_le_of_le_ofReal η0.le this
  have pt : ∀ s, Un Φ N ψ n s ≤ n * (L + ε / 2) + A.indicator (fun _ => n * K - n * (L + ε / 2)) s := fun s => by
    by_cases hs : s ∈ A
    · rw [Set.indicator_of_mem hs]; linarith [(b s).2]
    · rw [Set.indicator_of_notMem hs]
      have : ¬ (n * (L + ε / 2) ≤ Un Φ N ψ n s) := hs
      linarith
  have I := integral_mono (bdd_int (ν := μ) m (fun s => (b s).1) (fun s => (b s).2)).1
    ((integrable_const (n * (L + ε / 2))).add ((integrable_const (n * K - n * (L + ε / 2))).indicator mA)) pt
  simp only [Pi.add_apply] at I
  rw [Un_mean mΦ st mψ h0 h1, integral_add (integrable_const _) ((integrable_const _).indicator mA),
    integral_indicator_const _ mA, smul_eq_mul] at I
  simp only [integral_const, probReal_univ, one_smul] at I
  have L0 : 0 ≤ L := by
    have h := dom (fun _ => 1) measurable_const
    rw [Op_const] at h
    simp only [mul_one, lintegral_one, measure_univ] at h
    have h2 : (1 : ℝ≥0∞) ≤ ∫⁻ s, ENNReal.ofReal (exp (ψ s)) ∂Q := by
      calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂Q := by simp
        _ ≤ _ := lintegral_mono fun s => by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_exp (h0 s))
    have h3 := h2.trans h
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (exp_pos _).le] at h3
    exact one_le_exp_iff.mp h3
  have r0 : 0 ≤ μ.real A := measureReal_nonneg
  have fI : ∫ s, ψ s ∂μ ≤ L + ε / 2 + μ.real A * K := by
    have h2 : n * ∫ s, ψ s ∂μ ≤ n * (L + ε / 2 + μ.real A * K) := by
      nlinarith [mul_nonneg r0 (mul_nonneg np.le (by linarith : 0 ≤ L + ε / 2))]
    exact le_of_mul_le_mul_left h2 np
  have : μ.real A * K ≤ ε / 2 := by
    calc μ.real A * K ≤ η * (K + 1) := mul_le_mul μA (by linarith) K0 η0.le
      _ = ε / 2 := by rw [hη]; field_simp
  linarith

/-- **Averages under every stationary law that has a density with respect to the reference law.** -/
theorem entropy (mΦ : Measurable Φ) (st : Stat Φ N μ) (ac : μ ≪ Q) (mψ : Measurable ψ) (h0 : ∀ s, 0 ≤ ψ s) {L : ℝ}
    (dom : ∀ f : S → ℝ≥0∞, Measurable f →
      ∫⁻ s, ENNReal.ofReal (exp (ψ s)) * Op Φ N f s ∂Q ≤ ENNReal.ofReal (exp L) * ∫⁻ s, f s ∂Q) :
    ∫⁻ s, ENNReal.ofReal (ψ s) ∂μ ≤ ENNReal.ofReal L := by
  have b : ∀ k : ℕ, ∫⁻ s, ENNReal.ofReal (min (ψ s) k) ∂μ ≤ ENNReal.ofReal L := fun k => by
    have mk : Measurable fun s => min (ψ s) (k : ℝ) := mψ.min measurable_const
    have k0 : ∀ s, 0 ≤ min (ψ s) (k : ℝ) := fun s => le_min (h0 s) (Nat.cast_nonneg k)
    have h := entropy_bdd (K := k) mΦ st ac mk k0 (fun s => min_le_right _ _) (L := L) fun f hf => by
      refine (lintegral_mono fun s => ?_).trans (dom f hf)
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (min_le_left _ _))) _
    rw [← ofReal_integral_eq_lintegral_ofReal (bdd_int mk k0 (fun s => min_le_right _ _)).1 (.of_forall k0)]
    exact ENNReal.ofReal_le_ofReal h
  have mono : ∀ᵐ s ∂μ, Monotone fun k : ℕ => ENNReal.ofReal (min (ψ s) k) := .of_forall fun s i j hij =>
    ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hij))
  have lim : ∀ᵐ s ∂μ, Tendsto (fun k : ℕ => ENNReal.ofReal (min (ψ s) k)) atTop (𝓝 (ENNReal.ofReal (ψ s))) :=
      .of_forall fun s => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈ψ s⌉₊] with k hk
    rw [min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hk))]
  exact le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone
    (fun k => (ENNReal.measurable_ofReal.comp (mψ.min measurable_const)).aemeasurable) mono lim) b

end RTS.SphereDirectionalEntropy
