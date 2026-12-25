import RTS.Collapse.UnitSpeed.EntropyAverageBound
import Mathlib.Probability.Kernel.Invariance
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Means under a stationary law, for an arbitrary Markov kernel (`lem:entropy`)

`SphereDirectionalEntropy.entropy` is about kernels that are given by a map and independent noise. Here the kernel is any Markov
kernel on any measurable space, as in the paper, and the proof takes the same steps.
-/

open MeasureTheory Measure Filter Topology Real ProbabilityTheory
open scoped ENNReal

namespace RTS.RevUEntropy

open SphereDirectionalEntropy (bdd_int jensen)

variable {S : Type*} [MeasurableSpace S]

/-- Expected sum of `ψ` over the first `n` states of the chain, as a function of the start. -/
noncomputable def Un (κ : Kernel S S) (ψ : S → ℝ) : ℕ → S → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun s => ψ s + ∫ y, Un κ ψ n y ∂κ s

/-- `J₀ = 1` and `J_{n+1} = e^ψ κ J_n`. -/
noncomputable def Jn (κ : Kernel S S) (ψ : S → ℝ) : ℕ → S → ℝ≥0∞
  | 0 => fun _ => 1
  | n + 1 => fun s => ENNReal.ofReal (exp (ψ s)) * ∫⁻ y, Jn κ ψ n y ∂κ s

variable {κ : Kernel S S} [IsMarkovKernel κ] {ψ : S → ℝ} {K : ℝ}

theorem Un_meas (mψ : Measurable ψ) (n : ℕ) : Measurable (Un κ ψ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h : StronglyMeasurable fun p : S × S => Un κ ψ n p.2 := (ih.comp measurable_snd).stronglyMeasurable
    exact mψ.add (h.integral_kernel_prod_right' (κ := κ)).measurable

theorem Un_bdd (mψ : Measurable ψ) (h0 : ∀ s, 0 ≤ ψ s) (h1 : ∀ s, ψ s ≤ K) (n : ℕ) (s : S) :
    0 ≤ Un κ ψ n s ∧ Un κ ψ n s ≤ n * K := by
  induction n generalizing s with
  | zero => simp [Un]
  | succ n ih =>
    obtain ⟨-, a, b⟩ := bdd_int (ν := κ s) (Un_meas (κ := κ) mψ n) (fun y => (ih y).1) (fun y => (ih y).2)
    have := h0 s; have := h1 s
    refine ⟨add_nonneg (h0 s) a, ?_⟩
    change ψ s + ∫ y, Un κ ψ n y ∂κ s ≤ _
    push_cast; linarith

theorem Jn_meas (mψ : Measurable ψ) (n : ℕ) : Measurable (Jn κ ψ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (ENNReal.measurable_ofReal.comp (measurable_exp.comp mψ)).mul ih.lintegral_kernel

/-- Jensen's inequality along the chain. -/
theorem exp_Un_le (mψ : Measurable ψ) (h0 : ∀ s, 0 ≤ ψ s) (h1 : ∀ s, ψ s ≤ K) (n : ℕ) (s : S) :
    ENNReal.ofReal (exp (Un κ ψ n s)) ≤ Jn κ ψ n s := by
  induction n generalizing s with
  | zero => simp [Un, Jn]
  | succ n ih =>
    change ENNReal.ofReal (exp (ψ s + ∫ y, Un κ ψ n y ∂κ s)) ≤ ENNReal.ofReal (exp (ψ s)) * ∫⁻ y, Jn κ ψ n y ∂κ s
    rw [exp_add, ENNReal.ofReal_mul (exp_pos _).le]
    refine mul_le_mul_right ?_ _
    exact (jensen (Un_meas mψ n) (fun y => (Un_bdd mψ h0 h1 n y).1) (fun y => (Un_bdd mψ h0 h1 n y).2)).trans
      (lintegral_mono fun y => ih y)

variable {μ Q : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]

theorem Jn_le (mψ : Measurable ψ) {L : ℝ} (dom : ∀ f : S → ℝ≥0∞, Measurable f →
    ∫⁻ s, ENNReal.ofReal (exp (ψ s)) * (∫⁻ y, f y ∂κ s) ∂Q ≤ ENNReal.ofReal (exp L) * ∫⁻ s, f s ∂Q) (n : ℕ) :
    ∫⁻ s, Jn κ ψ n s ∂Q ≤ ENNReal.ofReal (exp (n * L)) := by
  induction n with
  | zero => simp [Jn]
  | succ n ih =>
    refine (dom _ (Jn_meas mψ n)).trans ((mul_le_mul_right ih _).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; push_cast; ring

/-- One step does not change the mean of a bounded function under a stationary law. -/
theorem mean_step (st : Kernel.Invariant κ μ) {g : S → ℝ} (mg : Measurable g) (h0 : ∀ s, 0 ≤ g s) (h1 : ∀ s, g s ≤ K) :
    Integrable (fun s => ∫ y, g y ∂κ s) μ ∧ ∫ s, ∫ y, g y ∂κ s ∂μ = ∫ s, g s ∂μ := by
  have i1 : Integrable (fun p : S × S => g p.2) (μ ⊗ₘ κ) :=
    (bdd_int (mg.comp measurable_snd) (fun p => h0 _) (fun p => h1 _)).1
  have st' : (μ ⊗ₘ κ).snd = μ := by rw [Measure.snd_compProd]; exact st
  have mi : Measurable fun s => ∫ y, g y ∂κ s := by
    have h : StronglyMeasurable fun p : S × S => g p.2 := (mg.comp measurable_snd).stronglyMeasurable
    exact (h.integral_kernel_prod_right' (κ := κ)).measurable
  refine ⟨(bdd_int mi (fun s => (bdd_int (ν := κ s) mg h0 h1).2.1) fun s => (bdd_int (ν := κ s) mg h0 h1).2.2).1, ?_⟩
  calc ∫ s, ∫ y, g y ∂κ s ∂μ = ∫ p, g p.2 ∂(μ ⊗ₘ κ) := (Measure.integral_compProd i1).symm
    _ = ∫ s, g s ∂(μ ⊗ₘ κ).snd := by
      rw [Measure.snd, integral_map measurable_snd.aemeasurable mg.aestronglyMeasurable]
    _ = _ := by rw [st']

theorem Un_mean (st : Kernel.Invariant κ μ) (mψ : Measurable ψ) (h0 : ∀ s, 0 ≤ ψ s) (h1 : ∀ s, ψ s ≤ K) (n : ℕ) :
    ∫ s, Un κ ψ n s ∂μ = n * ∫ s, ψ s ∂μ := by
  induction n with
  | zero => simp [Un]
  | succ n ih =>
    obtain ⟨i, e⟩ := mean_step st (Un_meas (κ := κ) mψ n) (fun s => (Un_bdd mψ h0 h1 n s).1) (fun s => (Un_bdd mψ h0 h1 n s).2)
    change ∫ s, (ψ s + ∫ y, Un κ ψ n y ∂κ s) ∂μ = _
    rw [integral_add (bdd_int mψ h0 h1).1 i, e, ih]; push_cast; ring

/-- The bound for a bounded function. -/
theorem entropy_bdd (st : Kernel.Invariant κ μ) (ac : μ ≪ Q) (mψ : Measurable ψ) (h0 : ∀ s, 0 ≤ ψ s)
    (h1 : ∀ s, ψ s ≤ K) {L : ℝ} (dom : ∀ f : S → ℝ≥0∞, Measurable f →
      ∫⁻ s, ENNReal.ofReal (exp (ψ s)) * (∫⁻ y, f y ∂κ s) ∂Q ≤ ENNReal.ofReal (exp L) * ∫⁻ s, f s ∂Q) : ∫ s, ψ s ∂μ ≤ L := by
  have K0 : 0 ≤ K := by
    obtain ⟨s⟩ : Nonempty S := nonempty_of_isProbabilityMeasure μ
    exact (h0 s).trans (h1 s)
  have L0 : 0 ≤ L := by
    have h := dom (fun _ => 1) measurable_const
    simp only [lintegral_one, measure_univ, mul_one] at h
    have h2 : (1 : ℝ≥0∞) ≤ ∫⁻ s, ENNReal.ofReal (exp (ψ s)) ∂Q := by
      calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂Q := by simp
        _ ≤ _ := lintegral_mono fun s => by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_exp (h0 s))
    have h3 := h2.trans h
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (exp_pos _).le] at h3
    exact one_le_exp_iff.mp h3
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
  have m := Un_meas (κ := κ) mψ n
  have b := Un_bdd (κ := κ) mψ h0 h1 n
  let A : Set S := {s | n * (L + ε / 2) ≤ Un κ ψ n s}
  have mA : MeasurableSet A := measurableSet_le measurable_const m
  have QA : Q A ≤ ENNReal.ofReal (exp (-(n * (ε / 2)))) := by
    have mk := mul_meas_ge_le_lintegral (μ := Q) (ENNReal.measurable_ofReal.comp (measurable_exp.comp m))
      (ENNReal.ofReal (exp (n * (L + ε / 2))))
    have sub : A ⊆ {s | ENNReal.ofReal (exp (n * (L + ε / 2))) ≤ ENNReal.ofReal (exp (Un κ ψ n s))} := fun s hs =>
      ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hs)
    have h2 : ENNReal.ofReal (exp (n * (L + ε / 2))) * Q A ≤ ENNReal.ofReal (exp (n * L)) :=
      (mul_le_mul_right (measure_mono sub) _).trans (mk.trans ((lintegral_mono fun s => exp_Un_le mψ h0 h1 n s).trans
        (Jn_le mψ dom n)))
    have e : ENNReal.ofReal (exp (-(n * (ε / 2)))) = ENNReal.ofReal (exp (n * L)) / ENNReal.ofReal (exp (n * (L + ε / 2))) := by
      rw [← ENNReal.ofReal_div_of_pos (exp_pos _), ← exp_sub]; congr 2; ring
    rw [e, ENNReal.le_div_iff_mul_le (.inl (by simpa using exp_pos _)) (.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h2
  have μA : μ.real A ≤ η := by
    have := (small A mA (QA.trans_lt hn)).le
    exact ENNReal.toReal_le_of_le_ofReal η0.le this
  have pt : ∀ s, Un κ ψ n s ≤ n * (L + ε / 2) + A.indicator (fun _ => (n : ℝ) * K) s := fun s => by
    by_cases hs : s ∈ A
    · rw [Set.indicator_of_mem hs]
      have : 0 ≤ (n : ℝ) * (L + ε / 2) := by positivity
      linarith [(b s).2]
    · rw [Set.indicator_of_notMem hs]
      have : ¬ (n * (L + ε / 2) ≤ Un κ ψ n s) := hs
      linarith
  have I := integral_mono (bdd_int (ν := μ) m (fun s => (b s).1) (fun s => (b s).2)).1
    ((integrable_const (n * (L + ε / 2))).add ((integrable_const ((n : ℝ) * K)).indicator mA)) pt
  simp only [Pi.add_apply] at I
  rw [Un_mean st mψ h0 h1, integral_add (integrable_const _) ((integrable_const _).indicator mA),
    integral_indicator_const _ mA, smul_eq_mul] at I
  simp only [integral_const, probReal_univ, one_smul] at I
  have fI : ∫ s, ψ s ∂μ ≤ L + ε / 2 + μ.real A * K := by
    have h2 : n * ∫ s, ψ s ∂μ ≤ n * (L + ε / 2 + μ.real A * K) := by linarith [I]
    exact le_of_mul_le_mul_left h2 np
  have : μ.real A * K ≤ ε / 2 := by
    calc μ.real A * K ≤ η * (K + 1) := mul_le_mul μA (by linarith) K0 η0.le
      _ = ε / 2 := by rw [hη]; field_simp
  linarith

/-- **`lem:entropy`.** Let `κ` be a Markov kernel, `Q` a probability measure and `ψ ≥ 0` measurable with
`∫ e^ψ (κ f) dQ ≤ e^L ∫ f dQ` for every measurable `f ≥ 0`. Then every stationary probability law `μ ≪ Q` has `∫ ψ dμ ≤ L`. -/
theorem entropy (st : Kernel.Invariant κ μ) (ac : μ ≪ Q) (mψ : Measurable ψ) (h0 : ∀ s, 0 ≤ ψ s) {L : ℝ}
    (dom : ∀ f : S → ℝ≥0∞, Measurable f →
      ∫⁻ s, ENNReal.ofReal (exp (ψ s)) * (∫⁻ y, f y ∂κ s) ∂Q ≤ ENNReal.ofReal (exp L) * ∫⁻ s, f s ∂Q) :
    ∫⁻ s, ENNReal.ofReal (ψ s) ∂μ ≤ ENNReal.ofReal L := by
  have b : ∀ k : ℕ, ∫⁻ s, ENNReal.ofReal (min (ψ s) k) ∂μ ≤ ENNReal.ofReal L := fun k => by
    have mk : Measurable fun s => min (ψ s) (k : ℝ) := mψ.min measurable_const
    have k0 : ∀ s, 0 ≤ min (ψ s) (k : ℝ) := fun s => le_min (h0 s) (Nat.cast_nonneg k)
    have h := entropy_bdd (K := k) st ac mk k0 (fun s => min_le_right _ _) (L := L) fun f hf => by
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

end RTS.RevUEntropy
