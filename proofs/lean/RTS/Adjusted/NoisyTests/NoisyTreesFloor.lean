import RTS.Adjusted.Exactness.DoublingAlgorithm
import RTS.Adjusted.NoisyTests.PenaltyTest
import RTS.Basics.MarkovChains.ReversibleChains
import RTS.Adjusted.Exactness.ExactnessInstances
import RTS.Dynamics.PolarGaussian.GaussianPolarStart

/-!
# Windows and doubling trees with noisy weights (paper: `prop:orbit-floor`, text of `sec:adjusted-cost` and `app:adjusted-nuts`)

The states of a path are tested with batch estimates of the log ratio. Edge `r` of the path has the noise level `s_r` and a
standard normal variable `ξ_r`, and state `i` has the weight `ν_i exp(-∑_{r<i} (s_r ξ_r + s_r²/2))`, where `ν_i` is the
exact weight.

* `flip_law`, `noisy_orbit`: the reflection `ξ_r ↦ -ξ_r - s_r` of the edges before state `i` changes the root to `i`, and
  the path with its noise satisfies the relation on which `thm:general`(iv) rests.
* `outward`: seen from the root, every edge has the factor `exp(-(s_r ξ_r + s_r²/2))`, on both sides of the root.
* `clock_le`, `tail_step`, `pot_mean`: the variance between two states is bounded by potentials with mean at most 16.
* `floor`: `σ₁²` times the expected squared jump is at most 16 times the mean number of datum-gradients.
* `sel_rev`, `pos_rev`, `cost`, `chain_floor`: the chain of the positions is reversible, and the bound for the cost of an
  effective sample.
* `window_floor`, `tree_floor`: `prop:orbit-floor` for multinomial windows and for doubling trees, `treeA_doubling` for the
  algorithm.
* `gauss_tree`: the ray tracer with mini-batch kicks on `N(0, I_D)`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

namespace RTS.TextAdjFloor

/-! ### The noise -/

/-- Independent standard normal variables, one for each edge of the path. -/
noncomputable def NN : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure NN := by unfold NN; infer_instance

/-- Replacing one coordinate by an independent copy preserves the law. -/
theorem update_law (i : ℕ) :
    MeasurePreserving (fun p : (ℕ → ℝ) × ℝ => Function.update p.1 i p.2) (NN.prod (gaussianReal 0 1)) NN := by
  have m : Measurable fun p : (ℕ → ℝ) × ℝ => Function.update p.1 i p.2 := measurable_update'
  refine ⟨m, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply m (MeasurableSet.pi s.countable_toSet ht)]
  by_cases hi : i ∈ s
  · have e : (fun p : (ℕ → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' (Set.pi s t) = (Set.pi (s.erase i) t) ×ˢ (t i) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, mem_coe, Set.mem_prod, mem_erase]
      constructor
      · intro h
        refine ⟨fun j hj => ?_, by simpa using h i hi⟩
        have := h j hj.2
        rwa [Function.update_of_ne hj.1] at this
      · rintro ⟨h1, h2⟩ j hj
        rcases eq_or_ne j i with rfl | hne
        · simpa using h2
        · rw [Function.update_of_ne hne]; exact h1 j ⟨hne, hj⟩
    rw [e, Measure.prod_prod, NN, Measure.infinitePi_pi _ (fun j hj => ht j (mem_of_mem_erase hj)), prod_erase_mul _ _ hi]
  · have e : (fun p : (ℕ → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' (Set.pi s t) = (Set.pi s t) ×ˢ Set.univ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, mem_coe, Set.mem_prod, Set.mem_univ, and_true]
      refine forall₂_congr fun j hj => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    rw [e, Measure.prod_prod, NN, Measure.infinitePi_pi _ ht, measure_univ, mul_one]

theorem split (i : ℕ) {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ, F ξ ∂NN = ∫⁻ ξ, ∫⁻ t, F (Function.update ξ i t) ∂gaussianReal 0 1 ∂NN := by
  rw [← (update_law i).lintegral_comp hF]
  exact lintegral_prod _ (hF.comp (update_law i).measurable).aemeasurable

/-- The reflection `t ↦ -t - a` with the weight `exp(-(a t + a²/2))` preserves the standard normal law. -/
theorem gauss_flip (a : ℝ) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ t, G (-t - a) * ENNReal.ofReal (exp (-(a * t + a ^ 2 / 2))) ∂gaussianReal 0 1 = ∫⁻ t, G t ∂gaussianReal 0 1 := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hG,
    ← lintegral_sub_left_eq_self (fun t => (gaussianPDF 0 1 * G) t) (-a)]
  refine lintegral_congr fun t => ?_
  simp only [Pi.mul_apply, gaussianPDF]
  rw [show -a - t = -t - a by ring, mul_left_comm, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), mul_comm]
  congr 2
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← exp_add]; congr 2; ring

theorem flip_one (i : ℕ) (a : ℝ) {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ, F (Function.update ξ i (-ξ i - a)) * ENNReal.ofReal (exp (-(a * ξ i + a ^ 2 / 2))) ∂NN = ∫⁻ ξ, F ξ ∂NN := by
  have m : Measurable fun ξ : ℕ → ℝ => F (Function.update ξ i (-ξ i - a)) := by
    have : Measurable fun ξ : ℕ → ℝ => ((ξ, -ξ i - a) : (ℕ → ℝ) × ℝ) := by fun_prop
    exact hF.comp (measurable_update'.comp this)
  rw [split i (by fun_prop), split i hF]
  refine lintegral_congr fun ξ => ?_
  simp only [Function.update_self, Function.update_idem]
  exact gauss_flip a (hF.comp (measurable_update ξ))

/-- The noise seen from state `i`: the variables of the first `i` edges are reflected. -/
def fl (s : ℕ → ℝ) (i : ℕ) (ξ : ℕ → ℝ) : ℕ → ℝ := fun r => if r < i then -ξ r - s r else ξ r

/-- The noise in the log weight of state `i`, with its penalty: `∑_{r<i} (s_r ξ_r + s_r²/2)`. -/
noncomputable def lam (s ξ : ℕ → ℝ) (i : ℕ) : ℝ := ∑ r ∈ range i, (s r * ξ r + s r ^ 2 / 2)

theorem fl_fl (s : ℕ → ℝ) (i : ℕ) (ξ : ℕ → ℝ) : fl s i (fl s i ξ) = ξ := by
  funext r; simp only [fl]; split_ifs <;> ring

theorem measurable_fl (s : ℕ → ℝ) (i : ℕ) : Measurable (fl s i) := by
  refine Measurable.of_eval fun r => ?_
  simp only [fl]; split_ifs <;> fun_prop

theorem measurable_lam (s : ℕ → ℝ) (i : ℕ) : Measurable fun ξ => lam s ξ i := by unfold lam; fun_prop

/-- **Change of the root.** The factor `exp(-lam)` turns the law of the noise into the law seen from state `i`. -/
theorem flip_law (s : ℕ → ℝ) (i : ℕ) {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ, F (fl s i ξ) * ENNReal.ofReal (exp (-lam s ξ i)) ∂NN = ∫⁻ ξ, F ξ ∂NN := by
  induction i generalizing F with
  | zero =>
    have : fl s 0 = id := by funext ξ r; simp [fl]
    simp [this, lam]
  | succ i ih =>
    have m : Measurable fun ξ : ℕ → ℝ => F (Function.update ξ i (-ξ i - s i)) := by
      have : Measurable fun ξ : ℕ → ℝ => ((ξ, -ξ i - s i) : (ℕ → ℝ) × ℝ) := by fun_prop
      exact hF.comp (measurable_update'.comp this)
    have k := ih (F := fun ξ => F (Function.update ξ i (-ξ i - s i)) * ENNReal.ofReal (exp (-(s i * ξ i + s i ^ 2 / 2))))
        (by fun_prop)
    rw [← flip_one i (s i) hF, ← k]
    refine lintegral_congr fun ξ => ?_
    have h : fl s i ξ i = ξ i := by simp [fl]
    have e : Function.update (fl s i ξ) i (-fl s i ξ i - s i) = fl s (i + 1) ξ := by
      funext r
      rcases eq_or_ne r i with rfl | hne
      · rw [Function.update_self, h]; simp [fl]
      · rw [Function.update_of_ne hne]
        have : r < i ↔ r < i + 1 := by omega
        simp only [fl, this]
    rw [e, h, mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    congr 3
    rw [lam, sum_range_succ, ← lam]; ring

/-! ### Potentials for the distance of two states -/

/-- The largest value of `∑_{r=i}^{j-1} -(4 s_r ξ_r + s_r²)` over `i ≤ j ≤ i + k`. -/
noncomputable def Rp (s ξ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, i => max 0 (-(4 * s i * ξ i + s i ^ 2) + Rp s ξ k (i + 1))

/-- The largest value of `∑_{r=i}^{j-1} (4 s_r ξ_r + 3 s_r²)` over `i ≤ j`. -/
noncomputable def Lp (s ξ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => max 0 (4 * s j * ξ j + 3 * s j ^ 2 + Lp s ξ j)

/-- `Lp` in the reflected noise. -/
noncomputable def Gp (s ξ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => max 0 (-(4 * s j * ξ j + s j ^ 2) + Gp s ξ j)

theorem Rp_nonneg (s ξ : ℕ → ℝ) : ∀ k i, 0 ≤ Rp s ξ k i
  | 0, _ => le_rfl
  | _ + 1, _ => le_max_left _ _

theorem Lp_nonneg (s ξ : ℕ → ℝ) : ∀ j, 0 ≤ Lp s ξ j
  | 0 => le_rfl
  | _ + 1 => le_max_left _ _

theorem Gp_nonneg (s ξ : ℕ → ℝ) : ∀ j, 0 ≤ Gp s ξ j
  | 0 => le_rfl
  | _ + 1 => le_max_left _ _

theorem Rp_congr (s : ℕ → ℝ) {ξ η : ℕ → ℝ} : ∀ k i, (∀ r, i ≤ r → ξ r = η r) → Rp s ξ k i = Rp s η k i
  | 0, _, _ => rfl
  | k + 1, i, h => by rw [Rp, Rp, h i le_rfl, Rp_congr s k (i + 1) fun r hr => h r (by omega)]

theorem Gp_congr (s : ℕ → ℝ) {ξ η : ℕ → ℝ} : ∀ j, (∀ r, r < j → ξ r = η r) → Gp s ξ j = Gp s η j
  | 0, _ => rfl
  | j + 1, h => by rw [Gp, Gp, h j (by omega), Gp_congr s j fun r hr => h r (by omega)]

theorem Lp_eq (s ξ : ℕ → ℝ) : ∀ j, Lp s ξ j = Gp s (fl s j ξ) j
  | 0 => rfl
  | j + 1 => by
    have h : Gp s (fl s (j + 1) ξ) j = Gp s (fl s j ξ) j := Gp_congr s j fun r hr => by
      simp only [fl, hr, if_true, show r < j + 1 by omega]
    rw [Lp, Gp, h, ← Lp_eq s ξ j]
    congr 2
    simp only [fl, show j < j + 1 by omega, if_true]; ring

theorem Rp_ge (s ξ : ℕ → ℝ) : ∀ k i j, i ≤ j → j ≤ i + k → ∑ r ∈ Ico i j, -(4 * s r * ξ r + s r ^ 2) ≤ Rp s ξ k i
  | 0, i, j, h1, h2 => by
    have : i = j := by omega
    simp [this, Rp]
  | k + 1, i, j, h1, h2 => by
    rcases h1.eq_or_lt with rfl | h
    · simpa using Rp_nonneg s ξ (k + 1) i
    · rw [sum_eq_sum_Ico_succ_bot h, Rp]
      exact le_max_of_le_right (by gcongr; exact Rp_ge s ξ k (i + 1) j h (by omega))

theorem Lp_ge (s ξ : ℕ → ℝ) (i : ℕ) : ∀ j, i ≤ j → ∑ r ∈ Ico i j, (4 * s r * ξ r + 3 * s r ^ 2) ≤ Lp s ξ j
  | 0, h => by
    have : i = 0 := by omega
    simp [this, Lp]
  | j + 1, h => by
    rcases h.eq_or_lt with rfl | h
    · simpa using Lp_nonneg s ξ (j + 1)
    · rw [sum_Ico_succ_top (by omega), Lp, add_comm]
      exact le_max_of_le_right (by gcongr; exact Lp_ge s ξ i j (by omega))

/-- The potential of state `i` in a path with `K` edges. -/
noncomputable def pot (s ξ : ℕ → ℝ) (K i : ℕ) : ℝ := Rp s ξ (K - i) i + Lp s ξ i

theorem pot_nonneg (s ξ : ℕ → ℝ) (K i : ℕ) : 0 ≤ pot s ξ K i := add_nonneg (Rp_nonneg _ _ _ _) (Lp_nonneg _ _ _)

/-- The clock between two states is at most the mean of their potentials. -/
theorem clock_le (s ξ : ℕ → ℝ) {K i j : ℕ} (h : i ≤ j) (hK : j ≤ K) :
    2 * ∑ r ∈ Ico i j, s r ^ 2 ≤ pot s ξ K i + pot s ξ K j := by
  have a := Rp_ge s ξ (K - i) i j h (by omega)
  have b := Lp_ge s ξ i j h
  have c := Lp_nonneg s ξ i
  have d := Rp_nonneg s ξ (K - j) j
  have e : 2 * ∑ r ∈ Ico i j, s r ^ 2 = ∑ r ∈ Ico i j, -(4 * s r * ξ r + s r ^ 2) + ∑ r ∈ Ico i j,
      (4 * s r * ξ r + 3 * s r ^ 2) := by
    rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun r _ => by ring
  rw [e, pot, pot]; linarith

theorem measurable_Rp {Ω : Type*} [MeasurableSpace Ω] {s : ℕ → Ω → ℝ} (hs : ∀ r, Measurable (s r)) :
    ∀ k i, Measurable fun p : Ω × (ℕ → ℝ) => Rp (fun r => s r p.1) p.2 k i
  | 0, _ => measurable_const
  | k + 1, i => by
    have := measurable_Rp hs k (i + 1)
    have := hs i
    simp only [Rp]; fun_prop

theorem measurable_Gp {Ω : Type*} [MeasurableSpace Ω] {s : ℕ → Ω → ℝ} (hs : ∀ r, Measurable (s r)) :
    ∀ j, Measurable fun p : Ω × (ℕ → ℝ) => Gp (fun r => s r p.1) p.2 j
  | 0 => measurable_const
  | j + 1 => by
    have := measurable_Gp hs j
    have := hs j
    simp only [Gp]; fun_prop

theorem measurable_Lp {Ω : Type*} [MeasurableSpace Ω] {s : ℕ → Ω → ℝ} (hs : ∀ r, Measurable (s r)) :
    ∀ j, Measurable fun p : Ω × (ℕ → ℝ) => Lp (fun r => s r p.1) p.2 j
  | 0 => measurable_const
  | j + 1 => by
    have := measurable_Lp hs j
    have := hs j
    simp only [Lp]; fun_prop

/-- **One step of the reflected walk.** The tail `P(W ≥ x) ≤ e^{-x/8}` is preserved by `W ↦ max {0, W - 4 a ξ_r - a²}` if
`W` does not depend on `ξ_r`. -/
theorem tail_step {W : (ℕ → ℝ) → ℝ} (mW : Measurable W) (r : ℕ) (a : ℝ) (hr : ∀ ξ t, W (Function.update ξ r t) = W ξ)
    (h : ∀ x : ℝ, NN {ξ | x ≤ W ξ} ≤ ENNReal.ofReal (exp (-x / 8))) (x : ℝ) :
    NN {ξ | x ≤ max 0 (-(4 * a * ξ r + a ^ 2) + W ξ)} ≤ ENNReal.ofReal (exp (-x / 8)) := by
  rcases le_or_gt x 0 with x0 | x0
  · exact prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_exp (by linarith)))
  have e : {ξ | x ≤ max 0 (-(4 * a * ξ r + a ^ 2) + W ξ)} = {ξ | x + 4 * a * ξ r + a ^ 2 ≤ W ξ} := by
    ext ξ; simp only [Set.mem_setOf_eq, le_max_iff, not_le.mpr x0, false_or]
    constructor <;> intro h <;> linarith
  have ms : MeasurableSet {ξ : ℕ → ℝ | x + 4 * a * ξ r + a ^ 2 ≤ W ξ} := measurableSet_le (by fun_prop) mW
  have ms2 : MeasurableSet {p : (ℕ → ℝ) × ℝ | x + 4 * a * p.2 + a ^ 2 ≤ W p.1} := measurableSet_le (by fun_prop) (by fun_prop)
  rw [e, ← lintegral_indicator_one ms, split r (measurable_one.indicator ms)]
  have e2 : ∀ ξ t, {ξ : ℕ → ℝ | x + 4 * a * ξ r + a ^ 2 ≤ W ξ}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (Function.update ξ r t) =
      {p : (ℕ → ℝ) × ℝ | x + 4 * a * p.2 + a ^ 2 ≤ W p.1}.indicator 1 (ξ, t) := fun ξ t => by
    simp only [Set.indicator, Set.mem_setOf_eq, Function.update_self, hr, Pi.one_apply]
  simp only [e2]
  rw [lintegral_lintegral_swap (f := fun ξ t => {p : (ℕ → ℝ) × ℝ | x + 4 * a * p.2 + a ^ 2 ≤ W p.1}.indicator 1 (ξ, t))
    (measurable_one.indicator ms2).aemeasurable]
  calc ∫⁻ t, ∫⁻ ξ, {p : (ℕ → ℝ) × ℝ | x + 4 * a * p.2 + a ^ 2 ≤ W p.1}.indicator 1 (ξ, t) ∂NN ∂gaussianReal 0 1
      ≤ ∫⁻ t, ENNReal.ofReal (exp (-(x + 4 * a * t + a ^ 2) / 8)) ∂gaussianReal 0 1 := by
        refine lintegral_mono fun t => ?_
        refine le_trans (le_of_eq ?_) (h (x + 4 * a * t + a ^ 2))
        rw [← lintegral_indicator_one (measurableSet_le measurable_const mW)]
        rfl
    _ = ENNReal.ofReal (exp (-x / 8)) := by
        have m := mgf_gaussianReal (p := gaussianReal 0 1) (X := id) (μ := 0) (v := 1) HasLaw.id (-(a / 2))
        have i : Integrable (fun t : ℝ => exp (-(a / 2) * t)) (gaussianReal 0 1) := integrable_exp_mul_gaussianReal _
        have e3 : ∀ t : ℝ, exp (-(x + 4 * a * t + a ^ 2) / 8) = exp (-x / 8 - a ^ 2 / 8) * exp (-(a / 2) * t) := fun t => by
          rw [← exp_add]; congr 1; ring
        simp only [mgf, id, zero_mul, zero_add, NNReal.coe_one, one_mul] at m
        rw [← ofReal_integral_eq_lintegral_ofReal (by simp only [e3]; exact i.const_mul _) (.of_forall fun t => (exp_pos _).le)]
        simp only [e3]
        rw [integral_const_mul, m, ← exp_add]; congr 2; ring

theorem tail_zero (x : ℝ) : NN {ξ | x ≤ (0 : ℝ)} ≤ ENNReal.ofReal (exp (-x / 8)) := by
  rcases le_or_gt x 0 with x0 | x0
  · exact prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_exp (by linarith)))
  · simp [not_le.mpr x0]

theorem Rp_meas (s : ℕ → ℝ) (k i : ℕ) : Measurable fun ξ => Rp s ξ k i :=
  (measurable_Rp (Ω := Unit) (s := fun r _ => s r) (fun _ => measurable_const) k i).comp
      (measurable_const (a := ()).prodMk measurable_id)

theorem Gp_meas (s : ℕ → ℝ) (j : ℕ) : Measurable fun ξ => Gp s ξ j :=
  (measurable_Gp (Ω := Unit) (s := fun r _ => s r) (fun _ => measurable_const) j).comp
      (measurable_const (a := ()).prodMk measurable_id)

theorem Rp_tail (s : ℕ → ℝ) : ∀ k i (x : ℝ), NN {ξ | x ≤ Rp s ξ k i} ≤ ENNReal.ofReal (exp (-x / 8))
  | 0, _, x => tail_zero x
  | k + 1, i, x => tail_step (W := fun ξ => Rp s ξ k (i + 1)) (Rp_meas s k (i + 1)) i (s i)
      (fun ξ t => Rp_congr s k (i + 1) fun r hr => Function.update_of_ne (by omega) _ _) (Rp_tail s k (i + 1)) x

theorem Gp_tail (s : ℕ → ℝ) : ∀ j (x : ℝ), NN {ξ | x ≤ Gp s ξ j} ≤ ENNReal.ofReal (exp (-x / 8))
  | 0, x => tail_zero x
  | j + 1, x => tail_step (W := fun ξ => Gp s ξ j) (Gp_meas s j) j (s j)
      (fun ξ t => Gp_congr s j fun r hr => Function.update_of_ne (by omega) _ _) (Gp_tail s j) x

/-- A tail `e^{-x/8}` gives a mean of at most `8`. -/
theorem mean_le {W : (ℕ → ℝ) → ℝ} (mW : Measurable W) (W0 : ∀ ξ, 0 ≤ W ξ)
    (h : ∀ x : ℝ, NN {ξ | x ≤ W ξ} ≤ ENNReal.ofReal (exp (-x / 8))) : ∫⁻ ξ, ENNReal.ofReal (W ξ) ∂NN ≤ 8 := by
  rw [lintegral_eq_lintegral_meas_le NN (.of_forall W0) mW.aemeasurable]
  refine (lintegral_mono fun x => h x).trans ?_
  have i := integrableOn_exp_mul_Ioi (a := -(1 / 8)) (by norm_num) 0
  have e : ∀ x : ℝ, exp (-x / 8) = exp (-(1 / 8) * x) := fun x => by congr 1; ring
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun t => (exp_pos _).le), integral_exp_mul_Ioi (by norm_num) 0]
  rw [show ((8 : ℝ≥0∞)) = ENNReal.ofReal 8 by simp]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- **The mean potential of a state**, seen from that state, is at most `16` for every sequence of noise levels. -/
theorem pot_mean (s : ℕ → ℝ) (K i : ℕ) :
    ∫⁻ ξ, ENNReal.ofReal (exp (-lam s ξ i)) * ENNReal.ofReal (pot s ξ K i) ∂NN ≤ 16 := by
  have e : ∀ ξ, ENNReal.ofReal (exp (-lam s ξ i)) * ENNReal.ofReal (pot s ξ K i) =
      (fun η => ENNReal.ofReal (Rp s η (K - i) i) + ENNReal.ofReal (Gp s η i)) (fl s i ξ) * ENNReal.ofReal (exp (-lam s ξ i)) :=
          fun ξ => by
    have h : Rp s (fl s i ξ) (K - i) i = Rp s ξ (K - i) i := Rp_congr s _ i fun r hr => by simp [fl, not_lt.mpr hr]
    simp only
    rw [h, ← Lp_eq, mul_comm, pot, ENNReal.ofReal_add (Rp_nonneg _ _ _ _) (Lp_nonneg _ _ _)]
  have m1 := Rp_meas s (K - i) i
  have m2 := Gp_meas s i
  rw [lintegral_congr e, flip_law s i (F := fun η => ENNReal.ofReal (Rp s η (K - i) i) + ENNReal.ofReal (Gp s η i))
      (by fun_prop),
    lintegral_add_left (by fun_prop)]
  calc _ ≤ (8 : ℝ≥0∞) + 8 := add_le_add (mean_le m1 (fun ξ => Rp_nonneg _ _ _ _) (Rp_tail s _ _))
        (mean_le m2 (fun ξ => Gp_nonneg _ _ _) (Gp_tail s _))
    _ = 16 := by norm_num

theorem weight_mean (s : ℕ → ℝ) (i : ℕ) : ∫⁻ ξ, ENNReal.ofReal (exp (-lam s ξ i)) ∂NN = 1 := by
  have := flip_law s i (F := fun _ => 1) measurable_const
  simpa using this

/-! ### The path with noisy weights -/

section Path

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem measurable_fl2 {s : ℕ → Ω → ℝ} (hs : ∀ r, Measurable (s r)) (i : ℕ) :
    Measurable fun b : Ω × (ℕ → ℝ) => fl (fun r => s r b.1) i b.2 := by
  refine Measurable.of_eval fun r => ?_
  have := hs r
  simp only [fl]; split_ifs <;> fun_prop

/-- The change of the root from the left end to state `i`, on the path and on the noise of its edges. -/
def TN (T : ι → Ω ≃ᵐ Ω) {s : ℕ → Ω → ℝ} (hs : ∀ r, Measurable (s r)) (p : ι → ℕ) (i : ι) : Ω × (ℕ → ℝ) ≃ᵐ Ω × (ℕ → ℝ) where
  toFun b := (T i b.1, fl (fun r => s r b.1) (p i) b.2)
  invFun c := ((T i).symm c.1, fl (fun r => s r ((T i).symm c.1)) (p i) c.2)
  left_inv b := by simp [fl_fl]
  right_inv c := by simp [fl_fl]
  measurable_toFun := ((T i).measurable.comp measurable_fst).prodMk (measurable_fl2 hs (p i))
  measurable_invFun := by
    have h := (measurable_fl2 hs (p i)).comp (((T i).symm.measurable.comp measurable_fst).prodMk
      (measurable_snd (α := Ω) (β := ℕ → ℝ)))
    exact ((T i).symm.measurable.comp measurable_fst).prodMk h

/-- The noisy weight of state `i`: the exact weight times `exp(-∑_{r<p i} (s_r ξ_r + s_r²/2))`. -/
noncomputable def wN (ν : ι → Ω → ℝ) (s : ℕ → Ω → ℝ) (p : ι → ℕ) (i : ι) (b : Ω × (ℕ → ℝ)) : ℝ :=
  ν i b.1 * exp (-lam (fun r => s r b.1) b.2 (p i))

theorem measurable_lam2 {s : ℕ → Ω → ℝ} (hs : ∀ r, Measurable (s r)) (i : ℕ) :
    Measurable fun b : Ω × (ℕ → ℝ) => lam (fun r => s r b.1) b.2 i := by
  unfold lam; fun_prop

/-- Seen from the root `a` with fresh noise `η`, the noise in the log weight grows by `∑ (s_r η_r + s_r²/2)` over the edges
between `a` and `c`, on both sides of the root. -/
theorem lam_fl (s η : ℕ → ℝ) (a c : ℕ) :
    lam s (fl s a η) c - lam s (fl s a η) a = ∑ r ∈ Ico (min a c) (max a c), (s r * η r + s r ^ 2 / 2) := by
  rcases le_total a c with h | h
  · rw [min_eq_left h, max_eq_right h, lam, lam, ← sum_range_add_sum_Ico _ h, add_sub_cancel_left]
    refine sum_congr rfl fun r hr => ?_
    rw [fl, if_neg (by have := (mem_Ico.1 hr).1; omega)]
  · rw [min_eq_right h, max_eq_left h, lam, lam, ← sum_range_add_sum_Ico _ h, sub_add_cancel_left, ← sum_neg_distrib]
    refine sum_congr rfl fun r hr => ?_
    rw [fl, if_pos (mem_Ico.1 hr).2]; ring

/-- **The rule at the root.** In a path with root `i` and fresh noise `z.2`, the noisy weight of state `j` relative to the
root is the exact relative weight times `exp(-∑ (s_r ξ_r + s_r²/2))` over the edges between `i` and `j`. Every edge is
tested from the side of the root, and half the variance is subtracted in both directions. -/
theorem outward (ν : ι → Ω → ℝ) (T : ι → Ω ≃ᵐ Ω) {s : ℕ → Ω → ℝ} (hs : ∀ r, Measurable (s r)) (p : ι → ℕ) (i j : ι)
    (z : Ω × (ℕ → ℝ)) :
    wN ν s p j ((TN T hs p i).symm z) / wN ν s p i ((TN T hs p i).symm z) =
      ν j ((T i).symm z.1) / ν i ((T i).symm z.1) *
        exp (-∑ r ∈ Ico (min (p i) (p j)) (max (p i) (p j)), (s r ((T i).symm z.1) * z.2 r + s r ((T i).symm z.1) ^ 2 / 2)) := by
  have e : (TN T hs p i).symm z = ((T i).symm z.1, fl (fun r => s r ((T i).symm z.1)) (p i) z.2) := rfl
  rw [e, wN, wN, ← lam_fl, mul_div_mul_comm, ← exp_sub]
  congr 2; ring

/-- **The noisy weights are exact.** The path with its noise is an orbit, so that windows and doubling trees with the noisy
weights preserve the law. -/
theorem noisy_orbit [Fintype ι] [Nonempty ι] [SFinite P] {T : ι → Ω ≃ᵐ Ω} {ν : ι → Ω → ℝ} (h : Orbit P T ν) {s : ℕ → Ω → ℝ}
    (hs : ∀ r, Measurable (s r)) (p : ι → ℕ) : Orbit (P.prod NN) (TN T hs p) (wN ν s p) where
  meas i := by
    have := h.meas i
    have := measurable_lam2 hs (p i)
    unfold wN; fun_prop
  pos i b := mul_pos (h.pos i _) (exp_pos _)
  cov i g hg := by
    have m1 := h.meas i
    have m2 := measurable_lam2 hs (p i)
    have m : Measurable fun b : Ω × (ℕ → ℝ) => g (TN T hs p i b) * ENNReal.ofReal (wN ν s p i b) := by
      refine (hg.comp (TN T hs p i).measurable).mul (Measurable.ennreal_ofReal ?_)
      unfold wN; fun_prop
    rw [lintegral_prod _ m.aemeasurable]
    have e : ∀ q, ∫⁻ ξ, g (TN T hs p i (q, ξ)) * ENNReal.ofReal (wN ν s p i (q, ξ)) ∂NN =
        ∫⁻ ξ, g (T i q, ξ) * ENNReal.ofReal (ν i q) ∂NN := fun q => by
      have mq : Measurable fun ξ : ℕ → ℝ => g (T i q, ξ) := hg.comp (measurable_const.prodMk measurable_id)
      rw [← flip_law (fun r => s r q) (p i) (F := fun ξ => g (T i q, ξ) * ENNReal.ofReal (ν i q)) (by fun_prop)]
      refine lintegral_congr fun ξ => ?_
      rw [wN, ENNReal.ofReal_mul (h.pos i q).le, ← mul_assoc]; rfl
    simp only [e]
    have m3 : Measurable fun b : Ω × (ℕ → ℝ) => g (T i b.1, b.2) * ENNReal.ofReal (ν i b.1) :=
      (hg.comp (((T i).measurable.comp measurable_fst).prodMk measurable_snd)).mul (by fun_prop)
    rw [lintegral_lintegral_swap (f := fun q ξ => g (T i q, ξ) * ENNReal.ofReal (ν i q)) m3.aemeasurable,
        lintegral_prod_symm' _ hg]
    exact lintegral_congr fun ξ => h.cov i (fun q => g (q, ξ)) (hg.comp (measurable_id.prodMk measurable_const))

end Path

/-! ### The squared jump of a selection -/

/-- A selection that preserves the weights moves mass between states of potentials `u i`. -/
theorem flow_le {ι : Type*} [Fintype ι] {μ : ι → ℝ} (μ0 : ∀ i, 0 ≤ μ i) {A : ι → ι → ℝ} (A0 : ∀ i j, 0 ≤ A i j)
    (A1 : ∀ i, ∑ j, A i j = 1) (st : ∀ j, ∑ i, μ i * A i j = μ j) {d : ι → ι → ℝ} {v : ι → ℝ}
    (h : ∀ i j, A i j ≠ 0 → d i j ≤ (v i + v j) / 2) : ∑ i, ∑ j, μ i * A i j * d i j ≤ ∑ i, μ i * v i := by
  have a : ∀ i j, μ i * A i j * d i j ≤ (μ i * A i j * v i + μ i * A i j * v j) / 2 := fun i j => by
    rcases eq_or_ne (A i j) 0 with e | e
    · simp [e]
    · have := mul_le_mul_of_nonneg_left (h i j e) (mul_nonneg (μ0 i) (A0 i j))
      linarith
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => a i j).trans (le_of_eq ?_)
  have e1 : ∑ i, ∑ j, μ i * A i j * v i = ∑ i, μ i * v i := sum_congr rfl fun i _ => by
    rw [← sum_mul, ← mul_sum, A1, mul_one]
  have e2 : ∑ i, ∑ j, μ i * A i j * v j = ∑ i, μ i * v i := by
    rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [← sum_mul, st]
  simp only [← sum_div, sum_add_distrib]
  rw [e1, e2]; ring

/-- The distance of two states of the path, from the noise levels and the batch sizes of the edges between them. -/
theorem dist_le {F : Type*} [SeminormedAddCommGroup F] {σ2 : ℝ} (σ0 : 0 ≤ σ2) {y : ℕ → F} {s B : ℕ → ℝ} {K : ℕ}
    (B0 : ∀ r, 0 ≤ B r) (e : ∀ r, r < K → σ2 * ‖y (r + 1) - y r‖ ^ 2 ≤ s r ^ 2 * B r) {i j : ℕ} (h : i ≤ j) (hK : j ≤ K) :
    σ2 * ‖y j - y i‖ ^ 2 ≤ (∑ r ∈ Ico i j, s r ^ 2) * ∑ r ∈ Ico i j, B r := by
  have a : ‖y j - y i‖ ≤ ∑ r ∈ Ico i j, ‖y (r + 1) - y r‖ := by
    have := dist_le_Ico_sum_dist y h
    simpa only [dist_eq_norm, norm_sub_rev] using this
  have b : ∀ r ∈ Ico i j, √σ2 * ‖y (r + 1) - y r‖ ≤ |s r| * √(B r) := fun r hr => by
    have := e r (by have := mem_Ico.mp hr; omega)
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, mul_pow, sq_sqrt σ0, sq_sqrt (B0 r), sq_abs]; exact this
  have c : √σ2 * ‖y j - y i‖ ≤ ∑ r ∈ Ico i j, |s r| * √(B r) := by
    refine (mul_le_mul_of_nonneg_left a (sqrt_nonneg _)).trans ?_
    rw [mul_sum]; exact sum_le_sum b
  calc σ2 * ‖y j - y i‖ ^ 2 = (√σ2 * ‖y j - y i‖) ^ 2 := by rw [mul_pow, sq_sqrt σ0]
    _ ≤ (∑ r ∈ Ico i j, |s r| * √(B r)) ^ 2 := by gcongr
    _ ≤ (∑ r ∈ Ico i j, |s r| ^ 2) * ∑ r ∈ Ico i j, √(B r) ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by congr 1 <;> exact sum_congr rfl fun r _ => by simp [sq_sqrt (B0 r)]

section Floor

variable {Ω ι F : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [Nonempty ι] [NormedAddCommGroup F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {T : ι → Ω ≃ᵐ Ω} {ν : ι → Ω → ℝ} {X : Ω → F} {p : ι → ℕ} {K : ℕ}
  {s B : ℕ → Ω → ℝ} {σ2 : ℝ} {y : ℕ → Ω → F}

/-- The states `y 0, …, y K` of a path and its edges: edge `r` is tested with the noise level `s r` at the cost of `B r`
datum-gradients, and `σ₁² |y_{r+1} - y_r|² ≤ s_r² B_r`. The levels and batch sizes are functions of the path. State `i` of
the orbit is `y (p i)`. -/
structure Edges (T : ι → Ω ≃ᵐ Ω) (X : Ω → F) (p : ι → ℕ) (K : ℕ) (s B : ℕ → Ω → ℝ) (σ2 : ℝ) (y : ℕ → Ω → F) : Prop where
  le : ∀ i, p i ≤ K
  ms : ∀ r, Measurable (s r)
  mB : ∀ r, Measurable (B r)
  B0 : ∀ r q, 0 ≤ B r q
  mX : Measurable X
  state : ∀ i q, X (T i q) = y (p i) q
  edge : ∀ q r, r < K → σ2 * ‖y (r + 1) q - y r q‖ ^ 2 ≤ s r q ^ 2 * B r q

/-- The datum-gradients of the edges between two positions. -/
def btw (B : ℕ → ℝ) (i j : ℕ) : ℝ := ∑ r ∈ Ico (min i j) (max i j), B r

theorem btw_comm (B : ℕ → ℝ) (i j : ℕ) : btw B i j = btw B j i := by rw [btw, btw, min_comm, max_comm]

theorem root_avg (h : Orbit P T ν) (i : ι) {H : Ω → ℝ≥0∞} (mH : Measurable H) :
    ∫⁻ z, H ((T i).symm z) ∂P = ∫⁻ b, H b * ENNReal.ofReal (ν i b) ∂P := by
  rw [← h.cov i (fun z => H ((T i).symm z)) (mH.comp (T i).symm.measurable)]
  simp only [MeasurableEquiv.symm_apply_apply]

/-- **The squared jump per datum-gradient.** A window or tree is a selection `A` among the states of the path that preserves
the noisy weights. The root `i` has a uniform position, and `C i` is the cost of the edges among which root `i` selects. The
expected squared jump times `σ₁²` is at most `16` times the expected cost, whatever the length of the path, the batch sizes
and the selection are. -/
theorem floor [SFinite P] (h : Orbit P T ν) (D : Edges T X p K s B σ2 y) (σ0 : 0 ≤ σ2) {A : Ω × (ℕ → ℝ) → ι → ι → ℝ}
    (mA : ∀ i j, Measurable fun b => A b i j) (A0 : ∀ b i j, 0 ≤ A b i j) (A1 : ∀ b i, ∑ j, A b i j = 1)
    (st : ∀ b j, ∑ i, wN ν s p i b * A b i j = wN ν s p j b) {C : ι → Ω → ℝ} (mC : ∀ i, Measurable (C i)) (C0 : ∀ i q, 0 ≤ C i q)
    (hC : ∀ b i j, A b i j ≠ 0 → C i b.1 = C j b.1 ∧ btw (fun r => B r b.1) (p i) (p j) ≤ C i b.1) :
    ∑ i, ∫⁻ z, ∑ j, ENNReal.ofReal (A ((TN T D.ms p i).symm z) i j) *
        ENNReal.ofReal (σ2 * ‖X (TN T D.ms p j ((TN T D.ms p i).symm z)).1 - X z.1‖ ^ 2) ∂(P.prod NN) ≤
      16 * ∑ i, ∫⁻ z, ENNReal.ofReal (C i ((TN T D.ms p i).symm z).1) ∂(P.prod NN) := by
  have O := noisy_orbit h D.ms p
  have mX := D.mX
  have mw := O.meas
  let d : Ω × (ℕ → ℝ) → ι → ι → ℝ := fun b i j => σ2 * ‖X (T j b.1) - X (T i b.1)‖ ^ 2
  have d0 : ∀ b i j, 0 ≤ d b i j := fun b i j => mul_nonneg σ0 (sq_nonneg _)
  have md : ∀ i j, Measurable fun b => d b i j := fun i j => by
    have mf : Measurable (Prod.fst : Ω × (ℕ → ℝ) → Ω) := measurable_fst
    have a1 : Measurable fun b : Ω × (ℕ → ℝ) => X (T i b.1) := mX.comp ((T i).measurable.comp mf)
    have a2 : Measurable fun b : Ω × (ℕ → ℝ) => X (T j b.1) := mX.comp ((T j).measurable.comp mf)
    exact measurable_const.mul ((a2.sub a1).norm.pow_const 2)
  let v : Ω × (ℕ → ℝ) → ι → ℝ := fun b i => C i b.1 * pot (fun r => s r b.1) b.2 K (p i)
  have v0 : ∀ b i, 0 ≤ v b i := fun b i => mul_nonneg (C0 _ _) (pot_nonneg _ _ _ _)
  have mv : ∀ i, Measurable fun b => v b i := fun i => by
    have a1 := measurable_Rp D.ms (K - p i) (p i)
    have a2 := measurable_Lp D.ms (p i)
    exact ((mC i).comp measurable_fst).mul (a1.add a2)
  -- the averages over the uniform root
  have e1 : ∀ i, ∫⁻ z, ∑ j, ENNReal.ofReal (A ((TN T D.ms p i).symm z) i j) *
        ENNReal.ofReal (σ2 * ‖X (TN T D.ms p j ((TN T D.ms p i).symm z)).1 - X z.1‖ ^ 2) ∂(P.prod NN) =
      ∫⁻ b, ENNReal.ofReal (∑ j, wN ν s p i b * A b i j * d b i j) ∂(P.prod NN) := fun i => by
    have m : Measurable fun b => ∑ j, ENNReal.ofReal (A b i j) * ENNReal.ofReal (d b i j) :=
      Finset.measurable_fun_sum _ fun j _ => (mA i j).ennreal_ofReal.mul (md i j).ennreal_ofReal
    refine Eq.trans (lintegral_congr fun z => ?_) ((root_avg O i m).trans (lintegral_congr fun b => ?_))
    · refine sum_congr rfl fun j _ => ?_
      have : X z.1 = X (T i ((TN T D.ms p i).symm z).1) := by
        have := congrArg Prod.fst ((TN T D.ms p i).apply_symm_apply z)
        rw [← this]; rfl
      rw [this]; rfl
    · rw [sum_mul, ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (mul_nonneg (O.pos i b).le (A0 b i j)) (d0 b i j)]
      refine sum_congr rfl fun j _ => ?_
      rw [ENNReal.ofReal_mul (mul_nonneg (O.pos i b).le (A0 b i j)), ENNReal.ofReal_mul (O.pos i b).le]; ring
  have e2 : ∀ i, ∫⁻ z, ENNReal.ofReal (C i ((TN T D.ms p i).symm z).1) ∂(P.prod NN) =
      ∫⁻ q, ENNReal.ofReal (C i q * ν i q) ∂P := fun i => by
    have mν := h.meas i
    have mCi := mC i
    rw [root_avg O i (H := fun b => ENNReal.ofReal (C i b.1)) (by fun_prop), lintegral_prod _ (by have := mw i; fun_prop)]
    refine lintegral_congr fun q => ?_
    simp only [wN]
    have : ∀ ξ : ℕ → ℝ, ENNReal.ofReal (C i q) * ENNReal.ofReal (ν i q * exp (-lam (fun r => s r q) ξ (p i))) =
        ENNReal.ofReal (C i q * ν i q) * ENNReal.ofReal (exp (-lam (fun r => s r q) ξ (p i))) := fun ξ => by
      rw [ENNReal.ofReal_mul (h.pos i q).le, ENNReal.ofReal_mul (C0 i q), mul_assoc]
    simp only [this]
    have ml := measurable_lam (fun r => s r q) (p i)
    rw [lintegral_const_mul _ (by fun_prop), weight_mean, mul_one]
  -- the pointwise bound
  have pw : ∀ b, ∑ i, ∑ j, wN ν s p i b * A b i j * d b i j ≤ ∑ i, wN ν s p i b * v b i := fun b => by
    refine flow_le (fun i => (O.pos i b).le) (A0 b) (A1 b) (st b) fun i j hij => ?_
    obtain ⟨c1, c2⟩ := hC b i j hij
    have key : ∀ i j : ι, p i ≤ p j → C i b.1 = C j b.1 → btw (fun r => B r b.1) (p i) (p j) ≤ C i b.1 →
        d b i j ≤ (v b i + v b j) / 2 := fun i j hp c1 c2 => by
      have a := dist_le σ0 (y := fun r => y r b.1) (s := fun r => s r b.1) (B := fun r => B r b.1) (fun r => D.B0 r _)
        (D.edge b.1) hp (D.le j)
      have c := clock_le (fun r => s r b.1) b.2 hp (D.le j)
      have s0 : 0 ≤ ∑ r ∈ Ico (p i) (p j), s r b.1 ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      rw [btw, min_eq_left hp, max_eq_right hp] at c2
      calc d b i j = σ2 * ‖y (p j) b.1 - y (p i) b.1‖ ^ 2 := by simp only [d]; rw [D.state, D.state]
        _ ≤ _ := a
        _ ≤ (∑ r ∈ Ico (p i) (p j), s r b.1 ^ 2) * C i b.1 := by gcongr
        _ ≤ (pot (fun r => s r b.1) b.2 K (p i) + pot (fun r => s r b.1) b.2 K (p j)) / 2 * C i b.1 := by
            have := C0 i b.1
            gcongr; linarith
        _ = _ := by simp only [v]; rw [← c1]; ring
    rcases le_total (p i) (p j) with hp | hp
    · exact key i j hp c1 c2
    · have := key j i hp c1.symm (by rw [← c1, btw_comm]; exact c2)
      have sym : d b i j = d b j i := by simp only [d]; rw [norm_sub_rev]
      rw [sym]; linarith
  -- the mean potential
  have e3 : ∀ i, ∫⁻ b, ENNReal.ofReal (wN ν s p i b * v b i) ∂(P.prod NN) ≤ 16 * ∫⁻ q, ENNReal.ofReal (C i q * ν i q) ∂P :=
      fun i => by
    have mν := h.meas i
    have mCi := mC i
    have := mw i; have := mv i
    rw [lintegral_prod _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun q => ?_
    have : ∀ ξ : ℕ → ℝ, ENNReal.ofReal (wN ν s p i (q, ξ) * v (q, ξ) i) = ENNReal.ofReal (C i q * ν i q) *
        (ENNReal.ofReal (exp (-lam (fun r => s r q) ξ (p i))) * ENNReal.ofReal (pot (fun r => s r q) ξ K (p i))) := fun ξ => by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (mul_nonneg (C0 i q) (h.pos i q).le)]
      congr 1; simp only [wN, v]; ring
    simp only [this]
    have ml := measurable_lam (fun r => s r q) (p i)
    have mp : Measurable fun ξ => pot (fun r => s r q) ξ K (p i) := by
      have a1 := Rp_meas (fun r => s r q) (K - p i) (p i)
      have a2 : Measurable fun ξ => Lp (fun r => s r q) ξ (p i) :=
        (measurable_Lp (Ω := Unit) (s := fun r _ => s r q) (fun _ => measurable_const) (p i)).comp
          (measurable_const (a := ()).prodMk measurable_id)
      exact a1.add a2
    rw [lintegral_const_mul _ (by fun_prop), mul_comm]
    gcongr
    exact pot_mean _ _ _
  calc _ = ∫⁻ b, ∑ i, ENNReal.ofReal (∑ j, wN ν s p i b * A b i j * d b i j) ∂(P.prod NN) := by
        rw [lintegral_finsetSum _ fun i _ => ?_]
        · exact sum_congr rfl fun i _ => e1 i
        · refine Measurable.ennreal_ofReal (Finset.measurable_fun_sum _ fun j _ => ?_)
          exact ((mw i).mul (mA i j)).mul (md i j)
    _ ≤ ∫⁻ b, ∑ i, ENNReal.ofReal (wN ν s p i b * v b i) ∂(P.prod NN) := by
        refine lintegral_mono fun b => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sum_nonneg fun j _ =>
            mul_nonneg (mul_nonneg (O.pos i b).le (A0 b i j)) (d0 b i j),
          ← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (O.pos i b).le (v0 b i)]
        exact ENNReal.ofReal_le_ofReal (pw b)
    _ = ∑ i, ∫⁻ b, ENNReal.ofReal (wN ν s p i b * v b i) ∂(P.prod NN) :=
        lintegral_finsetSum _ fun i _ => ((mw i).mul (mv i)).ennreal_ofReal
    _ ≤ ∑ i, 16 * ∫⁻ q, ENNReal.ofReal (C i q * ν i q) ∂P := sum_le_sum fun i _ => e3 i
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [e2]

end Floor

/-! ### The cost of a window and of a doubling tree -/

theorem btw_le {B : ℕ → ℝ} (B0 : ∀ r, 0 ≤ B r) {i j K : ℕ} (hi : i ≤ K) (hj : j ≤ K) : btw B i j ≤ ∑ r ∈ range K, B r :=
  sum_le_sum_of_subset_of_nonneg (fun r hr => by have := mem_Ico.mp hr; have := max_le hi hj; exact mem_range.mpr (by omega))
    fun r _ _ => B0 r

theorem pos_lt : (n : ℕ) → (i : Leaf n) → Leaf.pos n i < 2 ^ n
  | 0, _ => by simp [Leaf.pos]
  | n + 1, Sum.inl i => by have := pos_lt n i; rw [pow_succ]; simp only [Leaf.pos]; omega
  | n + 1, Sum.inr i => by have := pos_lt n i; rw [pow_succ]; simp only [Leaf.pos]; omega

/-- The datum-gradients of the edges inside the final tree of root `i`. The final tree is the largest block that contains
the root and that growth has reached: a block is reached when both of its halves are open. The algorithm also pays for the
discarded half. -/
noncomputable def treeC : (n : ℕ) → (ℕ → ℝ) → Flags n → Leaf n → ℝ
  | 0, _, _ => fun _ => 0
  | n + 1, B, f => fun i =>
    if f.2.1.top && f.2.2.top then ∑ r ∈ range (2 ^ (n + 1) - 1), B r else
    match i with
    | Sum.inl i => treeC n B f.2.1 i
    | Sum.inr i => treeC n (fun r => B (2 ^ n + r)) f.2.2 i

theorem treeC_nonneg : (n : ℕ) → {B : ℕ → ℝ} → (∀ r, 0 ≤ B r) → (f : Flags n) → ∀ i, 0 ≤ treeC n B f i
  | 0, _, _, _ => fun _ => le_rfl
  | n + 1, B, h, f => by
    rintro (i | i) <;> simp only [treeC] <;> split_ifs
    · exact sum_nonneg fun r _ => h r
    · exact treeC_nonneg n h f.2.1 i
    · exact sum_nonneg fun r _ => h r
    · exact treeC_nonneg n (fun r => h _) f.2.2 i

/-- The tree selects inside the final block of the root. -/
theorem treeK_support : (n : ℕ) → (μ : Leaf n → ℝ) → {B : ℕ → ℝ} → (∀ r, 0 ≤ B r) → (f : Flags n) → ∀ i j, treeK n μ f i j ≠ 0 →
    treeC n B f i = treeC n B f j ∧ btw B (Leaf.pos n i) (Leaf.pos n j) ≤ treeC n B f i
  | 0, _, _, _, _ => fun _ _ _ => ⟨rfl, by simp [btw, Leaf.pos, treeC]⟩
  | n + 1, μ, B, h, f => by
    have ha := treeK_support n (fun k => μ (Sum.inl k)) h f.2.1
    have hb := treeK_support n (fun k => μ (Sum.inr k)) (B := fun r => B (2 ^ n + r)) (fun r => h _) f.2.2
    intro i j hij
    by_cases ok : (f.2.1.top && f.2.2.top) = true
    · have e : ∀ i, treeC (n + 1) B f i = ∑ r ∈ range (2 ^ (n + 1) - 1), B r := fun i => by simp only [treeC, ok, if_true]
      rw [e, e]
      have a := pos_lt (n + 1) i
      have b := pos_lt (n + 1) j
      exact ⟨rfl, btw_le h (by omega) (by omega)⟩
    · have ok : (f.2.1.top && f.2.2.top) = false := by simpa using ok
      rcases i with i | i <;> rcases j with j | j <;>
        simp only [treeK, ok, Bool.false_eq_true, if_false, one_mul, ne_eq, not_true_eq_false] at hij
      · simp only [treeC, ok, Bool.false_eq_true, if_false, Leaf.pos]; exact ha i j hij
      · simp only [treeC, ok, Bool.false_eq_true, if_false, Leaf.pos]
        obtain ⟨c1, c2⟩ := hb i j hij
        refine ⟨c1, le_trans (le_of_eq ?_) c2⟩
        rw [btw, btw, min_add_add_left, max_add_add_left, add_comm (2 ^ n), add_comm (2 ^ n), ← sum_Ico_add]

theorem measurable_treeC {Ω : Type*} [MeasurableSpace Ω] : (n : ℕ) → {B : ℕ → Ω → ℝ} → (∀ r, Measurable (B r)) →
    {f : Ω → Flags n} →
    MeasFlags n f → ∀ i, Measurable fun b => treeC n (fun r => B r b) (f b) i
  | 0, _, _, _, _ => fun _ => measurable_const
  | n + 1, B, h, f, hf => by
    have ha := measurable_treeC n h hf.2.1
    have hb := measurable_treeC n (B := fun r => B (2 ^ n + r)) (fun r => h _) hf.2.2
    have ok : MeasurableSet {b | ((f b).2.1.top && (f b).2.2.top) = true} := by
      have e : {b | ((f b).2.1.top && (f b).2.2.top) = true} = {b | (f b).2.1.top = true} ∩ {b | (f b).2.2.top = true} := by
        ext b; simp
      rw [e]
      exact (hf.2.1.top n (measurableSet_singleton true)).inter (hf.2.2.top n (measurableSet_singleton true))
    have m : Measurable fun b => ∑ r ∈ range (2 ^ (n + 1) - 1), B r b := by fun_prop
    rintro (i | i) <;> simp only [treeC]
    · exact Measurable.ite ok m (ha i)
    · exact Measurable.ite ok m (hb i)

theorem measFlags_comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {g : Ω' → Ω} (hg : Measurable g) :
    (n : ℕ) → {f : Ω → Flags n} → MeasFlags n f → MeasFlags n fun b => f (g b)
  | 0, _, h => h.comp hg
  | n + 1, _, h => ⟨h.1.comp hg, measFlags_comp hg n h.2.1, measFlags_comp hg n h.2.2⟩

/-! ### The transition of the orbit and the chain of the positions -/

section Kernels

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]

/-- One transition: the current state `z` gets a uniform position `i` in the path with left end `(T i)⁻¹ z`, and the new
state is drawn from the row `A · i` of the selection. -/
noncomputable def sel (T : ι → Ω ≃ᵐ Ω) {A : Ω → ι → ι → ℝ} (mA : ∀ i j, Measurable fun b => A b i j) : Kernel Ω Ω where
  toFun z := (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, ∑ j, ENNReal.ofReal (A ((T i).symm z) i j) • Measure.dirac (T j ((T i).symm z))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp only [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul, Measure.dirac_apply' _ hB]
    refine measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_)
    have a := (T i).symm.measurable
    exact ((mA i j).comp a).ennreal_ofReal.mul ((measurable_one.indicator hB).comp ((T j).measurable.comp a))

theorem lintegral_sel (T : ι → Ω ≃ᵐ Ω) {A : Ω → ι → ι → ℝ} (mA : ∀ i j, Measurable fun b => A b i j) (z : Ω) {G : Ω → ℝ≥0∞}
    (mG : Measurable G) : ∫⁻ w, G w ∂sel T mA z =
      (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∑ j, ENNReal.ofReal (A ((T i).symm z) i j) * G (T j ((T i).symm z)) := by
  change ∫⁻ w, G w ∂((Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, ∑ j, ENNReal.ofReal (A ((T i).symm z) i j) • Measure.dirac
      (T j ((T i).symm z))) = _
  rw [lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum_measure]
  exact sum_congr rfl fun j _ => by rw [lintegral_smul_measure, lintegral_dirac' _ mG, smul_eq_mul]

theorem isMarkov_sel [Nonempty ι] (T : ι → Ω ≃ᵐ Ω) {A : Ω → ι → ι → ℝ} (mA : ∀ i j, Measurable fun b => A b i j)
    (A0 : ∀ b i j, 0 ≤ A b i j) (A1 : ∀ b i, ∑ j, A b i j = 1) : IsMarkovKernel (sel T mA) := by
  refine ⟨fun z => ⟨?_⟩⟩
  rw [← lintegral_one, lintegral_sel T mA z measurable_const]
  simp only [mul_one]
  have : ∀ i, ∑ j, ENNReal.ofReal (A ((T i).symm z) i j) = 1 := fun i => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => A0 _ i j, A1, ENNReal.ofReal_one]
  simp only [this, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- The law of the current and the next state, written on the path. -/
theorem sel_pair [Nonempty ι] {T : ι → Ω ≃ᵐ Ω} {μ : ι → Ω → ℝ} (O : Orbit P T μ) {A : Ω → ι → ι → ℝ}
    (mA : ∀ i j, Measurable fun b => A b i j) {G H : Ω → ℝ≥0∞} (mG : Measurable G) (mH : Measurable H) :
    ∫⁻ z, G z * ∫⁻ w, H w ∂sel T mA z ∂P =
      (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∑ j, ∫⁻ b, G (T i b) * H (T j b) * ENNReal.ofReal (μ i b * A b i j) ∂P := by
  have m : ∀ i j, Measurable fun b => G (T i b) * (ENNReal.ofReal (A b i j) * H (T j b)) := fun i j =>
    (mG.comp (T i).measurable).mul ((mA i j).ennreal_ofReal.mul (mH.comp (T j).measurable))
  have e : ∀ z, G z * ∫⁻ w, H w ∂sel T mA z = (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∑ j,
      (fun b => G (T i b) * (ENNReal.ofReal (A b i j) * H (T j b))) ((T i).symm z) := fun z => by
    simp only [MeasurableEquiv.apply_symm_apply]
    rw [lintegral_sel T mA z mH, mul_left_comm]
    congr 1
    simp only [mul_sum]
  have ms : ∀ i j, Measurable fun z => (fun b => G (T i b) * (ENNReal.ofReal (A b i j) * H (T j b))) ((T i).symm z) :=
    fun i j => (m i j).comp (T i).symm.measurable
  simp only [e]
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ms i j),
    lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ms i j]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum _ fun j _ => ms i j]
  refine sum_congr rfl fun j _ => ?_
  rw [root_avg O i (m i j)]
  refine lintegral_congr fun b => ?_
  rw [ENNReal.ofReal_mul (O.pos i b).le]; ring

/-- A selection in detailed balance with the weights gives a reversible transition. -/
theorem sel_rev [Nonempty ι] {T : ι → Ω ≃ᵐ Ω} {μ : ι → Ω → ℝ} (O : Orbit P T μ) {A : Ω → ι → ι → ℝ}
    (mA : ∀ i j, Measurable fun b => A b i j) (rev : ∀ b i j, μ i b * A b i j = μ j b * A b j i) : (sel T mA).IsReversible P :=
        by
  intro B C hB hC
  have e : ∀ {B C : Set Ω}, MeasurableSet B → MeasurableSet C → ∫⁻ z in B, sel T mA z C ∂P =
      ∫⁻ z, B.indicator 1 z * ∫⁻ w, C.indicator 1 w ∂sel T mA z ∂P := fun {B C} hB hC => by
    rw [← lintegral_indicator hB]
    refine lintegral_congr fun z => ?_
    rw [lintegral_indicator_one hC]
    by_cases h : z ∈ B <;> simp [h]
  have mi : ∀ {B : Set Ω}, MeasurableSet B → Measurable (B.indicator (1 : Ω → ℝ≥0∞)) := fun hB => measurable_one.indicator hB
  rw [e hB hC, e hC hB, sel_pair O mA (mi hB) (mi hC), sel_pair O mA (mi hC) (mi hB), sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => lintegral_congr fun b => ?_
  rw [rev, mul_comm (B.indicator 1 _)]

variable {S : Type*} [MeasurableSpace S] {m : Measure S}

/-- The chain of the positions: `att x` draws a path space element with position `x`, then one transition follows, and the
position of the new state is kept. -/
noncomputable def posK (Q : Kernel Ω Ω) (att : Kernel S Ω) {X : Ω → S} (_ : Measurable X) : Kernel S S := (Q ∘ₖ att).map X

theorem isMarkov_posK (Q : Kernel Ω Ω) [IsMarkovKernel Q] (att : Kernel S Ω) [IsMarkovKernel att] {X : Ω → S}
    (mX : Measurable X) :
    IsMarkovKernel (posK Q att mX) := Kernel.IsMarkovKernel.map _ mX

theorem pos_pair [SFinite m] (Q : Kernel Ω Ω) [IsMarkovKernel Q] (att : Kernel S Ω) [IsMarkovKernel att] {X : Ω → S}
    (mX : Measurable X)
    (hm : att ∘ₘ m = P) (ha : ∀ x, ∀ᵐ z ∂att x, X z = x) {F : S × S → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ z, F z ∂(m ⊗ₘ posK Q att mX) = ∫⁻ z, ∫⁻ w, F (X z, X w) ∂Q z ∂P := by
  have := isMarkov_posK Q att mX
  have mFX : Measurable fun q : Ω × Ω => F (X q.1, X q.2) := by fun_prop
  rw [Measure.lintegral_compProd mF, ← hm, Measure.lintegral_bind att.aemeasurable
      (Measurable.lintegral_kernel_prod_right' mFX).aemeasurable]
  refine lintegral_congr fun x => ?_
  have m1 : Measurable fun y => F (x, y) := by fun_prop
  have m2 : Measurable fun w => F (x, X w) := by fun_prop
  rw [posK, Kernel.lintegral_map _ mX _ m1, Kernel.lintegral_comp _ _ _ m2]
  refine lintegral_congr_ae ?_
  filter_upwards [ha x] with z hz
  rw [hz]

theorem pos_rev [SFinite m] (Q : Kernel Ω Ω) [IsMarkovKernel Q] (att : Kernel S Ω) [IsMarkovKernel att] {X : Ω → S}
    (mX : Measurable X)
    (hm : att ∘ₘ m = P) (ha : ∀ x, ∀ᵐ z ∂att x, X z = x) (hQ : Q.IsReversible P) : (posK Q att mX).IsReversible m := by
  have := isMarkov_posK Q att mX
  have e : ∀ {B C : Set S}, MeasurableSet B → MeasurableSet C → ∫⁻ x in B, posK Q att mX x C ∂m =
      ∫⁻ z in X ⁻¹' B, Q z (X ⁻¹' C) ∂P := fun {B C} hB hC => by
    have a := pos_pair (P := P) Q att mX hm ha (F := (B ×ˢ C).indicator 1) (measurable_one.indicator (hB.prod hC))
    rw [lintegral_indicator_one (hB.prod hC), Measure.compProd_apply_prod hB hC] at a
    rw [a, ← lintegral_indicator (mX hB)]
    refine lintegral_congr fun z => ?_
    have c : ∀ w, (B ×ˢ C).indicator (1 : S × S → ℝ≥0∞) (X z, X w) = B.indicator 1 (X z) * (X ⁻¹' C).indicator 1 w := fun w => by
      by_cases h1 : X z ∈ B <;> by_cases h2 : X w ∈ C <;> simp [h1, h2]
    simp only [c]
    rw [lintegral_const_mul _ (measurable_one.indicator (mX hC)), lintegral_indicator_one (mX hC)]
    by_cases h : X z ∈ B <;> simp [h]
  intro B C hB hC
  rw [e hB hC, e hC hB]
  exact hQ (mX hB) (mX hC)

end Kernels

/-! ### The cost per effective sample -/

section Cost

open Filter Topology

variable {D : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin D)

/-- The expected squared jump of coordinate `i`. -/
noncomputable def jump (Q : Kernel Eu Eu) (μ : Measure Eu) (i : Fin D) : ℝ := ∫ z, (z.2 i - z.1 i) ^ 2 ∂(μ ⊗ₘ Q)

/-- The cost step of `prop:penalty` for any reversible chain whose total squared jump is at most `κ/σ₁²` times its mean cost
`EB`. -/
theorem cost {Q : Kernel Eu Eu} [IsMarkovKernel Q] {μ : Measure Eu} [IsProbabilityMeasure μ] (hr : Q.IsReversible μ)
    (hx : ∀ i, MemLp (fun x : Eu => x i) 2 μ) {σ2 κ EB : ℝ} (σ0 : 0 < σ2) (κ0 : 0 < κ) (B0 : 0 ≤ EB)
    (hT : ENNReal.ofReal σ2 * ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂(μ ⊗ₘ Q) ≤ ENNReal.ofReal κ * ENNReal.ofReal EB)
    {i : Fin D} (hmin : ∀ j, jump Q μ i ≤ jump Q μ j) :
    jump Q μ i ≤ κ * EB / (D * σ2) ∧
    (Var[fun x : Eu => x i; μ] = 1 → ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Pr : Measure Ω} [IsProbabilityMeasure Pr]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu} (_ : ReversibleChain.Chain Pr ℱ Q μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Pr] / n) atTop (𝓝 avar)),
      (4 - jump Q μ i) * (D * σ2) / κ ≤ avar * EB ∧ 4 / κ * (D * σ2) - EB ≤ (4 - jump Q μ i) * (D * σ2) / κ) := by
  have hi : Q.Invariant μ := hr.invariant
  have D0 : 0 < (D : ℝ) := by exact_mod_cast i.pos
  have L1 : ∀ i, MemLp (fun z : Eu × Eu => z.2 i - z.1 i) 2 (μ ⊗ₘ Q) := fun i =>
    ((hx i).comp_measurePreserving (ReversibleChain.mp_snd hi)).sub ((hx i).comp_measurePreserving ReversibleChain.mp_fst)
  have sj : ENNReal.ofReal (∑ i, jump Q μ i) = ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂(μ ⊗ₘ Q) := by
    rw [ENNReal.ofReal_sum_of_nonneg (f := fun i => jump Q μ i) fun i _ => integral_nonneg fun z => sq_nonneg _]
    have e : ∀ i, ENNReal.ofReal (jump Q μ i) = ∫⁻ z, ENNReal.ofReal ((z.2 i - z.1 i) ^ 2) ∂(μ ⊗ₘ Q) :=
      fun i => ofReal_integral_eq_lintegral_ofReal (L1 i).integrable_sq (.of_forall fun z => sq_nonneg _)
    simp only [e]
    rw [← lintegral_finsetSum _ fun i _ => by fun_prop]
    refine lintegral_congr fun z => ?_
    rw [EuclideanSpace.real_norm_sq_eq, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]; rfl
  have b1 : jump Q μ i ≤ κ * EB / (D * σ2) := by
    rw [← sj, ← ENNReal.ofReal_mul σ0.le, ← ENNReal.ofReal_mul κ0.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hT
    have s := Finset.card_nsmul_le_sum Finset.univ (jump Q μ) _ fun j _ => hmin j
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  refine ⟨b1, fun hv Ω m0 Pr _ ℱ x C avar hA' => ?_⟩
  obtain ⟨Jp, h1⟩ := ReversibleChain.ess C hi hr (hx i) (by rw [hv]; exact one_pos) (J := jump Q μ i) rfl hA'
  rw [hv, one_mul, mul_one] at h1
  have J4 : jump Q μ i ≤ 4 := by
    rw [jump, ReversibleChain.sq_jump hi (hx i), ReversibleChain.norm_cen, hv]
    have := abs_real_inner_le_norm (ReversibleChain.cen (hx i)) (ReversibleChain.op hi (ReversibleChain.cen (hx i)))
    have n1 := ReversibleChain.norm_op hi (ReversibleChain.cen (hx i))
    have n2 : ‖ReversibleChain.cen (hx i)‖ ^ 2 = 1 := by rw [ReversibleChain.norm_cen, hv]
    have n0 := norm_nonneg (ReversibleChain.cen (hx i))
    have := (abs_le.mp this).1
    nlinarith
  obtain ⟨c1, c2⟩ := Penalty.cost_ge Jp J4 κ0 (by positivity : 0 < D * σ2) b1
  exact ⟨c1.trans (by gcongr), c2⟩

/-- **The floor for a reversible selection on a noisy path.** `m` is the law of the position, `att` draws the velocity, the
batches and the noise of the path afresh, and `EB` bounds the mean cost of the edges among which the root selects. -/
theorem chain_floor {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] [Fintype ι] [Nonempty ι] {T : ι → Ω ≃ᵐ Ω}
    {ν : ι → Ω → ℝ} {X : Ω → Eu} {p : ι → ℕ} {K : ℕ} {s B : ℕ → Ω → ℝ} {σ2 : ℝ} {y : ℕ → Ω → Eu} (h : Orbit P T ν)
    (E : Edges T X p K s B σ2 y) (σ0 : 0 < σ2) {A : Ω × (ℕ → ℝ) → ι → ι → ℝ} (mA : ∀ i j, Measurable fun b => A b i j)
    (A0 : ∀ b i j, 0 ≤ A b i j) (A1 : ∀ b i, ∑ j, A b i j = 1)
    (rev : ∀ b i j, wN ν s p i b * A b i j = wN ν s p j b * A b j i) {C : ι → Ω → ℝ} (mC : ∀ i, Measurable (C i))
        (C0 : ∀ i q, 0 ≤ C i q)
    (hC : ∀ b i j, A b i j ≠ 0 → C i b.1 = C j b.1 ∧ btw (fun r => B r b.1) (p i) (p j) ≤ C i b.1)
    {m : Measure Eu} [IsProbabilityMeasure m] (att : Kernel Eu (Ω × (ℕ → ℝ))) [IsMarkovKernel att] (hm : att ∘ₘ m = P.prod NN)
    (ha : ∀ x, ∀ᵐ z ∂att x, X z.1 = x) (hx : ∀ i, MemLp (fun x : Eu => x i) 2 m) {EB : ℝ} (EB0 : 0 ≤ EB)
    (hEB : (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ z, ENNReal.ofReal (C i ((TN T E.ms p i).symm z).1) ∂(P.prod NN) ≤
        ENNReal.ofReal EB) :
    let Q : Kernel Eu Eu := posK (sel (TN T E.ms p) mA) att (E.mX.comp measurable_fst)
    Q.IsReversible m ∧ ∀ i, (∀ j, jump Q m i ≤ jump Q m j) → jump Q m i ≤ 16 * EB / (D * σ2) ∧
    (Var[fun x : Eu => x i; m] = 1 → ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Pr : Measure Ω} [IsProbabilityMeasure Pr]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu} (_ : ReversibleChain.Chain Pr ℱ Q m x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Pr] / n) atTop (𝓝 avar)),
      (4 - jump Q m i) * (D * σ2) / 16 ≤ avar * EB ∧ 1 / 4 * (D * σ2) - EB ≤ (4 - jump Q m i) * (D * σ2) / 16) := by
  intro Q
  have O := noisy_orbit h E.ms p
  have M1 := isMarkov_sel (TN T E.ms p) mA A0 A1
  have M2 : IsMarkovKernel Q := isMarkov_posK _ att _
  have mXf : Measurable fun z : Ω × (ℕ → ℝ) => X z.1 := E.mX.comp measurable_fst
  have hr : Q.IsReversible m := pos_rev (P := P.prod NN) _ att mXf hm ha (sel_rev O mA rev)
  refine ⟨hr, fun i hmin => ?_⟩
  have hT : ENNReal.ofReal σ2 * ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂(m ⊗ₘ Q) ≤ ENNReal.ofReal 16 * ENNReal.ofReal EB := by
    rw [← lintegral_const_mul _ (by fun_prop),
      pos_pair (P := P.prod NN) _ att mXf hm ha (F := fun z => ENNReal.ofReal σ2 * ENNReal.ofReal (‖z.2 - z.1‖ ^ 2))
          (by fun_prop)]
    have st : ∀ b j, ∑ i, wN ν s p i b * A b i j = wN ν s p j b := fun b j => by
      simp only [fun i => rev b i j]
      rw [← mul_sum, A1, mul_one]
    have fl := floor h E σ0.le mA A0 A1 st mC C0 hC
    have e : ∀ z : Ω × (ℕ → ℝ), ∫⁻ w, ENNReal.ofReal σ2 * ENNReal.ofReal (‖X w.1 - X z.1‖ ^ 2) ∂sel (TN T E.ms p) mA z =
        (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∑ j, ENNReal.ofReal (A ((TN T E.ms p i).symm z) i j) *
          ENNReal.ofReal (σ2 * ‖X (TN T E.ms p j ((TN T E.ms p i).symm z)).1 - X z.1‖ ^ 2) := fun z => by
      rw [lintegral_sel _ mA z (G := fun w => ENNReal.ofReal σ2 * ENNReal.ofReal (‖X w.1 - X z.1‖ ^ 2))
        (measurable_const.mul ((mXf.sub_const _).norm.pow_const 2).ennreal_ofReal)]
      simp only [ENNReal.ofReal_mul σ0.le]
    have ms : ∀ i, Measurable fun z : Ω × (ℕ → ℝ) => ∑ j, ENNReal.ofReal (A ((TN T E.ms p i).symm z) i j) *
        ENNReal.ofReal (σ2 * ‖X (TN T E.ms p j ((TN T E.ms p i).symm z)).1 - X z.1‖ ^ 2) := fun i => by
      refine Finset.measurable_fun_sum _ fun j _ => ?_
      have a := (TN T E.ms p i).symm.measurable
      have a1 := (mA i j).comp a
      have a2 : Measurable fun z => X (TN T E.ms p j ((TN T E.ms p i).symm z)).1 := mXf.comp ((TN T E.ms p j).measurable.comp a)
      exact a1.ennreal_ofReal.mul (measurable_const.mul ((a2.sub mXf).norm.pow_const 2)).ennreal_ofReal
    simp only [e]
    rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ => ms i), lintegral_finsetSum _ fun i _ => ms i]
    calc _ ≤ (Fintype.card ι : ℝ≥0∞)⁻¹ * (16 * ∑ i, ∫⁻ z, ENNReal.ofReal (C i ((TN T E.ms p i).symm z).1) ∂(P.prod NN)) :=
        by gcongr
      _ = 16 * ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ z, ENNReal.ofReal (C i ((TN T E.ms p i).symm z).1) ∂(P.prod NN)) :=
          mul_left_comm _ _ _
      _ ≤ ENNReal.ofReal 16 * ENNReal.ofReal EB := by
        rw [show ENNReal.ofReal 16 = 16 by simp]; gcongr
  have := cost hr hx σ0 (by norm_num : (0 : ℝ) < 16) EB0 hT hmin
  rw [show (1 : ℝ) / 4 = 4 / 16 by norm_num]
  exact this

/-! ### Windows and doubling trees of a paired sampler -/

/-- The space of the positions. -/
abbrev Ed (D : ℕ) := EuclideanSpace ℝ (Fin D)

section Sampler

variable {W Bt : Type*} [MeasurableSpace W] [MeasurableSpace Bt] {m : Measure (Ed D)} {U : Measure W} {Ξ : Measure Bt}
  [IsProbabilityMeasure m] [IsProbabilityMeasure U] [IsProbabilityMeasure Ξ]
  {Ψ : Bt → Ed D × W → Ed D × W} {R : Ed D × W → Ed D × W} {ιB : Bt → Bt} {V : Bt → Ed D × W → ℝ}

/-- The velocity, the batches of the kicks and the noise of the tests are drawn afresh at every transition. -/
noncomputable def att (U : Measure W) (Ξ : Measure Bt) [IsProbabilityMeasure Ξ] :
    Kernel (Ed D) (((Ed D × W) × (ℤ → Bt)) × (ℕ → ℝ)) :=
  (Kernel.id ×ₖ Kernel.const (Ed D) ((U.prod (Measure.infinitePi fun _ : ℤ => Ξ)).prod NN)).map
    fun t => (((t.1, t.2.1.1), t.2.1.2), t.2.2)

omit [IsProbabilityMeasure U] in
theorem meas_g : Measurable fun t : Ed D × ((W × (ℤ → Bt)) × (ℕ → ℝ)) => (((t.1, t.2.1.1), t.2.1.2), t.2.2) := by fun_prop

instance : IsMarkovKernel (att (D := D) U Ξ) := by unfold att; exact Kernel.IsMarkovKernel.map _ meas_g

theorem lintegral_att (x : Ed D) {F : ((Ed D × W) × (ℤ → Bt)) × (ℕ → ℝ) → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ z, F z ∂att U Ξ x = ∫⁻ w, ∫⁻ ω, ∫⁻ ξ, F (((x, w), ω), ξ) ∂NN ∂(Measure.infinitePi fun _ : ℤ => Ξ) ∂U := by
  have m1 : Measurable fun t : Ed D × ((W × (ℤ → Bt)) × (ℕ → ℝ)) => F (((t.1, t.2.1.1), t.2.1.2), t.2.2) := mF.comp meas_g
  have m2 : Measurable fun t : (W × (ℤ → Bt)) × (ℕ → ℝ) => F (((x, t.1.1), t.1.2), t.2) :=
      m1.comp (measurable_const.prodMk measurable_id)
  rw [att, Kernel.lintegral_map _ meas_g _ mF, Kernel.lintegral_id_prod m1, Kernel.const_apply, lintegral_prod _ m2.aemeasurable,
    lintegral_prod _ (Measurable.lintegral_prod_right' m2).aemeasurable]

theorem att_comp : (att U Ξ : Kernel (Ed D) _) ∘ₘ m = ((m.prod U).prod (Measure.infinitePi fun _ : ℤ => Ξ)).prod NN := by
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have m1 : Measurable fun t : (Ed D × W) × (ℤ → Bt) => ∫⁻ ξ, F (t, ξ) ∂NN := mF.lintegral_prod_right'
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) mF.aemeasurable, lintegral_prod _ mF.aemeasurable,
    lintegral_prod _ m1.aemeasurable, lintegral_prod _ (Measurable.lintegral_prod_right' m1).aemeasurable]
  exact lintegral_congr fun x => lintegral_att x mF

theorem att_ae (x : Ed D) : ∀ᵐ z ∂att U Ξ x, z.1.1.1 = x := by
  have ms : MeasurableSet {z : ((Ed D × W) × (ℤ → Bt)) × (ℕ → ℝ) | z.1.1.1 = x}ᶜ := by
    refine MeasurableSet.compl ?_
    exact measurableSet_eq_fun (by fun_prop) measurable_const
  rw [ae_iff]
  change att U Ξ x {z | z.1.1.1 = x}ᶜ = 0
  rw [← lintegral_indicator_one ms, lintegral_att x (measurable_one.indicator ms)]
  simp

/-- The position of state `r` of the path. -/
noncomputable def ps (h : Paired (m.prod U) Ξ Ψ R ιB V) (r : ℕ) (q : (Ed D × W) × (ℤ → Bt)) : Ed D := (iter (pathStep h) r q).1.1

/-- The noise levels `s r` and batch sizes `B r` of the first `K` edges, as functions of the path of the sampler. -/
structure Levels (h : Paired (m.prod U) Ξ Ψ R ιB V) (K : ℕ) (σ2 : ℝ) (s B : ℕ → (Ed D × W) × (ℤ → Bt) → ℝ) : Prop where
  ms : ∀ r, Measurable (s r)
  mB : ∀ r, Measurable (B r)
  B0 : ∀ r q, 0 ≤ B r q
  edge : ∀ q r, r < K → σ2 * ‖ps h (r + 1) q - ps h r q‖ ^ 2 ≤ s r q ^ 2 * B r q

theorem Levels.edges {h : Paired (m.prod U) Ξ Ψ R ιB V} {K : ℕ} {σ2 : ℝ} {s B : ℕ → (Ed D × W) × (ℤ → Bt) → ℝ}
    (E : Levels h K σ2 s B) {ι : Type*} {p : ι → ℕ} (hp : ∀ i, p i ≤ K) :
    Edges (fun i => iter (pathStep h) (p i)) (fun q : (Ed D × W) × (ℤ → Bt) => q.1.1) p K s B σ2 (ps h) :=
  ⟨hp, E.ms, E.mB, E.B0, by fun_prop, fun _ _ => rfl, E.edge⟩

/-- The noisy weight of state `r` of the path: `exp(-W_{0→r} - ∑_{k<r} (s_k ξ_k + s_k²/2))`. -/
noncomputable def pw (h : Paired (m.prod U) Ξ Ψ R ιB V) (s : ℕ → (Ed D × W) × (ℤ → Bt) → ℝ) {ι : Type*} (p : ι → ℕ) :
    ι → ((Ed D × W) × (ℤ → Bt)) × (ℕ → ℝ) → ℝ :=
  wN (fun i => iterWeight (pathStep h) (fun q => V (q.2 0) q.1) (p i)) s p

theorem pw_orbit (h : Paired (m.prod U) Ξ Ψ R ιB V) {s : ℕ → (Ed D × W) × (ℤ → Bt) → ℝ}
    (hs : ∀ r, Measurable (s r)) {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℕ) :
    Orbit (((m.prod U).prod (Measure.infinitePi fun _ : ℤ => Ξ)).prod NN) (TN (fun i => iter (pathStep h) (p i)) hs p)
        (pw h s p) :=
  noisy_orbit (path_orbit h p) hs p

/-- Multinomial selection in the window `0, …, K` with the noisy weights. -/
noncomputable def winA (h : Paired (m.prod U) Ξ Ψ R ιB V) (K : ℕ) (s : ℕ → (Ed D × W) × (ℤ → Bt) → ℝ)
    (b : ((Ed D × W) × (ℤ → Bt)) × (ℕ → ℝ)) (_ j : Fin (K + 1)) : ℝ :=
  pw h s (fun i : Fin (K + 1) => (i : ℕ)) j b / ∑ r, pw h s (fun i : Fin (K + 1) => (i : ℕ)) r b

theorem winA_meas (h : Paired (m.prod U) Ξ Ψ R ιB V) (K : ℕ) {s : ℕ → (Ed D × W) × (ℤ → Bt) → ℝ}
    (hs : ∀ r, Measurable (s r)) (i j : Fin (K + 1)) : Measurable fun b => winA h K s b i j := by
  have O := pw_orbit h hs (fun i : Fin (K + 1) => (i : ℕ))
  exact (O.meas j).div (Finset.measurable_fun_sum _ fun r _ => O.meas r)

/-- **Multinomial windows with noisy weights.** `K` edges are tested with batch estimates of the log ratio with the noise
levels `s r` and the batch sizes `B r`. The chain of the positions with full refreshes is reversible for `m`. The coordinate
with the smallest expected squared jump moves by at most `16/(D σ₁²)` per datum-gradient, and if it has variance one an
effective sample costs at least `D σ₁²/4 - EB` datum-gradients, where `EB` is the mean of `∑ B r`. -/
theorem window_floor (h : Paired (m.prod U) Ξ Ψ R ιB V) {K : ℕ} {σ2 : ℝ} (σ0 : 0 < σ2)
    {s B : ℕ → (Ed D × W) × (ℤ → Bt) → ℝ} (E : Levels h K σ2 s B)
    (hx : ∀ i, MemLp (fun x : Ed D => x i) 2 m) {EB : ℝ} (EB0 : 0 ≤ EB)
    (hEB : (Fintype.card (Fin (K + 1)) : ℝ≥0∞)⁻¹ * ∑ i : Fin (K + 1), ∫⁻ z, ENNReal.ofReal (∑ r ∈ range K,
      B r ((TN (fun i : Fin (K + 1) => iter (pathStep h) (i : ℕ)) E.ms (fun i => (i : ℕ)) i).symm z).1)
        ∂(((m.prod U).prod (Measure.infinitePi fun _ : ℤ => Ξ)).prod NN) ≤ ENNReal.ofReal EB) :
    let Q : Kernel (Ed D) (Ed D) :=
      posK (sel (TN (fun i : Fin (K + 1) => iter (pathStep h) (i : ℕ)) E.ms fun i => (i : ℕ)) (winA_meas h K E.ms)) (att U Ξ)
        (X := fun z => z.1.1.1) (by fun_prop)
    Q.IsReversible m ∧ ∀ i, (∀ j, jump Q m i ≤ jump Q m j) → jump Q m i ≤ 16 * EB / (D * σ2) ∧
    (Var[fun x : Ed D => x i; m] = 1 → ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Pr : Measure Ω} [IsProbabilityMeasure Pr]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → (Ed D)} (_ : ReversibleChain.Chain Pr ℱ Q m x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Pr] / n) atTop (𝓝 avar)),
      (4 - jump Q m i) * (D * σ2) / 16 ≤ avar * EB ∧ 1 / 4 * (D * σ2) - EB ≤ (4 - jump Q m i) * (D * σ2) / 16) := by
  have O := pw_orbit h E.ms (fun i : Fin (K + 1) => (i : ℕ))
  have pos : ∀ b, 0 < ∑ r, pw h s (fun i : Fin (K + 1) => (i : ℕ)) r b := fun b => sum_pos (fun r _ => O.pos r b) univ_nonempty
  have hp : ∀ i : Fin (K + 1), (i : ℕ) ≤ K := fun i => by omega
  exact chain_floor (path_orbit h (fun i : Fin (K + 1) => (i : ℕ))) (E.edges hp) σ0 (winA_meas h K E.ms)
    (fun b i j => div_nonneg (O.pos j b).le (pos b).le) (fun b i => by simp only [winA]; rw [← sum_div, div_self (pos b).ne'])
    (fun b i j => by simp only [winA, pw]; ring) (C := fun _ q => ∑ r ∈ range K, B r q) (fun _ => by have := E.mB; fun_prop)
    (fun _ q => sum_nonneg fun r _ => E.B0 r q) (fun b i j _ => ⟨rfl, btw_le (fun r => E.B0 r _) (hp i) (hp j)⟩) (att U Ξ)
        att_comp att_ae hx EB0 hEB

/-- The selection of the doubling tree with `2^n` leaves, the noisy weights and the stopping rule `f`, which reads the path. -/
noncomputable def treeA (h : Paired (m.prod U) Ξ Ψ R ιB V) (n : ℕ) (s : ℕ → (Ed D × W) × (ℤ → Bt) → ℝ)
    (f : (Ed D × W) × (ℤ → Bt) → Flags n) (b : ((Ed D × W) × (ℤ → Bt)) × (ℕ → ℝ)) :
    Leaf n → Leaf n → ℝ :=
  treeK n (fun k => pw h s (Leaf.pos n) k b) (TreeAlgorithm.openF n (f b.1))

theorem treeA_meas (h : Paired (m.prod U) Ξ Ψ R ιB V) (n : ℕ) {s : ℕ → (Ed D × W) × (ℤ → Bt) → ℝ}
    (hs : ∀ r, Measurable (s r)) {f : (Ed D × W) × (ℤ → Bt) → Flags n} (hf : MeasFlags n f) (i j : Leaf n) :
    Measurable fun b => treeA h n s f b i j :=
  measurable_treeK n (pw_orbit h hs (Leaf.pos n)).meas (measFlags_comp measurable_fst n (TreeAlgorithm.measFlags_openF n hf)) i j

/-- `treeA` is the law of the final draw of the doubling algorithm with these weights and this rule. -/
theorem treeA_doubling (h : Paired (m.prod U) Ξ Ψ R ιB V) (n : ℕ) {s : ℕ → (Ed D × W) × (ℤ → Bt) → ℝ}
    (hs : ∀ r, Measurable (s r)) (f : (Ed D × W) × (ℤ → Bt) → Flags n)
    (b : ((Ed D × W) × (ℤ → Bt)) × (ℕ → ℝ)) (i : Leaf n) (g : Leaf n → ℝ≥0∞) :
    ∑ t, TreeAlgorithm.doubling n (fun k => pw h s (Leaf.pos n) k b) (fun k => (pw_orbit h hs (Leaf.pos n)).pos k b) (f b.1) i t
        * g t.2 =
      ∑ j, ENNReal.ofReal (treeA h n s f b i j) * g j :=
  TreeAlgorithm.sum_doubling n _ _ _ i g

/-- **Doubling trees with noisy weights.** The statement of `window_floor` for a tree of at most `2^n` states with any
stopping rule that reads the path and not the noise of the tests. `EB` is the mean number of datum-gradients of the edges
inside the final tree, a lower bound for the number that the algorithm uses. -/
theorem tree_floor (h : Paired (m.prod U) Ξ Ψ R ιB V) {n : ℕ} {σ2 : ℝ} (σ0 : 0 < σ2)
    {s B : ℕ → (Ed D × W) × (ℤ → Bt) → ℝ} (E : Levels h (2 ^ n - 1) σ2 s B)
    {f : (Ed D × W) × (ℤ → Bt) → Flags n} (hf : MeasFlags n f)
    (hx : ∀ i, MemLp (fun x : Ed D => x i) 2 m) {EB : ℝ} (EB0 : 0 ≤ EB)
    (hEB : (Fintype.card (Leaf n) : ℝ≥0∞)⁻¹ * ∑ i : Leaf n, ∫⁻ z, ENNReal.ofReal
      ((fun (i : Leaf n) q => treeC n (fun r => B r q) (TreeAlgorithm.openF n (f q)) i) i
        ((TN (fun i : Leaf n => iter (pathStep h) (Leaf.pos n i)) E.ms (Leaf.pos n) i).symm z).1)
        ∂(((m.prod U).prod (Measure.infinitePi fun _ : ℤ => Ξ)).prod NN) ≤ ENNReal.ofReal EB) :
    let Q : Kernel (Ed D) (Ed D) :=
      posK (sel (TN (fun i : Leaf n => iter (pathStep h) (Leaf.pos n i)) E.ms (Leaf.pos n)) (treeA_meas h n E.ms hf)) (att U Ξ)
        (X := fun z => z.1.1.1) (by fun_prop)
    Q.IsReversible m ∧ ∀ i, (∀ j, jump Q m i ≤ jump Q m j) → jump Q m i ≤ 16 * EB / (D * σ2) ∧
    (Var[fun x : Ed D => x i; m] = 1 → ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Pr : Measure Ω} [IsProbabilityMeasure Pr]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → (Ed D)} (_ : ReversibleChain.Chain Pr ℱ Q m x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Pr] / n) atTop (𝓝 avar)),
      (4 - jump Q m i) * (D * σ2) / 16 ≤ avar * EB ∧ 1 / 4 * (D * σ2) - EB ≤ (4 - jump Q m i) * (D * σ2) / 16) := by
  have O := pw_orbit h E.ms (Leaf.pos n)
  have hp : ∀ i : Leaf n, Leaf.pos n i ≤ 2 ^ n - 1 := fun i => by have := pos_lt n i; omega
  have mF := TreeAlgorithm.measFlags_openF n hf
  exact chain_floor (path_orbit h (Leaf.pos n)) (E.edges hp) σ0 (treeA_meas h n E.ms hf)
    (fun b => treeK_nonneg n _ (fun k => O.pos k b) _) (fun b => treeK_sum n _ (fun k => O.pos k b) _)
    (fun b => treeK_reversible n _ (fun k => O.pos k b) _)
    (C := fun i q => treeC n (fun r => B r q) (TreeAlgorithm.openF n (f q)) i) (fun i => measurable_treeC n E.mB mF i)
    (fun i q => treeC_nonneg n (fun r => E.B0 r q) _ i) (fun b i j hij => treeK_support n _ (fun r => E.B0 r _) _ i j hij)
    (att U Ξ) att_comp att_ae hx EB0 hEB

/-- The levels exist for every paired sampler: every edge has the same batch size `b` and the smallest noise level that the
noise model allows, `s_r² = σ₁² |x_{r+1} - x_r|²/b`. -/
theorem levels_const (h : Paired (m.prod U) Ξ Ψ R ιB V) (K : ℕ) {σ2 b : ℝ} (σ0 : 0 ≤ σ2) (b0 : 0 < b) :
    Levels h K σ2 (fun r q => √(σ2 / b) * ‖ps h (r + 1) q - ps h r q‖) (fun _ _ => b) where
  ms r := by
    have : ∀ r, Measurable (ps h r) := fun r => measurable_fst.comp (measurable_fst.comp (iter (pathStep h) r).measurable)
    have a1 := this r
    have a2 := this (r + 1)
    fun_prop
  mB _ := measurable_const
  B0 _ _ := b0.le
  edge q r _ := by
    rw [mul_pow, sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)

/-- With the same batch size `b` on every edge a tree of at most `2^n` states costs at most `(2^n - 1) b`. -/
theorem tree_cost_const (h : Paired (m.prod U) Ξ Ψ R ιB V) (n : ℕ) {s : ℕ → (Ed D × W) × (ℤ → Bt) → ℝ}
    (hs : ∀ r, Measurable (s r)) {b : ℝ} (b0 : 0 ≤ b) (f : (Ed D × W) × (ℤ → Bt) → Flags n) :
    (Fintype.card (Leaf n) : ℝ≥0∞)⁻¹ * ∑ i : Leaf n, ∫⁻ z, ENNReal.ofReal
      ((fun (i : Leaf n) q => treeC n (fun _ => b) (TreeAlgorithm.openF n (f q)) i) i
        ((TN (fun i : Leaf n => iter (pathStep h) (Leaf.pos n i)) hs (Leaf.pos n) i).symm z).1)
        ∂(((m.prod U).prod (Measure.infinitePi fun _ : ℤ => Ξ)).prod NN) ≤ ENNReal.ofReal ((2 ^ n - 1 : ℕ) * b) := by
  have c : ∀ (n : ℕ) (f : Flags n) (i : Leaf n), treeC n (fun _ => b) f i ≤ (2 ^ n - 1 : ℕ) * b := by
    intro n
    induction n with
    | zero => intro f i; simp [treeC]
    | succ n ih =>
      intro f i
      have le : ((2 ^ n - 1 : ℕ) : ℝ) * b ≤ (2 ^ (n + 1) - 1 : ℕ) * b := by
        gcongr; omega
      rcases i with i | i <;> simp only [treeC] <;> split_ifs
      · simp
      · exact (ih _ i).trans le
      · simp
      · exact (ih _ i).trans le
  have e : ∀ i : Leaf n, ∫⁻ z, ENNReal.ofReal
      ((fun (i : Leaf n) q => treeC n (fun _ => b) (TreeAlgorithm.openF n (f q)) i) i
        ((TN (fun i : Leaf n => iter (pathStep h) (Leaf.pos n i)) hs (Leaf.pos n) i).symm z).1)
        ∂(((m.prod U).prod (Measure.infinitePi fun _ : ℤ => Ξ)).prod NN) ≤ ENNReal.ofReal ((2 ^ n - 1 : ℕ) * b) := fun i => by
    refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (c n _ i)).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  calc _ ≤ (Fintype.card (Leaf n) : ℝ≥0∞)⁻¹ * ∑ _i : Leaf n, ENNReal.ofReal ((2 ^ n - 1 : ℕ) * b) := by gcongr with i; exact e i
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- With the same batch size `b` on every edge a window of `K` edges costs `K b`. -/
theorem window_cost_const (h : Paired (m.prod U) Ξ Ψ R ιB V) (K : ℕ) {s : ℕ → (Ed D × W) × (ℤ → Bt) → ℝ}
    (hs : ∀ r, Measurable (s r)) (b : ℝ) :
    (Fintype.card (Fin (K + 1)) : ℝ≥0∞)⁻¹ * ∑ i : Fin (K + 1), ∫⁻ z, ENNReal.ofReal (∑ r ∈ range K,
      (fun _ _ => b : ℕ → (Ed D × W) × (ℤ → Bt) → ℝ) r
        ((TN (fun i : Fin (K + 1) => iter (pathStep h) (i : ℕ)) hs (fun i => (i : ℕ)) i).symm z).1)
        ∂(((m.prod U).prod (Measure.infinitePi fun _ : ℤ => Ξ)).prod NN) = ENNReal.ofReal (K * b) := by
  simp only [sum_const, card_range, nsmul_eq_mul, lintegral_const, measure_univ, mul_one, card_univ]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

end Sampler

end Cost

/-! ### The ray tracer on the standard normal target -/

section Ray

open Sampler GaussianStart

variable {D : ℕ} [Nontrivial (Ed D)] {Bt : Type*} [MeasurableSpace Bt]
  {g : Bt → Ed D → Ed D}

omit [Nontrivial (Ed D)] in
theorem gauss_memLp (i : Fin D) : MemLp (fun x : Ed D => x i) 2 (stdGaussian (Ed D)) :=
  (EuclideanSpace.proj i : Ed D →L[ℝ] ℝ).comp_memLp' IsGaussian.memLp_two_id

omit [Nontrivial (Ed D)] in
/-- Trajectories of drifts and kicks with any gradient field per batch, on the target `N(0, I_D)`. -/
theorem gauss_paired (hg : Measurable fun p : Ed D × Bt => g p.2 p.1) {k : ℕ} {w : Fin k → Sub}
    (hw : ∀ i, w (Fin.rev i) = w i) {Ξ : Measure (Fin k → Bt)} (hΞ : MeasurePreserving (fun ω : Fin k → Bt => ω ∘ Fin.rev) Ξ Ξ) :
    Paired ((stdGaussian (Ed D)).prod (unif (Ed D))) Ξ
      (fun ω => Sampler.run g (List.ofFn fun i => (w i, ω i))) Sampler.flip (fun ω => ω ∘ Fin.rev)
      (fun ω => energy L0 g (List.ofFn fun i => (w i, ω i))) := by
  rw [← rho_L0]; exact ray_paired hg measurable_L0 hw hΞ

omit [Nontrivial (Ed D)] in
theorem gauss_var (i : Fin D) : Var[fun x : Ed D => x i; stdGaussian (Ed D)] = 1 := by
  have e : (fun x : Ed D => x i) = innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) := by
    funext x; simp [EuclideanSpace.inner_single_left]
  rw [e, variance_dual_stdGaussian]
  simp

/-- **An instance of `tree_floor`.** The ray tracer on `N(0, I_D)` with mini-batch kicks, trees of at most `2^n`
trajectories with any measurable stopping rule, and tests that use `b` datum-gradients per edge at the smallest noise level
of the noise model. An effective sample of the coordinate with the smallest expected squared jump costs at least `D σ₁²/4 -
(2^n - 1) b` datum-gradients. -/
theorem gauss_tree (hg : Measurable fun p : Ed D × Bt => g p.2 p.1) {k : ℕ} {w : Fin k → Sub}
    (hw : ∀ i, w (Fin.rev i) = w i) {Ξ : Measure (Fin k → Bt)} [IsProbabilityMeasure Ξ]
    (hΞ : MeasurePreserving (fun ω : Fin k → Bt => ω ∘ Fin.rev) Ξ Ξ) (n : ℕ) {σ2 b : ℝ} (σ0 : 0 < σ2) (b0 : 0 < b)
    {f : (Ed D × Dir (Ed D)) × (ℤ → Fin k → Bt) → Flags n} (hf : MeasFlags n f) :
    let h := gauss_paired hg hw hΞ
    let E := levels_const h (2 ^ n - 1) σ0.le b0
    let Q := posK (sel (TN (fun i : Leaf n => iter (pathStep h) (Leaf.pos n i)) E.ms (Leaf.pos n)) (treeA_meas h n E.ms hf))
      (att (unif (Ed D)) Ξ) (X := fun z => z.1.1.1) (by fun_prop)
    Q.IsReversible (stdGaussian _) ∧ ∀ i, (∀ j, jump Q (stdGaussian _) i ≤ jump Q (stdGaussian _) j) →
      jump Q (stdGaussian _) i ≤ 16 * ((2 ^ n - 1 : ℕ) * b) / (D * σ2) ∧
      ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Pr : Measure Ω} [IsProbabilityMeasure Pr] {ℱ : Filtration ℕ m0}
        {x : ℕ → Ω → Ed D} (_ : ReversibleChain.Chain Pr ℱ Q (stdGaussian _) x) {avar : ℝ}
        (_ : Filter.Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Pr] / n) Filter.atTop (nhds avar)),
        1 / 4 * (D * σ2) - (2 ^ n - 1 : ℕ) * b ≤ avar * ((2 ^ n - 1 : ℕ) * b) := by
  intro h E Q
  have T := tree_floor h σ0 E hf gauss_memLp (by positivity) (tree_cost_const h n E.ms b0.le f)
  exact ⟨T.1, fun i hi => ⟨(T.2 i hi).1, fun C avar hA =>
      ((T.2 i hi).2 (gauss_var i) C hA).2.trans ((T.2 i hi).2 (gauss_var i) C hA).1⟩⟩

end Ray

end RTS.TextAdjFloor
