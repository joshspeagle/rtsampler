import RTS.Adjusted.NoisyTests.SequentialGaussian
import RTS.Adjusted.NoisyTests.PenaltyExample

/-!
# An example for sequential rules (paper: `prop:f-batch-tests`, part (ii))

A penalty test in two stages. With a uniform `u`, the rule draws one term `y₀` and accepts if `u < a₁/2`, where `a₁` is the
acceptance probability of the penalty test on `y₀`. Otherwise it draws `y₁` and accepts if `u < (a₁ + a₂)/2`, where `a₂` is
the acceptance probability of the penalty test on the mean `(y₀ + y₁)/2`. Whether the second term is drawn depends on the
first. The acceptance probability is the average of those of two penalty tests, so detailed balance holds at every log ratio.

On the target with mass `1/2` on each of `±(1, …, 1)` and the proposal `x' = -x`, every hypothesis of `SeqGauss.sequential`
holds and the conclusions are inequalities between explicit numbers.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.SeqExample

open TestChain AnyProposal SeqRule SeqPair SeqChain SeqGauss ExPenalty EssSharp

/-! ### The rule -/

/-- Half the acceptance probability of the penalty test on the first term. -/
noncomputable def g1 (v : ℝ≥0) (y : ℝ) : ℝ := min 1 (exp (-(y + v / 2))) / 2

/-- The same, plus half the acceptance probability of the penalty test on the mean of two terms, whose variance is `v / 2`. -/
noncomputable def g2 (v : ℝ≥0) (y y' : ℝ) : ℝ := g1 v y + min 1 (exp (-((y + y') / 2 + v / 4))) / 2

theorem g1_nonneg (v : ℝ≥0) (y : ℝ) : 0 ≤ g1 v y := by unfold g1; positivity

theorem g1_le (v : ℝ≥0) (y : ℝ) : g1 v y ≤ 1 / 2 := by
  have := min_le_left 1 (exp (-(y + v / 2)))
  unfold g1; linarith

theorem g1_le_g2 (v : ℝ≥0) (y y' : ℝ) : g1 v y ≤ g2 v y y' := by
  have : 0 ≤ min 1 (exp (-((y + y') / 2 + v / 4))) := by positivity
  unfold g2; linarith

theorem g2_le (v : ℝ≥0) (y y' : ℝ) : g2 v y y' ≤ 1 := by
  have := min_le_left 1 (exp (-((y + y') / 2 + v / 4)))
  have := g1_le v y
  unfold g2; linarith

/-- The decisions. -/
noncomputable def act (v : ℝ≥0) : (n : ℕ) → unitInterval × (Fin n → ℝ) → Act
  | 0, _ => .next
  | 1, p => if (p.1 : ℝ) < g1 v (p.2 0) then .accept else .next
  | 2, p => if (p.1 : ℝ) < g2 v (p.2 0) (p.2 1) then .accept else .reject
  | _ + 3, _ => .reject

theorem measurable_act {Z : Type*} [MeasurableSpace Z] {v : Z → ℝ≥0} (hv : Measurable v) :
    ∀ n, Measurable fun p : Z × (unitInterval × (Fin n → ℝ)) => act (v p.1) n p.2
  | 0 => measurable_const
  | 1 => by
    refine Measurable.ite (measurableSet_lt (by fun_prop) ?_) measurable_const measurable_const
    unfold g1; fun_prop
  | 2 => by
    refine Measurable.ite (measurableSet_lt (by fun_prop) ?_) measurable_const measurable_const
    unfold g2 g1; fun_prop
  | _ + 3 => measurable_const

/-- The two-stage test. -/
noncomputable def twoStage (v : ℝ≥0) : Rule unitInterval ℝ where
  act := act v
  meas n := (measurable_act (Z := Unit) (v := fun _ => v) measurable_const n).comp
    (measurable_const (a := ()) |>.prodMk measurable_id)

theorem joint {Z : Type*} [MeasurableSpace Z] {v : Z → ℝ≥0} (hv : Measurable v) : Joint fun z => twoStage (v z) :=
    measurable_act hv

theorem accepts_eq (v : ℝ≥0) : (twoStage v).accepts = {ω | (ω.1 : ℝ) < g2 v (ω.2 0) (ω.2 1)} := by
  ext ω
  simp only [Rule.accepts, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, h, -⟩
    match n, h with
    | 1, h =>
      by_contra c
      have : ¬ (ω.1 : ℝ) < g1 v (ω.2 0) := fun k => c (k.trans_le (g1_le_g2 _ _ _))
      simp [twoStage, act, hist, this] at h
    | 2, h =>
      by_contra c
      simp [twoStage, act, hist, c] at h
  · intro h
    by_cases c : (ω.1 : ℝ) < g1 v (ω.2 0)
    · refine ⟨1, by simp [twoStage, act, hist, c], fun k hk => ?_⟩
      obtain rfl : k = 0 := by omega
      rfl
    · refine ⟨2, by simp [twoStage, act, hist, h], fun k hk => ?_⟩
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · rfl
      · simp [twoStage, act, hist, c]

/-- A uniform variable falls below a function of the terms with the mean of that function as probability. -/
theorem run_lt (P : Measure ℝ) [IsProbabilityMeasure P] {g : (ℕ → ℝ) → ℝ} (hg : Measurable g) (g0 : ∀ y, 0 ≤ g y)
    (g1 : ∀ y, g y ≤ 1) : run volume P {ω : unitInterval × (ℕ → ℝ) | (ω.1 : ℝ) < g ω.2} =
      ∫⁻ y, ENNReal.ofReal (g y) ∂Measure.infinitePi fun _ : ℕ => P := by
  have m : MeasurableSet {ω : unitInterval × (ℕ → ℝ) | (ω.1 : ℝ) < g ω.2} := measurableSet_lt (by fun_prop) (by fun_prop)
  rw [run, Measure.prod_apply_symm m]
  refine lintegral_congr fun y => ?_
  have : (fun u : unitInterval => (u, y)) ⁻¹' {ω | (ω.1 : ℝ) < g ω.2} = Set.Iio ⟨g y, g0 y, g1 y⟩ := by
    ext u; simp [← Subtype.coe_lt_coe]
  rw [this, unitInterval.volume_Iio]

/-- The penalty test on a term `y` with variance `s²`. -/
theorem lintegral_m (s : ℝ≥0) (w : ℝ) : ∫⁻ y, Penalty.m (y + (s : ℝ) ^ 2 / 2) ∂gaussianReal w (s ^ 2) = Penalty.accN s w := by
  have e : gaussianReal w (s ^ 2) = (gaussianReal 0 1).map fun ξ => w + (s : ℝ) * ξ := by
    rw [show (fun ξ : ℝ => w + (s : ℝ) * ξ) = (w + ·) ∘ ((s : ℝ) * ·) from rfl, ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · simp
    · ext; simp
  rw [e, lintegral_map (by fun_prop) (by fun_prop), Penalty.accN]
  refine lintegral_congr fun ξ => ?_
  congr 1; ring

theorem mean_two (w : ℝ) (v : ℝ≥0) :
    (Measure.infinitePi fun _ : ℕ => gaussianReal w v).map (fun y => (y 0 + y 1) / 2) = gaussianReal w (v / 2) := by
  have i : IndepFun (fun y : ℕ → ℝ => y 0) (fun y : ℕ → ℝ => y 1) (Measure.infinitePi fun _ : ℕ => gaussianReal w v) :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal w v) (X := fun _ x => x) fun _ => measurable_id).indepFun (by norm_num)
  have h := gaussianReal_add_gaussianReal_of_indepFun i
    (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal w v) 0).hasLaw
    (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal w v) 1).hasLaw
  have c : (fun y : ℕ → ℝ => (y 0 + y 1) / 2) = (· / 2) ∘ ((fun y : ℕ → ℝ => y 0) + fun y => y 1) := rfl
  rw [c, ← Measure.map_map (by fun_prop) (by fun_prop), h, gaussianReal_map_div_const]
  congr 1
  · ring
  · ext; push_cast; ring

/-- The two-stage test accepts with the average probability of the penalty tests with one and with two terms. -/
theorem prob_twoStage (v : ℝ≥0) (w : ℝ) : (twoStage v).prob volume (gaussianReal w v) =
    2⁻¹ * Penalty.accN (NNReal.sqrt v) w + 2⁻¹ * Penalty.accN (NNReal.sqrt (v / 2)) w := by
  have p : ∀ y : ℕ → ℝ, ENNReal.ofReal (g2 v (y 0) (y 1)) =
      2⁻¹ * Penalty.m (y 0 + (NNReal.sqrt v : ℝ) ^ 2 / 2) + 2⁻¹ *
        Penalty.m ((y 0 + y 1) / 2 + (NNReal.sqrt (v / 2) : ℝ) ^ 2 / 2) := fun y => by
    have s1 : (NNReal.sqrt v : ℝ) ^ 2 = v := by exact_mod_cast NNReal.sq_sqrt v
    have s2 : (NNReal.sqrt (v / 2) : ℝ) ^ 2 = v / 2 := by exact_mod_cast NNReal.sq_sqrt (v / 2)
    have h : ∀ x : ℝ, ENNReal.ofReal (x / 2) = 2⁻¹ * ENNReal.ofReal x := fun x => by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, mul_comm]; rfl
    rw [g2, g1, ENNReal.ofReal_add (by positivity) (by positivity), h, h, s1, s2, Penalty.m, Penalty.m]
    congr 6; ring
  have m1 : Measurable fun y : ℕ → ℝ => g2 v (y 0) (y 1) := by unfold g2 g1; fun_prop
  rw [Rule.prob, accepts_eq, run_lt (g := fun y => g2 v (y 0) (y 1)) _ m1 (fun y => (g1_nonneg _ _).trans (g1_le_g2 _ _ _))
    fun y => g2_le _ _ _]
  simp only [p]
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
  congr 2
  · have e := (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal w v) 0).map_eq
    have := lintegral_map (μ := Measure.infinitePi fun _ : ℕ => gaussianReal w v) (g := fun y : ℕ → ℝ => y 0)
      (f := fun x : ℝ => Penalty.m (x + (NNReal.sqrt v : ℝ) ^ 2 / 2)) (by fun_prop) (by fun_prop)
    rw [← this, show Measure.map (fun y : ℕ → ℝ => y 0) _ = gaussianReal w v from e, ← lintegral_m, NNReal.sq_sqrt]
  · have := lintegral_map (μ := Measure.infinitePi fun _ : ℕ => gaussianReal w v) (g := fun y : ℕ → ℝ => (y 0 + y 1) / 2)
      (f := fun x : ℝ => Penalty.m (x + (NNReal.sqrt (v / 2) : ℝ) ^ 2 / 2)) (by fun_prop) (by fun_prop)
    rw [← this, mean_two, ← lintegral_m, NNReal.sq_sqrt]

theorem balanced (v : ℝ≥0) (w : ℝ) : SeqPair.Balanced (twoStage v) volume (fun w => gaussianReal w v) w := by
  rw [SeqPair.Balanced, prob_twoStage, prob_twoStage, ← accN_balance (NNReal.sqrt v) w, ← accN_balance (NNReal.sqrt (v / 2)) w]
  ring

/-- The mean number of terms is two minus the probability that the first term is enough. -/
theorem terms_twoStage (v : ℝ≥0) (w : ℝ) :
    (twoStage v).terms volume (gaussianReal w v) + 2⁻¹ * Penalty.accN (NNReal.sqrt v) w = 2 := by
  have r1 : (twoStage v).reach 1 = Set.univ := by
    ext ω; simp only [Rule.reach, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro k hk
    obtain rfl : k = 0 := by omega
    rfl
  have r2 : (twoStage v).reach 2 = {ω | (ω.1 : ℝ) < g1 v (ω.2 0)}ᶜ := by
    ext ω; simp only [Rule.reach, Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · intro h c
      have := h 1 (by norm_num)
      simp [twoStage, act, hist, c] at this
    · intro c k hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · rfl
      · simp [twoStage, act, hist, c]
  have r3 : ∀ n ∉ range 2, run volume (gaussianReal w v) ((twoStage v).reach (n + 1)) = 0 := fun n hn => by
    rw [mem_range, not_lt] at hn
    have : (twoStage v).reach (n + 1) = ∅ := by
      ext ω; simp only [Rule.reach, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have := h 2 (by omega)
      by_cases c : (ω.1 : ℝ) < g2 v (ω.2 0) (ω.2 1) <;> simp [twoStage, act, hist, c] at this
    rw [this, measure_empty]
  have m1 : Measurable fun y : ℕ → ℝ => g1 v (y 0) := by unfold g1; fun_prop
  have m : MeasurableSet {ω : unitInterval × (ℕ → ℝ) | (ω.1 : ℝ) < g1 v (ω.2 0)} :=
    measurableSet_lt (by fun_prop) (m1.comp measurable_snd)
  have p : run volume (gaussianReal w v) {ω : unitInterval × (ℕ → ℝ) | (ω.1 : ℝ) < g1 v (ω.2 0)} =
      2⁻¹ * Penalty.accN (NNReal.sqrt v) w := by
    rw [run_lt (g := fun y => g1 v (y 0)) _ m1 (fun y => g1_nonneg _ _) fun y => (g1_le _ _).trans (by norm_num)]
    have h : ∀ y : ℕ → ℝ, ENNReal.ofReal (g1 v (y 0)) = 2⁻¹ * Penalty.m (y 0 + (NNReal.sqrt v : ℝ) ^ 2 / 2) := fun y => by
      have s1 : (NNReal.sqrt v : ℝ) ^ 2 = v := by exact_mod_cast NNReal.sq_sqrt v
      rw [g1, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, s1, Penalty.m, mul_comm]; rfl
    simp only [h]
    rw [lintegral_const_mul _ (by fun_prop)]
    have e := (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal w v) 0).map_eq
    have := lintegral_map (μ := Measure.infinitePi fun _ : ℕ => gaussianReal w v) (g := fun y : ℕ → ℝ => y 0)
      (f := fun x : ℝ => Penalty.m (x + (NNReal.sqrt v : ℝ) ^ 2 / 2)) (by fun_prop) (by fun_prop)
    rw [← this, show Measure.map (fun y : ℕ → ℝ => y 0) _ = gaussianReal w v from e, ← lintegral_m, NNReal.sq_sqrt]
  rw [Rule.terms_eq, tsum_eq_sum r3, sum_range_succ, sum_range_succ, sum_range_zero, zero_add, r1, r2, measure_univ, ← p,
      add_assoc,
    add_comm (run _ _ _ᶜ), measure_add_measure_compl m, measure_univ, one_add_one_eq_two]

/-! ### The chain -/

variable {D : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin D)

/-- The proposal `x' = -x`, accepted with probability `a`. -/
theorem flip_apply {A : Eu × Eu → ℝ≥0∞} (hA : Measurable A) (A1 : ∀ z, A z ≤ 1) {a : ℝ} {x : Eu}
    (hx : A (x, -x) = ENNReal.ofReal a) :
    mh refl A hA x = ENNReal.ofReal a • Measure.dirac (-x) + (1 - ENNReal.ofReal a) • Measure.dirac x := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have m : Measurable fun y : Eu => A (x, y) * g y + (1 - A (x, y)) * g x := by
    have := hA.comp (measurable_prodMk_left (x := x))
    exact (this.mul hg).add ((measurable_const.sub this).mul_const _)
  have k : ∫⁻ y, (A (x, y) * g y + (1 - A (x, y)) * g x) ∂refl x = _ := Kernel.lintegral_deterministic' measurable_neg m
  rw [lintegral_mh A1 x hg, k, hx, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hg,
    lintegral_dirac' _ hg]
  rfl

theorem flip_eigen {A : Eu × Eu → ℝ≥0∞} (hA : Measurable A) (A1 : ∀ z, A z ≤ 1) {a : ℝ} (a0 : 0 < a) (a1 : a < 1) (i : Fin D)
    {x : Eu} (hx : A (x, -x) = ENNReal.ofReal a) :
    ∫ z, z i ∂mh refl A hA x = (1 - 2 * a) * x i := by
  have t1 : (1 : ℝ≥0∞) - ENNReal.ofReal a = ENNReal.ofReal (1 - a) := by rw [ENNReal.ofReal_sub _ a0.le, ENNReal.ofReal_one]
  rw [flip_apply hA A1 hx, t1, integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal a0.le, ENNReal.toReal_ofReal (by linarith)]
  simp only [PiLp.neg_apply, smul_eq_mul]; ring

/-- The squared jump is `4a` and the asymptotic variance is `(1 - a)/a` in every coordinate. -/
theorem flip_jump {A : Eu × Eu → ℝ≥0∞} (hA : Measurable A) (A1 : ∀ z, A z ≤ 1) {a : ℝ} (a0 : 0 < a) (a1 : a < 1)
    (h1 : A (e1, -e1) = ENNReal.ofReal a) (h2 : A (-e1, e1) = ENNReal.ofReal a) (hr : (mh refl A hA).IsReversible two)
      (i : Fin D) :
    ejump (mh refl A hA) two i = ENNReal.ofReal (4 * a) ∧
      ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu}
        (_ : ReversibleChain.Chain Q ℱ (mh refl A hA) two x),
        Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 ((1 - a) / a)) := by
  have := isMarkov_mh (q := (refl : Kernel Eu Eu)) (hA := hA) A1
  have inv : (mh refl A hA).Invariant two := hr.invariant
  have hm : ∫ x : Eu, x i ∂two = 0 := by rw [integral_two]; simp
  have k2 := flip_eigen hA A1 a0 a1 i (x := -e1) (by rw [neg_neg]; exact h2)
  have hl : |1 - 2 * a| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have ev : ∀ᵐ x ∂(two : Measure Eu), ∫ z, z i ∂mh refl A hA x = (1 - 2 * a) * x i := ae_two (flip_eigen hA A1 a0 a1 i h1) k2
  constructor
  · obtain ⟨J, -, -⟩ := eigen (exists_chain (mh refl A hA) two) inv (memLp_coord i) hm hl ev
    rw [var_coord] at J
    have L : MemLp (fun z : Eu × Eu => z.2 i - z.1 i) 2 (two ⊗ₘ mh refl A hA) :=
      ((memLp_coord i).comp_measurePreserving (ReversibleChain.mp_snd inv)).sub
        ((memLp_coord i).comp_measurePreserving ReversibleChain.mp_fst)
    rw [ejump, ← ofReal_integral_eq_lintegral_ofReal L.integrable_sq (.of_forall fun _ => sq_nonneg _), J]
    congr 1; ring
  · intro Ω m0 Q _ ℱ x C
    obtain ⟨-, T, -⟩ := eigen C inv (memLp_coord i) hm hl ev
    rw [var_coord] at T
    have e : 1 * (1 + (1 - 2 * a)) / (1 - (1 - 2 * a)) = (1 - a) / a := by field_simp; ring
    rw [e] at T; exact T

/-- The variance of a term: `σ₁² |x' - x|²`. -/
noncomputable def var (σ2 : ℝ) (z : Eu × Eu) : ℝ≥0 := (σ2 * ‖z.2 - z.1‖ ^ 2).toNNReal

theorem measurable_var (σ2 : ℝ) : Measurable (var (D := D) σ2) := by
  have : Measurable fun z : Eu × Eu => σ2 * ‖z.2 - z.1‖ ^ 2 := by fun_prop
  exact this.real_toNNReal

theorem var_swap (σ2 : ℝ) (z : Eu × Eu) : var σ2 z.swap = var σ2 z := by
  rw [var, var, Prod.fst_swap, Prod.snd_swap, norm_sub_rev]

variable {σ2 : ℝ}

theorem var_pair (σ0 : 0 < σ2) {x : Eu} (hx : ‖x‖ ^ 2 = D) : (var σ2 (x, -x) : ℝ) = 4 * (D * σ2) := by
  rw [var, Real.coe_toNNReal _ (by positivity)]
  have : ‖-x - x‖ ^ 2 = 4 * D := by
    rw [show -x - x = (-2 : ℝ) • x by rw [neg_smul, two_smul]; abel, norm_smul, mul_pow, hx]; norm_num
  change σ2 * ‖-x - x‖ ^ 2 = _
  rw [this]; ring

/-- The penalty test on the mean of `b` terms accepts the proposal `x' = -x` with probability `2Φ(-(Dσ₁²/b)^{1/2})`. -/
theorem accN_pair (σ0 : 0 < σ2) {b : ℝ≥0} (b0 : b ≠ 0) {x : Eu} (hx : ‖x‖ ^ 2 = D) :
    Penalty.accN (NNReal.sqrt (var σ2 (x, -x) / b)) 0 = ENNReal.ofReal (acp D σ2 b) := by
  have b1 : (0 : ℝ) < b := by positivity
  rw [accN_zero, acp]
  congr 3
  rw [Real.coe_sqrt, NNReal.coe_div, var_pair σ0 hx, show 4 * (D * σ2) / (b : ℝ) = 2 ^ 2 * (D * σ2 / b) by ring,
    sqrt_mul (by positivity), sqrt_sq two_pos.le]
  ring

/-- The acceptance probability of the example, the average of `2Φ(-(Dσ₁²)^{1/2})` and `2Φ(-(Dσ₁²/2)^{1/2})`. -/
noncomputable def ap (D : ℕ) (σ2 : ℝ) : ℝ := (acp D σ2 1 + acp D σ2 2) / 2

/-- The mean number of terms of the example. -/
noncomputable def mt (D : ℕ) (σ2 : ℝ) : ℝ := 2 - acp D σ2 1 / 2

theorem prob_pair (σ0 : 0 < σ2) {x : Eu} (hx : ‖x‖ ^ 2 = D) :
    (twoStage (var σ2 (x, -x))).prob volume (normal (var σ2) (x, -x) 0) = ENNReal.ofReal (ap D σ2) := by
  have h1 := accN_pair (D := D) σ0 one_ne_zero hx
  have h2 := accN_pair (D := D) σ0 (b := 2) two_ne_zero hx
  rw [div_one] at h1
  have a1 := acp_pos (D := D) (σ2 := σ2) (b := 1)
  have a2 := acp_pos (D := D) (σ2 := σ2) (b := 2)
  change (twoStage (var σ2 (x, -x))).prob volume (gaussianReal 0 (var σ2 (x, -x))) = _
  rw [prob_twoStage, h1, h2, ap, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.ofReal_add a1.le a2.le,
    ENNReal.div_eq_inv_mul, mul_add]
  rfl

theorem terms_pair (hD : 0 < D) (σ0 : 0 < σ2) {x : Eu} (hx : ‖x‖ ^ 2 = D) :
    (twoStage (var σ2 (x, -x))).terms volume (normal (var σ2) (x, -x) 0) = ENNReal.ofReal (mt D σ2) := by
  have h1 := accN_pair (D := D) σ0 one_ne_zero hx
  rw [div_one] at h1
  have a1 := acp_pos (D := D) (σ2 := σ2) (b := 1)
  have a2 := acp_lt hD σ0 one_pos
  have h := terms_twoStage (var σ2 (x, -x)) 0
  have e : (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal (acp D σ2 1) = ENNReal.ofReal (acp D σ2 1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]
  rw [h1, NNReal.coe_one, e] at h
  change (twoStage (var σ2 (x, -x))).terms volume (gaussianReal 0 (var σ2 (x, -x))) = _
  rw [mt, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_ofNat]
  exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h

/-- **`prop:f-batch-tests`(ii) applies**, with a rule whose number of terms depends on the first one. The last two inequalities are
the bound on the squared jump, `4a ≤ 4 E N / (Dσ₁²)`, and the bound on the cost of an effective sample. -/
theorem applies (hD : 0 < D) (σ0 : 0 < σ2) : 0 < ap D σ2 ∧ ap D σ2 < 1 ∧
    4 * ap D σ2 ≤ 4 * mt D σ2 / (D * σ2) ∧ (4 - 4 * ap D σ2) * (D * σ2) / 4 ≤ (1 - ap D σ2) / ap D σ2 * mt D σ2 ∧
      D * σ2 - mt D σ2 ≤ (4 - 4 * ap D σ2) * (D * σ2) / 4 := by
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have a1 := acp_pos (D := D) (σ2 := σ2) (b := 1)
  have a2 := acp_pos (D := D) (σ2 := σ2) (b := 2)
  have b1 := acp_lt hD σ0 one_pos
  have b2 := acp_lt hD σ0 two_pos
  have p0 : 0 < ap D σ2 := by unfold ap; positivity
  have p1 : ap D σ2 < 1 := by unfold ap; linarith
  have m0 : 0 < mt D σ2 := by unfold mt; linarith
  have n1 : ‖(e1 : Eu)‖ ^ 2 = D := norm_e1
  have n2 : ‖(-e1 : Eu)‖ ^ 2 = D := by rw [norm_neg, norm_e1]
  have mv := measurable_var (D := D) σ2
  have hR := joint mv
  have mt' : Measurable fun z : Eu × Eu => (twoStage (var σ2 z)).terms volume (normal (var σ2) z 0) :=
    hR.measurable_terms (m := fun _ => 0) measurable_const mv
  have eN : meanTerms two refl Set.univ volume (fun z : Eu × Eu => twoStage (var σ2 z)) (normal (var σ2)) (fun _ => 0) =
      ENNReal.ofReal (mt D σ2) := by
    have t := terms_pair hD σ0 n2
    rw [neg_neg] at t
    rw [meanTerms, Measure.restrict_univ, lintegral_pair mt', terms_pair hD σ0 n1, t, ← two_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  obtain ⟨hA, hr, -, H⟩ := sequential (μ := two) (q := (refl : Kernel Eu Eu)) MeasurableSet.univ (fun _ => Iff.rfl) flip mv
    (var_swap σ2) σ0 (fun z => (Real.coe_toNNReal _ (by positivity)).ge) hR (fun z => by rw [var_swap])
    (fun z _ w => balanced (var σ2 z) w) (by rw [eN]; exact ENNReal.ofReal_ne_top)
  have ac : ∀ z : Eu × Eu, SeqChain.acc Set.univ volume (fun z : Eu × Eu => twoStage (var σ2 z)) (normal (var σ2))
      (fun _ => 0) z =
      (twoStage (var σ2 z)).prob volume (normal (var σ2) z 0) := fun z => Set.indicator_of_mem (Set.mem_univ z) _
  have A1 : ∀ z : Eu × Eu, SeqChain.acc Set.univ volume (fun z : Eu × Eu => twoStage (var σ2 z)) (normal (var σ2))
      (fun _ => 0) z ≤ 1 :=
    fun z => (ac z).trans_le (prob_le_one _ _)
  have q2 := prob_pair σ0 n2
  rw [neg_neg] at q2
  have := isMarkov_mh (q := (refl : Kernel Eu Eu)) (hA := hA) A1
  have J := flip_jump hA A1 p0 p1 ((ac _).trans (prob_pair σ0 n1)) ((ac _).trans q2) hr
  obtain ⟨h1, h2⟩ := H ⟨0, hD⟩ fun j => ((J _).1.trans (J j).1.symm).le
  have C := exists_chain (mh refl _ hA) two
  have h3 := h2 (var_coord _) C ((J _).2 C)
  rw [(J _).1, eN, ENNReal.toReal_ofReal m0.le] at h1 h3
  rw [ENNReal.toReal_ofReal (by positivity)] at h3
  exact ⟨p0, p1, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1, h3.2.1, h3.2.2⟩

end RTS.SeqExample
