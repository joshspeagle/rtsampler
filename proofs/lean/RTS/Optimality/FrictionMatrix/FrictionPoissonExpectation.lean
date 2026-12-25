import RTS.Optimality.FrictionMatrix.FrictionMatrixDefs

/-!
# The Poisson equation for a friction matrix, part 1: the expectation after many steps (paper: `thm:friction-matrix`)

`FricDefs.Op s Q h f z` is the expectation of `f` after one step of the chain from `z`. This module has what follows from the energy
`V` alone, for `0 < h ≤ h₀` and for functions `|f| ≤ A exp (θ V)` with `θ ≤ θ₀`:
* `op_int`, `op_gr`: the expectation exists, is measurable and at most `A exp (θ ((1 - κ h) V + K h))`.
* `it_gr`: after `m` steps the bound is `A exp (θ K / κ) exp (θ (1 - κ h)^m V)`. It is uniform in `m`.
* `it_add`, `it_smul`, `it_const`, `it_sum`: the iterates are linear.
* `sc_it`: with `Keep` the iterates preserve the class of smooth functions of slow growth.

The parts `FripUnif`, `FripSum`, `FripTaylor`, `FripLiouville` and `FripSolve` build on it.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.FripOp

open DerivNorm StepExpansion FricDefs
open Schedules (Gr)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {s : E → E} {Q : E → F →L[ℝ] E} {V : E × E → ℝ} {κ K c θ₀ h₀ : ℝ}

theorem cont_fr (cQ : Continuous Q) : Continuous (fr Q) := by
  unfold fr
  exact cQ.clm_comp ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := F) (F := E)).continuous.comp cQ)

/-- One step depends continuously on the state and on the noise. -/
theorem cont_st (cs : Continuous s) (cQ : Continuous Q) (h : ℝ) : Continuous fun p : (E × E) × F => stQ s Q h p.1 p.2 := by
  have k : Continuous fun p : (E × E) × F => p.1.1 := continuous_fst.comp continuous_fst
  have l : Continuous fun p : (E × E) × F => p.1.2 := continuous_snd.comp continuous_fst
  have a : Continuous fun p : (E × E) × F => fr Q p.1.1 p.1.2 := ((cont_fr cQ).comp k).clm_apply l
  have b : Continuous fun p : (E × E) × F => Q p.1.1 p.2 := (cQ.comp k).clm_apply continuous_snd
  have v : Continuous fun p : (E × E) × F => vlQ s Q h p.1 p.2 :=
    (l.add (((cs.comp k).sub a).const_smul h)).add (b.const_smul _)
  exact (k.add (v.const_smul h)).prodMk v

theorem cont_st1 (cs : Continuous s) (cQ : Continuous Q) (h : ℝ) (z : E × E) : Continuous fun ζ : F => stQ s Q h z ζ :=
  (cont_st cs cQ h).comp (continuous_const.prodMk continuous_id)

/-- Functions of slow growth are bounded by every exponential of the energy. -/
theorem sc_dn {f : E × E → ℝ} (hf : SC V f) (k : ℕ) {θ : ℝ} (θ0 : 0 < θ) : ∃ A, 0 ≤ A ∧ ∀ z, dn k f z ≤ A * exp (θ * V z) := by
  obtain ⟨A, A0, hA⟩ := hf.2 k θ θ0
  exact ⟨A, A0, fun z => (le_abs_self _).trans (hA z)⟩

variable [MeasurableSpace F] [BorelSpace F]

/-- The exponential of the energy after one step is integrable, and its mean decreases. -/
theorem exp_int (H : Energy s Q V κ K c θ₀ h₀) (cs : Continuous s) (cQ : Continuous Q) {θ h : ℝ} (a0 : 0 ≤ θ) (a1 : θ ≤ θ₀)
    (b0 : 0 < h) (b1 : h ≤ h₀) (z : E × E) : Integrable (fun ζ => exp (θ * V (stQ s Q h z ζ))) (stdGaussian F) ∧
      ∫ ζ, exp (θ * V (stQ s Q h z ζ)) ∂stdGaussian F ≤ exp (θ * ((1 - κ * h) * V z + K * h)) := by
  have l := H.step θ a0 a1 h b0 b1 z
  have m : Continuous fun ζ => exp (θ * V (stQ s Q h z ζ)) :=
    continuous_exp.comp ((H.cont.comp (cont_st1 cs cQ h z)).const_mul θ)
  have i : Integrable (fun ζ => exp (θ * V (stQ s Q h z ζ))) (stdGaussian F) := ⟨m.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (exp_pos _).le)]
    exact l.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨i, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (exp_pos _).le) m.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (exp_pos _).le l

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace F] [BorelSpace F] in
theorem gr_nonneg {θ A : ℝ} {f : E × E → ℝ} (hf : Gr V θ A f) : 0 ≤ A :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hf.2 0)) (exp_pos _)

omit [MeasurableSpace F] [BorelSpace F] in
theorem sc_gr {f : E × E → ℝ} (hf : SC V f) {θ : ℝ} (θ0 : 0 < θ) : ∃ A, Gr V θ A f := by
  obtain ⟨A, -, hA⟩ := hf.slow' θ θ0
  exact ⟨A, hf.1.continuous.measurable, hA⟩

/-- The expectation after one step exists. -/
theorem op_int (H : Energy s Q V κ K c θ₀ h₀) (cs : Continuous s) (cQ : Continuous Q) {θ h : ℝ} (a0 : 0 ≤ θ) (a1 : θ ≤ θ₀)
    (b0 : 0 < h) (b1 : h ≤ h₀) {A : ℝ} {f : E × E → ℝ} (hf : Gr V θ A f) (z : E × E) :
    Integrable (fun ζ => f (stQ s Q h z ζ)) (stdGaussian F) :=
  ((exp_int H cs cQ a0 a1 b0 b1 z).1.const_mul A).mono' (hf.1.comp (cont_st1 cs cQ h z).measurable).aestronglyMeasurable
    (.of_forall fun _ => hf.2 _)

theorem op_meas (cs : Continuous s) (cQ : Continuous Q) (h : ℝ) {f : E × E → ℝ} (mf : Measurable f) : Measurable (Op s Q h f) := by
  have m : StronglyMeasurable fun p : (E × E) × F => f (stQ s Q h p.1 p.2) :=
    (mf.comp (cont_st cs cQ h).measurable).stronglyMeasurable
  exact m.integral_prod_right'.measurable

/-- **One step.** The bound of the expectation improves with the energy. -/
theorem op_gr (H : Energy s Q V κ K c θ₀ h₀) (cs : Continuous s) (cQ : Continuous Q) {θ h : ℝ} (a0 : 0 ≤ θ) (a1 : θ ≤ θ₀)
    (b0 : 0 < h) (b1 : h ≤ h₀) {A : ℝ} {f : E × E → ℝ} (hf : Gr V θ A f) (z : E × E) :
    |Op s Q h f z| ≤ A * exp (θ * ((1 - κ * h) * V z + K * h)) := by
  obtain ⟨i, l⟩ := exp_int H cs cQ a0 a1 b0 b1 z
  have b : ∀ ζ, ‖f (stQ s Q h z ζ)‖ ≤ A * exp (θ * V (stQ s Q h z ζ)) := fun ζ => hf.2 _
  refine (norm_integral_le_of_norm_le (i.const_mul A) (.of_forall b)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left l (gr_nonneg hf)

omit [MeasurableSpace E] [BorelSpace E] in
theorem fac (H : Energy s Q V κ K c θ₀ h₀) {h : ℝ} (b0 : 0 < h) (b1 : h ≤ h₀) : 0 ≤ 1 - κ * h ∧ 1 - κ * h ≤ 1 := by
  have := mul_pos H.κ0 b0
  have := mul_le_mul_of_nonneg_left b1 H.κ0.le
  constructor <;> linarith [H.κh]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The total of the constants of the single steps. -/
theorem geo (H : Energy s Q V κ K c θ₀ h₀) {h : ℝ} (b0 : 0 < h) (b1 : h ≤ h₀) (m : ℕ) :
    K * h * ∑ i ∈ range m, (1 - κ * h) ^ i ≤ K / κ := by
  have e := mul_neg_geom_sum (1 - κ * h) m
  have p := pow_nonneg (fac H b0 b1).1 m
  have κ0 := H.κ0
  rw [le_div_iff₀ κ0]
  calc _ = K * ((1 - (1 - κ * h)) * ∑ i ∈ range m, (1 - κ * h) ^ i) := by ring
    _ ≤ K * 1 := by rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) H.K0
    _ = K := mul_one K

/-- **Many steps.** The bound of the expectation is uniform in the number of steps, and the exponent decreases. -/
theorem it_gr (H : Energy s Q V κ K c θ₀ h₀) (cs : Continuous s) (cQ : Continuous Q) {θ h : ℝ} (a0 : 0 ≤ θ) (a1 : θ ≤ θ₀)
    (b0 : 0 < h) (b1 : h ≤ h₀) {A : ℝ} {f : E × E → ℝ} (hf : Gr V θ A f) (m : ℕ) :
    Gr V (θ * (1 - κ * h) ^ m) (A * exp (θ * (K / κ))) ((Op s Q h)^[m] f) := by
  obtain ⟨q0, q1⟩ := fac H b0 b1
  have key : ∀ m, Gr V (θ * (1 - κ * h) ^ m) (A * exp (θ * (K * h * ∑ i ∈ range m, (1 - κ * h) ^ i))) ((Op s Q h)^[m] f) := by
    intro m
    induction m with
    | zero => simpa using hf
    | succ m ih =>
      have p0 := pow_nonneg q0 m
      have t0 : 0 ≤ θ * (1 - κ * h) ^ m := mul_nonneg a0 p0
      have t1 : θ * (1 - κ * h) ^ m ≤ θ₀ := (mul_le_of_le_one_right a0 (pow_le_one₀ q0 q1)).trans a1
      rw [Function.iterate_succ_apply']
      refine ⟨op_meas cs cQ h ih.1, fun z => (op_gr H cs cQ t0 t1 b0 b1 ih z).trans (le_of_eq ?_)⟩
      rw [mul_assoc A, mul_assoc A, ← exp_add, ← exp_add, sum_range_succ]
      congr 2; ring
  refine ⟨(key m).1, fun z => ((key m).2 z).trans ?_⟩
  have := geo H b0 b1 m
  have := gr_nonneg hf
  gcongr

/-- The bound with the same exponent. -/
theorem it_gr' (H : Energy s Q V κ K c θ₀ h₀) (cs : Continuous s) (cQ : Continuous Q) {θ h : ℝ} (a0 : 0 ≤ θ) (a1 : θ ≤ θ₀)
    (b0 : 0 < h) (b1 : h ≤ h₀) {A : ℝ} {f : E × E → ℝ} (hf : Gr V θ A f) (m : ℕ) :
    Gr V θ (A * exp (θ * (K / κ))) ((Op s Q h)^[m] f) := by
  obtain ⟨q0, q1⟩ := fac H b0 b1
  have g := it_gr H cs cQ a0 a1 b0 b1 hf m
  refine ⟨g.1, fun z => (g.2 z).trans ?_⟩
  have := gr_nonneg hf
  have := H.nonneg z
  have := mul_le_of_le_one_right a0 (pow_le_one₀ q0 q1 (n := m))
  gcongr

section linear

variable {θ h A B : ℝ} {f g : E × E → ℝ}

theorem it_add (H : Energy s Q V κ K c θ₀ h₀) (cs : Continuous s) (cQ : Continuous Q) (a0 : 0 ≤ θ) (a1 : θ ≤ θ₀)
    (b0 : 0 < h) (b1 : h ≤ h₀) (hf : Gr V θ A f) (hg : Gr V θ B g) (m : ℕ) :
    (Op s Q h)^[m] (fun z => f z + g z) = fun z => (Op s Q h)^[m] f z + (Op s Q h)^[m] g z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih]; funext z
    exact integral_add (op_int H cs cQ a0 a1 b0 b1 (it_gr' H cs cQ a0 a1 b0 b1 hf m) z)
      (op_int H cs cQ a0 a1 b0 b1 (it_gr' H cs cQ a0 a1 b0 b1 hg m) z)

omit [MeasurableSpace E] [BorelSpace E] in
theorem it_smul (r : ℝ) (m : ℕ) : (Op s Q h)^[m] (fun z => r * f z) = fun z => r * (Op s Q h)^[m] f z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih]; funext z
    exact integral_const_mul r _

omit [MeasurableSpace E] [BorelSpace E] in
theorem it_const (r : ℝ) (m : ℕ) : (Op s Q h)^[m] (fun _ => r) = fun _ => r := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih]; funext z
    simp [Op]

theorem it_sum (H : Energy s Q V κ K c θ₀ h₀) (cs : Continuous s) (cQ : Continuous Q) (a0 : 0 ≤ θ) (a1 : θ ≤ θ₀)
    (b0 : 0 < h) (b1 : h ≤ h₀) {ι : Type*} (t : Finset ι) {f : ι → E × E → ℝ} (hf : ∀ i ∈ t, ∃ A, Gr V θ A (f i)) (m : ℕ) :
    (∃ A, Gr V θ A fun z => ∑ i ∈ t, f i z) ∧
      (Op s Q h)^[m] (fun z => ∑ i ∈ t, f i z) = fun z => ∑ i ∈ t, (Op s Q h)^[m] (f i) z := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨⟨0, by simpa using measurable_const, fun z => by simp⟩, ?_⟩
    simpa using it_const (s := s) (Q := Q) (h := h) 0 m
  | insert a t ha ih =>
    obtain ⟨⟨B, hB⟩, e⟩ := ih fun i hi => hf i (mem_insert_of_mem hi)
    obtain ⟨A, hA⟩ := hf a (mem_insert_self a t)
    simp only [sum_insert ha]
    refine ⟨⟨A + B, hA.1.add hB.1, fun z => ?_⟩, ?_⟩
    · rw [add_mul]; exact (abs_add_le _ _).trans (add_le_add (hA.2 z) (hB.2 z))
    · rw [it_add H cs cQ a0 a1 b0 b1 hA hB, e]

end linear

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The class is preserved** by any number of steps, for small steps `1 / n`. -/
theorem sc_it (hK : Keep s Q V) : ∃ n₁ : ℕ, 0 < n₁ ∧ ∀ n ≥ n₁, ∀ g, SC V g → ∀ m, SC V ((Op s Q (1 / n))^[m] g) := by
  obtain ⟨θ₁, θ0, h⟩ := hK 0
  obtain ⟨C, -, n₁, n0, hC⟩ := h θ₁ θ0 le_rfl 1
  refine ⟨n₁, n0, fun n hn g hg m => ?_⟩
  induction m with
  | zero => exact hg
  | succ m ih =>
    obtain ⟨A, -, hA⟩ := sc_dn ih 0 θ0
    rw [Function.iterate_succ_apply']
    exact (hC n hn 1 (by omega) _ ih A hA).1

end RTS.FripOp
