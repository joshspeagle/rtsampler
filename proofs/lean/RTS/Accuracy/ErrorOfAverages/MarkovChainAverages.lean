import RTS.Basics.MarkovChains.ReversibleChains

/-!
# Averages along a Markov chain (paper: `thm:averages`)

`x` is a Markov chain with kernel `P`, started from any law (`ReversibleChain.Chain`). For a function `u` with second moments
the increments `u(x_{k+1}) - (P u)(x_k)` are uncorrelated, and the second moment of an increment is the mean of
`P u² - (P u)²` at `x_k`. If `P u - u = h (F - β) + r`, then the average of `F` over `x_1, …, x_n` is `β` plus the end
terms, the martingale and the remainders, all divided by `n h` (`mse`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped RealInnerProductSpace ENNReal

namespace RTS.TavgChain

open ReversibleChain (Chain)

section norm

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {f g : Ω → ℝ}

/-- The norm in `L²`. -/
noncomputable def nm (Q : Measure Ω) (f : Ω → ℝ) : ℝ := √(∫ ω, f ω ^ 2 ∂Q)

theorem nm_nonneg (Q : Measure Ω) (f : Ω → ℝ) : 0 ≤ nm Q f := sqrt_nonneg _

theorem nm_sq (Q : Measure Ω) (f : Ω → ℝ) : nm Q f ^ 2 = ∫ ω, f ω ^ 2 ∂Q := sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem nm_toLp (hf : MemLp f 2 Q) : ‖hf.toLp f‖ = nm Q f := by
  have : ‖hf.toLp f‖ ^ 2 = ∫ z, f z ^ 2 ∂Q := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with z hz
    rw [hz]; simp [sq]
  rw [nm, ← this, sqrt_sq (norm_nonneg _)]

/-- The triangle inequality. -/
theorem nm_add (hf : MemLp f 2 Q) (hg : MemLp g 2 Q) : nm Q (fun ω => f ω + g ω) ≤ nm Q f + nm Q g := by
  rw [← nm_toLp hf, ← nm_toLp hg, show nm Q (fun ω => f ω + g ω) = nm Q (f + g) from rfl, ← nm_toLp (hf.add hg), MemLp.toLp_add]
  exact norm_add_le _ _

theorem nm_smul (c : ℝ) (f : Ω → ℝ) : nm Q (fun ω => c * f ω) = |c| * nm Q f := by
  simp only [nm, mul_pow]
  rw [integral_const_mul, sqrt_mul (sq_nonneg c), sqrt_sq_eq_abs]

theorem nm_const [IsProbabilityMeasure Q] (c : ℝ) : nm Q (fun _ => c) = |c| := by
  simp [nm, sqrt_sq_eq_abs]

/-- A bound for the square bounds the norm. -/
theorem nm_le {B : ℝ} (hB : 0 ≤ B) (h : ∫ ω, f ω ^ 2 ∂Q ≤ B ^ 2) : nm Q f ≤ B := by
  rw [nm]; exact (sqrt_le_sqrt h).trans (le_of_eq (sqrt_sq hB))

end norm

section chain

variable {X : Type*} [MeasurableSpace X] {P : Kernel X X} [IsMarkovKernel P] {p₀ : Measure X}
  {Ω : Type*} {m0 : MeasurableSpace Ω}
  {Q : Measure Ω} [IsProbabilityMeasure Q] {ℱ : Filtration ℕ m0} {x : ℕ → Ω → X} {u : X → ℝ}

omit [IsMarkovKernel P] [IsProbabilityMeasure Q] in
theorem meas (C : Chain Q ℱ P p₀ x) (k : ℕ) : Measurable (x k) := (C.adapted k).mono (ℱ.le k) le_rfl

omit [IsMarkovKernel P] [IsProbabilityMeasure Q] in
/-- The law of the next state on an event of the past. -/
theorem next_map (C : Chain Q ℱ P p₀ x) (k : ℕ) {F : Set Ω} (hF : MeasurableSet[ℱ k] F) :
    (Q.restrict F).map (x (k + 1)) = ((Q.restrict F).map (x k)).bind P := by
  ext A hA
  rw [Measure.map_apply (meas C _) hA, Measure.restrict_apply (meas C _ hA), Set.inter_comm, C.next k A hA F hF,
    Measure.bind_apply hA P.aemeasurable, lintegral_map (P.measurable_coe hA) (meas C k)]

omit [IsMarkovKernel P] [IsProbabilityMeasure Q] in
theorem lint_next (C : Chain Q ℱ P p₀ x) (k : ℕ) {g : X → ℝ≥0∞} (mg : Measurable g) :
    ∫⁻ ω, g (x (k + 1) ω) ∂Q = ∫⁻ ω, ∫⁻ y, g y ∂P (x k ω) ∂Q := by
  have := next_map C k (F := Set.univ) MeasurableSet.univ
  rw [Measure.restrict_univ] at this
  rw [← lintegral_map mg (meas C _), this, Measure.lintegral_bind P.aemeasurable mg.aemeasurable,
    lintegral_map mg.lintegral_kernel (meas C k)]

/-- Means of the next state on an event of the past. -/
theorem int_next (C : Chain Q ℱ P p₀ x) (k : ℕ) (mu : Measurable u) (iu : Integrable (fun ω => u (x (k + 1) ω)) Q) {F : Set Ω}
    (hF : MeasurableSet[ℱ k] F) : IntegrableOn (fun ω => ∫ y, u y ∂P (x k ω)) F Q ∧
      ∫ ω in F, u (x (k + 1) ω) ∂Q = ∫ ω in F, ∫ y, u y ∂P (x k ω) ∂Q := by
  have e1 := next_map C k hF
  have iF : Integrable u ((Q.restrict F).map (x (k + 1))) := by
    rw [integrable_map_measure mu.aestronglyMeasurable (meas C _).aemeasurable]
    exact iu.integrableOn
  have mk : StronglyMeasurable fun z => ∫ y, u y ∂P z := mu.stronglyMeasurable.integral_kernel
  have key : Integrable (fun z => ∫ y, u y ∂P z) ((Q.restrict F).map (x k)) ∧
      ∫ y, u y ∂((Q.restrict F).map (x (k + 1))) = ∫ z, ∫ y, u y ∂P z ∂((Q.restrict F).map (x k)) := by
    rw [e1] at iF ⊢
    have : ((Q.restrict F).map (x k)).bind P = (((Q.restrict F).map (x k)) ⊗ₘ P).map Prod.snd :=
      (Measure.snd_compProd _ P).symm
    rw [this] at iF ⊢
    have i2 := iF.comp_measurable measurable_snd
    refine ⟨i2.integral_compProd, ?_⟩
    rw [integral_map measurable_snd.aemeasurable iF.1, Measure.integral_compProd (f := fun z : X × X => u z.2) i2]
  refine ⟨(integrable_map_measure mk.aestronglyMeasurable (meas C k).aemeasurable).mp key.1, ?_⟩
  rw [← integral_map (meas C _).aemeasurable mu.aestronglyMeasurable, key.2,
    integral_map (meas C k).aemeasurable mk.aestronglyMeasurable]

/-- The Markov property for functions. -/
theorem cond (C : Chain Q ℱ P p₀ x) (k : ℕ) (mu : Measurable u) (iu : Integrable (fun ω => u (x (k + 1) ω)) Q) :
    Q[fun ω => u (x (k + 1) ω)|ℱ k] =ᵐ[Q] fun ω => ∫ y, u y ∂P (x k ω) := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) iu (fun F hF _ => (int_next C k mu iu hF).1)
    (fun F hF _ => (int_next C k mu iu hF).2.symm) ?_
  have mk : StronglyMeasurable fun z => ∫ y, u y ∂P z := mu.stronglyMeasurable.integral_kernel
  exact (mk.comp_measurable (C.adapted k)).aestronglyMeasurable

theorem mean_next (C : Chain Q ℱ P p₀ x) (k : ℕ) (mu : Measurable u) (iu : Integrable (fun ω => u (x (k + 1) ω)) Q) :
    Integrable (fun ω => ∫ y, u y ∂P (x k ω)) Q ∧ ∫ ω, u (x (k + 1) ω) ∂Q = ∫ ω, ∫ y, u y ∂P (x k ω) ∂Q := by
  have := int_next C k mu iu MeasurableSet.univ
  simpa only [integrableOn_univ, Measure.restrict_univ] using this

/-- The increment of `u` over a step, minus its conditional mean. -/
noncomputable def inc (P : Kernel X X) (u : X → ℝ) (x : ℕ → Ω → X) (k : ℕ) (ω : Ω) : ℝ :=
  u (x (k + 1) ω) - ∫ y, u y ∂P (x k ω)

/-- The conditional variance of `u` after a step. -/
noncomputable def vc (P : Kernel X X) (u : X → ℝ) (z : X) : ℝ := ∫ y, u y ^ 2 ∂P z - (∫ y, u y ∂P z) ^ 2

theorem pu_mem (C : Chain Q ℱ P p₀ x) (k : ℕ) (mu : Measurable u) (L : MemLp (fun ω => u (x (k + 1) ω)) 2 Q) :
    MemLp (fun ω => ∫ y, u y ∂P (x k ω)) 2 Q :=
  (memLp_congr_ae (cond C k mu (L.integrable one_le_two))).mp (L.condExp (by norm_num))

theorem inc_mem (C : Chain Q ℱ P p₀ x) (k : ℕ) (mu : Measurable u) (L : MemLp (fun ω => u (x (k + 1) ω)) 2 Q) :
    MemLp (inc P u x k) 2 Q := L.sub (pu_mem C k mu L)

/-- An increment is uncorrelated with the past. -/
theorem orth (C : Chain Q ℱ P p₀ x) (k : ℕ) (mu : Measurable u) (L : MemLp (fun ω => u (x (k + 1) ω)) 2 Q) {Y : Ω → ℝ}
    (mY : StronglyMeasurable[ℱ k] Y) (LY : MemLp Y 2 Q) : ∫ ω, Y ω * inc P u x k ω ∂Q = 0 := by
  have i1 : Integrable (Y * fun ω => u (x (k + 1) ω)) Q := LY.integrable_mul L
  have i2 : Integrable (Y * fun ω => ∫ y, u y ∂P (x k ω)) Q := LY.integrable_mul (pu_mem C k mu L)
  have c := condExp_mul_of_stronglyMeasurable_left mY i1 (L.integrable one_le_two)
  have e : ∫ ω, (Y * fun ω => u (x (k + 1) ω)) ω ∂Q = ∫ ω, (Y * fun ω => ∫ y, u y ∂P (x k ω)) ω ∂Q := by
    rw [← integral_condExp (ℱ.le k)]
    refine integral_congr_ae ?_
    filter_upwards [c, cond C k mu (L.integrable one_le_two)] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, Pi.mul_apply]
  have : ∀ ω, Y ω * inc P u x k ω = (Y * fun ω => u (x (k + 1) ω)) ω - (Y * fun ω => ∫ y, u y ∂P (x k ω)) ω := fun ω => by
    simp only [inc, Pi.mul_apply]; ring
  simp only [this]
  rw [integral_sub i1 i2, e, sub_self]

/-- The second moment of an increment. -/
theorem inc_sq (C : Chain Q ℱ P p₀ x) (k : ℕ) (mu : Measurable u) (L : MemLp (fun ω => u (x (k + 1) ω)) 2 Q) :
    Integrable (fun ω => vc P u (x k ω)) Q ∧ ∫ ω, inc P u x k ω ^ 2 ∂Q = ∫ ω, vc P u (x k ω) ∂Q := by
  have mk : StronglyMeasurable fun z => ∫ y, u y ∂P z := mu.stronglyMeasurable.integral_kernel
  have L1 := pu_mem C k mu L
  have o := orth C k mu L (mk.comp_measurable (C.adapted k)) L1
  obtain ⟨j1, j2⟩ := mean_next C k (mu.pow_const 2) L.integrable_sq
  have io : Integrable (fun ω => (∫ y, u y ∂P (x k ω)) * inc P u x k ω) Q := L1.integrable_mul (inc_mem C k mu L)
  refine ⟨j1.sub L1.integrable_sq, ?_⟩
  have e : ∀ ω, inc P u x k ω ^ 2 = (u (x (k + 1) ω) ^ 2 - (∫ y, u y ∂P (x k ω)) ^ 2) -
      2 * ((∫ y, u y ∂P (x k ω)) * inc P u x k ω) := fun ω => by simp only [inc]; ring
  have i1 : Integrable (fun ω => u (x (k + 1) ω) ^ 2 - (∫ y, u y ∂P (x k ω)) ^ 2) Q := L.integrable_sq.sub L1.integrable_sq
  simp only [e]
  rw [integral_sub i1 (io.const_mul 2), integral_const_mul]
  have o' : ∫ ω, (∫ y, u y ∂P (x k ω)) * inc P u x k ω ∂Q = 0 := o
  rw [o', mul_zero, sub_zero, integral_sub L.integrable_sq L1.integrable_sq, j2, ← integral_sub j1 L1.integrable_sq]
  rfl

/-- **The increments are uncorrelated**: the second moment of their sum is the sum of the second moments. -/
theorem mart (C : Chain Q ℱ P p₀ x) (j : ℕ) (mu : Measurable u) (L : ∀ k, MemLp (fun ω => u (x k ω)) 2 Q) (n : ℕ) :
    MemLp (fun ω => ∑ k ∈ range n, inc P u x (j + k) ω) 2 Q ∧
    StronglyMeasurable[ℱ (j + n)] (fun ω => ∑ k ∈ range n, inc P u x (j + k) ω) ∧
    ∫ ω, (∑ k ∈ range n, inc P u x (j + k) ω) ^ 2 ∂Q = ∑ k ∈ range n, ∫ ω, vc P u (x (j + k) ω) ∂Q := by
  have mk : StronglyMeasurable fun z => ∫ y, u y ∂P z := mu.stronglyMeasurable.integral_kernel
  induction n with
  | zero => simp only [range_zero, sum_empty]; exact ⟨memLp_const 0, stronglyMeasurable_const, by simp⟩
  | succ n ih =>
    obtain ⟨a1, a2, a3⟩ := ih
    have b1 := inc_mem C (j + n) mu (L _)
    have b2 := orth C (j + n) mu (L _) a2 a1
    have b3 := (inc_sq C (j + n) mu (L _)).2
    simp only [sum_range_succ]
    refine ⟨a1.add b1, ?_, ?_⟩
    · refine StronglyMeasurable.add (a2.mono (ℱ.mono (by omega))) ?_
      refine StronglyMeasurable.sub (mu.stronglyMeasurable.comp_measurable (C.adapted (j + (n + 1)))) ?_
      exact (mk.comp_measurable (C.adapted (j + n))).mono (ℱ.mono (by omega))
    · have ib : Integrable (fun ω => (∑ k ∈ range n, inc P u x (j + k) ω) * inc P u x (j + n) ω) Q := a1.integrable_mul b1
      have e : ∀ ω, (∑ k ∈ range n, inc P u x (j + k) ω + inc P u x (j + n) ω) ^ 2 =
          ((∑ k ∈ range n, inc P u x (j + k) ω) ^ 2 + inc P u x (j + n) ω ^ 2) +
            2 * ((∑ k ∈ range n, inc P u x (j + k) ω) * inc P u x (j + n) ω) := fun ω => by ring
      have i1 : Integrable (fun ω => (∑ k ∈ range n, inc P u x (j + k) ω) ^ 2 + inc P u x (j + n) ω ^ 2) Q :=
        a1.integrable_sq.add b1.integrable_sq
      simp only [e]
      rw [integral_add i1 (ib.const_mul 2), integral_const_mul, b2, mul_zero, add_zero,
        integral_add a1.integrable_sq b1.integrable_sq, a3, b3]

/-- **The error of an average.** Let `P u - u = h (F - β) + r`. The average of `F` over `x_1, …, x_n` differs from `β` by the end
terms, the martingale and the remainders, divided by `n h`. -/
theorem mse (C : Chain Q ℱ P p₀ x) (mu : Measurable u) (L : ∀ k, MemLp (fun ω => u (x k ω)) 2 Q) {F r : X → ℝ} {h β : ℝ}
    (h0 : 0 < h) (e : ∀ z, ∫ y, u y ∂P z - u z = h * (F z - β) + r z) (Lr : ∀ k, MemLp (fun ω => r (x k ω)) 2 Q) {n : ℕ}
    (hn : 0 < n) :
    MemLp (fun ω => (∑ k ∈ range n, F (x (k + 1) ω)) / n) 2 Q ∧
    nm Q (fun ω => (∑ k ∈ range n, F (x (k + 1) ω)) / n) ≤ |β| + (nm Q (fun ω => u (x (n + 1) ω)) + nm Q (fun ω => u (x 1 ω)) +
      nm Q (fun ω => ∑ k ∈ range n, r (x (k + 1) ω)) + √(∑ k ∈ range n, ∫ ω, vc P u (x (k + 1) ω) ∂Q)) / (n * h) := by
  obtain ⟨a1, -, a3⟩ := mart C 1 mu L n
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have T0 : (0 : ℝ) < n * h := by positivity
  have LR : MemLp (fun ω => ∑ k ∈ range n, r (x (k + 1) ω)) 2 Q := memLp_finsetSum _ fun k _ => Lr (k + 1)
  -- the decomposition
  have key : ∀ ω, (∑ k ∈ range n, F (x (k + 1) ω)) / n = (β + (n * h : ℝ)⁻¹ * u (x (n + 1) ω)) +
      ((-(n * h : ℝ)⁻¹) * u (x 1 ω) + ((-(n * h : ℝ)⁻¹) * ∑ k ∈ range n, r (x (k + 1) ω) +
        (-(n * h : ℝ)⁻¹) * ∑ k ∈ range n, inc P u x (1 + k) ω)) := fun ω => by
    have s1 : ∀ k, F (x (k + 1) ω) =
        β + h⁻¹ * ((u (x (k + 1 + 1) ω) - u (x (k + 1) ω)) - inc P u x (1 + k) ω - r (x (k + 1) ω)) :=
      fun k => by
        have := e (x (k + 1) ω)
        rw [add_comm 1 k, inc]
        field_simp
        linarith
    have s2 : ∑ k ∈ range n, (u (x (k + 1 + 1) ω) - u (x (k + 1) ω)) = u (x (n + 1) ω) - u (x 1 ω) :=
      sum_range_sub (fun k => u (x (k + 1) ω)) n
    simp only [s1]
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_sub_distrib, sum_sub_distrib, s2]
    field_simp
    ring
  have m1 : MemLp (fun ω => β + (n * h : ℝ)⁻¹ * u (x (n + 1) ω)) 2 Q := (memLp_const β).add ((L _).const_mul _)
  have m2 : MemLp (fun ω => (-(n * h : ℝ)⁻¹) * u (x 1 ω)) 2 Q := (L _).const_mul _
  have m3 : MemLp (fun ω => (-(n * h : ℝ)⁻¹) * ∑ k ∈ range n, r (x (k + 1) ω)) 2 Q := LR.const_mul _
  have m4 : MemLp (fun ω => (-(n * h : ℝ)⁻¹) * ∑ k ∈ range n, inc P u x (1 + k) ω) 2 Q := a1.const_mul _
  simp only [key]
  refine ⟨m1.add (m2.add (m3.add m4)), ?_⟩
  have ti : |(n * h : ℝ)⁻¹| = (n * h : ℝ)⁻¹ := abs_of_pos (inv_pos.mpr T0)
  have t1 := nm_add m1 (m2.add (m3.add m4))
  have t2 := nm_add m2 (m3.add m4)
  have t3 := nm_add m3 m4
  have t4 := nm_add (memLp_const (μ := Q) (p := 2) β) ((L (n + 1)).const_mul (n * h : ℝ)⁻¹)
  simp only [nm_smul, nm_const, abs_neg, ti] at t1 t2 t3 t4
  have t5 : nm Q (fun ω => ∑ k ∈ range n, inc P u x (1 + k) ω) = √(∑ k ∈ range n, ∫ ω, vc P u (x (k + 1) ω) ∂Q) := by
    rw [nm, a3]; simp only [add_comm 1]
  rw [t5] at t3
  refine (t1.trans (add_le_add t4 (t2.trans (add_le_add le_rfl t3)))).trans (le_of_eq ?_)
  rw [div_eq_inv_mul]; ring

end chain

end RTS.TavgChain
