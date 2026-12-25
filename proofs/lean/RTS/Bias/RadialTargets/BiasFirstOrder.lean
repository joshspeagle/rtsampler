import RTS.Bias.RadialTargets.RefreshedChainKernel

/-!
# The first-order bias in the limit of small steps (paper: `thm:gauss-clean`(iii), `res:poisson`)

`Erg.solve`: for a kernel `P` with geometric decay of means and stationary law `pr`, the equation `a - P a = q` with `∫ q = 0` has exactly one
solution with mean zero that is bounded by a multiple of `V`. `continuous_solution`: the solution is continuous when `P` maps continuous
functions to continuous functions. `limit`: if the kernels `T K` decay uniformly, their densities satisfy `w K = 1 + κ K q + o(κ K)` in
`L¹(V pr)`, and the adjoints of `T K` converge to `P` on `a`, then `μ K f = pr f + κ K ∫ a f + o(κ K)`, uniformly over all measurable `f` with
`|f| ≤ V`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RTS.BiasLimit

open BiasHarris BiasAbstract BiasKernel StepBias

variable {X : Type*} [MeasurableSpace X] {P : Kernel X X} [IsMarkovKernel P] {V : X → ℝ} {lam K₀ C ρ M : ℝ} {pr : Measure X}

/-- Decay for functions bounded by a multiple of `V`. -/
theorem dec_mul (E : Erg P V C ρ M pr) {f : X → ℝ} (mf : Measurable f) {A : ℝ} (A0 : 0 < A) (hf : ∀ z, |f z| ≤ A * V z) (n : ℕ) (z : X) :
    |∫ y, f y ∂(P ^ n) z - ∫ y, f y ∂pr| ≤ A * (C * ρ ^ n * V z) := by
  have h := E.dec (fun z => A⁻¹ * f z) (mf.const_mul _) (fun z => by
    rw [abs_mul, abs_of_pos (inv_pos.mpr A0), inv_mul_le_iff₀ A0]; exact hf z) n z
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr A0), inv_mul_le_iff₀ A0] at h
  exact h

/-- The Poisson equation `a - P a = q`. -/
theorem solve (E : Erg P V C ρ M pr) (D : Drift P V lam K₀) {q : X → ℝ} (mq : Measurable q) {A : ℝ} (A0 : 0 < A)
    (hq : ∀ z, |q z| ≤ A * V z) (q0 : ∫ z, q z ∂pr = 0) :
    ∃ a : X → ℝ, Measurable a ∧ (∀ z, |a z| ≤ A * (C / (1 - ρ)) * V z) ∧ (∀ z, a z - ∫ y, a y ∂P z = q z) ∧ ∫ z, a z ∂pr = 0 ∧
      ∀ z, HasSum (fun n => ∫ y, q y ∂(P ^ n) z) (a z) := by
  have := E.prob
  have m1 : Measurable fun z => A⁻¹ * q z := mq.const_mul _
  have h1 : ∀ z, |A⁻¹ * q z| ≤ V z := fun z => by
    rw [abs_mul, abs_of_pos (inv_pos.mpr A0), inv_mul_le_iff₀ A0]; exact hq z
  have e0 : ∫ z, A⁻¹ * q z ∂pr = 0 := by rw [integral_const_mul, q0, mul_zero]
  have V0 : ∀ z, 0 ≤ V z := fun z => zero_le_one.trans (D.one z)
  have hs : ∀ z, HasSum (fun n => ∫ y, q y ∂(P ^ n) z) (A * pot P pr (fun z => A⁻¹ * q z) z) := fun z => by
    have h := ((E.summ m1 h1 z).hasSum).mul_left A
    have e : (fun n : ℕ => A * (∫ y, A⁻¹ * q y ∂(P ^ n) z - ∫ y, A⁻¹ * q y ∂pr)) = fun n => ∫ y, q y ∂(P ^ n) z := by
      funext n; rw [e0, integral_const_mul]; field_simp; ring
    rw [e] at h; exact h
  have bd : ∀ z, |A * pot P pr (fun z => A⁻¹ * q z) z| ≤ A * (C / (1 - ρ)) * V z := fun z => by
    rw [abs_mul, abs_of_pos A0, mul_assoc]; exact mul_le_mul_of_nonneg_left (E.pot_le m1 h1 z) A0.le
  have ma : Measurable fun z => A * pot P pr (fun z => A⁻¹ * q z) z := (E.pot_meas m1 h1).const_mul A
  refine ⟨fun z => A * pot P pr (fun z => A⁻¹ * q z) z, ma, bd, fun z => ?_, ?_, hs⟩
  · have := E.poisson D m1 h1 z
    rw [integral_const_mul, ← mul_sub, this, e0]; field_simp; ring
  · -- mean zero, by stationarity and dominated convergence
    let F : ℕ → X → ℝ := fun n z => ∫ y, q y ∂(P ^ n) z
    have iq : Integrable q pr := (E.int.const_mul A).mono' mq.aestronglyMeasurable (.of_forall hq)
    have mF : ∀ n, Measurable (F n) := fun n => (mq.stronglyMeasurable.integral_kernel).measurable
    have bF : ∀ n z, |F n z| ≤ A * (C * ρ ^ n * V z) := fun n z => by
      have := dec_mul E mq A0 hq n z; rwa [q0, sub_zero] at this
    have iF : ∀ n, Integrable (F n) pr := fun n =>
      ((E.int.const_mul (C * ρ ^ n)).const_mul A).mono' (mF n).aestronglyMeasurable (.of_forall (bF n))
    have zF : ∀ n, ∫ z, F n z ∂pr = 0 := fun n => by
      have s := stat_pow E.stat n
      have := (comp_int (k := P ^ n) (μ := pr) (by rw [s]; exact iq)).2
      rw [s, q0] at this; exact this.symm
    have sF : Summable fun n => ∫ z, ‖F n z‖ ∂pr := by
      refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) (fun n => ?_)
        ((((summable_geometric_of_lt_one E.r0.le E.r1).mul_left C).mul_right (∫ x, V x ∂pr)).mul_left A)
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_mono (iF n).norm ((E.int.const_mul _).const_mul _) fun x => bF n x
    have e : ∀ z, A * pot P pr (fun z => A⁻¹ * q z) z = ∑' n, F n z := fun z => (hs z).tsum_eq.symm
    simp only [e]
    rw [← integral_tsum_of_summable_integral_norm iF sF]
    simp only [zF, tsum_zero]

/-- The solution is unique among the functions bounded by a multiple of `V` with mean zero. -/
theorem solve_unique (E : Erg P V C ρ M pr) (D : Drift P V lam K₀) {q a a' : X → ℝ} (ma : Measurable a) (ma' : Measurable a') {A A' : ℝ}
    (ha : ∀ z, |a z| ≤ A * V z) (ha' : ∀ z, |a' z| ≤ A' * V z) (e : ∀ z, a z - ∫ y, a y ∂P z = q z)
    (e' : ∀ z, a' z - ∫ y, a' y ∂P z = q z) (h : ∫ z, a z ∂pr = 0) (h' : ∫ z, a' z ∂pr = 0) : a = a' := by
  have := E.prob
  have P1 : P ^ 1 = P := pow_one P
  have ia : Integrable a pr := (E.int.const_mul A).mono' ma.aestronglyMeasurable (.of_forall ha)
  have ia' : Integrable a' pr := (E.int.const_mul A').mono' ma'.aestronglyMeasurable (.of_forall ha')
  let d : X → ℝ := fun z => a z - a' z
  have md : Measurable d := ma.sub ma'
  have bd : ∀ z, |d z| ≤ (|A| + |A'| + 1) * V z := fun z => by
    have V0 : 0 ≤ V z := zero_le_one.trans (D.one z)
    have h1 := (ha z).trans (mul_le_mul_of_nonneg_right (le_abs_self A) V0)
    have h2 := (ha' z).trans (mul_le_mul_of_nonneg_right (le_abs_self A') V0)
    refine (abs_sub _ _).trans ?_
    linarith [abs_nonneg A, abs_nonneg A']
  have hd : ∀ z, ∫ y, d y ∂P z = d z := fun z => by
    have i1 := (D.fint ma ha 1 z).1
    have i2 := (D.fint ma' ha' 1 z).1
    rw [P1] at i1 i2
    simp only [d]
    rw [integral_sub i1 i2]; linarith [e z, e' z]
  have hp : ∀ n z, ∫ y, d y ∂(P ^ n) z = d z := fun n => by
    induction n with
    | zero =>
      intro z
      have : (P ^ 0) z = Measure.dirac z := Kernel.id_apply z
      rw [this, integral_dirac' _ _ md.stronglyMeasurable]
    | succ n ih =>
      intro z
      have i : Integrable d (P ∘ₘ (P ^ n) z) := by rw [← BiasHarris.pow_apply']; exact (D.fint md bd _ z).1
      rw [BiasHarris.pow_apply', (comp_int i).2]
      simp only [hd, ih]
  have m0 : ∫ z, d z ∂pr = 0 := by simp only [d]; rw [integral_sub ia ia', h, h', sub_zero]
  funext z
  have A0 : 0 < |A| + |A'| + 1 := by positivity
  have t : Tendsto (fun n : ℕ => (|A| + |A'| + 1) * (C * ρ ^ n * V z)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one E.r0.le E.r1).const_mul C).mul_const (V z)
    simpa using this.const_mul (|A| + |A'| + 1)
  have le : |d z| ≤ 0 := ge_of_tendsto' t fun n => by
    have := dec_mul E md A0 bd n z; rwa [hp, m0, sub_zero] at this
  have := abs_nonpos_iff.mp le
  simp only [d] at this; linarith

/-- The solution is continuous if `P` preserves the continuous functions that are bounded by a multiple of `V`. -/
theorem continuous_solution [TopologicalSpace X] (E : Erg P V C ρ M pr) (cV : Continuous V)
    (feller : ∀ f : X → ℝ, Continuous f → (∃ A, ∀ z, |f z| ≤ A * V z) → Continuous fun z => ∫ y, f y ∂P z) (D : Drift P V lam K₀)
    [OpensMeasurableSpace X] {q : X → ℝ} (cq : Continuous q) {A : ℝ} (A0 : 0 < A) (hq : ∀ z, |q z| ≤ A * V z) (q0 : ∫ z, q z ∂pr = 0)
    {a : X → ℝ} (hs : ∀ z, HasSum (fun n => ∫ y, q y ∂(P ^ n) z) (a z)) : Continuous a := by
  have cF : ∀ n, Continuous fun z => ∫ y, q y ∂(P ^ n) z := fun n => by
    induction n with
    | zero =>
      have : (fun z => ∫ y, q y ∂(P ^ 0) z) = q := by
        funext z
        have : (P ^ 0) z = Measure.dirac z := Kernel.id_apply z
        rw [this, integral_dirac' _ _ cq.measurable.stronglyMeasurable]
      rw [this]; exact cq
    | succ n ih =>
      have e : (fun z => ∫ y, q y ∂(P ^ (n + 1)) z) = fun z => ∫ y, ∫ x, q x ∂(P ^ n) y ∂P z := by
        funext z
        have i : Integrable q ((P ^ n : Kernel X X) ∘ₘ P z) := by
          rw [← BiasHarris.pow_apply]; exact (D.fint cq.measurable hq _ z).1
        rw [BiasHarris.pow_apply, (comp_int i).2]
      rw [e]
      refine feller _ ih ⟨A * C * ρ ^ n, fun z => ?_⟩
      have := dec_mul E cq.measurable A0 hq n z
      rw [q0, sub_zero] at this
      exact this.trans_eq (by ring)
  have ea : a = fun z => ∑' n, ∫ y, q y ∂(P ^ n) z := by funext z; exact (hs z).tsum_eq.symm
  rw [continuous_iff_continuousAt]
  intro z
  have U : IsOpen {y | V y < V z + 1} := isOpen_lt cV continuous_const
  have co : ContinuousOn a {y | V y < V z + 1} := by
    rw [ea]
    refine continuousOn_tsum (u := fun n => A * (C * ρ ^ n * (V z + 1))) (fun n => (cF n).continuousOn)
      ((((summable_geometric_of_lt_one E.r0.le E.r1).mul_left C).mul_right (V z + 1)).mul_left A) fun n y hy => ?_
    have := dec_mul E cq.measurable A0 hq n y
    rw [q0, sub_zero] at this
    refine this.trans ?_
    have hy' : V y ≤ V z + 1 := le_of_lt hy
    have := pow_pos E.r0 n
    have := E.C0
    gcongr
  exact co.continuousAt (U.mem_nhds (by simp))

/-- **First-order bias, with sources that may depend on the step.** As in `limit`, but `q K` and `a K` may vary with `K`. -/
theorem limit_var {q a : ℕ → X → ℝ} [IsProbabilityMeasure pr] (iV : Integrable V pr) (ma : ∀ K, Measurable (a K))
    (ha : ∀ K z, a K z - ∫ y, a K y ∂P z = q K z) (a0 : ∀ K, ∫ z, a K z ∂pr = 0) (ia : ∀ K, Integrable (fun z => |a K z| * V z) pr)
    {T : ℕ → Kernel X X} [∀ K, IsMarkovKernel (T K)] {μ : ℕ → Measure X} {κ : ℕ → ℝ} {w a' : ℕ → X → ℝ} {lam' K₁ C' ρ' M' : ℝ}
    (mw : ∀ K, Measurable (w K)) (ma' : ∀ K, Measurable (a' K))
    (h : ∀ᶠ K in atTop, 0 < κ K ∧ Drift (T K) V lam' K₁ ∧ Erg (T K) V C' ρ' M' (μ K) ∧
      (∀ G : X → ℝ, Measurable G → (∃ B, ∀ z, |G z| ≤ B * V z) → Integrable (fun z => w K z * G z) pr ∧
        ∫ z, ∫ y, G y ∂T K z ∂pr = ∫ z, w K z * G z ∂pr) ∧
      (∀ G : X → ℝ, Measurable G → (∃ B, ∀ z, |G z| ≤ B * V z) → Integrable (fun z => a K z * ∫ y, G y ∂T K z) pr ∧
        Integrable (fun z => a' K z * G z) pr ∧ ∫ z, a K z * ∫ y, G y ∂T K z ∂pr = ∫ z, a' K z * G z ∂pr) ∧
      Integrable (fun z => |w K z - 1 - κ K * q K z| * V z) pr ∧ Integrable (fun z => |a' K z - ∫ y, a K y ∂P z| * V z) pr)
    (h1 : Tendsto (fun K => (∫ z, |w K z - 1 - κ K * q K z| * V z ∂pr) / κ K) atTop (𝓝 0))
    (h2 : Tendsto (fun K => ∫ z, |a' K z - ∫ y, a K y ∂P z| * V z ∂pr) atTop (𝓝 0)) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ K in atTop, ∀ f : X → ℝ, Measurable f → (∀ z, |f z| ≤ V z) →
      |∫ y, f y ∂μ K - ∫ y, f y ∂pr - κ K * ∫ z, a K z * f z ∂pr| ≤ ε * κ K := by
  have mb : ∀ K, Measurable fun z => ∫ y, a K y ∂P z := fun K => ((ma K).stronglyMeasurable.integral_kernel).measurable
  obtain ⟨K₂, hK₂⟩ := h.exists
  have Ep := hK₂.2.2.1
  have c0 : 0 < C' / (1 - ρ') := div_pos Ep.C0 (by linarith [Ep.r1])
  have t : Tendsto (fun K => C' / (1 - ρ') * ((∫ z, |w K z - 1 - κ K * q K z| * V z ∂pr) / κ K +
      ∫ z, |a' K z - ∫ y, a K y ∂P z| * V z ∂pr)) atTop (𝓝 0) := by
    simpa using (h1.add h2).const_mul (C' / (1 - ρ'))
  filter_upwards [h, t.eventually (gt_mem_nhds ε0)] with K ⟨k0, D, E, p1, p2, j1, j2⟩ hK f mf hf
  refine (E.bias D iV k0.le p1 p2 (ha K) (a0 K) (ma K) (mw K) (ma' K) (mb K) j1 (ia K) j2 mf hf).trans ?_
  have e : C' / (1 - ρ') * (∫ z, |w K z - 1 - κ K * q K z| * V z ∂pr + κ K * ∫ z, |a' K z - ∫ y, a K y ∂P z| * V z ∂pr) =
      C' / (1 - ρ') * ((∫ z, |w K z - 1 - κ K * q K z| * V z ∂pr) / κ K + ∫ z, |a' K z - ∫ y, a K y ∂P z| * V z ∂pr) * κ K := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right hK.le k0.le

/-- **First-order bias** (paper: `thm:gauss-clean`(iii)). -/
theorem limit (D₀ : Drift P V lam K₀) [IsProbabilityMeasure pr] (iV : Integrable V pr) {q a : X → ℝ} (ma : Measurable a)
    (ha : ∀ z, a z - ∫ y, a y ∂P z = q z) (a0 : ∫ z, a z ∂pr = 0) (ia : Integrable (fun z => |a z| * V z) pr)
    {T : ℕ → Kernel X X} [∀ K, IsMarkovKernel (T K)] {μ : ℕ → Measure X} {κ : ℕ → ℝ} {w a' : ℕ → X → ℝ} {lam' K₁ C' ρ' M' : ℝ}
    (mw : ∀ K, Measurable (w K)) (ma' : ∀ K, Measurable (a' K))
    (h : ∀ᶠ K in atTop, 0 < κ K ∧ Drift (T K) V lam' K₁ ∧ Erg (T K) V C' ρ' M' (μ K) ∧
      (∀ G : X → ℝ, Measurable G → (∃ B, ∀ z, |G z| ≤ B * V z) → Integrable (fun z => w K z * G z) pr ∧
        ∫ z, ∫ y, G y ∂T K z ∂pr = ∫ z, w K z * G z ∂pr) ∧
      (∀ G : X → ℝ, Measurable G → (∃ B, ∀ z, |G z| ≤ B * V z) → Integrable (fun z => a z * ∫ y, G y ∂T K z) pr ∧
        Integrable (fun z => a' K z * G z) pr ∧ ∫ z, a z * ∫ y, G y ∂T K z ∂pr = ∫ z, a' K z * G z ∂pr) ∧
      Integrable (fun z => |w K z - 1 - κ K * q z| * V z) pr ∧ Integrable (fun z => |a' K z - ∫ y, a y ∂P z| * V z) pr)
    (h1 : Tendsto (fun K => (∫ z, |w K z - 1 - κ K * q z| * V z ∂pr) / κ K) atTop (𝓝 0))
    (h2 : Tendsto (fun K => ∫ z, |a' K z - ∫ y, a y ∂P z| * V z ∂pr) atTop (𝓝 0)) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ K in atTop, ∀ f : X → ℝ, Measurable f → (∀ z, |f z| ≤ V z) →
      |∫ y, f y ∂μ K - ∫ y, f y ∂pr - κ K * ∫ z, a z * f z ∂pr| ≤ ε * κ K := by
  exact limit_var (P := P) iV (a := fun _ => a) (q := fun _ => q) (fun _ => ma) (fun _ => ha) (fun _ => a0) (fun _ => ia) mw ma' h h1 h2 ε0

end RTS.BiasLimit
