import RTS.Accuracy.Epochs.HeatLaws
import RTS.Concentration.Coordinates.AnisotropicConcentration
import RTS.Basics.LinearChains.LinearChainLaw

/-!
# Heat of shuffled epochs, part 6: the stationary law for every stable step size (paper: `prop:epoch-heat`)

`Shift K A` says that the kernel `K` moves a state `z` to `A z + y`, where `y` has the law `K 0`. Steps with constant errors, words of batches and
epochs with a random word have this form, and for an epoch of `m` steps `A` is the `m`-th power of the map of one step. If the powers of `A`
converge to zero and `K 0` has second moments, then `K` has a stationary law, and every stationary law has second moments
(`Shift.exists_stat`). There is at most one (`Shift.unique`). `stationary_law` states this for the epochs and all step sizes `h < 2`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.EpoHeat

open ChainStep StepSplitting SplitStep KineticRefresh RefreshExpansion EpoWord EpoLaw EpoRec CoordPath CoordExist

section shift

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
  {K K' : Kernel F F} {A A' : F →L[ℝ] F}

/-- The kernel `K` moves `z` to `A z + y`, where `y` has the law `K 0`. -/
def Shift (K : Kernel F F) (A : F →L[ℝ] F) : Prop := ∀ z, ∀ f : F → ℝ≥0∞, Measurable f → ∫⁻ y, f y ∂K z = ∫⁻ y, f (A z + y) ∂K 0

omit [SecondCountableTopology F] in
theorem Shift.id : Shift (Kernel.id : Kernel F F) 1 := fun z f mf => by
  have m1 : Measurable fun y => f ((1 : F →L[ℝ] F) z + y) := mf.comp (measurable_const_add _)
  rw [Kernel.id_apply, Kernel.id_apply, lintegral_dirac' _ mf, lintegral_dirac' _ m1]
  simp

omit [SecondCountableTopology F] in
theorem Shift.comp (h : Shift K A) (h' : Shift K' A') : Shift (K' ∘ₖ K) (A' * A) := fun z f mf => by
  have m1 : Measurable fun y => f ((A' * A) z + y) := mf.comp (measurable_const_add _)
  rw [Kernel.lintegral_comp _ _ _ mf, Kernel.lintegral_comp _ _ _ m1, h z _ mf.lintegral_kernel]
  refine lintegral_congr fun y => ?_
  rw [h' (A z + y) f mf, h' y _ m1]
  refine lintegral_congr fun w => ?_
  rw [map_add, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, add_assoc]

omit [SecondCountableTopology F] in
/-- Words of kernels with the same linear part. -/
theorem Shift.word {β : Type*} {P : β → Kernel F F} (h : ∀ b, Shift (P b) A) (w : List β) : Shift (wk P w) (A ^ w.length) := by
  induction w with
  | nil => exact Shift.id
  | cons b w ih => rw [wk, List.length_cons, pow_succ]; exact (h b).comp ih

omit [BorelSpace F] [SecondCountableTopology F] in
/-- Mixtures of kernels with the same linear part. -/
theorem Shift.mix {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {k : Ω → Kernel F F} (h : ∀ ω, Shift (k ω) A) : Shift (mx p k) A := fun z f mf => by
  rw [lint_mx, lint_mx]; exact sum_congr rfl fun ω _ => by rw [h ω z f mf]

theorem Shift.law [IsMarkovKernel K] (h : Shift K A) (μ : Measure F) [SFinite μ] : K ∘ₘ μ = CoordPath.law (fun p : F × F => A p.1 + p.2) (K 0) μ := by
  have mΦ : Measurable fun p : F × F => A p.1 + p.2 := by fun_prop
  refine Measure.ext_of_lintegral _ fun f mf => ?_
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) mf.aemeasurable, CoordPath.law, lintegral_map mf mΦ,
    lintegral_prod (fun p : F × F => f (A p.1 + p.2)) (mf.comp mΦ).aemeasurable]
  exact lintegral_congr fun z => h z f mf

/-- **At most one stationary law**, when the powers of the linear part converge to zero. -/
theorem Shift.unique [CompleteSpace F] [IsMarkovKernel K] (h : Shift K A) (hA : Tendsto (fun k => A ^ k) atTop (𝓝 0)) {μ ν : Measure F}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : K ∘ₘ μ = μ) (hν : K ∘ₘ ν = ν) : μ = ν := by
  refine LinearLaw.unique (A := A) (K 0) μ ν (fun z => ?_) ((h.law μ).symm.trans hμ) ((h.law ν).symm.trans hν)
  have := ((ContinuousLinearMap.apply ℝ F z).continuous.tendsto (0 : F →L[ℝ] F)).comp hA
  simpa [Function.comp_def] using this

omit [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
/-- The square of a norm of a sum. -/
theorem sq_two (x y : F) : ENNReal.ofReal (‖x + y‖ ^ 2) ≤ 2 * ENNReal.ofReal (‖x‖ ^ 2) + 2 * ENNReal.ofReal (‖y‖ ^ 2) := by
  have e : 2 * ENNReal.ofReal (‖x‖ ^ 2) + 2 * ENNReal.ofReal (‖y‖ ^ 2) = ENNReal.ofReal (2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [e]
  refine ENNReal.ofReal_le_ofReal ?_
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- **Existence of a stationary law**, and second moments of every stationary law, when the powers of the linear part converge to zero. -/
theorem Shift.exists_stat [FiniteDimensional ℝ F] [IsMarkovKernel K] (h : Shift K A) (hA : Tendsto (fun k => A ^ k) atTop (𝓝 0))
    (m2 : ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂K 0 ≠ ∞) : (∃ μ : Measure F, IsProbabilityMeasure μ ∧ K ∘ₘ μ = μ) ∧
      ∀ μ : Measure F, IsProbabilityMeasure μ → K ∘ₘ μ = μ → ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂μ ≠ ∞ := by
  have pr : ProperSpace F := FiniteDimensional.proper ℝ F
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : F × F → F, Φ = fun p => A p.1 + p.2 := ⟨_, rfl⟩
  have cΦ : Continuous Φ := by rw [hΦ]; fun_prop
  have mΦ : Measurable Φ := cΦ.measurable
  obtain ⟨V, hV⟩ : ∃ V : F → ℝ≥0∞, V = fun y => ENNReal.ofReal (‖y‖ ^ 2) := ⟨_, rfl⟩
  have mV : Measurable V := by rw [hV]; fun_prop
  have Vf : ∀ z, V z ≠ ∞ := fun z => by rw [hV]; exact ENNReal.ofReal_ne_top
  have two : ∀ x y, V (x + y) ≤ 2 * V x + 2 * V y := fun x y => by rw [hV]; exact sq_two x y
  have two0 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  -- the `k`-step operator is the mean under a word of `k` equal kernels
  have op1 : ∀ g : F → ℝ≥0∞, Measurable g → ∀ z, Op Φ (K 0) g z = ∫⁻ y, g y ∂K z := fun g mg z => by rw [hΦ]; exact (h z g mg).symm
  have it : ∀ k z, (Op Φ (K 0))^[k] V z = ∫⁻ y, V y ∂wk (fun _ : Unit => K) (List.replicate k ()) z := by
    intro k
    induction k with
    | zero => intro z; rw [List.replicate_zero, wk, Kernel.id_apply, lintegral_dirac' _ mV]; rfl
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply', List.replicate_succ, lint_cons _ _ mV, ← op1 _ mV.lintegral_kernel]
      exact congrFun (congrArg (Op Φ (K 0)) (funext ih)) z
  have sh : ∀ k, Shift (wk (fun _ : Unit => K) (List.replicate k ())) (A ^ k) := fun k => by
    have := Shift.word (P := fun _ : Unit => K) (fun _ => h) (List.replicate k ())
    rwa [List.length_replicate] at this
  have dr : ∀ k z, (Op Φ (K 0))^[k] V z ≤ 2 * (Op Φ (K 0))^[k] V 0 + 2 * V ((A ^ k) z) := fun k z => by
    have : IsMarkovKernel (wk (fun _ : Unit => K) (List.replicate k ())) := wk_markov (fun _ => inferInstance) _
    rw [it, it, sh k z V mV]
    refine (lintegral_mono fun y => two _ y).trans (le_of_eq ?_)
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ mV, add_comm]
  have fin : ∀ k, (Op Φ (K 0))^[k] V 0 ≠ ∞ := by
    intro k
    induction k with
    | zero => exact Vf 0
    | succ k ih =>
      have one : Op Φ (K 0) V ≤ fun z => 2 * Op Φ (K 0) V 0 + ENNReal.ofReal (2 * ‖A‖ ^ 2) * V z := fun z => by
        have b := dr 1 z
        simp only [Function.iterate_one, pow_one] at b
        refine b.trans (add_le_add le_rfl ?_)
        rw [hV]; simp only
        rw [two0, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm z) 2
        rw [mul_pow] at this
        linarith
      rw [Function.iterate_succ_apply]
      refine ne_top_of_le_ne_top ?_ (Op_iter_mono one k 0)
      rw [Op_iter_affine mΦ ENNReal.ofReal_ne_top]
      refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) ?_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ih⟩
      rw [op1 V mV, hV]; exact m2
  -- many steps contract
  obtain ⟨m, m0, hm⟩ : ∃ m, m ≠ 0 ∧ ‖A ^ m‖ ≤ 1 / 2 := by
    have l := hA.norm
    rw [norm_zero] at l
    obtain ⟨m, h1, h2⟩ := ((l.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_gt_atTop 0)).exists
    exact ⟨m, h2.ne', h1⟩
  have dr2 : ∀ z, (Op Φ (K 0))^[m] V z ≤ 2 * (Op Φ (K 0))^[m] V 0 + 2⁻¹ * V z := fun z => by
    refine (dr m z).trans (add_le_add le_rfl ?_)
    rw [hV]; simp only
    have b : ‖(A ^ m) z‖ ≤ 1 / 2 * ‖z‖ := ((A ^ m).le_opNorm z).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
    rw [two0, ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) b 2])
  have bf : 2 * (Op Φ (K 0))^[m] V 0 ≠ ∞ := ENNReal.mul_ne_top (by simp) (fin m)
  refine ⟨?_, fun μ _ hμ => ?_⟩
  · obtain ⟨μ, pμ, hμ⟩ := CoordExist.exists_stat mΦ (fun z => .of_forall fun y => (cΦ.comp (Continuous.prodMk_left y)).continuousAt) mV
      (fun n => ⟨Metric.closedBall 0 √n, isCompact_closedBall _ _, fun z hz => by
        rw [mem_closedBall_zero_iff]
        rw [hV] at hz
        have h2 := hz.le
        rw [ENNReal.ofReal_le_natCast] at h2
        exact (le_abs_self _).trans (Real.abs_le_sqrt h2)⟩) m0 bf dr2 0 fun j _ => fin j
    refine ⟨μ, pμ, ?_⟩
    rw [h.law μ, ← hΦ]; exact hμ
  · have hs : Stat Φ (K 0) μ := by rw [Stat, hΦ, ← h.law μ]; exact hμ
    have b : ∫⁻ y, V y ∂μ ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) bf) (CoordConcentration.stat_moment mΦ hs mV Vf bf m dr2)
    rwa [hV] at b

end shift

/-! ### Epochs -/

section maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A `2 × 2` matrix as a map of positions and velocities. -/
noncomputable def mat (M : Matrix (Fin 2) (Fin 2) ℝ) : E × E →L[ℝ] E × E :=
  (M 0 0 • ContinuousLinearMap.fst ℝ E E + M 0 1 • ContinuousLinearMap.snd ℝ E E).prod
    (M 1 0 • ContinuousLinearMap.fst ℝ E E + M 1 1 • ContinuousLinearMap.snd ℝ E E)

theorem mat_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (z : E × E) : mat M z = (M 0 0 • z.1 + M 0 1 • z.2, M 1 0 • z.1 + M 1 1 • z.2) := rfl

theorem mat_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) : (mat (M * N) : E × E →L[ℝ] E × E) = mat M * mat N := by
  refine ContinuousLinearMap.ext fun z => ?_
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, mat_apply, mat_apply, mat_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  refine Prod.ext ?_ ?_ <;> (dsimp only; module)

theorem mat_one : (mat 1 : E × E →L[ℝ] E × E) = 1 := by
  refine ContinuousLinearMap.ext fun z => ?_
  rw [mat_apply]; simp

theorem mat_pow (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) : (mat (M ^ k) : E × E →L[ℝ] E × E) = mat M ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, mat_one]
  | succ k ih => rw [pow_succ, pow_succ, mat_mul, ih]

/-- The powers of the step without noise converge to zero for a stable step size. -/
theorem mat_tendsto {γ h : ℝ} (hs : Stable γ h) : Tendsto (fun k => (mat (stepM γ h) : E × E →L[ℝ] E × E) ^ k) atTop (𝓝 0) := by
  obtain ⟨r, r1, r0, C, hC⟩ := LinChainCorr.entry_bound hs
  have l : ∀ i j, Tendsto (fun k => (stepM γ h ^ k) i j) atTop (𝓝 0) := fun i j => by
    have l := (tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).const_mul C
    rw [mul_zero] at l
    exact squeeze_zero_norm (fun k => hC k i j) l
  have e : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, (mat M : E × E →L[ℝ] E × E) = M 0 0 • mat !![1, 0; 0, 0] + M 0 1 • mat !![0, 1; 0, 0] +
      (M 1 0 • mat !![0, 0; 1, 0] + M 1 1 • mat !![0, 0; 0, 1]) := fun M => by
    refine ContinuousLinearMap.ext fun z => ?_
    simp [mat_apply]
  simp only [← mat_pow]
  have t := (((l 0 0).smul_const (mat !![1, 0; 0, 0] : E × E →L[ℝ] E × E)).add ((l 0 1).smul_const (mat !![0, 1; 0, 0]))).add
    (((l 1 0).smul_const (mat !![0, 0; 1, 0])).add ((l 1 1).smul_const (mat !![0, 0; 0, 1])))
  simp only [zero_smul, add_zero] at t
  exact t.congr fun k => (e _).symm

end maps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {Ω : Type*} [Fintype Ω] {a : β → E} {γ h : ℝ} {m : ℕ} {p : Ω → ℝ}
  {v : Ω → Fin m → β}

/-- One step moves `z` to `M z` plus a random vector that does not depend on `z`. -/
theorem step_shift (b : β) : Shift (Pk (fun x : E => -x) (fun b _ => a b) (dirac b) (fun _ _ _ => 1) γ h) (mat (stepM γ h)) := fun z f mf => by
  have m1 : Measurable fun y => f (mat (stepM γ h) z + y) := mf.comp (measurable_const_add _)
  rw [GrowKernel.lint_Pk (msr a) γ mf, GrowKernel.lint_Pk (msr a) γ m1]
  refine sum_congr rfl fun c _ => congrArg (· * _) (lintegral_congr fun ξ => congrArg f (Prod.ext ?_ ?_))
  · change z.1 + (h / 2) • z.2 + (h / 2) • (z.2 + h • (-(z.1 + (h / 2) • z.2) + a c)) = ((stepM γ h) 0 0 • z.1 + (stepM γ h) 0 1 • z.2) +
      ((0 : E) + (h / 2) • (0 : E) + (h / 2) • ((0 : E) + h • (-((0 : E) + (h / 2) • (0 : E)) + a c)))
    simp only [stepM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    module
  · change ca γ h • (z.2 + h • (-(z.1 + (h / 2) • z.2) + a c)) + cs γ h • ξ = ((stepM γ h) 1 0 • z.1 + (stepM γ h) 1 1 • z.2) +
      (ca γ h • ((0 : E) + h • (-((0 : E) + (h / 2) • (0 : E)) + a c)) + cs γ h • ξ)
    simp only [stepM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    module

/-- An epoch of `m` steps moves `z` to `M ^ m z` plus a random vector that does not depend on `z`. -/
theorem epo_shift : Shift (epo a γ p v h) (mat (stepM γ h) ^ m) := by
  rw [epo, epoch]
  refine Shift.mix fun ω => ?_
  have := Shift.word (P := fun b => Pk (fun x : E => -x) (fun b _ => a b) (dirac b) (fun _ _ _ => 1) γ h) step_shift (List.ofFn (v ω))
  rwa [List.length_ofFn] at this

/-- The state after one epoch from zero has second moments. -/
theorem epo_sq_fin : ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂epo a γ p v h 0 ≠ ∞ := by
  obtain ⟨e, -⟩ : ∃ e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E, e = stdOrthonormalBasis ℝ E := ⟨_, rfl⟩
  have b : ∀ y : E × E, ENNReal.ofReal (‖y‖ ^ 2) ≤
      ∑ i, (ENNReal.ofReal ((lin (e i) ![1, 0] y + 0) ^ 2) + ENNReal.ofReal ((lin (e i) ![0, 1] y + 0) ^ 2)) := fun y => by
    simp only [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [lin, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add]
    rw [sum_add_distrib, e.sum_sq_inner_right, e.sum_sq_inner_right, Prod.norm_def]
    rcases max_choice ‖y.1‖ ‖y.2‖ with h | h <;> rw [h] <;> nlinarith [sq_nonneg ‖y.1‖, sq_nonneg ‖y.2‖]
  have f : ∀ u L, ∫⁻ y, ENNReal.ofReal ((lin u L y + 0) ^ 2) ∂epo a γ p v h 0 ≠ ∞ := fun u L => by
    rw [epo, epoch, lint_mx]
    refine ENNReal.sum_ne_top.mpr fun ω _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [word_sq]; exact ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top ?_ (lintegral_mono b)
  have ms : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))), Measurable fun y : E × E =>
      ENNReal.ofReal ((lin (e i) ![1, 0] y + 0) ^ 2) + ENNReal.ofReal ((lin (e i) ![0, 1] y + 0) ^ 2) :=
    fun i _ => (sq_meas _ _ _).add (sq_meas _ _ _)
  rw [lintegral_finsetSum _ ms]
  refine ENNReal.sum_ne_top.mpr fun i _ => ?_
  rw [lintegral_add_left (sq_meas _ _ _)]
  exact ENNReal.add_ne_top.mpr ⟨f _ _, f _ _⟩

/-- **The stationary law of the epochs.** For every step size `h < 2`, every number `m ≥ 1` of steps and every law of the batches of an epoch
there is exactly one stationary law, and it has second moments. -/
theorem stationary_law (hγ : 0 < γ) (h0 : 0 < h) (h2 : h < 2) (hp : Wt p) (m0 : 0 < m) :
    ∃ μ : Measure (E × E), (IsProbabilityMeasure μ ∧ epo a γ p v h ∘ₘ μ = μ ∧ MemLp id 2 μ) ∧
      ∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → epo a γ p v h ∘ₘ μ' = μ' → μ' = μ := by
  have mk : IsMarkovKernel (epo a γ p v h) := mx_markov hp fun ω => wk_markov (fun b => GrowKernel.Pk_markov (msr a) γ) _
  have hA : Tendsto (fun k => ((mat (stepM γ h) : E × E →L[ℝ] E × E) ^ m) ^ k) atTop (𝓝 0) := by
    have sub : Tendsto (fun k => m * k) atTop atTop := tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k m0) tendsto_id
    simp only [← pow_mul]
    exact (mat_tendsto ((stable_iff hγ h0).mpr h2)).comp sub
  obtain ⟨⟨μ, pμ, hμ⟩, M⟩ := epo_shift.exists_stat hA (epo_sq_fin (a := a) (γ := γ) (h := h) (p := p) (v := v))
  refine ⟨μ, ⟨pμ, hμ, ?_⟩, fun μ' _ hμ' => epo_shift.unique hA hμ' hμ⟩
  refine (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)]
  exact (M μ pμ hμ).lt_top

end RTS.EpoHeat
