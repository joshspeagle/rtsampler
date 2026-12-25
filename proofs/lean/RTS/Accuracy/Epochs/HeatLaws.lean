import RTS.Accuracy.Epochs.HeatWindows

/-!
# Heat of shuffled epochs, part 4: the variance of the position after many steps (paper: `prop:epoch-heat`)

`lawAt t` is the law of the state of the plain chain after `t` steps, when every epoch uses a new random order `v ω` of its `m` batches.
The mean of a functional `lin u L` moves like the chain without noise (`at_moments`), and its second moment satisfies the recursion `at_succ`.
The extra term of the recursion depends on the place of the step inside the epoch. The mean over `m` consecutive steps sees every place
once, so its recursion has the constant term `gain` (`window_succ`).

For every start with second moments along `u`, `window_limit` is the limit of the means of the variance of `u.x` over `m` consecutive steps, and
`average_limit` the limit of the time averages. `stationary_mean` is the exact value for a stationary law of the chain of epochs.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Matrix Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.EpoHeat

open ChainStep StepSplitting SplitStep KineticRefresh RefreshExpansion EpoWord EpoLaw EpoRec

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Second moments along a direction -/

/-- `E (L₀ u.x + L₁ u.v)²` under the law `μ`. -/
noncomputable def sm (u : E) (μ : Measure (E × E)) (L : Fin 2 → ℝ) : ℝ := ∫ z, lin u L z ^ 2 ∂μ

/-- `E (L₀ u.x + L₁ u.v)` under the law `μ`. -/
noncomputable def mn (u : E) (μ : Measure (E × E)) (L : Fin 2 → ℝ) : ℝ := ∫ z, lin u L z ∂μ

/-- The law `μ` has second moments along `u`. -/
def Sec (u : E) (μ : Measure (E × E)) : Prop := ∀ L, MemLp (lin u L) 2 μ

variable {u : E} {μ : Measure (E × E)} {L : Fin 2 → ℝ} {γ h : ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem sec_of_memLp (hμ : MemLp id 2 μ) (u : E) : Sec u μ := fun L => by
  have h1 : MemLp (fun z : E × E => ⟪u, z.1⟫) 2 μ := ((ContinuousLinearMap.fst ℝ E E).comp_memLp' hμ).const_inner u
  have h2 : MemLp (fun z : E × E => ⟪u, z.2⟫) 2 μ := ((ContinuousLinearMap.snd ℝ E E).comp_memLp' hμ).const_inner u
  exact (h1.const_mul (L 0)).add (h2.const_mul (L 1))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem lint_sq [IsProbabilityMeasure μ] (S : Sec u μ) (L : Fin 2 → ℝ) (t : ℝ) :
    ∫⁻ z, ENNReal.ofReal ((lin u L z + t) ^ 2) ∂μ = ENNReal.ofReal (sm u μ L + 2 * t * mn u μ L + t ^ 2) := by
  have i1 : Integrable (lin u L) μ := (S L).integrable (by norm_num)
  have i2 : Integrable (fun z => lin u L z ^ 2) μ := (S L).integrable_sq
  have e : ∀ z, (lin u L z + t) ^ 2 = lin u L z ^ 2 + 2 * t * lin u L z + t ^ 2 := fun z => by ring
  have i3 : Integrable (fun z => lin u L z ^ 2 + 2 * t * lin u L z) μ := i2.add (i1.const_mul _)
  rw [← ofReal_integral_eq_lintegral_ofReal (by simp only [e]; exact i3.add (integrable_const _)) (.of_forall fun x => sq_nonneg _)]
  simp only [e]
  rw [integral_add i3 (integrable_const _), integral_add i2 (i1.const_mul _), integral_const_mul]
  simp [sm, mn]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem sm_nonneg : 0 ≤ sm u μ L := integral_nonneg fun _ => sq_nonneg _

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem form_nonneg [IsProbabilityMeasure μ] (S : Sec u μ) (L : Fin 2 → ℝ) (t : ℝ) : 0 ≤ sm u μ L + 2 * t * mn u μ L + t ^ 2 := by
  have i1 : Integrable (lin u L) μ := (S L).integrable (by norm_num)
  have i2 : Integrable (fun z => lin u L z ^ 2) μ := (S L).integrable_sq
  have i3 : Integrable (fun z => lin u L z ^ 2 + 2 * t * lin u L z) μ := i2.add (i1.const_mul _)
  have e : sm u μ L + 2 * t * mn u μ L + t ^ 2 = ∫ z, (lin u L z ^ 2 + 2 * t * lin u L z + t ^ 2) ∂μ := by
    rw [integral_add i3 (integrable_const _), integral_add i2 (i1.const_mul _), integral_const_mul]; simp [sm, mn]
  rw [e]
  exact integral_nonneg fun z => (sq_nonneg (lin u L z + t)).trans_eq (by ring)

/-- The converse of `lint_sq`: the integrals of `(lin u L + t)²` give the first two moments. -/
theorem of_lint [IsProbabilityMeasure μ] {A B : (Fin 2 → ℝ) → ℝ} (H : ∀ L t, 0 ≤ A L + 2 * t * B L + t ^ 2 ∧
    ∫⁻ z, ENNReal.ofReal ((lin u L z + t) ^ 2) ∂μ = ENNReal.ofReal (A L + 2 * t * B L + t ^ 2)) :
    Sec u μ ∧ ∀ L, sm u μ L = A L ∧ mn u μ L = B L := by
  have S : Sec u μ := fun L => by
    have h := (H L 0).2
    simp only [add_zero] at h
    rw [memLp_two_iff_integrable_sq (lin_meas u L).aestronglyMeasurable,
      ← lintegral_ofReal_ne_top_iff_integrable ((lin_meas u L).pow_const 2).aestronglyMeasurable (.of_forall fun _ => sq_nonneg _), h]
    exact ENNReal.ofReal_ne_top
  refine ⟨S, fun L => ?_⟩
  have k : ∀ t, sm u μ L + 2 * t * mn u μ L + t ^ 2 = A L + 2 * t * B L + t ^ 2 := fun t => by
    have h := (H L t).2
    rw [lint_sq S] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (form_nonneg S L t) (H L t).1).mp h
  have k0 := k 0
  have k1 := k 1
  exact ⟨by linarith, by linarith⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem sm_tendsto (hs : Stable γ h) (S : Sec u μ) (L : Fin 2 → ℝ) : Tendsto (fun t => sm u μ (L ᵥ* stepM γ h ^ t)) atTop (𝓝 0) := by
  have b : ∀ L, sm u μ L ≤ 2 * L 0 ^ 2 * sm u μ ![1, 0] + 2 * L 1 ^ 2 * sm u μ ![0, 1] := fun L => by
    have i1 := (S ![1, 0]).integrable_sq
    have i2 := (S ![0, 1]).integrable_sq
    rw [sm, sm, sm, ← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i2.const_mul _)]
    refine integral_mono (S L).integrable_sq ((i1.const_mul _).add (i2.const_mul _)) fun z => ?_
    simp only [lin, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add]
    nlinarith [sq_nonneg (L 0 * ⟪u, z.1⟫ - L 1 * ⟪u, z.2⟫)]
  have l := ((((row_tendsto hs L 0).pow 2).const_mul 2).mul_const (sm u μ ![1, 0])).add
    ((((row_tendsto hs L 1).pow 2).const_mul 2).mul_const (sm u μ ![0, 1]))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero] at l
  exact squeeze_zero (fun _ => sm_nonneg) (fun t => b _) l

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem mn_tendsto [IsProbabilityMeasure μ] (hs : Stable γ h) (S : Sec u μ) (L : Fin 2 → ℝ) : Tendsto (fun t => mn u μ (L ᵥ* stepM γ h ^ t)) atTop (𝓝 0) := by
  have e : ∀ L, mn u μ L = L 0 * mn u μ ![1, 0] + L 1 * mn u μ ![0, 1] := fun L => by
    have i1 : Integrable (lin u ![1, 0]) μ := (S ![1, 0]).integrable (by norm_num)
    have i2 : Integrable (lin u ![0, 1]) μ := (S ![0, 1]).integrable (by norm_num)
    rw [mn, mn, mn, ← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i2.const_mul _)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp [lin]
  have l := ((row_tendsto hs L 0).mul_const (mn u μ ![1, 0])).add ((row_tendsto hs L 1).mul_const (mn u μ ![0, 1]))
  rw [zero_mul, zero_mul, add_zero] at l
  exact l.congr fun t => (e _).symm

section chain

variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {a : β → E} {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {m : ℕ}
  {v : Ω → Fin m → β} {s q : ℝ} [IsProbabilityMeasure μ]

/-- An epoch of the plain chain for the target `N(0, I)`: it uses the batches `v ω 0, v ω 1, …`, where `ω` is drawn with the weights `p`. -/
noncomputable def epo (a : β → E) (γ : ℝ) (p : Ω → ℝ) (v : Ω → Fin m → β) (h : ℝ) : Kernel (E × E) (E × E) :=
  epoch (fun x : E => -x) (fun b _ => a b) (fun _ _ _ => 1) γ p (fun ω => List.ofFn (v ω)) h

/-- The law of the state after the first `j` steps of an epoch that starts from the law `μ`. -/
noncomputable def stg (a : β → E) (γ : ℝ) (p : Ω → ℝ) (v : Ω → Fin m → β) (h : ℝ) (j : ℕ) (μ : Measure (E × E)) : Measure (E × E) :=
  stage (fun x : E => -x) (fun b _ => a b) (fun _ _ _ => 1) γ p (fun ω => List.ofFn (v ω)) h j μ

/-- The law of the state after `t` steps from the law `μ`: `t / m` whole epochs, each with a new `ω`, and `t % m` steps of the next one. -/
noncomputable def lawAt (a : β → E) (γ : ℝ) (p : Ω → ℝ) (v : Ω → Fin m → β) (h : ℝ) (μ : Measure (E × E)) (t : ℕ) : Measure (E × E) :=
  stg a γ p v h (t % m) ((fun μ => epo a γ p v h ∘ₘ μ)^[t / m] μ)

omit [Fintype β] [MeasurableSingletonClass β] [IsProbabilityMeasure μ] in
theorem stg_zero (hp : Wt p) : stg a γ p v h 0 μ = μ := by
  have : epoch (fun x : E => -x) (fun b _ => a b) (fun _ _ _ => 1) γ p (fun ω => (List.ofFn (v ω)).take 0) h = Kernel.id := by
    refine Kernel.ext fun z => ?_
    rw [epoch, mx_apply]
    simp only [List.take_zero, wk]
    rw [← Finset.sum_smul, hp.en, one_smul]
  rw [stg, stage, this, Measure.id_comp]

omit [Fintype β] [MeasurableSingletonClass β] [IsProbabilityMeasure μ] in
theorem stg_full : stg a γ p v h m μ = epo a γ p v h ∘ₘ μ := by
  have : ∀ ω, (List.ofFn (v ω)).take m = List.ofFn (v ω) := fun ω => List.take_of_length_le (by simp)
  simp only [stg, stage, this, epo]

theorem epo_markov (hp : Wt p) (j : ℕ) : IsMarkovKernel
    (epoch (fun x : E => -x) (fun b _ => a b) (fun _ _ _ => 1) γ p (fun ω => (List.ofFn (v ω)).take j) h) :=
  mx_markov hp fun _ => wk_markov (fun b => GrowKernel.Pk_markov (ν := dirac b) (Kh := fun _ _ _ => 1) (msr a) γ) _

theorem stg_prob (hp : Wt p) (j : ℕ) : IsProbabilityMeasure (stg a γ p v h j μ) := by
  have := epo_markov (a := a) (v := v) (γ := γ) (h := h) hp j
  rw [stg, stage]; infer_instance

/-- **The first two moments after `j` steps of an epoch.** -/
theorem stg_moments (hp : Wt p) (H : Errs p v a u s q) (S : Sec u μ) {j : ℕ} (hj : j ≤ m) : Sec u (stg a γ p v h j μ) ∧
    ∀ L, sm u (stg a γ p v h j μ) L = sm u μ (L ᵥ* stepM γ h ^ j) + (hits γ h p v a u L j + warm γ h u L j) ∧
      mn u (stg a γ p v h j μ) L = mn u μ (L ᵥ* stepM γ h ^ j) := by
  have pr := stg_prob (a := a) (v := v) (γ := γ) (h := h) (μ := μ) hp j
  refine of_lint fun L t => ?_
  have c0 : 0 ≤ hits γ h p v a u L j + warm γ h u L j := add_nonneg (hits_nonneg hp j) (warm_nonneg j)
  have q0 := form_nonneg S (L ᵥ* stepM γ h ^ j) t
  have len : ∀ ω, ((List.ofFn (v ω)).take j).length = j := fun ω => by simp [hj]
  refine ⟨by linarith, ?_⟩
  rw [stg, stage, Measure.lintegral_bind (Kernel.aemeasurable _) (sq_meas u L t).aemeasurable]
  simp only [epoch_sq hp len (hit_mean H hj) t]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, lint_sq S, hits,
    ← ENNReal.ofReal_add q0 (by rw [hits] at c0; exact c0)]
  congr 1; ring

/-- One more step inside an epoch. -/
theorem stg_succ (hp : Wt p) (H : Errs p v a u s q) (S : Sec u μ) {j : ℕ} (hj : j < m) (L : Fin 2 → ℝ) :
    sm u (stg a γ p v h (j + 1) μ) L = sm u (stg a γ p v h j μ) (L ᵥ* stepM γ h) + add γ h (‖u‖ ^ 2) s q L j := by
  rw [((stg_moments hp H S hj).2 L).1, ((stg_moments hp H S hj.le).2 _).1, hits_succ H hj, warm_succ, Matrix.vecMul_vecMul, ← pow_succ',
    add]
  ring

theorem iter_moments (hp : Wt p) (H : Errs p v a u s q) (S : Sec u μ) (k : ℕ) :
    IsProbabilityMeasure ((fun μ => epo a γ p v h ∘ₘ μ)^[k] μ) ∧ Sec u ((fun μ => epo a γ p v h ∘ₘ μ)^[k] μ) ∧
      ∀ L, mn u ((fun μ => epo a γ p v h ∘ₘ μ)^[k] μ) L = mn u μ (L ᵥ* stepM γ h ^ (m * k)) := by
  induction k with
  | zero => exact ⟨‹IsProbabilityMeasure μ›, S, fun L => by simp⟩
  | succ k ih =>
    obtain ⟨pr, S', e⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨X, hX⟩ : ∃ X, X = (fun μ => epo a γ p v h ∘ₘ μ)^[k] μ := ⟨_, rfl⟩
    rw [← hX] at pr S' e ⊢
    rw [← stg_full]
    obtain ⟨S1, e1⟩ := stg_moments (γ := γ) (h := h) hp H S' le_rfl
    refine ⟨stg_prob hp m, S1, fun L => ?_⟩
    rw [(e1 L).2, e, Matrix.vecMul_vecMul, ← pow_add]
    congr 3; ring

theorem lawAt_next (hp : Wt p) (H : Errs p v a u s q) (S : Sec u μ) (m0 : 0 < m) (t : ℕ) :
    lawAt a γ p v h μ (t + 1) = stg a γ p v h (t % m + 1) ((fun μ => epo a γ p v h ∘ₘ μ)^[t / m] μ) := by
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < m ∧ t = m * k + j := ⟨t / m, t % m, Nat.mod_lt _ m0, (Nat.div_add_mod t m).symm⟩
  have e1 : (m * k + j) % m = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have e2 : (m * k + j) / m = k := by rw [Nat.mul_add_div m0, Nat.div_eq_of_lt hj, add_zero]
  rw [e1, e2, lawAt]
  rcases Nat.lt_or_ge (j + 1) m with h1 | h1
  · rw [add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mul_add_div m0, Nat.div_eq_of_lt h1, add_zero]
  · obtain rfl : m = j + 1 := le_antisymm h1 hj
    have := (iter_moments (γ := γ) (h := h) hp H S (k + 1)).1
    rw [add_assoc, ← mul_add_one, Nat.mul_mod_right, Nat.mul_div_cancel_left _ m0, stg_zero hp, stg_full]
    exact Function.iterate_succ_apply' _ _ _

/-- After `t` steps: a probability with second moments along `u`, and the mean moves like the chain without noise. -/
theorem at_moments (hp : Wt p) (H : Errs p v a u s q) (S : Sec u μ) (m0 : 0 < m) (t : ℕ) : IsProbabilityMeasure (lawAt a γ p v h μ t) ∧
    Sec u (lawAt a γ p v h μ t) ∧ ∀ L, mn u (lawAt a γ p v h μ t) L = mn u μ (L ᵥ* stepM γ h ^ t) := by
  obtain ⟨pr, S', e⟩ := iter_moments (γ := γ) (h := h) hp H S (t / m)
  obtain ⟨S1, e1⟩ := stg_moments (γ := γ) (h := h) hp H S' (Nat.mod_lt t m0).le
  refine ⟨stg_prob hp _, S1, fun L => ?_⟩
  rw [lawAt, (e1 L).2, e, Matrix.vecMul_vecMul, ← pow_add]
  congr 3
  exact (add_comm _ _).trans (Nat.div_add_mod t m)

/-- **The recursion for the second moments.** -/
theorem at_succ (hp : Wt p) (H : Errs p v a u s q) (S : Sec u μ) (m0 : 0 < m) (t : ℕ) (L : Fin 2 → ℝ) :
    sm u (lawAt a γ p v h μ (t + 1)) L = sm u (lawAt a γ p v h μ t) (L ᵥ* stepM γ h) + add γ h (‖u‖ ^ 2) s q L (t % m) := by
  obtain ⟨pr, S', -⟩ := iter_moments (γ := γ) (h := h) hp H S (t / m)
  rw [lawAt_next hp H S m0, stg_succ hp H S' (Nat.mod_lt t m0), lawAt]

theorem cyc (f : ℕ → ℝ) (t : ℕ) : ∑ j ∈ range m, f ((t + j) % m) = ∑ j ∈ range m, f j := by
  induction t with
  | zero => exact sum_congr rfl fun j hj => by rw [zero_add, Nat.mod_eq_of_lt (mem_range.mp hj)]
  | succ t ih =>
    have h1 := sum_range_succ (fun j => f ((t + j) % m)) m
    rw [sum_range_succ', add_zero, Nat.add_mod_right] at h1
    rw [← ih]
    have : ∑ j ∈ range m, f ((t + 1 + j) % m) = ∑ j ∈ range m, f ((t + (j + 1)) % m) :=
      sum_congr rfl fun j _ => by rw [add_assoc, add_comm 1 j]
    rw [this]; linarith

/-- The mean of the second moments over `m` consecutive steps has a recursion with a constant extra term. -/
theorem window_succ (hp : Wt p) (H : Errs p v a u s q) (S : Sec u μ) (m0 : 0 < m) (t : ℕ) (L : Fin 2 → ℝ) :
    (m : ℝ)⁻¹ * ∑ j ∈ range m, sm u (lawAt a γ p v h μ (t + 1 + j)) L =
      (m : ℝ)⁻¹ * ∑ j ∈ range m, sm u (lawAt a γ p v h μ (t + j)) (L ᵥ* stepM γ h) + gain γ h (‖u‖ ^ 2) s q m L := by
  have e : ∀ j, sm u (lawAt a γ p v h μ (t + 1 + j)) L =
      sm u (lawAt a γ p v h μ (t + j)) (L ᵥ* stepM γ h) + add γ h (‖u‖ ^ 2) s q L ((t + j) % m) := fun j => by
    rw [add_right_comm, at_succ hp H S m0]
  simp only [e]
  rw [sum_add_distrib, mul_add, cyc fun j => add γ h (‖u‖ ^ 2) s q L j, mean_add m0]

/-- The limit of the variance: the part of the refreshes, the part of independent errors of the variance `s`, and the part of the
covariance `-q` of two errors of the same epoch. -/
noncomputable def total (γ h N s q : ℝ) (m : ℕ) : ℝ :=
  N * (1 - h ^ 2 / 4) + s * ∑' l, resp γ h l ^ 2 - 2 * q / m * ∑ j ∈ range m, ∑ i ∈ range j, lag γ h (j - i)

/-- **Means over `m` consecutive steps converge**, here for second moments. -/
theorem window_sq (hγ : 0 < γ) (h0 : 0 < h) (hs : Stable γ h) (hp : Wt p) (H : Errs p v a u s q) (S : Sec u μ) (m0 : 0 < m) :
    Tendsto (fun t => (m : ℝ)⁻¹ * ∑ j ∈ range m, sm u (lawAt a γ p v h μ (t + j)) ![1, 0]) atTop (𝓝 (total γ h (‖u‖ ^ 2) s q m)) := by
  refine solve (G := fun t L => (m : ℝ)⁻¹ * ∑ j ∈ range m, sm u (lawAt a γ p v h μ (t + j)) L) (k := gain γ h (‖u‖ ^ 2) s q m)
    (fun t L => window_succ hp H S m0 t L) ?_ (hasSum_gain hγ h0 hs _ s q m)
  have := (tendsto_finsetSum (range m) fun j _ => sm_tendsto hs (at_moments (γ := γ) (h := h) hp H S m0 (0 + j)).2.1 ![1, 0]).const_mul
    (m : ℝ)⁻¹
  simpa using this

/-! ### The variance of the position -/

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem lin_pos (u : E) : lin u ![1, 0] = fun z : E × E => ⟪u, z.1⟫ := funext fun z => by simp [lin]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem var_eq (S : Sec u μ) : Var[fun z : E × E => ⟪u, z.1⟫; μ] = sm u μ ![1, 0] - mn u μ ![1, 0] ^ 2 := by
  have h := S ![1, 0]
  rw [lin_pos] at h
  rw [variance_eq_sub h, sm, mn, lin_pos]; rfl

/-- **Means of the variance over `m` consecutive steps converge**, from every start with second moments along `u`. -/
theorem window_limit (hγ : 0 < γ) (h0 : 0 < h) (hs : Stable γ h) (hp : Wt p) (H : Errs p v a u s q) (S : Sec u μ) (m0 : 0 < m) :
    Tendsto (fun t => (m : ℝ)⁻¹ * ∑ j ∈ range m, Var[fun z : E × E => ⟪u, z.1⟫; lawAt a γ p v h μ (t + j)]) atTop
      (𝓝 (total γ h (‖u‖ ^ 2) s q m)) := by
  have l : Tendsto (fun t => (m : ℝ)⁻¹ * ∑ j ∈ range m, mn u μ (![1, 0] ᵥ* stepM γ h ^ (t + j)) ^ 2) atTop (𝓝 0) := by
    have := (tendsto_finsetSum (range m) fun j _ => ((mn_tendsto hs S ![1, 0]).comp (tendsto_add_atTop_nat j)).pow 2).const_mul (m : ℝ)⁻¹
    simpa using this
  have k := (window_sq hγ h0 hs hp H S m0).sub l
  rw [sub_zero] at k
  refine k.congr fun t => ?_
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨pr, S', e⟩ := at_moments (γ := γ) (h := h) hp H S m0 (t + j)
  rw [var_eq S', e]

/-- **Time averages of the variance** converge to the same limit. -/
theorem average_limit (hγ : 0 < γ) (h0 : 0 < h) (hs : Stable γ h) (hp : Wt p) (H : Errs p v a u s q) (S : Sec u μ) (m0 : 0 < m) :
    Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ range T, Var[fun z : E × E => ⟪u, z.1⟫; lawAt a γ p v h μ t]) atTop
      (𝓝 (total γ h (‖u‖ ^ 2) s q m)) := by
  have k := window_limit hγ h0 hs hp H S m0
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun t => Var[fun z : E × E => ⟪u, z.1⟫; lawAt a γ p v h μ t] := ⟨_, rfl⟩
  have e : ∀ t, Var[fun z : E × E => ⟪u, z.1⟫; lawAt a γ p v h μ t] = g t := fun t => by rw [hg]
  have g0 : ∀ t, 0 ≤ g t := fun t => by rw [← e]; exact variance_nonneg _ _
  simp only [e] at k ⊢
  exact average_of_window g0 m0 k

/-- **The stationary regime**: if `μ` is a stationary law of the chain of epochs, then the mean of the variance over the `m` steps of an epoch
equals the limit. -/
theorem stationary_mean (hγ : 0 < γ) (h0 : 0 < h) (hs : Stable γ h) (hp : Wt p) (H : Errs p v a u s q) (S : Sec u μ) (m0 : 0 < m)
    (hμ : epo a γ p v h ∘ₘ μ = μ) :
    (m : ℝ)⁻¹ * ∑ j ∈ range m, Var[fun z : E × E => ⟪u, z.1⟫; stg a γ p v h j μ] = total γ h (‖u‖ ^ 2) s q m := by
  have it : ∀ k, (fun μ => epo a γ p v h ∘ₘ μ)^[k] μ = μ := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; exact hμ
  have at' : ∀ k, ∀ j ∈ range m, lawAt a γ p v h μ (m * k + j) = stg a γ p v h j μ := fun k j hj => by
    rw [lawAt, it, Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp hj)]
  have l := window_limit hγ h0 hs hp H S m0
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ, V = fun t => (m : ℝ)⁻¹ * ∑ j ∈ range m, Var[fun z : E × E => ⟪u, z.1⟫; lawAt a γ p v h μ (t + j)] :=
    ⟨_, rfl⟩
  rw [← hV] at l
  have c : ∀ k, V (m * k) = (m : ℝ)⁻¹ * ∑ j ∈ range m, Var[fun z : E × E => ⟪u, z.1⟫; stg a γ p v h j μ] := fun k => by
    rw [hV]
    exact congrArg _ (sum_congr rfl fun j hj => by rw [at' k j hj])
  have sub : Tendsto (fun k => m * k) atTop atTop := tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k m0) tendsto_id
  have l2 : Tendsto (fun k => V (m * k)) atTop (𝓝 (total γ h (‖u‖ ^ 2) s q m)) := l.comp sub
  simp only [c] at l2
  exact tendsto_nhds_unique tendsto_const_nhds l2

end chain

end RTS.EpoHeat
