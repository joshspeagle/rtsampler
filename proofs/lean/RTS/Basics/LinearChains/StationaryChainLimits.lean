import RTS.Basics.LinearChains.ConvergenceInProbability

/-!
# Limits of stationary chains in growing dimension (paper: `thm:limit`(i))

A chain is `s_{n+1} = Φ(s_n, ω_n)` with independent `ω_n` of law `N`. `limit`: if an observable `a` of the state is
asymptotically driven by a map `G` with independent inputs of one fixed law, is tight under the stationary laws, and `G` forgets
its start, then the finite-dimensional laws of `a(s_n)` converge weakly to those of the stationary chain of `G`.
The proof compares the two chains on the same noise and lets the limit chain forget its start, so the law of the start is not
needed in advance.
-/

open MeasureTheory Measure Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace RTS.CoordPath

open CoordProb

section chain

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]

/-- One step of the chain on laws. -/
noncomputable def law (Φ : S × Ω → S) (N : Measure Ω) (μ : Measure S) : Measure S := (μ.prod N).map Φ

/-- `μ` is stationary. -/
def Stat (Φ : S × Ω → S) (N : Measure Ω) (μ : Measure S) : Prop := law Φ N μ = μ

/-- The chain from `s` driven by the noise sequence `ω`. -/
def run (Φ : S × Ω → S) (s : S) (ω : ℕ → Ω) : ℕ → S
  | 0 => s
  | n + 1 => Φ (run Φ s ω n, ω n)

theorem run_add (Φ : S × Ω → S) (s : S) (ω : ℕ → Ω) (m j : ℕ) :
    run Φ s ω (m + j) = run Φ (run Φ s ω m) (fun n => ω (n + m)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change Φ (run Φ s ω (m + j), ω (m + j)) = Φ (run Φ (run Φ s ω m) (fun n => ω (n + m)) j, ω (j + m))
    rw [ih, add_comm m j]

/-- The law of the noise sequence. -/
noncomputable def seqL (N : Measure Ω) : Measure (ℕ → Ω) := Measure.infinitePi fun _ => N

variable {Φ : S × Ω → S} {N : Measure Ω} {μ : Measure S} [IsProbabilityMeasure N] [IsProbabilityMeasure μ]

instance : IsProbabilityMeasure (seqL N) := by unfold seqL; infer_instance

theorem prob_law (hΦ : Measurable Φ) : IsProbabilityMeasure (law Φ N μ) :=
  (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance

theorem prob_iter (hΦ : Measurable Φ) (m : ℕ) : IsProbabilityMeasure ((law Φ N)^[m] μ) := by
  induction m with
  | zero => simpa
  | succ m ih => rw [Function.iterate_succ_apply']; exact prob_law hΦ

theorem measurable_run (hΦ : Measurable Φ) (j : ℕ) : Measurable fun p : S × (ℕ → Ω) => run Φ p.1 p.2 j := by
  induction j with
  | zero => exact measurable_fst
  | succ j ih => exact hΦ.comp (ih.prodMk ((measurable_pi_apply j).comp measurable_snd))

/-- The noise sequence from its first member and the rest. -/
def cons (p : Ω × (ℕ → Ω)) (n : ℕ) : Ω := match n with
  | 0 => p.1
  | n + 1 => p.2 n

theorem measurable_cons : Measurable (cons (Ω := Ω)) := by
  refine measurable_pi_iff.mpr fun n => ?_
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

theorem cons_law : ((N.prod (seqL N)).map cons) = seqL N := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  obtain ⟨K, hK⟩ : ∃ K, s ⊆ Finset.range (K + 1) := by
    refine ⟨s.sup id, fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩
  let t' : ℕ → Set Ω := fun i => if i ∈ s then t i else Set.univ
  have mt : ∀ i, MeasurableSet (t' i) := fun i => by
    by_cases hi : i ∈ s
    · simp only [t', hi, if_true]; exact ht i hi
    · simp only [t', hi, if_false]; exact .univ
  have e1 : (cons ⁻¹' (Set.pi s t) : Set (Ω × (ℕ → Ω))) =
      t' 0 ×ˢ Set.pi (Finset.range K : Set ℕ) fun i => t' (i + 1) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_range]
    constructor
    · intro h
      constructor
      · by_cases h0 : 0 ∈ s
        · simp only [t', h0, if_true]; exact h 0 h0
        · simp [t', h0]
      · intro i _
        by_cases h0 : i + 1 ∈ s
        · simp only [t', h0, if_true]; exact h (i + 1) h0
        · simp [t', h0]
    · rintro ⟨h1, h2⟩ i hi
      cases i with
      | zero => have := h1; simp only [t', hi, if_true] at this; exact this
      | succ i =>
        have := h2 i (by have := Finset.mem_range.mp (hK hi); omega)
        simp only [t', hi, if_true] at this; exact this
  have m1 : MeasurableSet (Set.pi (s : Set ℕ) t) := MeasurableSet.pi s.countable_toSet ht
  rw [Measure.map_apply measurable_cons m1, e1, Measure.prod_prod, seqL,
    Measure.infinitePi_pi _ fun i _ => mt (i + 1)]
  have e2 : ∏ i ∈ s, N (t i) = ∏ i ∈ Finset.range (K + 1), N (t' i) := by
    rw [← Finset.prod_subset hK fun i _ hi => by simp [t', hi]]
    exact Finset.prod_congr rfl fun i hi => by simp [t', hi]
  rw [e2, Finset.prod_range_succ']
  exact mul_comm _ _

/-- The state after one step together with the remaining noise. -/
def adv (Φ : S × Ω → S) (p : S × (ℕ → Ω)) : S × (ℕ → Ω) := (Φ (p.1, p.2 0), fun n => p.2 (n + 1))

theorem adv_iter (Φ : S × Ω → S) (p : S × (ℕ → Ω)) (m : ℕ) :
    (adv Φ)^[m] p = (run Φ p.1 p.2 m, fun n => p.2 (n + m)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    refine Prod.ext ?_ ?_
    · change Φ (run Φ p.1 p.2 m, p.2 (0 + m)) = Φ (run Φ p.1 p.2 m, p.2 m)
      rw [zero_add]
    · funext n
      change p.2 (n + 1 + m) = p.2 (n + (m + 1))
      congr 1; ring

theorem measurable_adv (hΦ : Measurable Φ) : Measurable (adv Φ) := by
  refine (hΦ.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).prodMk ?_
  exact measurable_pi_iff.mpr fun n => (measurable_pi_apply (n + 1)).comp measurable_snd

theorem adv_law (hΦ : Measurable Φ) : (μ.prod (seqL N)).map (adv Φ) = (law Φ N μ).prod (seqL N) := by
  have := prob_law (N := N) (μ := μ) hΦ
  have m1 : Measurable (Prod.map (id : S → S) (cons (Ω := Ω))) := measurable_id.prodMap measurable_cons
  have h1 : μ.prod (seqL N) = (μ.prod (N.prod (seqL N))).map (Prod.map id cons) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_cons, Measure.map_id, cons_law]
  have h2 : (μ.prod (N.prod (seqL N))).map (MeasurableEquiv.prodAssoc.symm) = (μ.prod N).prod (seqL N) := by
    rw [← Measure.prodAssoc_prod, Measure.map_map (by fun_prop) (by fun_prop)]; simp
  rw [h1, Measure.map_map (measurable_adv hΦ) m1]
  have e : adv Φ ∘ Prod.map id cons = Prod.map Φ id ∘ (MeasurableEquiv.prodAssoc.symm : S × (Ω × (ℕ → Ω)) → (S × Ω) ×
    (ℕ → Ω)) := by
    funext p; rfl
  rw [e, ← Measure.map_map (hΦ.prodMap measurable_id) (by fun_prop), h2,
    ← Measure.map_prod_map _ _ hΦ measurable_id, Measure.map_id]
  rfl

theorem iter_law (hΦ : Measurable Φ) (m : ℕ) :
    (μ.prod (seqL N)).map ((adv Φ)^[m]) = ((law Φ N)^[m] μ).prod (seqL N) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := prob_iter (N := N) (μ := μ) hΦ m
    rw [Function.iterate_succ', ← Measure.map_map (measurable_adv hΦ) ((measurable_adv hΦ).iterate m), ih, adv_law hΦ,
      Function.iterate_succ_apply']

/-- **The state at time `m` and the noise of the next step are independent**, and the state has the `m`-step law. -/
theorem run_law (hΦ : Measurable Φ) (m : ℕ) :
    (μ.prod (seqL N)).map (fun p => (run Φ p.1 p.2 m, p.2 m)) = ((law Φ N)^[m] μ).prod N := by
  have := prob_iter (N := N) (μ := μ) hΦ m
  have m0 : Measurable fun ω : ℕ → Ω => ω 0 := measurable_pi_apply 0
  have e : (fun p : S × (ℕ → Ω) => (run Φ p.1 p.2 m, p.2 m)) = Prod.map id (fun ω : ℕ → Ω => ω 0) ∘ (adv Φ)^[m] := by
    funext p
    rw [Function.comp_apply, adv_iter]
    simp
  rw [e, ← Measure.map_map (measurable_id.prodMap m0) ((measurable_adv hΦ).iterate m), iter_law hΦ,
    ← Measure.map_prod_map _ _ measurable_id m0, Measure.map_id, seqL, Measure.infinitePi_map_eval]

theorem Stat.iter (h : Stat Φ N μ) (m : ℕ) : (law Φ N)^[m] μ = μ := Function.iterate_fixed h m

/-- One step of the chain applied to a function. -/
noncomputable def Op (Φ : S × Ω → S) (N : Measure Ω) (f : S → ℝ≥0∞) (s : S) : ℝ≥0∞ := ∫⁻ w, f (Φ (s, w)) ∂N

theorem Op_mono {f g : S → ℝ≥0∞} (h : f ≤ g) : Op Φ N f ≤ Op Φ N g := fun _ => lintegral_mono fun _ => h _

theorem Op_const (c : ℝ≥0∞) : Op Φ N (fun _ => c) = fun _ => c := by funext s; simp [Op]

theorem Op_le {f : S → ℝ≥0∞} {c : ℝ≥0∞} {s : S} (h : ∀ w, f (Φ (s, w)) ≤ c) : Op Φ N f s ≤ c :=
  (lintegral_mono h).trans_eq (by simp)

theorem Op_affine (a : ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ∞) (f : S → ℝ≥0∞) (s : S) :
    Op Φ N (fun s' => a + c * f s') s = a + c * Op Φ N f s := by
  rw [Op, lintegral_add_left measurable_const, lintegral_const_mul' _ _ hc]; simp [Op]

theorem measurable_Op (hΦ : Measurable Φ) {f : S → ℝ≥0∞} (hf : Measurable f) : Measurable (Op Φ N f) :=
  (hf.comp hΦ).lintegral_prod_right'

theorem lint_law (hΦ : Measurable Φ) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂law Φ N μ = ∫⁻ s, Op Φ N f s ∂μ := by
  rw [law, lintegral_map hf hΦ]
  exact lintegral_prod _ (hf.comp hΦ).aemeasurable

theorem Stat.lint (h : Stat Φ N μ) (hΦ : Measurable Φ) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂μ = ∫⁻ s, Op Φ N f s ∂μ := by
  conv_lhs => rw [← h]
  exact lint_law hΦ hf

theorem lint_iter (hΦ : Measurable Φ) {f : S → ℝ≥0∞} (hf : Measurable f) (m : ℕ) :
    ∫⁻ s, f s ∂(law Φ N)^[m] μ = ∫⁻ s, (Op Φ N)^[m] f s ∂μ := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    have := prob_iter (N := N) (μ := μ) hΦ m
    rw [Function.iterate_succ_apply', lint_law hΦ hf, ih (measurable_Op hΦ hf), Function.iterate_succ_apply]

end chain

section couple

variable {ι : Type*} {l : Filter ι} {S Ω : ι → Type*} [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (Ω i)]
  {Φ : ∀ i, S i × Ω i → S i} {N : ∀ i, Measure (Ω i)} {μ : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (N i)]
  [∀ i, IsProbabilityMeasure (μ i)] {F Θ : Type*} [SeminormedAddCommGroup F] {a : ∀ i, S i → F} {θ : ∀ i, Ω i → Θ}
  {G : F × Θ → F} {Λ : ℝ}

/-- **Same noise coupling.** If one step of `a` follows `G` in probability at each of the first `J` times, then so do `J` steps.
`b` is an approximation of the start. -/
theorem couple (hΦ : ∀ i, Measurable (Φ i)) (hG : ∀ z z' t, ‖G (z, t) - G (z', t)‖ ≤ Λ * ‖z - z'‖)
    {b : ∀ i, S i × (ℕ → Ω i) → F} (hb : Small l (fun i => (μ i).prod (seqL (N i))) fun i p => a i p.1 - b i p) (J : ℕ)
    (one : ∀ j < J, Small l (fun i => ((law (Φ i) (N i))^[j] (μ i)).prod (N i)) fun i p => a i (Φ i p) - G (a i p.1, θ i p.2)) :
    Small l (fun i => (μ i).prod (seqL (N i)))
      fun i p => a i (run (Φ i) p.1 p.2 J) - run G (b i p) (fun n => θ i (p.2 n)) J := by
  induction J with
  | zero => exact hb
  | succ J ih =>
    have h1 := (one J (Nat.lt_succ_self J)).comp (P := fun i => (μ i).prod (seqL (N i)))
      (T := fun i p => (run (Φ i) p.1 p.2 J, p.2 J))
      (fun i => (measurable_run (hΦ i) J).prodMk ((measurable_pi_apply J).comp measurable_snd))
      (.of_forall fun i => run_law (hΦ i) J)
    have h2 := (ih fun j hj => one j (hj.trans (Nat.lt_succ_self J)))
    have h3 : Small l (fun i => (μ i).prod (seqL (N i))) fun i p =>
        G (a i (run (Φ i) p.1 p.2 J), θ i (p.2 J)) - G (run G (b i p) (fun n => θ i (p.2 n)) J, θ i (p.2 J)) :=
      (Small.const_mul Λ (small_norm.mpr h2)).of_le (.of_forall fun i p => (hG _ _ _).trans (le_abs_self _))
    refine (h1.add h3).of_le (.of_forall fun i p => le_of_eq ?_)
    congr 1
    change a i (Φ i (run (Φ i) p.1 p.2 J, p.2 J)) - G (run G (b i p) (fun n => θ i (p.2 n)) J, θ i (p.2 J)) = _
    abel

end couple

section weak

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F]

/-- Bounded Lipschitz functions do not distinguish families whose difference is small in probability. -/
theorem int_diff {X Y : ∀ i, Ω i → F} (h : Small l P fun i ω => X i ω - Y i ω) (mX : ∀ i, Measurable (X i))
    (mY : ∀ i, Measurable (Y i)) {f : F → ℝ} {B L : ℝ} (hB : ∀ x, |f x| ≤ B) (L0 : 0 ≤ L) (hL : ∀ x y, |f x - f y| ≤ L * ‖x - y‖)
    (mf : Measurable f) : Tendsto (fun i => ∫ ω, f (X i ω) ∂P i - ∫ ω, f (Y i ω) ∂P i) l (𝓝 0) := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ L * δ ≤ ε / 4 := by
    refine ⟨ε / (4 * (L + 1)), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have k : ∀ᶠ i in l, P i {ω | δ ≤ ‖X i ω - Y i ω‖} < ENNReal.ofReal (ε / (8 * (B + 1))) :=
    (tendsto_order.mp (h δ δ0)).2 _ (ENNReal.ofReal_pos.mpr (by positivity))
  filter_upwards [k] with i hi
  have I : ∀ Z : Ω i → F, Measurable Z → Integrable (fun ω => f (Z ω)) (P i) := fun Z mZ =>
    Integrable.of_bound (mf.comp mZ).aestronglyMeasurable B (.of_forall fun ω => hB _)
  have mA : MeasurableSet {ω | δ ≤ ‖X i ω - Y i ω‖} := measurableSet_le measurable_const ((mX i).sub (mY i)).norm
  have pt : ∀ ω, ‖f (X i ω) - f (Y i ω)‖ ≤ L * δ + {ω | δ ≤ ‖X i ω - Y i ω‖}.indicator (fun _ => 2 * B) ω := fun ω => by
    by_cases hω : δ ≤ ‖X i ω - Y i ω‖
    · rw [Set.indicator_of_mem (show ω ∈ {ω | δ ≤ ‖X i ω - Y i ω‖} from hω), Real.norm_eq_abs]
      have := abs_sub (f (X i ω)) (f (Y i ω))
      have := hB (X i ω); have := hB (Y i ω)
      nlinarith
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | δ ≤ ‖X i ω - Y i ω‖} from hω), add_zero, Real.norm_eq_abs]
      exact (hL _ _).trans (mul_le_mul_of_nonneg_left (not_le.mp hω).le L0)
  rw [Real.dist_0_eq_abs, ← integral_sub (I _ (mX i)) (I _ (mY i)), ← Real.norm_eq_abs]
  have J : Integrable (fun ω => L * δ + {ω | δ ≤ ‖X i ω - Y i ω‖}.indicator (fun _ => 2 * B) ω) (P i) :=
    (integrable_const _).add ((integrable_const _).indicator mA)
  refine (norm_integral_le_of_norm_le J (.of_forall pt)).trans_lt ?_
  rw [integral_add (integrable_const _) ((integrable_const _).indicator mA), integral_indicator_const _ mA]
  have r : (P i).real {ω | δ ≤ ‖X i ω - Y i ω‖} ≤ ε / (8 * (B + 1)) := by
    rw [Measure.real]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hi.le
  have r2 : ε / (8 * (B + 1)) * (2 * B) ≤ ε / 4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  simp only [integral_const, probReal_univ, one_smul, smul_eq_mul]
  have := mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ 2 * B)
  linarith

end weak

end RTS.CoordPath
