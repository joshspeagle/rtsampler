import RTS.Basics.LinearChains.ObservableLimits

/-!
# Processes that are asymptotically linear with independent noise (paper: `res:radial`, `thm:limit-chain`, `thm:unadjusted`)

`a_i` are observables of stationary chains. Suppose that, given the present state `s`, the value `a_i` after one step has the
characteristic function `χ(u) e^{i⟪J a_i(s), u⟫}` up to an error that vanishes in mean, where `χ` is the characteristic
function of a law `κ`. Then the process `a_i(s_0), a_i(s_1), …` converges in finite-dimensional laws to the chain `z' = J z +
w` with independent `w ∼ κ` (`process`). The law of the start does not have to be known if `J` is stable and the observables
are tight (`start`).
-/

open MeasureTheory Measure Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusProcess

open CoordProb CoordPath CoordWeak

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The function `e^{i⟪z, u⟫}`. -/
noncomputable def ch (u z : F) : ℂ := Complex.exp ((⟪z, u⟫ : ℝ) * Complex.I)

theorem ch_norm (u z : F) : ‖ch u z‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem ch_cont (u : F) : Continuous (ch u) := by unfold ch; fun_prop

theorem ch_zero (z : F) : ch 0 z = 1 := by simp [ch]

theorem ch_zero' (u : F) : ch u 0 = 1 := by simp [ch]

theorem ch_add (u z w : F) : ch u (z + w) = ch u z * ch u w := by
  rw [ch, ch, ch, ← Complex.exp_add, inner_add_left]; push_cast; ring_nf

theorem ch_add' (u v z : F) : ch (u + v) z = ch u z * ch v z := by
  rw [ch, ch, ch, ← Complex.exp_add, inner_add_right]; push_cast; ring_nf

theorem ch_adj [CompleteSpace F] (J : F →L[ℝ] F) (u z : F) : ch (J.adjoint u) z = ch u (J z) := by
  rw [ch, ch, ContinuousLinearMap.adjoint_inner_right]

theorem ch_one (u z : F) : ‖ch u z - 1‖ ≤ ‖u‖ * ‖z‖ := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := ⟪z, u⟫)
  rw [ch, mul_comm]
  refine h.trans ((abs_real_inner_le_norm z u).trans (le_of_eq (mul_comm _ _)))

theorem ch_sub (u z w : F) : ‖ch u z - ch u w‖ ≤ ‖u‖ * ‖z - w‖ := by
  have e : ch u z - ch u w = ch u w * (ch u (z - w) - 1) := by
    rw [mul_sub, ← ch_add, mul_one, add_sub_cancel]
  rw [e, norm_mul, ch_norm, one_mul]; exact ch_one u _

theorem ch_two (u z w : F) : ‖ch u z - ch u w‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [ch_norm, ch_norm]; norm_num

/-- The points of the recursion for the characteristic function of a path. -/
noncomputable def TT [CompleteSpace F] (J : F →L[ℝ] F) : ℕ → (ℕ → F) → F
  | 0, t => t 0
  | n + 1, t => t 0 + J.adjoint (TT J n fun j => t (j + 1))

/-- The factors of the recursion for the characteristic function of a path. -/
noncomputable def CC [CompleteSpace F] (J : F →L[ℝ] F) (χ : F → ℂ) : ℕ → (ℕ → F) → ℂ
  | 0, _ => 1
  | n + 1, t => CC J χ n (fun j => t (j + 1)) * χ (TT J n fun j => t (j + 1))

theorem CC_norm [CompleteSpace F] (J : F →L[ℝ] F) {χ : F → ℂ} (hχ : ∀ u, ‖χ u‖ ≤ 1) (n : ℕ) (t : ℕ → F) : ‖CC J χ n t‖ ≤ 1 := by
  induction n generalizing t with
  | zero => simp [CC]
  | succ n ih =>
    rw [CC, norm_mul]
    exact mul_le_one₀ (ih _) (norm_nonneg _) (hχ _)

section one

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]

/-- The characteristic function of the path of the observable from the state `s`. -/
noncomputable def Psi (Φ : S × Ω → S) (N : Measure Ω) (a : S → F) : ℕ → (ℕ → F) → S → ℂ
  | 0, t, s => ch (t 0) (a s)
  | n + 1, t, s => ch (t 0) (a s) * ∫ w, Psi Φ N a n (fun j => t (j + 1)) (Φ (s, w)) ∂N

variable {Φ : S × Ω → S} {N : Measure Ω} {μ : Measure S} [IsProbabilityMeasure N] [IsProbabilityMeasure μ] {a : S → F}

theorem Psi_norm (n : ℕ) (t : ℕ → F) (s : S) : ‖Psi Φ N a n t s‖ ≤ 1 := by
  induction n generalizing t s with
  | zero => rw [Psi, ch_norm]
  | succ n ih =>
    rw [Psi, norm_mul, ch_norm, one_mul]
    have := norm_integral_le_of_norm_le_const (μ := N) (f := fun w => Psi Φ N a n (fun j => t (j + 1)) (Φ (s, w))) (C := 1)
      (.of_forall fun w => ih _ _)
    simpa using this

variable [MeasurableSpace F] [BorelSpace F]

theorem ch_meas (u : F) (ma : Measurable a) : Measurable fun s => ch u (a s) := (ch_cont u).measurable.comp ma

theorem Psi_meas (hΦ : Measurable Φ) (ma : Measurable a) (n : ℕ) (t : ℕ → F) : Measurable (Psi Φ N a n t) := by
  induction n generalizing t with
  | zero => exact ch_meas _ ma
  | succ n ih =>
    refine (ch_meas _ ma).mul ?_
    have m : Measurable fun p : S × Ω => Psi Φ N a n (fun j => t (j + 1)) (Φ p) := (ih _).comp hΦ
    exact (m.stronglyMeasurable.integral_prod_right (ν := N)
        (f := fun s w => Psi Φ N a n (fun j => t (j + 1)) (Φ (s, w)))).measurable

theorem bdd_int {X : Type*} [MeasurableSpace X] {P : Measure X} [IsFiniteMeasure P] {f : X → ℂ} (mf : Measurable f) {C : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ C) : Integrable f P := Integrable.of_bound mf.aestronglyMeasurable C (.of_forall hf)

theorem prod_norm (t : ℕ → F) (z : ℕ → F) (n : ℕ) : ‖∏ j ∈ Finset.range n, ch (t j) (z j)‖ = 1 := by
  rw [norm_prod]; simp [ch_norm]

theorem prod_meas (hΦ : Measurable Φ) (ma : Measurable a) (t : ℕ → F) (n : ℕ) :
    Measurable fun p : S × (ℕ → Ω) => ∏ j ∈ Finset.range n, ch (t j) (a (run Φ p.1 p.2 j)) :=
  Finset.measurable_fun_prod _ fun j _ => ch_meas _ (ma.comp (measurable_run hΦ j))

theorem run_cons (Φ : S × Ω → S) (s : S) (w : Ω) (ω : ℕ → Ω) (j : ℕ) :
    run Φ s (cons (w, ω)) (j + 1) = run Φ (Φ (s, w)) ω j := by
  rw [add_comm, run_add]; rfl

/-- The characteristic function of the path from `s`. -/
theorem path_cf (hΦ : Measurable Φ) (ma : Measurable a) (n : ℕ) (t : ℕ → F) (s : S) :
    ∫ ω, ∏ j ∈ Finset.range (n + 1), ch (t j) (a (run Φ s ω j)) ∂seqL N = Psi Φ N a n t s := by
  induction n generalizing t s with
  | zero => simp [run, Psi]
  | succ n ih =>
    have mr : ∀ j, Measurable fun ω : ℕ → Ω => a (run Φ s ω j) := fun j =>
      ma.comp ((measurable_run hΦ j).comp (measurable_prodMk_left (x := s)))
    have m : Measurable fun ω : ℕ → Ω => ∏ j ∈ Finset.range (n + 1 + 1), ch (t j) (a (run Φ s ω j)) :=
      Finset.measurable_fun_prod _ fun j _ => ch_meas (t j) (mr j)
    have e : ∀ q : Ω × (ℕ → Ω), ∏ j ∈ Finset.range (n + 1 + 1), ch (t j) (a (run Φ s (cons q) j)) =
        ch (t 0) (a s) * ∏ j ∈ Finset.range (n + 1), ch (t (j + 1)) (a (run Φ (Φ (s, q.1)) q.2 j)) := fun q => by
      rw [Finset.prod_range_succ', mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun j _ => by rw [← run_cons]
    have m2 : Measurable fun q : Ω × (ℕ → Ω) =>
        ch (t 0) (a s) * ∏ j ∈ Finset.range (n + 1), ch (t (j + 1)) (a (run Φ (Φ (s, q.1)) q.2 j)) := by
      simp only [← e]; exact m.comp measurable_cons
    have h1 : ∫ ω, ∏ j ∈ Finset.range (n + 1 + 1), ch (t j) (a (run Φ s ω j)) ∂seqL N =
        ∫ q, ∏ j ∈ Finset.range (n + 1 + 1), ch (t j) (a (run Φ s (cons q) j)) ∂N.prod (seqL N) := by
      conv_lhs => rw [← cons_law (N := N)]
      exact integral_map measurable_cons.aemeasurable m.aestronglyMeasurable
    have I : Integrable (fun q : Ω × (ℕ → Ω) =>
        ch (t 0) (a s) * ∏ j ∈ Finset.range (n + 1), ch (t (j + 1)) (a (run Φ (Φ (s, q.1)) q.2 j))) (N.prod (seqL N)) :=
      bdd_int m2 (C := 1) fun q => by rw [norm_mul, ch_norm, one_mul]; exact (prod_norm _ _ _).le
    have h2 := integral_prod _ I
    rw [h1]
    simp only [e]
    rw [h2]
    simp only [integral_const_mul, Psi]
    congr 1
    refine integral_congr_ae (.of_forall fun w => ?_)
    exact ih (fun j => t (j + 1)) (Φ (s, w))

/-- The error of one step, given the state. -/
noncomputable def er (Φ : S × Ω → S) (N : Measure Ω) (a : S → F) (J : F →L[ℝ] F) (χ : F → ℂ) (u : F) (s : S) : ℝ :=
  ‖∫ w, ch u (a (Φ (s, w))) ∂N - χ u * ch u (J (a s))‖

theorem mean_meas (hΦ : Measurable Φ) (ma : Measurable a) (u : F) : Measurable fun s => ∫ w, ch u (a (Φ (s, w))) ∂N :=
  ((ch_meas u (ma.comp hΦ)).stronglyMeasurable.integral_prod_right (ν := N) (f := fun s w => ch u (a (Φ (s, w))))).measurable

theorem mean_norm (u : F) (s : S) : ‖∫ w, ch u (a (Φ (s, w))) ∂N‖ ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := N) (f := fun w => ch u (a (Φ (s, w)))) (C := 1)
      (.of_forall fun w => (ch_norm _ _).le)
  simpa using this

theorem er_int (hΦ : Measurable Φ) (ma : Measurable a) (J : F →L[ℝ] F) {χ : F → ℂ} (u : F) : Integrable (er Φ N a J χ u) μ := by
  have m : Measurable (er Φ N a J χ u) := by
    unfold er
    exact ((mean_meas hΦ ma u).sub ((ch_meas u (J.continuous.measurable.comp ma)).const_mul _)).norm
  refine Integrable.of_bound m.aestronglyMeasurable (1 + ‖χ u‖) (.of_forall fun s => ?_)
  rw [er, norm_norm]
  refine (norm_sub_le _ _).trans (add_le_add (mean_norm u s) ?_)
  rw [norm_mul, ch_norm, mul_one]

variable [CompleteSpace F]

/-- The error of a path, given its start. -/
noncomputable def E (Φ : S × Ω → S) (N : Measure Ω) (a : S → F) (J : F →L[ℝ] F) (χ : F → ℂ) (n : ℕ) (t : ℕ → F) (s : S) : ℝ :=
  ‖Psi Φ N a n t s - CC J χ n t * ch (TT J n t) (a s)‖

theorem E_meas (hΦ : Measurable Φ) (ma : Measurable a) (J : F →L[ℝ] F) (χ : F → ℂ) (n : ℕ) (t : ℕ → F) :
    Measurable (E Φ N a J χ n t) :=
  ((Psi_meas hΦ ma n t).sub ((ch_meas _ ma).const_mul _)).norm

theorem E_le (J : F →L[ℝ] F) {χ : F → ℂ} (hχ : ∀ u, ‖χ u‖ ≤ 1) (n : ℕ) (t : ℕ → F) (s : S) : E Φ N a J χ n t s ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, ch_norm, mul_one]
  linarith [Psi_norm (Φ := Φ) (N := N) (a := a) n t s, CC_norm J hχ n t]

/-- The errors of the steps add up. -/
theorem E_step (hΦ : Measurable Φ) (ma : Measurable a) (st : Stat Φ N μ) (J : F →L[ℝ] F) {χ : F → ℂ} (hχ : ∀ u, ‖χ u‖ ≤ 1)
    (n : ℕ)
    (t : ℕ → F) : ∫ s, E Φ N a J χ (n + 1) t s ∂μ ≤
      ∫ s, E Φ N a J χ n (fun j => t (j + 1)) s ∂μ + ∫ s, er Φ N a J χ (TT J n fun j => t (j + 1)) s ∂μ := by
  obtain ⟨t', ht⟩ : ∃ t' : ℕ → F, t' = fun j => t (j + 1) := ⟨_, rfl⟩
  have mE := E_meas (N := N) hΦ ma J χ n t'
  have bE : ∀ s, ‖E Φ N a J χ n t' s‖ ≤ 2 := fun s => by
    rw [E, norm_norm]; exact E_le J hχ n t' s
  have IE : Integrable (fun p : S × Ω => E Φ N a J χ n t' (Φ p)) (μ.prod N) :=
    Integrable.of_bound (mE.comp hΦ).aestronglyMeasurable 2 (.of_forall fun p => bE _)
  have pt : ∀ s, E Φ N a J χ (n + 1) t s ≤ ∫ w, E Φ N a J χ n t' (Φ (s, w)) ∂N + er Φ N a J χ (TT J n t') s := fun s => by
    have ms : Measurable fun w : Ω => Φ (s, w) := hΦ.comp measurable_prodMk_left
    have i1 : Integrable (fun w => Psi Φ N a n t' (Φ (s, w))) N :=
        bdd_int ((Psi_meas hΦ ma n t').comp ms) (C := 1) fun w => Psi_norm _ _ _
    have i2 : Integrable (fun w => CC J χ n t' * ch (TT J n t') (a (Φ (s, w)))) N :=
      bdd_int (((ch_meas _ ma).comp ms).const_mul _) (C := 1) fun w => by
        rw [norm_mul, ch_norm, mul_one]; exact CC_norm J hχ n t'
    have e : Psi Φ N a (n + 1) t s - CC J χ (n + 1) t * ch (TT J (n + 1) t) (a s) =
        ch (t 0) (a s) * (∫ w, (Psi Φ N a n t' (Φ (s, w)) - CC J χ n t' * ch (TT J n t') (a (Φ (s, w)))) ∂N +
          CC J χ n t' * (∫ w, ch (TT J n t') (a (Φ (s, w))) ∂N - χ (TT J n t') * ch (TT J n t') (J (a s)))) := by
      rw [integral_sub i1 i2, integral_const_mul, Psi, CC, TT, ch_add', ch_adj, ← ht]
      ring
    rw [E, e, norm_mul, ch_norm, one_mul]
    refine (norm_add_le _ _).trans (add_le_add ((norm_integral_le_integral_norm _).trans (le_of_eq rfl)) ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (CC_norm J hχ n t')
  have Ie : Integrable (E Φ N a J χ (n + 1) t) μ :=
    Integrable.of_bound (E_meas hΦ ma J χ _ t).aestronglyMeasurable 2
        (.of_forall fun s => by rw [E, norm_norm]; exact E_le J hχ _ t s)
  have key : ∫ s, ∫ w, E Φ N a J χ n t' (Φ (s, w)) ∂N ∂μ = ∫ s, E Φ N a J χ n t' s ∂μ := by
    rw [← integral_prod (fun p : S × Ω => E Φ N a J χ n t' (Φ p)) IE]
    conv_rhs => rw [← st, law, integral_map hΦ.aemeasurable mE.aestronglyMeasurable]
  rw [← ht, ← key, ← integral_add IE.integral_prod_left (er_int hΦ ma J _)]
  exact integral_mono Ie (IE.integral_prod_left.add (er_int hΦ ma J _)) pt

end one

/-! ### The limit chain -/

section limit

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The limit chain `z' = J z + w`. -/
def G (J : F →L[ℝ] F) (p : F × F) : F := J p.1 + p.2

theorem G_meas (J : F →L[ℝ] F) : Measurable (G J) := by unfold G; fun_prop

variable {κ ν : Measure F} [IsProbabilityMeasure κ] [IsProbabilityMeasure ν]

theorem cf_eq (κ : Measure F) (u : F) : charFun κ u = ∫ z, ch u z ∂κ := rfl

theorem cf_norm (u : F) : ‖charFun κ u‖ ≤ 1 := norm_charFun_le_one u

/-- For the limit chain the recursion is exact. -/
theorem G_psi (J : F →L[ℝ] F) (n : ℕ) (t : ℕ → F) (z : F) :
    Psi (G J) κ (id : F → F) n t z = CC J (charFun κ) n t * ch (TT J n t) z := by
  induction n generalizing t z with
  | zero => simp [Psi, CC, TT]
  | succ n ih =>
    simp only [Psi, ih, id, G, integral_const_mul, ch_add, CC, TT, ch_add', ch_adj]
    rw [cf_eq]; ring

/-- The characteristic function after one step of the limit chain. -/
theorem G_law (J : F →L[ℝ] F) (u : F) : charFun ((ν.prod κ).map (G J)) u = charFun κ u * charFun ν (J.adjoint u) := by
  have m : Measurable (ch u : F → ℂ) := (ch_cont u).measurable
  have I : Integrable (fun p : F × F => ch u (G J p)) (ν.prod κ) :=
      bdd_int (m.comp (G_meas J)) (C := 1) fun p => (ch_norm _ _).le
  rw [cf_eq, integral_map (G_meas J).aemeasurable m.aestronglyMeasurable, integral_prod _ I]
  simp only [G, ch_add, integral_const_mul]
  rw [integral_mul_const, mul_comm, cf_eq, cf_eq]
  simp only [ch_adj]

/-- A law with the invariance of the characteristic function is stationary. -/
theorem stat_of_cf (J : F →L[ℝ] F) (h : ∀ u, charFun κ u * charFun ν (J.adjoint u) = charFun ν u) : Stat (G J) κ ν := by
  haveI : IsProbabilityMeasure ((ν.prod κ).map (G J)) := inferInstance
  have e : (ν.prod κ).map (G J) = ν := Measure.ext_of_charFun (funext fun u => by rw [G_law, h])
  exact e

/-- A stationary law of the limit chain. -/
theorem G_stat (J : F →L[ℝ] F) (st : Stat (G J) κ ν) (u : F) : charFun ν u = charFun κ u * charFun ν (J.adjoint u) := by
  have m : Measurable (ch u : F → ℂ) := (ch_cont u).measurable
  have I : Integrable (fun p : F × F => ch u (G J p)) (ν.prod κ) :=
      bdd_int (m.comp (G_meas J)) (C := 1) fun p => (ch_norm _ _).le
  rw [cf_eq ν u]
  conv_lhs => rw [← st, law, integral_map (G_meas J).aemeasurable m.aestronglyMeasurable, integral_prod _ I]
  simp only [G, ch_add, integral_const_mul]
  rw [integral_mul_const, mul_comm, cf_eq, cf_eq]
  simp only [ch_adj]

end limit

/-! ### Families of chains -/

section family

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {S Ω : ℕ → Type*} [∀ i, MeasurableSpace (S i)]
  [∀ i, MeasurableSpace (Ω i)] {Φ : ∀ i, S i × Ω i → S i} {N : ∀ i, Measure (Ω i)} {μ : ∀ i, Measure (S i)}
  [∀ i, IsProbabilityMeasure (N i)] [∀ i, IsProbabilityMeasure (μ i)] {a : ∀ i, S i → F} {κ ν : Measure F}
  [IsProbabilityMeasure κ] [IsProbabilityMeasure ν] {J : F →L[ℝ] F}

/-- One step has the characteristic function of the limit chain, up to an error that vanishes in mean. -/
def One (Φ : ∀ i, S i × Ω i → S i) (N : ∀ i, Measure (Ω i)) (μ : ∀ i, Measure (S i)) (a : ∀ i, S i → F) (J : F →L[ℝ] F)
    (κ : Measure F) : Prop :=
  ∀ u, Tendsto (fun i => ∫ s, er (Φ i) (N i) (a i) J (charFun κ) u s ∂μ i) atTop (𝓝 0)

theorem err (hΦ : ∀ i, Measurable (Φ i)) (hμ : ∀ i, Stat (Φ i) (N i) (μ i)) (ma : ∀ i, Measurable (a i)) (one : One Φ N μ a J κ)
    (n : ℕ) (t : ℕ → F) : Tendsto (fun i => ∫ s, E (Φ i) (N i) (a i) J (charFun κ) n t s ∂μ i) atTop (𝓝 0) := by
  induction n generalizing t with
  | zero => simp [E, Psi, CC, TT]
  | succ n ih =>
    have h := (ih fun j => t (j + 1)).add (one (TT J n fun j => t (j + 1)))
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun i => integral_nonneg fun s => norm_nonneg _)
      fun i => E_step (hΦ i) (ma i) (hμ i) J (fun u => cf_norm u) n t

/-- The characteristic function of a path. -/
theorem path_charFun {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {Φ : S × Ω → S} {N : Measure Ω} {μ : Measure S}
    [IsProbabilityMeasure N] [IsProbabilityMeasure μ] {a : S → F} (hΦ : Measurable Φ) (ma : Measurable a) (n : ℕ)
    (t : PiLp 2 fun _ : Fin (n + 1) => F) : charFun ((fdd hΦ ma N μ n : Measure (Fin (n + 1) → F)).map (WithLp.toLp 2)) t =
      ∫ s, Psi Φ N a n (fun j => if h : j < n + 1 then t ⟨j, h⟩ else 0) s ∂μ := by
  have mp := measurable_path hΦ ma n
  have mL : Measurable (WithLp.toLp 2 : (Fin (n + 1) → F) → PiLp 2 fun _ : Fin (n + 1) => F) :=
    (PiLp.continuous_toLp 2 _).measurable
  have mc : Measurable fun x : PiLp 2 fun _ : Fin (n + 1) => F => ch t x := (ch_cont t).measurable
  obtain ⟨t', ht⟩ : ∃ t' : ℕ → F, t' = fun j => if h : j < n + 1 then t ⟨j, h⟩ else 0 := ⟨_, rfl⟩
  have e1 : ∀ p : S × (ℕ → Ω), ch t (WithLp.toLp 2 (path Φ a n p)) = ∏ j ∈ Finset.range (n + 1),
      ch (t' j) (a (run Φ p.1 p.2 j)) := by
    intro p
    rw [Finset.prod_range]
    simp only [ch, ← Complex.exp_sum, PiLp.inner_apply, ← Finset.sum_mul, Complex.ofReal_sum]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    have e2 : t' j = t j := by rw [ht]; exact dif_pos j.2
    rw [e2]; rfl
  rw [cf_eq, integral_map mL.aemeasurable mc.aestronglyMeasurable]
  have h1 : ∫ y, ch t (WithLp.toLp 2 y) ∂(μ.prod (seqL N)).map (path Φ a n) =
      ∫ p, ch t (WithLp.toLp 2 (path Φ a n p)) ∂μ.prod (seqL N) :=
    integral_map (f := fun y => ch t (WithLp.toLp 2 y)) mp.aemeasurable (mc.comp mL).aestronglyMeasurable
  refine h1.trans ?_
  simp only [e1]
  rw [integral_prod _ (bdd_int (prod_meas hΦ ma t' (n + 1)) (C := 1) fun p => (prod_norm _ _ _).le)]
  simp only [path_cf hΦ ma, ht]

/-- **The limit of the process**, given the limit of its start. -/
theorem process (hΦ : ∀ i, Measurable (Φ i)) (hμ : ∀ i, Stat (Φ i) (N i) (μ i)) (ma : ∀ i, Measurable (a i))
    (one : One Φ N μ a J κ)
    (start : ∀ u, Tendsto (fun i => ∫ s, ch u (a i s) ∂μ i) atTop (𝓝 (charFun ν u))) (n : ℕ) :
    Tendsto (fun i => fdd (hΦ i) (ma i) (N i) (μ i) n) atTop (𝓝 (fdd (G_meas J) measurable_id κ ν n)) := by
  have key : Tendsto (fun i => (fdd (hΦ i) (ma i) (N i) (μ i) n).map (WithLp.toLp 2 : (Fin (n + 1) → F) → PiLp 2 fun _ => F))
      atTop
      (𝓝 ((fdd (G_meas J) measurable_id κ ν n).map (WithLp.toLp 2 : (Fin (n + 1) → F) → PiLp 2 fun _ => F))) := by
    rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    intro t
    obtain ⟨t', ht⟩ : ∃ t' : ℕ → F, t' = fun j => if h : j < n + 1 then t ⟨j, h⟩ else 0 := ⟨_, rfl⟩
    have c1 := fun i => path_charFun (N := N i) (μ := μ i) (hΦ i) (ma i) n t
    have c2 := path_charFun (N := κ) (μ := ν) (G_meas J) (measurable_id (α := F)) n t
    rw [← ht] at c2
    simp only [← ht] at c1
    simp only [ProbabilityMeasure.toMeasure_map, c1, c2, G_psi]
    rw [integral_const_mul, ← cf_eq]
    have lim := (start (TT J n t')).const_mul (CC J (charFun κ) n t')
    refine lim.congr_dist ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (err hΦ hμ ma one n t') (fun i => dist_nonneg) fun i =>
        ?_
    have i1 : Integrable (Psi (Φ i) (N i) (a i) n t') (μ i) :=
        bdd_int (Psi_meas (hΦ i) (ma i) n t') (C := 1) fun s => Psi_norm _ _ _
    have i2 : Integrable (fun s => CC J (charFun κ) n t' * ch (TT J n t') (a i s)) (μ i) :=
      bdd_int ((ch_meas _ (ma i)).const_mul _) (C := 1) fun s => by
        rw [norm_mul, ch_norm, mul_one]; exact CC_norm J (fun u => cf_norm u) n t'
    rw [dist_comm, dist_eq_norm, ← integral_const_mul, ← integral_sub i1 i2]
    exact norm_integral_le_integral_norm _
  have back := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ key (PiLp.continuous_ofLp 2 fun _ : Fin (n + 1) => F)
  have id1 : ∀ P : ProbabilityMeasure (Fin (n + 1) → F), (P.map (WithLp.toLp 2 : (Fin (n + 1) → F) → PiLp 2 fun _ => F)).map
      (WithLp.ofLp : (PiLp 2 fun _ : Fin (n + 1) => F) → Fin (n + 1) → F) = P := fun P => by
    refine ProbabilityMeasure.toMeasure_injective ?_
    have := Measure.map_map (μ := (P : Measure (Fin (n + 1) → F))) (PiLp.continuous_ofLp 2 fun _ : Fin (n + 1) => F).measurable
      (PiLp.continuous_toLp 2 fun _ : Fin (n + 1) => F).measurable
    exact this.trans Measure.map_id
  simpa only [id1] using back

/-- The characteristic functions of the start, for a stable limit chain. -/
theorem start (hΦ : ∀ i, Measurable (Φ i)) (hμ : ∀ i, Stat (Φ i) (N i) (μ i)) (ma : ∀ i, Measurable (a i))
    (one : One Φ N μ a J κ)
    (st : Stat (G J) κ ν) (stable : ∀ u, Tendsto (fun m => (J.adjoint)^[m] u) atTop (𝓝 0)) (tight : Tight atTop μ a) (u : F) :
    Tendsto (fun i => ∫ s, ch u (a i s) ∂μ i) atTop (𝓝 (charFun ν u)) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → F → ℂ, φ = fun i u => ∫ s, ch u (a i s) ∂μ i := ⟨_, rfl⟩
  -- one step
  have s1 : ∀ v, Tendsto (fun i => ‖φ i v - charFun κ v * φ i (J.adjoint v)‖) atTop (𝓝 0) := fun v => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (one v) (fun i => norm_nonneg _) fun i => ?_
    have I : Integrable (fun p : S i × Ω i => ch v (a i (Φ i p))) ((μ i).prod (N i)) :=
      bdd_int (ch_meas v ((ma i).comp (hΦ i))) (C := 1) fun p => (ch_norm _ _).le
    have e1 : φ i v = ∫ s, ∫ w, ch v (a i (Φ i (s, w))) ∂N i ∂μ i := by
      rw [hφ, ← integral_prod (fun p : S i × Ω i => ch v (a i (Φ i p))) I]
      have h1 : ∫ s, ch v (a i s) ∂μ i = ∫ s, ch v (a i s) ∂law (Φ i) (N i) (μ i) := by
        have := hμ i
        rw [Stat] at this
        rw [this]
      refine h1.trans ?_
      exact integral_map (hΦ i).aemeasurable (ch_meas v (ma i)).aestronglyMeasurable
    have i2 : Integrable (fun s => charFun κ v * ch v (J (a i s))) (μ i) :=
      bdd_int ((ch_meas v (J.continuous.measurable.comp (ma i))).const_mul _) (C := 1) fun s => by
        rw [norm_mul, ch_norm, mul_one]; exact cf_norm v
    rw [e1, hφ]
    simp only [ch_adj]
    rw [← integral_const_mul, ← integral_sub I.integral_prod_left i2]
    exact norm_integral_le_integral_norm _
  -- the difference to the limit law
  have s2 : ∀ (m : ℕ) (v : F) (ε : ℝ), (∀ᶠ i in atTop, ‖φ i ((J.adjoint)^[m] v) - charFun ν ((J.adjoint)^[m] v)‖ ≤ ε) →
      ∀ ε' > 0, ∀ᶠ i in atTop, ‖φ i v - charFun ν v‖ ≤ ε + ε' := by
    intro m
    induction m with
    | zero => intro v ε h ε' hε'; exact h.mono fun i hi => by simp only [Function.iterate_zero, id] at hi; linarith
    | succ m ih =>
      intro v ε h ε' hε'
      have h1 := ih (J.adjoint v) ε (by simpa only [← Function.iterate_succ_apply] using h) (ε' / 2) (by positivity)
      filter_upwards [h1, (tendsto_order.mp (s1 v)).2 (ε' / 2) (by positivity)] with i hi hi'
      have e : φ i v - charFun ν v = (φ i v - charFun κ v * φ i (J.adjoint v)) +
          charFun κ v * (φ i (J.adjoint v) - charFun ν (J.adjoint v)) := by rw [G_stat J st v]; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have := mul_le_of_le_one_left (norm_nonneg (φ i (J.adjoint v) - charFun ν (J.adjoint v))) (cf_norm (κ := κ) v)
      linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_order.mpr ⟨fun b hb => .of_forall fun i => hb.trans_le (norm_nonneg _), fun b hb => ?_⟩
  obtain ⟨M, M0, hM⟩ := tight (ENNReal.ofReal (b / 16)) (ENNReal.ofReal_pos.mpr (by positivity))
  have c1 : Tendsto (fun v : F => charFun ν v) (𝓝 0) (𝓝 1) := by
    have := (continuous_charFun (μ := ν)).tendsto 0
    simpa using this
  have c2 := (Metric.tendsto_atTop.mp (c1.comp (stable u))) (b / 8) (by positivity)
  obtain ⟨m1, h1⟩ := c2
  obtain ⟨m2, h2⟩ := (Metric.tendsto_atTop.mp (stable u)) (b / (8 * M)) (by positivity)
  obtain ⟨m, hm⟩ : ∃ m, m = max m1 m2 := ⟨_, rfl⟩
  have g1 := h1 m (by rw [hm]; exact le_max_left _ _)
  have g2 := h2 m (by rw [hm]; exact le_max_right _ _)
  rw [dist_zero_right] at g2
  simp only [Function.comp_apply] at g1
  obtain ⟨v, hv⟩ : ∃ v, v = (J.adjoint)^[m] u := ⟨_, rfl⟩
  rw [← hv] at g1 g2
  have near : ∀ᶠ i in atTop, ‖φ i v - charFun ν v‖ ≤ b / 2 := by
    filter_upwards [hM] with i hi
    have mA : MeasurableSet {s | M ≤ ‖a i s‖} := measurableSet_le measurable_const (ma i).norm
    have ptw : ∀ s, ‖ch v (a i s) - 1‖ ≤ b / 8 + {s | M ≤ ‖a i s‖}.indicator (fun _ => (2 : ℝ)) s := fun s => by
      by_cases hs : M ≤ ‖a i s‖
      · rw [Set.indicator_of_mem (by exact hs)]
        have := (norm_sub_le (ch v (a i s)) 1)
        rw [ch_norm, norm_one] at this
        linarith
      · rw [Set.indicator_of_notMem (by exact hs), add_zero]
        rw [not_le] at hs
        refine (ch_one _ _).trans ((mul_le_mul g2.le hs.le (norm_nonneg _) (by positivity)).trans (le_of_eq ?_))
        field_simp
    have I1 : Integrable (fun s => b / 8 + {s | M ≤ ‖a i s‖}.indicator (fun _ => (2 : ℝ)) s) (μ i) :=
      (integrable_const _).add ((integrable_const _).indicator mA)
    have e : φ i v - 1 = ∫ s, (ch v (a i s) - 1) ∂μ i := by
      rw [integral_sub (bdd_int (ch_meas v (ma i)) (C := 1) fun s => (ch_norm _ _).le) (integrable_const _), hφ]; simp
    have b1 : ‖φ i v - 1‖ ≤ b / 4 := by
      rw [e]
      refine (norm_integral_le_of_norm_le I1 (.of_forall ptw)).trans ?_
      rw [integral_add (integrable_const _) ((integrable_const _).indicator mA), integral_indicator_const _ mA]
      have : (μ i).real {s | M ≤ ‖a i s‖} ≤ b / 16 := ENNReal.toReal_le_of_le_ofReal (by positivity) hi
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      linarith
    have b2 : ‖charFun ν v - 1‖ ≤ b / 8 := by rw [← dist_eq_norm]; exact g1.le
    calc ‖φ i v - charFun ν v‖ = ‖(φ i v - 1) - (charFun ν v - 1)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have fin := s2 m u (b / 2) (by rw [← hv]; exact near) (b / 4) (by positivity)
  filter_upwards [fin] with i hi
  rw [hφ] at hi
  exact hi.trans_lt (by linarith)

theorem ch_diff_int {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {f g : X → F} (mf : Measurable f)
    (mg : Measurable g) (u : F) : Integrable (fun x => ‖ch u (f x) - ch u (g x)‖) P :=
  Integrable.of_bound ((ch_meas u mf).sub (ch_meas u mg)).norm.aestronglyMeasurable 2 (.of_forall fun p => by
    rw [norm_norm]; exact ch_two _ _ _)

/-- Variables whose difference vanishes in probability have asymptotically equal characteristic functions. -/
theorem ch_small {Ξ : ℕ → Type*} [∀ i, MeasurableSpace (Ξ i)] {P : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (P i)]
    {X Y : ∀ i, Ξ i → F} (mX : ∀ i, Measurable (X i)) (mY : ∀ i, Measurable (Y i)) (sm : Small atTop P fun i ω => X i ω - Y i ω)
    (u : F) : Tendsto (fun i => ∫ ω, ‖ch u (X i ω) - ch u (Y i ω)‖ ∂P i) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => .of_forall fun i => hb.trans_le (integral_nonneg fun p => norm_nonneg _), fun b hb => ?_⟩
  have ε0 : 0 < b / (4 * (‖u‖ + 1)) := by positivity
  have ev := (tendsto_order.mp (sm _ ε0)).2 (ENNReal.ofReal (b / 8)) (ENNReal.ofReal_pos.mpr (by positivity))
  filter_upwards [ev] with i hi
  have mA : MeasurableSet {ω | b / (4 * (‖u‖ + 1)) ≤ ‖X i ω - Y i ω‖} :=
      measurableSet_le measurable_const ((mX i).sub (mY i)).norm
  have ptw : ∀ ω, ‖ch u (X i ω) - ch u (Y i ω)‖ ≤ b / 4 +
      {ω | b / (4 * (‖u‖ + 1)) ≤ ‖X i ω - Y i ω‖}.indicator (fun _ => (2 : ℝ)) ω := fun ω => by
    by_cases hp : b / (4 * (‖u‖ + 1)) ≤ ‖X i ω - Y i ω‖
    · rw [Set.indicator_of_mem (by exact hp)]
      linarith [ch_two u (X i ω) (Y i ω)]
    · rw [Set.indicator_of_notMem (by exact hp), add_zero]
      rw [not_le] at hp
      refine (ch_sub _ _ _).trans ?_
      have h1 : ‖u‖ * ‖X i ω - Y i ω‖ ≤ (‖u‖ + 1) * (b / (4 * (‖u‖ + 1))) :=
        mul_le_mul (by linarith) hp.le (norm_nonneg _) (by positivity)
      refine h1.trans (le_of_eq ?_)
      field_simp
  have I2 : Integrable (fun ω => b / 4 + {ω | b / (4 * (‖u‖ + 1)) ≤ ‖X i ω - Y i ω‖}.indicator (fun _ => (2 : ℝ)) ω) (P i) :=
    (integrable_const _).add ((integrable_const _).indicator mA)
  refine (integral_mono (ch_diff_int (mX i) (mY i) u) I2 ptw).trans_lt ?_
  rw [integral_add (integrable_const _) ((integrable_const _).indicator mA), integral_indicator_const _ mA]
  have : (P i).real {ω | b / (4 * (‖u‖ + 1)) ≤ ‖X i ω - Y i ω‖} ≤ b / 8 := ENNReal.toReal_le_of_le_ofReal (by positivity) hi.le
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith

/-- The characteristic functions of variables that differ by a vanishing term have the same limit. -/
theorem ch_lim {Ξ : ℕ → Type*} [∀ i, MeasurableSpace (Ξ i)] {P : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (P i)]
    {X Y : ∀ i, Ξ i → F} (mX : ∀ i, Measurable (X i)) (mY : ∀ i, Measurable (Y i)) (sm : Small atTop P fun i ω => X i ω - Y i ω)
    (u : F) {c : ℂ} (h : Tendsto (fun i => ∫ ω, ch u (Y i ω) ∂P i) atTop (𝓝 c)) :
    Tendsto (fun i => ∫ ω, ch u (X i ω) ∂P i) atTop (𝓝 c) := by
  refine h.congr_dist (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ch_small mX mY sm u) (fun i => dist_nonneg)
    fun i => ?_)
  rw [dist_comm, dist_eq_norm, ← integral_sub (bdd_int (ch_meas u (mX i)) (C := 1) fun s => (ch_norm _ _).le)
    (bdd_int (ch_meas u (mY i)) (C := 1) fun s => (ch_norm _ _).le)]
  exact norm_integral_le_integral_norm _

/-- A sufficient condition for `One`: the observable follows `J a + θ` in probability, where the law of `θ` given the state does
not depend on the state and converges to `κ`. -/
theorem one_of_small (hΦ : ∀ i, Measurable (Φ i)) (ma : ∀ i, Measurable (a i)) {θ : ∀ i, S i × Ω i → F}
    (mθ : ∀ i, Measurable (θ i))
    (sm : Small atTop (fun i => (μ i).prod (N i)) fun i p => a i (Φ i p) - (J (a i p.1) + θ i p)) {χ : ℕ → F → ℂ}
    (law : ∀ i s u, ∫ w, ch u (θ i (s, w)) ∂N i = χ i u) (lim : ∀ u, Tendsto (fun i => χ i u) atTop (𝓝 (charFun κ u))) :
    One Φ N μ a J κ := by
  intro u
  have mX : ∀ i, Measurable fun p : S i × Ω i => a i (Φ i p) := fun i => (ma i).comp (hΦ i)
  have mY : ∀ i, Measurable fun p : S i × Ω i => J (a i p.1) + θ i p := fun i =>
    (J.continuous.measurable.comp ((ma i).comp measurable_fst)).add (mθ i)
  have I1 : ∀ i, Integrable (fun p : S i × Ω i => ‖ch u (a i (Φ i p)) - ch u (J (a i p.1) + θ i p)‖) ((μ i).prod (N i)) :=
      fun i =>
    ch_diff_int (mX i) (mY i) u
  have d1 : Tendsto (fun i => ∫ p, ‖ch u (a i (Φ i p)) - ch u (J (a i p.1) + θ i p)‖ ∂(μ i).prod (N i)) atTop (𝓝 0) :=
    ch_small (P := fun i => (μ i).prod (N i)) mX mY sm u
  have d2 : Tendsto (fun i => ‖χ i u - charFun κ u‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp (lim u)
  have d := d1.add d2
  rw [add_zero] at d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds d (fun i => integral_nonneg fun s => norm_nonneg _)
      fun i => ?_
  have ptw : ∀ s, er (Φ i) (N i) (a i) J (charFun κ) u s ≤
      ∫ w, ‖ch u (a i (Φ i (s, w))) - ch u (J (a i s) + θ i (s, w))‖ ∂N i + ‖χ i u - charFun κ u‖ := fun s => by
    have ms : Measurable fun w : Ω i => (s, w) := measurable_prodMk_left
    have i1 : Integrable (fun w => ch u (a i (Φ i (s, w)))) (N i) :=
      bdd_int (ch_meas u ((ma i).comp ((hΦ i).comp ms))) (C := 1) fun w => (ch_norm _ _).le
    have i2 : Integrable (fun w => ch u (J (a i s) + θ i (s, w))) (N i) :=
      bdd_int (ch_meas u (measurable_const.add ((mθ i).comp ms))) (C := 1) fun w => (ch_norm _ _).le
    have e : ∫ w, ch u (a i (Φ i (s, w))) ∂N i - charFun κ u * ch u (J (a i s)) =
        ∫ w, (ch u (a i (Φ i (s, w))) - ch u (J (a i s) + θ i (s, w))) ∂N i + (χ i u - charFun κ u) * ch u (J (a i s)) := by
      rw [integral_sub i1 i2]
      simp only [ch_add, integral_const_mul]
      rw [law]; ring
    rw [er, e]
    refine (norm_add_le _ _).trans (add_le_add (norm_integral_le_integral_norm _) ?_)
    rw [norm_mul, ch_norm, mul_one]
  refine (integral_mono (er_int (hΦ i) (ma i) J u) ((I1 i).integral_prod_left.add (integrable_const _)) ptw).trans (le_of_eq ?_)
  have h1 := integral_add (I1 i).integral_prod_left (integrable_const (μ := μ i) ‖χ i u - charFun κ u‖)
  have h2 := integral_prod _ (I1 i)
  refine h1.trans ?_
  rw [← h2]
  simp

end family

end RTS.RadiusProcess
