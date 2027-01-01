import RTS.Adjusted.NoisyTests.NoisyTestChain
import RTS.Adjusted.NoisyTests.PenaltyConstant
import RTS.Basics.Metropolis.ProposalLogRatio

/-!
# Noisy accept tests for every proposal kernel and every target
(paper: `prop:f-batch-tests`, part (ii))

`T` is a swap-invariant set of proposed pairs on which the log ratio `Λ` exists (`LogRatio.exists_logRatio`
supplies both for every `μ` and `q`). Proposals outside `T` are rejected. The target needs no moments and the
batch size `B` need not be symmetric.

No balanced rule accepts more often than the penalty test (`AnyRule.acc_le_accN`), so `total_le` and `cost` treat both at once. They
hold for every acceptance probability `A` below `pen`, the one of the penalty test. `any_rule` allows a rule that depends on the move.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.AnyProposal

open TestChain

variable {X : Type*} [MeasurableSpace X] {T : Set (X × X)} {Λ : X × X → ℝ}

/-! ### Squared jumps -/

variable {D : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin D)

/-- Expected squared jump of coordinate `i` per iteration, which may be infinite. -/
noncomputable def ejump (P : Kernel Eu Eu) (μ : Measure Eu) (i : Fin D) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((z.2 i - z.1 i) ^ 2) ∂(μ ⊗ₘ P)

theorem sum_ejump {q : Kernel Eu Eu} [IsMarkovKernel q] {A : Eu × Eu → ℝ≥0∞} {hA : Measurable A} {μ : Measure Eu}
    [IsProbabilityMeasure μ] (A1 : ∀ z, A z ≤ 1) :
    ∑ i, ejump (mh q A hA) μ i = ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) * A z ∂(μ ⊗ₘ q) := by
  unfold ejump
  rw [← lintegral_finsetSum _ fun i _ => by fun_prop]
  simp only [← ofReal_norm_sq]
  rw [lintegral_step A1 (g := fun z : Eu × Eu => ENNReal.ofReal (‖z.2 - z.1‖ ^ 2)) (by fun_prop)]
  refine lintegral_congr fun z => ?_
  simp [mul_comm]

theorem toReal_ejump (P : Kernel Eu Eu) (μ : Measure Eu) (i : Fin D) : (ejump P μ i).toReal = jump P μ i := by
  rw [ejump, jump, integral_eq_lintegral_of_nonneg_ae (.of_forall fun z => sq_nonneg _) (by fun_prop)]

theorem ofReal_jump {P : Kernel Eu Eu} [IsMarkovKernel P] {μ : Measure Eu} [IsProbabilityMeasure μ] (hi : P.Invariant μ) {i : Fin D}
    (hx : MemLp (fun x : Eu => x i) 2 μ) : ENNReal.ofReal (jump P μ i) = ejump P μ i :=
  ofReal_integral_eq_lintegral_ofReal ((hx.comp_measurePreserving (ReversibleChain.mp_snd hi)).sub
    (hx.comp_measurePreserving ReversibleChain.mp_fst)).integrable_sq (.of_forall fun z => sq_nonneg _)

theorem memLp_of_var {μ : Measure Eu} [IsProbabilityMeasure μ] {i : Fin D} (hv : Var[fun x : Eu => x i; μ] ≠ 0) :
    MemLp (fun x : Eu => x i) 2 μ := by
  by_contra h
  exact hv (variance_of_not_memLp (by fun_prop) h)

/-- The cost of an effective sample of a coordinate with variance one whose squared jump is at most `κ EB / S`. -/
theorem cost_one {P : Kernel Eu Eu} [IsMarkovKernel P] {μ : Measure Eu} [IsProbabilityMeasure μ] (hr : P.IsReversible μ)
    {S κ EB : ℝ} (S0 : 0 < S) (κ0 : 0 < κ) (B0 : 0 ≤ EB) {i : Fin D} (b1 : ejump P μ i ≤ ENNReal.ofReal (κ * EB / S))
    (hv : Var[fun x : Eu => x i; μ] = 1) {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu} (C : ReversibleChain.Chain Q ℱ P μ x) {avar : ℝ}
    (hl : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)) :
    0 < (ejump P μ i).toReal ∧ (4 - (ejump P μ i).toReal) * S / κ ≤ avar * EB ∧
      4 / κ * S - EB ≤ (4 - (ejump P μ i).toReal) * S / κ := by
  have hx : MemLp (fun x : Eu => x i) 2 μ := memLp_of_var (by rw [hv]; exact one_ne_zero)
  have b2 := ENNReal.toReal_le_of_le_ofReal (by positivity) b1
  rw [toReal_ejump] at b2 ⊢
  obtain ⟨Jp, h1⟩ := ReversibleChain.ess C hr.invariant hr hx (by rw [hv]; exact one_pos) (J := jump P μ i) rfl hl
  rw [hv, one_mul, mul_one] at h1
  obtain ⟨c1, c2⟩ := Penalty.cost_ge Jp (by simpa [hv, jump] using sq_jump_le hr.invariant hx) κ0 S0 b2
  exact ⟨Jp, c1.trans (mul_le_mul_of_nonneg_right h1 B0), c2⟩

/-- A jump `J` that is at most the share `1/d` of a total `X` with `σ₁² X ≤ κ E B`. -/
theorem least_le {J X : ℝ≥0∞} {d σ2 κ EB : ℝ} (d0 : 0 < d) (σ0 : 0 < σ2) (κ0 : 0 ≤ κ) (s : ENNReal.ofReal d * J ≤ X)
    (t : ENNReal.ofReal σ2 * X ≤ ENNReal.ofReal κ * ENNReal.ofReal EB) : J ≤ ENNReal.ofReal (κ * EB / (d * σ2)) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
    (.inl ENNReal.ofReal_ne_top), ENNReal.ofReal_mul d0.le, ENNReal.ofReal_mul κ0]
  calc _ = ENNReal.ofReal σ2 * (ENNReal.ofReal d * J) := by ring
    _ ≤ _ := (mul_le_mul' le_rfl s).trans t

/-- The cost step for the coordinate that moves least. -/
theorem cost {q : Kernel Eu Eu} [IsMarkovKernel q] {A : Eu × Eu → ℝ≥0∞} {hA : Measurable A} {μ : Measure Eu}
    [IsProbabilityMeasure μ] (A1 : ∀ z, A z ≤ 1) (hr : (mh q A hA).IsReversible μ)
    {σ2 κ EB : ℝ} (σ0 : 0 < σ2) (κ0 : 0 < κ) (B0 : 0 ≤ EB)
    (hT : ENNReal.ofReal σ2 * ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) * A z ∂(μ ⊗ₘ q) ≤ ENNReal.ofReal κ * ENNReal.ofReal EB)
    {i : Fin D} (hmin : ∀ j, ejump (mh q A hA) μ i ≤ ejump (mh q A hA) μ j) :
    ejump (mh q A hA) μ i ≤ ENNReal.ofReal (κ * EB / (D * σ2)) ∧
    (Var[fun x : Eu => x i; μ] = 1 → ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu} (_ : ReversibleChain.Chain Q ℱ (mh q A hA) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      0 < (ejump (mh q A hA) μ i).toReal ∧
      (4 - (ejump (mh q A hA) μ i).toReal) * (D * σ2) / κ ≤ avar * EB ∧
        4 / κ * (D * σ2) - EB ≤ (4 - (ejump (mh q A hA) μ i).toReal) * (D * σ2) / κ) := by
  have := isMarkov_mh (q := q) (hA := hA) A1
  have D0 : 0 < (D : ℝ) := by exact_mod_cast i.pos
  have s := Finset.card_nsmul_le_sum Finset.univ (ejump (mh q A hA) μ) _ fun j _ => hmin j
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ejump A1, ← ENNReal.ofReal_natCast] at s
  have b1 := least_le D0 σ0 κ0.le s hT
  exact ⟨b1, fun hv Ω m0 Q _ ℱ x C avar hl => cost_one hr (by positivity) κ0 B0 b1 hv C hl⟩

/-! ### The penalty test -/

/-- Acceptance probability of the penalty test with noise level `s`, zero where the reverse proposal is impossible. -/
noncomputable def pen (T : Set (X × X)) (s : X × X → ℝ≥0) (Λ : X × X → ℝ) : X × X → ℝ≥0∞ :=
  T.indicator fun z => Penalty.accN (s z) (Λ z)

theorem measurable_pen (hT : MeasurableSet T) {s : X × X → ℝ≥0} (hs : Measurable s) (mΛ : Measurable Λ) : Measurable (pen T s Λ) :=
  (Penalty.measurable_accN.comp (hs.coe_nnreal_real.prodMk mΛ)).indicator hT

theorem pen_le_one (s : X × X → ℝ≥0) (z : X × X) : pen T s Λ z ≤ 1 :=
  Set.indicator_le' (fun z _ => accN_le_one _ _) (fun _ _ => zero_le_one) z

theorem pen_balance (hsw : ∀ z, z.swap ∈ T ↔ z ∈ T) (odd : ∀ z : X × X, Λ z.swap = -Λ z) {s : X × X → ℝ≥0}
    (hs : ∀ z, s z.swap = s z) (z : X × X) : pen T s Λ z.swap * ENNReal.ofReal (exp (-Λ z)) = pen T s Λ z := by
  by_cases hz : z ∈ T
  · rw [pen, Set.indicator_of_mem hz, Set.indicator_of_mem ((hsw z).mpr hz), hs, odd]; exact accN_balance _ _
  · rw [pen, Set.indicator_of_notMem hz, Set.indicator_of_notMem fun h => hz ((hsw z).mp h), zero_mul]

/-- **The total jump of a rule that accepts at most as often as the penalty test.** `r` is a squared length of the move, `B` the
batch size, and `κ` bounds `2 s² Φ(-s/2)`. -/
theorem total_le {q : Kernel X X} [IsMarkovKernel q] {μ : Measure X} [IsProbabilityMeasure μ] {T : Set (X × X)}
    (hT : MeasurableSet T) {Λ : X × X → ℝ} (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) {s : X × X → ℝ≥0}
    (hs : Measurable s) (hsw : ∀ z, s z.swap = s z) {A : X × X → ℝ≥0∞} (hA : ∀ z, A z ≤ pen T s Λ z) {r : X × X → ℝ}
    (mr : Measurable r) (hr : ∀ z, r z.swap = r z) {B : X × X → ℝ} (mB : Measurable B) (B0 : ∀ z, 0 ≤ B z)
    (iB : Integrable B (μ ⊗ₘ q)) {σ2 : ℝ} (σ0 : 0 < σ2) (hn : ∀ z, σ2 * r z ≤ (s z : ℝ) ^ 2 * B z) {κ : ℝ≥0∞}
    (hκ : ∀ t : ℝ≥0, (t : ℝ≥0∞) ^ 2 * Penalty.cap t ≤ κ) :
    ENNReal.ofReal σ2 * ∫⁻ z, ENNReal.ofReal (r z) * A z ∂(μ ⊗ₘ q) ≤ κ * ENNReal.ofReal (∫ z, B z ∂(μ ⊗ₘ q)) := by
  have t := Penalty.total_jump_le hΛ hs hsw (r2 := fun z => ENNReal.ofReal (r z)) (by fun_prop) (fun z => by rw [hr])
    (B := fun z => ENNReal.ofReal (B z)) (by fun_prop) (σ2 := ENNReal.ofReal σ2) (by simpa using σ0) ENNReal.ofReal_ne_top
    (fun z => by
      rw [← ENNReal.ofReal_mul σ0.le, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (s z).coe_nonneg,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hn z)) hκ
  rw [ofReal_integral_eq_lintegral_ofReal iB (.of_forall B0)]
  refine le_trans (mul_le_mul' le_rfl ?_) (t.trans (mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)))
  rw [← lintegral_off hT fun z hz => by
    rw [le_antisymm ((hA z).trans_eq (Set.indicator_of_notMem hz _)) zero_le, mul_zero]]
  exact setLIntegral_mono' hT fun z hz => mul_le_mul' le_rfl ((hA z).trans_eq (Set.indicator_of_mem hz _))

/-- **`prop:f-batch-tests`(ii) for the penalty test**, for every proposal kernel `q` and every target `μ` on `ℝ^D`. -/
theorem penalty {q : Kernel Eu Eu} [IsMarkovKernel q] {μ : Measure Eu} [IsProbabilityMeasure μ] {T : Set (Eu × Eu)}
    (hT : MeasurableSet T) (hTs : ∀ z, z.swap ∈ T ↔ z ∈ T) {Λ : Eu × Eu → ℝ}
    (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) {s : Eu × Eu → ℝ≥0} (hs : Measurable s)
    (hsw : ∀ z, s z.swap = s z) {B : Eu × Eu → ℝ} (mB : Measurable B) (B0 : ∀ z, 0 ≤ B z) (iB : Integrable B (μ ⊗ₘ q))
    {σ2 : ℝ} (σ0 : 0 < σ2) (hn : ∀ z, σ2 * ‖z.2 - z.1‖ ^ 2 ≤ (s z : ℝ) ^ 2 * B z) :
    ∃ w κ : ℝ, 0 < w ∧ 4 * Tuning.Phi (-w / 2) = w * Tuning.phi (w / 2) ∧ κ = 2 * w ^ 2 * Tuning.Phi (-w / 2) ∧ 0 < κ ∧
    (mh q _ (measurable_pen hT hs hΛ.measW)).IsReversible μ ∧
    ∀ i, (∀ j, ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i ≤ ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ j) →
    ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i ≤ ENNReal.ofReal (κ * (∫ z, B z ∂(μ ⊗ₘ q)) / (D * σ2)) ∧
    (Var[fun x : Eu => x i; μ] = 1 → ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu}
      (_ : ReversibleChain.Chain Q ℱ (mh q _ (measurable_pen hT hs hΛ.measW)) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      0 < (ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i).toReal ∧
      (4 - (ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i).toReal) * (D * σ2) / κ ≤ avar * (∫ z, B z ∂(μ ⊗ₘ q)) ∧
        4 / κ * (D * σ2) - (∫ z, B z ∂(μ ⊗ₘ q)) ≤
          (4 - (ejump (mh q _ (measurable_pen hT hs hΛ.measW)) μ i).toReal) * (D * σ2) / κ) := by
  obtain ⟨w, w0, hw, κ0, hκ⟩ := Penalty.kappa
  have hr := reversible_on (hA := measurable_pen hT hs hΛ.measW) hT hΛ (pen_le_one s)
    (fun z hz => Set.indicator_of_notMem hz _) (pen_balance hTs hΛ.odd hsw)
  refine ⟨w, _, w0, hw, rfl, κ0, hr, fun i hmin => ?_⟩
  refine cost (pen_le_one s) hr σ0 κ0 (integral_nonneg B0) ?_ hmin
  exact total_le hT hΛ hs hsw (fun _ => le_rfl) (by fun_prop) (fun z => by rw [Prod.fst_swap, Prod.snd_swap, norm_sub_rev]) mB B0 iB σ0
    hn hκ

/-! ### Any rule -/

theorem acc_eq (a : ℝ → ℝ) (v : ℝ≥0) (w : ℝ) (ha : Measurable a) : AnyRule.acc a v w = ∫ ξ, a (w + √v * ξ) ∂gaussianReal 0 1 := by
  have e : gaussianReal w v = (gaussianReal 0 1).map fun ξ => w + √v * ξ := by
    have c : (fun ξ : ℝ => w + √(v : ℝ) * ξ) = (fun y : ℝ => w + y) ∘ fun y : ℝ => √(v : ℝ) * y := rfl
    have m1 : Measurable fun y : ℝ => w + y := by fun_prop
    have m2 : Measurable fun y : ℝ => √(v : ℝ) * y := by fun_prop
    rw [c, ← Measure.map_map m1 m2, gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt v.coe_nonneg]
  rw [AnyRule.acc, e, integral_map (φ := fun ξ : ℝ => w + √(v : ℝ) * ξ) (by fun_prop) ha.aestronglyMeasurable]

theorem measurable_acc {Y : Type*} [MeasurableSpace Y] {a : Y → ℝ → ℝ} (ha : Measurable (Function.uncurry a)) {v : Y → ℝ≥0}
    (hv : Measurable v) {w : Y → ℝ} (hw : Measurable w) : Measurable fun z => AnyRule.acc (a z) (v z) (w z) := by
  have h1 : ∀ z, Measurable (a z) := fun z => ha.comp measurable_prodMk_left
  simp only [acc_eq _ _ _ (h1 _)]
  have h3 : Measurable fun p : Y × ℝ => (p.1, w p.1 + √(v p.1 : ℝ) * p.2) := by fun_prop
  have h2 : Measurable fun p : Y × ℝ => a p.1 (w p.1 + √(v p.1 : ℝ) * p.2) := ha.comp h3
  exact (h2.stronglyMeasurable.integral_prod_right' (ν := gaussianReal 0 1)).measurable

/-- Acceptance probability of the rule `a`, which may depend on the move. -/
noncomputable def rul (T : Set (X × X)) (a : X × X → ℝ → ℝ) (v : X × X → ℝ≥0) (Λ : X × X → ℝ) : X × X → ℝ≥0∞ :=
  T.indicator fun z => ENNReal.ofReal (AnyRule.acc (a z) (v z) (Λ z))

theorem measurable_rul (hT : MeasurableSet T) {a : X × X → ℝ → ℝ} (ha : Measurable (Function.uncurry a)) {v : X × X → ℝ≥0}
    (hv : Measurable v) (mΛ : Measurable Λ) : Measurable (rul T a v Λ) :=
  (measurable_acc ha hv mΛ).ennreal_ofReal.indicator hT

omit [MeasurableSpace X] in
/-- A move that does not change the state has the log ratio zero. -/
theorem ratio_zero (odd : ∀ z : X × X, Λ z.swap = -Λ z) {z : X × X} (h : z.2 = z.1) : Λ z = 0 := by
  have := odd z
  rw [show z.swap = z from Prod.ext h h.symm] at this
  linarith

omit [MeasurableSpace X] in
/-- **A balanced rule accepts at most as often as the penalty test, and it satisfies detailed balance.** The balance at every log
ratio is needed for the moves with noise and for those that change the state. -/
theorem rul_spec (hTs : ∀ z, z.swap ∈ T ↔ z ∈ T) (odd : ∀ z : X × X, Λ z.swap = -Λ z) {v : X × X → ℝ≥0} (hvw : ∀ z, v z.swap = v z)
    {a : X × X → ℝ → ℝ} (ha : ∀ z, Measurable (a z)) (a0 : ∀ z y, 0 ≤ a z y) (a1 : ∀ z y, a z y ≤ 1)
    (hdb : ∀ z ∈ T, (v z ≠ 0 ∨ z.2 ≠ z.1) → ∀ w, AnyRule.acc (a z) (v z) w = exp (-w) * AnyRule.acc (a z.swap) (v z) (-w)) :
    (∀ z, rul T a v Λ z ≤ pen T (fun z => NNReal.sqrt (v z)) Λ z) ∧
      ∀ z, rul T a v Λ z.swap * ENNReal.ofReal (exp (-Λ z)) = rul T a v Λ z := by
  have at_ : ∀ z ∈ T, AnyRule.acc (a z) (v z) (Λ z) = exp (-Λ z) * AnyRule.acc (a z.swap) (v z) (-Λ z) := fun z hz => by
    by_cases h : z.2 = z.1
    · have e : z.swap = z := Prod.ext h h.symm
      rw [ratio_zero odd h, e]; simp
    · exact hdb z hz (.inr h) _
  refine ⟨fun z => ?_, fun z => ?_⟩
  · refine Set.indicator_le_indicator' fun hz => ?_
    exact AnyRule.acc_le_accN (ha z) (a0 z) (a1 z) (ha z.swap) (a0 _) (a1 _) (fun h => hdb z hz (.inl h)) (at_ z hz)
  · by_cases hz : z ∈ T
    · rw [rul, Set.indicator_of_mem hz, Set.indicator_of_mem ((hTs z).mpr hz), hvw, odd,
        ← ENNReal.ofReal_mul (AnyRule.acc_nonneg (a0 _) _ _), at_ z hz, mul_comm]
    · rw [rul, Set.indicator_of_notMem hz, Set.indicator_of_notMem fun h => hz ((hTs z).mp h), zero_mul]

/-- If the noise bounds the length of the move, a move without noise is no move. -/
theorem no_move {σ2 : ℝ} (σ0 : 0 < σ2) {z : Eu × Eu} {v b : ℝ} (hn : σ2 * ‖z.2 - z.1‖ ^ 2 ≤ v * b) (h : v ≠ 0 ∨ z.2 ≠ z.1) : v ≠ 0 := by
  rintro rfl
  have h1 : 0 < ‖z.2 - z.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (h.resolve_left fun h => h rfl))
  have := mul_pos σ0 (pow_pos h1 2)
  linarith

/-- **`prop:f-batch-tests`(ii) for every rule**, for every proposal kernel `q` and every target `μ` on `ℝ^D`. The rule `a z` may
depend on the move `z = (x, x')`, and `a z.swap` is the rule for the reversed move. Let `i` be the coordinate that moves least. Its
mean squared jump is at most `(4/3.01) E B / (D σ₁²)`, and if it has variance one, then `E B + avar · E B ≥ 3.01 D σ₁²`. -/
theorem any_rule {q : Kernel Eu Eu} [IsMarkovKernel q] {μ : Measure Eu} [IsProbabilityMeasure μ] {T : Set (Eu × Eu)}
    (hT : MeasurableSet T) (hTs : ∀ z, z.swap ∈ T ↔ z ∈ T) {Λ : Eu × Eu → ℝ}
    (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) {v : Eu × Eu → ℝ≥0} (hv : Measurable v)
    (hvw : ∀ z, v z.swap = v z) {B : Eu × Eu → ℝ} (mB : Measurable B) (B0 : ∀ z, 0 ≤ B z) (iB : Integrable B (μ ⊗ₘ q))
    {σ2 : ℝ} (σ0 : 0 < σ2) (hn : ∀ z, σ2 * ‖z.2 - z.1‖ ^ 2 ≤ (v z : ℝ) * B z)
    {a : Eu × Eu → ℝ → ℝ} (ha : Measurable (Function.uncurry a)) (a0 : ∀ z y, 0 ≤ a z y) (a1 : ∀ z y, a z y ≤ 1)
    (hdb : ∀ z ∈ T, v z ≠ 0 → ∀ w, AnyRule.acc (a z) (v z) w = exp (-w) * AnyRule.acc (a z.swap) (v z) (-w)) {i : Fin D}
    (hmin : ∀ j, ejump (mh q _ (measurable_rul hT ha hv hΛ.measW)) μ i ≤ ejump (mh q _ (measurable_rul hT ha hv hΛ.measW)) μ j) :
    (mh q _ (measurable_rul hT ha hv hΛ.measW)).IsReversible μ ∧
    ejump (mh q _ (measurable_rul hT ha hv hΛ.measW)) μ i ≤ ENNReal.ofReal (4 / 3.01 * (∫ z, B z ∂(μ ⊗ₘ q)) / (D * σ2)) ∧
    (Var[fun x : Eu => x i; μ] = 1 → ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu}
      (_ : ReversibleChain.Chain Q ℱ (mh q _ (measurable_rul hT ha hv hΛ.measW)) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      3.01 * (D * σ2) - (∫ z, B z ∂(μ ⊗ₘ q)) ≤ avar * (∫ z, B z ∂(μ ⊗ₘ q))) := by
  obtain ⟨le, bal⟩ := rul_spec hTs hΛ.odd hvw (fun z => ha.comp measurable_prodMk_left) a0 a1 fun z hz h =>
    hdb z hz (by exact_mod_cast no_move σ0 (hn z) (h.imp_left fun h => by exact_mod_cast h))
  have r1 : ∀ z, rul T a v Λ z ≤ 1 := fun z => (le z).trans (pen_le_one _ z)
  have hr := reversible_on (hA := measurable_rul hT ha hv hΛ.measW) hT hΛ r1 (fun z hz => Set.indicator_of_notMem hz _) bal
  obtain ⟨c0, c⟩ := cost (hA := measurable_rul hT ha hv hΛ.measW) r1 hr σ0 (by norm_num : (0 : ℝ) < 4 / 3.01) (integral_nonneg B0)
    (total_le hT hΛ (by fun_prop) (fun z => by rw [hvw]) le (by fun_prop)
      (fun z => by rw [Prod.fst_swap, Prod.snd_swap, norm_sub_rev]) mB B0 iB σ0
      (fun z => by rw [Real.coe_sqrt, sq_sqrt (v z).coe_nonneg]; exact hn z) PenaltyConst.cap_max) hmin
  refine ⟨hr, c0, fun hv1 Ω m0 Q _ ℱ x C avar hl => ?_⟩
  obtain ⟨-, c1, c2⟩ := c hv1 C hl
  rw [show (4 : ℝ) / (4 / 3.01) = 3.01 by norm_num] at c2
  exact c2.trans c1

end RTS.AnyProposal
