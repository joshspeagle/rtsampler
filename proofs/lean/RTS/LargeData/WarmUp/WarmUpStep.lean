import RTS.Directional.StepRule.StepRuleInterval
import RTS.Directional.StepRule.TwoHalvesDamping
import RTS.LargeData.WarmUp.WarmUpTails

/-!
# The step that the warm-up picks (paper: `thm:warm-up`, `alg:directional`)

The warm-up draws `R` batches, each a pair `c` of two halves. At `h = 1` let `s c` be the largest eigenvalue of the mean of
the two half estimates and `l a` the one of the half `a`. At the step `h` let `ex2 l h c` be the mean excess of the two halves
over the cut `3/2`. Let `ρ` be the curvature found by power iteration. `Meas` is the rule with averages over the `R` batches,
and `pick` is the largest step that satisfies it. `Relax` is the rule with the true means and with both thresholds divided by
`1 - t`, and `exists_relax` gives its largest step. `Spread p f κ` says that the second moment of `f` is at most `κ` times the
square of its mean. `overshoot` bounds the probability that the picked step is larger than the relaxed one. `undershoot`
bounds the probability that it is much smaller than the largest step of `thm:step-rule`.
-/

open MeasureTheory ProbabilityTheory Real Finset Filter Topology

namespace RTS.WarmRule

open AlgoRuleStep CutSharp

section steps

variable {A B : Type*} [Fintype A] [Fintype B] {r s : A → ℝ} {p l : B → ℝ} {γ : ℝ}

theorem closed (r s : A → ℝ) (p l : B → ℝ) (γ : ℝ) : IsClosed {h : ℝ | Ok r s p l γ h} := by
  have a : IsClosed {h : ℝ | ∑ a, r a * (h ^ 2 * s a) ≤ 0.4} := isClosed_le (by fun_prop) continuous_const
  have b : IsClosed {h : ℝ | ∑ b, p b * max (h ^ 2 * l b - 3 / 2) 0 ≤ 0.41 * tanh (γ * h / 2)} :=
    isClosed_le (by fun_prop) (continuous_const.mul (continuous_tanh.comp (by fun_prop)))
  exact a.inter b

/-- The largest step below the cap `c` that satisfies the two conditions. -/
theorem capped (r0 : ∀ a, 0 ≤ r a) (s0 : ∀ a, 0 ≤ s a) (p0 : ∀ b, 0 ≤ p b) (l0 : ∀ b, 0 ≤ l b) (hγ : 0 < γ) {c : ℝ}
    (c0 : 0 < c) : 0 < sSup {h | 0 < h ∧ h ≤ c ∧ Ok r s p l γ h} ∧
      ∀ h, 0 < h → ((h ≤ c ∧ Ok r s p l γ h) ↔ h ≤ sSup {h | 0 < h ∧ h ≤ c ∧ Ok r s p l γ h}) := by
  obtain ⟨h₀, h00, hs⟩ := small hγ r s p l
  let S : Set ℝ := {h | 0 < h ∧ h ≤ c ∧ Ok r s p l γ h}
  have m0 : 0 < min h₀ c := lt_min h00 c0
  have mS : min h₀ c ∈ S := ⟨m0, min_le_right _ _, hs _ m0 (min_le_left _ _)⟩
  have bdd : BddAbove S := ⟨c, fun h hh => hh.2.1⟩
  have spos : 0 < sSup S := m0.trans_le (le_csSup bdd mS)
  have sub : S ⊆ Set.Iic c ∩ {h : ℝ | Ok r s p l γ h} := fun h hh => hh.2
  have sup : sSup S ∈ Set.Iic c ∩ {h : ℝ | Ok r s p l γ h} :=
    (isClosed_Iic.inter (closed r s p l γ)).closure_subset_iff.mpr sub (csSup_mem_closure ⟨_, mS⟩ bdd)
  exact ⟨spos, fun h h0 => ⟨fun ok => le_csSup bdd ⟨h0, ok⟩,
    fun le => ⟨le.trans sup.1, mono r0 s0 p0 l0 hγ h0 le sup.2⟩⟩⟩

/-- At the largest step one of the two conditions is an equality. -/
theorem touch {hm : ℝ} (h0 : 0 < hm) (max : ∀ h, 0 < h → (Ok r s p l γ h ↔ h ≤ hm)) :
    ∑ a, r a * (hm ^ 2 * s a) = 0.4 ∨ ∑ b, p b * Max.max (hm ^ 2 * l b - 3 / 2) 0 = 0.41 * tanh (γ * hm / 2) := by
  have ok := (max hm h0).mpr le_rfl
  by_contra k
  rw [not_or] at k
  have k1 := lt_of_le_of_ne ok.1 k.1
  have k2 := lt_of_le_of_ne ok.2 k.2
  have c1 : Continuous fun h : ℝ => ∑ a, r a * (h ^ 2 * s a) := by fun_prop
  have c2 : Continuous fun h : ℝ => ∑ b, p b * Max.max (h ^ 2 * l b - 3 / 2) 0 := by fun_prop
  have c3 : Continuous fun h : ℝ => 0.41 * tanh (γ * h / 2) :=
    continuous_const.mul (continuous_tanh.comp (by fun_prop))
  have e1 := c1.continuousAt.eventually_lt continuousAt_const k1
  have e2 := c2.continuousAt.eventually_lt c3.continuousAt k2
  have e : ∀ᶠ h in 𝓝[>] hm, Ok r s p l γ h := nhdsWithin_le_nhds ((e1.and e2).mono fun h hh => ⟨hh.1.le, hh.2.le⟩)
  obtain ⟨h, h1, h2⟩ := (e.and self_mem_nhdsWithin).exists
  have h2 : hm < h := h2
  exact absurd ((max h (h0.trans h2)).mp h1) (not_le.mpr h2)

end steps

/-! ### The spread of one batch -/

section spread

variable {B : Type*} [Fintype B] {p f : B → ℝ} {κ : ℝ}

/-- The second moment of `f` is at most `κ` times the square of its mean. -/
def Spread (p f : B → ℝ) (κ : ℝ) : Prop := ∑ c, p c * f c ^ 2 ≤ κ * (∑ c, p c * f c) ^ 2

/-- Every variable on a finite set with a positive mean has such a `κ`. -/
theorem spread_exists (pos : 0 < ∑ c, p c * f c) : ∃ κ, 1 < κ ∧ Spread p f κ := by
  refine ⟨max 2 ((∑ c, p c * f c ^ 2) / (∑ c, p c * f c) ^ 2), lt_max_of_lt_left (by norm_num), ?_⟩
  unfold Spread
  rw [← div_le_iff₀ (by positivity)]
  exact le_max_right _ _

/-- A variable in `[0, M]` with a mean of at least `M / κ`. -/
theorem spread_bdd (p0 : ∀ c, 0 ≤ p c) (f0 : ∀ c, 0 ≤ f c) {M : ℝ} (hM : ∀ c, f c ≤ M) (hκ : M ≤ κ * ∑ c, p c * f c) :
    Spread p f κ := by
  have e0 : 0 ≤ ∑ c, p c * f c := sum_nonneg fun c _ => mul_nonneg (p0 c) (f0 c)
  calc ∑ c, p c * f c ^ 2 ≤ ∑ c, M * (p c * f c) := sum_le_sum fun c _ => by
        nlinarith [mul_le_mul_of_nonneg_left (hM c) (mul_nonneg (p0 c) (f0 c))]
    _ = M * ∑ c, p c * f c := by rw [mul_sum]
    _ ≤ κ * (∑ c, p c * f c) * ∑ c, p c * f c := by gcongr
    _ = _ := by ring

/-- **The number `κ` is at least one over the probability that the variable is not zero.** -/
theorem spread_seen (p0 : ∀ c, 0 ≤ p c) (pos : 0 < ∑ c, p c * f c) (hκ : Spread p f κ) :
    1 ≤ κ * ∑ c, if f c = 0 then 0 else p c := by
  have cs : (∑ c, p c * f c) ^ 2 ≤ (∑ c, if f c = 0 then 0 else p c) * ∑ c, p c * f c ^ 2 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun c _ => ?_)
      (fun c _ => mul_nonneg (p0 _) (sq_nonneg _)) fun c _ => ?_
    · split_ifs
      · exact le_rfl
      · exact p0 c
    · split_ifs with h
      · simp [h]
      · exact le_of_eq (by ring)
  have q0 : 0 ≤ ∑ c, if f c = 0 then 0 else p c := sum_nonneg fun c _ => by
    split_ifs
    · exact le_rfl
    · exact p0 c
  have := cs.trans (mul_le_mul_of_nonneg_left hκ q0)
  have k : 0 < (∑ c, p c * f c) ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ k
  linarith

theorem spread_one (p0 : ∀ c, 0 ≤ p c) (p1 : ∑ c, p c = 1) (pos : 0 < ∑ c, p c * f c) (hκ : Spread p f κ) : 1 ≤ κ := by
  have cs : (∑ c, p c * f c) ^ 2 ≤ (∑ c, p c) * ∑ c, p c * f c ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun c _ => p0 _) (fun c _ => mul_nonneg (p0 _) (sq_nonneg _))
      fun c _ => le_of_eq (by ring)
  rw [p1, one_mul] at cs
  have := cs.trans hκ
  have k : 0 < (∑ c, p c * f c) ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ k
  linarith

end spread

/-! ### The measured rule -/

variable {Ω : Type*} {R : ℕ}

/-- The amount by which the eigenvalue `h² x` exceeds the cut `3/2`. -/
noncomputable def ex (h x : ℝ) : ℝ := max (h ^ 2 * x - 3 / 2) 0

theorem ex_nonneg (h x : ℝ) : 0 ≤ ex h x := le_max_right _ _

/-- The mean excess of the two halves of a batch. -/
noncomputable def ex2 (l : Ω → ℝ) (h : ℝ) (c : Ω × Ω) : ℝ := (ex h (l c.1) + ex h (l c.2)) / 2

theorem ex2_nonneg (l : Ω → ℝ) (h : ℝ) (c : Ω × Ω) : 0 ≤ ex2 l h c := by
  have := ex_nonneg h (l c.1)
  have := ex_nonneg h (l c.2)
  unfold ex2
  positivity

/-- The average over the `R` batches. -/
noncomputable def mn (f : Ω × Ω → ℝ) (b : Fin R → Ω × Ω) : ℝ := (∑ r, f (b r)) / R

/-- **The measured rule** for the batches `b` and the curvature estimate `ρ`. -/
def Meas (s : Ω × Ω → ℝ) (l : Ω → ℝ) (γ ρ : ℝ) (b : Fin R → Ω × Ω) (h : ℝ) : Prop :=
  h ≤ 0.4 / √ρ ∧ h ^ 2 * mn s b ≤ 0.4 ∧ mn (ex2 l h) b ≤ 0.41 * tanh (γ * h / 2)

/-- **The step that the warm-up picks**, the largest one that satisfies the measured rule. -/
noncomputable def pick (s : Ω × Ω → ℝ) (l : Ω → ℝ) (γ ρ : ℝ) (b : Fin R → Ω × Ω) : ℝ := sSup {h | 0 < h ∧ Meas s l γ ρ b h}

variable {s : Ω × Ω → ℝ} {l : Ω → ℝ} {γ ρ t : ℝ}

/-- The measured rule in the form of `AlgoRuleStep.Ok`. -/
theorem meas_ok (b : Fin R → Ω × Ω) (h : ℝ) : Meas s l γ ρ b h ↔ h ≤ 0.4 / √ρ ∧
    Ok (fun _ : Fin R => (R : ℝ)⁻¹) (fun r => s (b r)) (fun _ : Fin R × Bool => (2 * R : ℝ)⁻¹)
      (fun x => l (bif x.2 then (b x.1).1 else (b x.1).2)) γ h := by
  have e1 : h ^ 2 * mn s b = ∑ r, (R : ℝ)⁻¹ * (h ^ 2 * s (b r)) := by
    unfold mn
    rw [← mul_sum, ← mul_sum, div_eq_inv_mul, mul_left_comm]
  have e2 : mn (ex2 l h) b = ∑ x : Fin R × Bool, (2 * R : ℝ)⁻¹ *
      max (h ^ 2 * l (bif x.2 then (b x.1).1 else (b x.1).2) - 3 / 2) 0 := by
    unfold mn ex2 ex
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, cond_true, cond_false, ← mul_add, ← mul_sum, ← sum_div]
    rw [mul_inv]; ring
  unfold Meas Ok
  rw [e1, e2]

/-- The picked step exists and is the largest one. -/
theorem pick_spec (s0 : ∀ c, 0 ≤ s c) (l0 : ∀ a, 0 ≤ l a) (hγ : 0 < γ) (ρ0 : 0 < ρ) (b : Fin R → Ω × Ω) :
    0 < pick s l γ ρ b ∧ ∀ h, 0 < h → (Meas s l γ ρ b h ↔ h ≤ pick s l γ ρ b) := by
  have k := capped (r := fun _ : Fin R => (R : ℝ)⁻¹) (s := fun r => s (b r)) (p := fun _ : Fin R × Bool => (2 * R : ℝ)⁻¹)
    (l := fun x => l (bif x.2 then (b x.1).1 else (b x.1).2)) (γ := γ) (fun _ => by positivity) (fun r => s0 _)
    (fun _ => by positivity) (fun x => l0 _) hγ (c := 0.4 / √ρ) (by positivity)
  unfold pick
  simp only [meas_ok]
  exact k

variable [Fintype Ω] {μ : Ω → ℝ}

/-- **The step rule with the true means** and both thresholds divided by `1 - t`. -/
def Relax (μ : Ω → ℝ) (s : Ω × Ω → ℝ) (l : Ω → ℝ) (t γ h : ℝ) : Prop :=
  h ^ 2 * ∑ c, pp μ c * s c ≤ 0.4 / (1 - t) ∧ ∑ a, μ a * ex h (l a) ≤ 0.41 * tanh (γ * h / 2) / (1 - t)

theorem relax_ok (t1 : t < 1) (h : ℝ) :
    Relax μ s l t γ h ↔ Ok (fun c => (1 - t) * pp μ c) s (fun a => (1 - t) * μ a) l γ h := by
  have d : 0 < 1 - t := by linarith
  unfold Relax Ok ex
  have a : h ^ 2 * (∑ c, pp μ c * s c) * (1 - t) = ∑ c, (1 - t) * pp μ c * (h ^ 2 * s c) := by
    rw [mul_sum, sum_mul]; exact sum_congr rfl fun c _ => by ring
  have b : (∑ a, μ a * max (h ^ 2 * l a - 3 / 2) 0) * (1 - t) = ∑ a, (1 - t) * μ a * max (h ^ 2 * l a - 3 / 2) 0 := by
    rw [sum_mul]; exact sum_congr rfl fun a _ => by ring
  rw [le_div_iff₀ d, le_div_iff₀ d, a, b]

/-- **The largest relaxed step** exists, and one of the two means is equal to its threshold there. -/
theorem exists_relax (p0 : ∀ a, 0 ≤ μ a) (s0 : ∀ c, 0 ≤ s c) (l0 : ∀ a, 0 ≤ l a) (hγ : 0 < γ) (t1 : t < 1)
    (pos : 0 < ∑ c, pp μ c * s c) :
    ∃ ht, 0 < ht ∧ (∀ h, 0 < h → (Relax μ s l t γ h ↔ h ≤ ht)) ∧
      (ht ^ 2 * ∑ c, pp μ c * s c = 0.4 / (1 - t) ∨ ∑ a, μ a * ex ht (l a) = 0.41 * tanh (γ * ht / 2) / (1 - t)) := by
  have d : 0 < 1 - t := by linarith
  have q0 : ∀ c, 0 ≤ pp μ c := fun c => mul_nonneg (p0 _) (p0 _)
  obtain ⟨ht, h0, k⟩ := interval (r := fun c => (1 - t) * pp μ c) (μ := s) (p := fun a => (1 - t) * μ a) (lam := l)
    (fun c => mul_nonneg d.le (q0 c)) s0 (fun a => mul_nonneg d.le (p0 a)) l0 hγ
    (by simp only [mul_assoc, ← mul_sum]; positivity)
  refine ⟨ht, h0, fun h hh => (relax_ok t1 h).trans (k h hh), ?_⟩
  rcases touch h0 k with e | e
  · left
    rw [eq_div_iff d.ne', ← e, mul_sum, sum_mul]
    exact sum_congr rfl fun c _ => by ring
  · right
    rw [eq_div_iff d.ne', ← e, sum_mul]
    exact sum_congr rfl fun a _ => by unfold ex; ring

/-- The relaxed step is at most `1 / (1 - t)` times the largest step of the rule with the true means. -/
theorem relax_le (p0 : ∀ a, 0 ≤ μ a) (hγ : 0 < γ) (t0 : 0 ≤ t) (t1 : t < 1) {ht hs : ℝ} (h0 : 0 < ht)
    (rel : Relax μ s l t γ ht) (rule : ∀ h, 0 < h → (Relax μ s l 0 γ h ↔ h ≤ hs)) : ht ≤ hs / (1 - t) := by
  have d : 0 < 1 - t := by linarith
  have d1 : 1 - t ≤ 1 := by linarith
  rw [le_div_iff₀ d]
  refine (rule _ (by positivity)).mp ?_
  obtain ⟨a, b⟩ := rel
  rw [le_div_iff₀ d] at a b
  unfold Relax
  rw [sub_zero, div_one, div_one]
  constructor
  · calc (ht * (1 - t)) ^ 2 * ∑ c, pp μ c * s c = (1 - t) * (ht ^ 2 * (∑ c, pp μ c * s c) * (1 - t)) := by ring
      _ ≤ (1 - t) * 0.4 := by gcongr
      _ ≤ _ := by linarith
  · have q : ∀ a, ex (ht * (1 - t)) (l a) ≤ (1 - t) ^ 2 * ex ht (l a) := fun a => by
      unfold ex
      refine max_le ?_ (mul_nonneg (sq_nonneg _) (le_max_right _ _))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg (1 - t)))
      nlinarith [pow_le_one₀ d.le d1 (n := 2)]
    have u := AlgoRuleStep.tanh_scale d.le d1 (by positivity : 0 ≤ γ * ht / 2)
    calc ∑ a, μ a * ex (ht * (1 - t)) (l a) ≤ ∑ a, μ a * ((1 - t) ^ 2 * ex ht (l a)) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (q a) (p0 a)
      _ = (1 - t) * ((∑ a, μ a * ex ht (l a)) * (1 - t)) := by
          rw [sum_mul, mul_sum]; exact sum_congr rfl fun a _ => by ring
      _ ≤ (1 - t) * (0.41 * tanh (γ * ht / 2)) := by gcongr
      _ = 0.41 * ((1 - t) * tanh (γ * ht / 2)) := by ring
      _ ≤ 0.41 * tanh ((1 - t) * (γ * ht / 2)) := by gcongr
      _ = _ := by ring_nf

/-! ### Independent batches -/

variable {W : Type*} [MeasurableSpace W] {P : Measure W}

/-- `R` independent draws from a finite set with the probabilities `p`. -/
structure Draws {B : Type*} [MeasurableSpace B] (p : B → ℝ) (b : Fin R → W → B) (P : Measure W) : Prop where
  ind : iIndepFun b P
  meas : ∀ r, Measurable (b r)
  law : ∀ r c, P.real {ω | b r ω = c} = p c

section draws

variable {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] {p : B → ℝ} {b : Fin R → W → B}
  [IsProbabilityMeasure P]

theorem Draws.mean (D : Draws p b P) (f : B → ℝ) (r : Fin R) : ∫ ω, f (b r ω) ∂P = ∑ c, p c * f c := by
  haveI : IsProbabilityMeasure (P.map (b r)) := (Measure.isProbabilityMeasure_map_iff (D.meas r).aemeasurable).mpr inferInstance
  rw [← integral_map (D.meas r).aemeasurable (Measurable.of_discrete (f := f)).aestronglyMeasurable,
    integral_fintype .of_finite]
  refine sum_congr rfl fun c _ => ?_
  rw [map_measureReal_apply (D.meas r) (measurableSet_singleton c), smul_eq_mul, ← D.law r c]
  rfl

theorem Draws.memLp (D : Draws p b P) (f : B → ℝ) (r : Fin R) : MemLp (fun ω => f (b r ω)) 2 P := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ c, ‖f c‖ ≤ M :=
    ⟨∑ c, ‖f c‖, fun c => single_le_sum (f := fun c => ‖f c‖) (fun _ _ => norm_nonneg _) (mem_univ c)⟩
  exact .of_bound ((Measurable.of_discrete (f := f)).comp (D.meas r)).aestronglyMeasurable M (.of_forall fun ω => hM _)

theorem Draws.comp (D : Draws p b P) (f : B → ℝ) : iIndepFun (fun r ω => f (b r ω)) P :=
  D.ind.comp (fun _ => f) fun _ => Measurable.of_discrete

/-- The lower tail for a function of the draws. -/
theorem Draws.low (D : Draws p b P) {f : B → ℝ} (f0 : ∀ c, 0 ≤ f c) {κ : ℝ} (κ1 : 1 < κ) (t0 : 0 < t)
    (pos : 0 < ∑ c, p c * f c) (sec : Spread p f κ) :
    P.real {ω | ∑ r, f (b r ω) ≤ R * ((1 - t) * ∑ c, p c * f c)} ≤ exp (-(R * t ^ 2 / (2 * (κ - 1 + t / 3)))) :=
  WarmTail.lower_tail (D.comp f) (fun r => Measurable.of_discrete.comp (D.meas r)) (fun r ω => f0 _) (D.memLp f) pos κ1 t0
    (D.mean f) fun r => by rw [D.mean (fun c => f c ^ 2) r]; exact sec

/-- The upper tail for a function of the draws. -/
theorem Draws.high (D : Draws p b P) (hR : 0 < R) {f : B → ℝ} {V c : ℝ} (hc : ∑ c, p c * f c < c)
    (var : ∑ c, p c * f c ^ 2 - (∑ c, p c * f c) ^ 2 ≤ V) :
    P.real {ω | R * c < ∑ r, f (b r ω)} ≤ V / (R * (c - ∑ c, p c * f c) ^ 2) :=
  WarmTail.upper_tail hR (D.comp f) (D.memLp f) hc (D.mean f) fun r => by rw [D.mean (fun c => f c ^ 2) r]; exact var

end draws

theorem pp_sum (p1 : ∑ a, μ a = 1) : ∑ c, pp μ c = 1 := by
  unfold pp
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, p1, mul_one]

/-- The mean of the average over the two halves. -/
theorem mean_half (p1 : ∑ a, μ a = 1) (h : ℝ) : ∑ c, pp μ c * ex2 l h c = ∑ a, μ a * ex h (l a) := by
  have e : ∀ c : Ω × Ω, pp μ c * ex2 l h c =
      1 / 2 * (μ c.2 * (μ c.1 * ex h (l c.1))) + 1 / 2 * (μ c.1 * (μ c.2 * ex h (l c.2))) := fun c => by
    unfold pp ex2; ring
  have a : ∑ c : Ω × Ω, μ c.2 * (μ c.1 * ex h (l c.1)) = ∑ a, μ a * ex h (l a) := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [← mul_sum, ← sum_mul, p1, one_mul]
  have b : ∑ c : Ω × Ω, μ c.1 * (μ c.2 * ex h (l c.2)) = ∑ a, μ a * ex h (l a) := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, ← sum_mul, p1, one_mul]
  simp only [e, sum_add_distrib, ← mul_sum, a, b]
  ring

variable [MeasurableSpace (Ω × Ω)] [MeasurableSingletonClass (Ω × Ω)] [IsProbabilityMeasure P] {b : Fin R → W → Ω × Ω}

/-- **The picked step rarely exceeds the relaxed one.** At `ht` one of the two means is equal to its relaxed threshold, and `κ`
bounds the second moment of the contribution of one batch to this mean relative to the square of the mean. -/
theorem overshoot (D : Draws (pp μ) b P) (hR : 0 < R) (p1 : ∑ a, μ a = 1) (s0 : ∀ c, 0 ≤ s c) (l0 : ∀ a, 0 ≤ l a) (hγ : 0 < γ)
    (t0 : 0 < t) (t1 : t < 1) {κ : ℝ} (κ1 : 1 < κ) {ht : ℝ} (h0 : 0 < ht)
    (hκ : (ht ^ 2 * ∑ c, pp μ c * s c = 0.4 / (1 - t) ∧ Spread (pp μ) s κ) ∨
      (∑ a, μ a * ex ht (l a) = 0.41 * tanh (γ * ht / 2) / (1 - t) ∧ Spread (pp μ) (ex2 l ht) κ)) (ρ : W → ℝ) :
    P.real {ω | ht < pick s l γ (ρ ω) fun r => b r ω} ≤ exp (-(R * t ^ 2 / (2 * (κ - 1 + t / 3)))) := by
  have R0 : (0:ℝ) < R := by exact_mod_cast hR
  have d : 0 < 1 - t := by linarith
  have tp : 0 < tanh (γ * ht / 2) := by
    rw [tanh_eq_sinh_div_cosh]; exact div_pos (sinh_pos_iff.mpr (by positivity)) (cosh_pos _)
  -- a larger picked step satisfies the measured rule at `ht`
  have down : ∀ ω, ht < pick s l γ (ρ ω) (fun r => b r ω) → ht ^ 2 * mn s (fun r => b r ω) ≤ 0.4 ∧
      mn (ex2 l ht) (fun r => b r ω) ≤ 0.41 * tanh (γ * ht / 2) := fun ω hω => by
    have ne : {h | 0 < h ∧ Meas s l γ (ρ ω) (fun r => b r ω) h}.Nonempty := by
      by_contra k
      rw [Set.not_nonempty_iff_eq_empty] at k
      unfold pick at hω
      rw [k, Real.sSup_empty] at hω
      linarith
    obtain ⟨h, ⟨-, hm⟩, lt⟩ := exists_lt_of_lt_csSup ne hω
    have ok := mono (fun _ => by positivity) (fun r => s0 _) (fun _ => by positivity) (fun x => l0 _) hγ h0 lt.le
      ((meas_ok _ _).mp hm).2
    have := (meas_ok (ρ := (0.4 / ht) ^ 2) (fun r => b r ω) ht).mpr ⟨by
      rw [sqrt_sq (by positivity)]; apply le_of_eq; field_simp, ok⟩
    exact this.2
  rcases hκ with ⟨e, k⟩ | ⟨e, k⟩
  · have pos : 0 < ∑ c, pp μ c * s c := by
      have : 0 < ht ^ 2 * ∑ c, pp μ c * s c := by rw [e]; positivity
      exact (pos_iff_pos_of_mul_pos this).mp (by positivity)
    refine le_trans (measureReal_mono fun ω hω => ?_) (D.low s0 κ1 t0 pos k)
    have a := (down ω hω).1
    unfold mn at a
    rw [Set.mem_setOf_eq]
    have e' : ht ^ 2 * ((1 - t) * ∑ c, pp μ c * s c) = 0.4 := by
      rw [mul_left_comm, e]; field_simp
    rw [← e'] at a
    have := le_of_mul_le_mul_left a (by positivity)
    rwa [div_le_iff₀ R0, mul_comm] at this
  · have pos : 0 < ∑ a, μ a * ex ht (l a) := by rw [e]; positivity
    have m1 := mean_half (l := l) p1 ht
    refine le_trans (measureReal_mono fun ω hω => ?_) (D.low (ex2_nonneg l ht) κ1 t0 (by rw [m1]; exact pos) k)
    have a := (down ω hω).2
    unfold mn at a
    rw [Set.mem_setOf_eq, m1, e]
    rw [div_le_iff₀ R0] at a
    rw [mul_div_cancel₀ _ d.ne']
    linarith

/-- **The picked step is rarely much smaller** than the largest step `hm` of the rule with the true means. `κ` bounds the
relative second moments of the contributions of one batch to both means, the second one at the step `hm / (1 + t)`. -/
theorem undershoot (D : Draws (pp μ) b P) (hR : 0 < R) (p0 : ∀ a, 0 ≤ μ a) (p1 : ∑ a, μ a = 1) (s0 : ∀ c, 0 ≤ s c)
    (l0 : ∀ a, 0 ≤ l a) (hγ : 0 < γ) (t0 : 0 < t) (pos : 0 < ∑ c, pp μ c * s c) {κ : ℝ} {hm : ℝ} (h0 : 0 < hm)
    (rule : Relax μ s l 0 γ hm) (k1 : Spread (pp μ) s κ) (k2 : Spread (pp μ) (ex2 l (hm / (1 + t))) κ) {ρ : W → ℝ} {Λ : ℝ}
    (Λ0 : 0 < Λ) :
    P.real {ω | 0 < ρ ω ∧ ρ ω ≤ Λ ∧ pick s l γ (ρ ω) (fun r => b r ω) < min (hm / (1 + t)) (0.4 / √Λ)} ≤
      5 * (κ - 1) / (4 * R * t ^ 2) := by
  have R0 : (0:ℝ) < R := by exact_mod_cast hR
  have κ0 : 0 ≤ κ - 1 := by
    have := spread_one (fun c => mul_nonneg (p0 _) (p0 _)) (pp_sum p1) pos k1
    linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (1 + t)⁻¹ := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θ1 : θ ≤ 1 := by rw [hθ]; exact inv_le_one_of_one_le₀ (by linarith)
  have θt : θ * (1 + t) = 1 := by rw [hθ]; field_simp
  obtain ⟨h', hh⟩ : ∃ h', h' = hm / (1 + t) := ⟨_, rfl⟩
  have he : h' = θ * hm := by rw [hh, hθ]; ring
  have h'0 : 0 < h' := by rw [he]; positivity
  rw [← hh] at k2 ⊢
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = 0.41 * tanh (γ * h' / 2) := ⟨_, rfl⟩
  have tp : 0 < c2 := by
    rw [hc2, tanh_eq_sinh_div_cosh]
    exact mul_pos (by norm_num) (div_pos (sinh_pos_iff.mpr (by positivity)) (cosh_pos _))
  obtain ⟨r1, r2⟩ := rule
  rw [sub_zero, div_one] at r1 r2
  have m1 := mean_half (l := l) p1 h'
  unfold Spread at k1 k2
  rw [m1] at k2
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ c, pp μ c * s c := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ a, μ a * ex h' (l a) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; exact sum_nonneg fun a _ => mul_nonneg (p0 a) (ex_nonneg _ _)
  -- the true means at the smaller step
  have a1 : h' ^ 2 * M * (1 + t) ^ 2 ≤ 0.4 := by
    refine le_trans (le_of_eq ?_) r1
    rw [he, hM]
    calc _ = (θ * (1 + t)) ^ 2 * (hm ^ 2 * ∑ c, pp μ c * s c) := by ring
      _ = _ := by rw [θt]; ring
  have a2 : X * (1 + t) ≤ c2 := by
    have q : ∀ a, ex h' (l a) ≤ θ ^ 2 * ex hm (l a) := fun a => by
      unfold ex
      refine max_le ?_ (mul_nonneg (sq_nonneg _) (le_max_right _ _))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg θ))
      rw [he]
      nlinarith [pow_le_one₀ θ0.le θ1 (n := 2)]
    have q2 : X ≤ θ ^ 2 * ∑ a, μ a * ex hm (l a) := by
      rw [hX, mul_sum]
      exact sum_le_sum fun a _ => (mul_le_mul_of_nonneg_left (q a) (p0 a)).trans (le_of_eq (by ring))
    have q3 := tanh_scale θ0.le θ1 (by positivity : 0 ≤ γ * hm / 2)
    have q4 : θ * (γ * hm / 2) = γ * h' / 2 := by rw [he]; ring
    rw [q4] at q3
    have q5 : X ≤ θ * c2 := by
      calc X ≤ θ ^ 2 * (0.41 * tanh (γ * hm / 2)) := q2.trans (mul_le_mul_of_nonneg_left r2 (sq_nonneg _))
        _ = 0.41 * θ * (θ * tanh (γ * hm / 2)) := by ring
        _ ≤ 0.41 * θ * tanh (γ * h' / 2) := by gcongr
        _ = _ := by rw [hc2]; ring
    calc X * (1 + t) ≤ θ * c2 * (1 + t) := by gcongr
      _ = θ * (1 + t) * c2 := by ring
      _ = c2 := by rw [θt, one_mul]
  -- the two ways to fail
  rw [← hM] at k1 pos
  rw [← hX] at k2 m1
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = 0.4 / h' ^ 2 := ⟨_, rfl⟩
  have g1 : M * (1 + t) ^ 2 ≤ c1 := by rw [hc1, le_div_iff₀ (by positivity)]; linarith
  have d1 : 2 * t * M ≤ c1 - M := by nlinarith [mul_nonneg pos.le (sq_nonneg t)]
  have d2 : t * X ≤ c2 - X := by linarith
  have e1 := D.high hR (f := s) (c := c1) (V := (κ - 1) * M ^ 2) (by rw [← hM]; nlinarith [mul_pos t0 pos])
    (by rw [← hM]; linarith)
  have e2 := D.high hR (f := ex2 l h') (c := c2) (V := (κ - 1) * X ^ 2)
    (by
      rw [m1]
      rcases X0.eq_or_lt with h | h
      · rw [← h]; exact tp
      · nlinarith [mul_pos t0 h]) (by rw [m1]; linarith)
  rw [← hM] at e1
  rw [m1] at e2
  have f1 : (κ - 1) * M ^ 2 / (R * (c1 - M) ^ 2) ≤ (κ - 1) / (4 * R * t ^ 2) := by
    have : (κ - 1) * M ^ 2 / (R * (c1 - M) ^ 2) ≤ (κ - 1) * M ^ 2 / (R * (2 * t * M) ^ 2) := by gcongr
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  have f2 : (κ - 1) * X ^ 2 / (R * (c2 - X) ^ 2) ≤ (κ - 1) / (R * t ^ 2) := by
    rcases X0.eq_or_lt with h | h
    · rw [← h]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div]
      positivity
    · have : (κ - 1) * X ^ 2 / (R * (c2 - X) ^ 2) ≤ (κ - 1) * X ^ 2 / (R * (t * X) ^ 2) := by gcongr
      refine this.trans (le_of_eq ?_)
      field_simp
  have sub : {ω | 0 < ρ ω ∧ ρ ω ≤ Λ ∧ pick s l γ (ρ ω) (fun r => b r ω) < min h' (0.4 / √Λ)} ⊆
      {ω | R * c1 < ∑ r, s (b r ω)} ∪ {ω | R * c2 < ∑ r, ex2 l h' (b r ω)} := fun ω ⟨ρ0, ρ1, lt⟩ => by
    have q0 : 0 < min h' (0.4 / √Λ) := lt_min h'0 (by positivity)
    have no : ¬ Meas s l γ (ρ ω) (fun r => b r ω) (min h' (0.4 / √Λ)) := fun k =>
      absurd (((pick_spec s0 l0 hγ ρ0 _).2 _ q0).mp k) (not_le.mpr lt)
    by_contra k
    rw [Set.mem_union, not_or, Set.mem_setOf_eq, Set.mem_setOf_eq, not_lt, not_lt] at k
    refine no ((meas_ok _ _).mpr ⟨(min_le_right _ _).trans (by gcongr), ?_⟩)
    refine mono (fun _ => by positivity) (fun r => s0 _) (fun _ => by positivity) (fun x => l0 _) hγ q0
      (min_le_left _ _) (h := h') ?_
    refine ((meas_ok (ρ := (0.4 / h') ^ 2) (fun r => b r ω) h').mp ⟨?_, ?_, ?_⟩).2
    · rw [sqrt_sq (by positivity)]; apply le_of_eq; field_simp
    · unfold mn
      have := (div_le_iff₀ R0).mpr ((k.1).trans (le_of_eq (mul_comm _ _)))
      calc _ ≤ h' ^ 2 * c1 := by gcongr
        _ = _ := by rw [hc1]; field_simp
    · unfold mn
      rw [← hc2]
      exact (div_le_iff₀ R0).mpr ((k.2).trans (le_of_eq (mul_comm _ _)))
  calc _ ≤ _ := measureReal_mono sub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ (κ - 1) / (4 * R * t ^ 2) + (κ - 1) / (R * t ^ 2) := add_le_add (e1.trans f1) (e2.trans f2)
    _ = _ := by field_simp; ring

end RTS.WarmRule
