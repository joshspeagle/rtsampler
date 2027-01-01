import RTS.Directional.StepRule.StepRuleInterval
import RTS.Directional.StepRule.TwoHalvesDamping
import RTS.LargeData.WarmUp.WarmUpTails

/-!
# The step that the warm-up picks (paper: `thm:warm-up`, `alg:directional`)

The warm-up draws `R` batches, each a pair `c` of two halves. At `h = 1` let `s c` be the largest eigenvalue of the mean of
the two half estimates and `l a` the one of the half `a`. At the step `h` let `ex2 l h c` be the mean excess of the two halves
over the cut `3/2`. Let `ρ` be the curvature found by power iteration. `Meas` is the rule with averages over the `R` batches,
and `pick` is the largest step that satisfies it. `Relax` is the rule with the true means and with both thresholds divided by
`1 - t`. `Spread p f κ` says that the second moment of `f` is at most `κ` times the square of its mean.
`spread_seen`: `κ` is then at least one over the probability that `f` is not zero.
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

end steps

/-! ### The spread of one batch -/

section spread

variable {B : Type*} [Fintype B] {p f : B → ℝ} {κ : ℝ}

/-- The second moment of `f` is at most `κ` times the square of its mean. -/
def Spread (p f : B → ℝ) (κ : ℝ) : Prop := ∑ c, p c * f c ^ 2 ≤ κ * (∑ c, p c * f c) ^ 2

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

end RTS.WarmRule
