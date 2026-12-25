import RTS.Cost.CostLaw.CostUnderStepRule

/-!
# The lower bound on the cost is attained (paper: `cor:direction`, `thm:cost-law`(iv))

One batch of `n` datum-gradients at the point `0`, read as `J` times the mean answer, estimates `⟪w, c⟫` with the mean squared
error `⟪S S* H⁻¹ w, H⁻¹ w⟫ / n` for every center `c`. The hypotheses of `CostLaw.needed` hold for this method, and its bound is
an equality. -/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.CostSharp

open CostSequential CostGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The sum of `n` standard Gaussian draws along `g` has mean zero and variance `n ‖g‖²`. -/
theorem sum_sq (g : E) (n : ℕ) : MemLp (fun ζ : ℕ → E => ∑ j ∈ range n, ⟪g, ζ j⟫) 2 (draws (stdGaussian E)) ∧
    ∫ ζ, (∑ j ∈ range n, ⟪g, ζ j⟫) ^ 2 ∂draws (stdGaussian E) = n * ‖g‖ ^ 2 := by
  have m1 : MemLp (fun x : E => ⟪g, x⟫) 2 (stdGaussian E) := (IsGaussian.memLp_two_id (μ := stdGaussian E)).const_inner g
  have e1 : ∫ x : E, ⟪g, x⟫ ∂stdGaussian E = 0 := by simpa using integral_strongDual_stdGaussian (innerSL ℝ g)
  have v1 : Var[fun x : E => ⟪g, x⟫; stdGaussian E] = ‖g‖ ^ 2 := by
    have := variance_dual_stdGaussian (innerSL ℝ g)
    rw [innerSL_apply_norm] at this
    exact this
  have mp : ∀ j : ℕ, MeasurePreserving (fun ζ : ℕ → E => ζ j) (draws (stdGaussian E)) (stdGaussian E) := fun j =>
    measurePreserving_eval_infinitePi (fun _ : ℕ => stdGaussian E) j
  have mg : Measurable fun x : E => ⟪g, x⟫ := by fun_prop
  have m2 : ∀ j, MemLp (fun ζ : ℕ → E => ⟪g, ζ j⟫) 2 (draws (stdGaussian E)) := fun j => m1.comp_measurePreserving (mp j)
  have e2 : ∀ j, ∫ ζ : ℕ → E, ⟪g, ζ j⟫ ∂draws (stdGaussian E) = 0 := fun j => by
    have k := integral_map (μ := draws (stdGaussian E)) (mp j).measurable.aemeasurable (f := fun x : E => ⟪g, x⟫)
      mg.aestronglyMeasurable
    rw [(mp j).map_eq, e1] at k
    exact k.symm
  have v2 : ∀ j, Var[fun ζ : ℕ → E => ⟪g, ζ j⟫; draws (stdGaussian E)] = ‖g‖ ^ 2 := fun j => by
    have k := variance_map (μ := draws (stdGaussian E)) (X := fun x : E => ⟪g, x⟫) (Y := fun ζ : ℕ → E => ζ j)
      mg.aemeasurable (mp j).measurable.aemeasurable
    rw [(mp j).map_eq, v1] at k
    exact k.symm
  have ind : iIndepFun (fun (j : ℕ) (ζ : ℕ → E) => ⟪g, ζ j⟫) (draws (stdGaussian E)) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => stdGaussian E) (X := fun _ x => ⟪g, x⟫) fun _ => mg
  have m3 : MemLp (fun ζ : ℕ → E => ∑ j ∈ range n, ⟪g, ζ j⟫) 2 (draws (stdGaussian E)) := memLp_finsetSum _ fun j _ => m2 j
  refine ⟨m3, ?_⟩
  have v3 := IndepFun.variance_sum (s := range n) (X := fun (j : ℕ) (ζ : ℕ → E) => ⟪g, ζ j⟫) (fun j _ => m2 j)
    fun i _ j _ hij => ind.indepFun hij
  simp only [v2, sum_const, card_range, nsmul_eq_mul] at v3
  have e3 : ∫ ζ : ℕ → E, ∑ j ∈ range n, ⟪g, ζ j⟫ ∂draws (stdGaussian E) = 0 := by
    rw [integral_finsetSum _ fun j _ => (m2 j).integrable one_le_two]; simp [e2]
  have k : (∑ j ∈ range n, fun ζ : ℕ → E => ⟪g, ζ j⟫) = fun ζ : ℕ → E => ∑ j ∈ range n, ⟪g, ζ j⟫ := by
    funext ζ; simp
  rw [k, variance_eq_sub m3, e3] at v3
  simpa using v3

/-- The question of the method: a batch of `n` draws at the point `0`, and then no further question. -/
def ask (n : ℕ) (k : ℕ) (_ : Unit × (ℕ → E)) : E × ℕ := (0, if k = 0 then n else 0)

/-- The estimate of `⟪w, c⟫` from the mean answer. -/
noncomputable def est (H S J : E →L[ℝ] E) (w : E) (n : ℕ) (c : E) (ω : Unit × (ℕ → ℕ → E)) : ℝ :=
  ⟪J w, batchAns H S c (0, n) (ω.2 0)⟫

variable {H S J : E →L[ℝ] E}

theorem run_first (n : ℕ) (c : E) (x : Unit) (ζ : ℕ → ℕ → E) (m : ℕ) :
    run (ask n) (batchAns H S c) 0 x ζ (m + 1) 0 = batchAns H S c (0, n) (ζ 0) := by
  induction m with
  | zero => rw [run_succ, Function.update_self]; rfl
  | succ m ih => rw [run_succ, Function.update_of_ne (Nat.succ_ne_zero m).symm, ih]

theorem used_eq (n : ℕ) (c : E) (x : Unit) (ζ : ℕ → ℕ → E) (m : ℕ) :
    used (ask n) (batchAns H S c) 0 (fun q => (q.2 : ℝ)) (m + 1) x ζ = n := by
  induction m with
  | zero => simp [used, ask]
  | succ m ih =>
    have k : used (ask n) (batchAns H S c) 0 (fun q => (q.2 : ℝ)) (m + 1 + 1) x ζ =
        used (ask n) (batchAns H S c) 0 (fun q => (q.2 : ℝ)) (m + 1) x ζ +
          ((ask n (m + 1) (x, run (ask n) (batchAns H S c) 0 x ζ (m + 1))).2 : ℝ) := sum_range_succ _ _
    rw [k, ih]; simp [ask]

theorem used_le (n : ℕ) (c : E) (x : Unit) (ζ : ℕ → ℕ → E) (m : ℕ) :
    used (ask n) (batchAns H S c) 0 (fun q => (q.2 : ℝ)) m x ζ ≤ n := by
  cases m with
  | zero => simp [used]
  | succ m => exact (used_eq n c x ζ m).le

/-- The error of the estimate is the mean of the errors of the datum-gradients, weighted with `H⁻¹ w`. -/
theorem est_sub (HJ : ∀ x, H (J x) = x) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (w : E) {n : ℕ} (n0 : 0 < n) (c : E)
    (ω : Unit × (ℕ → ℕ → E)) :
    est H S J w n c ω - ⟪w, c⟫ = (n : ℝ)⁻¹ * ∑ j ∈ range n, ⟪S.adjoint (J w), ω.2 0 j⟫ := by
  have n1 : (n : ℝ) ≠ 0 := by positivity
  have k : ∀ j, ⟪J w, ans H S c 0 (ω.2 0 j)⟫ = ⟪w, c⟫ + ⟪S.adjoint (J w), ω.2 0 j⟫ := fun j => by
    rw [ans, zero_sub, map_neg, neg_neg, inner_add_right, ← sH, HJ, ContinuousLinearMap.adjoint_inner_left]
  rw [est, batchAns, real_inner_smul_right, inner_sum, sum_congr rfl fun j _ => k j, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ n1, add_sub_cancel_left]

/-- **The bound of `thm:cost-law`(iv) is attained.** The method that asks for one batch of `n` datum-gradients at the point `0`
satisfies every hypothesis of `CostLaw.needed`, uses `n` datum-gradients, and has the mean squared error
`⟪S S* H⁻¹ w, H⁻¹ w⟫ / n` at every center. -/
theorem attained (HJ : ∀ x, H (J x) = x) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (w : E) {n : ℕ} (n0 : 0 < n) :
    (∀ k, Measurable (ask (E := E) n k)) ∧
    (Measurable fun q : E × (Unit × (ℕ → ℕ → E)) => est H S J w n q.1 q.2) ∧
    (∃ T : ℕ → Unit × (ℕ → E) → ℝ, (∀ m, Measurable (T m)) ∧ ∀ m c x ζ, 1 ≤ m →
      T m (x, run (ask n) (batchAns H S c) 0 x ζ m) = est H S J w n c (x, ζ)) ∧
    (∀ m c x ζ, used (ask n) (batchAns H S c) 0 (fun q => (q.2 : ℝ)) m x ζ ≤ n) ∧
    ∀ c, MemLp (fun ω => est H S J w n c ω - ⟪w, c⟫) 2 ((dirac ()).prod (draws (draws (stdGaussian E)))) ∧
      ∫ ω, (est H S J w n c ω - ⟪w, c⟫) ^ 2 ∂(dirac ()).prod (draws (draws (stdGaussian E))) =
        ⟪S (S.adjoint (J w)), J w⟫ / n := by
  have n1 : (n : ℝ) ≠ 0 := by positivity
  have mp : MeasurePreserving (fun ω : Unit × (ℕ → ℕ → E) => ω.2 0) ((dirac ()).prod (draws (draws (stdGaussian E))))
      (draws (stdGaussian E)) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => draws (stdGaussian E)) 0).comp measurePreserving_snd
  obtain ⟨h1, h2⟩ := sum_sq (S.adjoint (J w)) n
  refine ⟨fun k => measurable_const, ?_, ⟨fun _ q => ⟪J w, q.2 0⟫, fun m => by fun_prop, fun m c x ζ hm => ?_⟩,
    fun m c x ζ => used_le n c x ζ m, fun c => ⟨?_, ?_⟩⟩
  · unfold est batchAns ans; fun_prop
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
    dsimp only
    rw [Nat.succ_eq_add_one, run_first]; rfl
  · simp only [est_sub HJ sH w n0 c]
    exact (h1.const_mul (n : ℝ)⁻¹).comp_measurePreserving mp
  · simp only [est_sub HJ sH w n0 c, mul_pow]
    rw [integral_const_mul]
    have m1 : Measurable fun ζ : ℕ → E => (∑ j ∈ range n, ⟪S.adjoint (J w), ζ j⟫) ^ 2 := by fun_prop
    have := integral_map (μ := (dirac ()).prod (draws (draws (stdGaussian E)))) mp.measurable.aemeasurable
      (f := fun ζ : ℕ → E => (∑ j ∈ range n, ⟪S.adjoint (J w), ζ j⟫) ^ 2) m1.aestronglyMeasurable
    rw [← this, mp.map_eq, h2, ← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    field_simp

/-- The hypotheses of `CostLaw.needed` hold for this method, with `V = ⟪S S* H⁻¹ w, H⁻¹ w⟫ / n` and `N = n`. Its conclusion
`⟪S S* H⁻¹ w, H⁻¹ w⟫ ≤ V N` is then an equality. -/
theorem sharp (HJ : ∀ x, H (J x) = x) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (sJ : ∀ x y, ⟪J x, y⟫ = ⟪x, J y⟫) (w : E) {n : ℕ}
    (n0 : 0 < n) : ⟪S (S.adjoint (J w)), J w⟫ ≤ ⟪S (S.adjoint (J w)), J w⟫ / n * n ∧
      ⟪S (S.adjoint (J w)), J w⟫ / n * n = ⟪S (S.adjoint (J w)), J w⟫ := by
  obtain ⟨a1, a2, ⟨T, a3, a4⟩, a5, a6⟩ := attained (S := S) HJ sH w n0
  refine ⟨CostLaw.needed HJ sJ w (μ := dirac ()) a1 (B := fun _ => (n : ℝ)) a5 (st := fun m => {_q | 1 ≤ m})
    (fun m => MeasurableSet.const _) a3 (X := est H S J w n) a2 (fun m c x ζ hm => a4 m c x ζ hm)
    (fun c => .of_forall fun ω => (eventually_ge_atTop 1).mono fun m hm => hm) (fun c => (a6 c).1) (fun c => (a6 c).2.le)
    fun c m => ?_, by field_simp⟩
  refine (integral_mono_of_nonneg (.of_forall fun ω => used_nonneg (fun q => Nat.cast_nonneg _) _ _ _)
    (integrable_const (n : ℝ)) (.of_forall fun ω => a5 m c _ _)).trans (by simp)

end RTS.CostSharp
