import RTS.Optimality.BoundAttained.AlgorithmAsMethodNumbers
import RTS.Optimality.LowerBound.BoundTypicalInformation

/-!
# Algorithm 2 with normal errors as a method that asks an oracle (paper: `thm:optimal`)

`InfoOracle.Method` is any procedure that asks for noisy scores at points of its choice and returns an estimate. The information bound holds for all of them.
`alg` is Algorithm 2 in this form. Its start is the first state together with the refresh noise. Step `i` has `B = card (J ⊕ J)` questions with one datum each,
all at the midpoint of the step, which the method computes from the earlier answers. After `n` steps it asks nothing more. Its estimate is the average of `f`.
* `gmove_cont`: one step is a continuous function of the state and the random numbers.
* `state_eq`: the states that the method computes from its answers are the `states` of the recursion `gmove`.
* `run`: on the probability space of the method these states are a run `RunG` of the algorithm.
* `mse_eq`, `used_eq`: the mean squared error of the method and its sums `∑ b_k g(x_k)` are those of the run.
The modules `LamUp` and `LamMain` contain the bounds.
-/

open MeasureTheory Measure ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.LamMeth

open LamDefs LamMethRun InfoOracle CutSharp AlgoTwo GrowScores
open ChainStep (mid)
open CostSequential (draws)

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J : Type v} [Fintype J] {s p : E → E} {A : E → E →L[ℝ] E}

/-! ### A step is continuous -/

theorem avg_cont : Continuous fun g : J → E => avg g := by unfold avg; fun_prop

variable [FiniteDimensional ℝ E]

theorem est_cont (h : ℝ) : Continuous fun g : J → E => est h g := by
  refine continuous_clm_apply.mpr fun a => ?_
  simp only [est_apply]
  refine continuous_finsetSum _ fun j _ => ?_
  have c : Continuous fun g : J → E => qv h g j := by
    have := avg_cont (E := E) (J := J)
    unfold qv; fun_prop
  exact (c.inner continuous_const).smul c

/-- The cut estimate of the covariance is a continuous function of the scores of a half. -/
theorem cut_cont (h κ : ℝ) : Continuous fun g : J → E => cutm κ (hest h g) :=
  cutm_cont (F := fun g : J → E => hest h g) ((continuous_const_smul (1 / 2 : ℝ)).comp (est_cont h)) fun g => smul_sy (est_sym h g) _

/-- **One step is continuous** in the scores of the two halves, the state and the refresh noise. -/
theorem algo2_cont (h γ κ : ℝ) : Continuous fun q : ((J → E) × (J → E)) × ((E × E) × E) =>
    algo2 h γ κ (fun _ => q.1.1) (fun _ => q.1.2) q.2.1.1 q.2.1.2 q.2.2 := by
  have c1 : Continuous fun q : ((J → E) × (J → E)) × ((E × E) × E) => cutm κ (hest h q.1.1) := (cut_cont h κ).comp (by fun_prop)
  have c2 : Continuous fun q : ((J → E) × (J → E)) × ((E × E) × E) => cutm κ (hest h q.1.2) := (cut_cont h κ).comp (by fun_prop)
  have a1 : Continuous fun q : ((J → E) × (J → E)) × ((E × E) × E) => avg q.1.1 := avg_cont.comp (by fun_prop)
  have a2 : Continuous fun q : ((J → E) × (J → E)) × ((E × E) × E) => avg q.1.2 := avg_cont.comp (by fun_prop)
  have v : Continuous fun q : ((J → E) × (J → E)) × ((E × E) × E) => q.2.1.2 := by fun_prop
  have x : Continuous fun q : ((J → E) × (J → E)) × ((E × E) × E) => q.2.1.1 := by fun_prop
  have ζ : Continuous fun q : ((J → E) × (J → E)) × ((E × E) × E) => q.2.2 := by fun_prop
  have p := c1.clm_apply v
  have r := c2.clm_apply v
  have d := (v.sub ((p.add r).const_smul (1 / 4 : ℝ))).sub (((c1.clm_apply (p.sub r)).sub (c2.clm_apply (p.sub r))).const_smul (1 / 32 : ℝ))
  have k := d.add ((a1.add a2).const_smul (h / 2))
  exact ((x.add (v.const_smul (h / 2))).add (k.const_smul (h / 2))).prodMk
    ((k.const_smul (Real.exp (-γ * h))).add (ζ.const_smul √(1 - Real.exp (-2 * γ * h))))

/-- The step uses the scores at the midpoint only. -/
theorem gmove_mid (h γ κ σ t : ℝ) (z : E × E) (w : ((J → E) × (J → E)) × E) : gmove h γ κ σ s p A t z w =
    algo2 h γ κ (fun _ => half s p A σ t w.1.1 (mid h z)) (fun _ => half s p A σ t w.1.2 (mid h z)) z.1 z.2 w.2 := rfl

/-- **One step of the algorithm with normal errors is continuous** in the state and the random numbers. -/
theorem gmove_cont (hs : Continuous s) (hp : Continuous p) (hA : Continuous A) (h γ κ σ t : ℝ) :
    Continuous fun q : (E × E) × (((J → E) × (J → E)) × E) => gmove h γ κ σ s p A t q.1 q.2 := by
  have m : Continuous fun q : (E × E) × (((J → E) × (J → E)) × E) => mid h q.1 := by unfold mid; fun_prop
  have e : ∀ w : (E × E) × (((J → E) × (J → E)) × E) → J → E, Continuous w →
      Continuous fun q => half s p A σ t (w q) (mid h q.1) := fun w hw => by
    refine continuous_pi fun j => ?_
    exact ((hs.comp m).sub ((hp.comp m).const_smul t)).add (((hA.comp m).clm_apply ((continuous_apply j).comp hw)).const_smul σ)
  exact (algo2_cont h γ κ).comp (((e (fun q => q.2.1.1) (by fun_prop)).prodMk (e (fun q => q.2.1.2) (by fun_prop))).prodMk
    (by fun_prop : Continuous fun q : (E × E) × (((J → E) × (J → E)) × E) => (q.1, q.2.2)))

/-! ### The states as functions of the answers -/

variable (J) in
/-- The state after `i` steps as a function of the start `x.1`, the refresh noise `x.2` and the answers `a`. The answers of step `i` are `a (pos i l)`. -/
noncomputable def state (h γ κ : ℝ) (x : (E × E) × (ℕ → E)) (a : ℕ → E) : ℕ → E × E
  | 0 => x.1
  | i + 1 => algo2 h γ κ (fun _ (j : J) => a (pos i (.inl j))) (fun _ (j : J) => a (pos i (.inr j))) (state h γ κ x a i).1
      (state h γ κ x a i).2 (x.2 i)

/-- The state after `i` steps depends on the answers of the first `i` steps. -/
theorem state_congr {h γ κ : ℝ} {x : (E × E) × (ℕ → E)} {a b : ℕ → E} (i : ℕ) (H : ∀ k < i * Fintype.card (J ⊕ J), a k = b k) :
    state J h γ κ x a i = state J h γ κ x b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have ih := ih fun k hk => H k (hk.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ i)))
    have e : ∀ l : J ⊕ J, a (pos i l) = b (pos i l) := fun l => H _ (pos_lt i l)
    simp only [state, ih, e]

variable [MeasurableSpace E] [BorelSpace E]

theorem state_meas (h γ κ : ℝ) (i : ℕ) : Measurable fun q : ((E × E) × (ℕ → E)) × (ℕ → E) => state J h γ κ q.1 q.2 i := by
  induction i with
  | zero => exact measurable_fst.fst
  | succ i ih =>
    have a : Measurable fun q : ((E × E) × (ℕ → E)) × (ℕ → E) => (((fun j : J => q.2 (pos i (.inl j)), fun j : J => q.2 (pos i (.inr j))),
      (state J h γ κ q.1 q.2 i, q.1.2 i)) : ((J → E) × (J → E)) × ((E × E) × E)) := by fun_prop
    exact (algo2_cont h γ κ).measurable.comp a

/-! ### The method -/

variable (J) in
/-- **Algorithm 2 as a method.** The start is a state with the law `p₀` and the refresh noise. The question `k` belongs to the step `k / B` with
`B = card (J ⊕ J)`. It asks for the score of one datum at the midpoint of this step. After `n` steps the batches are empty. The estimate is the average of `f`
over the positions after the steps `1, …, n`. -/
noncomputable def alg (h γ κ : ℝ) (n : ℕ) (p₀ : Measure (E × E)) [IsProbabilityMeasure p₀] {f : E → ℝ} (mf : Measurable f) : Method.{u, u} E where
  W := (E × E) × (ℕ → E)
  start := p₀.prod (draws (stdGaussian E))
  rule k x := (mid h (state J h γ κ x.1 x.2 (k / Fintype.card (J ⊕ J))), if k < n * Fintype.card (J ⊕ J) then 1 else 0)
  mr k := by
    have b : Measurable (mid h : E × E → E) := by unfold mid; fun_prop
    exact (b.comp (state_meas h γ κ (k / Fintype.card (J ⊕ J)))).prodMk measurable_const
  est x := (∑ i ∈ range n, f (state J h γ κ x.1 x.2 (i + 1)).1) / n
  me := (Finset.measurable_fun_sum _ fun i _ => mf.comp (state_meas h γ κ (i + 1)).fst).div_const _

variable (J) in
/-- The state after `i` steps of the algorithm at the target with the score `s - t p`, on the probability space of the method. -/
noncomputable def states (h γ κ σ : ℝ) (s p : E → E) (A : E → E →L[ℝ] E) (t : ℝ) (i : ℕ) (o : ((E × E) × (ℕ → E)) × (ℕ → E)) : E × E :=
  CoordPath.run (fun q => gmove h γ κ σ s p A t q.1 q.2) o.1.1 (steps (J := J) o.1.2 o.2) i

variable {h γ κ σ : ℝ} {n : ℕ} {p₀ : Measure (E × E)} [IsProbabilityMeasure p₀] {f : E → ℝ} {mf : Measurable f}

variable (h γ κ σ n mf s p A) in
/-- **The states are a run of the algorithm** on the probability space of the method. -/
theorem run (t : ℝ) : RunG (alg J h γ κ n p₀ mf).P (pull (all_meas (J := J))) h γ κ σ s p A t p₀ (fun k o => steps (J := J) o.1.2 o.2 k)
    (states J h γ κ σ s p A t) :=
  runG_of_law all_meas (all_law p₀) h γ κ σ s p A t

variable {O : Family E} {t : ℝ} {o : ((E × E) × (ℕ → E)) × (ℕ → E)}

/-- The questions of step `i` are asked at the midpoint of the state that belongs to the answers. -/
theorem ask_state (k : ℕ) : (alg J h γ κ n p₀ mf).ask O t k o =
    (mid h (state J h γ κ o.1 ((alg J h γ κ n p₀ mf).answers O t o) (k / Fintype.card (J ⊕ J))), if k < n * Fintype.card (J ⊕ J) then 1 else 0) := by
  have e : state J h γ κ o.1 ((alg J h γ κ n p₀ mf).hist O t k o) (k / Fintype.card (J ⊕ J)) =
      state J h γ κ o.1 ((alg J h γ κ n p₀ mf).answers O t o) (k / Fintype.card (J ⊕ J)) := state_congr _ fun j hj =>
    (congrFun ((alg J h γ κ n p₀ mf).hist_eq O t k o) j).trans (if_pos (hj.trans_le (Nat.div_mul_le_self _ _)))
  rw [← e]; rfl

section oracle
variable (es : O.s = s) (ep : O.v = p) (eA : ∀ x, O.A x = σ • A x)
include es ep eA

/-- **The states that the method computes from its answers are the states of the run.** -/
theorem state_eq {i : ℕ} (hi : i ≤ n) : state J h γ κ o.1 ((alg J h γ κ n p₀ mf).answers O t o) i = states J h γ κ σ s p A t i o := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have ih := ih (Nat.le_of_succ_le hi)
    have a : ∀ l : J ⊕ J, (alg J h γ κ n p₀ mf).answers O t o (pos i l) = s (mid h (states J h γ κ σ s p A t i o)) -
        t • p (mid h (states J h γ κ σ s p A t i o)) + σ • A (mid h (states J h γ κ σ s p A t i o)) (o.2 (pos i l)) := fun l => by
      have k : (alg J h γ κ n p₀ mf).answers O t o (pos i l) = O.ans t ((alg J h γ κ n p₀ mf).ask O t (pos i l) o) (o.2 (pos i l)) := rfl
      rw [k, ask_state, pos_div, ih, if_pos ((pos_lt i l).trans_le (Nat.mul_le_mul_right _ hi)), Family.ans, if_neg one_ne_zero, es, ep, eA]
      simp
    have b : states J h γ κ σ s p A t (i + 1) o = gmove h γ κ σ s p A t (states J h γ κ σ s p A t i o) (steps o.1.2 o.2 i) := rfl
    rw [b, gmove_mid]
    simp only [state, ih, a]
    rfl

theorem ask_run {k : ℕ} (hk : k < n * Fintype.card (J ⊕ J)) :
    (alg J h γ κ n p₀ mf).ask O t k o = (mid h (states J h γ κ σ s p A t (k / Fintype.card (J ⊕ J)) o), 1) := by
  have l : k / Fintype.card (J ⊕ J) < n := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun z => by rw [z] at hk; simp at hk)).mpr hk
  rw [ask_state, state_eq es ep eA l.le, if_pos hk]

/-- The estimate is the average of `f` over the run. -/
theorem est_eq : (alg J h γ κ n p₀ mf).est ((alg J h γ κ n p₀ mf).record O t o) = (∑ i ∈ range n, f (states J h γ κ σ s p A t (i + 1) o).1) / n := by
  have e : (alg J h γ κ n p₀ mf).est ((alg J h γ κ n p₀ mf).record O t o) =
      (∑ i ∈ range n, f (state J h γ κ o.1 ((alg J h γ κ n p₀ mf).answers O t o) (i + 1)).1) / n := rfl
  rw [e]
  exact congrArg (· / (n : ℝ)) (sum_congr rfl fun i hi => congrArg (fun z => f z.1) (state_eq es ep eA (mem_range.mp hi)))

/-- **The mean squared error of the method** is that of the average of `f` over the run. -/
theorem mse_eq (y : ℝ) : (alg J h γ κ n p₀ mf).mse O t y =
    ∫⁻ o, ENNReal.ofReal (((∑ i ∈ range n, f (states J h γ κ σ s p A t (i + 1) o).1) / n - y) ^ 2) ∂(alg J h γ κ n p₀ mf).P :=
  lintegral_congr fun o => congrArg (fun x => ENNReal.ofReal ((x - y) ^ 2)) (est_eq es ep eA)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] es ep eA in
/-- A sum over blocks of the length `B`. -/
theorem sum_blocks {B : ℕ} (F : ℕ → ℝ≥0∞) (n : ℕ) : ∑ k ∈ range (n * B), F (k / B) = B * ∑ i ∈ range n, F i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_mul, Nat.one_mul, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    rw [sum_congr rfl fun x hx => by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt (mem_range.mp hx)), Nat.div_eq_of_lt (mem_range.mp hx), Nat.zero_add]]
    simp

/-- **The sums `∑ b_k g(x_k)` of the method** are `B` times the sum of `g` over the midpoints of the `n` steps. -/
theorem used_eq (g : E → ℝ) : (alg J h γ κ n p₀ mf).used O g t o =
    Fintype.card (J ⊕ J) * ∑ i ∈ range n, ENNReal.ofReal (g (mid h (states J h γ κ σ s p A t i o))) := by
  have e : (alg J h γ κ n p₀ mf).used O g t o =
      ∑' k, (((alg J h γ κ n p₀ mf).ask O t k o).2 : ℝ≥0∞) * ENNReal.ofReal (g ((alg J h γ κ n p₀ mf).ask O t k o).1) := rfl
  rw [← sum_blocks fun i => ENNReal.ofReal (g (mid h (states J h γ κ σ s p A t i o))), e,
    tsum_eq_sum (s := range (n * Fintype.card (J ⊕ J))) fun k hk => by rw [ask_state, if_neg (by simpa using hk)]; simp]
  refine sum_congr rfl fun k hk => ?_
  rw [ask_run es ep eA (mem_range.mp hk)]
  simp

end oracle

end RTS.LamMeth
