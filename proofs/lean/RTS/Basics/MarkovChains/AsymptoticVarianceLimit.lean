import RTS.Basics.MarkovChains.ReversibleChains

/-!
# The asymptotic variance of a reversible chain exists (paper: `prop:s-batch-test`, part (ii))

Let `c k` be the autocovariances of a square integrable function `f` along a stationary reversible chain with the operator `P`. Then
`c (2 j) = |P^j f|²` does not increase in `j`, and `c (2 j) + c (2 j + 1) = ⟪P^j f, (1 + P) P^j f⟫ ≥ 0`. So the partial sums of the
autocovariances increase along the odd times, and `Var (f(X₀) + ⋯ + f(X_{n-1})) / n` converges to a number or tends to infinity
(`chain_limit`). Reversibility matters here: the averages need no assumption on the rate at which the chain forgets its start.
-/

open Filter Topology Finset MeasureTheory ProbabilityTheory

local notation "⟪" x ", " y "⟫" => inner ℝ x y

namespace RTS.VarianceLimit

open SquaredJump

/-- The averages of a sequence that tends to infinity tend to infinity. -/
theorem cesaro_atTop {u : ℕ → ℝ} (h : Tendsto u atTop atTop) : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, u i) atTop atTop := by
  refine tendsto_atTop.mpr fun M => ?_
  have l : Tendsto (fun n => min (u n) (M + 1)) atTop (𝓝 (M + 1)) :=
    tendsto_const_nhds.congr' ((h.eventually_ge_atTop (M + 1)).mono fun n hn => (min_eq_right hn).symm)
  filter_upwards [l.cesaro.eventually (lt_mem_nhds (by linarith : M < M + 1))] with n hn
  exact hn.le.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => min_le_left _ _) (by positivity))

/-- **Averages of autocovariances.** Let the even terms of `c` be nonnegative and nonincreasing, and let `c (2 j) + c (2 j + 1)` be
nonnegative. Then the variance of the sums divided by their length has a limit, which may be infinite. -/
theorem limit_of_pairs {c : ℕ → ℝ} (e0 : ∀ j, 0 ≤ c (2 * j)) (em : Antitone fun j => c (2 * j))
    (d0 : ∀ j, 0 ≤ c (2 * j) + c (2 * j + 1)) (cb : ∀ k, |c k| ≤ c 0) :
    Tendsto (fun n : ℕ => varSum c n / n) atTop atTop ∨ ∃ l, Tendsto (fun n : ℕ => varSum c n / n) atTop (𝓝 l) := by
  have inc : ∀ m, incr c (m + 1) = incr c m + 2 * c (m + 1) := fun m => by rw [incr, sum_range_succ]; simp [incr]
  have inc0 : incr c 0 = c 0 := by simp [incr]; ring
  -- the increments at odd times add up nonnegative pairs
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, S = fun j => incr c (2 * j + 1) := ⟨_, rfl⟩
  have Sm : Monotone S := monotone_nat_of_le_succ fun j => by
    rw [hS]; change incr c (2 * j + 1) ≤ incr c (2 * j + 1 + 1 + 1)
    have := d0 (j + 1)
    rw [inc (2 * j + 1 + 1), inc (2 * j + 1)]; rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring] at this; linarith
  -- the averages of two increments in a row
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, u = fun m => incr c m + c (m + 1) := ⟨_, rfl⟩
  have u0 : ∀ j, u (2 * j) = S j - c (2 * j + 1) := fun j => by rw [hu, hS]; simp only [inc]; ring
  have u1 : ∀ j, u (2 * j + 1) = S j + c (2 * (j + 1)) := fun j => by rw [hu, hS]; rfl
  have hsum : ∀ n, varSum c n = ∑ m ∈ range n, u m - ∑ m ∈ range n, c (m + 1) := fun n => by
    rw [varSum_eq, ← sum_sub_distrib]; exact sum_congr rfl fun m _ => by rw [hu]; ring
  rcases tendsto_atTop_of_monotone Sm with hinf | ⟨s, hs⟩
  · left
    have ut : Tendsto u atTop atTop := by
      have t := tendsto_atTop_add_const_right _ (-c 0) (hinf.comp (Nat.tendsto_div_const_atTop two_ne_zero))
      refine tendsto_atTop_mono (fun m => ?_) t
      rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
      · have := (abs_le.mp (cb (2 * j + 1))).2
        simp only [Function.comp, u0, Nat.mul_div_cancel_left j two_pos]; linarith
      · have := (abs_le.mp (cb (2 * (j + 1)))).1
        simp only [Function.comp, u1, show (2 * j + 1) / 2 = j by omega]; linarith
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-c 0) (cesaro_atTop ut))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have b : ∑ m ∈ range n, c (m + 1) ≤ n * c 0 := by
      simpa using sum_le_card_nsmul (range n) _ (c 0) fun m _ => (abs_le.mp (cb (m + 1))).2
    rw [hsum, le_div_iff₀ n0, add_mul, mul_right_comm, inv_mul_cancel₀ n0.ne']; linarith
  · right
    obtain ⟨l, hl⟩ : ∃ l, Tendsto (fun j => c (2 * j)) atTop (𝓝 l) :=
      ⟨_, tendsto_atTop_ciInf em ⟨0, by rintro _ ⟨j, rfl⟩; exact e0 j⟩⟩
    have hd : Tendsto (fun j => c (2 * (j + 1)) + c (2 * (j + 1) + 1)) atTop (𝓝 0) := by
      have := ((hs.comp (tendsto_add_atTop_nat 1)).sub hs).div_const 2
      rw [sub_self, zero_div] at this
      refine this.congr fun j => ?_
      simp only [Function.comp, hS]
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, inc (2 * j + 1 + 1), inc (2 * j + 1), show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
      ring
    have h1 : Tendsto (fun j => u (2 * j)) atTop (𝓝 (s + l)) := by
      have ho : Tendsto (fun j => c (2 * j + 1)) atTop (𝓝 (-l)) := by
        rw [← tendsto_add_atTop_iff_nat 1]
        have := hd.sub (hl.comp (tendsto_add_atTop_nat 1))
        rw [zero_sub] at this
        exact this.congr fun j => by simp only [Function.comp]; ring
      have := hs.sub ho
      rw [sub_neg_eq_add] at this
      exact this.congr fun j => (u0 j).symm
    have h2 : Tendsto (fun j => u (2 * j + 1)) atTop (𝓝 (s + l)) :=
      (hs.add (hl.comp (tendsto_add_atTop_nat 1))).congr fun j => (u1 j).symm
    have ut : Tendsto u atTop (𝓝 (s + l)) := by
      refine tendsto_def.mpr fun V hV => ?_
      obtain ⟨N1, H1⟩ := eventually_atTop.mp (h1.eventually hV)
      obtain ⟨N2, H2⟩ := eventually_atTop.mp (h2.eventually hV)
      refine mem_atTop_sets.mpr ⟨2 * (N1 + N2), fun m hm => ?_⟩
      rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
      · exact H1 j (by omega)
      · exact H2 j (by omega)
    have tel : ∀ n, ∑ m ∈ range n, c (m + 1) = (u n - c (n + 1) - c 0) / 2 := fun n => by
      have : ∑ m ∈ range n, 2 * c (m + 1) = incr c n - incr c 0 := by
        rw [← sum_range_sub]; exact sum_congr rfl fun m _ => by rw [inc]; ring
      rw [← mul_sum, inc0] at this
      rw [hu]; linarith
    have z : Tendsto (fun n : ℕ => (∑ m ∈ range n, c (m + 1)) / n) atTop (𝓝 0) := by
      obtain ⟨K, hK⟩ := ut.abs.bddAbove_range
      refine squeeze_zero_norm (a := fun n : ℕ => ((K + 2 * c 0) / 2) / n) (fun n => ?_)
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [norm_div, Real.norm_natCast, tel, Real.norm_eq_abs]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      have a1 := abs_le.mp (hK ⟨n, rfl⟩)
      have a2 := abs_le.mp (cb (n + 1))
      have a3 := (abs_nonneg _).trans (cb 0)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨s + l, ?_⟩
    have := ut.cesaro.sub z
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    rw [hsum]; ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : H →L[ℝ] H}

/-- **The asymptotic variance of a reversible chain exists**, as a number or as infinity. -/
theorem limit_exists (hsym : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (f : H) :
    Tendsto (fun n : ℕ => varSum (fun k => ⟪f, (P ^ k) f⟫) n / n) atTop atTop ∨
      ∃ l, Tendsto (fun n : ℕ => varSum (fun k => ⟪f, (P ^ k) f⟫) n / n) atTop (𝓝 l) := by
  have sy : ∀ (j : ℕ) (x y : H), ⟪(P ^ j) x, y⟫ = ⟪x, (P ^ j) y⟫ := fun j => by
    induction j with
    | zero => simp
    | succ j ih => intro x y; rw [show (P ^ (j + 1)) y = (P ^ j) (P y) by rw [pow_succ]; rfl, pow_succ']; exact (hsym _ _).trans (ih _ _)
  have e : ∀ j : ℕ, ⟪f, (P ^ (2 * j)) f⟫ = ‖(P ^ j) f‖ ^ 2 := fun j => by
    rw [two_mul, pow_add]; change ⟪f, (P ^ j) ((P ^ j) f)⟫ = _
    rw [← sy, real_inner_self_eq_norm_sq]
  have o : ∀ j : ℕ, ⟪f, (P ^ (2 * j + 1)) f⟫ = ⟪(P ^ j) f, P ((P ^ j) f)⟫ := fun j => by
    rw [show 2 * j + 1 = j + (1 + j) by ring, pow_add, pow_add, pow_one]; exact (sy _ _ _).symm
  have cs : ∀ x : H, |⟪x, P x⟫| ≤ ‖x‖ ^ 2 := fun x =>
    (abs_real_inner_le_norm _ _).trans (by rw [sq]; exact mul_le_mul_of_nonneg_left (hP x) (norm_nonneg _))
  refine limit_of_pairs (fun j => ?_) (antitone_nat_of_succ_le fun j => ?_) (fun j => ?_) fun k => ?_
  · rw [e]; positivity
  · rw [e, e, pow_succ' P]; exact pow_le_pow_left₀ (norm_nonneg _) (hP _) 2
  · rw [e, o]; linarith [(abs_le.mp (cs ((P ^ j) f))).1]
  · refine (abs_real_inner_le_norm _ _).trans ?_
    rw [pow_zero, show (1 : H →L[ℝ] H) f = f from rfl, real_inner_self_eq_norm_sq, sq]
    exact mul_le_mul_of_nonneg_left (norm_pow_le hP k f) (norm_nonneg _)

/-- **The asymptotic variance exists for every stationary reversible chain** and every function with a second moment: the variance of
the sum of `n` values, divided by `n`, tends to infinity or to a number. -/
theorem chain_limit {X : Type*} [MeasurableSpace X] {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] {ℱ : Filtration ℕ m0} {x : ℕ → Ω → X}
    (C : ReversibleChain.Chain Q ℱ P π x) (hr : P.IsReversible π) {f : X → ℝ} (hf : MemLp f 2 π) :
    Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, f (x k ω); Q] / n) atTop atTop ∨
      ∃ l, Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, f (x k ω); Q] / n) atTop (𝓝 l) := by
  simp only [C.var_sum hr.invariant hf]
  exact limit_exists (fun a b => ReversibleChain.op_symm hr.invariant hr a b) (ReversibleChain.norm_op hr.invariant) _

end RTS.VarianceLimit
