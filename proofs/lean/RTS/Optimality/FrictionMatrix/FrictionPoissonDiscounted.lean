import RTS.Optimality.FrictionMatrix.FrictionPoissonDerivatives

/-!
# The Poisson equation for a friction matrix, part 3: discounted sums (paper: `thm:friction-matrix`)

With the step `h = 1 / n`, the expectation `T` after one step and the discount factor `qn n = 1 - h²`, the discounted sum is
`Ph n = ∑_{m < n³} h (1 - h²)^m T^m g`, and `ps n = Ph n - Ph n (0)`.
* `split`: `ps n = (1 - h²)^j T^j (ps n) + rs n j`, where the remainder `rs n j` has the first `j` and the last `j` terms of the sum and a
  constant. By `rs_bound` it is at most `j h C exp (θ V)` together with its derivatives.
* `step_eq`: `n (T (ps n) - ps n) = h T (ps n) + h Ph n (0) - g + (1 - h²)^(n³) T^(n³) g`. The last term vanishes as `n → ∞`.
The bounds for `ps n` and its derivatives by the size of `ps n` relative to `exp (θ₀ V)` are in `FripSize`.
-/

open Real Finset Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ContDiff

namespace RTS.FripSum

open DerivNorm StepExpansion FricDefs FripOp FripUnif
open Schedules (Gr)

section factor

/-- The discount factor for the step `1 / n`. -/
noncomputable def qn (n : ℕ) : ℝ := 1 - (1 / (n : ℝ)) ^ 2

theorem qn_mem {n : ℕ} (n0 : 0 < n) : 0 ≤ qn n ∧ qn n ≤ 1 := by
  have a : (1 : ℝ) ≤ n := by exact_mod_cast n0
  have b : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact a
  have d : 0 ≤ 1 / (n : ℝ) := by positivity
  have e : (1 / (n : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ d b
  constructor
  · rw [qn]; linarith
  · rw [qn]; linarith [sq_nonneg (1 / (n : ℝ))]

/-- The total weight is at most `n`. -/
theorem weight {n : ℕ} (n0 : 0 < n) (M : ℕ) : ∑ m ∈ range M, 1 / (n : ℝ) * qn n ^ m ≤ n := by
  have a : (0 : ℝ) < n := by exact_mod_cast n0
  have e := mul_neg_geom_sum (qn n) M
  have p := pow_nonneg (qn_mem n0).1 M
  rw [← mul_sum]
  have r : 1 - qn n = (1 / (n : ℝ)) ^ 2 := by rw [qn]; ring
  rw [r] at e
  have : 1 / (n : ℝ) * ∑ m ∈ range M, qn n ^ m = n * ((1 / (n : ℝ)) ^ 2 * ∑ m ∈ range M, qn n ^ m) := by field_simp
  rw [this, e]
  exact mul_le_of_le_one_right a.le (by linarith)

/-- The loss of weight in `j` steps. -/
theorem loss {n : ℕ} (n0 : 0 < n) (j : ℕ) : 0 ≤ 1 - qn n ^ j ∧ (1 - qn n ^ j) * n ≤ j / n := by
  have a : (0 : ℝ) < n := by exact_mod_cast n0
  obtain ⟨q0, q1⟩ := qn_mem n0
  have e := mul_neg_geom_sum (qn n) j
  have r : 1 - qn n = (1 / (n : ℝ)) ^ 2 := by rw [qn]; ring
  have l : ∑ i ∈ range j, qn n ^ i ≤ j := by
    simpa using sum_le_card_nsmul (range j) (fun i => qn n ^ i) 1 fun i _ => pow_le_one₀ q0 q1
  refine ⟨by linarith [pow_le_one₀ q0 q1 (n := j)], ?_⟩
  rw [← e, r]
  calc _ = (∑ i ∈ range j, qn n ^ i) / n := by field_simp
    _ ≤ _ := by gcongr

/-- The weight after the time `n²` vanishes. -/
theorem late : Tendsto (fun n : ℕ => qn n ^ n ^ 3) atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℕ => exp (-(n : ℝ))) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ t
  · filter_upwards [eventually_ge_atTop 1] with n hn using pow_nonneg (qn_mem hn).1 _
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have a : (0 : ℝ) < n := by exact_mod_cast hn
    have b : qn n ≤ exp (-(1 / (n : ℝ)) ^ 2) := by
      have := add_one_le_exp (-(1 / (n : ℝ)) ^ 2)
      rw [qn]; linarith
    refine (pow_le_pow_left₀ (qn_mem hn).1 b _).trans (le_of_eq ?_)
    rw [← exp_nat_mul]
    congr 1; push_cast; field_simp

end factor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {s : E → E} {Q : E → F →L[ℝ] E} {V : E × E → ℝ} {κ K c θ₀ h₀ : ℝ} {g : E × E → ℝ}

/-- The discounted sum of the expectations of `g`. -/
noncomputable def Ph (s : E → E) (Q : E → F →L[ℝ] E) (g : E × E → ℝ) (n : ℕ) (z : E × E) : ℝ :=
  ∑ m ∈ range (n ^ 3), 1 / (n : ℝ) * qn n ^ m * (Op s Q (1 / n))^[m] g z

/-- The discounted sum, normalized to vanish at the origin. -/
noncomputable def ps (s : E → E) (Q : E → F →L[ℝ] E) (g : E × E → ℝ) (n : ℕ) (z : E × E) : ℝ := Ph s Q g n z - Ph s Q g n 0

/-- The remainder after `j` steps. -/
noncomputable def rs (s : E → E) (Q : E → F →L[ℝ] E) (g : E × E → ℝ) (n j : ℕ) (z : E × E) : ℝ :=
  (∑ m ∈ range j, 1 / (n : ℝ) * qn n ^ m * (Op s Q (1 / n))^[m] g z) -
    (∑ m ∈ range j, 1 / (n : ℝ) * qn n ^ (n ^ 3 + m) * (Op s Q (1 / n))^[n ^ 3 + m] g z) - (1 - qn n ^ j) * Ph s Q g n 0

variable [MeasurableSpace E] [BorelSpace E]

/-- **The discounted sum after `j` steps.** -/
theorem split (H : Energy s Q V κ K c θ₀ h₀) (cs : Continuous s) (cQ : Continuous Q) (hg : SC V g) {n : ℕ} (b0 : (0 : ℝ) < 1 / n)
    (b1 : 1 / (n : ℝ) ≤ h₀) (j : ℕ) (z : E × E) :
    ps s Q g n z = qn n ^ j * (Op s Q (1 / n))^[j] (ps s Q g n) z + rs s Q g n j z := by
  obtain ⟨A, hA⟩ := sc_gr hg H.θ0
  have gr : ∀ m, Gr V θ₀ (A * exp (θ₀ * (K / κ))) ((Op s Q (1 / n))^[m] g) := it_gr' H cs cQ H.θ0.le le_rfl b0 b1 hA
  have g1 : ∀ m, Gr V θ₀ (|1 / (n : ℝ) * qn n ^ m| * (A * exp (θ₀ * (K / κ))))
      (fun z => 1 / (n : ℝ) * qn n ^ m * (Op s Q (1 / n))^[m] g z) := fun m => ⟨(gr m).1.const_mul _, fun z => by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left ((gr m).2 z) (abs_nonneg _)⟩
  obtain ⟨⟨B, hB⟩, e⟩ := it_sum H cs cQ H.θ0.le le_rfl b0 b1 (range (n ^ 3)) (fun m _ => ⟨_, g1 m⟩) j
  have cn : Gr V θ₀ |Ph s Q g n 0| fun _ : E × E => -Ph s Q g n 0 := ⟨measurable_const, fun z => by
    rw [abs_neg]; exact le_mul_of_one_le_right (abs_nonneg _) (one_le_exp (mul_nonneg H.θ0.le (H.nonneg z)))⟩
  have e1 : (Op s Q (1 / n))^[j] (ps s Q g n) z =
      ∑ m ∈ range (n ^ 3), 1 / (n : ℝ) * qn n ^ m * (Op s Q (1 / n))^[j + m] g z - Ph s Q g n 0 := by
    have a1 : ps s Q g n = fun z => (∑ m ∈ range (n ^ 3), 1 / (n : ℝ) * qn n ^ m * (Op s Q (1 / n))^[m] g z) + -Ph s Q g n 0 :=
      funext fun z => by rw [ps, sub_eq_add_neg, Ph]
    rw [a1, it_add H cs cQ H.θ0.le le_rfl b0 b1 hB cn, e, it_const]
    simp only [it_smul, ← Function.iterate_add_apply, ← sub_eq_add_neg]
  have e2 : ∑ m ∈ range (n ^ 3), 1 / (n : ℝ) * qn n ^ m * (Op s Q (1 / n))^[m] g z +
      ∑ m ∈ range j, 1 / (n : ℝ) * qn n ^ (n ^ 3 + m) * (Op s Q (1 / n))^[n ^ 3 + m] g z =
      ∑ m ∈ range j, 1 / (n : ℝ) * qn n ^ m * (Op s Q (1 / n))^[m] g z +
        qn n ^ j * ∑ m ∈ range (n ^ 3), 1 / (n : ℝ) * qn n ^ m * (Op s Q (1 / n))^[j + m] g z := by
    have a1 := sum_range_add (fun m => 1 / (n : ℝ) * qn n ^ m * (Op s Q (1 / n))^[m] g z) (n ^ 3) j
    have a2 := sum_range_add (fun m => 1 / (n : ℝ) * qn n ^ m * (Op s Q (1 / n))^[m] g z) j (n ^ 3)
    rw [add_comm j] at a2
    rw [← a1, a2, mul_sum]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    rw [pow_add]; ring
  rw [e1, rs, ps, Ph]
  linear_combination e2

theorem ph_smooth (hK : Keep s Q V) (hg : SC V g) (V0 : ∀ z, 0 ≤ V z) : ∃ n₁ : ℕ, 0 < n₁ ∧ ∀ n ≥ n₁, SC V (ps s Q g n) := by
  obtain ⟨n₁, n0, h⟩ := sc_it hK
  refine ⟨n₁, n0, fun n hn => ?_⟩
  have a : SC V (Ph s Q g n) := SC.sum _ V0 fun m _ => (h n hn g hg m).smul _
  have b := a.add (SC.const V0 (-Ph s Q g n 0))
  exact cast (congrArg (SC V) (funext fun z => by rw [ps, sub_eq_add_neg])) b

/-- **The size of the remainder.** -/
theorem rs_bound (H : Energy s Q V κ K c θ₀ h₀) (cs : Continuous s) (cQ : Continuous Q) (hM : Merge s Q V) (hK : Keep s Q V)
    (hg : SC V g) (k : ℕ) {θ : ℝ} (θ0 : 0 < θ) : ∃ C, 0 ≤ C ∧ ∃ n₁ : ℕ, 0 < n₁ ∧ ∀ n ≥ n₁, |Ph s Q g n 0 / n| ≤ C ∧ ∀ j,
      ContDiff ℝ ∞ (rs s Q g n j) ∧ ∀ z, dn k (rs s Q g n j) z ≤ j / n * C * exp (θ * V z) := by
  obtain ⟨C, C0, n₁, n10, h₁⟩ := uni H cs cQ hM hK hg k θ0
  obtain ⟨n₂, n20, h₂⟩ := sc_it hK
  have e00 := exp_pos (θ * V 0)
  refine ⟨C * (2 + exp (θ * V 0)), by positivity, max n₁ n₂, by omega, fun n hn => ?_⟩
  have m1 := (le_max_left _ _).trans hn
  have m2 := (le_max_right _ _).trans hn
  have n0 : 0 < n := by omega
  have nR : (0 : ℝ) < n := by exact_mod_cast n0
  obtain ⟨q0, q1⟩ := qn_mem n0
  have sm : ∀ m, ContDiff ℝ ∞ ((Op s Q (1 / n))^[m] g) := fun m => (h₂ n m2 g hg m).1
  have sz : ∀ m z, |(Op s Q (1 / n))^[m] g z| ≤ C * exp (θ * V z) := fun m z => (norm_le_dn k _ z).trans (h₁ n m1 m z)
  have p0 : |Ph s Q g n 0| ≤ n * (C * exp (θ * V 0)) := by
    rw [Ph]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun m _ => ?_).trans ((sum_mul (range (n ^ 3)) (fun m => 1 / (n : ℝ) * qn n ^ m) _).ge.trans
      (mul_le_mul_of_nonneg_right (weight n0 _) (by positivity)))
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ) * qn n ^ m)]
    exact mul_le_mul_of_nonneg_left (sz m 0) (by positivity)
  refine ⟨?_, fun j => ?_⟩
  · rw [abs_div, abs_of_pos nR, div_le_iff₀ nR]
    refine p0.trans ?_
    have : C * exp (θ * V 0) ≤ C * (2 + exp (θ * V 0)) := by gcongr; linarith
    nlinarith
  -- a partial sum
  have part : ∀ r : ℕ → ℕ, ContDiff ℝ ∞ (fun z => ∑ m ∈ range j, 1 / (n : ℝ) * qn n ^ r m * (Op s Q (1 / n))^[r m] g z) ∧
      ∀ z, dn k (fun z => ∑ m ∈ range j, 1 / (n : ℝ) * qn n ^ r m * (Op s Q (1 / n))^[r m] g z) z ≤ j / n * (C * exp (θ * V z)) := by
    intro r
    have c1 : ∀ m ∈ range j, ContDiff ℝ ∞ fun z => 1 / (n : ℝ) * qn n ^ r m * (Op s Q (1 / n))^[r m] g z := fun m _ =>
      contDiff_const.mul (sm _)
    refine ⟨ContDiff.sum c1, fun z => (dn_sum (range j) c1 k z).trans ?_⟩
    refine (sum_le_card_nsmul _ _ (1 / (n : ℝ) * (C * exp (θ * V z))) fun m _ => ?_).trans (le_of_eq ?_)
    · have := dn_smul (sm (r m)) (1 / (n : ℝ) * qn n ^ r m) k z
      simp only [smul_eq_mul] at this
      rw [this, abs_of_nonneg (by positivity)]
      have := pow_le_one₀ q0 q1 (n := r m)
      have := pow_nonneg q0 (r m)
      calc _ ≤ 1 / (n : ℝ) * 1 * (C * exp (θ * V z)) := by
            gcongr
            · exact dn_nonneg _ _ _
            · exact h₁ n m1 _ z
        _ = _ := by ring
    · rw [card_range, nsmul_eq_mul]; ring
  obtain ⟨s1, b1⟩ := part fun m => m
  obtain ⟨s2, b2⟩ := part fun m => n ^ 3 + m
  refine ⟨(s1.sub s2).sub contDiff_const, fun z => ?_⟩
  obtain ⟨l0, l1⟩ := loss n0 j
  have b3 : |(1 - qn n ^ j) * Ph s Q g n 0| ≤ j / n * (C * exp (θ * V 0)) := by
    rw [abs_mul, abs_of_nonneg l0]
    calc _ ≤ (1 - qn n ^ j) * (n * (C * exp (θ * V 0))) := by gcongr
      _ = (1 - qn n ^ j) * n * (C * exp (θ * V 0)) := by ring
      _ ≤ _ := by gcongr
  have w1 : 1 ≤ exp (θ * V z) := one_le_exp (mul_nonneg θ0.le (H.nonneg z))
  refine (dn_sub (s1.sub s2) contDiff_const k z).trans ?_
  rw [ChainPoisson.dn_const]
  refine (add_le_add ((dn_sub s1 s2 k z).trans (add_le_add (b1 z) (b2 z))) b3).trans ?_
  have : (j : ℝ) / n * (C * exp (θ * V 0)) ≤ j / n * (C * exp (θ * V 0)) * exp (θ * V z) :=
    le_mul_of_one_le_right (by positivity) w1
  nlinarith

/-- **One step of the discounted sum.** -/
theorem step_eq (H : Energy s Q V κ K c θ₀ h₀) (cs : Continuous s) (cQ : Continuous Q) (hg : SC V g) {n : ℕ} (b0 : (0 : ℝ) < 1 / n)
    (b1 : 1 / (n : ℝ) ≤ h₀) (z : E × E) : n * (Op s Q (1 / n) (ps s Q g n) z - ps s Q g n z) =
      1 / (n : ℝ) * Op s Q (1 / n) (ps s Q g n) z + Ph s Q g n 0 / n - g z + qn n ^ n ^ 3 * (Op s Q (1 / n))^[n ^ 3] g z := by
  have n0 : (0 : ℝ) < n := one_div_pos.mp b0
  have e := split H cs cQ hg b0 b1 1 z
  rw [Function.iterate_one, rs] at e
  simp only [range_one, sum_singleton, pow_zero, pow_one, add_zero, Function.iterate_zero, id_eq, mul_one] at e
  have r : 1 - qn n = (1 / (n : ℝ)) ^ 2 := by rw [qn]; ring
  have r' : qn n = 1 - (1 / (n : ℝ)) ^ 2 := rfl
  rw [r] at e
  generalize (Op s Q (1 / n))^[n ^ 3] g z = u at e ⊢
  generalize Op s Q (1 / n) (ps s Q g n) z = t at e ⊢
  generalize qn n ^ n ^ 3 = p at e ⊢
  rw [e, r']
  field_simp
  ring

end RTS.FripSum
