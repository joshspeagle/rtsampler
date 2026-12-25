import RTS.Optimality.FrictionMatrix.FrictionPoissonExpectation

/-!
# The Poisson equation for a friction matrix, part 2: derivatives of the expectation at all times (paper: `thm:friction-matrix`)

`uni`: for a smooth `g` of slow growth, the derivatives of the expectation of `g` after `m` steps of size `1 / n` are bounded by
`C exp (θ V)`, with one constant for all `m` and all large `n`. Up to the time `k` this is `Keep`. At a later time the last `k` units of
time smooth the function (`Merge`), and the size of the function itself is bounded uniformly in time by the energy.
`absorb`: a bound that improves by the factor `1/2` whenever it is used gives a bound without the factor.
-/

open Real Finset Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ContDiff

namespace RTS.FripUnif

open DerivNorm StepExpansion FricDefs FripOp
open Schedules (Gr)

/-- If every bound `A w` of `f` gives the bound `(B + A / 2) w`, then `f ≤ 2 B w`. -/
theorem absorb {X : Type*} {f w : X → ℝ} {B : ℝ} (hA : ∃ A, ∀ x, f x ≤ A * w x)
    (h : ∀ A, (∀ x, f x ≤ A * w x) → ∀ x, f x ≤ (B + A / 2) * w x) (x : X) : f x ≤ 2 * B * w x := by
  obtain ⟨A, hA⟩ := hA
  have key : ∀ n : ℕ, ∀ x, f x ≤ (2 * B + (A - 2 * B) * (1 / 2) ^ n) * w x := by
    intro n
    induction n with
    | zero => intro x; simpa using hA x
    | succ n ih =>
      intro x
      refine (h _ ih x).trans (le_of_eq ?_)
      ring
  have t : Tendsto (fun n : ℕ => (2 * B + (A - 2 * B) * (1 / 2 : ℝ) ^ n) * w x) atTop (𝓝 ((2 * B + (A - 2 * B) * 0) * w x)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).const_add _).mul_const _
  have := ge_of_tendsto' t fun n => key n x
  simpa using this

theorem half {C : ℝ} (C0 : 0 ≤ C) : ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, C / √(n : ℝ) ≤ 1 / 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * C) ^ 2)
  refine ⟨N + 1, by omega, fun n hn => ?_⟩
  have a : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have b : 2 * C ≤ √n := Real.le_sqrt_of_sq_le (by linarith)
  rw [div_le_iff₀ (sqrt_pos.mpr n0)]; linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {s : E → E} {Q : E → F →L[ℝ] E} {V : E × E → ℝ} {κ K c θ₀ h₀ : ℝ}

/-- The step `1 / n` is allowed for large `n`. -/
theorem small (H : Energy s Q V κ K c θ₀ h₀) : ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, (0 : ℝ) < 1 / n ∧ 1 / (n : ℝ) ≤ h₀ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / h₀)
  refine ⟨N + 1, by omega, fun n hn => ?_⟩
  have h0 := H.h0
  have a : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) N]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ n0]
  rw [div_lt_iff₀ h0] at hN
  nlinarith

variable [MeasurableSpace E] [BorelSpace E]

/-- **Bounds at all times.** The derivatives of the expectation of `g` after `m` steps of size `1 / n` have one bound for all `m` and all
large `n`. -/
theorem uni (H : Energy s Q V κ K c θ₀ h₀) (cs : Continuous s) (cQ : Continuous Q) (hM : Merge s Q V) (hK : Keep s Q V)
    {g : E × E → ℝ} (hg : SC V g) (k : ℕ) {θ : ℝ} (θ0 : 0 < θ) : ∃ C, 0 ≤ C ∧ ∃ n₁ : ℕ, 0 < n₁ ∧ ∀ n ≥ n₁, ∀ m z,
      dn k ((Op s Q (1 / n))^[m] g) z ≤ C * exp (θ * V z) := by
  obtain ⟨θM, M0, hM⟩ := hM (k + 1)
  obtain ⟨θK, K0, hK'⟩ := hK (k + 1)
  obtain ⟨t, ht⟩ : ∃ t, t = min (min θ θ₀) (min θM θK) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; exact lt_min (lt_min θ0 H.θ0) (lt_min M0 K0)
  have t1 : t ≤ θ := by rw [ht]; exact (min_le_left _ _).trans (min_le_left _ _)
  have t2 : t ≤ θ₀ := by rw [ht]; exact (min_le_left _ _).trans (min_le_right _ _)
  have t3 : t ≤ θM := by rw [ht]; exact (min_le_right _ _).trans (min_le_left _ _)
  have t4 : t ≤ θK := by rw [ht]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C₁, C10, n₁, n10, h₁⟩ := hM t t0 t3
  obtain ⟨C₂, C20, n₂, n20, h₂⟩ := hK' t t0 t4 (k + 1)
  obtain ⟨n₃, n30, h₃⟩ := sc_it hK
  obtain ⟨n₄, n40, h₄⟩ := small H
  obtain ⟨n₅, n50, h₅⟩ := half C10
  obtain ⟨A, A0, hA⟩ := sc_dn hg (k + 1) t0
  have gr : Gr V t A g := ⟨hg.1.continuous.measurable, fun z => (norm_le_dn (k + 1) g z).trans (hA z)⟩
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, A₀ = A * exp (t * (K / κ)) := ⟨_, rfl⟩
  have A₀0 : 0 ≤ A₀ := by rw [hA₀]; positivity
  refine ⟨C₂ * A + 2 * (C₁ * A₀), by positivity, max (max n₁ n₂) (max n₃ (max n₄ n₅)), by omega, fun n hn m z => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨⟨m1, m2⟩, m3, m4, m5⟩ := hn
  obtain ⟨b0, b1⟩ := h₄ n m4
  have n0 : 0 < n := by omega
  have key : ∀ m z, dn (k + 1) ((Op s Q (1 / n))^[m] g) z ≤ (C₂ * A + 2 * (C₁ * A₀)) * exp (t * V z) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro z
      have e0 := exp_pos (t * V z)
      by_cases hm : m ≤ (k + 1) * n
      · refine ((h₂ n m2 m hm g hg A hA).2 z).trans (mul_le_mul_of_nonneg_right ?_ e0.le)
        have := mul_nonneg C10 A₀0
        linarith
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hm)
        rw [Function.iterate_add_apply]
        have lt : m' < (k + 1) * n + m' := by
          have : 0 < (k + 1) * n := by positivity
          omega
        refine (h₁ n m1 _ (h₃ n m3 g hg m') A₀ _ (fun z => ?_) (ih m' lt) z).trans ?_
        · rw [hA₀]; exact (it_gr' H cs cQ t0.le t2 b0 b1 gr m').2 z
        · refine mul_le_mul_of_nonneg_right ?_ e0.le
          obtain ⟨C, hC⟩ : ∃ C, C = C₂ * A + 2 * (C₁ * A₀) := ⟨_, rfl⟩
          have C0 : 0 ≤ C := by rw [hC]; positivity
          have := h₅ n m5
          rw [← hC]
          calc C₁ * (A₀ + C / √n) = C₁ * A₀ + C * (C₁ / √n) := by ring
            _ ≤ C₁ * A₀ + C * (1 / 2) := by gcongr
            _ ≤ C := by rw [hC]; nlinarith [mul_nonneg C20 A0]
  refine (dn_mono (Nat.le_succ k) _ z).trans ((key m z).trans ?_)
  have := H.nonneg z
  gcongr

end RTS.FripUnif
