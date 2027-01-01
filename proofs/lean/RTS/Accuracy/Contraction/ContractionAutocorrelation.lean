import RTS.Accuracy.Contraction.MiniBatchConvergence

/-!
# The autocorrelation time of the mini-batch chain (paper: `thm:contraction`(ii))

`acov` is the autocovariance of an observable. `iat` bounds the sum of the autocorrelations. The size of the space enters through a
logarithm only.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RateEss

open RateForm RateTarget RatePair RateEnergy RateKernel RateDrift RateTransport RateStationary RateMixing RateLaw RandomStep

section moments

variable {Z : Type*} [MeasurableSpace Z] {a : Measure Z} [IsProbabilityMeasure a]

theorem sq_int {X : Z → ℝ} (hX : MemLp X 2 a) : (∫ x, X x ∂a) ^ 2 ≤ ∫ x, X x ^ 2 ∂a := by
  have h := variance_nonneg X a
  rw [variance_eq_sub hX] at h
  have : ∫ x, (X ^ 2) x ∂a = ∫ x, X x ^ 2 ∂a := rfl
  linarith

theorem memLp_of_lint {X : Z → ℝ} (mX : Measurable X) (h : ∫⁻ x, ENNReal.ofReal (X x ^ 2) ∂a ≠ ⊤) : MemLp X 2 a := by
  refine (memLp_two_iff_integrable_sq mX.aestronglyMeasurable).mpr ⟨(mX.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg _)]
  exact h.lt_top

/-- Jensen's inequality for the square, without a moment condition. -/
theorem jens {X : Z → ℝ} (mX : Measurable X) : ENNReal.ofReal ((∫ x, X x ∂a) ^ 2) ≤ ∫⁻ x, ENNReal.ofReal (X x ^ 2) ∂a := by
  by_cases h : ∫⁻ x, ENNReal.ofReal (X x ^ 2) ∂a = ⊤
  · rw [h]; exact le_top
  · have m := memLp_of_lint mX h
    rw [← ofReal_integral_eq_lintegral_ofReal m.integrable_sq (.of_forall fun x => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (sq_int m)

omit [IsProbabilityMeasure a] in
theorem int3 {u v w : Z → ℝ} (hu : Integrable u a) (hv : Integrable v a) (hw : Integrable w a) :
    ∫ x, (u x + v x + w x) ∂a = ∫ x, u x ∂a + ∫ x, v x ∂a + ∫ x, w x ∂a := by
  have e1 : ∫ x, (u x + v x + w x) ∂a = ∫ x, (u x + v x) ∂a + ∫ x, w x ∂a := integral_add (hu.add hv) hw
  have e2 : ∫ x, (u x + v x) ∂a = ∫ x, u x ∂a + ∫ x, v x ∂a := integral_add hu hv
  rw [e1, e2]

/-- The Cauchy–Schwarz inequality for two square integrable functions. -/
theorem cs2 {X Y : Z → ℝ} (hX : MemLp X 2 a) (hY : MemLp Y 2 a) : (∫ x, X x * Y x ∂a) ^ 2 ≤ (∫ x, X x ^ 2 ∂a) * ∫ x, Y x ^ 2 ∂a := by
  have iXY : Integrable (fun x => X x * Y x) a := hX.integrable_mul hY
  have q : ∀ t : ℝ, 0 ≤ (∫ x, X x ^ 2 ∂a) * (t * t) + (2 * ∫ x, X x * Y x ∂a) * t + ∫ x, Y x ^ 2 ∂a := fun t => by
    have e : ∫ x, (t * X x + Y x) ^ 2 ∂a = (∫ x, X x ^ 2 ∂a) * (t * t) + (2 * ∫ x, X x * Y x ∂a) * t + ∫ x, Y x ^ 2 ∂a := by
      have e1 : ∀ x, (t * X x + Y x) ^ 2 = (t * t * X x ^ 2 + 2 * t * (X x * Y x)) + Y x ^ 2 := fun x => by ring
      simp only [e1]
      rw [int3 (hX.integrable_sq.const_mul _) (iXY.const_mul _) hY.integrable_sq, integral_const_mul, integral_const_mul]
      ring
    rw [← e]; exact integral_nonneg fun x => sq_nonneg _
  have d := discrim_le_zero q
  unfold discrim at d
  nlinarith

/-- The mean square difference of two independent copies is twice the variance. -/
theorem two_copies {X : Z → ℝ} (hX : MemLp X 2 a) :
    Integrable (fun p : Z × Z => (X p.1 - X p.2) ^ 2) (a.prod a) ∧
      ∫ p, (X p.1 - X p.2) ^ 2 ∂(a.prod a) = 2 * ∫ x, (X x - ∫ w, X w ∂a) ^ 2 ∂a := by
  have i1 : Integrable X a := hX.integrable (by norm_num)
  have j1 : Integrable (fun p : Z × Z => X p.1 ^ 2) (a.prod a) := hX.integrable_sq.comp_fst a
  have j2 : Integrable (fun p : Z × Z => X p.2 ^ 2) (a.prod a) := hX.integrable_sq.comp_snd a
  have j3 : Integrable (fun p : Z × Z => X p.1 * X p.2) (a.prod a) := i1.mul_prod i1
  have e1 : ∀ p : Z × Z, (X p.1 - X p.2) ^ 2 = X p.1 ^ 2 + X p.2 ^ 2 + -2 * (X p.1 * X p.2) := fun p => by ring
  have k1 : ∫ p : Z × Z, X p.1 ^ 2 ∂(a.prod a) = ∫ x, X x ^ 2 ∂a := by
    rw [integral_fun_fst (μ := a) (ν := a) fun x => X x ^ 2]; simp
  have k2 : ∫ p : Z × Z, X p.2 ^ 2 ∂(a.prod a) = ∫ x, X x ^ 2 ∂a := by
    rw [integral_fun_snd (μ := a) (ν := a) fun x => X x ^ 2]; simp
  have k3 : ∫ p : Z × Z, X p.1 * X p.2 ∂(a.prod a) = (∫ x, X x ∂a) * ∫ x, X x ∂a := integral_prod_mul _ _
  simp only [e1]
  refine ⟨(j1.add j2).add (j3.const_mul (-2)), ?_⟩
  rw [int3 j1 j2 (j3.const_mul (-2)), integral_const_mul, k1, k2, k3]
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ w, X w ∂a := ⟨_, rfl⟩
  have e2 : ∀ x, (X x - m) ^ 2 = X x ^ 2 + -2 * m * X x + m ^ 2 := fun x => by ring
  rw [← hm]
  simp only [e2]
  rw [int3 hX.integrable_sq (i1.const_mul _) (integrable_const _), integral_const_mul, ← hm, integral_const, probReal_univ, one_smul]
  ring

end moments

section chain

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Z × Ω → Z}

/-- The mean of `f` after `k` steps. -/
noncomputable def up (P : Kernel Z Z) (f : Z → ℝ) (k : ℕ) (z : Z) : ℝ := ∫ w, f w ∂(P ^ k : Kernel Z Z) z

/-- The autocovariance of `f` at lag `k` for the chain that starts from `a`. -/
noncomputable def acov (P : Kernel Z Z) (a : Measure Z) (f : Z → ℝ) (k : ℕ) : ℝ :=
  ∫ z, (f z - ∫ w, f w ∂a) * (up P f k z - ∫ w, f w ∂a) ∂a

theorem up_meas (P : Kernel Z Z) {f : Z → ℝ} (mf : Measurable f) (k : ℕ) : Measurable (up P f k) :=
  (mf.stronglyMeasurable.integral_kernel (κ := (P ^ k : Kernel Z Z))).measurable

end chain

section sum

/-- **The sum of the autocorrelations.** The logarithm is the time that a chain needs to forget the scale of the start. -/
theorem iat {A : ℕ → ℝ} {v lm S : ℝ} (v0 : 0 < v) (l0 : 0 < lm) (l1 : lm < 1)
    (h : ∀ k, A k ^ 2 ≤ v * min v (v * (S * (1 - lm) ^ k))) (N : ℕ) :
    1 + 2 * ∑ k ∈ range N, |A (k + 1)| / v ≤ 3 + 4 / lm + 2 / lm * max 0 (log S) := by
  obtain ⟨q, hq⟩ : ∃ q, q = √(1 - lm) := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have q2 : q ^ 2 = 1 - lm := by rw [hq, Real.sq_sqrt (by linarith)]
  have q1 : q < 1 := by nlinarith
  obtain ⟨k₀, hk⟩ : ∃ k₀ : ℕ, k₀ = ⌈max 0 (log S) / lm⌉₊ := ⟨_, rfl⟩
  have m0 : 0 ≤ max 0 (log S) := le_max_left _ _
  have k1 : max 0 (log S) / lm ≤ k₀ := by rw [hk]; exact Nat.le_ceil _
  have k2 : (k₀ : ℝ) ≤ max 0 (log S) / lm + 1 := by rw [hk]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have sk : S * (1 - lm) ^ k₀ ≤ 1 := by
    rcases le_or_gt S 0 with s | s
    · have : 0 ≤ (1 - lm) ^ k₀ := pow_nonneg (by linarith) _
      nlinarith
    · have e1 : (1 - lm) ^ k₀ ≤ exp (-(lm * k₀)) := by
        calc (1 - lm) ^ k₀ ≤ exp (-lm) ^ k₀ := by
              have := add_one_le_exp (-lm)
              exact pow_le_pow_left₀ (by linarith) (by linarith) _
          _ = _ := by rw [← exp_nat_mul]; congr 1; ring
      have e2 : log S ≤ lm * k₀ := by
        rw [div_le_iff₀ l0] at k1
        linarith [le_max_right 0 (log S)]
      calc S * (1 - lm) ^ k₀ ≤ S * exp (-(lm * k₀)) := by gcongr
        _ = exp (log S) * exp (-(lm * k₀)) := by rw [exp_log s]
        _ = exp (log S - lm * k₀) := by rw [← exp_add]; congr 1
        _ ≤ 1 := by rw [exp_le_one_iff]; linarith
  have b1 : ∀ k, |A k| / v ≤ 1 := fun k => by
    rw [div_le_one v0]
    refine abs_le_of_sq_le_sq ((h k).trans ?_) v0.le
    calc v * min v (v * (S * (1 - lm) ^ k)) ≤ v * v := by gcongr; exact min_le_left _ _
      _ = v ^ 2 := by ring
  have b2 : ∀ j, |A (k₀ + j)| / v ≤ q ^ j := fun j => by
    rw [div_le_iff₀ v0]
    refine abs_le_of_sq_le_sq ((h _).trans ?_) (by positivity)
    calc v * min v (v * (S * (1 - lm) ^ (k₀ + j))) ≤ v * (v * (S * (1 - lm) ^ (k₀ + j))) := by gcongr; exact min_le_right _ _
      _ = v ^ 2 * (S * (1 - lm) ^ k₀) * (1 - lm) ^ j := by rw [pow_add]; ring
      _ ≤ v ^ 2 * 1 * (1 - lm) ^ j := by
          have : 0 ≤ (1 - lm) ^ j := pow_nonneg (by linarith) _
          gcongr
      _ = (q ^ j * v) ^ 2 := by rw [← q2]; ring
  have geo : ∀ J : ℕ, ∑ x ∈ range J, q ^ (x + 1) ≤ 2 / lm := fun J => by
    have e : (∑ x ∈ range J, q ^ (x + 1)) * (1 - q) = q - q ^ (J + 1) := by
      induction J with
      | zero => simp
      | succ J ih => rw [sum_range_succ, add_mul, ih]; ring
    have p : 0 ≤ q ^ (J + 1) := pow_nonneg q0 _
    have q3 : 0 < 1 - q := by linarith
    have : ∑ x ∈ range J, q ^ (x + 1) ≤ q / (1 - q) := by rw [le_div_iff₀ q3, e]; linarith
    refine this.trans ?_
    rw [div_le_div_iff₀ q3 l0]
    nlinarith
  have tot : ∑ k ∈ range N, |A (k + 1)| / v ≤ k₀ + 2 / lm := by
    rcases le_total N k₀ with c | c
    · have : ∑ k ∈ range N, |A (k + 1)| / v ≤ ∑ _k ∈ range N, (1 : ℝ) := sum_le_sum fun k _ => b1 _
      rw [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      have c' : (N : ℝ) ≤ k₀ := by exact_mod_cast c
      have : 0 < 2 / lm := by positivity
      linarith
    · obtain ⟨J, rfl⟩ := Nat.exists_eq_add_of_le c
      rw [sum_range_add]
      have s1 : ∑ k ∈ range k₀, |A (k + 1)| / v ≤ ∑ _k ∈ range k₀, (1 : ℝ) := sum_le_sum fun k _ => b1 _
      rw [sum_const, card_range, nsmul_eq_mul, mul_one] at s1
      have s2 : ∑ x ∈ range J, |A (k₀ + x + 1)| / v ≤ ∑ x ∈ range J, q ^ (x + 1) := sum_le_sum fun x _ => b2 (x + 1)
      linarith [geo J]
  have e3 : 4 / lm = 2 * (2 / lm) := by ring
  have e4 : 2 / lm * max 0 (log S) = 2 * (max 0 (log S) / lm) := by ring
  linarith

end sum

end RTS.RateEss
