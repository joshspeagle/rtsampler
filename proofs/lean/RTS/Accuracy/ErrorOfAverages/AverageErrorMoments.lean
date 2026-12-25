import RTS.Accuracy.ErrorOfAverages.CorrectedPoisson

/-!
# The error of an average in terms of the moments of the chain (paper: `thm:averages`)

`core` puts the pieces together for a chain with any start law. Only a bound `B` for the exponential moment of the energy along
the chain enters. The end terms of the solution `φ` and of the solution `ψ` for `g = |∇_v φ|²` are kept, since they are treated
differently for a stationary start and for a fixed start.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.TavgCore

open StepExpansion StepBias TavgChain TavgExpand
open ReversibleChain (Chain)

section norm

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}

theorem nm_sum [IsProbabilityMeasure Q] {f : ℕ → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 Q) {c : ℝ} (hc : ∀ i, nm Q (f i) ≤ c) (n : ℕ) :
    nm Q (fun ω => ∑ i ∈ range n, f i ω) ≤ n * c := by
  induction n with
  | zero => simp [nm]
  | succ n ih =>
    simp only [sum_range_succ]
    refine (nm_add (memLp_finsetSum _ fun i _ => hf i) (hf n)).trans ((add_le_add ih (hc n)).trans (le_of_eq ?_))
    push_cast; ring

/-- A slow function of the state has a second moment. -/
theorem nm_bd {X : Type*} [MeasurableSpace X] {Y : Ω → X} (mY : Measurable Y) {a V : X → ℝ} (ma : Measurable a) {θ A B : ℝ}
    (A0 : 0 ≤ A) (iW : Integrable (fun ω => exp (θ * V (Y ω))) Q) (lW : ∫ ω, exp (θ * V (Y ω)) ∂Q ≤ B)
    (ha : ∀ z, |a z| ≤ A * exp (θ / 2 * V z)) : MemLp (fun ω => a (Y ω)) 2 Q ∧ nm Q (fun ω => a (Y ω)) ≤ A * √B := by
  have p : ∀ ω, a (Y ω) ^ 2 ≤ A ^ 2 * exp (θ * V (Y ω)) := fun ω => by
    rw [← sq_abs (a (Y ω))]
    refine (pow_le_pow_left₀ (abs_nonneg _) (ha _) 2).trans (le_of_eq ?_)
    rw [mul_pow, ← exp_nat_mul]; congr 2; push_cast; ring
  have i : Integrable (fun ω => a (Y ω) ^ 2) Q := by
    refine (iW.const_mul (A ^ 2)).mono' ((ma.comp mY).pow_const 2).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact p ω
  have B0 : 0 ≤ B := (integral_nonneg fun ω => (exp_pos _).le).trans lW
  refine ⟨(memLp_two_iff_integrable_sq (ma.comp mY).aestronglyMeasurable).mpr i, nm_le (by positivity) ?_⟩
  rw [mul_pow, sq_sqrt B0]
  refine (integral_mono i (iW.const_mul (A ^ 2)) p).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left lW (sq_nonneg A)

end norm

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {V : E × E → ℝ} {h₀ : ℝ} {k : ℝ → Kernel (E × E) (E × E)}

/-- **The error of an average along a chain.** `B` bounds the exponential moment of the energy along the chain. -/
theorem core [∀ h, IsMarkovKernel (k h)] (mV : Measurable V) (hh : h₀ ≤ 1) {φ w₁ w₂ ψ g F : E × E → ℝ} {b γ c : ℝ}
    (γ0 : 0 ≤ γ) (mφ : Measurable φ) (sφ : Slow V φ) (m₁ : Measurable w₁) (s₁ : Slow V w₁) (m₂ : Measurable w₂) (s₂ : Slow V w₂)
    (mψ : Measurable ψ) (sψ : Slow V ψ) (mg : Measurable g) (sg : Slow V g) (mF : Measurable F)
    (c1 : BO V h₀ 4 fun h z => act (k h) (Phi φ w₁ w₂ h) z - Phi φ w₁ w₂ h z - h * (F z - h ^ 2 * b))
    (c2 : BO V h₀ 2 fun h z => vc (k h) (Phi φ w₁ w₂ h) z - h * (2 * γ * g z))
    (c3 : BO V h₀ 2 fun h z => act (k h) ψ z - ψ z - h * (g z - c)) {θ : ℝ} (θ0 : 0 < θ) :
    ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
      (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (p₀ : Measure (E × E)), Chain Q ℱ (k h) p₀ x → ∀ B : ℝ, 0 ≤ B →
      (∀ j, ∫⁻ ω, ENNReal.ofReal (exp (θ * V (x j ω))) ∂Q ≤ ENNReal.ofReal B) → ∀ n : ℕ, 0 < n →
      (∀ j, MemLp (fun ω => φ (x j ω)) 2 Q ∧ Integrable (fun ω => ψ (x j ω)) Q) ∧
      MemLp (fun ω => (∑ i ∈ range n, F (x (i + 1) ω)) / n) 2 Q ∧
      nm Q (fun ω => (∑ i ∈ range n, F (x (i + 1) ω)) / n) ≤ h ^ 2 * |b| + A * √B * h ^ 3 +
        (nm Q (fun ω => φ (x (n + 1) ω)) + nm Q (fun ω => φ (x 1 ω)) + A * √B * h) / (n * h) +
        √((2 * γ * c + A * B * h) / (n * h) +
          2 * γ * (∫ ω, ψ (x (n + 1) ω) ∂Q - ∫ ω, ψ (x 1 ω) ∂Q) / (n * h) ^ 2) := by
  have θ2 : 0 < θ / 2 := half_pos θ0
  obtain ⟨A₀, A₀0, hA₀⟩ := sφ _ θ2
  obtain ⟨A₁, A₁0, hA₁⟩ := s₁ _ θ2
  obtain ⟨A₁', A₁'0, hA₁'⟩ := s₂ _ θ2
  obtain ⟨A₂, A₂0, hA₂⟩ := c1 _ θ2
  obtain ⟨A₃, A₃0, hA₃⟩ := c2 _ θ0
  obtain ⟨A₄, A₄0, hA₄⟩ := c3 _ θ0
  obtain ⟨A₅, A₅0, hA₅⟩ := sψ _ θ0
  obtain ⟨A₆, A₆0, hA₆⟩ := sg _ θ0
  refine ⟨2 * (A₁ + A₁') + A₂ + (2 * γ * A₄ + A₃), by positivity, fun h h0 h1 {Ω m0} Q _ ℱ x p₀ C B B0 hB n hn => ?_⟩
  have h11 := h1.trans hh
  have mx := fun j => meas C j
  have W : ∀ j, Integrable (fun ω => exp (θ * V (x j ω))) Q ∧ ∫ ω, exp (θ * V (x j ω)) ∂Q ≤ B := fun j =>
    mean_bd (((mV.comp (mx j)).const_mul θ).exp) (fun ω => (exp_pos _).le) B0 (hB j)
  -- the corrected function
  let u := Phi φ w₁ w₂ h
  have mu : Measurable u := by
    change Measurable fun z => φ z + h * w₁ z + h ^ 2 * w₂ z
    fun_prop
  have Lφ : ∀ j, MemLp (fun ω => φ (x j ω)) 2 Q := fun j => (nm_bd (mx j) mφ A₀0 (W j).1 (W j).2 hA₀).1
  have Lw : ∀ j, MemLp (fun ω => w₁ (x j ω) + h * w₂ (x j ω)) 2 Q ∧
      nm Q (fun ω => w₁ (x j ω) + h * w₂ (x j ω)) ≤ (A₁ + A₁') * √B :=
    fun j => by
      refine nm_bd (a := fun z => w₁ z + h * w₂ z) (mx j) (by fun_prop) (by positivity) (W j).1 (W j).2 fun z => ?_
      refine (abs_add_le _ _).trans ((add_le_add (hA₁ z) (?_ : _ ≤ A₁' * exp (θ / 2 * V z))).trans (le_of_eq (by ring)))
      rw [abs_mul, abs_of_pos h0]
      exact (mul_le_of_le_one_left (abs_nonneg _) h11).trans (hA₁' z)
  have eu : ∀ j ω, u (x j ω) = φ (x j ω) + h * (w₁ (x j ω) + h * w₂ (x j ω)) := fun j ω => by simp only [u, Phi]; ring
  have Lu : ∀ j, MemLp (fun ω => u (x j ω)) 2 Q := fun j => by
    simp only [eu]; exact (Lφ j).add ((Lw j).1.const_mul h)
  have nu : ∀ j, nm Q (fun ω => u (x j ω)) ≤ nm Q (fun ω => φ (x j ω)) + (A₁ + A₁') * √B * h := fun j => by
    simp only [eu]
    refine (nm_add (Lφ j) ((Lw j).1.const_mul h)).trans (add_le_add le_rfl ?_)
    rw [nm_smul, abs_of_pos h0, mul_comm h]
    exact mul_le_mul_of_nonneg_right (Lw j).2 h0.le
  -- the remainder
  let r : E × E → ℝ := fun z => act (k h) u z - u z - h * (F z - h ^ 2 * b)
  have mr : Measurable r := by
    have : Measurable (act (k h) u) := (mu.stronglyMeasurable.integral_kernel).measurable
    exact (this.sub mu).sub ((mF.sub_const _).const_mul h)
  have Lr : ∀ j, MemLp (fun ω => r (x j ω)) 2 Q ∧ nm Q (fun ω => r (x j ω)) ≤ A₂ * h ^ 4 * √B := fun j =>
    nm_bd (mx j) mr (by positivity) (W j).1 (W j).2 (hA₂ h h0 h1)
  obtain ⟨M1, M2⟩ := mse C mu Lu h0 (F := F) (r := r) (β := h ^ 2 * b) (fun z => by simp only [r, act]; ring)
    (fun j => (Lr j).1) hn
  have iψ : ∀ j, Integrable (fun ω => ψ (x j ω)) Q := fun j =>
    ((W j).1.const_mul A₅).mono' (mψ.comp (mx j)).aestronglyMeasurable (.of_forall fun ω => (norm_eq_abs _).le.trans (hA₅ _))
  have ig : ∀ j, Integrable (fun ω => g (x j ω)) Q := fun j =>
    ((W j).1.const_mul A₆).mono' (mg.comp (mx j)).aestronglyMeasurable (.of_forall fun ω => (norm_eq_abs _).le.trans (hA₆ _))
  refine ⟨fun j => ⟨Lφ j, iψ j⟩, M1, M2.trans ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = n * h := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  -- the second moment of the martingale
  have v1 : ∀ j, ∫ ω, vc (k h) u (x j ω) ∂Q ≤ 2 * γ * (h * c + (∫ ω, ψ (x (j + 1) ω) ∂Q - ∫ ω, ψ (x j ω) ∂Q)) +
      (2 * γ * A₄ + A₃) * B * h ^ 2 := fun j => by
    have iv := (inc_sq C j mu (Lu (j + 1))).1
    have p1 := mean_le (f := fun ω => vc (k h) u (x j ω) - h * (2 * γ * g (x j ω))) (by positivity : 0 ≤ A₃ * h ^ 2)
      (W j).1 (W j).2
      fun ω => hA₃ h h0 h1 _
    obtain ⟨j1, j2⟩ := mean_next C j mψ (iψ (j + 1))
    have p2 := mean_le (f := fun ω => act (k h) ψ (x j ω) - ψ (x j ω) - h * (g (x j ω) - c)) (by positivity : 0 ≤ A₄ * h ^ 2)
      (W j).1 (W j).2 fun ω => hA₄ h h0 h1 _
    have j3 : Integrable (fun ω => act (k h) ψ (x j ω)) Q := j1
    have j4 : ∫ ω, act (k h) ψ (x j ω) ∂Q = ∫ ω, ψ (x (j + 1) ω) ∂Q := j2.symm
    have q1 : ∫ ω, (vc (k h) u (x j ω) - h * (2 * γ * g (x j ω))) ∂Q = ∫ ω, vc (k h) u (x j ω) ∂Q -
        h * (2 * γ * ∫ ω, g (x j ω) ∂Q) := by
      rw [integral_sub iv (((ig j).const_mul _).const_mul h), integral_const_mul, integral_const_mul]
    have q2 : ∫ ω, (act (k h) ψ (x j ω) - ψ (x j ω) - h * (g (x j ω) - c)) ∂Q = ∫ ω, ψ (x (j + 1) ω) ∂Q - ∫ ω, ψ (x j ω) ∂Q -
        h * (∫ ω, g (x j ω) ∂Q - c) := by
      have i1 : Integrable (fun ω => act (k h) ψ (x j ω) - ψ (x j ω)) Q := j3.sub (iψ j)
      have i2 : Integrable (fun ω => g (x j ω) - c) Q := (ig j).sub (integrable_const c)
      rw [integral_sub i1 (i2.const_mul h), integral_sub j3 (iψ j), j4, integral_const_mul,
        integral_sub (ig j) (integrable_const c), integral_const, probReal_univ, one_smul]
    rw [q1] at p1
    rw [q2] at p2
    have a1 := (abs_le.mp p1).2
    have a2 := (abs_le.mp p2).1
    have a3 : 2 * γ * (h * ∫ ω, g (x j ω) ∂Q) ≤
        2 * γ * (h * c + (∫ ω, ψ (x (j + 1) ω) ∂Q - ∫ ω, ψ (x j ω) ∂Q) + A₄ * h ^ 2 * B) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have v2 : ∑ i ∈ range n, ∫ ω, vc (k h) u (x (i + 1) ω) ∂Q ≤
      2 * γ * (T * c + (∫ ω, ψ (x (n + 1) ω) ∂Q - ∫ ω, ψ (x 1 ω) ∂Q)) + (2 * γ * A₄ + A₃) * B * h * T := by
    refine (sum_le_sum fun i _ => v1 (i + 1)).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_range_sub (fun i => ∫ ω, ψ (x (i + 1) ω) ∂Q) n, sum_const, sum_const,
      card_range, nsmul_eq_mul, nsmul_eq_mul, hT]
    ring
  have v3 : √(∑ i ∈ range n, ∫ ω, vc (k h) u (x (i + 1) ω) ∂Q) / T ≤
      √((2 * γ * c + (2 * (A₁ + A₁') + A₂ + (2 * γ * A₄ + A₃)) * B * h) / T +
      2 * γ * (∫ ω, ψ (x (n + 1) ω) ∂Q - ∫ ω, ψ (x 1 ω) ∂Q) / T ^ 2) := by
    rw [← sqrt_sq T0.le, ← sqrt_div' _ (sq_nonneg T), sqrt_sq T0.le]
    refine sqrt_le_sqrt ((div_le_div_of_nonneg_right v2 (sq_nonneg T)).trans ?_)
    have e : (2 * γ * (T * c + (∫ ω, ψ (x (n + 1) ω) ∂Q - ∫ ω, ψ (x 1 ω) ∂Q)) + (2 * γ * A₄ + A₃) * B * h * T) / T ^ 2 =
        (2 * γ * c + (2 * γ * A₄ + A₃) * B * h) / T + 2 * γ * (∫ ω, ψ (x (n + 1) ω) ∂Q - ∫ ω, ψ (x 1 ω) ∂Q) / T ^ 2 := by
      field_simp
      ring
    rw [e]
    refine add_le_add (div_le_div_of_nonneg_right (add_le_add le_rfl ?_) T0.le) le_rfl
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ B0) h0.le
    have : 0 ≤ 2 * (A₁ + A₁') + A₂ := by positivity
    linarith
  -- the sum of the remainders
  have t1 := nm_sum (fun i => (Lr (i + 1)).1) (fun i => (Lr (i + 1)).2) n
  have t2 : (n : ℝ) * (A₂ * h ^ 4 * √B) = A₂ * √B * h ^ 3 * T := by rw [hT]; ring
  rw [t2] at t1
  rw [← hT, add_div, add_div, abs_mul, abs_of_pos (pow_pos h0 2)]
  have s0 := sqrt_nonneg B
  have u1 := div_le_div_of_nonneg_right (add_le_add (nu (n + 1)) (nu 1)) T0.le
  have u2 := div_le_div_of_nonneg_right t1 T0.le
  rw [mul_div_cancel_right₀ _ T0.ne'] at u2
  have u3 : A₂ * √B * h ^ 3 ≤ (2 * (A₁ + A₁') + A₂ + (2 * γ * A₄ + A₃)) * √B * h ^ 3 := by
    have : A₂ ≤ 2 * (A₁ + A₁') + A₂ + (2 * γ * A₄ + A₃) := by
      have : 0 ≤ 2 * (A₁ + A₁') + (2 * γ * A₄ + A₃) := by positivity
      linarith
    gcongr
  have u4 : (nm Q (fun ω => φ (x (n + 1) ω)) + (A₁ + A₁') * √B * h + (nm Q (fun ω => φ (x 1 ω)) + (A₁ + A₁') * √B * h)) / T ≤
      (nm Q (fun ω => φ (x (n + 1) ω)) + nm Q (fun ω => φ (x 1 ω)) +
        (2 * (A₁ + A₁') + A₂ + (2 * γ * A₄ + A₃)) * √B * h) / T := by
    refine div_le_div_of_nonneg_right ?_ T0.le
    have : 2 * (A₁ + A₁') * (√B * h) ≤ (2 * (A₁ + A₁') + A₂ + (2 * γ * A₄ + A₃)) * (√B * h) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : 0 ≤ A₂ + (2 * γ * A₄ + A₃) := by positivity
      linarith
    linarith
  linarith

end RTS.TavgCore
