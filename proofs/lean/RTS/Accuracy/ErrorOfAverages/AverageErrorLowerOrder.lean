import RTS.Accuracy.ErrorOfAverages.AverageErrorAnyStart

/-!
# The error of an average is at least its leading term, up to terms of lower order (paper: `thm:averages`)

`TavgMain` bounds the error of an average along a chain from above by `(2 γ ∫ G ∂ρ / T)^(1/2)` and terms of lower order. This module
has the opposite bound, for the same family of kernels `TavgMain.Kit` and the same function `φ` with `L φ² - 2 φ L φ = 2 γ G`:
* `mse_low`: the martingale of the chain has a norm of at most the error of the average, the bias, the end terms and the remainders.
* `core_low`: the bound for a chain with a bound for the exponential moment of the energy at all times.
* `kit_low`: every start with an exponential moment. `kit_low_stat`: a stationary start.
With `TavgMain` the error is therefore equal to its leading term up to `h² |b| + C (1 / T + h / √T + h³)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.DuoChain

open StepExpansion StepBias ChainDecay StationaryLaw TavgChain TavgExpand TavgCore TavgPack TavgMain
open ReversibleChain (Chain)

universe w

section reals

/-- The root of a number that loses `u`, from below. -/
theorem sqrt_low {a u : ℝ} (a0 : 0 < a) (u0 : 0 ≤ u) : √a ≤ √(a - u) + u / √a := by
  have s := sqrt_pos.mpr a0
  rcases le_total a u with h | h
  · have z : √(a - u) = 0 := sqrt_eq_zero_of_nonpos (by linarith)
    rw [z, zero_add, le_div_iff₀ s, mul_self_sqrt a0.le]; exact h
  · have t := sqrt_nonneg (a - u)
    have e1 : √a ^ 2 = a := sq_sqrt a0.le
    have e2 : √(a - u) ^ 2 = a - u := sq_sqrt (by linarith)
    have l : √(a - u) ≤ √a := sqrt_le_sqrt (by linarith)
    rw [← sub_le_iff_le_add', le_div_iff₀ s]
    nlinarith [mul_nonneg (sub_nonneg.mpr l) t]

theorem sqrt_sub_split {b w : ℝ} (w0 : 0 ≤ w) : √b ≤ √(b - w) + √w := by
  rcases le_total w b with h | h
  · have := sqrt_split (sub_nonneg.mpr h) w0
    rwa [sub_add_cancel] at this
  · exact (sqrt_le_sqrt h).trans (le_add_of_nonneg_left (sqrt_nonneg _))

/-- The leading term from a lower bound `a T - q T - w` of a second moment `Y`. -/
theorem lead_low {a w q T Y : ℝ} (a0 : 0 < a) (w0 : 0 ≤ w) (q0 : 0 ≤ q) (T0 : 0 < T) (h : a * T - q * T - w ≤ Y) :
    √(a / T) ≤ √Y / T + √w / T + q / √a * (1 / √T) := by
  have s := sqrt_pos.mpr a0
  have t := sqrt_pos.mpr T0
  have k1 := sqrt_low (mul_pos a0 T0) (mul_nonneg q0 T0.le)
  have k2 := sqrt_sub_split (b := a * T - q * T) w0
  have k3 := sqrt_le_sqrt h
  have e1 : √(a / T) = √(a * T) / T := by
    rw [sqrt_div a0.le, sqrt_mul a0.le, div_eq_div_iff t.ne' T0.ne', mul_assoc, mul_self_sqrt T0.le]
  have e2 : q * T / √(a * T) / T = q / √a * (1 / √T) := by
    rw [sqrt_mul a0.le]; field_simp
  rw [e1, ← e2, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) T0.le

end reals

section chain

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} {ℱ : Filtration ℕ m0} {X : Type*} [MeasurableSpace X]
  {P : Kernel X X} [IsMarkovKernel P] {p₀ : Measure X} {x : ℕ → Ω → X} {u : X → ℝ}

/-- **The martingale is at most the error.** Let `P u - u = h (F - β) + r`. The norm of the martingale of `u`, divided by `n h`, is at
most the norm of the average of `F` plus `|β|`, the end terms and the remainders. -/
theorem mse_low [IsProbabilityMeasure Q] (C : Chain Q ℱ P p₀ x) (mu : Measurable u) (L : ∀ k, MemLp (fun ω => u (x k ω)) 2 Q)
    {F r : X → ℝ} {h β : ℝ} (h0 : 0 < h) (e : ∀ z, ∫ y, u y ∂P z - u z = h * (F z - β) + r z)
    (Lr : ∀ k, MemLp (fun ω => r (x k ω)) 2 Q) {n : ℕ} (hn : 0 < n) :
    √(∑ k ∈ range n, ∫ ω, vc P u (x (k + 1) ω) ∂Q) / (n * h) ≤ nm Q (fun ω => (∑ k ∈ range n, F (x (k + 1) ω)) / n) + |β| +
      (nm Q (fun ω => u (x (n + 1) ω)) + nm Q (fun ω => u (x 1 ω)) + nm Q (fun ω => ∑ k ∈ range n, r (x (k + 1) ω))) / (n * h) := by
  obtain ⟨a1, -, a3⟩ := TavgChain.mart C 1 mu L n
  obtain ⟨LA, -⟩ := TavgChain.mse C mu L h0 e Lr hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have LR : MemLp (fun ω => ∑ k ∈ range n, r (x (k + 1) ω)) 2 Q := memLp_finsetSum _ fun k _ => Lr (k + 1)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = n * h := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  rw [← hT]
  -- the martingale in terms of the average
  have key : ∀ ω, T⁻¹ * ∑ k ∈ range n, inc P u x (1 + k) ω = ((-1 : ℝ) * ((∑ k ∈ range n, F (x (k + 1) ω)) / n) + β) +
      (T⁻¹ * u (x (n + 1) ω) + (-T⁻¹ * u (x 1 ω) + -T⁻¹ * ∑ k ∈ range n, r (x (k + 1) ω))) := fun ω => by
    have s1 : ∀ k, inc P u x (1 + k) ω =
        (u (x (k + 1 + 1) ω) - u (x (k + 1) ω)) - r (x (k + 1) ω) - h * (F (x (k + 1) ω) - β) := fun k => by
      have := e (x (k + 1) ω)
      rw [add_comm 1 k, inc]; linarith
    have s2 : ∑ k ∈ range n, (u (x (k + 1 + 1) ω) - u (x (k + 1) ω)) = u (x (n + 1) ω) - u (x 1 ω) :=
      sum_range_sub (fun k => u (x (k + 1) ω)) n
    simp only [s1]
    rw [sum_sub_distrib, sum_sub_distrib, s2, ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hT]
    field_simp
    ring
  have m1 : MemLp (fun ω => (-1 : ℝ) * ((∑ k ∈ range n, F (x (k + 1) ω)) / n)) 2 Q := LA.const_mul _
  have m2 : MemLp (fun ω => T⁻¹ * u (x (n + 1) ω)) 2 Q := (L _).const_mul _
  have m3 : MemLp (fun ω => -T⁻¹ * u (x 1 ω)) 2 Q := (L _).const_mul _
  have m4 : MemLp (fun ω => -T⁻¹ * ∑ k ∈ range n, r (x (k + 1) ω)) 2 Q := LR.const_mul _
  have ti : |T⁻¹| = T⁻¹ := abs_of_pos (inv_pos.mpr T0)
  have t0 : nm Q (fun ω => T⁻¹ * ∑ k ∈ range n, inc P u x (1 + k) ω) = T⁻¹ * √(∑ k ∈ range n, ∫ ω, vc P u (x (k + 1) ω) ∂Q) := by
    rw [nm_smul, ti, nm, a3]; simp only [add_comm 1]
  have m5 : MemLp (fun ω => (-1 : ℝ) * ((∑ k ∈ range n, F (x (k + 1) ω)) / n) + β) 2 Q := m1.add (memLp_const β)
  have m6 : MemLp (fun ω => -T⁻¹ * u (x 1 ω) + -T⁻¹ * ∑ k ∈ range n, r (x (k + 1) ω)) 2 Q := m3.add m4
  have m7 : MemLp (fun ω => T⁻¹ * u (x (n + 1) ω) + (-T⁻¹ * u (x 1 ω) + -T⁻¹ * ∑ k ∈ range n, r (x (k + 1) ω))) 2 Q := m2.add m6
  have t1 := nm_add m5 m7
  have t2 := nm_add m1 (memLp_const (μ := Q) (p := 2) β)
  have t3 := nm_add m2 m6
  have t4 := nm_add m3 m4
  simp only [key] at t0
  rw [t0] at t1
  simp only [nm_smul, nm_const, abs_neg, abs_one, one_mul, ti] at t2 t3 t4
  rw [div_eq_inv_mul, div_eq_inv_mul]
  linarith

end chain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {V : E × E → ℝ} {h₀ : ℝ} {k : ℝ → Kernel (E × E) (E × E)}

/-- **The error of an average is at least the leading term**, up to terms of lower order. `B` bounds the exponential moment of the energy
along the chain, and `c` is the mean of `g`. -/
theorem core_low [∀ h, IsMarkovKernel (k h)] (mV : Measurable V) (hh : h₀ ≤ 1) {φ w₁ w₂ ψ g F : E × E → ℝ} {b γ c : ℝ}
    (γ0 : 0 < γ) (c0 : 0 < c) (mφ : Measurable φ) (sφ : Slow V φ) (m₁ : Measurable w₁) (s₁ : Slow V w₁) (m₂ : Measurable w₂)
    (s₂ : Slow V w₂) (mψ : Measurable ψ) (sψ : Slow V ψ) (mg : Measurable g) (sg : Slow V g) (mF : Measurable F)
    (c1 : BO V h₀ 4 fun h z => act (k h) (Phi φ w₁ w₂ h) z - Phi φ w₁ w₂ h z - h * (F z - h ^ 2 * b))
    (c2 : BO V h₀ 2 fun h z => vc (k h) (Phi φ w₁ w₂ h) z - h * (2 * γ * g z))
    (c3 : BO V h₀ 2 fun h z => act (k h) ψ z - ψ z - h * (g z - c)) {θ : ℝ} (θ0 : 0 < θ) :
    ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
      (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (p₀ : Measure (E × E)), Chain Q ℱ (k h) p₀ x → ∀ B : ℝ, 1 ≤ B →
      (∀ j, ∫⁻ ω, ENNReal.ofReal (exp (θ * V (x j ω))) ∂Q ≤ ENNReal.ofReal B) → ∀ n : ℕ, 0 < n →
      √(2 * γ * c / (n * h)) ≤ nm Q (fun ω => (∑ i ∈ range n, F (x (i + 1) ω)) / n) + h ^ 2 * |b| +
        A * B * (1 / (n * h) + h / √(n * h) + h ^ 3) := by
  have θ2 : 0 < θ / 2 := half_pos θ0
  obtain ⟨A₀, A₀0, hA₀⟩ := sφ _ θ2
  obtain ⟨A₁, A₁0, hA₁⟩ := s₁ _ θ2
  obtain ⟨A₁', A₁'0, hA₁'⟩ := s₂ _ θ2
  obtain ⟨A₂, A₂0, hA₂⟩ := c1 _ θ2
  obtain ⟨A₃, A₃0, hA₃⟩ := c2 _ θ0
  obtain ⟨A₄, A₄0, hA₄⟩ := c3 _ θ0
  obtain ⟨A₅, A₅0, hA₅⟩ := sψ _ θ0
  obtain ⟨A₆, A₆0, hA₆⟩ := sg _ θ0
  have a0 : 0 < 2 * γ * c := by positivity
  refine ⟨2 * (A₀ + A₁ + A₁') + √(4 * γ * A₅) + (2 * γ * A₄ + A₃) / √(2 * γ * c) + A₂, by positivity,
    fun h h0 h1 {Ω m0} Q _ ℱ x p₀ C B B1 hB n hn => ?_⟩
  have B0 : 0 ≤ B := by linarith
  have h11 := h1.trans hh
  have mx := fun j => meas C j
  have W : ∀ j, Integrable (fun ω => exp (θ * V (x j ω))) Q ∧ ∫ ω, exp (θ * V (x j ω)) ∂Q ≤ B := fun j =>
    mean_bd (((mV.comp (mx j)).const_mul θ).exp) (fun ω => (exp_pos _).le) B0 (hB j)
  -- the corrected function
  let u := Phi φ w₁ w₂ h
  have mu : Measurable u := by
    change Measurable fun z => φ z + h * w₁ z + h ^ 2 * w₂ z
    fun_prop
  have bu : ∀ z, |u z| ≤ (A₀ + A₁ + A₁') * exp (θ / 2 * V z) := fun z => by
    have p1 : |h * w₁ z| ≤ A₁ * exp (θ / 2 * V z) := by
      rw [abs_mul, abs_of_pos h0]; exact (mul_le_of_le_one_left (abs_nonneg _) h11).trans (hA₁ z)
    have p2 : |h ^ 2 * w₂ z| ≤ A₁' * exp (θ / 2 * V z) := by
      rw [abs_mul, abs_of_pos (pow_pos h0 2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0.le h11)).trans (hA₁' z)
    calc |φ z + h * w₁ z + h ^ 2 * w₂ z| ≤ |φ z| + |h * w₁ z| + |h ^ 2 * w₂ z| := abs_add_three _ _ _
      _ ≤ _ := by linarith [hA₀ z]
  have Lu : ∀ j, MemLp (fun ω => u (x j ω)) 2 Q ∧ nm Q (fun ω => u (x j ω)) ≤ (A₀ + A₁ + A₁') * √B := fun j =>
    nm_bd (mx j) mu (by positivity) (W j).1 (W j).2 bu
  -- the remainder
  let r : E × E → ℝ := fun z => act (k h) u z - u z - h * (F z - h ^ 2 * b)
  have mr : Measurable r := by
    have : Measurable (act (k h) u) := (mu.stronglyMeasurable.integral_kernel).measurable
    exact (this.sub mu).sub ((mF.sub_const _).const_mul h)
  have Lr : ∀ j, MemLp (fun ω => r (x j ω)) 2 Q ∧ nm Q (fun ω => r (x j ω)) ≤ A₂ * h ^ 4 * √B := fun j =>
    nm_bd (mx j) mr (by positivity) (W j).1 (W j).2 (hA₂ h h0 h1)
  have low := mse_low C mu (fun j => (Lu j).1) h0 (F := F) (r := r) (β := h ^ 2 * b) (fun z => by simp only [r, act]; ring)
    (fun j => (Lr j).1) hn
  have iψ : ∀ j, Integrable (fun ω => ψ (x j ω)) Q := fun j =>
    ((W j).1.const_mul A₅).mono' (mψ.comp (mx j)).aestronglyMeasurable (.of_forall fun ω => (norm_eq_abs _).le.trans (hA₅ _))
  have eψ : ∀ j, |∫ ω, ψ (x j ω) ∂Q| ≤ A₅ * B := fun j => mean_le (f := fun ω => ψ (x j ω)) A₅0 (W j).1 (W j).2 fun ω => hA₅ _
  have ig : ∀ j, Integrable (fun ω => g (x j ω)) Q := fun j =>
    ((W j).1.const_mul A₆).mono' (mg.comp (mx j)).aestronglyMeasurable (.of_forall fun ω => (norm_eq_abs _).le.trans (hA₆ _))
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = n * h := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  -- the second moment of the martingale from below
  have v1 : ∀ j, 2 * γ * (h * c + (∫ ω, ψ (x (j + 1) ω) ∂Q - ∫ ω, ψ (x j ω) ∂Q)) - (2 * γ * A₄ + A₃) * B * h ^ 2 ≤
      ∫ ω, vc (k h) u (x j ω) ∂Q := fun j => by
    have iv := (inc_sq C j mu (Lu (j + 1)).1).1
    have p1 := mean_le (f := fun ω => vc (k h) u (x j ω) - h * (2 * γ * g (x j ω))) (by positivity : 0 ≤ A₃ * h ^ 2)
      (W j).1 (W j).2 fun ω => hA₃ h h0 h1 _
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
    have a1 := (abs_le.mp p1).1
    have a2 := (abs_le.mp p2).2
    have a3 : 2 * γ * (h * c + (∫ ω, ψ (x (j + 1) ω) ∂Q - ∫ ω, ψ (x j ω) ∂Q) - A₄ * h ^ 2 * B) ≤
        2 * γ * (h * ∫ ω, g (x j ω) ∂Q) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have v2 : 2 * γ * c * T - (2 * γ * A₄ + A₃) * B * h * T - 4 * γ * A₅ * B ≤ ∑ i ∈ range n, ∫ ω, vc (k h) u (x (i + 1) ω) ∂Q := by
    refine le_trans ?_ (sum_le_sum fun i _ => v1 (i + 1))
    rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_range_sub (fun i => ∫ ω, ψ (x (i + 1) ω) ∂Q) n, sum_const, sum_const,
      card_range, nsmul_eq_mul, nsmul_eq_mul]
    have a1 := (abs_le.mp (eψ (n + 1))).1
    have a2 := (abs_le.mp (eψ 1)).2
    have a3 : 2 * γ * (-(2 * (A₅ * B))) ≤ 2 * γ * (∫ ω, ψ (x (n + 1) ω) ∂Q - ∫ ω, ψ (x 1 ω) ∂Q) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a4 : (n : ℝ) * (h * c) = T * c := by rw [hT]; ring
    have a5 : (n : ℝ) * ((2 * γ * A₄ + A₃) * B * h ^ 2) = (2 * γ * A₄ + A₃) * B * h * T := by rw [hT]; ring
    rw [a4, a5]
    linarith
  have v3 := lead_low a0 (by positivity : 0 ≤ 4 * γ * A₅ * B) (by positivity : 0 ≤ (2 * γ * A₄ + A₃) * B * h) T0 v2
  -- the sum of the remainders
  have t1 := nm_sum (fun i => (Lr (i + 1)).1) (fun i => (Lr (i + 1)).2) n
  have t2 : (n : ℝ) * (A₂ * h ^ 4 * √B) = A₂ * √B * h ^ 3 * T := by rw [hT]; ring
  rw [t2] at t1
  rw [← hT, abs_mul, abs_of_pos (pow_pos h0 2)] at low
  rw [← hT]
  have sB : √B ≤ B := sqrt_le_iff.mpr ⟨B0, by nlinarith⟩
  have s0 := sqrt_nonneg B
  have u1 := div_le_div_of_nonneg_right (add_le_add (add_le_add (Lu (n + 1)).2 (Lu 1).2) t1) T0.le
  have u2 : ((A₀ + A₁ + A₁') * √B + (A₀ + A₁ + A₁') * √B + A₂ * √B * h ^ 3 * T) / T =
      2 * (A₀ + A₁ + A₁') * (1 / T) * √B + A₂ * h ^ 3 * √B := by field_simp; ring
  have u3 : √(4 * γ * A₅ * B) / T = √(4 * γ * A₅) * (1 / T) * √B := by rw [sqrt_mul (by positivity)]; ring
  have u4 : (2 * γ * A₄ + A₃) * B * h / √(2 * γ * c) * (1 / √T) = (2 * γ * A₄ + A₃) / √(2 * γ * c) * (h / √T) * B := by ring
  rw [u2] at u1
  rw [u3, u4] at v3
  have w1 : 2 * (A₀ + A₁ + A₁') * (1 / T) * √B ≤ 2 * (A₀ + A₁ + A₁') * (1 / T) * B := mul_le_mul_of_nonneg_left sB (by positivity)
  have w2 : A₂ * h ^ 3 * √B ≤ A₂ * h ^ 3 * B := mul_le_mul_of_nonneg_left sB (by positivity)
  have w3 : √(4 * γ * A₅) * (1 / T) * √B ≤ √(4 * γ * A₅) * (1 / T) * B := mul_le_mul_of_nonneg_left sB (by positivity)
  have w4 := mul_le_mul_of_nonneg_right (three (a := 2 * (A₀ + A₁ + A₁') + √(4 * γ * A₅)) (b := (2 * γ * A₄ + A₃) / √(2 * γ * c))
    (c := A₂) (x := 1 / T) (y := h / √T) (z := h ^ 3) (by positivity) (by positivity) A₂0 (by positivity) (by positivity)
    (by positivity)) B0
  have w5 : (2 * (A₀ + A₁ + A₁') + √(4 * γ * A₅) + (2 * γ * A₄ + A₃) / √(2 * γ * c) + A₂) * B * (1 / T + h / √T + h ^ 3) =
      (2 * (A₀ + A₁ + A₁') + √(4 * γ * A₅) + (2 * γ * A₄ + A₃) / √(2 * γ * c) + A₂) * (1 / T + h / √T + h ^ 3) * B := by ring
  rw [w5]
  linarith

section kit

variable [FiniteDimensional ℝ E] [BorelSpace E] {Γ : Set E} {ρ : Measure (E × E)} {L : (E × E → ℝ) → E × E → ℝ} {h₂ : ℝ}

/-- **Every start.** `B₀` bounds the exponential moment of the energy at the start. The leading term is at most the error of the average,
up to the bias and terms of lower order. -/
theorem kit_low (K : Kit V Γ ρ k L h₂) {φ G : E × E → ℝ} {b γ D : ℝ} (γ0 : 0 < γ) (hφ : Test V Γ φ) (tG : Test V Γ G)
    (G0 : ∀ z, 0 ≤ G z) (eG : ∀ z, L (fun y => φ y ^ 2) z - 2 * φ z * L φ z = 2 * γ * G z)
    (hb : ∀ h, 0 < h → h ≤ h₂ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (k h) μ →
      |∫ z, L φ z ∂μ - h ^ 2 * b| ≤ D * h ^ 3) {θ : ℝ} (θ0 : 0 < θ) :
    ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω)
      [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (p₀ : Measure (E × E)), Chain Q ℱ (k h) p₀ x →
      ∀ B₀ : ℝ, 1 ≤ B₀ → ∫⁻ z, ENNReal.ofReal (exp (θ * V z)) ∂p₀ ≤ ENNReal.ofReal B₀ → ∀ n : ℕ, 0 < n →
      √(2 * γ * (∫ z, G z ∂ρ) / (n * h)) ≤ nm Q (fun o => (∑ i ∈ range n, L φ (x (i + 1) o)) / n) +
        h ^ 2 * |b| + C * B₀ * (1 / (n * h) + h / √(n * h) + h ^ 3) := by
  have mk := K.markov
  have mV := K.cV.measurable
  have g0 : 0 ≤ ∫ z, G z ∂ρ := integral_nonneg G0
  rcases g0.eq_or_lt with g0 | g1
  · refine ⟨0, le_rfl, fun h h0 h1 {Ω m0} Q _ ℱ x μ _ B₀ _ _ n hn => ?_⟩
    rw [← g0, mul_zero, zero_div, sqrt_zero]
    have : 0 ≤ nm Q (fun o => (∑ i ∈ range n, L φ (x (i + 1) o)) / n) := nm_nonneg _ _
    positivity
  obtain ⟨A₂, A₃, X⟩ := K.expands
  obtain ⟨θs, Bs, θs0, Bs0, H⟩ := K.stat
  obtain ⟨w₁, w₂, t1, t2, c1⟩ := corrector (b := b) (D := D) X K.h1 K.h0 mV (fun g hg => by
    obtain ⟨ψ, tψ, eψ⟩ := K.solv g hg
    exact ⟨ψ, tψ, _, fun z => (eψ z).trans (sub_eq_add_neg _ _)⟩) hφ θs0 Bs0 fun h h0 h1 => by
      obtain ⟨⟨μ, hμ, sμ⟩, m⟩ := H h h0 h1
      exact ⟨μ, hμ, sμ, m μ hμ sμ, hb h h0 h1 μ hμ sμ⟩
  obtain ⟨ψ, tψ, eψ⟩ := K.solv G tG
  have c2 := (vc_expand X K.h1 K.V0 mV hφ t1 t2).congr (g := fun h z => vc (k h) (Phi φ w₁ w₂ h) z - h * (2 * γ * G z))
    fun h _ _ z => by rw [eG]
  have c3 := (ex2 X K.h1 tψ).congr (g := fun h z => act (k h) ψ z - ψ z - h * (G z - ∫ y, G y ∂ρ)) fun h _ _ z => by rw [eψ]
  have tL := X.test₁ φ hφ
  obtain ⟨θ₀, θ₀0, dr⟩ := K.drift
  obtain ⟨t, ht⟩ : ∃ t, t = min θ θ₀ := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  obtain ⟨c', D', c'0, c'1, D'0, hd⟩ := dr t t0 (by rw [ht]; exact min_le_right _ _)
  obtain ⟨A, A0, hA⟩ := core_low.{w} mV K.h1 γ0 g1 hφ.1.1.continuous.measurable hφ.1.slow' t1.1.1.continuous.measurable t1.1.slow'
    t2.1.1.continuous.measurable t2.1.slow' tψ.1.1.continuous.measurable tψ.1.slow' tG.1.1.continuous.measurable tG.1.slow'
    tL.1.1.continuous.measurable c1 c2 c3 t0
  refine ⟨A * (1 + D' / c'), by positivity, fun h h0 h1 {Ω m0} Q _ ℱ x p₀ C B₀ B₀1 hB₀ n hn => ?_⟩
  have h11 := h1.trans K.h1
  have q0 : 0 ≤ D' / c' := by positivity
  have st : ∫⁻ z, ENNReal.ofReal (exp (t * V z)) ∂p₀ ≤ ENNReal.ofReal B₀ := by
    refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)).trans hB₀
    exact mul_le_mul_of_nonneg_right (by rw [ht]; exact min_le_left _ _) (K.V0 z)
  have mom : ∀ j, ∫⁻ o, ENNReal.ofReal (exp (t * V (x j o))) ∂Q ≤ ENNReal.ofReal (B₀ + D' / c') := fun j =>
    drift_chain (W := fun z => exp (t * V z)) (by fun_prop) (fun z => (exp_pos _).le) c'0 D'0 h0
      (by nlinarith) (hd h h0 h1) C (by linarith) st j
  refine (hA h h0 h1 Q ℱ x p₀ C (B₀ + D' / c') (by linarith) mom n hn).trans (add_le_add le_rfl ?_)
  have P0 : 0 ≤ 1 / (n * h : ℝ) + h / √(n * h) + h ^ 3 := by positivity
  refine mul_le_mul_of_nonneg_right ?_ P0
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) A0

/-- **A stationary start.** -/
theorem kit_low_stat (K : Kit V Γ ρ k L h₂) {φ G : E × E → ℝ} {b γ D : ℝ} (γ0 : 0 < γ) (hφ : Test V Γ φ) (tG : Test V Γ G)
    (G0 : ∀ z, 0 ≤ G z) (eG : ∀ z, L (fun y => φ y ^ 2) z - 2 * φ z * L φ z = 2 * γ * G z)
    (hb : ∀ h, 0 < h → h ≤ h₂ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (k h) μ →
      |∫ z, L φ z ∂μ - h ^ 2 * b| ≤ D * h ^ 3) :
    ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω)
      [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (μ : Measure (E × E)), IsProbabilityMeasure μ →
      Stat Γ (k h) μ → Chain Q ℱ (k h) μ x → ∀ n : ℕ, 0 < n →
      √(2 * γ * (∫ z, G z ∂ρ) / (n * h)) ≤ nm Q (fun o => (∑ i ∈ range n, L φ (x (i + 1) o)) / n) +
        h ^ 2 * |b| + C * (1 / (n * h) + h / √(n * h) + h ^ 3) := by
  obtain ⟨θ, B, θ0, B0, S⟩ := K.stat
  obtain ⟨C, C0, H⟩ := kit_low.{w} K γ0 hφ tG G0 eG hb θ0
  refine ⟨C * max 1 B, by positivity, fun h h0 h1 {Ω m0} Q _ ℱ x μ hμ sμ hC n hn => ?_⟩
  exact H h h0 h1 Q ℱ x μ hC (max 1 B) (le_max_left _ _)
    (((S h h0 h1).2 μ hμ sμ).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))) n hn

end kit

end RTS.DuoChain
