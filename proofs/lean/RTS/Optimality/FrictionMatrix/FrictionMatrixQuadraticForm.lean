import RTS.Optimality.FrictionMatrix.FrictionMatrixManySteps

/-!
# The quadratic form in the derivatives (paper: `lem:friction-matrix`)

`Lm t p q = 17 t q² - 2 t² p q + t³ p² / 8` is the form in the derivatives `p` in a position and `q` in a velocity, with the clock `t`.
* `Lm_low`: it is at least `t q² + t³ p² / 16`.
* `Lm_shift`: in one step `q` changes to `d = q + h p` and the clock to `t + h`. The mixed term makes the form decrease, up to `306 h d²`.
* `Lm_err`: the effect of errors in `p` and `q`.
* `fin_step`: one step for the sum of these forms and `M` times the squares of the functions. The term `306 h d²` is paid by the variance of the
  functions, the errors by the variances of the functions and of their derivatives.
-/

open Real Finset

namespace RTS.FricLam

open FricOne

/-- The quadratic form in the derivatives. -/
noncomputable def Lm (t p q : ℝ) : ℝ := t * q ^ 2 + t ^ 3 / 16 * p ^ 2 + t / 16 * (16 * q - t * p) ^ 2

theorem Lm_eq (t p q : ℝ) : Lm t p q = 17 * t * q ^ 2 - 2 * t ^ 2 * p * q + t ^ 3 * p ^ 2 / 8 := by unfold Lm; ring

theorem Lm_low {t : ℝ} (ht : 0 ≤ t) (p q : ℝ) : t * q ^ 2 + t ^ 3 / 16 * p ^ 2 ≤ Lm t p q := by
  have : 0 ≤ t / 16 * (16 * q - t * p) ^ 2 := by positivity
  unfold Lm; linarith

/-- **The change of the form in one step.** -/
theorem Lm_shift {h t : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ t) (p d : ℝ) : Lm (t + h) p d ≤ Lm t p (d - h * p) + 306 * h * d ^ 2 := by
  rw [Lm_eq, Lm_eq]
  have c : 0 ≤ 289 * (-h ^ 2 + 133 * h * t + 13 * t ^ 2) / 8 - (h - 15 * t) ^ 2 := by
    nlinarith [mul_nonneg h0 (h0.trans h1), mul_nonneg h0 (sub_nonneg.mpr h1), sq_nonneg t]
  have k := mul_nonneg h0 (add_nonneg (sq_nonneg (289 * d + (h - 15 * t) * p)) (mul_nonneg c (sq_nonneg p)))
  linarith [k]

/-- The effect of errors. -/
theorem Lm_err {h t p d a b X T : ℝ} (t0 : 0 < t) (h0 : 0 ≤ h) (h1 : h ≤ t) (hp : √t ^ 3 * |p| ≤ X) (hd : √t * |d| ≤ X)
    (ha : √t ^ 3 * |a| ≤ T) (hb : √t * |b| ≤ T) : Lm (t + h) (p + a) (d + b) ≤ Lm (t + h) p d + 86 * (X * T + T ^ 2) := by
  obtain ⟨r, hr⟩ : ∃ r, r = √t := ⟨_, rfl⟩
  rw [← hr] at hp hd ha hb
  have r0 : 0 < r := hr ▸ sqrt_pos.mpr t0
  have r2 : r ^ 2 = t := by rw [hr, sq_sqrt t0.le]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (t + h) / t := ⟨_, rfl⟩
  have e1 : t + h = τ * r ^ 2 := by rw [hτ, r2]; field_simp
  have τ0 : 0 ≤ τ := by rw [hτ]; positivity
  have τ2 : τ ≤ 2 := by rw [hτ, div_le_iff₀ t0]; linarith
  have ab : ∀ {n : ℕ} {u B : ℝ}, r ^ n * |u| ≤ B → |r ^ n * u| ≤ B := fun h => by rwa [abs_mul, abs_of_pos (pow_pos r0 _)]
  obtain ⟨P, hP⟩ : ∃ P, P = r ^ 3 * p := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = r ^ 1 * d := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = r ^ 3 * a := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = r ^ 1 * b := ⟨_, rfl⟩
  have b1 : |P| ≤ X := hP ▸ ab hp
  have b2 : |D| ≤ X := hD ▸ ab (by rwa [pow_one])
  have b3 : |α| ≤ T := hα ▸ ab ha
  have b4 : |β| ≤ T := hβ ▸ ab (by rwa [pow_one])
  have e : Lm (t + h) (p + a) (d + b) = Lm (t + h) p d + (17 * τ * (2 * (D * β) + β ^ 2) - 2 * τ ^ 2 * (P * β + D * α + α * β) +
      τ ^ 3 / 8 * (2 * (P * α) + α ^ 2)) := by
    rw [Lm_eq, Lm_eq, e1, hP, hD, hα, hβ]; ring
  have X0 := (abs_nonneg _).trans b1
  have T0 := (abs_nonneg _).trans b3
  have pr : ∀ {u v A B : ℝ}, |u| ≤ A → |v| ≤ B → |u * v| ≤ A * B := fun hu hv => by
    rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  have c1 := abs_le.mp (pr b2 b4)
  have c2 := abs_le.mp (pr b1 b4)
  have c3 := abs_le.mp (pr b2 b3)
  have c4 := abs_le.mp (pr b3 b4)
  have c5 := abs_le.mp (pr b1 b3)
  have c6 : β ^ 2 ≤ T ^ 2 := by rw [← sq_abs]; gcongr
  have c7 : α ^ 2 ≤ T ^ 2 := by rw [← sq_abs]; gcongr
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * (X * T) + T ^ 2 := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; positivity
  have d1 : 17 * τ * (2 * (D * β) + β ^ 2) ≤ 17 * 2 * w := by
    calc _ ≤ 17 * τ * w := by gcongr; linarith
      _ ≤ _ := by gcongr
  have d2 : 2 * τ ^ 2 * -(P * β + D * α + α * β) ≤ 2 * 2 ^ 2 * w := by
    calc _ ≤ 2 * τ ^ 2 * w := by gcongr; linarith
      _ ≤ _ := by gcongr
  have d3 : τ ^ 3 / 8 * (2 * (P * α) + α ^ 2) ≤ 2 ^ 3 / 8 * w := by
    calc _ ≤ τ ^ 3 / 8 * w := by gcongr; linarith
      _ ≤ _ := by gcongr
  rw [e]
  linarith [sq_nonneg T]

/-- **One step, after the integration over the noise.** `m`, `p`, `d` are the means of the functions and of their derivatives, `v`, `vp`, `vq`,
`vd` the variances, and `y`, `p'`, `q'` the values after the step. -/
theorem fin_step {I A : Type*} [Fintype I] [Fintype A] {g₀ C₁ : ℝ} (g0 : 0 < g₀) (C0 : 0 ≤ C₁) : ∃ M, 1 ≤ M ∧ ∃ C, 0 ≤ C ∧
    ∀ (h t x X S T : ℝ) (m v y : I → ℝ) (p d vp vq vd p' q' L : I × A → ℝ), 0 < h → h ≤ t → h ≤ x → 0 ≤ X → 0 ≤ S → 0 ≤ T →
      X ^ 2 = 9 * (∑ i, m i ^ 2 + ∑ j, (t ^ 3 * p j ^ 2 + t * d j ^ 2)) → S ^ 2 = 9 * (∑ i, v i + ∑ j, (t ^ 3 * vp j + t * vd j)) →
      T ≤ C₁ * exp (C₁ * x) * (x * X + (√h + x) * S) →
      (∀ i, |y i - m i| ≤ T) → (∀ j, √t ^ 3 * |p' j - p j| ≤ T) → (∀ j, √t * |q' j - d j| ≤ T) →
      (∀ i, 0 ≤ v i) → (∀ j, 0 ≤ vp j) → (∀ j, 0 ≤ vq j) → (∀ j, vd j ≤ 2 * vq j + 2 * h ^ 2 * vp j) →
      (∀ i, 2 * h * g₀ * ∑ a, d (i, a) ^ 2 ≤ v i) → (∀ j, Lm t (p j) (d j - h * p j) + t * vq j + t ^ 3 / 16 * vp j ≤ L j) →
      M * ∑ i, y i ^ 2 + ∑ j, Lm (t + h) (p' j) (q' j) ≤ exp (C * x) * (M * ∑ i, (m i ^ 2 + v i) + ∑ j, L j) := by
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + 306 / g₀ := ⟨_, rfl⟩
  have M1 : 1 ≤ M := by rw [hM]; linarith [div_pos (by norm_num : (0 : ℝ) < 306) g0]
  have M0 : 0 ≤ M := zero_le_one.trans M1
  obtain ⟨C, C', hC⟩ := absorb (K := 2 * M * Fintype.card I + 86 * Fintype.card (I × A)) (L := 432) (δ := 1 / 432) (by positivity) C0
    (by norm_num) (by norm_num)
  refine ⟨M, M1, C, C', fun h t x X S T m v y p d vp vq vd p' q' L h0 h1 hx X0 S0 T0 hX hS hT ey ep eq v0 vp0 vq0 hvd bes hL => ?_⟩
  have t0 : 0 < t := h0.trans_le h1
  have hht : h ^ 2 ≤ t ^ 2 := by gcongr
  -- the sums
  have s1 : ∑ j, (t ^ 3 * vp j + t * vd j) ≤ 48 * ∑ j, (t * vq j + t ^ 3 / 16 * vp j) := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have a1 := mul_le_mul_of_nonneg_left (hvd j) t0.le
    have a2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hht t0.le) (vp0 j)
    have a3 := mul_nonneg t0.le (vq0 j)
    linarith
  have s2 : ∑ j, (t ^ 3 * p j ^ 2 + t * d j ^ 2) ≤ 48 * ∑ j, Lm t (p j) (d j - h * p j) := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have a0 := Lm_low t0.le (p j) (d j - h * p j)
    have a1 := mul_nonneg t0.le (sq_nonneg (d j - 2 * (h * p j)))
    have a2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hht t0.le) (sq_nonneg (p j))
    have a3 := mul_nonneg t0.le (sq_nonneg (d j - h * p j))
    linarith
  have s3 : ∑ j, Lm t (p j) (d j - h * p j) + ∑ j, (t * vq j + t ^ 3 / 16 * vp j) ≤ ∑ j, L j := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun j _ => by linarith [hL j]
  have s4 : 306 * h * ∑ j, d j ^ 2 ≤ (M - 1) / 2 * ∑ i, v i := by
    rw [Fintype.sum_prod_type, mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have a := mul_le_mul_of_nonneg_left (bes i) (by positivity : 0 ≤ 153 / g₀)
    have b : 153 / g₀ * (2 * h * g₀ * ∑ a, d (i, a) ^ 2) = 306 * h * ∑ a, d (i, a) ^ 2 := by field_simp; ring
    have c : (M - 1) / 2 = 153 / g₀ := by rw [hM]; ring
    rw [c, ← b]; exact a
  have s5 : ∑ j, (Lm t (p j) (d j - h * p j) + 306 * h * d j ^ 2) = ∑ j, Lm t (p j) (d j - h * p j) + 306 * h * ∑ j, d j ^ 2 := by
    rw [sum_add_distrib, mul_sum]
  have s6 : ∑ i, (m i ^ 2 + v i) = ∑ i, m i ^ 2 + ∑ i, v i := sum_add_distrib
  have m0 : 0 ≤ ∑ i, m i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have sv : 0 ≤ ∑ i, v i := sum_nonneg fun i _ => v0 i
  have sw : 0 ≤ ∑ j, (t * vq j + t ^ 3 / 16 * vp j) := sum_nonneg fun j _ => by have := vq0 j; have := vp0 j; positivity
  have sp : ∀ j, 0 ≤ t ^ 3 * p j ^ 2 + t * d j ^ 2 := fun j => by positivity
  have sq0 : 0 ≤ ∑ j, (t ^ 3 * p j ^ 2 + t * d j ^ 2) := sum_nonneg fun j _ => sp j
  -- the sizes of the means
  have z1 : ∀ i, |m i| ≤ X := fun i => abs_le_of_sq_le_sq (by
    have := single_le_sum (f := fun i => m i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    rw [hX]; linarith) X0
  have z2 : ∀ j, t ^ 3 * p j ^ 2 + t * d j ^ 2 ≤ X ^ 2 := fun j => by
    have := single_le_sum (f := fun j => t ^ 3 * p j ^ 2 + t * d j ^ 2) (fun j _ => sp j) (mem_univ j)
    rw [hX]; linarith
  have r2 : √t ^ 2 = t := sq_sqrt t0.le
  have r0 := sqrt_nonneg t
  have z3 : ∀ j, √t ^ 3 * |p j| ≤ X := fun j => (sq_le_sq₀ (by positivity) X0).mp (by
    have e : (√t ^ 3 * |p j|) ^ 2 = t ^ 3 * p j ^ 2 := by rw [mul_pow, sq_abs, ← pow_mul, mul_comm 3 2, pow_mul, r2]
    have : 0 ≤ t * d j ^ 2 := by positivity
    rw [e]; linarith [z2 j])
  have z4 : ∀ j, √t * |d j| ≤ X := fun j => (sq_le_sq₀ (by positivity) X0).mp (by
    have : 0 ≤ t ^ 3 * p j ^ 2 := by positivity
    rw [mul_pow, sq_abs, r2]; linarith [z2 j])
  have k1 := mul_le_mul_of_nonneg_right M1 (add_nonneg m0 sv)
  refine hC h x X S T (M * ∑ i, m i ^ 2 + ∑ j, (Lm t (p j) (d j - h * p j) + 306 * h * d j ^ 2)) _ _ h0.le hx X0 S0 T0 hT ?_ ?_ ?_
  · rw [hS, s5, s6]
    linarith [mul_nonneg (sub_nonneg.mpr M1) sv]
  · rw [hX, hS, s6]
    linarith
  · have w1 : ∀ i, y i ^ 2 ≤ m i ^ 2 + 2 * (X * T + T ^ 2) := fun i => by
      have c1 : m i * (y i - m i) ≤ X * T := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]; exact mul_le_mul (z1 i) (ey i) (abs_nonneg _) X0
      have c2 : (y i - m i) ^ 2 ≤ T ^ 2 := by rw [← sq_abs]; gcongr; exact ey i
      nlinarith [sq_nonneg T]
    have w2 : ∀ j, Lm (t + h) (p' j) (q' j) ≤ Lm t (p j) (d j - h * p j) + 306 * h * d j ^ 2 + 86 * (X * T + T ^ 2) := fun j => by
      have a := Lm_err t0 h0.le h1 (z3 j) (z4 j) (ep j) (eq j)
      rw [add_sub_cancel, add_sub_cancel] at a
      linarith [Lm_shift h0.le h1 (p j) (d j)]
    have w3 := mul_le_mul_of_nonneg_left (sum_le_sum fun i (_ : i ∈ univ) => w1 i) M0
    have w4 := sum_le_sum fun j (_ : j ∈ univ) => w2 j
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at w3 w4
    linarith

end RTS.FricLam
