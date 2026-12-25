import Mathlib

/-!
# Partial-refresh correlation (paper: `prop:anu`)

With `u = e₁` and `u' = (u + ν ξ)/|u + ν ξ|`, `u·u' = (1 + ν a)/√((1 + ν a)² + ν² T)`, where
`a = ξ₁` and `T = |ξ|² - ξ₁²`. Both parts follow from bounds that hold for all `ν`, `a`, `T ≥ 0`.
-/

open MeasureTheory Filter Topology Real

namespace RTS.PartialRefresh

/-- `u · u'` as a function of `s = 1 + ν a` and `w = ν² T`. -/
noncomputable def corr (s w : ℝ) : ℝ := s / √(s ^ 2 + w)

theorem abs_corr_le (s : ℝ) {w : ℝ} (hw : 0 ≤ w) : |corr s w| ≤ 1 := by
  rw [corr, abs_div, abs_of_nonneg (sqrt_nonneg _)]
  refine div_le_one_of_le₀ ?_ (sqrt_nonneg _)
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (by linarith)

theorem inv_sqrt_bounds {v : ℝ} (hv : 0 ≤ v) :
    1 - v / 2 ≤ 1 / √(1 + v) ∧ 1 / √(1 + v) ≤ 1 - v / 2 + 3 * v ^ 2 / 8 := by
  set r := √(1 + v) with hr
  have h2 : r ^ 2 = 1 + v := sq_sqrt (by linarith)
  have h1 : 1 ≤ r := one_le_sqrt.mpr (by linarith)
  have h0 : 0 < r := by linarith
  have e : v = r ^ 2 - 1 := by linarith
  constructor
  · rw [le_div_iff₀ h0, e]
    nlinarith [mul_nonneg (sq_nonneg (r - 1)) (by linarith : 0 ≤ r + 2)]
  · rw [div_le_iff₀ h0, e]
    have : 0 ≤ (r - 1) ^ 3 * (3 * r ^ 2 + 9 * r + 8) := by
      have := sub_nonneg.mpr h1
      positivity
    nlinarith

/-- Expansion with remainder of fourth order in `ν`. -/
theorem corr_expansion (ν a : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    |corr (1 + ν * a) (ν ^ 2 * T) - (1 - ν ^ 2 * T / 2 + ν ^ 3 * (a * T))| ≤
      32 * ν ^ 4 * (1 + a ^ 2 + T) ^ 2 := by
  obtain ⟨x, hx⟩ : ∃ x, x = ν * a := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = ν ^ 2 * T := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have e1 : 1 - ν ^ 2 * T / 2 + ν ^ 3 * (a * T) = 1 - w / 2 + x * w := by rw [hx, hw]; ring
  have key : |corr (1 + x) w - (1 - w / 2 + x * w)| ≤ 32 * x ^ 4 + 8 * x ^ 2 * w + 6 * w ^ 2 := by
    rcases le_or_gt |x| (1 / 2) with h | h
    · obtain ⟨h1, h2⟩ := abs_le.mp h
      have hs : 0 < 1 + x := by linarith
      have hv : 0 ≤ w / (1 + x) ^ 2 := by positivity
      have ec : corr (1 + x) w = 1 / √(1 + w / (1 + x) ^ 2) := by
        have : 1 + w / (1 + x) ^ 2 = ((1 + x) ^ 2 + w) / (1 + x) ^ 2 := by field_simp
        rw [this, sqrt_div (by positivity), sqrt_sq hs.le, corr]; field_simp
      obtain ⟨b1, b2⟩ := inv_sqrt_bounds hv
      have i0 : 1 / (1 + x) ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have i1 : w / (1 + x) ^ 2 = w * (1 / (1 + x) ^ 2) := by ring
      have i2 : 1 / (1 + x) ^ 2 - (1 - 2 * x) = (3 * x ^ 2 + 2 * x ^ 3) * (1 / (1 + x) ^ 2) := by
        field_simp; ring
      have i3 : 0 ≤ 3 * x ^ 2 + 2 * x ^ 3 := by nlinarith [sq_nonneg x]
      have i4 : 3 * x ^ 2 + 2 * x ^ 3 ≤ 4 * x ^ 2 := by nlinarith [sq_nonneg x]
      have i5 : 0 ≤ 1 / (1 + x) ^ 2 := by positivity
      have i6 : 0 ≤ 1 / (1 + x) ^ 2 - (1 - 2 * x) := by rw [i2]; positivity
      have i7 : 1 / (1 + x) ^ 2 - (1 - 2 * x) ≤ 16 * x ^ 2 := by rw [i2]; nlinarith
      set j := 1 / (1 + x) ^ 2 with hj
      rw [ec, i1]
      rw [i1] at b1 b2
      have k1 := mul_le_mul_of_nonneg_left i7 hw0
      have k2 := mul_nonneg hw0 i6
      have k3 : (w * j) ^ 2 ≤ 16 * w ^ 2 := by
        rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : j ^ 2 ≤ 16) (sq_nonneg w)]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x ^ 2), sq_nonneg w]
    · have hx2 : 1 ≤ 4 * x ^ 2 := by
        rw [← sq_abs]; nlinarith
      have h1 := abs_corr_le (1 + x) hw0
      have h2 : |x| ≤ 2 * x ^ 2 := by rw [← sq_abs]; nlinarith
      have h3 : |1 - w / 2 + x * w| ≤ 1 + w / 2 + |x| * w := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hw0]
        have : |1 - w / 2| ≤ 1 + w / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      have h4 := (abs_sub (corr (1 + x) w) (1 - w / 2 + x * w))
      nlinarith [mul_le_mul_of_nonneg_right h2 hw0, mul_le_mul_of_nonneg_right hx2 hw0,
        sq_nonneg w, sq_nonneg (4 * x ^ 2 - 1)]
  rw [e1, ← hx, ← hw]
  refine key.trans ?_
  rw [hx, hw]
  have : 0 ≤ ν ^ 4 * (32 * (1 + a ^ 2 + T) ^ 2 - 32 * a ^ 4 - 8 * a ^ 2 * T - 6 * T ^ 2) := by
    refine mul_nonneg (by positivity) ?_
    nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg a) hT, mul_nonneg hT hT]
  linarith

/-- `corr` is Lipschitz about `s = 1`, uniformly. -/
theorem corr_lipschitz (s : ℝ) {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) :
    |corr s w - 1 / √(1 + v)| ≤ 4 * (|s - 1| + |w - v|) := by
  have hwv := abs_nonneg (w - v)
  set B := √(1 + v) with hB
  have B1 : 1 ≤ B := one_le_sqrt.mpr (by linarith)
  have B2 : B ^ 2 = 1 + v := sq_sqrt (by linarith)
  rcases lt_or_ge s (1 / 2) with h | h
  · have h1 := abs_corr_le s hw
    have h2 : |1 / B| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; exact div_le_one_of_le₀ B1 (by linarith)
    have h3 := abs_sub (corr s w) (1 / B)
    have h4 : 1 / 2 ≤ |s - 1| := by rw [abs_sub_comm]; exact (by linarith : _ ≤ 1 - s).trans (le_abs_self _)
    linarith
  · set A := √(1 + w) with hA
    set R := √(s ^ 2 + w) with hR
    have A1 : 1 ≤ A := one_le_sqrt.mpr (by linarith)
    have A2 : A ^ 2 = 1 + w := sq_sqrt (by linarith)
    have R2 : R ^ 2 = s ^ 2 + w := sq_sqrt (by positivity)
    have Rs : s ≤ R := le_sqrt_of_sq_le (by linarith)
    have R0 : 0 < R := by linarith
    have A0 : 0 < A := by linarith
    have B0 : 0 < B := by linarith
    have s0 : 0 < s := by linarith
    have wRA : w ≤ R * A := by
      refine (pow_le_pow_iff_left₀ hw (by positivity) two_ne_zero).mp ?_
      rw [mul_pow, R2, A2]; nlinarith [sq_nonneg s, mul_nonneg (sq_nonneg s) hw]
    have p1 : corr s w - 1 / A = (s - 1) * (w * (s + 1) / ((s * A + R) * (R * A))) := by
      rw [corr, ← hR]
      have : 0 < s * A + R := by positivity
      field_simp
      linear_combination s ^ 2 * A2 - R2
    have p2 : w * (s + 1) / ((s * A + R) * (R * A)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : s + 1 ≤ 2 * (s * A + R) := by nlinarith
      nlinarith [mul_le_mul wRA this (by linarith) (by positivity)]
    have p3 : |corr s w - 1 / A| ≤ 2 * |s - 1| := by
      rw [p1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ w * (s + 1) / ((s * A + R) * (R * A)))]
      nlinarith [abs_nonneg (s - 1)]
    have q1 : 1 / A - 1 / B = (v - w) * (1 / ((A + B) * (A * B))) := by
      field_simp; linear_combination B2 - A2
    have q2 : 1 / ((A + B) * (A * B)) ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (by positivity)
      nlinarith [mul_le_mul A1 B1 zero_le_one A0.le]
    have q3 : |1 / A - 1 / B| ≤ |w - v| := by
      rw [q1, abs_mul, abs_sub_comm v w, abs_of_nonneg (by positivity : 0 ≤ 1 / ((A + B) * (A * B)))]
      nlinarith
    have := abs_sub_le (corr s w) (1 / A) (1 / B)
    linarith [abs_nonneg (s - 1)]

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {a T : Ω → ℝ}

theorem integrable_corr (ha : Measurable a) (hT : Measurable T) (hT0 : ∀ ω, 0 ≤ T ω) (ν : ℝ) :
    Integrable (fun ω => corr (1 + ν * a ω) (ν ^ 2 * T ω)) P := by
  have h1 : Measurable fun ω => 1 + ν * a ω := (ha.const_mul ν).const_add 1
  have h2 : Measurable fun ω => corr (1 + ν * a ω) (ν ^ 2 * T ω) :=
    h1.div ((h1.pow_const 2).add (hT.const_mul _)).sqrt
  refine Integrable.of_bound (C := 1) h2.aestronglyMeasurable (.of_forall fun ω => ?_)
  exact abs_corr_le _ (mul_nonneg (sq_nonneg _) (hT0 ω))

/-- `prop:anu`, first claim: `|1 - r_ν - (n/2) ν²| ≤ C ν⁴` with `n = E T = D - 1`, for every `ν`.
The Gaussian enters through `E T = n`, `E[ξ₁ T] = 0` and a finite fourth moment. -/
theorem refresh_expansion (ha : Measurable a) (hT : Measurable T) (hT0 : ∀ ω, 0 ≤ T ω)
    (hi : Integrable (fun ω => (1 + a ω ^ 2 + T ω) ^ 2) P) {n : ℝ} (h1 : ∫ ω, T ω ∂P = n)
    (h2 : ∫ ω, a ω * T ω ∂P = 0) (ν : ℝ) :
    |1 - ∫ ω, corr (1 + ν * a ω) (ν ^ 2 * T ω) ∂P - n / 2 * ν ^ 2| ≤
      32 * (∫ ω, (1 + a ω ^ 2 + T ω) ^ 2 ∂P) * ν ^ 4 := by
  have iT : Integrable T P := hi.mono' hT.aestronglyMeasurable (.of_forall fun ω => by
    rw [norm_eq_abs, abs_of_nonneg (hT0 ω)]; nlinarith [sq_nonneg (a ω), hT0 ω])
  have iaT : Integrable (fun ω => a ω * T ω) P :=
    hi.mono' (ha.mul hT).aestronglyMeasurable (.of_forall fun ω => by
      rw [norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (a ω - T ω), sq_nonneg (a ω + T ω), sq_nonneg (a ω),
        hT0 ω, mul_nonneg (sq_nonneg (a ω)) (hT0 ω), sq_nonneg (a ω ^ 2)])
  have ip : Integrable (fun ω => 1 - ν ^ 2 / 2 * T ω + ν ^ 3 * (a ω * T ω)) P :=
    ((integrable_const 1).sub (iT.const_mul _)).add (iaT.const_mul _)
  have e : ∫ ω, (1 - ν ^ 2 / 2 * T ω + ν ^ 3 * (a ω * T ω)) ∂P = 1 - n / 2 * ν ^ 2 := by
    rw [integral_add (f := fun ω => 1 - ν ^ 2 / 2 * T ω) (g := fun ω => ν ^ 3 * (a ω * T ω))
        ((integrable_const 1).sub (iT.const_mul _)) (iaT.const_mul _),
      integral_sub (f := fun _ => (1 : ℝ)) (g := fun ω => ν ^ 2 / 2 * T ω)
        (integrable_const 1) (iT.const_mul _), integral_const_mul, integral_const_mul, h1, h2]
    simp; ring
  have := norm_integral_le_of_norm_le (hi.const_mul (32 * ν ^ 4))
    (f := fun ω => corr (1 + ν * a ω) (ν ^ 2 * T ω) - (1 - ν ^ 2 / 2 * T ω + ν ^ 3 * (a ω * T ω)))
    (.of_forall fun ω => by
      have := corr_expansion ν (a ω) (hT0 ω)
      rw [norm_eq_abs]; convert this using 3; ring)
  rw [integral_sub (integrable_corr ha hT hT0 ν) ip, e, integral_const_mul, norm_eq_abs,
    abs_sub_comm] at this
  convert this using 1
  · congr 1; ring
  · ring

end

/-- `prop:anu`, second claim, with `D` standing for the dimension minus one: if `ν² D → v`, then
`r_ν → (1 + v)^{-1/2}`. The Gaussian enters through `E|ξ₁| ≤ 1` and `E|T - D| ≤ √(2 D)`. -/
theorem refresh_limit {Ω : ℕ → Type*} [∀ D, MeasurableSpace (Ω D)] {P : ∀ D, Measure (Ω D)}
    [∀ D, IsProbabilityMeasure (P D)] {a T : ∀ D, Ω D → ℝ} (ha : ∀ D, Measurable (a D))
    (hT : ∀ D, Measurable (T D)) (hT0 : ∀ D ω, 0 ≤ T D ω) (ia : ∀ D, Integrable (a D) (P D))
    (iT : ∀ D, Integrable (T D) (P D)) (h1 : ∀ D, ∫ ω, |a D ω| ∂P D ≤ 1)
    (h2 : ∀ D : ℕ, ∫ ω, |T D ω - (D : ℝ)| ∂P D ≤ √(2 * D)) {ν : ℕ → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hν : Tendsto (fun D : ℕ => ν D ^ 2 * D) atTop (𝓝 v)) :
    Tendsto (fun D => ∫ ω, corr (1 + ν D * a D ω) (ν D ^ 2 * T D ω) ∂P D) atTop
      (𝓝 (1 / √(1 + v))) := by
  have hD : Tendsto (fun D : ℕ => (D : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have n2 : Tendsto (fun D => ν D ^ 2) atTop (𝓝 0) := by
    refine (hν.div_atTop hD).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with D h0
    have : (D : ℝ) ≠ 0 := by positivity
    field_simp
  have n1 : Tendsto (fun D => |ν D|) atTop (𝓝 0) := by
    have := n2.sqrt; simpa [sqrt_sq_eq_abs] using this
  have n3 : Tendsto (fun D : ℕ => ν D ^ 2 * √(2 * D)) atTop (𝓝 0) := by
    have : Tendsto (fun D : ℕ => √2 * |ν D| * √(ν D ^ 2 * D)) atTop (𝓝 (√2 * 0 * √v)) :=
      (n1.const_mul _).mul hν.sqrt
    rw [mul_zero, zero_mul] at this
    refine this.congr fun D => ?_
    rw [sqrt_mul (sq_nonneg (ν D)), sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_sq_eq_abs,
      ← sq_abs (ν D)]; ring
  have n4 : Tendsto (fun D : ℕ => |ν D ^ 2 * (D : ℝ) - v|) atTop (𝓝 0) := by
    simpa using (hν.sub_const v).abs
  have hb : Tendsto (fun D : ℕ => 4 * (|ν D| + (ν D ^ 2 * √(2 * D) +
      |ν D ^ 2 * (D : ℝ) - v|))) atTop (𝓝 0) := by
    simpa using (n1.add (n3.add n4)).const_mul 4
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun D => ?_) hb)
  have i1 : Integrable (fun ω => |ν D| * |a D ω|) (P D) := (ia D).abs.const_mul _
  have i2 : Integrable (fun ω => ν D ^ 2 * |T D ω - (D : ℝ)|) (P D) :=
    ((iT D).sub (integrable_const _)).abs.const_mul _
  have i3 : Integrable (fun _ : Ω D => |ν D ^ 2 * (D : ℝ) - v|) (P D) := integrable_const _
  have key := norm_integral_le_of_norm_le ((i1.add (i2.add i3)).const_mul 4)
    (f := fun ω => corr (1 + ν D * a D ω) (ν D ^ 2 * T D ω) - 1 / √(1 + v)) (.of_forall fun ω => by
      have h := corr_lipschitz (1 + ν D * a D ω) (mul_nonneg (sq_nonneg (ν D)) (hT0 D ω)) hv
      have e1 : |1 + ν D * a D ω - 1| = |ν D| * |a D ω| := by rw [← abs_mul]; congr 1; ring
      have e2 : |ν D ^ 2 * T D ω - v| ≤ ν D ^ 2 * |T D ω - (D : ℝ)| +
          |ν D ^ 2 * (D : ℝ) - v| := by
        have := abs_add_le (ν D ^ 2 * (T D ω - (D : ℝ))) (ν D ^ 2 * (D : ℝ) - v)
        rw [abs_mul, abs_of_nonneg (sq_nonneg (ν D))] at this
        convert this using 2; ring
      rw [e1] at h
      simp only [Pi.add_apply]
      rw [norm_eq_abs]; linarith)
  rw [integral_sub (integrable_corr (ha D) (hT D) (hT0 D) _) (integrable_const _)] at key
  simp only [integral_const, probReal_univ, one_smul] at key
  refine key.trans ?_
  have e : ∫ ω, 4 * (|ν D| * |a D ω| + (ν D ^ 2 * |T D ω - (D : ℝ)| +
      |ν D ^ 2 * (D : ℝ) - v|)) ∂P D = 4 * (|ν D| * ∫ ω, |a D ω| ∂P D +
      (ν D ^ 2 * ∫ ω, |T D ω - (D : ℝ)| ∂P D + |ν D ^ 2 * (D : ℝ) - v|)) := by
    have e2 := integral_add' i1 (i2.add i3)
    have e3 := integral_add' i2 i3
    simp only [Pi.add_apply] at e2 e3
    rw [integral_const_mul, e2, e3, integral_const_mul, integral_const_mul]
    simp
  simp only [Pi.add_apply]
  rw [e]
  have b1 := mul_le_mul_of_nonneg_left (h1 D) (abs_nonneg (ν D))
  have b2 := mul_le_mul_of_nonneg_left (h2 D) (sq_nonneg (ν D))
  linarith

end RTS.PartialRefresh
