import RTS.Concentration.UniformStep.UniformMean

/-!
# Tools for the mean of a stationary law (`thm:uniform`(iii)): the two test functions and their cut-off
-/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.DstarMeanRate

open Sampler NoisyStep DstarNear StepMoments LyapunovStep LocalContraction DstarState DstarMean DstarJoint

/-- A bounded function has the same mean before and after a step under a stationary law. -/
theorem stat_integral {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {μ : Measure S} {P : Measure Ω} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure P] {st : S → Ω → S} (mst : Measurable fun p : S × Ω => st p.1 p.2)
    (hμ : (μ.prod P).map (fun p => st p.1 p.2) = μ) {f : S → ℝ} (mf : Measurable f) {B : ℝ} (hB : ∀ s, |f s| ≤ B) :
    Integrable (fun s => ∫ ω, f (st s ω) ∂P - f s) μ ∧ ∫ s, (∫ ω, f (st s ω) ∂P - f s) ∂μ = 0 := by
  have i1 : Integrable f μ := integrable_bdd mf ⟨B, hB⟩
  have mc : Measurable fun p : S × Ω => f (st p.1 p.2) := mf.comp mst
  have ic : Integrable (fun p : S × Ω => f (st p.1 p.2)) (μ.prod P) := integrable_bdd mc ⟨B, fun p => hB _⟩
  have e1 : ∫ s, f s ∂μ = ∫ s, ∫ ω, f (st s ω) ∂P ∂μ := by
    conv_lhs => rw [← hμ]
    rw [integral_map mst.aemeasurable mf.aestronglyMeasurable, integral_prod _ ic]
  have i2 : Integrable (fun s => ∫ ω, f (st s ω) ∂P) μ := ic.integral_prod_left
  exact ⟨i2.sub i1, by rw [integral_sub i2 i1, ← e1, sub_self]⟩

/-- The two linear equations for the means. -/
theorem solve_two {a b X g Γ h l m C : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ Γ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hΓ : Γ * h ≤ 1 / 2)
    (hl : 1 / 2 ≤ l) (hm : |m| ≤ C) (e1 : |g * b + (1 - g * h) * (l * a + m * b)| ≤ X)
    (e2 : |2 * b - h * (l * a + m * b)| ≤ X) : |b| ≤ 3 * X ∧ |a| ≤ (4 + 12 * Γ + 6 * C) * X := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = l * a + m * b := ⟨_, rfl⟩
  rw [← hY] at e1 e2
  have b0 := abs_nonneg b
  have Y0 := abs_nonneg Y
  have Γ0 : 0 ≤ Γ := g0.trans g1
  have X0 : 0 ≤ X := (abs_nonneg _).trans e1
  have gh : g * h ≤ 1 / 2 := (mul_le_mul_of_nonneg_right g1 h0).trans hΓ
  have x1 : (1 - g * h) * |Y| ≤ X + Γ * |b| := by
    have t := abs_sub (g * b + (1 - g * h) * Y) (g * b)
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by linarith), abs_mul, abs_of_nonneg g0] at t
    have := mul_le_mul_of_nonneg_right g1 b0
    linarith
  have x2 : |Y| ≤ 2 * X + 2 * (Γ * |b|) := by
    have := mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ 1 - g * h) Y0; linarith
  have x3 : 2 * |b| ≤ X + h * |Y| := by
    have t := abs_add_le (2 * b - h * Y) (h * Y)
    rw [sub_add_cancel, abs_mul, abs_two, abs_mul, abs_of_nonneg h0] at t
    linarith
  have x4 : |b| ≤ 3 * X := by
    have t1 := mul_le_mul_of_nonneg_left x2 h0
    have t2 := mul_le_mul_of_nonneg_right h1 X0
    have t3 := mul_le_mul_of_nonneg_right hΓ b0
    linarith
  refine ⟨x4, ?_⟩
  have x5 : l * |a| ≤ |Y| + C * |b| := by
    have t := abs_sub Y (m * b)
    rw [hY, add_sub_cancel_right, ← hY, abs_mul, abs_of_nonneg (by linarith), abs_mul] at t
    have := mul_le_mul_of_nonneg_right hm b0
    linarith
  have x6 := mul_le_mul_of_nonneg_right hl (abs_nonneg a)
  have x7 := mul_le_mul_of_nonneg_left x4 Γ0
  have x8 := mul_le_mul_of_nonneg_left x4 ((abs_nonneg _).trans hm)
  linarith

/-- The error of the linear part, near and far from the fixed point, for the direction coordinate. -/
theorem point_Q {I Vz F K u v g Γ h l m Ct Ck i : ℝ} (Ct0 : 0 ≤ Ct) (g0 : 0 ≤ g) (g1 : g ≤ Γ) (h0 : 0 ≤ h) (gh : g * h ≤ 1)
    (hl : 1 / 2 ≤ l) (hl' : l ≤ Ck) (hm : |m| ≤ Ck) (i0 : 0 ≤ i) (c1 : |I - Vz| ≤ Ct * h)
    (near : |u| ≤ 1 / 4 → |v| ≤ 1 / 4 → |I - F| ≤ Ct * (h * i) ∧ Vz = v ∧ F = (1 - g * h) * (v + h * (1 - K)) ∧
      |K - 1 - (l * u + m * v)| ≤ Ck * (u ^ 2 + v ^ 2)) :
    |I - Vz + h * (g * v + (1 - g * h) * (l * u + m * v))| ≤ (16 * Ct + 9 * Ck + 4 * Γ + 8) * h * (i + (u ^ 2 + v ^ 2)) := by
  have Ck0 : 0 ≤ Ck := (abs_nonneg _).trans hm
  have Γ0 : 0 ≤ Γ := g0.trans g1
  have q0 : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  have ρ0 : 0 ≤ 1 - g * h := by linarith
  have ρ1 : 1 - g * h ≤ 1 := by linarith [mul_nonneg g0 h0]
  by_cases hn : |u| ≤ 1 / 4 ∧ |v| ≤ 1 / 4
  · obtain ⟨a1, a2, a3, a4⟩ := near hn.1 hn.2
    have e : I - Vz + h * (g * v + (1 - g * h) * (l * u + m * v)) = (I - F) - (1 - g * h) * h * (K - 1 - (l * u + m * v)) := by
      rw [a2, a3]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg ρ0 h0)]
    have t1 : (1 - g * h) * h * |K - 1 - (l * u + m * v)| ≤ 1 * h * (Ck * (u ^ 2 + v ^ 2)) := by gcongr
    have t2 : 0 ≤ (15 * Ct + 9 * Ck + 4 * Γ + 8) * (h * i) := by positivity
    have t3 : 0 ≤ (16 * Ct + 8 * Ck + 4 * Γ + 8) * (h * (u ^ 2 + v ^ 2)) := by positivity
    linarith
  · have q1 : 1 / 16 ≤ u ^ 2 + v ^ 2 := by
      by_contra hc
      have hc := not_le.mp hc
      exact hn ⟨abs_le_of_sq_le_sq (by linarith [sq_nonneg v]) (by norm_num),
          abs_le_of_sq_le_sq (by linarith [sq_nonneg u]) (by norm_num)⟩
    have u1 : |u| ≤ 4 * (u ^ 2 + v ^ 2) := by
      have := sq_abs u; nlinarith [sq_nonneg (|u| - 1 / 4), sq_nonneg v]
    have v1 : |v| ≤ 4 * (u ^ 2 + v ^ 2) := by
      have := sq_abs v; nlinarith [sq_nonneg (|v| - 1 / 4), sq_nonneg u]
    have t0 : |g * v + (1 - g * h) * (l * u + m * v)| ≤ (4 * Γ + 8 * Ck) * (u ^ 2 + v ^ 2) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg g0, abs_mul, abs_of_nonneg ρ0]
      have s1 : g * |v| ≤ Γ * (4 * (u ^ 2 + v ^ 2)) := by gcongr
      have s2 : |l * u + m * v| ≤ Ck * (4 * (u ^ 2 + v ^ 2)) + Ck * (4 * (u ^ 2 + v ^ 2)) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (by linarith)]; gcongr
        · rw [abs_mul]; gcongr
      have s3 := mul_le_mul ρ1 s2 (abs_nonneg _) zero_le_one
      linarith
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg h0]
    have t1 := mul_le_mul_of_nonneg_left t0 h0
    have t2 := mul_le_mul_of_nonneg_left q1 (by positivity : 0 ≤ 16 * (Ct * h))
    have t3 : 0 ≤ (16 * Ct + 9 * Ck + 4 * Γ + 8) * (h * i) := by positivity
    have t4 : 0 ≤ (Ck + 8) * (h * (u ^ 2 + v ^ 2)) := by positivity
    linarith

/-- The same for the radius. -/
theorem point_R {I Vz F K R u v Γ h l m Ct Ck i : ℝ} (Ct0 : 0 ≤ Ct) (Γ0 : 0 ≤ Γ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hl : 1 / 2 ≤ l) (hl' : l ≤ Ck) (hm : |m| ≤ Ck) (i0 : 0 ≤ i) (c1 : |I - Vz| ≤ Ct * h)
    (near : |u| ≤ 1 / 4 → |v| ≤ 1 / 4 → |I - F| ≤ Ct * (h * i) ∧ Vz = R ∧ F = R + 2 * h * v + h ^ 2 * (1 - K) ∧
      |K - 1 - (l * u + m * v)| ≤ Ck * (u ^ 2 + v ^ 2)) :
    |I - Vz - h * (2 * v - h * (l * u + m * v))| ≤ (16 * Ct + 9 * Ck + 4 * Γ + 8) * h * (i + (u ^ 2 + v ^ 2)) := by
  have Ck0 : 0 ≤ Ck := (abs_nonneg _).trans hm
  have q0 : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  by_cases hn : |u| ≤ 1 / 4 ∧ |v| ≤ 1 / 4
  · obtain ⟨a1, a2, a3, a4⟩ := near hn.1 hn.2
    have e : I - Vz - h * (2 * v - h * (l * u + m * v)) = (I - F) - h * h * (K - 1 - (l * u + m * v)) := by
      rw [a2, a3]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg h0 h0)]
    have t1 : h * h * |K - 1 - (l * u + m * v)| ≤ 1 * h * (Ck * (u ^ 2 + v ^ 2)) := by gcongr
    have t2 : 0 ≤ (15 * Ct + 9 * Ck + 4 * Γ + 8) * (h * i) := by positivity
    have t3 : 0 ≤ (16 * Ct + 8 * Ck + 4 * Γ + 8) * (h * (u ^ 2 + v ^ 2)) := by positivity
    linarith
  · have q1 : 1 / 16 ≤ u ^ 2 + v ^ 2 := by
      by_contra hc
      have hc := not_le.mp hc
      exact hn ⟨abs_le_of_sq_le_sq (by linarith [sq_nonneg v]) (by norm_num),
          abs_le_of_sq_le_sq (by linarith [sq_nonneg u]) (by norm_num)⟩
    have u1 : |u| ≤ 4 * (u ^ 2 + v ^ 2) := by
      have := sq_abs u; nlinarith [sq_nonneg (|u| - 1 / 4), sq_nonneg v]
    have v1 : |v| ≤ 4 * (u ^ 2 + v ^ 2) := by
      have := sq_abs v; nlinarith [sq_nonneg (|v| - 1 / 4), sq_nonneg u]
    have t0 : |2 * v - h * (l * u + m * v)| ≤ (8 + 8 * Ck) * (u ^ 2 + v ^ 2) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_two, abs_mul, abs_of_nonneg h0]
      have s2 : |l * u + m * v| ≤ Ck * (4 * (u ^ 2 + v ^ 2)) + Ck * (4 * (u ^ 2 + v ^ 2)) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (by linarith)]; gcongr
        · rw [abs_mul]; gcongr
      have s3 := mul_le_mul h1 s2 (abs_nonneg _) zero_le_one
      linarith
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg h0]
    have t1 := mul_le_mul_of_nonneg_left t0 h0
    have t2 := mul_le_mul_of_nonneg_left q1 (by positivity : 0 ≤ 16 * (Ct * h))
    have t3 : 0 ≤ (16 * Ct + 9 * Ck + 4 * Γ + 8) * (h * i) := by positivity
    have t4 : 0 ≤ (Ck + 4 * Γ) * (h * (u ^ 2 + v ^ 2)) := by positivity
    linarith

/-- Cut-off coordinates. -/
noncomputable def V1 (z : ℝ × ℝ) : ℝ := smoothTransition (4 - z.1) * z.2
noncomputable def V2 (z : ℝ × ℝ) : ℝ := smoothTransition (4 - z.1) * z.1

theorem contDiff_cut : ContDiff ℝ 2 fun z : ℝ × ℝ => smoothTransition (4 - z.1) :=
  smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ 2 fun z : ℝ × ℝ => 4 - z.1)
theorem contDiff_V1 : ContDiff ℝ 2 V1 := contDiff_cut.mul contDiff_snd
theorem contDiff_V2 : ContDiff ℝ 2 V2 := contDiff_cut.mul contDiff_fst
theorem cut_zero {z : ℝ × ℝ} (h : 4 ≤ z.1) : V1 z = 0 ∧ V2 z = 0 := by
  simp only [V1, V2]; rw [smoothTransition.zero_of_nonpos (by linarith)]; simp
theorem cut_one {z : ℝ × ℝ} (h : z.1 ≤ 3) : V1 z = z.2 ∧ V2 z = z.1 := by
  simp only [V1, V2]; rw [smoothTransition.one_of_one_le (by linarith)]; simp
theorem cut_bdd {z : ℝ × ℝ} (h : z.2 ^ 2 ≤ z.1) : |V1 z| ≤ 4 ∧ |V2 z| ≤ 4 := by
  rcases le_total 4 z.1 with h4 | h4
  · obtain ⟨a, b⟩ := cut_zero h4; rw [a, b]; norm_num
  have a0 := smoothTransition.nonneg (4 - z.1)
  have a1 := smoothTransition.le_one (4 - z.1)
  have r0 : 0 ≤ z.1 := (sq_nonneg _).trans h
  have q : |z.2| ≤ 4 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  simp only [V1, V2]
  rw [abs_mul, abs_mul, abs_of_nonneg a0, abs_of_nonneg r0]
  exact ⟨(mul_le_of_le_one_left (abs_nonneg _) a1).trans q, (mul_le_of_le_one_left r0 a1).trans h4⟩

end RTS.DstarMeanRate
