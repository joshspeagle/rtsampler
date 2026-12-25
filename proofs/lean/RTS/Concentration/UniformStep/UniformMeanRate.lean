import RTS.Concentration.UniformStep.UniformMean

/-!
# `|E R - R_σ| ≤ C/D` with `C` independent of the step (`thm:uniform`(iii))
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

set_option maxHeartbeats 1000000 in
/-- The means of `R` and `Q` from the second moment of the distance to the fixed point. -/
theorem mean_aux {γn Γ C₀ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (C00 : 0 ≤ C₀) : ∃ h₁ C₁ : ℝ, 0 < h₁ ∧ 0 ≤ C₁ ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → h ≤ h₁ → ∀ R₀ : ℝ, |R₀ - 1| ≤ C₀ * h → LocalContraction.KK γn h R₀ 0 = 1 →
      ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ →
        Integrable (fun s => ((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2) μ → Integrable (fun s => (obs s).1) μ ∧
          |∫ s, (obs s).1 ∂μ - R₀| ≤ C₁ * (1 / d ^ 2 + ∫ s, (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2) ∂μ) ∧
          |∫ s, (obs s).2 ∂μ| ≤ C₁ * (1 / d ^ 2 + ∫ s, (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2) ∂μ) := by
  obtain ⟨Ca, ha, Ca0, ha0, ha1, HA⟩ := test_fn hγ hΓ (by norm_num : (0 : ℝ) ≤ 4) contDiff_V1 fun z hz => (cut_zero hz).1
  obtain ⟨Cb, hb, Cb0, hb0, hb1, HB⟩ := test_fn hγ hΓ (by norm_num : (0 : ℝ) ≤ 4) contDiff_V2 fun z hz => (cut_zero hz).2
  obtain ⟨Ck, hk, Ck0, hk0, hk1, hk4, HK⟩ := KK_lin hγ C00
  obtain ⟨Ct, hCt⟩ : ∃ Ct, Ct = Ca + Cb := ⟨_, rfl⟩
  have Ct0 : 0 ≤ Ct := by rw [hCt]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = 16 * Ct + 9 * Ck + 4 * Γ + 8 := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨min (min ha hb) (min hk (1 / (2 * (Γ + Ck + 1)))), (4 + 12 * Γ + 6 * Ck) * A + 3 * A, by positivity, by positivity, ?_⟩
  intro E _ _ _ _ _ h σ d κ ν P hh R₀ hR hK μ hμ St iq
  have h0 := P.par.h0
  have hha : h ≤ ha := (hh.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hhb : h ≤ hb := (hh.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hhk : h ≤ hk := (hh.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h1 : h ≤ 1 := hha.trans ha1
  have hs : h * (2 * (Γ + Ck + 1)) ≤ 1 := by
    have := (hh.trans (min_le_right _ _)).trans (min_le_right _ _); rwa [le_div_iff₀ (by positivity)] at this
  have hΓh : Γ * h ≤ 1 / 2 := by have := mul_nonneg h0.le Ck0; linarith
  have hCk : h * Ck ≤ 1 / 2 := by have := mul_nonneg h0.le hΓ; linarith
  obtain ⟨g, g0, g1, hg⟩ := DstarLocal.Reg.refresh P
  have gh : g * h ≤ 1 / 2 := (mul_le_mul_of_nonneg_right g1 h0.le).trans hΓh
  obtain ⟨l, m, hl, hl', hm, HL⟩ := HK h R₀ h0 hhk hR hK
  have hR4 : |R₀ - 1| ≤ 1 / 4 := hR.trans ((mul_le_mul_of_nonneg_left hhk C00).trans hk4)
  obtain ⟨i, hi⟩ : ∃ i, i = 1 / d ^ 2 := ⟨_, rfl⟩
  have i0 : 0 ≤ i := by rw [hi]; positivity
  have hhi : h / d ^ 2 = h * i := by rw [hi]; ring
  -- near the fixed point the cut-off is inactive
  have near : ∀ s : E × Dir E, |(obs s).1 - R₀| ≤ 1 / 4 → |(obs s).2| ≤ 1 / 4 → ‖s.1‖ < √4 + 1 ∧ (obs s).1 ≤ 3 ∧
      (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).1 ≤ 3 ∧
      (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).1 = (obs s).1 + 2 * h * (obs s).2 + h ^ 2 *
          (1 - LocalContraction.KK γn h (obs s).1 (obs s).2) ∧
      (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).2 = (1 - g * h) * ((obs s).2 + h * (1 - LocalContraction.KK γn h (obs s).1 (obs s).2)) ∧
      |LocalContraction.KK γn h (obs s).1 (obs s).2 - 1 - (l * ((obs s).1 - R₀) + m * (obs s).2)| ≤
        Ck * (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2) := fun s h2 h3 => by
    have k := HL _ _ h2 h3
    have e1 : (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).1 = (obs s).1 + 2 * h * (obs s).2 + h ^ 2 *
        (1 - LocalContraction.KK γn h (obs s).1 (obs s).2) := by
      simp only [Fl]; rw [P.s_eq, F1_eq]
    have e2 : (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).2 = (1 - g * h) * ((obs s).2 + h *
        (1 - LocalContraction.KK γn h (obs s).1 (obs s).2)) := by
      simp only [Fl]; rw [P.s_eq, hg, F2_eq]
    have eR : (obs s).1 = ‖s.1‖ ^ 2 := rfl
    obtain ⟨a1, a2⟩ := abs_le.mp h2
    obtain ⟨b1, b2⟩ := abs_le.mp h3
    obtain ⟨r1, r2⟩ := abs_le.mp hR4
    have R3 : (obs s).1 ≤ 3 / 2 := by linarith
    refine ⟨?_, by linarith, ?_, e1, e2, k⟩
    · have : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
      rw [this]
      have : ‖s.1‖ ≤ 2 := by
        refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
        rw [← eR]; linarith
      linarith
    · rw [e1]
      generalize (obs s).1 = R at *
      generalize (obs s).2 = Q at *
      generalize LocalContraction.KK γn h R Q = K at *
      have u2 : (R - R₀) ^ 2 + Q ^ 2 ≤ 1 / 8 := by
        have x1 := sq_le_sq' a1 a2
        have x2 := sq_le_sq' b1 b2
        linarith
      have k1 := (abs_le.mp k).1
      have k2 : |l * (R - R₀) + m * Q| ≤ Ck / 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ l)]
        have y1 := mul_le_mul hl' h2 (abs_nonneg _) Ck0
        have y2 := mul_le_mul hm h3 (abs_nonneg _) Ck0
        linarith
      have k3 := (abs_le.mp k2).1
      have k4 := mul_le_mul_of_nonneg_left u2 Ck0
      have k5 : 1 - K ≤ Ck := by linarith
      have k6 : h ^ 2 * (1 - K) ≤ 1 / 2 := by
        have z1 := mul_le_mul_of_nonneg_left k5 (sq_nonneg h)
        have z2 : h ^ 2 * Ck ≤ h * Ck := by
          have : h ^ 2 ≤ h := by nlinarith
          exact mul_le_mul_of_nonneg_right this Ck0
        linarith
      have k7 : 2 * h * Q ≤ 1 / 2 := by nlinarith
      linarith
  have mo := measurable_obs (E := E)
  have m1 : Measurable fun s : E × Dir E => V1 (obs s) := contDiff_V1.continuous.measurable.comp mo
  have m2 : Measurable fun s : E × Dir E => V2 (obs s) := contDiff_V2.continuous.measurable.comp mo
  obtain ⟨j1, S1⟩ := stat_integral (μ := μ) (P := NL E) (st := fun s ω => step h σ d κ ν s ω) measurable_step St m1
    fun s => (cut_bdd (obs_le s)).1
  obtain ⟨j2, S2⟩ := stat_integral (μ := μ) (P := NL E) (st := fun s ω => step h σ d κ ν s ω) measurable_step St m2
    fun s => (cut_bdd (obs_le s)).2
  -- integrability of the coordinates
  have iu : Integrable (fun s : E × Dir E => (obs s).1 - R₀) μ := by
    refine ((integrable_const (1 : ℝ)).add iq).mono' (by fun_prop) (.of_forall fun s => ?_)
    rw [Real.norm_eq_abs]
    change |(obs s).1 - R₀| ≤ 1 + (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2)
    nlinarith [sq_abs ((obs s).1 - R₀), sq_nonneg (|(obs s).1 - R₀| - 1), sq_nonneg (obs s).2]
  have iv : Integrable (fun s : E × Dir E => (obs s).2) μ := by
    refine ((integrable_const (1 : ℝ)).add iq).mono' (by fun_prop) (.of_forall fun s => ?_)
    rw [Real.norm_eq_abs]
    change |(obs s).2| ≤ 1 + (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2)
    nlinarith [sq_abs (obs s).2, sq_nonneg (|(obs s).2| - 1), sq_nonneg ((obs s).1 - R₀)]
  have iR : Integrable (fun s : E × Dir E => (obs s).1) μ := by
    have := iu.add (integrable_const R₀)
    refine this.congr (.of_forall fun s => ?_)
    simp
  obtain ⟨a, ea⟩ : ∃ a, a = ∫ s, ((obs s).1 - R₀) ∂μ := ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ b, b = ∫ s, (obs s).2 ∂μ := ⟨_, rfl⟩
  obtain ⟨M, eM⟩ : ∃ M, M = ∫ s, (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2) ∂μ := ⟨_, rfl⟩
  have ea' : ∫ s, (obs s).1 ∂μ - R₀ = a := by rw [ea, integral_sub iR (integrable_const _)]; simp
  rw [ea', ← eb, ← eM, ← hi]
  have iL : Integrable (fun s : E × Dir E => l * ((obs s).1 - R₀) + m * (obs s).2) μ := (iu.const_mul l).add (iv.const_mul m)
  have eL : ∫ s, (l * ((obs s).1 - R₀) + m * (obs s).2) ∂μ = l * a + m * b := by
    rw [integral_add (iu.const_mul l) (iv.const_mul m), integral_const_mul, integral_const_mul, ea, eb]
  have iB : Integrable (fun s : E × Dir E => A * h * (i + (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2))) μ :=
    ((integrable_const i).add iq).const_mul _
  have eB : ∫ s, A * h * (i + (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2)) ∂μ = A * h * (i + M) := by
    rw [integral_const_mul, integral_add (integrable_const i) iq, eM]; simp
  -- the equation from `Q`
  have E1 : |g * b + (1 - g * h) * (l * a + m * b)| ≤ A * (i + M) := by
    have i1 : Integrable (fun s : E × Dir E => g * (obs s).2 + (1 - g * h) * (l * ((obs s).1 - R₀) + m * (obs s).2)) μ :=
      (iv.const_mul g).add (iL.const_mul _)
    have e : ∫ s, (∫ ω, V1 (obs (step h σ d κ ν s ω)) ∂NL E - V1 (obs s) + h * (g * (obs s).2 + (1 - g * h) *
        (l * ((obs s).1 - R₀) + m * (obs s).2))) ∂μ = h * (g * b + (1 - g * h) * (l * a + m * b)) := by
      rw [integral_add j1 (i1.const_mul h), S1, integral_const_mul, integral_add (iv.const_mul g) (iL.const_mul _),
        integral_const_mul, integral_const_mul, eL, eb, zero_add]
    have t : |h * (g * b + (1 - g * h) * (l * a + m * b))| ≤ A * h * (i + M) := by
      rw [← e, ← eB]
      refine (abs_integral_le_integral_abs).trans (integral_mono (j1.add (i1.const_mul h)).abs iB fun s => ?_)
      rw [hA]
      refine point_Q (F := (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).2) (K := LocalContraction.KK γn h (obs s).1 (obs s).2) Ct0 g0 g1 h0.le
        (by linarith) hl hl' hm i0 ?_ fun h2 h3 => ?_
      · refine (HA E h σ d κ ν P hha s).1.trans (mul_le_mul_of_nonneg_right ?_ h0.le)
        rw [hCt]; linarith
      · obtain ⟨n1, n2, n3, -, n5, n6⟩ := near s h2 h3
        have x := (HA E h σ d κ ν P hha s).2 n1
        rw [(cut_one n3).1, hhi] at x
        refine ⟨x.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)), (cut_one n2).1, n5, n6⟩
        rw [hCt]; linarith
    rw [abs_mul, abs_of_pos h0] at t
    have : h * |g * b + (1 - g * h) * (l * a + m * b)| ≤ h * (A * (i + M)) := by linarith
    exact le_of_mul_le_mul_left this h0
  -- the equation from `R`
  have E2 : |2 * b - h * (l * a + m * b)| ≤ A * (i + M) := by
    have i1 : Integrable (fun s : E × Dir E => 2 * (obs s).2 - h * (l * ((obs s).1 - R₀) + m * (obs s).2)) μ :=
      (iv.const_mul 2).sub (iL.const_mul _)
    have e : ∫ s, (∫ ω, V2 (obs (step h σ d κ ν s ω)) ∂NL E - V2 (obs s) - h * (2 * (obs s).2 - h *
        (l * ((obs s).1 - R₀) + m * (obs s).2))) ∂μ = -(h * (2 * b - h * (l * a + m * b))) := by
      rw [integral_sub j2 (i1.const_mul h), S2, integral_const_mul, integral_sub (iv.const_mul 2) (iL.const_mul _),
        integral_const_mul, integral_const_mul, eL, eb, zero_sub]
    have t : |h * (2 * b - h * (l * a + m * b))| ≤ A * h * (i + M) := by
      rw [← abs_neg, ← e, ← eB]
      refine (abs_integral_le_integral_abs).trans (integral_mono (j2.sub (i1.const_mul h)).abs iB fun s => ?_)
      rw [hA]
      refine point_R (F := (Fl h σ (ν ^ 2 * d ^ 2) (obs s)).1) (K := LocalContraction.KK γn h (obs s).1 (obs s).2)
          (R := (obs s).1)
        Ct0 hΓ h0.le h1 hl hl' hm i0 ?_ fun h2 h3 => ?_
      · refine (HB E h σ d κ ν P hhb s).1.trans (mul_le_mul_of_nonneg_right ?_ h0.le)
        rw [hCt]; linarith
      · obtain ⟨n1, n2, n3, n4, -, n6⟩ := near s h2 h3
        have x := (HB E h σ d κ ν P hhb s).2 n1
        rw [(cut_one n3).2, hhi] at x
        refine ⟨x.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)), (cut_one n2).2, n4, n6⟩
        rw [hCt]; linarith
    rw [abs_mul, abs_of_pos h0] at t
    have : h * |2 * b - h * (l * a + m * b)| ≤ h * (A * (i + M)) := by linarith
    exact le_of_mul_le_mul_left this h0
  obtain ⟨r1, r2⟩ := solve_two g0 g1 h0.le h1 hΓh hl hm E1 E2
  have M0 : 0 ≤ i + M := by
    have : 0 ≤ M := by rw [eM]; exact integral_nonneg fun s => by positivity
    linarith
  have x1 : 0 ≤ A * (i + M) := mul_nonneg A0 M0
  have x2 : 0 ≤ (4 + 12 * Γ + 6 * Ck) * (A * (i + M)) := by positivity
  exact ⟨iR, by linarith, by linarith⟩

end RTS.DstarMeanRate
