import RTS.Concentration.UniformStep.UniformCoreDecrease
import RTS.Concentration.UniformStep.UniformExistence
import RTS.Concentration.UniformStep.UniformJointLimit

/-!
# The mean with a constant that does not depend on the step (`thm:uniform`(iii))

`KK_lin`: the scalar `K` of the limit map has a second-order expansion at the fixed point, uniformly in the step.
`StepUMean.mean_auxK` uses it for `|E R - R_σ| + |E Q| ≤ C/D` for every stationary law, with `C` independent of `h`.
-/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.DstarMean

open Sampler NoisyStep DstarNear StepMoments LyapunovStep LocalContraction DstarState DstarObs DstarFlow DstarCore DstarSmooth

theorem near_two_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → ℝ} {a b ε C l m : ℝ}
    {K K' : ℕ → ℝ} {V : ℝ × ℝ → ℝ} (hf : Near P ε K f a) (hg : Near P ε K' g b) (mV : Measurable V) (ε0 : 0 ≤ ε)
    (hl : |l| ≤ C) (hm : |m| ≤ C)
    (h : ∀ ω, |V (f ω, g ω) - V (a, b) - (l * (f ω - a) + m * (g ω - b))| ≤ C * ((f ω - a) ^ 2 + (g ω - b) ^ 2)) :
    |∫ ω, V (f ω, g ω) ∂P - V (a, b)| ≤ C * (|K 0| + |K' 0| + |K 1| + |K' 1|) * ε := by
  have h1 := near_two hf hg mV ε0 hl hm h
  have h2 := near_two (V := fun z => -V z) (C := C) (l := -l)
      (m := -m) hf hg mV.neg ε0 (by rwa [abs_neg]) (by rwa [abs_neg]) fun ω => by
    have := h ω
    rw [← abs_neg] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; ring
  rw [integral_neg] at h2
  rw [abs_le]; constructor <;> linarith

/-! ### The scalar of the limit map at the fixed point -/

/-- `K(R, Q)` as a function of `(R, Q, h)` that is smooth through `h = 0`. -/
noncomputable def Xs (γn : ℝ) (y : ℝ × ℝ × ℝ) : ℝ := y.2.2 ^ 2 * (y.1 + y.2.2 * y.2.1 + y.2.2 ^ 2 / 4) + 2 * γn * y.2.2
noncomputable def Ws (y : ℝ × ℝ × ℝ) : ℝ := -(y.2.2 * (y.2.1 + y.2.2 / 2))
noncomputable def Kf (γn : ℝ) (y : ℝ × ℝ × ℝ) : ℝ :=
  ((y.1 - y.2.1 ^ 2) * S 1 (Xs γn y) + 2 * γn * S 2 (Xs γn y) * (y.2.1 + y.2.2 / 2)) * (Zt (Ws y) (Xs γn y))⁻¹

theorem Ws_le {γn : ℝ} (hγ : 0 < γn) {R Q h : ℝ} (h0 : 0 ≤ h) (hQ : Q ^ 2 ≤ R) : Ws (R, Q, h) ^ 2 ≤ Xs γn (R, Q, h) := by
  simp only [Ws, Xs]
  have h1 := mul_nonneg (sq_nonneg h) (by linarith : 0 ≤ R - Q ^ 2)
  have h2 : 0 ≤ 2 * γn * h := by positivity
  nlinarith

theorem KK_eq_Kf {γn h R Q : ℝ} (hγ : 0 < γn) (h0 : 0 < h) (hQ : Q ^ 2 ≤ R) : KK γn h R Q = Kf γn (R, Q, h) := by
  have ex : xx h (2 * γn * h) R Q = Xs γn (R, Q, h) := by simp only [xx, rr, Xs]
  have x0 : 0 < Xs γn (R, Q, h) := by
    have h1 := mul_nonneg (sq_nonneg h) (by linarith : 0 ≤ R - Q ^ 2)
    have h2 : 0 < 2 * γn * h := by positivity
    have h3 := mul_nonneg (sq_nonneg h) (sq_nonneg (Q + h / 2))
    simp only [Xs]; nlinarith
  have e2 : 1 + Xs γn (R, Q, h) * a2 (Xs γn (R, Q, h)) = cosh √(Xs γn (R, Q, h)) := by rw [a2]; field_simp; ring
  rw [LocalContraction.KK, NN, ZZ, ex, Kf, Zt, S_one x0, S_two x0, e2, div_eq_mul_inv]
  simp only [pp, Ws]
  congr 2; ring

/-- Second-order expansion in the first two of three variables. -/
theorem expand_three {f : ℝ × ℝ × ℝ → ℝ} {U B : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hB : IsCompact B) (hc : Convex ℝ B) (hBU : B ⊆ U) :
    ∃ C, 0 ≤ C ∧ ∀ x₀ y₀ h : ℝ, (x₀, y₀, h) ∈ B → ∃ l m : ℝ, |l| ≤ C ∧ |m| ≤ C ∧ ∀ x y : ℝ, (x, y, h) ∈ B →
      |f (x, y, h) - f (x₀, y₀, h) - (l * (x - x₀) + m * (y - y₀))| ≤ C * ((x - x₀) ^ 2 + (y - y₀) ^ 2) := by
  obtain ⟨C, C0, H⟩ := expand_on hU hf hB hc hBU
  refine ⟨C, C0, fun x₀ y₀ h ha => ?_⟩
  obtain ⟨-, L, hL, HL⟩ := H _ ha
  have n1 : ‖((1 : ℝ), (0 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have n2 : ‖((0 : ℝ), (1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  refine ⟨L (1, 0, 0), L (0, 1, 0), ?_, ?_, fun x y hb => ?_⟩
  · have := L.le_opNorm (1, 0, 0); rw [n1, mul_one] at this; exact this.trans hL
  · have := L.le_opNorm (0, 1, 0); rw [n2, mul_one] at this; exact this.trans hL
  have := HL _ hb
  have e : ((x, y, h) : ℝ × ℝ × ℝ) - (x₀, y₀, h) = (x - x₀) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      (y - y₀) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
    ext <;> simp
  have e1 : L ((x, y, h) - (x₀, y₀, h)) = L (1, 0, 0) * (x - x₀) + L (0, 1, 0) * (y - y₀) := by
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [e1] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ C0)
  have e2 : ‖((x, y, h) : ℝ × ℝ × ℝ) - (x₀, y₀, h)‖ = max |x - x₀| |y - y₀| := by simp [Prod.norm_def]
  rw [e2]
  rcases max_cases |x - x₀| |y - y₀| with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e, sq_abs]
  · linarith [sq_nonneg (y - y₀)]
  · linarith [sq_nonneg (x - x₀)]

theorem contDiff_Xs (γn : ℝ) : ContDiff ℝ 2 (Xs γn) := by unfold Xs; fun_prop
theorem contDiff_Ws : ContDiff ℝ 2 Ws := by unfold Ws; fun_prop
theorem contDiff_ZW (γn : ℝ) : ContDiff ℝ 2 fun y => Zt (Ws y) (Xs γn y) := by
  have s1 : ContDiff ℝ 2 fun y => S 1 (Xs γn y) := (contDiff_S 1).comp (contDiff_Xs γn)
  have s2 : ContDiff ℝ 2 fun y => S 2 (Xs γn y) := (contDiff_S 2).comp (contDiff_Xs γn)
  unfold Zt
  exact (contDiff_const.add ((contDiff_Xs γn).mul s2)).add (contDiff_Ws.mul s1)

theorem contDiffOn_Kf (γn : ℝ) : ContDiffOn ℝ 2 (Kf γn) {y | Zt (Ws y) (Xs γn y) ≠ 0} := by
  have s1 : ContDiff ℝ 2 fun y => S 1 (Xs γn y) := (contDiff_S 1).comp (contDiff_Xs γn)
  have s2 : ContDiff ℝ 2 fun y => S 2 (Xs γn y) := (contDiff_S 2).comp (contDiff_Xs γn)
  have c1 : ContDiff ℝ 2 fun y : ℝ × ℝ × ℝ => y.1 - y.2.1 ^ 2 := by fun_prop
  have c2 : ContDiff ℝ 2 fun y : ℝ × ℝ × ℝ => y.2.1 + y.2.2 / 2 := by fun_prop
  exact ((c1.mul s1).add ((contDiff_const.mul s2).mul c2)).contDiffOn.mul ((contDiff_ZW γn).contDiffOn.inv fun _ h => h)

theorem Kf_expand {γn : ℝ} (hγ : 0 < γn) : ∃ C, 0 ≤ C ∧ ∀ R₀ h : ℝ, |R₀ - 1| ≤ 1 / 2 → 0 ≤ h → h ≤ 1 → ∃ l m : ℝ, |l| ≤ C ∧
    |m| ≤ C ∧
    ∀ R Q : ℝ, |R - 1| ≤ 1 / 2 → |Q| ≤ 1 / 2 →
      |Kf γn (R, Q, h) - Kf γn (R₀, 0, h) - (l * (R - R₀) + m * Q)| ≤ C * ((R - R₀) ^ 2 + Q ^ 2) := by
  obtain ⟨B, hB⟩ : ∃ B : Set (ℝ × ℝ × ℝ), B = Icc (1 / 2) (3 / 2) ×ˢ (Icc (-(1 / 2)) (1 / 2) ×ˢ Icc 0 1) := ⟨_, rfl⟩
  have kB : IsCompact B := by rw [hB]; exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have vB : Convex ℝ B := by rw [hB]; exact (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have mB : ∀ R Q h : ℝ, |R - 1| ≤ 1 / 2 → |Q| ≤ 1 / 2 → 0 ≤ h → h ≤ 1 → (R, Q, h) ∈ B := fun R Q h h1 h2 h3 h4 => by
    have a := abs_le.mp h1
    have b := abs_le.mp h2
    rw [hB]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h3, h4⟩
  have sB : B ⊆ {y | Zt (Ws y) (Xs γn y) ≠ 0} := fun y hy => by
    obtain ⟨R, Q, h⟩ := y
    rw [hB] at hy
    have a1 : 1 / 2 ≤ R := hy.1.1
    have b1 : -(1 / 2) ≤ Q := hy.2.1.1
    have b2 : Q ≤ 1 / 2 := hy.2.1.2
    have c1 : 0 ≤ h := hy.2.2.1
    have hQ : Q ^ 2 ≤ R := by nlinarith
    exact (Zt_pos (Ws_le hγ c1 hQ)).ne'
  obtain ⟨C, C0, H⟩ := expand_three (isOpen_ne_fun (contDiff_ZW γn).continuous continuous_const) (contDiffOn_Kf γn) kB vB sB
  refine ⟨C, C0, fun R₀ h hR h0 h1 => ?_⟩
  obtain ⟨l, m, hl, hm, HL⟩ := H R₀ 0 h (mB R₀ 0 h hR (by simp) h0 h1)
  refine ⟨l, m, hl, hm, fun R Q h2 h3 => ?_⟩
  have := HL R Q (mB R Q h h2 h3 h0 h1)
  rwa [sub_zero] at this

/-- `K = 1 + l (R - R_σ) + m Q + O(|z - z*|²)` near the fixed point, with `l ≥ 1/2` and constants that do not depend on `h`. -/
theorem KK_lin {γn C₀ : ℝ} (hγ : 0 < γn) (C00 : 0 ≤ C₀) : ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧ C₀ * h₁ ≤ 1 / 4 ∧
    ∀ h R₀ : ℝ, 0 < h → h ≤ h₁ → |R₀ - 1| ≤ C₀ * h → KK γn h R₀ 0 = 1 → ∃ l m : ℝ, 1 / 2 ≤ l ∧ l ≤ C ∧ |m| ≤ C ∧
      ∀ R Q : ℝ, |R - R₀| ≤ 1 / 4 → |Q| ≤ 1 / 4 → |KK γn h R Q - 1 - (l * (R - R₀) + m * Q)| ≤ C * ((R - R₀) ^ 2 + Q ^ 2) := by
  obtain ⟨C, C0, H⟩ := Kf_expand hγ
  obtain ⟨t₀, t00, t01, C₁, C10, HK⟩ := KK_bounds hγ
  obtain ⟨t, ht⟩ : ∃ t, t = min t₀ (1 / (8 * (C₁ + 1))) := ⟨_, rfl⟩
  have tp : 0 < t := by rw [ht]; positivity
  have t1 : t ≤ t₀ := by rw [ht]; exact min_le_left _ _
  have t2 : C₁ * t ≤ 1 / 8 := by
    have : t ≤ 1 / (8 * (C₁ + 1)) := by rw [ht]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨u, hu⟩ : ∃ u, u = min (t / 4) (1 / (8 * (C + 1))) := ⟨_, rfl⟩
  have up : 0 < u := by rw [hu]; positivity
  have u1 : u ≤ t / 4 := by rw [hu]; exact min_le_left _ _
  have u2 : C * u ≤ 1 / 8 := by
    have : u ≤ 1 / (8 * (C + 1)) := by rw [hu]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨h₁, hh1⟩ : ∃ h₁, h₁ = min t (t / (4 * (C₀ + 1))) := ⟨_, rfl⟩
  have h10 : 0 < h₁ := by rw [hh1]; positivity
  have h11 : h₁ ≤ t := by rw [hh1]; exact min_le_left _ _
  have h12 : C₀ * h₁ ≤ t / 4 := by
    have : h₁ ≤ t / (4 * (C₀ + 1)) := by rw [hh1]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  refine ⟨C, h₁, C0, h10, (h11.trans t1).trans t01, by linarith, fun h R₀ h0 hh hR hK => ?_⟩
  have hR1 : |R₀ - 1| ≤ t / 4 := hR.trans ((mul_le_mul_of_nonneg_left hh C00).trans h12)
  obtain ⟨r1, r2⟩ := abs_le.mp hR1
  have t3 : t ≤ 1 := t1.trans t01
  have h1 : h ≤ 1 := hh.trans (h11.trans t3)
  obtain ⟨l, m, hl, hm, HL⟩ := H R₀ h (abs_le.mpr ⟨by linarith, by linarith⟩) h0.le h1
  have e0 : Kf γn (R₀, 0, h) = 1 := by rw [← KK_eq_Kf hγ h0 (by simp; linarith)]; exact hK
  rw [e0] at HL
  have E : ∀ R Q : ℝ, |R - R₀| ≤ 1 / 4 → |Q| ≤ 1 / 4 → |KK γn h R Q - 1 - (l * (R - R₀) + m * Q)| ≤ C * ((R - R₀) ^ 2 + Q ^ 2) :=
    fun R Q h2 h3 => by
      obtain ⟨a1, a2⟩ := abs_le.mp h2
      obtain ⟨b1, b2⟩ := abs_le.mp h3
      rw [KK_eq_Kf hγ h0 (by nlinarith)]
      exact HL R Q (abs_le.mpr ⟨by linarith, by linarith⟩) (h3.trans (by norm_num))
  refine ⟨l, m, ?_, (le_abs_self _).trans hl, hm, E⟩
  -- the lower bound on `l`
  have a := (HK t h (R₀ + u) 0 R₀ 0 tp t1 h0 (hh.trans h11) (abs_le.mpr ⟨by linarith, by linarith⟩) (by simpa using tp.le)
    (hR1.trans (by linarith)) (by simpa using tp.le)).2
  have b := E (R₀ + u) 0 (by rw [add_sub_cancel_left, abs_of_pos up]; linarith) (by norm_num)
  rw [hK, add_sub_cancel_left, sub_self, mul_zero, add_zero, abs_zero, add_zero, abs_of_pos up] at a
  rw [add_sub_cancel_left, mul_zero, add_zero] at b
  have a1 := (abs_le.mp a).1
  have b1 := (abs_le.mp b).2
  have c1 : C₁ * t * u ≤ 1 / 8 * u := mul_le_mul_of_nonneg_right t2 up.le
  have c2 : C * (u ^ 2 + 0 ^ 2) ≤ 1 / 8 * u := by
    have := mul_le_mul_of_nonneg_right u2 up.le; nlinarith
  by_contra hc
  have := mul_lt_mul_of_pos_right (not_le.mp hc) up
  linarith

end RTS.DstarMean
