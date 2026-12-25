import RTS.Concentration.FixedStep.NoisyOrbitRadius
import RTS.Concentration.LimitMap.CircularOrbitAttracts
import RTS.Dynamics.Step.NoisyStep

/-!
# The expansion of the radius in the step size (paper: `lem:apx-local`, `res:finiteD`(ii))

`RadiusSeries.radius` gives the radius of the noisy circular orbit in the variables `t = h²` and `s = σ²h²`. Under friction
scaling `s = 2 γn h`, and every fixed point `(R, 0)` of the limit map near `(1, 0)` satisfies `R = 1 + γn h / 6 - h² / 6 -
γn² h² / 180 + γn h³ / 120 + γn³ h³ / 3780 + O(h⁴)` (`series`). `local_radius` states this for the fixed point of
`LocalOrbit.orbit`, and `limit_radius` for the fixed point of the map `Fl` in `thm:concentration`. -/

open Real

namespace RTS.NfxRadius

open LyapunovStep RadiusSeries NoisyStep

/-- The expansion of a fixed point `R` through first, second and third order, with explicit remainders. -/
def Series (γn h C R : ℝ) : Prop :=
  |R - (1 + γn * h / 6)| ≤ C * h ^ 2 ∧
    |R - (1 + γn * h / 6 - h ^ 2 / 6 - γn ^ 2 * h ^ 2 / 180)| ≤ C * h ^ 3 ∧
    |R - (1 + γn * h / 6 - h ^ 2 / 6 - γn ^ 2 * h ^ 2 / 180 + γn * h ^ 3 / 120 + γn ^ 3 * h ^ 3 / 3780)| ≤ C * h ^ 4

/-- **The expansion of the radius** in the step size. -/
theorem series {γn : ℝ} (hγ : 0 ≤ γn) : ∃ h₂, 0 < h₂ ∧ ∃ C, 0 ≤ C ∧ ∀ h R : ℝ, 0 < h → h ≤ h₂ → |R - 1| ≤ 1 / 4 →
    F1 h (2 * γn * h) R 0 = R → Series γn h C R := by
  obtain ⟨r₀, r00, -, C, C0, H⟩ := radius
  obtain ⟨g, hg⟩ : ∃ g, g = 1 + 2 * γn := ⟨_, rfl⟩
  have g1 : 1 ≤ g := by rw [hg]; linarith
  obtain ⟨K, hK⟩ : ∃ K, K = C * g ^ 4 + 1 + γn + γn ^ 2 := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨min 1 (r₀ / g), lt_min one_pos (by positivity), K + γn + γn ^ 3 + 1 + γn ^ 2, by positivity,
    fun h R h0 hh hR fix => ?_⟩
  have h1 : h ≤ 1 := hh.trans (min_le_left _ _)
  have h2 : h ^ 2 ≤ h := by nlinarith
  have s0 : 0 ≤ 2 * γn * h := by positivity
  have ts : h ^ 2 + 2 * γn * h ≤ g * h := by rw [hg]; linarith
  have tr : h ^ 2 + 2 * γn * h ≤ r₀ := by
    refine ts.trans ?_
    calc g * h ≤ g * (r₀ / g) := by gcongr; exact hh.trans (min_le_right _ _)
      _ = r₀ := by field_simp
  obtain ⟨R₁, -, -, e, u⟩ := H (h ^ 2) (2 * γn * h) (by positivity) s0 tr
  have m0 : 0 < R - 0 ^ 2 := by have := (abs_le.mp hR).1; linarith
  have eR : R = R₁ := u R hR ((fixed_iff h0 (ZZ_pos h0 s0 m0).ne').mp fix)
  rw [← eR] at e
  have t4 : (h ^ 2 + 2 * γn * h) ^ 4 ≤ g ^ 4 * h ^ 4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) ts 4
  have b1 : |R - PP3 (h ^ 2) (2 * γn * h)| ≤ C * g ^ 4 * h ^ 4 := by
    exact e.trans ((mul_le_mul_of_nonneg_left t4 C0).trans (le_of_eq (by ring)))
  have p : PP3 (h ^ 2) (2 * γn * h) = 1 + γn * h / 6 - h ^ 2 / 6 - γn ^ 2 * h ^ 2 / 180 + γn * h ^ 3 / 120 +
      γn ^ 3 * h ^ 3 / 3780 + h ^ 4 * (1 / 180 - γn ^ 2 / 1008 - γn * h / 30240 + h ^ 2 / 3780) := by unfold PP3; ring
  have b2 : |h ^ 4 * (1 / 180 - γn ^ 2 / 1008 - γn * h / 30240 + h ^ 2 / 3780)| ≤ (1 + γn + γn ^ 2) * h ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h ^ 4), mul_comm]
    gcongr
    have q1 : γn * h ≤ γn := by nlinarith
    have q2 : 0 ≤ γn * h := by positivity
    have q3 : 0 ≤ γn ^ 2 := by positivity
    have q4 : 0 ≤ h ^ 2 := by positivity
    rw [abs_le]; constructor <;> linarith
  -- third order
  have c3 : |R - (1 + γn * h / 6 - h ^ 2 / 6 - γn ^ 2 * h ^ 2 / 180 + γn * h ^ 3 / 120 + γn ^ 3 * h ^ 3 / 3780)|
      ≤ K * h ^ 4 := by
    have := abs_add_le (R - PP3 (h ^ 2) (2 * γn * h)) (h ^ 4 * (1 / 180 - γn ^ 2 / 1008 - γn * h / 30240 + h ^ 2 / 3780))
    rw [show R - PP3 (h ^ 2) (2 * γn * h) + h ^ 4 * (1 / 180 - γn ^ 2 / 1008 - γn * h / 30240 + h ^ 2 / 3780) =
      R - (1 + γn * h / 6 - h ^ 2 / 6 - γn ^ 2 * h ^ 2 / 180 + γn * h ^ 3 / 120 + γn ^ 3 * h ^ 3 / 3780) by rw [p]; ring] at this
    refine this.trans ((add_le_add b1 b2).trans (le_of_eq ?_))
    rw [hK]; ring
  have h43 : h ^ 4 ≤ h ^ 3 := by calc h ^ 4 = h ^ 3 * h := by ring
    _ ≤ h ^ 3 * 1 := by gcongr
    _ = _ := mul_one _
  have h32 : h ^ 3 ≤ h ^ 2 := by calc h ^ 3 = h ^ 2 * h := by ring
    _ ≤ h ^ 2 * 1 := by gcongr
    _ = _ := mul_one _
  have g3 : 0 ≤ γn ^ 3 := by positivity
  have g2 : 0 ≤ γn ^ 2 := by positivity
  have H4 : 0 ≤ h ^ 4 := by positivity
  have H3 : 0 ≤ h ^ 3 := by positivity
  have H2 : 0 ≤ h ^ 2 := by positivity
  -- second order
  have c2 : |R - (1 + γn * h / 6 - h ^ 2 / 6 - γn ^ 2 * h ^ 2 / 180)| ≤ (K + γn + γn ^ 3) * h ^ 3 := by
    have := abs_add_le (R - (1 + γn * h / 6 - h ^ 2 / 6 - γn ^ 2 * h ^ 2 / 180 + γn * h ^ 3 / 120 + γn ^ 3 * h ^ 3 / 3780))
      ((γn / 120 + γn ^ 3 / 3780) * h ^ 3)
    rw [show R - (1 + γn * h / 6 - h ^ 2 / 6 - γn ^ 2 * h ^ 2 / 180 + γn * h ^ 3 / 120 + γn ^ 3 * h ^ 3 / 3780) +
      (γn / 120 + γn ^ 3 / 3780) * h ^ 3 = R - (1 + γn * h / 6 - h ^ 2 / 6 - γn ^ 2 * h ^ 2 / 180) by ring,
      abs_of_nonneg (by positivity : 0 ≤ (γn / 120 + γn ^ 3 / 3780) * h ^ 3)] at this
    have a1 : K * h ^ 4 ≤ K * h ^ 3 := by gcongr
    have a2 : (γn / 120 + γn ^ 3 / 3780) * h ^ 3 ≤ (γn + γn ^ 3) * h ^ 3 := mul_le_mul_of_nonneg_right (by linarith) H3
    calc _ ≤ K * h ^ 3 + (γn + γn ^ 3) * h ^ 3 := by linarith
      _ = _ := by ring
  -- first order
  have c1 : |R - (1 + γn * h / 6)| ≤ (K + γn + γn ^ 3 + 1 + γn ^ 2) * h ^ 2 := by
    have := abs_sub (R - (1 + γn * h / 6 - h ^ 2 / 6 - γn ^ 2 * h ^ 2 / 180)) ((1 / 6 + γn ^ 2 / 180) * h ^ 2)
    rw [show R - (1 + γn * h / 6 - h ^ 2 / 6 - γn ^ 2 * h ^ 2 / 180) - (1 / 6 + γn ^ 2 / 180) * h ^ 2 =
      R - (1 + γn * h / 6) by ring, abs_of_nonneg (by positivity : 0 ≤ (1 / 6 + γn ^ 2 / 180) * h ^ 2)] at this
    have a1 : (K + γn + γn ^ 3) * h ^ 3 ≤ (K + γn + γn ^ 3) * h ^ 2 := by gcongr
    have a2 : (1 / 6 + γn ^ 2 / 180) * h ^ 2 ≤ (1 + γn ^ 2) * h ^ 2 := mul_le_mul_of_nonneg_right (by linarith) H2
    calc _ ≤ (K + γn + γn ^ 3) * h ^ 2 + (1 + γn ^ 2) * h ^ 2 := by linarith
      _ = _ := by ring
  exact ⟨c1, c2.trans (mul_le_mul_of_nonneg_right (by linarith) H3), c3.trans (mul_le_mul_of_nonneg_right (by linarith) H4)⟩

/-- `lem:apx-local`, expansion: the fixed point `(R_σ, 0)` of the limit map with `|R_σ - 1| ≤ C₀ h`, which `LocalOrbit.orbit`
provides, satisfies `R_σ = 1 + γn h / 6 + O(h²)`. -/
theorem local_radius {γn : ℝ} (hγ : 0 ≤ γn) (γr : ℝ) {C₀ : ℝ} (c0 : 0 ≤ C₀) : ∃ h₂, 0 < h₂ ∧ ∃ C, 0 ≤ C ∧ ∀ h Rs : ℝ,
    0 < h → h ≤ h₂ →
    |Rs - 1| ≤ C₀ * h → Attraction.F γn γr h (Rs, 0) = (Rs, 0) → Series γn h C Rs := by
  obtain ⟨h₂, h20, C, C0, H⟩ := series hγ
  refine ⟨min h₂ (1 / (4 * (C₀ + 1))), lt_min h20 (by positivity), C, C0, fun h Rs h0 hh hR fix =>
    H h Rs h0 (hh.trans (min_le_left _ _)) (hR.trans ?_) (congrArg Prod.fst fix)⟩
  calc C₀ * h ≤ (C₀ + 1) * (1 / (4 * (C₀ + 1))) :=
        mul_le_mul (by linarith) (hh.trans (min_le_right _ _)) h0.le (by positivity)
    _ = 1 / 4 := by field_simp

/-- `res:finiteD`(ii), expansion: the same for the fixed point of the map `Fl` of `thm:concentration`, where `σ² h = 2 γn`. -/
theorem limit_radius {γn : ℝ} (hγ : 0 ≤ γn) {C₀ : ℝ} (c0 : 0 ≤ C₀) : ∃ h₂, 0 < h₂ ∧ ∃ C, 0 ≤ C ∧ ∀ h σ T Rs : ℝ, 0 < h → h ≤ h₂ →
    σ ^ 2 * h = 2 * γn → |Rs - 1| ≤ C₀ * h → Fl h σ T (Rs, 0) = (Rs, 0) → Series γn h C Rs := by
  obtain ⟨h₂, h20, C, C0, H⟩ := local_radius hγ 0 c0
  refine ⟨h₂, h20, C, C0, fun h σ T Rs h0 hh hσ hR fix => H h Rs h0 hh hR ?_⟩
  have e : σ ^ 2 * h ^ 2 = 2 * γn * h := by rw [← hσ]; ring
  have f1 : F1 h (2 * γn * h) Rs 0 = Rs := by have := congrArg Prod.fst fix; simpa only [Fl, e] using this
  have f2 : F2 h (2 * γn * h) (1 - 0 * h) Rs 0 = 0 := by
    have : ee h (2 * γn * h) Rs 0 = -(h / 2) := fixed_ee h0 f1
    rw [F2, this]; ring
  exact Prod.ext f1 f2

/-- `lem:apx-local` with its expansion: the statements of `LocalOrbit.orbit` with `R_σ = 1 + γn h / 6 + O(h²)`. -/
theorem orbit {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h6, 0 < h6 ∧ ∃ q, 0 < q ∧ ∃ c, 0 < c ∧ ∃ C, 0 ≤ C ∧
    ∀ h, 0 < h → h ≤ h6 → ∃ Rs, Series γn h C Rs ∧ Attraction.F γn γr h (Rs, 0) = (Rs, 0) ∧
      (∀ z : ℝ × ℝ, LocalContraction.qE (γn + γr) (z.1 - Rs) z.2 < q → 0 < Attraction.mz z ∧
        LocalContraction.qE (γn + γr) ((Attraction.F γn γr h z).1 - Rs) (Attraction.F γn γr h z).2 < q ∧
        (Attraction.F γn γr h z = z → z = (Rs, 0))) ∧
      ∀ z z' : ℝ × ℝ, LocalContraction.qE (γn + γr) (z.1 - Rs) z.2 < q → LocalContraction.qE (γn + γr) (z'.1 - Rs) z'.2 < q →
        LocalContraction.qE (γn + γr) ((Attraction.F γn γr h z).1 - (Attraction.F γn γr h z').1)
          ((Attraction.F γn γr h z).2 - (Attraction.F γn γr h z').2) ≤
          (1 - c * h) * LocalContraction.qE (γn + γr) (z.1 - z'.1) (z.2 - z'.2) := by
  obtain ⟨h6, h60, q, q0, c, c0, C, C0, H⟩ := LocalOrbit.orbit hγ hr
  obtain ⟨h₂, h20, K, K0, L⟩ := local_radius hγ.le γr C0
  refine ⟨min h6 h₂, lt_min h60 h20, q, q0, c, c0, K, K0, fun h h0 hh => ?_⟩
  obtain ⟨Rs, a, b, d, e⟩ := H h h0 (hh.trans (min_le_left _ _))
  exact ⟨Rs, L h Rs h0 (hh.trans (min_le_right _ _)) a b, b, d, e⟩

end RTS.NfxRadius
