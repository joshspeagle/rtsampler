import RTS.Langevin.FixedDimension.TemperedLaw
/-!
# The defect of the tempered law in weighted norm (`res:finiteD`(i))

`tempered`: for `σ² h = 2 γ_n` fixed there are probability laws `Π_h` with `E |X|² = 1 + η + O(h²)`, `η = (D-1) g h / 12`, whose
image under one step differs from `Π_h` by `O(h³)`, tested with functions bounded by `e^{lam |x|}`. Here `g h = τ²` is the
variance of the noise in the kick.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.FinDTemper
open Sampler AvgKick AvgExpand AvgKickMean AvgGauss AvgMean FinDCoef FinDDefect FinDBase FinDLaw GaussianStart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E]
local notation "nn" => (cod E : ℝ)

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem cod_pos (hE : 2 ≤ Module.finrank ℝ E) : (1 : ℝ) ≤ nn := by
  have : 1 ≤ cod E := by unfold cod; omega
  exact_mod_cast this

/-- The weighted size of the defect. -/
noncomputable def wt (A c : ℝ) (x : E) : ℝ := A * ((1 + ‖x‖) ^ 3 * exp (c * ‖x‖))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem continuous_wt (A c : ℝ) : Continuous (wt A c : E → ℝ) := by unfold wt; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem wt_smul {A c : ℝ} (A0 : 0 ≤ A) (hc : 0 ≤ c) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (x : E) : wt A c (s • x) ≤ wt A c x := by
  have h : ‖s • x‖ ≤ ‖x‖ := by
    rw [norm_smul, norm_eq_abs, abs_of_nonneg s0]; exact mul_le_of_le_one_left (norm_nonneg _) s1
  unfold wt
  gcongr

/-- A pointwise bound for the density. -/
theorem Dn_bound {g κ : ℝ} (g0 : 0 < g) (κ0 : 0 ≤ κ) : ∃ A, 0 ≤ A ∧ ∀ (h : ℝ) (z : Phase E), 0 < h → h ≤ 1 → g * h ≤ 1 →
    nn * (g * h) / 12 ≤ 1 → |Dn h √(g * h) (κ * h) (nn * (g * h) / 12) z - 1| ≤ h ^ 3 * wt A (2 * nn * κ) z.1 := by
  obtain ⟨C, C0, hC⟩ := defect (E := E)
  have n0 : (0 : ℝ) ≤ nn := Nat.cast_nonneg _
  refine ⟨C * (κ ^ 3 + g ^ 3) * exp (2 * nn * κ), by positivity, fun h z h0 h1 hg hn => ?_⟩
  have t2 : √(g * h) ^ 2 = g * h := sq_sqrt (by positivity)
  have t6 : √(g * h) ^ 6 = (g * h) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, t2]
  have := hC (-((κ * h) • md h (Sampler.flip z))) (Sampler.flip z).2 √(g * h) (sqrt_nonneg _) (sqrt_le_one.mpr hg)
      (by rw [t2]; exact hn)
  rw [t2, t6] at this
  refine this.trans ?_
  have z0 := norm_nonneg z.1
  have hm : ‖md h (Sampler.flip z)‖ ≤ 1 + ‖z.1‖ := by
    rw [md, Sampler.flip]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_dir, norm_eq_abs, abs_of_pos (by positivity : 0 < h / 2)]
    simp only; linarith
  have ha : ‖-((κ * h) • md h (Sampler.flip z))‖ ≤ κ * h * (1 + ‖z.1‖) := by
    rw [norm_neg, norm_smul, norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ κ * h)]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  have k1 : ‖-((κ * h) • md h (Sampler.flip z))‖ ^ 3 + (g * h) ^ 3 ≤ h ^ 3 * ((κ ^ 3 + g ^ 3) * (1 + ‖z.1‖) ^ 3) := by
    have := pow_le_pow_left₀ (norm_nonneg _) ha 3
    have o : (1 : ℝ) ≤ (1 + ‖z.1‖) ^ 3 := one_le_pow₀ (by linarith)
    have : (g * h) ^ 3 ≤ h ^ 3 * (g ^ 3 * (1 + ‖z.1‖) ^ 3) := by
      rw [mul_pow, mul_comm (g ^ 3)]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) o) (by positivity)
    calc _ ≤ (κ * h * (1 + ‖z.1‖)) ^ 3 + h ^ 3 * (g ^ 3 * (1 + ‖z.1‖) ^ 3) := by linarith
      _ = _ := by ring
  have k2 : exp (2 * nn * ‖-((κ * h) • md h (Sampler.flip z))‖) ≤ exp (2 * nn * κ) * exp (2 * nn * κ * ‖z.1‖) := by
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have : κ * h * (1 + ‖z.1‖) ≤ κ * (1 + ‖z.1‖) := by
      have : κ * h ≤ κ := mul_le_of_le_one_right κ0 h1
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have := mul_le_mul_of_nonneg_left (ha.trans this) (by positivity : 0 ≤ 2 * nn)
    linarith
  calc _ ≤ C * (h ^ 3 * ((κ ^ 3 + g ^ 3) * (1 + ‖z.1‖) ^ 3)) * (exp (2 * nn * κ) * exp (2 * nn * κ * ‖z.1‖)) := by gcongr
    _ = _ := by rw [wt]; ring

/-- **The tempered laws.** -/
theorem tempered (hE : 2 ≤ Module.finrank ℝ E) {g lam : ℝ} (g0 : 0 < g) (l0 : 0 ≤ lam) : ∃ C h₁, 0 ≤ C ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧
    ∀ h, 0 < h → h ≤ h₁ → ∃ Λ : Measure (E × Dir E), IsProbabilityMeasure Λ ∧
      (Integrable (fun z => exp (lam * ‖z.1‖)) Λ ∧ ∫ z, exp (lam * ‖z.1‖) ∂Λ ≤ C) ∧
      |∫ z, ‖z.1‖ ^ 2 ∂Λ - (1 + nn * (g * h) / 12)| ≤ C * h ^ 2 ∧
      ∀ F : E × Dir E → ℝ, Measurable F → (∀ z, |F z| ≤ exp (lam * ‖z.1‖)) →
        |∫ y, F y ∂(PK E h √(g * h) ((nn + 1) / nn * h) ∘ₘ Λ) - ∫ z, F z ∂Λ| ≤ C * h ^ 3 := by
  have n1 := cod_pos hE
  have n0 : (0 : ℝ) < nn := by linarith
  set κ := (nn + 1) / nn with hκ
  have κ0 : 0 < κ := by positivity
  obtain ⟨A, A0, hA⟩ := Dn_bound (E := E) g0 κ0.le
  set M1 := ∫ x : E, exp (lam * ‖x‖) ∂stdGaussian E with hM1
  set M2 := ∫ x : E, wt A (2 * nn * κ + lam) x ∂stdGaussian E with hM2
  have i1 : Integrable (fun x : E => exp (lam * ‖x‖)) (stdGaussian E) := by simpa using integrable_weight (E := E) 0 lam
  have i2 : Integrable (wt A (2 * nn * κ + lam) : E → ℝ) (stdGaussian E) := (integrable_weight (E := E) 3 _).const_mul A
  have M10 : 0 ≤ M1 := integral_nonneg fun x => (exp_pos _).le
  have M20 : 0 ≤ M2 := integral_nonneg fun x => by unfold wt; positivity
  set B := 2 * (nn * g / 12) ^ 2 with hB
  have B0 : 0 ≤ B := by positivity
  refine ⟨M1 + M2 + B, min 1 (min (1 / g) (6 / (nn * g))), by positivity, by positivity, min_le_left _ _, fun h h0 hh => ?_⟩
  have h1 : h ≤ 1 := hh.trans (min_le_left _ _)
  have h2 : g * h ≤ 1 := by
    have := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀' g0] at this
  have h3 : nn * (g * h) / 12 ≤ 1 / 2 := by
    have := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀' (by positivity)] at this
    nlinarith
  set θ := nn * (g * h) / 12 with hθ
  have θ0 : 0 ≤ θ := by positivity
  set c := √(1 / ((nn + 1) * (1 - θ))) with hc
  have q0 : 0 < (nn + 1) * (1 - θ) := by apply mul_pos <;> linarith
  have c2 : c ^ 2 = 1 / ((nn + 1) * (1 - θ)) := sq_sqrt (by positivity)
  have c0 : 0 < c := sqrt_pos.mpr (by positivity)
  have c1 : c ≤ 1 := by
    refine sqrt_le_one.mpr ?_
    rw [div_le_one q0]; nlinarith
  have H : nn * (1 - θ) * (κ * h) * c ^ 2 = h := by
    rw [c2, hκ]
    have : (1 - θ) ≠ 0 := by linarith
    field_simp
  have ip := (int_tl (E := E) c (f := fun x => exp (lam * ‖x‖)) (by fun_prop))
  have le1 : ∀ G : E, exp (lam * ‖c • G‖) ≤ exp (lam * ‖G‖) := fun G => by
    refine exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ l0)
    rw [norm_smul, norm_eq_abs, abs_of_pos c0]; exact mul_le_of_le_one_left (norm_nonneg _) c1
  have j1 : Integrable (fun G : E => exp (lam * ‖c • G‖)) (stdGaussian E) := by
    refine i1.mono' (by fun_prop) (.of_forall fun G => ?_)
    rw [norm_eq_abs, abs_of_pos (exp_pos _)]; exact le1 G
  refine ⟨tl E c, inferInstance, ⟨ip.1.mpr j1, ?_⟩, ?_, fun F mF hF => ?_⟩
  · rw [ip.2]
    have := integral_mono j1 i1 le1
    linarith
  · rw [(int_tl (E := E) c (f := fun x => ‖x‖ ^ 2) (by fun_prop)).2]
    have e : ∀ G : E, ‖c • G‖ ^ 2 = c ^ 2 * ‖G‖ ^ 2 := fun G => by rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]
    simp only [e]
    rw [integral_const_mul, m_norm.eq, dim_eq, c2]
    have e2 : 1 / ((nn + 1) * (1 - θ)) * (nn + 1) - (1 + θ) = θ ^ 2 / (1 - θ) := by
      have : (1 - θ) ≠ 0 := by linarith
      field_simp; ring
    rw [e2, abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))]
    have e3 : θ ^ 2 / (1 - θ) ≤ 2 * θ ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg θ]
    have e4 : 2 * θ ^ 2 = B * h ^ 2 := by rw [hθ, hB]; ring
    have : 0 ≤ (M1 + M2) * h ^ 2 := by positivity
    linarith
  · have t2 : √(g * h) ^ 2 = g * h := sq_sqrt (by positivity)
    have hD := fun z : Phase E => hA h z h0 h1 h2 (by linarith)
    rw [step_law c0.ne' h0.ne' (sqrt_nonneg _) θ0 (by linarith) H]
    have mD : Measurable fun z : Phase E => Dn h √(g * h) (κ * h) θ z := measurable_Dn h (κ * h)
    have mD' : Measurable fun z : Phase E => ENNReal.ofReal (Dn h √(g * h) (κ * h) θ z) := cm1 ENNReal.measurable_ofReal mD
    rw [integral_withDensity_eq_integral_toReal_smul mD' (.of_forall fun z => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Dn_nonneg _ _ _ _ _), smul_eq_mul]
    have iw := int_tl (E := E) c (continuous_wt A (2 * nn * κ + lam))
    have lw : ∀ G : E, wt A (2 * nn * κ + lam) (c • G) ≤ wt A (2 * nn * κ + lam) G := fun G =>
      wt_smul A0 (by positivity) c0.le c1 G
    have j2 : Integrable (fun G : E => wt A (2 * nn * κ + lam) (c • G)) (stdGaussian E) := by
      refine i2.mono' ((continuous_wt _ _).comp (continuous_const_smul c)).aestronglyMeasurable (.of_forall fun G => ?_)
      rw [norm_eq_abs, abs_of_nonneg (by unfold wt; positivity)]; exact lw G
    have k2 := iw.1.mpr j2
    have hd : ∀ z : Phase E, ‖(Dn h √(g * h) (κ * h) θ z - 1) * F z‖ ≤ h ^ 3 * wt A (2 * nn * κ + lam) z.1 := fun z => by
      rw [norm_mul, norm_eq_abs, norm_eq_abs]
      calc _ ≤ h ^ 3 * wt A (2 * nn * κ) z.1 * exp (lam * ‖z.1‖) :=
            mul_le_mul (hD z) (hF z) (abs_nonneg _) (by unfold wt; positivity)
        _ = _ := by unfold wt; rw [add_mul, exp_add]; ring
    have k3 : Integrable (fun z : Phase E => (Dn h √(g * h) (κ * h) θ z - 1) * F z) (tl E c) :=
      (k2.const_mul (h ^ 3)).mono' ((mD.sub_const 1).mul mF).aestronglyMeasurable (.of_forall hd)
    have k4 : Integrable F (tl E c) := (ip.1.mpr j1).mono' mF.aestronglyMeasurable (.of_forall hF)
    have e : ∫ z, Dn h √(g * h) (κ * h) θ z * F z ∂tl E c - ∫ z, F z ∂tl E c =
        ∫ z, (Dn h √(g * h) (κ * h) θ z - 1) * F z ∂tl E c := by
      have : ∀ z : Phase E, Dn h √(g * h) (κ * h) θ z * F z = (Dn h √(g * h) (κ * h) θ z - 1) * F z + F z := fun z => by ring
      simp only [this]
      rw [integral_add k3 k4]; ring
    rw [e]
    have := norm_integral_le_of_norm_le (k2.const_mul (h ^ 3)) (.of_forall hd)
    rw [norm_eq_abs, integral_const_mul, iw.2] at this
    refine this.trans ?_
    have m2 := integral_mono j2 i2 lw
    have : 0 ≤ (M1 + B) * h ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_left m2 (by positivity : 0 ≤ h ^ 3)
    linarith

end RTS.FinDTemper
