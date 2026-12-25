import RTS.Langevin.FixedDimension.TemperedDefect
/-!
# One step from the printed tempered law (`lem:fd-defect`)

`FinDTemper.tempered` says that laws with the three properties of `lem:fd-defect` exist. Here they are stated for the law of the
paper. `mu E η` is the law of `(X, u)` with independent `X ~ N(0, I/(D(1-η)))` and `u` uniform on the unit sphere, and
`η = (D-1) τ²/12` with `τ² = g h`. `second` is the exact second moment `1/(1-η)`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RevHTemper
open Sampler AvgKick AvgExpand AvgKickMean AvgGauss AvgMean FinDCoef FinDDefect FinDBase FinDLaw GaussianStart FinDTemper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "nn" => (cod E : ℝ)
local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- The law of independent `X ~ N(0, I/(D(1-η)))` and `u ~ Unif`. -/
noncomputable def mu (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (η : ℝ) : Measure (Phase E) :=
  ((stdGaussian E).map fun G : E => √(1 / ((Module.finrank ℝ E : ℝ) * (1 - η))) • G).prod (unif E)

omit [MeasurableSpace E] [BorelSpace E] in
theorem dim_cod (hE : 2 ≤ Module.finrank ℝ E) : dd = nn + 1 := by
  unfold cod
  rw [Nat.cast_sub (by omega)]; push_cast; ring

/-- The scaled law is a product. -/
theorem tl_prod (c : ℝ) : tl E c = ((stdGaussian E).map fun G : E => c • G).prod (unif E) := by
  have e : (sc c : Phase E → Phase E) = Prod.map (fun G : E => c • G) id := rfl
  have h := Measure.map_prod_map (stdGaussian E) (unif E) (measurable_const_smul (α := E) c) measurable_id
  rw [tl, rho_L0, e, ← h, Measure.map_id]

theorem mu_tl (hE : 2 ≤ Module.finrank ℝ E) (η : ℝ) : mu E η = tl E √(1 / ((nn + 1) * (1 - η))) := by
  rw [tl_prod, mu, dim_cod hE]

/-- **The second moment** `μ_η(|X|²) = 1/(1-η)`. -/
theorem second (hE : 2 ≤ Module.finrank ℝ E) {η : ℝ} (h1 : η < 1) : ∫ z, ‖z.1‖ ^ 2 ∂mu E η = (1 - η)⁻¹ := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have n1 := cod_pos hE
  rw [mu_tl hE, (int_tl (E := E) _ (f := fun x => ‖x‖ ^ 2) (by fun_prop)).2]
  have q : (0 : ℝ) ≤ 1 / ((nn + 1) * (1 - η)) := by
    have : 0 < 1 - η := by linarith
    positivity
  have e : ∀ G : E, ‖√(1 / ((nn + 1) * (1 - η))) • G‖ ^ 2 = 1 / ((nn + 1) * (1 - η)) * ‖G‖ ^ 2 := fun G => by
    rw [norm_smul, mul_pow, norm_eq_abs, sq_abs, sq_sqrt q]
  simp only [e]
  rw [integral_const_mul, m_norm.eq, dim_eq]
  have : (1 - η) ≠ 0 := by linarith
  field_simp

/-- **`lem:fd-defect`** for the printed law. -/
theorem defect (hE : 2 ≤ Module.finrank ℝ E) {g lam : ℝ} (g0 : 0 < g) (l0 : 0 ≤ lam) : ∃ C h₁, 0 ≤ C ∧ 0 < h₁ ∧
    ∀ h, 0 < h → h ≤ h₁ → ∀ η, η = (dd - 1) / 12 * (g * h) → η < 1 ∧ IsProbabilityMeasure (mu E η) ∧
      (Integrable (fun z => exp (lam * ‖z.1‖)) (mu E η) ∧ ∫ z, exp (lam * ‖z.1‖) ∂mu E η ≤ C) ∧
      |∫ z, ‖z.1‖ ^ 2 ∂mu E η - (1 + η)| ≤ C * h ^ 2 ∧
      ∀ F : E × Dir E → ℝ, Measurable F → (∀ z, |F z| ≤ exp (lam * ‖z.1‖)) →
        |∫ y, F y ∂(PK E h √(g * h) (dd / (dd - 1) * h) ∘ₘ mu E η) - ∫ z, F z ∂mu E η| ≤ C * h ^ 3 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have n1 := cod_pos hE
  have n0 : (0 : ℝ) < nn := by linarith
  have hd := dim_cod hE
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (nn + 1) / nn := ⟨_, rfl⟩
  have ek : dd / (dd - 1) = κ := by rw [hd, hκ]; congr 1; ring
  have κ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨A, A0, hA⟩ := Dn_bound (E := E) g0 κ0.le
  obtain ⟨M1, hM1⟩ : ∃ M, M = ∫ x : E, exp (lam * ‖x‖) ∂stdGaussian E := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = ∫ x : E, wt A (2 * nn * κ + lam) x ∂stdGaussian E := ⟨_, rfl⟩
  have i1 : Integrable (fun x : E => exp (lam * ‖x‖)) (stdGaussian E) := by simpa using integrable_weight (E := E) 0 lam
  have i2 : Integrable (wt A (2 * nn * κ + lam) : E → ℝ) (stdGaussian E) := (integrable_weight (E := E) 3 _).const_mul A
  have M10 : 0 ≤ M1 := by rw [hM1]; exact integral_nonneg fun x => (exp_pos _).le
  have M20 : 0 ≤ M2 := by rw [hM2]; exact integral_nonneg fun x => by unfold wt; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * (nn * g / 12) ^ 2 := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨M1 + M2 + B, min 1 (min (1 / g) (6 / (nn * g))), by positivity, by positivity, fun h h0 hh η hη => ?_⟩
  have h1 : h ≤ 1 := hh.trans (min_le_left _ _)
  have h2 : g * h ≤ 1 := by
    have := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀' g0] at this
  have eη : η = nn * (g * h) / 12 := by rw [hη, hd]; ring
  have h3 : η ≤ 1 / 2 := by
    have := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀' (by positivity)] at this
    rw [eη]; nlinarith
  have θ0 : 0 ≤ η := by rw [eη]; positivity
  have p0 : 0 < 1 - η := by linarith
  have sm := second hE (by linarith : η < 1)
  rw [mu_tl hE] at sm ⊢
  obtain ⟨c, hc⟩ : ∃ c, c = √(1 / ((nn + 1) * (1 - η))) := ⟨_, rfl⟩
  rw [← hc] at sm ⊢
  have q0 : 0 < (nn + 1) * (1 - η) := by positivity
  have c2 : c ^ 2 = 1 / ((nn + 1) * (1 - η)) := by rw [hc]; exact sq_sqrt (by positivity)
  have c0 : 0 < c := by rw [hc]; exact sqrt_pos.mpr (by positivity)
  have c1 : c ≤ 1 := by
    rw [hc]
    refine sqrt_le_one.mpr ?_
    rw [div_le_one q0]; nlinarith
  have H : nn * (1 - η) * (κ * h) * c ^ 2 = h := by
    rw [c2, hκ]
    have : (1 - η) ≠ 0 := p0.ne'
    field_simp
  have ip := (int_tl (E := E) c (f := fun x => exp (lam * ‖x‖)) (by fun_prop))
  have le1 : ∀ G : E, exp (lam * ‖c • G‖) ≤ exp (lam * ‖G‖) := fun G => by
    refine exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ l0)
    rw [norm_smul, norm_eq_abs, abs_of_pos c0]; exact mul_le_of_le_one_left (norm_nonneg _) c1
  have j1 : Integrable (fun G : E => exp (lam * ‖c • G‖)) (stdGaussian E) := by
    refine i1.mono' (by fun_prop) (.of_forall fun G => ?_)
    rw [norm_eq_abs, abs_of_pos (exp_pos _)]; exact le1 G
  refine ⟨by linarith, inferInstance, ⟨ip.1.mpr j1, ?_⟩, ?_, fun F mF hF => ?_⟩
  · rw [ip.2]
    have := integral_mono j1 i1 le1
    rw [← hM1] at this
    linarith
  · rw [sm]
    have e2 : (1 - η)⁻¹ - (1 + η) = η ^ 2 / (1 - η) := by
      have : (1 - η) ≠ 0 := p0.ne'
      field_simp; ring
    rw [e2, abs_of_nonneg (div_nonneg (sq_nonneg _) p0.le)]
    have e3 : η ^ 2 / (1 - η) ≤ 2 * η ^ 2 := by
      rw [div_le_iff₀ p0]; nlinarith [sq_nonneg η]
    have e4 : 2 * η ^ 2 = B * h ^ 2 := by rw [eη, hB]; ring
    have : 0 ≤ (M1 + M2) * h ^ 2 := by positivity
    linarith
  · rw [ek]
    have h3' : nn * (g * h) / 12 ≤ 1 := by rw [← eη]; linarith
    have hD : ∀ z : Phase E, |Dn h √(g * h) (κ * h) η z - 1| ≤ h ^ 3 * wt A (2 * nn * κ) z.1 := fun z => by
      have := hA h z h0 h1 h2 h3'
      rwa [← eη] at this
    rw [step_law c0.ne' h0.ne' (sqrt_nonneg _) θ0 (by linarith) H]
    have mD : Measurable fun z : Phase E => Dn h √(g * h) (κ * h) η z := measurable_Dn h (κ * h)
    have mD' : Measurable fun z : Phase E => ENNReal.ofReal (Dn h √(g * h) (κ * h) η z) := cm1 ENNReal.measurable_ofReal mD
    rw [integral_withDensity_eq_integral_toReal_smul mD' (.of_forall fun z => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Dn_nonneg _ _ _ _ _), smul_eq_mul]
    have iw := int_tl (E := E) c (continuous_wt A (2 * nn * κ + lam))
    have lw : ∀ G : E, wt A (2 * nn * κ + lam) (c • G) ≤ wt A (2 * nn * κ + lam) G := fun G =>
      wt_smul A0 (by positivity) c0.le c1 G
    have j2 : Integrable (fun G : E => wt A (2 * nn * κ + lam) (c • G)) (stdGaussian E) := by
      refine i2.mono' ((continuous_wt _ _).comp (continuous_const_smul c)).aestronglyMeasurable (.of_forall fun G => ?_)
      rw [norm_eq_abs, abs_of_nonneg (by unfold wt; positivity)]; exact lw G
    have k2 := iw.1.mpr j2
    have hd' : ∀ z : Phase E, ‖(Dn h √(g * h) (κ * h) η z - 1) * F z‖ ≤ h ^ 3 * wt A (2 * nn * κ + lam) z.1 := fun z => by
      rw [norm_mul, norm_eq_abs, norm_eq_abs]
      calc _ ≤ h ^ 3 * wt A (2 * nn * κ) z.1 * exp (lam * ‖z.1‖) :=
            mul_le_mul (hD z) (hF z) (abs_nonneg _) (by unfold wt; positivity)
        _ = _ := by unfold wt; rw [add_mul, exp_add]; ring
    have k3 : Integrable (fun z : Phase E => (Dn h √(g * h) (κ * h) η z - 1) * F z) (tl E c) :=
      (k2.const_mul (h ^ 3)).mono' ((mD.sub_const 1).mul mF).aestronglyMeasurable (.of_forall hd')
    have k4 : Integrable F (tl E c) := (ip.1.mpr j1).mono' mF.aestronglyMeasurable (.of_forall hF)
    have e : ∫ z, Dn h √(g * h) (κ * h) η z * F z ∂tl E c - ∫ z, F z ∂tl E c =
        ∫ z, (Dn h √(g * h) (κ * h) η z - 1) * F z ∂tl E c := by
      have : ∀ z : Phase E, Dn h √(g * h) (κ * h) η z * F z = (Dn h √(g * h) (κ * h) η z - 1) * F z + F z := fun z => by ring
      simp only [this]
      rw [integral_add k3 k4]; ring
    rw [e]
    have := norm_integral_le_of_norm_le (k2.const_mul (h ^ 3)) (.of_forall hd')
    rw [norm_eq_abs, integral_const_mul, iw.2] at this
    refine this.trans ?_
    have m2 := integral_mono j2 i2 lw
    rw [← hM2] at m2
    have : 0 ≤ (M1 + B) * h ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_left m2 (by positivity : 0 ≤ h ^ 3)
    linarith

end RTS.RevHTemper
