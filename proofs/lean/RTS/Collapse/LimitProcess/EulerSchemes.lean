import RTS.Collapse.LimitProcess.ChainComparison
import RTS.Basics.Gaussian.ReferenceSamplerLaws
import RTS.Concentration.FixedStep.ConditionalStepMean

/-!
# Euler schemes with bounded Lipschitz coefficients (tool for `thm:aniso`)

`eul g b h y ζ = y + h b(y) + √h g(y)ζ` on a finite-dimensional inner product space `H`, with `ζ` a standard Gaussian vector.
`step_sq` bounds the mean square distance of two schemes after one step with common noise.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RTS.AnisoEuler

open AnisoCompare

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-! ### Mean squares -/

theorem mean_sq {N : Ω → H} (mN : MemLp N 2 ν) (m0 : ∫ ω, N ω ∂ν = 0) (v : H) :
    Integrable (fun ω => ‖v + N ω‖ ^ 2) ν ∧ ∫ ω, ‖v + N ω‖ ^ 2 ∂ν = ‖v‖ ^ 2 + ∫ ω, ‖N ω‖ ^ 2 ∂ν := by
  have iN : Integrable N ν := mN.integrable (by norm_num)
  have i2 : Integrable (fun ω => ‖N ω‖ ^ 2) ν := mN.integrable_norm_pow (by norm_num)
  have i1 : Integrable (fun ω => ⟪v, N ω⟫) ν := iN.const_inner v
  have e : (fun ω => ‖v + N ω‖ ^ 2) = fun ω => (‖v‖ ^ 2 + 2 * ⟪v, N ω⟫) + ‖N ω‖ ^ 2 := by
    funext ω; rw [norm_add_sq_real]
  have j : Integrable (fun ω => ‖v‖ ^ 2 + 2 * ⟪v, N ω⟫) ν := (integrable_const _).add (i1.const_mul 2)
  refine ⟨by rw [e]; exact j.add i2, ?_⟩
  have c0 : ∫ ω, ⟪v, N ω⟫ ∂ν = 0 := by
    have := (innerSL ℝ v).integral_comp_comm iN
    simpa [m0] using this
  rw [e, integral_add j i2, integral_add (integrable_const _) (i1.const_mul 2), integral_const, probReal_univ, one_smul,
    integral_const_mul, c0, mul_zero, add_zero]

theorem two_add (a b : H) {h : ℝ} (h0 : 0 < h) : ‖a + b‖ ^ 2 ≤ (1 + h) * ‖a‖ ^ 2 + (1 + 1 / h) * ‖b‖ ^ 2 := by
  have h1 : 2 * (‖a‖ * ‖b‖) ≤ h * ‖a‖ ^ 2 + 1 / h * ‖b‖ ^ 2 := by
    have e : h * ‖a‖ ^ 2 + 1 / h * ‖b‖ ^ 2 - 2 * (‖a‖ * ‖b‖) = 1 / h * (h * ‖a‖ - ‖b‖) ^ 2 := by field_simp; ring
    have : 0 ≤ 1 / h * (h * ‖a‖ - ‖b‖) ^ 2 := by positivity
    linarith
  have h2 := real_inner_le_norm a b
  rw [norm_add_sq_real]; linarith

theorem two_smul_add (a w : H) {h : ℝ} (h0 : 0 ≤ h) : ‖a + h • w‖ ^ 2 ≤ (1 + h) * ‖a‖ ^ 2 + h * (1 + h) * ‖w‖ ^ 2 := by
  rcases h0.eq_or_lt with rfl | hp
  · simp
  have h1 := two_add a (h • w) hp
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0] at h1
  have e : (1 + 1 / h) * (h * ‖w‖) ^ 2 = h * (1 + h) * ‖w‖ ^ 2 := by field_simp; ring
  linarith

theorem two_two (a b : H) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := two_add a b one_pos; norm_num at this; linarith

/-- Linear images of a standard Gaussian vector. -/
theorem gauss_lin {ζ : Ω → E} (hζ : Measurable ζ) (law : ν.map ζ = stdGaussian E) (L : E →L[ℝ] H) :
    MemLp (fun ω => L (ζ ω)) 2 ν ∧ ∫ ω, L (ζ ω) ∂ν = 0 ∧
      ∫ ω, ‖L (ζ ω)‖ ^ 2 ∂ν ≤ Module.finrank ℝ E * ‖L‖ ^ 2 := by
  have m1 : MemLp (id : E → E) 2 (stdGaussian E) := IsGaussian.memLp_id (stdGaussian E) 2 (by simp)
  have m2 : MemLp (fun x : E => L x) 2 (stdGaussian E) := L.comp_memLp' m1
  have m3 : MemLp (fun ω => L (ζ ω)) 2 ν := by
    have := m2
    rw [← law] at this
    exact this.comp_of_map hζ.aemeasurable
  refine ⟨m3, ?_, ?_⟩
  · have e1 : ∫ ω, L (ζ ω) ∂ν = ∫ x, L x ∂stdGaussian E := by
      rw [← law, integral_map hζ.aemeasurable L.continuous.aestronglyMeasurable]
    have e2 : ∫ x, L x ∂stdGaussian E = L (∫ x, x ∂stdGaussian E) := L.integral_comp_comm (m1.integrable (by norm_num))
    rw [e1, e2, integral_id_stdGaussian, map_zero]
  · have e1 : ∫ ω, ‖L (ζ ω)‖ ^ 2 ∂ν = ∫ x, ‖L x‖ ^ 2 ∂stdGaussian E := by
      rw [← law, integral_map hζ.aemeasurable (by fun_prop)]
    obtain ⟨i, e⟩ := MeanStep.norm_moment (E := E)
    rw [e1, ← e, mul_comm, ← integral_const_mul]
    refine integral_mono (m2.integrable_norm_pow (by norm_num)) (i.const_mul _) fun x => ?_
    have := L.le_opNorm x
    calc ‖L x‖ ^ 2 ≤ (‖L‖ * ‖x‖) ^ 2 := by gcongr
      _ = _ := by ring

/-- The constant of the one-step estimate. -/
noncomputable def kap (κ₀ D : ℝ) : ℝ := 7 + 4 * κ₀ * (1 + D) + 4 * D

/-- **One step of two schemes with common noise.** The difference `v` before the step becomes
`v + h w + (√h L ζ + M) + Δ` with a centered term `M` and a remainder `Δ`. -/
theorem step_sq {ζ : Ω → E} (hζ : Measurable ζ) (law : ν.map ζ = stdGaussian E) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1)
    {v w : H} {L : E →L[ℝ] H} {M Δ : Ω → H} {κ₀ a ε₁ ε : ℝ} (k0 : 0 ≤ κ₀) (e1 : 0 ≤ ε₁) (e0 : 0 ≤ ε) (hv : ‖v‖ ^ 2 ≤ a)
    (mM : MemLp M 2 ν) (mΔ : MemLp Δ 2 ν) (M0 : ∫ ω, M ω ∂ν = 0) (hw : ‖w‖ ^ 2 ≤ κ₀ * a + ε₁) (hL : ‖L‖ ^ 2 ≤ κ₀ * a + ε₁)
    (hM : ∫ ω, ‖M ω‖ ^ 2 ∂ν ≤ ε) (hΔ : ∫ ω, ‖Δ ω‖ ^ 2 ∂ν ≤ h * ε) :
    Integrable (fun ω => ‖v + h • w + (√h • L (ζ ω) + M ω) + Δ ω‖ ^ 2) ν ∧
      ∫ ω, ‖v + h • w + (√h • L (ζ ω) + M ω) + Δ ω‖ ^ 2 ∂ν ≤
        (1 + kap κ₀ (Module.finrank ℝ E) * h) * a + kap κ₀ (Module.finrank ℝ E) * (h * ε₁ + ε) := by
  obtain ⟨l1, l2, l3⟩ := gauss_lin hζ law L
  have D0 : (0 : ℝ) ≤ Module.finrank ℝ E := by positivity
  generalize ((Module.finrank ℝ E : ℕ) : ℝ) = D at *
  have a0 : 0 ≤ a := (sq_nonneg _).trans hv
  have mL : MemLp (fun ω => √h • L (ζ ω)) 2 ν := l1.const_smul (√h)
  have mN : MemLp (fun ω => √h • L (ζ ω) + M ω) 2 ν := mL.add mM
  have N0 : ∫ ω, (√h • L (ζ ω) + M ω) ∂ν = 0 := by
    rw [integral_add (mL.integrable (by norm_num)) (mM.integrable (by norm_num)), integral_smul, l2, M0, smul_zero, add_zero]
  obtain ⟨q1, q2⟩ := mean_sq mN N0 (v + h • w)
  have iN : Integrable (fun ω => ‖√h • L (ζ ω) + M ω‖ ^ 2) ν := mN.integrable_norm_pow (by norm_num)
  have iL : Integrable (fun ω => ‖L (ζ ω)‖ ^ 2) ν := l1.integrable_norm_pow (by norm_num)
  have iM : Integrable (fun ω => ‖M ω‖ ^ 2) ν := mM.integrable_norm_pow (by norm_num)
  have iΔ : Integrable (fun ω => ‖Δ ω‖ ^ 2) ν := mΔ.integrable_norm_pow (by norm_num)
  have bN : ∫ ω, ‖√h • L (ζ ω) + M ω‖ ^ 2 ∂ν ≤ 2 * h * (D * (κ₀ * a + ε₁)) + 2 * ε := by
    calc _ ≤ ∫ ω, (2 * h * ‖L (ζ ω)‖ ^ 2 + 2 * ‖M ω‖ ^ 2) ∂ν := by
          refine integral_mono iN ((iL.const_mul _).add (iM.const_mul _)) fun ω => ?_
          refine (two_two _ _).trans (le_of_eq ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), mul_pow, sq_sqrt h0.le]; ring
      _ = 2 * h * ∫ ω, ‖L (ζ ω)‖ ^ 2 ∂ν + 2 * ∫ ω, ‖M ω‖ ^ 2 ∂ν := by
          rw [integral_add (iL.const_mul _) (iM.const_mul _), integral_const_mul, integral_const_mul]
      _ ≤ _ := by
          have : ∫ ω, ‖L (ζ ω)‖ ^ 2 ∂ν ≤ D * (κ₀ * a + ε₁) := l3.trans (by gcongr)
          gcongr
  have bA : ‖v + h • w‖ ^ 2 ≤ (1 + h) * a + 2 * h * (κ₀ * a + ε₁) := by
    refine (two_smul_add v w h0.le).trans ?_
    have r0 : 0 ≤ κ₀ * a + ε₁ := (sq_nonneg _).trans hw
    have : h * (1 + h) * ‖w‖ ^ 2 ≤ h * (1 + 1) * (κ₀ * a + ε₁) := by gcongr
    have : (1 + h) * ‖v‖ ^ 2 ≤ (1 + h) * a := by gcongr
    linarith
  have mS : MemLp (fun ω => v + h • w + (√h • L (ζ ω) + M ω)) 2 ν := (memLp_const _).add mN
  have iT : Integrable (fun ω => ‖v + h • w + (√h • L (ζ ω) + M ω) + Δ ω‖ ^ 2) ν :=
    (mS.add mΔ).integrable_norm_pow (by norm_num)
  refine ⟨iT, ?_⟩
  have key : ∫ ω, ‖v + h • w + (√h • L (ζ ω) + M ω) + Δ ω‖ ^ 2 ∂ν ≤
      (1 + h) * (‖v + h • w‖ ^ 2 + ∫ ω, ‖√h • L (ζ ω) + M ω‖ ^ 2 ∂ν) + (1 + 1 / h) * ∫ ω, ‖Δ ω‖ ^ 2 ∂ν := by
    rw [← q2, ← integral_const_mul, ← integral_const_mul, ← integral_add (q1.const_mul _) (iΔ.const_mul _)]
    exact integral_mono iT ((q1.const_mul _).add (iΔ.const_mul _)) fun ω => two_add _ _ h0
  refine key.trans ?_
  have t1 : (1 + 1 / h) * ∫ ω, ‖Δ ω‖ ^ 2 ∂ν ≤ 2 * ε := by
    calc _ ≤ (1 + 1 / h) * (h * ε) := by gcongr
      _ = (1 + h) * ε := by field_simp; ring
      _ ≤ _ := by nlinarith
  have t2 : (1 + h) * (‖v + h • w‖ ^ 2 + ∫ ω, ‖√h • L (ζ ω) + M ω‖ ^ 2 ∂ν) ≤
      (1 + h) * ((1 + h) * a + 2 * h * (κ₀ * a + ε₁) + (2 * h * (D * (κ₀ * a + ε₁)) + 2 * ε)) := by gcongr
  have p1 : 0 ≤ h * a := by positivity
  have p2 : 0 ≤ h * ε₁ := by positivity
  have p3 : h * (h * a) ≤ h * a := by nlinarith
  have p4 : h * (h * ε₁) ≤ h * ε₁ := by nlinarith
  have p5 : h * ε ≤ ε := by nlinarith
  have p6 : κ₀ * (1 + D) * (h * (h * a)) ≤ κ₀ * (1 + D) * (h * a) := by gcongr
  have p7 : (1 + D) * (h * (h * ε₁)) ≤ (1 + D) * (h * ε₁) := by gcongr
  have p8 : 0 ≤ κ₀ * (1 + D) * (h * ε₁ + ε) := by positivity
  have p9 : 0 ≤ D * ε := by positivity
  have p10 : 0 ≤ D * (h * a) := by positivity
  unfold kap
  nlinarith

/-- The same without centered term and remainder. -/
theorem step_sq0 {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) {v w : H} {L : E →L[ℝ] H} {κ₀ ε₁ : ℝ} (k0 : 0 ≤ κ₀) (e1 : 0 ≤ ε₁)
    (hw : ‖w‖ ^ 2 ≤ κ₀ * ‖v‖ ^ 2 + ε₁) (hL : ‖L‖ ^ 2 ≤ κ₀ * ‖v‖ ^ 2 + ε₁) :
    Integrable (fun ζ => ‖v + h • w + √h • L ζ‖ ^ 2) (stdGaussian E) ∧
      ∫ ζ, ‖v + h • w + √h • L ζ‖ ^ 2 ∂stdGaussian E ≤
        (1 + kap κ₀ (Module.finrank ℝ E) * h) * ‖v‖ ^ 2 + kap κ₀ (Module.finrank ℝ E) * (h * ε₁) := by
  have := step_sq (ν := stdGaussian E) (ζ := id) (M := fun _ => (0 : H)) (Δ := fun _ => (0 : H)) measurable_id Measure.map_id
    h0 h1 k0 e1 le_rfl le_rfl (memLp_const _) (memLp_const _) (by simp) hw hL (by simp) (by simp)
  simpa using this

/-! ### Euler schemes -/

/-- Bounded Lipschitz coefficients. -/
structure Coef (g : H → E →L[ℝ] H) (b : H → H) (Λ : ℝ) : Prop where
  nn : 0 ≤ Λ
  gb : ∀ y, ‖g y‖ ≤ Λ
  bb : ∀ y, ‖b y‖ ≤ Λ
  gl : ∀ y y', ‖g y - g y'‖ ≤ Λ * ‖y - y'‖
  bl : ∀ y y', ‖b y - b y'‖ ≤ Λ * ‖y - y'‖

variable {g : H → E →L[ℝ] H} {b : H → H} {Λ : ℝ}

theorem Coef.cg (C : Coef g b Λ) : Continuous g :=
  (LipschitzWith.of_dist_le' (K := Λ) fun y y' => by simpa only [dist_eq_norm] using C.gl y y').continuous

theorem Coef.cb (C : Coef g b Λ) : Continuous b :=
  (LipschitzWith.of_dist_le' (K := Λ) fun y y' => by simpa only [dist_eq_norm] using C.bl y y').continuous

/-- One Euler step. -/
noncomputable def eul (g : H → E →L[ℝ] H) (b : H → H) (h : ℝ) (y : H) (ζ : E) : H := y + h • b y + √h • g y ζ

/-- One Euler step with the coefficients frozen at the second component. -/
noncomputable def fro (g : H → E →L[ℝ] H) (b : H → H) (h : ℝ) (p : H × H) (ζ : E) : H × H :=
  (p.1 + h • b p.2 + √h • g p.2 ζ, p.2)

theorem Coef.meas_eul (C : Coef g b Λ) (h : ℝ) : Measurable fun p : H × E => eul g b h p.1 p.2 := by
  have c1 := C.cg
  have c2 := C.cb
  have : Continuous fun p : H × E => eul g b h p.1 p.2 := by unfold eul; fun_prop
  exact this.measurable

theorem Coef.meas_fro (C : Coef g b Λ) (h : ℝ) : Measurable fun p : (H × H) × E => fro g b h p.1 p.2 := by
  have c1 := C.cg
  have c2 := C.cb
  have : Continuous fun p : (H × H) × E => fro g b h p.1 p.2 := by unfold fro; fun_prop
  exact this.measurable

/-- The constant for coefficients with the bound `Λ`. -/
noncomputable def cst (D Λ : ℝ) : ℝ := kap (2 * Λ ^ 2) D * (1 + 2 * Λ ^ 2)

theorem cst_ge {D : ℝ} (D0 : 0 ≤ D) (Λ : ℝ) : 7 ≤ kap (2 * Λ ^ 2) D ∧ kap (2 * Λ ^ 2) D ≤ cst D Λ ∧
    kap (2 * Λ ^ 2) D * (2 * Λ ^ 2) ≤ cst D Λ ∧ 7 ≤ cst D Λ := by
  have h1 : 7 ≤ kap (2 * Λ ^ 2) D := by
    unfold kap
    have : 0 ≤ 4 * (2 * Λ ^ 2) * (1 + D) := by positivity
    linarith
  have h2 : 0 ≤ 2 * Λ ^ 2 := by positivity
  have h3 : 0 ≤ kap (2 * Λ ^ 2) D * (2 * Λ ^ 2) := by positivity
  unfold cst
  refine ⟨h1, ?_, ?_, ?_⟩ <;> nlinarith

theorem sq_le_of_le {a x y : ℝ} (a0 : 0 ≤ a) (h : a ≤ x + y) : a ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

/-- Distance between the frozen and the Euler scheme. -/
theorem Coef.fine1 (C : Coef g b Λ) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (p : H × H) (y : H) :
    Integrable (fun ζ => ‖(fro g b h p ζ).1 - eul g b h y ζ‖ ^ 2) (stdGaussian E) ∧
      ∫ ζ, ‖(fro g b h p ζ).1 - eul g b h y ζ‖ ^ 2 ∂stdGaussian E ≤
        (1 + cst (Module.finrank ℝ E) Λ * h) * ‖p.1 - y‖ ^ 2 + cst (Module.finrank ℝ E) Λ * h * ‖p.1 - p.2‖ ^ 2 := by
  have D0 : (0 : ℝ) ≤ Module.finrank ℝ E := by positivity
  obtain ⟨c1, c2, c3, c4⟩ := cst_ge D0 Λ
  have t : ‖p.2 - y‖ ≤ ‖p.1 - y‖ + ‖p.1 - p.2‖ := by
    have : p.2 - y = (p.1 - y) - (p.1 - p.2) := by abel
    rw [this]; exact norm_sub_le _ _
  have t2 := sq_le_of_le (norm_nonneg _) t
  have hw : ‖b p.2 - b y‖ ^ 2 ≤ 2 * Λ ^ 2 * ‖p.1 - y‖ ^ 2 + 2 * Λ ^ 2 * ‖p.1 - p.2‖ ^ 2 := by
    calc _ ≤ (Λ * ‖p.2 - y‖) ^ 2 := by gcongr; exact C.bl _ _
      _ = Λ ^ 2 * ‖p.2 - y‖ ^ 2 := by ring
      _ ≤ Λ ^ 2 * (2 * ‖p.1 - y‖ ^ 2 + 2 * ‖p.1 - p.2‖ ^ 2) := by gcongr
      _ = _ := by ring
  have hL : ‖g p.2 - g y‖ ^ 2 ≤ 2 * Λ ^ 2 * ‖p.1 - y‖ ^ 2 + 2 * Λ ^ 2 * ‖p.1 - p.2‖ ^ 2 := by
    calc _ ≤ (Λ * ‖p.2 - y‖) ^ 2 := by gcongr; exact C.gl _ _
      _ = Λ ^ 2 * ‖p.2 - y‖ ^ 2 := by ring
      _ ≤ Λ ^ 2 * (2 * ‖p.1 - y‖ ^ 2 + 2 * ‖p.1 - p.2‖ ^ 2) := by gcongr
      _ = _ := by ring
  have key := step_sq0 (E := E) h0 h1 (by positivity) (by positivity) hw hL
  have e : (fun ζ => ‖(fro g b h p ζ).1 - eul g b h y ζ‖ ^ 2) =
      fun ζ => ‖(p.1 - y) + h • (b p.2 - b y) + √h • (g p.2 - g y) ζ‖ ^ 2 := by
    funext ζ
    have e0 : (g p.2 - g y) ζ = g p.2 ζ - g y ζ := rfl
    rw [e0]
    simp only [fro, eul]
    congr 2
    module
  rw [e]
  refine ⟨key.1, key.2.trans ?_⟩
  have q1 : kap (2 * Λ ^ 2) (Module.finrank ℝ E) * h * ‖p.1 - y‖ ^ 2 ≤ cst (Module.finrank ℝ E) Λ * h * ‖p.1 - y‖ ^ 2 := by
    gcongr
  have q2 : kap (2 * Λ ^ 2) (Module.finrank ℝ E) * (2 * Λ ^ 2) * (h * ‖p.1 - p.2‖ ^ 2) ≤
      cst (Module.finrank ℝ E) Λ * (h * ‖p.1 - p.2‖ ^ 2) := by gcongr
  linarith

/-- An Euler step from `x`, seen from a fixed point `y`. -/
theorem Coef.still {w₀ : H} {L₀ : E →L[ℝ] H} (Λ0 : 0 ≤ Λ) (hw : ‖w₀‖ ≤ Λ) (hL : ‖L₀‖ ≤ Λ) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1)
    (x y : H) :
    Integrable (fun ζ => ‖x + h • w₀ + √h • L₀ ζ - y‖ ^ 2) (stdGaussian E) ∧
      ∫ ζ, ‖x + h • w₀ + √h • L₀ ζ - y‖ ^ 2 ∂stdGaussian E ≤
        (1 + cst (Module.finrank ℝ E) Λ * h) * ‖x - y‖ ^ 2 + cst (Module.finrank ℝ E) Λ * h := by
  have D0 : (0 : ℝ) ≤ Module.finrank ℝ E := by positivity
  obtain ⟨c1, c2, c3, c4⟩ := cst_ge D0 Λ
  have a1 : ‖w₀‖ ^ 2 ≤ 2 * Λ ^ 2 * ‖x - y‖ ^ 2 + 2 * Λ ^ 2 := by
    have : ‖w₀‖ ^ 2 ≤ Λ ^ 2 := by gcongr
    have : 0 ≤ 2 * Λ ^ 2 * ‖x - y‖ ^ 2 := by positivity
    nlinarith [sq_nonneg Λ]
  have a2 : ‖L₀‖ ^ 2 ≤ 2 * Λ ^ 2 * ‖x - y‖ ^ 2 + 2 * Λ ^ 2 := by
    have : ‖L₀‖ ^ 2 ≤ Λ ^ 2 := by gcongr
    have : 0 ≤ 2 * Λ ^ 2 * ‖x - y‖ ^ 2 := by positivity
    nlinarith [sq_nonneg Λ]
  have key := step_sq0 (E := E) h0 h1 (by positivity) (by positivity) a1 a2
  have e : (fun ζ => ‖x + h • w₀ + √h • L₀ ζ - y‖ ^ 2) = fun ζ => ‖(x - y) + h • w₀ + √h • L₀ ζ‖ ^ 2 := by
    funext ζ; congr 2; abel
  rw [e]
  refine ⟨key.1, key.2.trans ?_⟩
  have q1 : kap (2 * Λ ^ 2) (Module.finrank ℝ E) * h * ‖x - y‖ ^ 2 ≤ cst (Module.finrank ℝ E) Λ * h * ‖x - y‖ ^ 2 := by gcongr
  have q2 : kap (2 * Λ ^ 2) (Module.finrank ℝ E) * (2 * Λ ^ 2) * h ≤ cst (Module.finrank ℝ E) Λ * h := by gcongr
  linarith

/-- Two Euler steps with different step sizes and the same noise. -/
theorem Coef.change (C : Coef g b Λ) {h k : ℝ} (k0 : 0 < k) (kh : k ≤ h) (h1 : h ≤ 1) (x y : H) :
    Integrable (fun ζ => ‖eul g b h x ζ - eul g b k y ζ‖ ^ 2) (stdGaussian E) ∧
      ∫ ζ, ‖eul g b h x ζ - eul g b k y ζ‖ ^ 2 ∂stdGaussian E ≤
        (1 + cst (Module.finrank ℝ E) Λ * h) * ‖x - y‖ ^ 2 + cst (Module.finrank ℝ E) Λ * h * (1 - k / h) ^ 2 := by
  have h0 : 0 < h := k0.trans_le kh
  have D0 : (0 : ℝ) ≤ Module.finrank ℝ E := by positivity
  obtain ⟨c1, c2, c3, c4⟩ := cst_ge D0 Λ
  have L0 := C.nn
  have q0 : 0 ≤ k / h := by positivity
  have q1 : k / h ≤ 1 := (div_le_one h0).mpr kh
  have r1 : k / h ≤ √k / √h := by
    rw [← Real.sqrt_div k0.le]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have r2 : √k / √h ≤ 1 := (div_le_one (Real.sqrt_pos.mpr h0)).mpr (Real.sqrt_le_sqrt kh)
  have hw : ‖b x - (k / h) • b y‖ ^ 2 ≤ 2 * Λ ^ 2 * ‖x - y‖ ^ 2 + 2 * Λ ^ 2 * (1 - k / h) ^ 2 := by
    have : ‖b x - (k / h) • b y‖ ≤ Λ * ‖x - y‖ + Λ * (1 - k / h) := by
      have e : b x - (k / h) • b y = (b x - b y) + (1 - k / h) • b y := by module
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add (C.bl _ _) ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), mul_comm]
      exact mul_le_mul_of_nonneg_right (C.bb y) (by linarith)
    have := sq_le_of_le (norm_nonneg _) this
    linarith
  have hL : ‖g x - (√k / √h) • g y‖ ^ 2 ≤ 2 * Λ ^ 2 * ‖x - y‖ ^ 2 + 2 * Λ ^ 2 * (1 - k / h) ^ 2 := by
    have : ‖g x - (√k / √h) • g y‖ ≤ Λ * ‖x - y‖ + Λ * (1 - k / h) := by
      have e : g x - (√k / √h) • g y = (g x - g y) + (1 - √k / √h) • g y := by module
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add (C.gl _ _) ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), mul_comm]
      exact mul_le_mul (C.gb y) (by linarith) (by linarith) L0
    have := sq_le_of_le (norm_nonneg _) this
    linarith
  have key := step_sq0 (E := E) h0 h1 (by positivity) (by positivity) hw hL
  have e : (fun ζ => ‖eul g b h x ζ - eul g b k y ζ‖ ^ 2) =
      fun ζ => ‖(x - y) + h • (b x - (k / h) • b y) + √h • (g x - (√k / √h) • g y) ζ‖ ^ 2 := by
    funext ζ
    have e1 : h • (b x - (k / h) • b y) = h • b x - k • b y := by
      rw [smul_sub, smul_smul, mul_div_cancel₀ _ h0.ne']
    have e2 : √h • (g x - (√k / √h) • g y) ζ = √h • g x ζ - √k • g y ζ := by
      have e0 : (g x - (√k / √h) • g y) ζ = g x ζ - (√k / √h) • g y ζ := rfl
      rw [e0, smul_sub, smul_smul, mul_div_cancel₀ _ (Real.sqrt_pos.mpr h0).ne']
    rw [e1, e2]
    simp only [eul]
    congr 2
    abel
  rw [e]
  refine ⟨key.1, key.2.trans ?_⟩
  have q1 : kap (2 * Λ ^ 2) (Module.finrank ℝ E) * h * ‖x - y‖ ^ 2 ≤ cst (Module.finrank ℝ E) Λ * h * ‖x - y‖ ^ 2 := by gcongr
  have q2 : kap (2 * Λ ^ 2) (Module.finrank ℝ E) * (2 * Λ ^ 2) * (h * (1 - k / h) ^ 2) ≤
      cst (Module.finrank ℝ E) Λ * (h * (1 - k / h) ^ 2) := by gcongr
  linarith

end RTS.AnisoEuler
