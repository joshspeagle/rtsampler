import RTS.LargeData.AllTimes.EquilibriumSmallTerms
import RTS.LargeData.AllTimes.LongLangevinKick
/-!
# The two normal vectors of one step (paper: `thm:long-langevin`)

`nse u x ζ` bounds everything that the kick needs from its normal vector `ζ` (`LngFluc.Bd`). `nN` is the same for the pair of normal vectors of
one step, where the direction for the second vector depends on the first one. `nN_mom`: all moments of `nN` are bounded by numbers that do not depend on
the space. `lin_hi`: the part `LngInc.lin` of the change of the Lyapunov function has mean zero.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.LngNoise
open Sampler AnisoKick GelKick GelNoise GelVel GelOne GelPrKick GelPrMean GelPrStep LngFluc LngInc LngKick
open ConstFrictionMoments (HI)

section gen
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} {a b c : ℝ}

/-- The moment of a sum. -/
theorem lint_add (k : ℕ) (mf : Measurable f) (mg : Measurable g) (f0 : ∀ ω, 0 ≤ f ω) (g0 : ∀ ω, 0 ≤ g ω) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (hf : ∫⁻ ω, ENNReal.ofReal (f ω ^ k) ∂μ ≤ ENNReal.ofReal a) (hg : ∫⁻ ω, ENNReal.ofReal (g ω ^ k) ∂μ ≤ ENNReal.ofReal b) :
    ∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ k) ∂μ ≤ ENNReal.ofReal (2 ^ k * (a + b)) := by
  have m1 : Measurable fun ω => ENNReal.ofReal (f ω ^ k) := (mf.pow_const k).ennreal_ofReal
  have m2 : Measurable fun ω => ENNReal.ofReal (g ω ^ k) := (mg.pow_const k).ennreal_ofReal
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (2 ^ k) * (ENNReal.ofReal (f ω ^ k) + ENNReal.ofReal (g ω ^ k)) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_add (pow_nonneg (f0 ω) k) (pow_nonneg (g0 ω) k), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((add_pow_le (f0 ω) (g0 ω) k).trans ?_)
        have : (2 : ℝ) ^ (k - 1) ≤ 2 ^ k := pow_le_pow_right₀ one_le_two (Nat.sub_le k 1)
        exact mul_le_mul_of_nonneg_right this (add_nonneg (pow_nonneg (f0 ω) k) (pow_nonneg (g0 ω) k))
    _ = ENNReal.ofReal (2 ^ k) * (∫⁻ ω, ENNReal.ofReal (f ω ^ k) ∂μ + ∫⁻ ω, ENNReal.ofReal (g ω ^ k) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left m1]
    _ ≤ ENNReal.ofReal (2 ^ k) * (ENNReal.ofReal a + ENNReal.ofReal b) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_add a0 b0, ← ENNReal.ofReal_mul (by positivity)]

/-- An integrable function from a bound of its lower integral. -/
theorem of_lint (mf : Measurable f) (f0 : ∀ ω, 0 ≤ f ω) (c0 : 0 ≤ c) (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal c) :
    Integrable f μ ∧ ∫ ω, f ω ∂μ ≤ c := by
  refine ⟨⟨mf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall f0)).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall f0) mf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal c0 h

end gen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- The bound for one normal vector: its length, the deviation of its length, and its components along `u` and `x`. -/
noncomputable def nse (u x ζ : E) : ℝ := (‖ζ‖ ^ 2 / dd + dd * (1 - ‖ζ‖ ^ 2 / dd) ^ 2) + (⟪ζ, u⟫ ^ 2 + ⟪ζ, x⟫ ^ 2)

theorem nse_nonneg (u x ζ : E) : 0 ≤ nse u x ζ := by unfold nse; positivity

theorem bd_of {B : ℝ} {u x ζ : E} (h : nse u x ζ ≤ B) : Bd B u x ζ := by
  have a : 0 ≤ ‖ζ‖ ^ 2 / dd := by positivity
  have b : 0 ≤ dd * (1 - ‖ζ‖ ^ 2 / dd) ^ 2 := by positivity
  have c := sq_nonneg ⟪ζ, u⟫
  have d := sq_nonneg ⟪ζ, x⟫
  unfold nse at h
  constructor <;> linarith

/-- The bound for the two normal vectors of one step. The kick has the direction `u`, and `u₁ ζ` is the direction after the kick. -/
noncomputable def nN (u x : E) (u₁ : E → Dir E) (ω : E × E) : ℝ := 1 + (nse u x ω.1 + nse (u₁ ω.1 : E) x ω.2)

theorem nN_ge (u x : E) (u₁ : E → Dir E) (ω : E × E) : 1 ≤ nN u x u₁ ω ∧ nse u x ω.1 ≤ nN u x u₁ ω ∧ nse (u₁ ω.1 : E) x ω.2 ≤ nN u x u₁ ω := by
  have a := nse_nonneg u x ω.1
  have b := nse_nonneg (u₁ ω.1 : E) x ω.2
  unfold nN
  exact ⟨by linarith, by linarith, by linarith⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem nse_meas (x : E) : Measurable fun q : E × E => nse q.1 x q.2 := by unfold nse; fun_prop

theorem nse_meas₁ (u x : E) : Measurable (nse u x) := by unfold nse; fun_prop

theorem nN_meas (u x : E) {u₁ : E → Dir E} (hu : Measurable u₁) : Measurable (nN u x u₁) := by
  have c : Measurable fun ω : E × E => (u₁ ω.1 : E) := measurable_subtype_coe.comp (hu.comp measurable_fst)
  exact measurable_const.add (((nse_meas₁ u x).comp measurable_fst).add ((nse_meas x).comp (c.prodMk measurable_snd)))

/-- The bound for the moments of `nse`. -/
noncomputable def cn (k : ℕ) : ℝ := 2 ^ k * (2 ^ k * (2 * (k ! * 2 ^ k) + 4 * (2 * k)! * 16 ^ k) + 2 ^ k * (4 * (2 * k)! + 4 * (2 * k)!))

theorem cn_nonneg (k : ℕ) : 0 ≤ cn k := by unfold cn; positivity

/-- **All moments of `nse` are bounded by numbers that do not depend on the space.** -/
theorem nse_mom (hD : 2 ≤ Module.finrank ℝ E) {u x : E} (hu : ‖u‖ ≤ 1) (hx : ‖x‖ ≤ 1) (k : ℕ) :
    ∫⁻ ζ, ENNReal.ofReal (nse u x ζ ^ k) ∂stdGaussian E ≤ ENNReal.ofReal (cn k) := by
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have z : ∫⁻ ζ : E, ENNReal.ofReal ((‖ζ‖ ^ 2 / dd) ^ k) ∂stdGaussian E ≤ ENNReal.ofReal (2 * (k ! * 2 ^ k)) := by
    have a := zmom (E := E) hD k
    rw [← ofReal_integral_eq_lintegral_ofReal a.1 (.of_forall fun ζ => by positivity)]
    exact ENNReal.ofReal_le_ofReal a.2
  have y : ∫⁻ ζ : E, ENNReal.ofReal ((dd * (1 - ‖ζ‖ ^ 2 / dd) ^ 2) ^ k) ∂stdGaussian E ≤ ENNReal.ofReal (4 * (2 * k)! * 16 ^ k) := by
    have e : ∀ ζ : E, ENNReal.ofReal ((dd * (1 - ‖ζ‖ ^ 2 / dd) ^ 2) ^ k) = ENNReal.ofReal (dd ^ k) * ENNReal.ofReal ((1 - ‖ζ‖ ^ 2 / dd) ^ (2 * k)) :=
      fun ζ => by rw [← ENNReal.ofReal_mul (by positivity), mul_pow, ← pow_mul]
    simp only [e]
    rw [lintegral_const_mul _ (by fun_prop)]
    refine (mul_le_mul' le_rfl (LngMom.chi_mom hD k)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  have t : ∀ a : E, ‖a‖ ≤ 1 → ∫⁻ ζ : E, ENNReal.ofReal ((⟪ζ, a⟫ ^ 2) ^ k) ∂stdGaussian E ≤ ENNReal.ofReal (4 * (2 * k)!) := fun a ha => by
    simp only [← pow_mul]
    refine (LngMom.inner_mom a k).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) ha)
  unfold nse cn
  exact lint_add k (by fun_prop) (by fun_prop) (fun ζ => by positivity) (fun ζ => by positivity) (by positivity) (by positivity)
    (lint_add k (by fun_prop) (by fun_prop) (fun ζ => by positivity) (fun ζ => by positivity) (by positivity) (by positivity) z y)
    (lint_add k (by fun_prop) (by fun_prop) (fun ζ => by positivity) (fun ζ => by positivity) (by positivity) (by positivity) (t u hu) (t x hx))

/-- The bound for the moments of `nN`. -/
noncomputable def cN (k : ℕ) : ℝ := 2 ^ k * (1 + 2 ^ k * (cn k + cn k))

theorem cN_nonneg (k : ℕ) : 0 ≤ cN k := by have := cn_nonneg k; unfold cN; positivity

theorem nse_fst (hD : 2 ≤ Module.finrank ℝ E) {u x : E} (hu : ‖u‖ ≤ 1) (hx : ‖x‖ ≤ 1) (k : ℕ) :
    ∫⁻ ω : E × E, ENNReal.ofReal (nse u x ω.1 ^ k) ∂(stdGaussian E).prod (stdGaussian E) ≤ ENNReal.ofReal (cn k) := by
  have m1 : Measurable fun ω : E × E => nse u x ω.1 := (nse_meas₁ u x).comp measurable_fst
  rw [lintegral_prod _ (m1.pow_const k).ennreal_ofReal.aemeasurable]
  calc _ = ∫⁻ ζ : E, ENNReal.ofReal (nse u x ζ ^ k) ∂stdGaussian E := lintegral_congr fun ζ => by simp
    _ ≤ _ := nse_mom hD hu hx k

theorem nse_snd (hD : 2 ≤ Module.finrank ℝ E) {x : E} (hx : ‖x‖ ≤ 1) {u₁ : E → Dir E} (hu₁ : Measurable u₁) (k : ℕ) :
    ∫⁻ ω : E × E, ENNReal.ofReal (nse (u₁ ω.1 : E) x ω.2 ^ k) ∂(stdGaussian E).prod (stdGaussian E) ≤ ENNReal.ofReal (cn k) := by
  have c : Measurable fun ω : E × E => (u₁ ω.1 : E) := measurable_subtype_coe.comp (hu₁.comp measurable_fst)
  have m2 : Measurable fun ω : E × E => nse (u₁ ω.1 : E) x ω.2 := (nse_meas x).comp (c.prodMk measurable_snd)
  rw [lintegral_prod _ (m2.pow_const k).ennreal_ofReal.aemeasurable]
  calc _ ≤ ∫⁻ _ : E, ENNReal.ofReal (cn k) ∂stdGaussian E := lintegral_mono fun ζ => nse_mom hD (norm_dir (u₁ ζ)).le hx k
    _ = _ := by simp

theorem nN_lint (hD : 2 ≤ Module.finrank ℝ E) {u x : E} (hu : ‖u‖ ≤ 1) (hx : ‖x‖ ≤ 1) {u₁ : E → Dir E} (hu₁ : Measurable u₁) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (nN u x u₁ ω ^ k) ∂(stdGaussian E).prod (stdGaussian E) ≤ ENNReal.ofReal (cN k) := by
  have c : Measurable fun ω : E × E => (u₁ ω.1 : E) := measurable_subtype_coe.comp (hu₁.comp measurable_fst)
  have m1 : Measurable fun ω : E × E => nse u x ω.1 := (nse_meas₁ u x).comp measurable_fst
  have m2 : Measurable fun ω : E × E => nse (u₁ ω.1 : E) x ω.2 := (nse_meas x).comp (c.prodMk measurable_snd)
  have k0 := cn_nonneg k
  have a3 : ∫⁻ _ : E × E, ENNReal.ofReal ((1 : ℝ) ^ k) ∂(stdGaussian E).prod (stdGaussian E) ≤ ENNReal.ofReal 1 := by simp
  have a4 := lint_add k m1 m2 (fun ω => nse_nonneg _ _ _) (fun ω => nse_nonneg _ _ _) k0 k0 (nse_fst hD hu hx k) (nse_snd hD hx hu₁ k)
  have a5 : 0 ≤ 2 ^ k * (cn k + cn k) := by positivity
  have a6 := lint_add (f := fun _ => (1 : ℝ)) k measurable_const (m1.add m2) (fun _ => zero_le_one)
    (fun ω => add_nonneg (nse_nonneg _ _ _) (nse_nonneg _ _ _)) zero_le_one a5 a3 a4
  simp only [nN, cN]
  exact a6

/-- **All moments of the noise of one step** are finite, with bounds that do not depend on the space. -/
theorem nN_mom (hD : 2 ≤ Module.finrank ℝ E) {u x : E} (hu : ‖u‖ ≤ 1) (hx : ‖x‖ ≤ 1) {u₁ : E → Dir E} (hu₁ : Measurable u₁) (k : ℕ) :
    Integrable (fun ω => nN u x u₁ ω ^ k) ((stdGaussian E).prod (stdGaussian E)) ∧
      ∫ ω, nN u x u₁ ω ^ k ∂(stdGaussian E).prod (stdGaussian E) ≤ cN k :=
  of_lint ((nN_meas u x hu₁).pow_const k) (fun ω => pow_nonneg (zero_le_one.trans (nN_ge u x u₁ ω).1) k) (cN_nonneg k) (nN_lint hD hu hx hu₁ k)

/-! ### Mean zero -/

section mean
variable {f : E → ℝ} {c γ h Λ c₁ c₂ : ℝ}

theorem hi_fst (H : HI (stdGaussian E) f c) : HI ((stdGaussian E).prod (stdGaussian E)) (fun ω => f ω.1) c :=
  ⟨H.1.comp_fst _, by rw [integral_fun_fst]; simp [H.2]⟩

theorem hi_snd (H : HI (stdGaussian E) f c) : HI ((stdGaussian E).prod (stdGaussian E)) (fun ω => f ω.2) c :=
  ⟨H.1.comp_snd _, by rw [integral_fun_snd]; simp [H.2]⟩

/-- The part of the refresh with mean zero, where the direction before the refresh depends on the first normal vector. -/
theorem fr_hi (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hs : c₁ ^ 2 + c₂ ^ 2 = 1)
    {u₁ : E → Dir E} (hu₁ : Measurable u₁) (w : E) :
    HI ((stdGaussian E).prod (stdGaussian E)) (fun ω => ⟪w, fr γ h c₂ (u₁ ω.1 : E) ω.2⟫) 0 := by
  have d2 : (2 : ℝ) ≤ dd := by exact_mod_cast hD
  have cu : Measurable fun ω : E × E => (u₁ ω.1 : E) := measurable_subtype_coe.comp (hu₁.comp measurable_fst)
  have ct : Continuous fun q : E × E => ⟪w, flp (c₂ * (√(2 * γ * h) / √dd)) (c₂ * alp dd γ h) q.1 q.2⟫ := by
    unfold flp cpr qc qua proj; fun_prop
  have mt : Measurable fun ω : E × E => ⟪w, fr γ h c₂ (u₁ ω.1 : E) ω.2⟫ := ct.measurable.comp (cu.prodMk measurable_snd)
  have I : Integrable (fun ω : E × E => ⟪w, fr γ h c₂ (u₁ ω.1 : E) ω.2⟫) ((stdGaussian E).prod (stdGaussian E)) := by
    have i := (nN_mom hD (u := (0 : E)) (x := (0 : E)) (by simp) (by simp) hu₁ 6).1
    refine (((integrable_const (1 : ℝ)).add (i.const_mul (10 ^ 4 * (h * (h ^ 2 + 1 / dd) * (1 + γ) ^ 6)))).const_mul ‖w‖).mono' mt.aestronglyMeasurable
      (.of_forall fun ω => ?_)
    obtain ⟨n1, -, n3⟩ := nN_ge (0 : E) 0 u₁ ω
    have b : ‖fr γ h c₂ (u₁ ω.1 : E) ω.2‖ ^ 2 ≤ _ := flp_b (B := (1 + γ) * nN 0 0 u₁ ω) (Λ := 1 + γ) (x := 0) d2 g0 (by linarith) (by linarith)
      (le_mul_of_one_le_right (by linarith) n1) h0 h1 hs (bd_of (n3.trans (le_mul_of_one_le_left (by linarith) (by linarith))))
    have q : ‖fr γ h c₂ (u₁ ω.1 : E) ω.2‖ ≤ 1 + ‖fr γ h c₂ (u₁ ω.1 : E) ω.2‖ ^ 2 := by nlinarith [sq_nonneg (‖fr γ h c₂ (u₁ ω.1 : E) ω.2‖ - 1)]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (q.trans ?_) (norm_nonneg _))
    exact add_le_add le_rfl (b.trans (le_of_eq (by ring)))
  refine ⟨I, ?_⟩
  rw [integral_prod _ I]
  calc _ = ∫ _ : E, (0 : ℝ) ∂stdGaussian E := by
        congr 1; ext ζ; exact (flp_mean hD (u₁ ζ) w (c₂ * (√(2 * γ * h) / √dd)) (c₂ * alp dd γ h)).2
    _ = 0 := by simp

/-- **The linear part of the change of the Lyapunov function has mean zero.** -/
theorem lin_hi (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hs : c₁ ^ 2 + c₂ ^ 2 = 1)
    {u₁ : E → Dir E} (hu₁ : Measurable u₁) (β ε η : ℝ) (X Z S : E) (u : Dir E) :
    HI ((stdGaussian E).prod (stdGaussian E)) (fun ω => lin β ε η h X Z (u : E) (mU γ h c₁ c₂ S (u : E) (u₁ ω.1 : E) ω.1 ω.2)
      (mZ γ h c₁ c₂ S (u : E) (u₁ ω.1 : E) ω.1 ω.2) (mX γ h c₂ (u₁ ω.1 : E) ω.2)) 0 := by
  have a1 : ∀ w : E, HI ((stdGaussian E).prod (stdGaussian E)) (fun ω => ⟪w, fl γ h c₁ S (u : E) ω.1⟫) 0 := fun w => hi_fst (fluc_mean hD u w _ _ _)
  have a2 : ∀ w : E, HI ((stdGaussian E).prod (stdGaussian E)) (fun ω => ⟪w, ω.1⟫) 0 := fun w => hi_fst (hi_lin w)
  have a3 := fr_hi (γ := γ) (h := h) hD g0 h0 h1 hs hu₁
  have a4 : ∀ w : E, HI ((stdGaussian E).prod (stdGaussian E)) (fun ω => ⟪w, ω.2⟫) 0 := fun w => hi_snd (hi_lin w)
  have b1 : ∀ w : E, HI ((stdGaussian E).prod (stdGaussian E)) (fun ω => ⟪w, mU γ h c₁ c₂ S (u : E) (u₁ ω.1 : E) ω.1 ω.2⟫) 0 := fun w => by
    have := (((a1 w).add ((a2 w).mul (c₁ * alp dd γ h))).mul (1 - gg dd γ h c₂)).add ((a3 w).add ((a4 w).mul (c₂ * alp dd γ h)))
    simp only [mul_zero, add_zero] at this
    exact this.congr (fun ω => by rw [mU]; simp only [inner_add_right, real_inner_smul_right]) rfl
  have b2 : ∀ w : E, HI ((stdGaussian E).prod (stdGaussian E)) (fun ω => ⟪w, mZ γ h c₁ c₂ S (u : E) (u₁ ω.1 : E) ω.1 ω.2⟫) 0 := fun w => by
    have := (((a1 w).mul (1 - gg dd γ h c₂)).add ((a2 w).mul (-(gg dd γ h c₂ * (c₁ * alp dd γ h))))).add (a3 w)
    simp only [mul_zero, add_zero] at this
    exact this.congr (fun ω => by rw [mZ]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right]; ring) rfl
  have b3 : ∀ w : E, HI ((stdGaussian E).prod (stdGaussian E)) (fun ω => ⟪w, mX γ h c₂ (u₁ ω.1 : E) ω.2⟫) 0 := fun w => by
    have := ((a3 w).add ((a4 w).mul (c₂ * alp dd γ h))).mul (-(h / 2))
    simp only [mul_zero, add_zero] at this
    exact this.congr (fun ω => by rw [mX]; simp only [inner_neg_right, inner_add_right, real_inner_smul_right]; ring) rfl
  have := ((b2 ((h / 2) • (β • X + ε • Z + (η * ⟪(u : E), X⟫) • (u : E)) + Z + ε • X)).add
    (b3 (β • X + ε • Z + (η * ⟪(u : E), X⟫) • (u : E)))).add ((b1 (X + h • Z)).mul (η * ⟪(u : E), X⟫))
  simp only [mul_zero, add_zero] at this
  exact this.congr (fun ω => by rw [lin]) rfl

end mean

end RTS.LngNoise
