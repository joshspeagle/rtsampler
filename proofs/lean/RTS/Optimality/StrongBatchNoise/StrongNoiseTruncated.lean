import RTS.Accuracy.GrowingNoise.PolynomialMomentBias
import RTS.Accuracy.ErrorOfAverages.AverageErrorMoments

/-!
# One step on truncated functions (paper: `thm:strong-general`)

The energy `V` need not have an exponential moment that is uniform in the step, but the weight `(1 + h V) ^ (θ / h)` with `h = e ^ 2`
does. A test function is therefore cut to zero where `h V > 1`. The cut costs terms that are exponentially small in `1 / h`, and all
remainders are bounded by the weight: `step` for the mean after one step, `var` for the variance.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.StrnCut

open StepExpansion GrowWeight GrowBias
open TavgChain (vc)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {θ e A : ℝ} {f : E × E → ℝ} {z : E × E}

/-- A function cut to zero where `e² V > 1`. -/
noncomputable def tr (V : E × E → ℝ) (e : ℝ) (f : E × E → ℝ) (z : E × E) : ℝ := if e ^ 2 * V z ≤ 1 then f z else 0

theorem tr_near (h : e ^ 2 * V z ≤ 1) : tr V e f z = f z := if_pos h

theorem tr_far (h : ¬ e ^ 2 * V z ≤ 1) : tr V e f z = 0 := if_neg h

theorem tr_sq (e : ℝ) (f : E × E → ℝ) (z : E × E) : tr V e f z ^ 2 = tr V e (fun y => f y ^ 2) z := by
  unfold tr; split_ifs <;> simp

theorem tr_abs (e : ℝ) (f : E × E → ℝ) (z : E × E) : |tr V e f z| ≤ |f z| := by
  unfold tr; split_ifs <;> simp

theorem tr_meas [MeasurableSpace E] (mV : Measurable V) (mf : Measurable f) (e : ℝ) : Measurable (tr V e f) :=
  Measurable.ite (measurableSet_le (mV.const_mul _) measurable_const) mf measurable_const

theorem le_inv (e0 : 0 < e) {x : ℝ} : e ^ 2 * x ≤ 1 ↔ x ≤ 1 / e ^ 2 := by
  rw [le_div_iff₀ (by positivity), mul_comm]

/-- The cut of a function of slow growth is bounded by the weight. -/
theorem tr_le (V0 : ∀ z, 0 ≤ V z) (e0 : 0 < e) (θ0 : 0 ≤ θ) (A0 : 0 ≤ A) (hf : ∀ z, |f z| ≤ A * exp (θ / 2 * V z)) (z : E × E) :
    |tr V e f z| ≤ A * wt θ (e ^ 2) (V z) := by
  have h0 : 0 < e ^ 2 := by positivity
  by_cases hz : e ^ 2 * V z ≤ 1
  · rw [tr_near hz]
    exact (hf z).trans (by gcongr; exact wt_near h0 θ0 (V0 z) ((le_inv e0).mp hz))
  · rw [tr_far hz, abs_zero]
    have := (wt_pos (θ := θ) h0 (V0 z)).le
    positivity

/-- The cut of a function of slow growth is bounded. -/
theorem tr_bd (e0 : 0 < e) (θ0 : 0 ≤ θ) (A0 : 0 ≤ A) (hf : ∀ z, |f z| ≤ A * exp (θ * V z)) (z : E × E) :
    |tr V e f z| ≤ A * exp (θ / e ^ 2) := by
  by_cases hz : e ^ 2 * V z ≤ 1
  · rw [tr_near hz]
    refine (hf z).trans ?_
    have := (le_inv e0).mp hz
    gcongr
    calc θ * V z ≤ θ * (1 / e ^ 2) := by gcongr
      _ = _ := by ring
  · rw [tr_far hz, abs_zero]; positivity

theorem wt_half {h x : ℝ} (h0 : 0 < h) (x0 : 0 ≤ x) : wt (θ / 2) h x ^ 2 = wt θ h x := by
  rw [wt, wt, ← rpow_natCast, ← rpow_mul (by positivity)]
  congr 1; push_cast; ring

/-- A function of polynomial growth is bounded by the weight, and its far part is of order `e⁴`. -/
theorem poly (V0 : ∀ z, 0 ≤ V z) (θ0 : 0 < θ) (A0 : 0 ≤ A) {p : ℕ} (hf : ∀ z, |f z| ≤ A * (1 + V z) ^ p) :
    ∃ e₂, 0 < e₂ ∧ e₂ ≤ 1 ∧ ∃ C, 0 ≤ C ∧ ∀ e, 0 < e → e ≤ e₂ → ∀ z,
      |f z| ≤ C * wt θ (e ^ 2) (V z) ∧ |f z - tr V e f z| ≤ C * e ^ 4 * wt θ (e ^ 2) (V z) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (p + 2 : ℕ) := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 1 + m / θ := ⟨_, rfl⟩
  have Λ1 : 1 ≤ Λ := by rw [hΛ]; linarith [(by positivity : 0 ≤ m / θ)]
  refine ⟨min 1 (θ / m), by positivity, min_le_left _ _, A * Λ ^ (p + 2), by positivity, fun e e0 he z => ?_⟩
  have e1 : e ≤ 1 := he.trans (min_le_left _ _)
  have h0 : 0 < e ^ 2 := by positivity
  have hs : e ^ 2 ≤ e := by nlinarith
  have hc : e ^ 2 * (p + 2 : ℕ) ≤ θ := by
    rw [← hm]; exact (mul_le_mul_of_nonneg_right hs m0.le).trans ((le_div_iff₀ m0).mp (he.trans (min_le_right _ _)))
  have v := V0 z
  have P : (1 + V z) ^ (p + 2) ≤ Λ ^ (p + 2) * wt θ (e ^ 2) (V z) := by
    have a : 1 + V z ≤ Λ * (1 + θ / m * V z) := by
      have q : Λ * (1 + θ / m * V z) = Λ + (θ / m + 1) * V z := by rw [hΛ]; field_simp
      have : 0 ≤ θ / m * V z := by positivity
      rw [q]; linarith
    calc _ ≤ (Λ * (1 + θ / m * V z)) ^ (p + 2) := by gcongr
      _ = Λ ^ (p + 2) * (1 + θ / m * V z) ^ (p + 2) := mul_pow _ _ _
      _ ≤ _ := by gcongr; rw [hm]; exact pow_le_wt h0 v (by omega) hc
  have w0 := (wt_pos (θ := θ) h0 v).le
  constructor
  · refine (hf z).trans ?_
    calc _ ≤ A * (1 + V z) ^ (p + 2) := by gcongr <;> first | linarith | omega
      _ ≤ A * (Λ ^ (p + 2) * wt θ (e ^ 2) (V z)) := by gcongr
      _ = _ := by ring
  · by_cases hz : e ^ 2 * V z ≤ 1
    · rw [tr_near hz, sub_self, abs_zero]; positivity
    · rw [tr_far hz, sub_zero]
      have o : 1 ≤ e ^ 4 * (1 + V z) ^ 2 := by
        have a := (not_le.mp hz).le
        have b : (1 : ℝ) ≤ (e ^ 2 * V z) ^ 2 := one_le_pow₀ a
        have c : (e ^ 2 * V z) ^ 2 ≤ (e ^ 2 * (1 + V z)) ^ 2 := by gcongr; linarith
        calc (1 : ℝ) ≤ (e ^ 2 * (1 + V z)) ^ 2 := b.trans c
          _ = _ := by ring
      calc _ ≤ A * (1 + V z) ^ p * 1 := by rw [mul_one]; exact hf z
        _ ≤ A * (1 + V z) ^ p * (e ^ 4 * (1 + V z) ^ 2) := by gcongr
        _ = A * e ^ 4 * (1 + V z) ^ (p + 2) := by rw [pow_add]; ring
        _ ≤ A * e ^ 4 * (Λ ^ (p + 2) * wt θ (e ^ 2) (V z)) := by gcongr
        _ = _ := by ring

/-- Integrability from a bound on the lower integral. -/
theorem of_lint {X : Type*} [MeasurableSpace X] {μ : Measure X} {w : X → ℝ} (mw : Measurable w) (w0 : ∀ x, 0 ≤ w x) {B : ℝ}
    (B0 : 0 ≤ B) (h : ∫⁻ x, ENNReal.ofReal (w x) ∂μ ≤ ENNReal.ofReal B) : Integrable w μ ∧ ∫ x, w x ∂μ ≤ B := by
  refine ⟨⟨mw.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall w0)).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall w0) mw.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal B0 h

variable [MeasurableSpace E] {k : ℝ → Kernel (E × E) (E × E)} {e₀ : ℝ} {j : ℕ}

/-- The remainder of a function `φ` after one step, when `g` is the change per unit of time. -/
def Rm (V : E × E → ℝ) (k : ℝ → Kernel (E × E) (E × E)) (e₀ : ℝ) (j : ℕ) (φ g : E × E → ℝ) : Prop :=
  ∀ θ, 0 < θ → ∃ A, 0 ≤ A ∧ ∀ e, 0 < e → e ≤ e₀ → ∀ z,
    |act (k e) φ z - (φ z + e ^ 2 * g z)| ≤ A * e ^ (2 + j) * exp (θ * V z)

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- **One step on a truncated function**, for an expansion whose second term `g e` may depend on the step. -/
theorem step_gen (mV : Measurable V) (V0 : ∀ z, 0 ≤ V z) (e1 : e₀ ≤ 1) (hj : j ≤ 2) [∀ e, IsMarkovKernel (k e)] (tame : Tame V e₀ k)
    {φ : E × E → ℝ} {g : ℝ → E × E → ℝ} (mφ : Measurable φ) (sφ : Slow V φ)
    (ex : ∀ θ, 0 < θ → ∃ A, 0 ≤ A ∧ ∀ e, 0 < e → e ≤ e₀ → ∀ z,
      |act (k e) φ z - (φ z + e ^ 2 * g e z)| ≤ A * e ^ (2 + j) * exp (θ * V z)) (θ0 : 0 < θ) :
    ∃ C, 0 ≤ C ∧ ∀ e, 0 < e → e ≤ e₀ → ∀ z,
      |act (k e) (tr V e φ) z - (tr V e φ z + e ^ 2 * tr V e (g e) z)| ≤ C * e ^ (2 + j) * wt θ (e ^ 2) (V z) := by
  obtain ⟨η, B, η0, B0, hB⟩ := tame (θ / 2) (half_pos θ0)
  obtain ⟨A₁, A10, h₁⟩ := sφ (η / 2) (half_pos η0)
  obtain ⟨A₂, A20, h₂⟩ := sφ (θ / 4) (by positivity)
  obtain ⟨A, A0, hA⟩ := ex (θ / 2) (half_pos θ0)
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = (Nat.factorial 2 : ℝ) / (η / 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = (Nat.factorial 2 : ℝ) / (θ / 4) ^ 2 := ⟨_, rfl⟩
  have c10 : 0 ≤ c₁ := by rw [hc₁]; positivity
  have c20 : 0 ≤ c₂ := by rw [hc₂]; positivity
  refine ⟨A + A₁ * B * c₁ + A₂ * c₂, by positivity, fun e e0 he z => ?_⟩
  have h0 : 0 < e ^ 2 := by positivity
  have v := V0 z
  have pw : (e ^ 2) ^ 2 ≤ e ^ (2 + j) := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one e0.le (he.trans e1) (by omega)
  have s1 := exp_small (half_pos η0) 2 h0
  have s2 := exp_small (by positivity : 0 < θ / 4) 2 h0
  rw [← hc₁] at s1
  rw [← hc₂] at s2
  have w0 := (wt_pos (θ := θ) h0 v).le
  have iφ := slow_integrable tame mφ mV sφ e0 he z
  have mt := tr_meas mV mφ e
  have it : Integrable (tr V e φ) (k e z) := iφ.mono mt.aestronglyMeasurable (.of_forall fun y => tr_abs e φ y)
  by_cases hz : e ^ 2 * V z ≤ 1
  · have near := wt_near h0 θ0.le v ((le_inv e0).mp hz)
    rw [tr_near hz, tr_near hz]
    obtain ⟨ie, le⟩ := of_lint (w := fun y => exp (η * V y)) (by fun_prop) (fun y => (exp_pos _).le) (by positivity)
      (hB e e0 he z)
    have d : |∫ y, (φ y - tr V e φ y) ∂k e z| ≤ A₁ * exp (-(η / 2 / e ^ 2)) * (B * exp (θ / 2 * V z)) := by
      have pt : ∀ y, ‖φ y - tr V e φ y‖ ≤ A₁ * exp (-(η / 2 / e ^ 2)) * exp (η * V y) := fun y => by
        by_cases hy : e ^ 2 * V y ≤ 1
        · rw [tr_near hy, sub_self, norm_zero]; positivity
        · rw [tr_far hy, sub_zero, Real.norm_eq_abs, mul_assoc, ← exp_add]
          refine (h₁ y).trans ?_
          gcongr
          have a : 1 / e ^ 2 ≤ V y := (not_le.mp fun h => hy ((le_inv e0).mpr h)).le
          have : η / 2 * (1 / e ^ 2) ≤ η / 2 * V y := by gcongr
          have q : η / 2 / e ^ 2 = η / 2 * (1 / e ^ 2) := by ring
          rw [q]; linarith
      refine (norm_integral_le_of_norm_le (ie.const_mul _) (.of_forall pt)).trans ?_
      rw [integral_const_mul]; gcongr
    have eq : act (k e) (tr V e φ) z = act (k e) φ z - ∫ y, (φ y - tr V e φ y) ∂k e z := by
      rw [integral_sub iφ it, act, act]; ring
    rw [eq]
    have a := hA e e0 he z
    have x : act (k e) φ z - ∫ y, (φ y - tr V e φ y) ∂k e z - (φ z + e ^ 2 * g e z) =
        (act (k e) φ z - (φ z + e ^ 2 * g e z)) - ∫ y, (φ y - tr V e φ y) ∂k e z := by ring
    rw [x]
    refine (abs_sub _ _).trans ((add_le_add a d).trans ?_)
    have a1 : A * e ^ (2 + j) * exp (θ / 2 * V z) ≤ A * e ^ (2 + j) * wt θ (e ^ 2) (V z) := by gcongr
    have a2 : A₁ * exp (-(η / 2 / e ^ 2)) * (B * exp (θ / 2 * V z)) ≤ A₁ * B * c₁ * e ^ (2 + j) * wt θ (e ^ 2) (V z) := by
      calc _ ≤ A₁ * (c₁ * e ^ (2 + j)) * (B * wt θ (e ^ 2) (V z)) := by gcongr; exact s1.trans (by gcongr)
        _ = _ := by ring
    have a3 : 0 ≤ A₂ * c₂ * e ^ (2 + j) * wt θ (e ^ 2) (V z) := by positivity
    linarith
  · have a : 1 / e ^ 2 ≤ V z := (not_le.mp fun h => hz ((le_inv e0).mpr h)).le
    have far := wt_far h0 θ0.le v le_rfl a
    rw [tr_far hz, tr_far hz, mul_zero, add_zero, sub_zero]
    have b : |act (k e) (tr V e φ) z| ≤ A₂ * exp (θ / 4 / e ^ 2) := by
      have := norm_integral_le_of_norm_le_const (μ := k e z) (f := tr V e φ)
        (.of_forall fun y => (Real.norm_eq_abs _).trans_le (tr_bd e0 (by positivity) A20 h₂ y))
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
      exact this
    have x : exp (θ / 4 / e ^ 2) = exp (-(θ / 4 / e ^ 2)) * exp (θ / 2 * 1 / e ^ 2) := by rw [← exp_add]; congr 1; ring
    have a1 : A₂ * exp (θ / 4 / e ^ 2) ≤ A₂ * c₂ * e ^ (2 + j) * wt θ (e ^ 2) (V z) := by
      calc _ ≤ A₂ * ((c₂ * e ^ (2 + j)) * wt θ (e ^ 2) (V z)) := by rw [x]; gcongr; exact s2.trans (by gcongr)
        _ = _ := by ring
    have a2 : 0 ≤ (A + A₁ * B * c₁) * e ^ (2 + j) * wt θ (e ^ 2) (V z) := by positivity
    linarith

/-- **One step on a truncated function.** -/
theorem step (mV : Measurable V) (V0 : ∀ z, 0 ≤ V z) (e1 : e₀ ≤ 1) (hj : j ≤ 2) [∀ e, IsMarkovKernel (k e)] (tame : Tame V e₀ k)
    {φ g : E × E → ℝ} (mφ : Measurable φ) (sφ : Slow V φ) (ex : Rm V k e₀ j φ g) (θ0 : 0 < θ) :
    ∃ C, 0 ≤ C ∧ ∀ e, 0 < e → e ≤ e₀ → ∀ z,
      |act (k e) (tr V e φ) z - (tr V e φ z + e ^ 2 * tr V e g z)| ≤ C * e ^ (2 + j) * wt θ (e ^ 2) (V z) :=
  step_gen mV V0 e1 hj tame (g := fun _ => g) mφ sφ ex θ0

/-- **The variance of a truncated function after one step.** The function `q` is the change of `φ²` per unit of time. -/
theorem var (mV : Measurable V) (V0 : ∀ z, 0 ≤ V z) (e1 : e₀ ≤ 1) (hj : j ≤ 2) [∀ e, IsMarkovKernel (k e)] (tame : Tame V e₀ k)
    {φ g q : E × E → ℝ} (mφ : Measurable φ) (sφ : Slow V φ) (sg : Slow V g) (ex : Rm V k e₀ j φ g)
    (ex₂ : Rm V k e₀ j (fun z => φ z ^ 2) q) (θ0 : 0 < θ) :
    ∃ C, 0 ≤ C ∧ ∀ e, 0 < e → e ≤ e₀ → ∀ z,
      |vc (k e) (tr V e φ) z - e ^ 2 * tr V e (fun y => q y - 2 * φ y * g y) z| ≤ C * e ^ (2 + j) * wt θ (e ^ 2) (V z) := by
  obtain ⟨C₁, C10, h₁⟩ := step mV V0 e1 hj tame (mφ.pow_const 2) (sφ.pow V0 2) ex₂ θ0
  obtain ⟨C₂, C20, h₂⟩ := step mV V0 e1 hj tame mφ sφ ex (half_pos θ0)
  obtain ⟨A, A0, hA⟩ := sφ (θ / 2 / 2) (by positivity)
  obtain ⟨B, B0, hB⟩ := sg (θ / 2 / 2) (by positivity)
  refine ⟨C₁ + B ^ 2 + 2 * (A + B) * C₂ + C₂ ^ 2, by positivity, fun e e0 he z => ?_⟩
  have h0 : 0 < e ^ 2 := by positivity
  have e1' := he.trans e1
  have w0 := (wt_pos (θ := θ / 2) h0 (V0 z)).le
  have w2 := wt_half (θ := θ) h0 (V0 z)
  have a0 := tr_le V0 e0 (half_pos θ0).le A0 hA z
  have b0 := tr_le V0 e0 (half_pos θ0).le B0 hB z
  have r1 := h₁ e e0 he z
  have r2 := h₂ e e0 he z
  have sq : ∫ y, tr V e φ y ^ 2 ∂k e z = act (k e) (tr V e fun y => φ y ^ 2) z :=
    integral_congr_ae (.of_forall fun y => tr_sq e φ y)
  have ta : tr V e (fun y => φ y ^ 2) z = tr V e φ z ^ 2 := (tr_sq e φ z).symm
  have tb : tr V e (fun y => q y - 2 * φ y * g y) z = tr V e q z - 2 * tr V e φ z * tr V e g z := by
    unfold tr; split_ifs <;> simp
  rw [vc, sq, tb]
  rw [ta] at r1
  change |_ - (act (k e) (tr V e φ) z) ^ 2 - _| ≤ _
  rw [← w2] at r1 ⊢
  obtain ⟨w, hw⟩ : ∃ w, w = wt (θ / 2) (e ^ 2) (V z) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = e ^ (2 + j) := ⟨_, rfl⟩
  obtain ⟨ρ₁, d₁⟩ : ∃ r, r = act (k e) (tr V e fun y => φ y ^ 2) z - (tr V e φ z ^ 2 + e ^ 2 * tr V e q z) := ⟨_, rfl⟩
  obtain ⟨ρ₂, d₂⟩ : ∃ r, r = act (k e) (tr V e φ) z - (tr V e φ z + e ^ 2 * tr V e g z) := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have u1 : u ≤ 1 := by rw [hu]; exact pow_le_one₀ e0.le e1'
  have u4 : (e ^ 2) ^ 2 ≤ u := by rw [hu, ← pow_mul]; exact pow_le_pow_of_le_one e0.le e1' (by omega)
  have h1 : e ^ 2 ≤ 1 := pow_le_one₀ e0.le e1'
  rw [← d₁] at r1
  rw [← d₂] at r2
  rw [← hw] at a0 b0 r1 r2 w0 ⊢
  rw [← hu] at r1 r2 ⊢
  obtain ⟨a, ha⟩ : ∃ a, a = tr V e φ z := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = tr V e g z := ⟨_, rfl⟩
  rw [← ha] at a0 d₁ d₂ ⊢
  rw [← hb] at b0 d₂ ⊢
  have x1 : act (k e) (tr V e fun y => φ y ^ 2) z = a ^ 2 + e ^ 2 * tr V e q z + ρ₁ := by rw [d₁]; ring
  have x2 : act (k e) (tr V e φ) z = a + e ^ 2 * b + ρ₂ := by rw [d₂]; ring
  rw [x1, x2]
  have t : a ^ 2 + e ^ 2 * tr V e q z + ρ₁ - (a + e ^ 2 * b + ρ₂) ^ 2 - e ^ 2 * (tr V e q z - 2 * a * b) =
      ρ₁ - (e ^ 2) ^ 2 * b ^ 2 - 2 * (a + e ^ 2 * b) * ρ₂ - ρ₂ ^ 2 := by ring
  rw [t]
  have y1 : |(e ^ 2) ^ 2 * b ^ 2| ≤ B ^ 2 * u * w ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity), abs_pow]
    calc _ ≤ u * (B * w) ^ 2 := by gcongr
      _ = _ := by ring
  have y2 : |2 * (a + e ^ 2 * b) * ρ₂| ≤ 2 * (A + B) * C₂ * u * w ^ 2 := by
    have : |a + e ^ 2 * b| ≤ (A + B) * w := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h0.le]
      calc _ ≤ A * w + 1 * (B * w) := by gcongr
        _ = _ := by ring
    rw [abs_mul, abs_mul, abs_two]
    calc _ ≤ 2 * ((A + B) * w) * (C₂ * u * w) := by gcongr
      _ = _ := by ring
  have y3 : |ρ₂ ^ 2| ≤ C₂ ^ 2 * u * w ^ 2 := by
    rw [abs_pow]
    calc _ ≤ (C₂ * u * w) ^ 2 := by gcongr
      _ = C₂ ^ 2 * (u * u) * w ^ 2 := by ring
      _ ≤ C₂ ^ 2 * (u * 1) * w ^ 2 := by gcongr
      _ = _ := by ring
  have z1 := abs_sub (ρ₁ - (e ^ 2) ^ 2 * b ^ 2 - 2 * (a + e ^ 2 * b) * ρ₂) (ρ₂ ^ 2)
  have z2 := abs_sub (ρ₁ - (e ^ 2) ^ 2 * b ^ 2) (2 * (a + e ^ 2 * b) * ρ₂)
  have z3 := abs_sub ρ₁ ((e ^ 2) ^ 2 * b ^ 2)
  linarith

end RTS.StrnCut
