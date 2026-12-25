import RTS.Accuracy.GrowingNoise.GrowthStationaryLaw
import RTS.Accuracy.GrowingNoise.GrowthExpansion

/-!
# The bias of the stationary law when only polynomial moments are bounded (paper: `thm:minibatch`)

The weight `(1 + h V) ^ (θ / h)` controls `exp (θ V / 2)` where `V ≤ 1 / h`. The terms from larger `V` are smaller than any
power of `h`, so the expansion is integrated over `V ≤ d / h` only.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.GrowBias

open StepExpansion StepBias GrowWeight

/-- Exponentially small terms are smaller than every power of the step. -/
theorem exp_small {c : ℝ} (c0 : 0 < c) (m : ℕ) {h : ℝ} (h0 : 0 < h) : exp (-(c / h)) ≤ m.factorial / c ^ m * h ^ m := by
  have x0 : 0 < c / h := by positivity
  have k := Real.pow_div_factorial_le_exp (c / h) x0.le m
  have f0 : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have p : 0 < (c / h) ^ m / m.factorial := by positivity
  rw [exp_neg]
  calc _ ≤ ((c / h) ^ m / m.factorial)⁻¹ := inv_anti₀ p k
    _ = _ := by rw [inv_div, div_pow]; field_simp

theorem wt_far {θ h V d : ℝ} (h0 : 0 < h) (θ0 : 0 ≤ θ) (V0 : 0 ≤ V) (d1 : d ≤ 1) (hV : d / h ≤ V) :
    exp (θ / 2 * d / h) ≤ wt θ h V := by
  refine le_trans (exp_le_exp.mpr ?_) (exp_le_wt h0 θ0 V0)
  have : d / h ≤ min V (1 / h) := le_min hV (by gcongr)
  calc θ / 2 * d / h = θ / 2 * (d / h) := by ring
    _ ≤ _ := by gcongr

theorem wt_near {θ h V : ℝ} (h0 : 0 < h) (θ0 : 0 ≤ θ) (V0 : 0 ≤ V) (hV : V ≤ 1 / h) : exp (θ / 2 * V) ≤ wt θ h V := by
  have := exp_le_wt h0 θ0 V0
  rwa [min_eq_left hV] at this

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V : E × E → ℝ} {Γ : Set E}

theorem act_meas (k : Kernel (E × E) (E × E)) [IsMarkovKernel k] {f : E × E → ℝ} (hf : Measurable f) : Measurable (act k f) :=
  (hf.stronglyMeasurable.integral_kernel (κ := k)).measurable

/-- The mass far out is exponentially small. -/
theorem far_mass (mV : Measurable V) (V0 : ∀ z, 0 ≤ V z) {θ B d h : ℝ} (θ0 : 0 ≤ θ) (B0 : 0 ≤ B) (d1 : d ≤ 1) (h0 : 0 < h)
    {μ : Measure (E × E)} [IsProbabilityMeasure μ] (hm : ∫⁻ z, ENNReal.ofReal (wt θ h (V z)) ∂μ ≤ ENNReal.ofReal B) :
    μ.real {z | V z ≤ d / h}ᶜ ≤ B * exp (-(θ / 2 * d / h)) := by
  have m := mul_meas_ge_le_lintegral (μ := μ) (((wt_meas θ h).comp mV).ennreal_ofReal) (ENNReal.ofReal (exp (θ / 2 * d / h)))
  have s : ({z | V z ≤ d / h}ᶜ : Set (E × E)) ⊆ {z | ENNReal.ofReal (exp (θ / 2 * d / h)) ≤ ENNReal.ofReal ((wt θ h ∘ V) z)} :=
    fun z hz => ENNReal.ofReal_le_ofReal (wt_far h0 θ0 (V0 z) d1 (not_le.mp hz).le)
  have k := ((mul_le_mul_right (measure_mono (μ := μ) s) _).trans m).trans hm
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_le_ofReal_iff B0] at k
  have e0 := exp_pos (θ / 2 * d / h)
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ e0, mul_comm]
  exact k

variable {Q : ℝ → Kernel (E × E) (E × E)} [∀ h, IsMarkovKernel (Q h)] {h₀ : ℝ}

set_option maxHeartbeats 1000000 in
/-- **Stationarity on the main region**: the one-step change of a slow function integrates to `O(h⁴)` there. -/
theorem cut (mV : Measurable V) (V0 : ∀ z, 0 ≤ V z) (tame : Tame V h₀ Q) {θ : ℝ} (θ0 : 0 < θ) {B : ℝ} (B0 : 0 ≤ B) :
    ∃ d, 0 < d ∧ d ≤ 1 ∧ ∀ Φ : E × E → ℝ, Measurable Φ → Slow V Φ → ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₀ →
      ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Q h ∘ₘ μ = μ →
        ∫⁻ z, ENNReal.ofReal (wt θ h (V z)) ∂μ ≤ ENNReal.ofReal B →
        |∫ z in {z | V z ≤ d / h}, (act (Q h) Φ z - Φ z) ∂μ| ≤ C * h ^ 4 := by
  obtain ⟨η, A, η0, A0, hA⟩ := tame 1 one_pos
  obtain ⟨d, hd⟩ : ∃ d, d = min 1 (η / 4) := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; positivity
  have d1 : d ≤ 1 := by rw [hd]; exact min_le_left _ _
  have dη : d ≤ η / 4 := by rw [hd]; exact min_le_right _ _
  refine ⟨d, d0, d1, fun Φ mΦ sΦ => ?_⟩
  obtain ⟨A₂, A20, hA₂⟩ := sΦ (η / 2) (by positivity)
  obtain ⟨A₃, A30, hA₃⟩ := sΦ (θ / 4 * d) (by positivity)
  refine ⟨A₂ * A * ((4 : ℕ).factorial / (η / 4) ^ 4) + 2 * A₃ * B * ((4 : ℕ).factorial / (θ / 4 * d) ^ 4), by positivity,
    fun h h0 hh μ hμ hs hm => ?_⟩
  obtain ⟨G, hG⟩ : ∃ G : Set (E × E), G = {z | V z ≤ d / h} := ⟨_, rfl⟩
  obtain ⟨G₁, hG₁⟩ : ∃ G₁ : Set (E × E), G₁ = {z | V z ≤ 1 / h} := ⟨_, rfl⟩
  have mG : MeasurableSet G := by rw [hG]; exact measurableSet_le mV measurable_const
  have mG₁ : MeasurableSet G₁ := by rw [hG₁]; exact measurableSet_le mV measurable_const
  rw [← hG]
  -- the bounded part and the rest
  let F : E × E → ℝ := G₁.indicator Φ
  let F' : E × E → ℝ := G₁ᶜ.indicator Φ
  have mF : Measurable F := mΦ.indicator mG₁
  have mF' : Measurable F' := mΦ.indicator mG₁.compl
  have eF : ∀ z, Φ z = F z + F' z := fun z => (Set.indicator_self_add_compl_apply G₁ Φ z).symm
  obtain ⟨M, hM⟩ : ∃ M, M = A₃ * exp (θ / 4 * d / h) := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have bF : ∀ z, |F z| ≤ M := fun z => by
    by_cases hz : z ∈ G₁
    · have : F z = Φ z := Set.indicator_of_mem hz Φ
      rw [this, hM]
      refine (hA₃ z).trans ?_
      gcongr
      rw [hG₁] at hz
      calc θ / 4 * d * V z ≤ θ / 4 * d * (1 / h) := by gcongr; exact hz
        _ = _ := by ring
    · have : F z = 0 := Set.indicator_of_notMem hz Φ
      rw [this, abs_zero]; exact M0
  have iF : ∀ ρ : Measure (E × E), IsFiniteMeasure ρ → Integrable F ρ := fun ρ _ =>
    Integrable.of_bound mF.aestronglyMeasurable M (.of_forall bF)
  have bF' : ∀ z, |F' z| ≤ A₂ * exp (-(η / 2 / h)) * exp (η * V z) := fun z => by
    by_cases hz : z ∈ G₁
    · have : F' z = 0 := Set.indicator_of_notMem (by simpa using hz) Φ
      rw [this, abs_zero]; positivity
    · have : F' z = Φ z := Set.indicator_of_mem (by simpa using hz) Φ
      rw [this]
      refine (hA₂ z).trans ?_
      rw [mul_assoc, ← exp_add]
      gcongr
      have k : 1 / h < V z := by rw [hG₁] at hz; exact not_le.mp hz
      have := mul_le_mul_of_nonneg_left k.le (by positivity : 0 ≤ η / 2)
      have e : η / 2 * (1 / h) = η / 2 / h := by ring
      linarith
  have ie : ∀ z, Integrable (fun y => exp (η * V y)) (Q h z) := fun z =>
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun o => (exp_pos _).le)).mpr
      ((hA h h0 hh z).trans_lt ENNReal.ofReal_lt_top)⟩
  have iF' : ∀ z, Integrable F' (Q h z) := fun z =>
    ((ie z).const_mul (A₂ * exp (-(η / 2 / h)))).mono' mF'.aestronglyMeasurable (.of_forall bF')
  have aF' : ∀ z ∈ G, |act (Q h) F' z| ≤ A₂ * A * exp (-(η / 4 / h)) := fun z hz => by
    have IE : ∫ y, exp (η * V y) ∂Q h z ≤ A * exp (V z) := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun o => (exp_pos _).le) (ie z).1]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      have := hA h h0 hh z
      rwa [one_mul] at this
    calc _ ≤ ∫ y, |F' y| ∂Q h z := abs_integral_le_integral_abs
      _ ≤ ∫ y, A₂ * exp (-(η / 2 / h)) * exp (η * V y) ∂Q h z := integral_mono (iF' z).abs ((ie z).const_mul _) bF'
      _ ≤ A₂ * exp (-(η / 2 / h)) * (A * exp (V z)) := by rw [integral_const_mul]; gcongr
      _ = A₂ * A * exp (-(η / 2 / h) + V z) := by rw [exp_add]; ring
      _ ≤ _ := by
        gcongr
        rw [hG] at hz
        have hz' : V z ≤ d / h := hz
        have : d / h ≤ η / 4 / h := by gcongr
        have e : η / 2 / h = η / 4 / h + η / 4 / h := by ring
        linarith
  -- stationarity for the bounded part
  have st : Integrable (act (Q h) F) μ ∧ ∫ z, act (Q h) F z ∂μ = ∫ z, F z ∂μ := by
    have hb : Integrable F (Q h ∘ₘ μ) := by rw [hs]; exact iF μ inferInstance
    obtain ⟨i1, i2⟩ := comp_int hb
    rw [hs] at i2
    exact ⟨i1, i2.symm⟩
  have iD : Integrable (fun z => act (Q h) F z - F z) μ := st.1.sub (iF μ inferInstance)
  have zero : ∫ z, (act (Q h) F z - F z) ∂μ = 0 := by
    rw [integral_sub st.1 (iF μ inferInstance), st.2, sub_self]
  have split := integral_add_compl mG iD
  rw [zero] at split
  have bD : ∀ z, |act (Q h) F z - F z| ≤ 2 * M := fun z => by
    have a : |act (Q h) F z| ≤ M := by
      have := norm_integral_le_of_norm_le_const (μ := Q h z) (.of_forall bF : ∀ᵐ y ∂Q h z, ‖F y‖ ≤ M)
      rw [probReal_univ, mul_one] at this
      exact this
    have := abs_sub (act (Q h) F z) (F z)
    linarith [bF z]
  have far : |∫ z in Gᶜ, (act (Q h) F z - F z) ∂μ| ≤ 2 * M * μ.real Gᶜ :=
    norm_setIntegral_le_of_norm_le_const (μ := μ) (s := Gᶜ) (f := fun z => act (Q h) F z - F z) (measure_lt_top μ _)
      fun z _ => bD z
  have mass := far_mass mV V0 θ0.le B0 d1 h0 hm
  rw [← hG] at mass
  have near : |∫ z in G, act (Q h) F' z ∂μ| ≤ A₂ * A * exp (-(η / 4 / h)) := by
    have := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := G) (f := fun z => act (Q h) F' z) (measure_lt_top μ _) aF'
    refine this.trans (mul_le_of_le_one_right (by positivity) measureReal_le_one)
  have eq : ∀ z ∈ G, act (Q h) Φ z - Φ z = (act (Q h) F z - F z) + act (Q h) F' z := fun z hz => by
    have e1 : act (Q h) Φ z = act (Q h) F z + act (Q h) F' z := by
      simp only [act]
      rw [← integral_add (iF _ inferInstance) (iF' z)]
      exact integral_congr_ae (.of_forall eF)
    have z1 : z ∈ G₁ := by
      rw [hG₁]; rw [hG] at hz
      have hz' : V z ≤ d / h := hz
      exact hz'.trans (by gcongr)
    have e2 : F z = Φ z := Set.indicator_of_mem z1 Φ
    rw [e1, e2]; ring
  have iF'' : IntegrableOn (act (Q h) F') G μ :=
    Measure.integrableOn_of_bounded (measure_ne_top μ _) (act_meas (Q h) mF').aestronglyMeasurable
      (M := A₂ * A * exp (-(η / 4 / h))) ((ae_restrict_iff' mG).mpr (.of_forall aF'))
  rw [setIntegral_congr_fun mG eq, integral_add iD.integrableOn iF'']
  have s1 := exp_small (by positivity : 0 < η / 4) 4 h0
  have s2 := exp_small (by positivity : 0 < θ / 4 * d) 4 h0
  have ex : exp (θ / 4 * d / h) * exp (-(θ / 2 * d / h)) = exp (-(θ / 4 * d / h)) := by
    rw [← exp_add]; congr 1; ring
  have t1 : |∫ z in G, (act (Q h) F z - F z) ∂μ| ≤ 2 * A₃ * B * exp (-(θ / 4 * d / h)) := by
    have : ∫ z in G, (act (Q h) F z - F z) ∂μ = -∫ z in Gᶜ, (act (Q h) F z - F z) ∂μ := by linarith
    rw [this, abs_neg]
    calc _ ≤ 2 * M * μ.real Gᶜ := far
      _ ≤ 2 * M * (B * exp (-(θ / 2 * d / h))) := by gcongr
      _ = 2 * A₃ * B * (exp (θ / 4 * d / h) * exp (-(θ / 2 * d / h))) := by rw [hM]; ring
      _ = _ := by rw [ex]
  refine (abs_add_le _ _).trans ?_
  calc _ ≤ 2 * A₃ * B * exp (-(θ / 4 * d / h)) + A₂ * A * exp (-(η / 4 / h)) := add_le_add t1 near
    _ ≤ 2 * A₃ * B * ((4 : ℕ).factorial / (θ / 4 * d) ^ 4 * h ^ 4) + A₂ * A * ((4 : ℕ).factorial / (η / 4) ^ 4 * h ^ 4) := by
        gcongr
    _ = _ := by ring

/-! ### Moments of the stationary law -/

/-- Powers of `V` are integrable for small steps, with a bound that does not depend on the step, and the far part is small. -/
theorem moments (mV : Measurable V) (V0 : ∀ z, 0 ≤ V z) {θ B : ℝ} (θ0 : 0 < θ) (B0 : 0 ≤ B) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h * (k + 1) ≤ θ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ →
      ∫⁻ z, ENNReal.ofReal (wt θ h (V z)) ∂μ ≤ ENNReal.ofReal B →
      Integrable (fun z => (1 + V z) ^ (k + 1)) μ ∧ ∫ z, (1 + V z) ^ (k + 1) ∂μ ≤ C := by
  obtain ⟨q, hq⟩ : ∃ q, q = 1 + (k + 1) / θ := ⟨_, rfl⟩
  have q1 : 1 ≤ q := by rw [hq]; have : 0 ≤ (k + 1) / θ := by positivity
                        linarith
  refine ⟨q ^ (k + 1) * B, by positivity, fun h h0 hh μ hμ hm => ?_⟩
  have le : ∀ z, (1 + V z) ^ (k + 1) ≤ q ^ (k + 1) * wt θ h (V z) := fun z => by
    have a := pow_le_wt (m := k + 1) h0 (V0 z) k.succ_pos (by push_cast; exact hh)
    push_cast at a
    refine le_trans ?_ (mul_le_mul_of_nonneg_left a (by positivity))
    rw [← mul_pow]
    have v := V0 z
    gcongr
    have e : q * (1 + θ / (k + 1) * V z) = q + (q * (θ / (k + 1))) * V z := by ring
    have f : 1 ≤ q * (θ / (k + 1)) := by
      rw [hq]
      have : (1 + (k + 1) / θ) * (θ / (k + 1)) = θ / (k + 1) + 1 := by field_simp
      rw [this]
      have : 0 ≤ θ / (k + 1) := by positivity
      linarith
    rw [e]
    nlinarith
  have iw : Integrable (fun z => wt θ h (V z)) μ :=
    ⟨((wt_meas θ h).comp mV).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (.of_forall fun z => (wt_pos h0 (V0 z)).le)).mpr (hm.trans_lt ENNReal.ofReal_lt_top)⟩
  have Iw : ∫ z, wt θ h (V z) ∂μ ≤ B := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun z => (wt_pos h0 (V0 z)).le) iw.1]
    exact ENNReal.toReal_le_of_le_ofReal B0 hm
  have i : Integrable (fun z => (1 + V z) ^ (k + 1)) μ :=
    (iw.const_mul (q ^ (k + 1))).mono' (by fun_prop) (.of_forall fun z => by
      have := V0 z
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact le z)
  refine ⟨i, (integral_mono i (iw.const_mul _) le).trans ?_⟩
  rw [integral_const_mul]; gcongr

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem lin4 {μ : Measure (E × E)} {f₀ f₁ f₂ u : E × E → ℝ} (i0 : Integrable f₀ μ) (i1 : Integrable f₁ μ) (i2 : Integrable f₂ μ)
    (iu : Integrable u μ) (a b c : ℝ) : ∫ z, (f₀ z + a * f₁ z + b * f₂ z - c * u z) ∂μ =
      ∫ z, f₀ z ∂μ + a * ∫ z, f₁ z ∂μ + b * ∫ z, f₂ z ∂μ - c * ∫ z, u z ∂μ := by
  have k1 := integral_sub ((i0.add (i1.const_mul a)).add (i2.const_mul b)) (iu.const_mul c)
  have k2 := integral_add (i0.add (i1.const_mul a)) (i2.const_mul b)
  have k3 := integral_add i0 (i1.const_mul a)
  simp only [Pi.add_apply, integral_const_mul] at k1 k2 k3
  rw [k1, k2, k3]

set_option maxHeartbeats 1000000 in
/-- **The bias to second order**, for functions of polynomial growth. The Poisson equation is used in the class of slow
growth. -/
theorem bias (mV : Measurable V) (V0 : ∀ z, 0 ≤ V z) {G M T : (E × E → ℝ) → E × E → ℝ} (hh : h₀ ≤ 1)
    (ex : Expands V Γ h₀ Q G M T) {ρ : Measure (E × E)} [IsProbabilityMeasure ρ]
        (int : ∀ f : E × E → ℝ, SC V f → Integrable f ρ)
    (sol : ∀ g, Test V Γ g → ∃ φ, Test V Γ φ ∧ ∀ z, G φ z = g z - ∫ y, g y ∂ρ)
    (hM : ∀ φ, Test V Γ φ → ∫ z, M φ z ∂ρ = 0) {θ B : ℝ} (θ0 : 0 < θ) (B0 : 0 ≤ B)
    {g φ : E × E → ℝ} (hg : Test V Γ g) (hφ : Test V Γ φ) (hφg : ∀ z, G φ z = g z - ∫ y, g y ∂ρ)
    {k : ℕ} {Cg : ℝ} (poly : ∀ z, |g z| ≤ Cg * (1 + V z) ^ k) :
    ∃ h₂, 0 < h₂ ∧ ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → h ≤ h₀ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ →
      Q h ∘ₘ μ = μ → ∫⁻ z, ENNReal.ofReal (wt θ h (V z)) ∂μ ≤ ENNReal.ofReal B →
      Integrable g μ ∧ |∫ z, g z ∂μ - (∫ z, g z ∂ρ - h ^ 2 * ∫ z, T φ z ∂ρ)| ≤ C * h ^ 3 := by
  have addT : ∀ {f g : E × E → ℝ}, Test V Γ f → Test V Γ g → Test V Γ fun z => f z + g z :=
    fun hf hg => ⟨hf.1.add hg.1, fun c hc z => by simp only [hf.2 c hc z, hg.2 c hc z]⟩
  have smulT : ∀ {f : E × E → ℝ} (c : ℝ), Test V Γ f → Test V Γ fun z => c • f z :=
    fun c hf => ⟨hf.1.smul c, fun a ha z => by simp only [hf.2 a ha z]⟩
  have mT : ∀ {f : E × E → ℝ}, Test V Γ f → Measurable f := fun hf => hf.1.1.continuous.measurable
  -- the correctors
  obtain ⟨φ₁, t1, e1⟩ := sol _ (smulT (-1) (ex.test₂ φ hφ))
  have e1' : ∀ z, G φ₁ z = -M φ z := fun z => by
    rw [e1]; simp only [smul_eq_mul, integral_const_mul, hM φ hφ]; ring
  obtain ⟨φ₂, t2, e2⟩ := sol _ (addT (smulT (-1) (ex.test₃ φ hφ)) (smulT (-1) (ex.test₂ φ₁ t1)))
  obtain ⟨t, ht⟩ : ∃ t, t = ∫ z, T φ z ∂ρ := ⟨_, rfl⟩
  have e2' : ∀ z, G φ₂ z = -T φ z - M φ₁ z + t := fun z => by
    have k := integral_add ((int _ (ex.test₃ φ hφ).1).const_mul (-1)) ((int _ (ex.test₂ φ₁ t1).1).const_mul (-1))
    rw [e2]
    simp only [smul_eq_mul]
    rw [k, integral_const_mul, integral_const_mul, hM φ₁ t1, ← ht]; ring
  -- the remainder
  have scale : ∀ {f : ℝ → E × E → ℝ} (j : ℕ), Rem4 V h₀ f → Rem4 V h₀ fun h z => h ^ j * f h z :=
    fun {f} j hf => hf.mono fun h h0 h1 z => by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0.le (h1.trans hh))
  have rem := ((((ex.rem φ hφ).add (scale 1 (ex.rem φ₁ t1))).add (scale 2 (ex.rem φ₂ t2))).add
    (Rem4.of_slow ((ex.test₃ φ₁ t1).1.slow'.add (ex.test₂ φ₂ t2).1.slow') 4 le_rfl hh)).add
    (Rem4.of_slow (ex.test₃ φ₂ t2).1.slow' 5 (by norm_num) hh)
  obtain ⟨A, A0, hA⟩ := rem (θ / 2) (half_pos θ0)
  -- the main region
  obtain ⟨d, d0, d1, cu⟩ := cut (Q := Q) mV V0 ex.tame θ0 B0
  obtain ⟨C₀, C₀0, c₀⟩ := cu φ (mT hφ) hφ.1.slow'
  obtain ⟨C₁, C₁0, c₁⟩ := cu φ₁ (mT t1) t1.1.slow'
  obtain ⟨C₂, C₂0, c₂⟩ := cu φ₂ (mT t2) t2.1.slow'
  obtain ⟨C₃, C₃0, c₃⟩ := moments (E := E) mV V0 θ0 B0 (k + 2)
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ z, g z ∂ρ := ⟨_, rfl⟩
  have Cg0 : 0 ≤ Cg := by
    by_contra c
    have h1 := (abs_nonneg _).trans (poly 0)
    have h2 : 0 < (1 + V 0) ^ k := by have := V0 0; positivity
    have := mul_neg_of_neg_of_pos (not_le.mp c) h2
    linarith
  refine ⟨θ / (k + 3), by positivity, C₀ + C₁ + C₂ + A * B + (Cg + |a| + |t|) * (C₃ / d ^ 3), by positivity,
    fun h h0 hk hh1 μ hμ hs hm => ?_⟩
  have h1 := hh1.trans hh
  obtain ⟨i3, I3⟩ := c₃ h h0 (by
    have := (le_div_iff₀ (by positivity)).mp hk
    push_cast; linarith) μ hμ hm
  have ig : Integrable g μ := (i3.const_mul Cg).mono' (mT hg).aestronglyMeasurable (.of_forall fun z => by
    have v := V0 z
    refine (poly z).trans ?_
    gcongr
    · linarith
    · omega)
  refine ⟨ig, ?_⟩
  obtain ⟨S, hS⟩ : ∃ S : Set (E × E), S = {z | V z ≤ d / h} := ⟨_, rfl⟩
  have mS : MeasurableSet S := by rw [hS]; exact measurableSet_le mV measurable_const
  have iQ : ∀ {f : E × E → ℝ}, Test V Γ f → ∀ z, Integrable f (Q h z) := fun hf z =>
    slow_integrable ex.tame (mT hf) mV hf.1.slow' h0 hh1 z
  -- slow functions are bounded on the region
  have onS : ∀ {f : E × E → ℝ}, Measurable f → Slow V f → IntegrableOn f S μ := fun {f} mf sf => by
    obtain ⟨D, D0, hD⟩ := sf 1 one_pos
    refine Measure.integrableOn_of_bounded (measure_ne_top μ _) mf.aestronglyMeasurable (M := D * exp (d / h))
      ((ae_restrict_iff' mS).mpr (.of_forall fun z hz => (hD z).trans ?_))
    rw [one_mul]
    rw [hS] at hz
    gcongr; exact hz
  have actS : ∀ {f : E × E → ℝ}, Test V Γ f → IntegrableOn (fun z => act (Q h) f z - f z) S μ := fun {f} hf => by
    refine (Integrable.sub ?_ (onS (mT hf) hf.1.slow'))
    obtain ⟨η, A', η0, A'0, hA'⟩ := ex.tame 1 one_pos
    obtain ⟨D, D0, hD⟩ := hf.1.slow' η η0
    refine Measure.integrableOn_of_bounded (measure_ne_top μ _) (act_meas (Q h) (mT hf)).aestronglyMeasurable
      (M := D * (A' * exp (d / h))) ((ae_restrict_iff' mS).mpr (.of_forall fun z hz => ?_))
    have ie : Integrable (fun y => exp (η * V y)) (Q h z) :=
      ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun o => (exp_pos _).le)).mpr
        ((hA' h h0 hh1 z).trans_lt ENNReal.ofReal_lt_top)⟩
    have IE : ∫ y, exp (η * V y) ∂Q h z ≤ A' * exp (V z) := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun o => (exp_pos _).le) ie.1]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      have := hA' h h0 hh1 z
      rwa [one_mul] at this
    rw [hS] at hz
    have hz' : V z ≤ d / h := hz
    calc _ ≤ ∫ y, |f y| ∂Q h z := abs_integral_le_integral_abs
      _ ≤ ∫ y, D * exp (η * V y) ∂Q h z := integral_mono (iQ hf z).abs (ie.const_mul _) hD
      _ ≤ D * (A' * exp (V z)) := by rw [integral_const_mul]; gcongr
      _ ≤ _ := by gcongr
  -- the expansion on the region
  let u : E × E → ℝ := fun z => g z - a + h ^ 2 * t
  have iu : Integrable u μ := (ig.sub (integrable_const a)).add (integrable_const _)
  let R : E × E → ℝ := fun z => (act (Q h) φ z - φ z) + h * (act (Q h) φ₁ z - φ₁ z) + h ^ 2 * (act (Q h) φ₂ z - φ₂ z) - h * u z
  have hR : ∀ z, |R z| ≤ A * h ^ 4 * exp (θ / 2 * V z) := fun z => by
    refine le_trans (le_of_eq (congrArg _ ?_)) (hA h h0 hh1 z)
    simp only [R, u, hφg, e1', e2', ← ha]
    ring
  have iE : IntegrableOn (fun z => exp (θ / 2 * V z)) S μ :=
    Measure.integrableOn_of_bounded (measure_ne_top μ _) (by fun_prop) (M := exp (θ / 2 * (d / h)))
      ((ae_restrict_iff' mS).mpr (.of_forall fun z hz => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        rw [hS] at hz
        gcongr; exact hz))
  have iw : Integrable (fun z => wt θ h (V z)) μ :=
    ⟨((wt_meas θ h).comp mV).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (.of_forall fun z => (wt_pos h0 (V0 z)).le)).mpr (hm.trans_lt ENNReal.ofReal_lt_top)⟩
  have IE : ∫ z in S, exp (θ / 2 * V z) ∂μ ≤ B := by
    calc _ ≤ ∫ z in S, wt θ h (V z) ∂μ := by
          refine setIntegral_mono_on iE iw.integrableOn mS fun z hz => wt_near h0 θ0.le (V0 z) ?_
          rw [hS] at hz
          have hz' : V z ≤ d / h := hz
          exact hz'.trans (by gcongr)
      _ ≤ ∫ z, wt θ h (V z) ∂μ := setIntegral_le_integral iw (.of_forall fun z => (wt_pos h0 (V0 z)).le)
      _ ≤ B := by
          rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun z => (wt_pos h0 (V0 z)).le) iw.1]
          exact ENNReal.toReal_le_of_le_ofReal B0 hm
  have d0' := actS hφ
  have d1' := actS t1
  have d2' := actS t2
  have IR : ∫ z in S, R z ∂μ = ∫ z in S, (act (Q h) φ z - φ z) ∂μ + h * ∫ z in S, (act (Q h) φ₁ z - φ₁ z) ∂μ +
      h ^ 2 * ∫ z in S, (act (Q h) φ₂ z - φ₂ z) ∂μ - h * ∫ z in S, u z ∂μ :=
    lin4 d0' d1' d2' iu.integrableOn h (h ^ 2) h
  have bR : |∫ z in S, R z ∂μ| ≤ A * B * h ^ 4 := by
    have := norm_integral_le_of_norm_le (μ := μ.restrict S) (f := R) (iE.const_mul (A * h ^ 4)) (.of_forall hR)
    refine this.trans ?_
    calc _ ≤ A * h ^ 4 * B := by rw [integral_const_mul]; gcongr
      _ = _ := by ring
  have b0 := c₀ h h0 hh1 μ hμ hs hm
  have b1 := c₁ h h0 hh1 μ hμ hs hm
  have b2 := c₂ h h0 hh1 μ hμ hs hm
  rw [← hS] at b0 b1 b2
  have near : |∫ z in S, u z ∂μ| ≤ (C₀ + C₁ + C₂ + A * B) * h ^ 3 := by
    obtain ⟨X, hX⟩ : ∃ X, X = ∫ z in S, u z ∂μ := ⟨_, rfl⟩
    obtain ⟨Y0, hY0⟩ : ∃ Y, Y = ∫ z in S, (act (Q h) φ z - φ z) ∂μ := ⟨_, rfl⟩
    obtain ⟨Y1, hY1⟩ : ∃ Y, Y = ∫ z in S, (act (Q h) φ₁ z - φ₁ z) ∂μ := ⟨_, rfl⟩
    obtain ⟨Y2, hY2⟩ : ∃ Y, Y = ∫ z in S, (act (Q h) φ₂ z - φ₂ z) ∂μ := ⟨_, rfl⟩
    rw [IR, ← hX, ← hY0, ← hY1, ← hY2] at bR
    rw [← hY0] at b0
    rw [← hY1] at b1
    rw [← hY2] at b2
    rw [← hX]
    have h4 : 0 ≤ h ^ 4 := by positivity
    have w1 : |h * Y1| ≤ C₁ * h ^ 4 := by
      rw [abs_mul, abs_of_pos h0]; exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans b1
    have w2 : |h ^ 2 * Y2| ≤ C₂ * h ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0.le h1)).trans b2
    have w : |h * X| ≤ (C₀ + C₁ + C₂ + A * B) * h ^ 4 := by
      have e : h * X = (Y0 + h * Y1 + h ^ 2 * Y2) - (Y0 + h * Y1 + h ^ 2 * Y2 - h * X) := by ring
      rw [e]
      have a1 := abs_sub (Y0 + h * Y1 + h ^ 2 * Y2) (Y0 + h * Y1 + h ^ 2 * Y2 - h * X)
      have a2 := abs_add_le (Y0 + h * Y1) (h ^ 2 * Y2)
      have a3 := abs_add_le Y0 (h * Y1)
      linarith
    rw [abs_mul, abs_of_pos h0] at w
    have : h * |X| ≤ h * ((C₀ + C₁ + C₂ + A * B) * h ^ 3) := w.trans (le_of_eq (by ring))
    exact le_of_mul_le_mul_left this h0
  -- the far part
  have far : |∫ z in Sᶜ, u z ∂μ| ≤ (Cg + |a| + |t|) * (C₃ / d ^ 3) * h ^ 3 := by
    have pt : ∀ z ∈ Sᶜ, ‖u z‖ ≤ (Cg + |a| + |t|) * (h / d) ^ 3 * (1 + V z) ^ (k + 2 + 1) := fun z hz => by
      have v := V0 z
      have w1 : 1 ≤ 1 + V z := by linarith
      have big : 1 ≤ (h / d) * (1 + V z) := by
        rw [hS] at hz
        have hz' : d / h < V z := not_le.mp hz
        rw [div_lt_iff₀ h0] at hz'
        rw [div_mul_eq_mul_div, le_div_iff₀ d0]; nlinarith
      have wk : 1 ≤ (1 + V z) ^ k := one_le_pow₀ w1
      calc ‖u z‖ ≤ |g z| + |a| + |t| := by
            simp only [u, Real.norm_eq_abs]
            have a1 := abs_add_le (g z - a) (h ^ 2 * t)
            have a2 := abs_sub (g z) a
            have a3 : |h ^ 2 * t| ≤ |t| := by
              rw [abs_mul, abs_of_nonneg (by positivity)]
              exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0.le h1)
            linarith
        _ ≤ Cg * (1 + V z) ^ k + |a| * (1 + V z) ^ k + |t| * (1 + V z) ^ k := by
            gcongr
            · exact poly z
            · exact le_mul_of_one_le_right (abs_nonneg _) wk
            · exact le_mul_of_one_le_right (abs_nonneg _) wk
        _ = (Cg + |a| + |t|) * (1 + V z) ^ k * 1 := by ring
        _ ≤ (Cg + |a| + |t|) * (1 + V z) ^ k * ((h / d) * (1 + V z)) ^ 3 := by gcongr; exact one_le_pow₀ big
        _ = _ := by ring
    have := norm_integral_le_of_norm_le (μ := μ.restrict Sᶜ) (f := u)
        (i3.integrableOn.const_mul ((Cg + |a| + |t|) * (h / d) ^ 3))
      ((ae_restrict_iff' mS.compl).mpr (.of_forall pt))
    refine this.trans ?_
    calc _ ≤ (Cg + |a| + |t|) * (h / d) ^ 3 * C₃ := by
          rw [integral_const_mul]
          gcongr
          exact (setIntegral_le_integral i3 (.of_forall fun z => by have := V0 z; positivity)).trans I3
      _ = _ := by rw [div_pow]; ring
  have tot : ∫ z, g z ∂μ - (a - h ^ 2 * t) = ∫ z in S, u z ∂μ + ∫ z in Sᶜ, u z ∂μ := by
    rw [integral_add_compl mS iu]
    have k1 := integral_add (ig.sub (integrable_const a)) (integrable_const (μ := μ) (h ^ 2 * t))
    have k2 := integral_sub ig (integrable_const (μ := μ) a)
    simp only [Pi.sub_apply, integral_const, probReal_univ, one_smul] at k1 k2
    simp only [u]
    rw [k1, k2]; ring
  rw [← ha, ← ht, tot]
  refine (abs_add_le _ _).trans ?_
  linarith

end RTS.GrowBias
