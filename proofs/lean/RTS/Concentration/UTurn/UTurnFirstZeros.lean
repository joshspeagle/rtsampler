import RTS.Concentration.UTurn.UTurnCriterion

/-!
# First zeros and maxima, and the identities for HMC (paper: `prop:uturn-shift`)

For every `ε > 0` there is a dimension from which on, for the flow on `N(0, I_D)` from `ρ₀`,
`E[u_t·u_0]` has its first positive zero within `ε` of the quarter turn, `E[(x_t - x_0)·u_t]` has its first
positive zero within `ε` of the half turn, and the latter is largest over `[0, π]` only within `ε` of the
quarter turn, where it is within `ε` of `√D`. For HMC with unit mass the two means are `D cos ϑ` and
`D sin ϑ` in every dimension.
-/

open MeasureTheory Measure Real Set Metric ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.LargeTurn

open Sampler FlowMap FlowVarW GaussianStart LargeFlow LargeUturn

/-! ### Two facts about functions of one variable -/

/-- A continuous function that is positive on `(0, a]` and nonpositive at `b` has a first zero in `(a, b]`. -/
theorem first_zero {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h1 : ∀ x ∈ Ioc 0 a, 0 < f x) (h2 : f b ≤ 0) :
    ∃ c ∈ Ioc a b, f c = 0 ∧ ∀ x ∈ Ioo 0 c, 0 < f x := by
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {x | x ∈ Icc a b ∧ f x ≤ 0} := ⟨_, rfl⟩
  have cS : IsClosed S := by
    rw [hS]; exact isClosed_Icc.inter (isClosed_le hf continuous_const)
  have nS : S.Nonempty := ⟨b, by rw [hS]; exact ⟨⟨hab.le, le_rfl⟩, h2⟩⟩
  have bS : BddBelow S := ⟨a, fun x hx => by rw [hS] at hx; exact hx.1.1⟩
  have mem := cS.csInf_mem nS bS
  obtain ⟨c, hc⟩ : ∃ c, c = sInf S := ⟨_, rfl⟩
  rw [← hc, hS] at mem
  obtain ⟨⟨c1, c2⟩, c3⟩ := mem
  have fa := h1 a ⟨ha, le_rfl⟩
  have ac : a < c := lt_of_le_of_ne c1 fun e => by rw [← e] at c3; linarith
  have pos : ∀ x ∈ Ioo 0 c, 0 < f x := fun x hx => by
    rcases le_or_gt x a with h | h
    · exact h1 x ⟨hx.1, h⟩
    · by_contra hn
      have : c ≤ x := by
        rw [hc]; refine csInf_le bS ?_
        rw [hS]; exact ⟨⟨h.le, hx.2.le.trans c2⟩, not_lt.mp hn⟩
      linarith [hx.2]
  refine ⟨c, ⟨ac, c2⟩, le_antisymm c3 ?_, pos⟩
  have : Tendsto f (𝓝[<] c) (𝓝 (f c)) := hf.continuousAt.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto this ?_
  filter_upwards [Ioo_mem_nhdsLT (ha.trans ac)] with x hx using (pos x hx).le

/-- `sin x ≥ (sin b / b) x` on `[0, b]` for `b ≤ π`. -/
theorem chord {b : ℝ} (b0 : 0 < b) (hb : b ≤ π) {x : ℝ} (hx : x ∈ Icc 0 b) : sin b / b * x ≤ sin x := by
  have h := strictConcaveOn_sin_Icc.concaveOn.2 (left_mem_Icc.mpr pi_pos.le) ⟨b0.le, hb⟩
    (sub_nonneg.mpr ((div_le_one b0).mpr hx.2)) (div_nonneg hx.1 b0.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero] at h
  rw [div_mul_cancel₀ _ b0.ne'] at h
  calc sin b / b * x = x / b * sin b := by ring
    _ ≤ sin x := h

/-! ### The two means of the flow -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem continuous_parts (z : Phase E) :
    Continuous (fun ϑ : ℝ => (flow (G E) (√(dm E) * ϑ) z).1) ∧
      Continuous (fun ϑ : ℝ => ((flow (G E) (√(dm E) * ϑ) z).2 : E)) := by
  have c := (isRay_flow lip_G z).continuous.comp (continuous_const.mul continuous_id : Continuous
    fun ϑ : ℝ => √(dm E) * ϑ)
  exact ⟨c.fst, continuous_subtype_val.comp c.snd⟩

theorem continuous_meanVel [Nontrivial E] : Continuous (meanVel E) := by
  refine continuous_of_dominated (bound := fun _ => 1) (fun ϑ => ?_) (fun ϑ => .of_forall fun z => ?_)
    (integrable_const _) (.of_forall fun z => (continuous_parts z).2.inner continuous_const)
  · exact ((measurable_parts (E := E) (√(dm E) * ϑ)).2.inner measurable_snd.subtype_val).aestronglyMeasurable
  · have := abs_real_inner_le_norm ((flow (G E) (√(dm E) * ϑ) z).2 : E) (z.2 : E)
    rwa [norm_dir, norm_dir, mul_one] at this

theorem continuous_meanDisp [Nontrivial E] : Continuous (meanDisp E) := by
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun ϑ₀ => ?_)
  refine continuousAt_of_dominated (bound := fun _ => √(dm E) * (|ϑ₀| + 1)) (.of_forall fun ϑ => ?_) ?_
    (integrable_const _) (.of_forall fun z => ?_)
  · obtain ⟨m1, m2⟩ := measurable_parts (E := E) (√(dm E) * ϑ)
    exact ((m1.sub measurable_fst).inner m2).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds ϑ₀ one_pos] with ϑ hϑ
    refine .of_forall fun z => ?_
    have a := abs_real_inner_le_norm ((flow (G E) (√(dm E) * ϑ) z).1 - z.1)
      ((flow (G E) (√(dm E) * ϑ) z).2 : E)
    have b := disp_flow lip_G (√(dm E) * ϑ) z
    rw [norm_dir, mul_one] at a
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)] at b
    refine (a.trans b).trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
    rw [mem_ball, dist_eq] at hϑ
    have := abs_sub_abs_le_abs_sub ϑ ϑ₀
    linarith
  · obtain ⟨c1, c2⟩ := continuous_parts z
    exact ((c1.sub continuous_const).inner c2).continuousAt

/-- For any `δ > 0` the means are within `δ` and `ϑ δ` of `cos ϑ` and `sin ϑ` on `[0, Θ]` in high dimension. -/
theorem uniform {Θ δ : ℝ} (hΘ : 0 ≤ Θ) (hδ : 0 < δ) : ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E], D₀ ≤ Module.finrank ℝ E → ∀ ϑ ∈ Icc 0 Θ,
      |meanVel E ϑ - cos ϑ| < δ ∧ |meanDisp E ϑ - sin ϑ| ≤ ϑ * δ := by
  have K0 := LargeUturn.KK_pos hΘ
  obtain ⟨n, hn⟩ := exists_nat_gt ((3 * LargeUturn.KK Θ / δ) ^ 2)
  refine ⟨max 2 n, le_max_left _ _, fun E _ _ _ _ _ hD ϑ hϑ => ?_⟩
  have h2 : 2 ≤ Module.finrank ℝ E := (le_max_left _ _).trans hD
  have hn' : (n : ℝ) ≤ dm E := by rw [dm]; exact_mod_cast (le_max_right _ _).trans hD
  have s : 3 * LargeUturn.KK Θ / √(dm E) < δ := by
    have a : 3 * LargeUturn.KK Θ / δ < √(dm E) := lt_sqrt_of_sq_lt (hn.trans_le hn')
    have b : 0 < √(dm E) := lt_of_le_of_lt (by positivity) a
    rw [div_lt_iff₀ hδ] at a
    rw [div_lt_iff₀ b]; linarith
  exact ⟨(vel_rate h2 hΘ hϑ).trans_lt s,
    (disp_rate h2 hΘ hϑ).trans (mul_le_mul_of_nonneg_left s.le hϑ.1)⟩

/-- `prop:uturn-shift`, first zero of `E[u_t·u_0]`. -/
theorem velocity_zero {ε : ℝ} (hε : 0 < ε) : ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E], D₀ ≤ Module.finrank ℝ E →
      ∃ c, |c - π / 2| ≤ ε ∧ 0 < c ∧ meanVel E c = 0 ∧ ∀ ϑ ∈ Ioo 0 c, 0 < meanVel E ϑ := by
  obtain ⟨e, he⟩ : ∃ e, e = min ε (π / 4) := ⟨_, rfl⟩
  have p0 := pi_pos
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : e ≤ ε := he ▸ min_le_left _ _
  have e2 : e ≤ π / 4 := he ▸ min_le_right _ _
  have s0 : 0 < sin e := sin_pos_of_pos_of_lt_pi e0 (by linarith)
  obtain ⟨D₀, h2, H⟩ := uniform (Θ := π) pi_pos.le s0
  refine ⟨D₀, h2, fun E _ _ _ _ _ hD => ?_⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h := H E hD
  obtain ⟨c, hc, z, p⟩ := first_zero (continuous_meanVel (E := E)) (a := π / 2 - e) (b := π / 2 + e)
    (by linarith) (by linarith) (fun x hx => by
      have a := (h x ⟨hx.1.le, by linarith [hx.2]⟩).1
      have b : sin e ≤ cos x := by
        rw [← cos_pi_div_two_sub e]
        exact cos_le_cos_of_nonneg_of_le_pi hx.1.le (by linarith) hx.2
      linarith [(abs_lt.mp a).1]) (by
      have a := (h (π / 2 + e) ⟨by linarith, by linarith⟩).1
      have b : cos (π / 2 + e) = -sin e := by rw [add_comm, cos_add_pi_div_two]
      rw [b] at a
      linarith [(abs_lt.mp a).2])
  exact ⟨c, by rw [abs_le]; constructor <;> linarith [hc.1, hc.2], by linarith [hc.1], z, p⟩

/-- `prop:uturn-shift`, first zero of `E[(x_t - x_0)·u_t]`. -/
theorem displacement_zero {ε : ℝ} (hε : 0 < ε) : ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E], D₀ ≤ Module.finrank ℝ E →
      ∃ c, |c - π| ≤ ε ∧ 0 < c ∧ meanDisp E c = 0 ∧ ∀ ϑ ∈ Ioo 0 c, 0 < meanDisp E ϑ := by
  obtain ⟨e, he⟩ : ∃ e, e = min ε (π / 4) := ⟨_, rfl⟩
  have p0 := pi_pos
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : e ≤ ε := he ▸ min_le_left _ _
  have e2 : e ≤ π / 4 := he ▸ min_le_right _ _
  have s0 : 0 < sin e := sin_pos_of_pos_of_lt_pi e0 (by linarith)
  obtain ⟨D₀, h2, H⟩ := uniform (Θ := 2 * π) (δ := sin e / (2 * π)) (by linarith) (by positivity)
  refine ⟨D₀, h2, fun E _ _ _ _ _ hD => ?_⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h := H E hD
  obtain ⟨c, hc, z, p⟩ := first_zero (continuous_meanDisp (E := E)) (a := π - e) (b := π + e)
    (by linarith) (by linarith) (fun x hx => by
      have a := (h x ⟨hx.1.le, by linarith [hx.2]⟩).2
      have b := chord (b := π - e) (by linarith) (by linarith) ⟨hx.1.le, hx.2⟩
      rw [sin_pi_sub] at b
      have d : sin e / (2 * π) * x < sin e / (π - e) * x := by
        refine mul_lt_mul_of_pos_right ?_ hx.1
        exact div_lt_div_of_pos_left s0 (by linarith) (by linarith)
      linarith [(abs_le.mp a).1]) (by
      have a := (h (π + e) ⟨by linarith, by linarith⟩).2
      have b : sin (π + e) = -sin e := by rw [add_comm, sin_add_pi]
      rw [b] at a
      have d : (π + e) * (sin e / (2 * π)) ≤ sin e := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      linarith [(abs_le.mp a).2])
  exact ⟨c, by rw [abs_le]; constructor <;> linarith [hc.1, hc.2], by linarith [hc.1], z, p⟩

/-- `prop:uturn-shift`, maximum of `D^{-1/2} E[(x_t - x_0)·u_t]` over the first half turn. -/
theorem displacement_max {ε : ℝ} (hε : 0 < ε) : ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E], D₀ ≤ Module.finrank ℝ E →
      |meanDisp E (π / 2) - 1| ≤ ε ∧
        ∀ ϑ ∈ Icc 0 π, ε ≤ |ϑ - π / 2| → meanDisp E ϑ < meanDisp E (π / 2) := by
  obtain ⟨e, he⟩ : ∃ e, e = min ε (π / 2) := ⟨_, rfl⟩
  have p0 := pi_pos
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : e ≤ ε := he ▸ min_le_left _ _
  have e2 : e ≤ π / 2 := he ▸ min_le_right _ _
  have c1 : cos e < 1 := by
    rw [← cos_zero]; exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) e0
  obtain ⟨m, hm⟩ : ∃ m, m = min ε ((1 - cos e) / 4) := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; exact lt_min hε (by linarith)
  have m1 : m ≤ ε := hm ▸ min_le_left _ _
  have m2 : m ≤ (1 - cos e) / 4 := hm ▸ min_le_right _ _
  obtain ⟨D₀, h2, H⟩ := uniform (Θ := π) (δ := m / π) pi_pos.le (by positivity)
  refine ⟨D₀, h2, fun E _ _ _ _ _ hD => ?_⟩
  have h : ∀ ϑ ∈ Icc 0 π, |meanDisp E ϑ - sin ϑ| ≤ m := fun ϑ hϑ => by
    refine (H E hD ϑ hϑ).2.trans ?_
    rw [mul_div_assoc', div_le_iff₀ p0, mul_comm]
    exact mul_le_mul_of_nonneg_left hϑ.2 m0.le
  have hq := h (π / 2) ⟨by linarith, by linarith⟩
  rw [sin_pi_div_two] at hq
  refine ⟨hq.trans m1, fun ϑ hϑ far => ?_⟩
  have a := h ϑ hϑ
  have b : sin ϑ ≤ cos e := by
    rw [← cos_pi_div_two_sub, ← cos_abs]
    refine cos_le_cos_of_nonneg_of_le_pi e0.le ?_ ?_
    · rw [abs_le]; constructor <;> linarith [hϑ.1, hϑ.2]
    · rw [abs_sub_comm]; exact e1.trans far
  linarith [(abs_le.mp a).2, (abs_le.mp hq).1]

/-! ### HMC with unit mass -/

/-- `x' = p`, `p' = -x` has the rotation as its only solution. -/
theorem hmc_flow {X P : ℝ → E} (hX : ∀ t, HasDerivAt X (P t) t) (hP : ∀ t, HasDerivAt P (-X t) t) (t : ℝ) :
    X t = cos t • X 0 + sin t • P 0 ∧ P t = cos t • P 0 - sin t • X 0 := by
  have h1 : ∀ s, HasDerivAt (fun s => cos s • X s - sin s • P s) 0 s := fun s =>
    (((hasDerivAt_cos s).fun_smul (hX s)).fun_sub ((hasDerivAt_sin s).fun_smul (hP s))).congr_deriv
      (by module)
  have h2 : ∀ s, HasDerivAt (fun s => sin s • X s + cos s • P s) 0 s := fun s =>
    (((hasDerivAt_sin s).fun_smul (hX s)).fun_add ((hasDerivAt_cos s).fun_smul (hP s))).congr_deriv
      (by module)
  have c1 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) t 0
  have c2 := is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt) (fun s => (h2 s).deriv) t 0
  simp only [cos_zero, sin_zero, one_smul, zero_smul, sub_zero, zero_add] at c1 c2
  have hsq : cos t ^ 2 + sin t ^ 2 = 1 := by rw [add_comm]; exact sin_sq_add_cos_sq t
  constructor
  · calc X t = (cos t ^ 2 + sin t ^ 2) • X t := by rw [hsq, one_smul]
      _ = cos t • (cos t • X t - sin t • P t) + sin t • (sin t • X t + cos t • P t) := by module
      _ = _ := by rw [c1, c2]
  · calc P t = (cos t ^ 2 + sin t ^ 2) • P t := by rw [hsq, one_smul]
      _ = cos t • (sin t • X t + cos t • P t) - sin t • (cos t • X t - sin t • P t) := by module
      _ = _ := by rw [c1, c2]

/-- `prop:uturn-shift`, HMC: with independent `x₀, p₀ ∼ N(0, I_D)` and `D ≥ 1`, `E[p_ϑ·p_0]/D = cos ϑ` and
`E[(x_ϑ - x_0)·p_ϑ]/D = sin ϑ`, for the solution of `x' = p`, `p' = -x`. -/
theorem hmc [Nontrivial E] (X P : ℝ → E × E → E) (hX : ∀ z t, HasDerivAt (fun t => X t z) (P t z) t)
    (hP : ∀ z t, HasDerivAt (fun t => P t z) (-X t z) t) (h0 : ∀ z, X 0 z = z.1 ∧ P 0 z = z.2) (ϑ : ℝ) :
    1 / dm E * ∫ z, ⟪P ϑ z, z.2⟫ ∂((stdGaussian E).prod (stdGaussian E)) = cos ϑ ∧
      1 / dm E * ∫ z, ⟪X ϑ z - z.1, P ϑ z⟫ ∂((stdGaussian E).prod (stdGaussian E)) = sin ϑ := by
  have n0 : 0 < dm E := by unfold dm; exact_mod_cast Module.finrank_pos
  have m2 : ∫ x : E, ‖x‖ ^ 2 ∂stdGaussian E = dm E := SphereMoments.norm_moments.1
  have i2 := ChiMoments.integrable_norm (E := E) 2
  have i1 := ChiMoments.integrable_norm (E := E) 1
  simp only [pow_one] at i1
  have ia : Integrable (fun z : E × E => ‖z.1‖ ^ 2) ((stdGaussian E).prod (stdGaussian E)) := i2.comp_fst _
  have ib : Integrable (fun z : E × E => ‖z.2‖ ^ 2) ((stdGaussian E).prod (stdGaussian E)) := i2.comp_snd _
  have ic : Integrable (fun z : E × E => ⟪z.1, z.2⟫) ((stdGaussian E).prod (stdGaussian E)) :=
    (i1.mul_prod i1).mono' (by fun_prop) (.of_forall fun z => abs_real_inner_le_norm _ _)
  have ea : ∫ z : E × E, ‖z.1‖ ^ 2 ∂((stdGaussian E).prod (stdGaussian E)) = dm E := by
    rw [integral_fun_fst (f := fun x : E => ‖x‖ ^ 2)]; simp [m2]
  have eb : ∫ z : E × E, ‖z.2‖ ^ 2 ∂((stdGaussian E).prod (stdGaussian E)) = dm E := by
    rw [integral_fun_snd (f := fun x : E => ‖x‖ ^ 2)]; simp [m2]
  have ec : ∫ z : E × E, ⟪z.1, z.2⟫ ∂((stdGaussian E).prod (stdGaussian E)) = 0 := by
    rw [integral_prod _ ic]
    have : ∀ x : E, ∫ y : E, ⟪x, y⟫ ∂stdGaussian E = 0 := fun x => integral_strongDual_stdGaussian (innerSL ℝ x)
    simp [this]
  have sol : ∀ z, X ϑ z = cos ϑ • z.1 + sin ϑ • z.2 ∧ P ϑ z = cos ϑ • z.2 - sin ϑ • z.1 := fun z => by
    have := hmc_flow (hX z) (hP z) ϑ
    rwa [(h0 z).1, (h0 z).2] at this
  constructor
  · have e : ∀ z : E × E, ⟪P ϑ z, z.2⟫ = cos ϑ * ‖z.2‖ ^ 2 - sin ϑ * ⟪z.1, z.2⟫ := fun z => by
      rw [(sol z).2, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [e]
    rw [integral_sub (ib.const_mul _) (ic.const_mul _), integral_const_mul, integral_const_mul, eb, ec]
    field_simp; ring
  · have e : ∀ z : E × E, ⟪X ϑ z - z.1, P ϑ z⟫ = (sin ϑ * cos ϑ * ‖z.2‖ ^ 2 -
        (cos ϑ - 1) * sin ϑ * ‖z.1‖ ^ 2) + ((cos ϑ - 1) * cos ϑ - sin ϑ * sin ϑ) * ⟪z.1, z.2⟫ := fun z => by
      rw [(sol z).1, (sol z).2]
      simp only [inner_sub_left, inner_sub_right, inner_add_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm z.1 z.2]
      ring
    simp only [e]
    have s1 := integral_add ((ib.const_mul (sin ϑ * cos ϑ)).sub (ia.const_mul ((cos ϑ - 1) * sin ϑ)))
      (ic.const_mul ((cos ϑ - 1) * cos ϑ - sin ϑ * sin ϑ))
    simp only [Pi.sub_apply] at s1
    rw [s1, integral_sub (ib.const_mul _) (ia.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, ea, eb, ec]
    field_simp; ring

end RTS.LargeTurn
