import RTS.Optimality.BoundAttained.NearTargetsDefs

/-!
# One step with random kicks: exponential moments of the energy (paper: `thm:optimal`)

The step from `z = (x, v)` with the kicks `r₁`, `r₂` is a curve in `e`: `next e z r₁ r₂ = z + e a + e² b` with `a = (0, r₂ / e)` and `b = (v + r₁ / 2, 0)`
(`next_eq`). By the bounds `cap₁`, `cap₂` of `LamDefs.KickM` the whole curve stays within `(1 + 2 R) (√(1 + |z|²) + q)` of `z` (`seg_le`, `cap_le`). The energy
grows at most quadratically, so along the curve it is at most `C (1 + V z + q²)` (`grow`). Therefore the energy after one step has exponential moments that are
bounded by those before the step, uniformly in the target and in the step size (`tame`). The modules `LamStepForm`, `LamStepMean` and `LamStep` use
the same bounds for the remainder of the Taylor formula.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.LamTame

open LamDefs
open ChainStep (mid)

section curve

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The step as a curve in `e`.** The velocity changes by the order `e`, and the position by the order `e ^ 2`. -/
theorem next_eq {e : ℝ} (e0 : e ≠ 0) (z : E × E) (x₁ x₂ : E) :
    next e z x₁ x₂ = z + (e • ((0 : E), e⁻¹ • x₂) + e ^ 2 • (z.2 + (1 / 2 : ℝ) • x₁, (0 : E))) := by
  refine Prod.ext ?_ ?_
  · simp only [next, mid, Prod.fst_add, Prod.smul_fst, smul_zero, zero_add]; module
  · simp only [next, Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, smul_smul, mul_inv_cancel₀ e0, one_smul]

/-- The curve stays close to its start. -/
theorem seg_le {e u : ℝ} (e0 : 0 < e) (e1 : e ≤ 1) (hu : u ∈ Set.Icc 0 e) (z : E × E) (x₁ x₂ : E) :
    ‖u • ((0 : E), e⁻¹ • x₂) + u ^ 2 • (z.2 + (1 / 2 : ℝ) • x₁, (0 : E))‖ ≤ ‖z.2‖ + ‖x₁‖ + ‖x₂‖ := by
  have u0 := hu.1
  have u1 := hu.2.trans e1
  have p : u * e⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one e0).mpr hu.2
  have a : ‖u • ((0 : E), e⁻¹ • x₂)‖ ≤ ‖x₂‖ := by
    rw [Prod.smul_mk, smul_zero, smul_smul, StepSplitting.norm_up, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) p
  have b : ‖u ^ 2 • (z.2 + (1 / 2 : ℝ) • x₁, (0 : E))‖ ≤ ‖z.2‖ + ‖x₁‖ := by
    have c : ‖((z.2 + (1 / 2 : ℝ) • x₁, (0 : E)) : E × E)‖ ≤ ‖z.2‖ + ‖x₁‖ := by
      rw [show ‖((z.2 + (1 / 2 : ℝ) • x₁, (0 : E)) : E × E)‖ = ‖z.2 + (1 / 2 : ℝ) • x₁‖ by simp [Prod.norm_def]]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul]; norm_num; linarith [norm_nonneg x₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ u0 u1)).trans c
  linarith [norm_add_le (u • ((0 : E), e⁻¹ • x₂)) (u ^ 2 • (z.2 + (1 / 2 : ℝ) • x₁, (0 : E)))]

/-- Powers are dominated by an exponential function. -/
theorem pow_exp {a : ℝ} (a0 : 0 < a) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ x, 0 ≤ x → (1 + x) ^ k ≤ C * exp (a * x) := by
  refine ⟨k.factorial / a ^ k * exp a, by positivity, fun x x0 => ?_⟩
  have h := Real.pow_div_factorial_le_exp (a * (1 + x)) (by positivity) k
  have e : exp (a * (1 + x)) = exp a * exp (a * x) := by rw [← exp_add]; congr 1; ring
  rw [div_le_iff₀ (by positivity), mul_pow, e] at h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

end curve

section energy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {V : E × E → ℝ} {s p : E → E} {G : E → E →L[ℝ] E} {c₀ C₀ : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem C0_nonneg (H : En V s p G c₀ C₀) : 0 ≤ C₀ := by
  have a := H.low 0
  have b := H.V0 0
  exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans a) (by linarith)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `1 + |z|²` in terms of the energy. -/
theorem N_le (H : En V s p G c₀ C₀) (z : E × E) : 1 + ‖z‖ ^ 2 ≤ (1 + C₀) * (1 + V z) := by
  linarith [H.low z, H.V0 z]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The energy at a point near `z`. -/
theorem grow (H : En V s p G c₀ C₀) {D : ℝ} (D0 : 0 ≤ D) (z d : E × E) {q : ℝ} (q0 : 0 ≤ q) (hd : ‖d‖ ≤ D * (√(1 + ‖z‖ ^ 2) + q)) :
    V (z + d) ≤ C₀ * (1 + 2 * (1 + D) ^ 2 * (1 + C₀)) * (1 + V z + q ^ 2) := by
  have C0 := C0_nonneg H
  have v := H.V0 z
  obtain ⟨N, hN⟩ : ∃ N, N = √(1 + ‖z‖ ^ 2) := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; positivity
  have N2 : N ^ 2 = 1 + ‖z‖ ^ 2 := by rw [hN]; exact sq_sqrt (by positivity)
  have zN : ‖z‖ ≤ N := by rw [hN]; exact le_sqrt_of_sq_le (by linarith)
  rw [← hN] at hd
  have n : ‖z + d‖ ≤ (1 + D) * (N + q) := (norm_add_le _ _).trans (by linarith)
  have a : ‖z + d‖ ^ 2 ≤ 2 * (1 + D) ^ 2 * (N ^ 2 + q ^ 2) := by
    calc _ ≤ ((1 + D) * (N + q)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) n 2
      _ = (1 + D) ^ 2 * (N + q) ^ 2 := by ring
      _ ≤ (1 + D) ^ 2 * (2 * (N ^ 2 + q ^ 2)) := by gcongr; nlinarith [sq_nonneg (N - q)]
      _ = _ := by ring
  have b : N ^ 2 + q ^ 2 ≤ (1 + C₀) * (1 + V z + q ^ 2) := by
    rw [N2]; nlinarith [N_le H z, mul_nonneg C0 (sq_nonneg q)]
  calc V (z + d) ≤ C₀ * (1 + ‖z + d‖ ^ 2) := H.top _
    _ ≤ C₀ * (1 + 2 * (1 + D) ^ 2 * ((1 + C₀) * (1 + V z + q ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (a.trans ?_)) C0
        gcongr
    _ ≤ C₀ * ((1 + V z + q ^ 2) + 2 * (1 + D) ^ 2 * ((1 + C₀) * (1 + V z + q ^ 2))) := by
        gcongr; nlinarith [sq_nonneg q]
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Growth of the exponential of the energy**: it costs a factor `exp (a q²)` to move by `D (√(1 + |z|²) + q)`. -/
theorem grow_exp (H : En V s p G c₀ C₀) {D θ a : ℝ} (D0 : 0 ≤ D) (θ0 : 0 < θ) (a0 : 0 < a) :
    ∃ η, 0 < η ∧ ∀ (z d : E × E) (q : ℝ), 0 ≤ q → ‖d‖ ≤ D * (√(1 + ‖z‖ ^ 2) + q) →
      exp (η * V (z + d)) ≤ exp θ * exp (θ * V z) * exp (a * q ^ 2) := by
  have C0 := C0_nonneg H
  obtain ⟨c, hc⟩ : ∃ c, c = C₀ * (1 + 2 * (1 + D) ^ 2 * (1 + C₀)) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨m, hm⟩ : ∃ m, m = min θ a := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; exact lt_min θ0 a0
  have h1 : m ≤ θ := by rw [hm]; exact min_le_left _ _
  have h2 : m ≤ a := by rw [hm]; exact min_le_right _ _
  refine ⟨m / (c + 1), by positivity, fun z d q q0 hd => ?_⟩
  rw [← exp_add, ← exp_add]
  refine exp_le_exp.mpr ?_
  have g := grow H D0 z d q0 hd
  rw [← hc] at g
  have v := H.V0 z
  have k : 0 ≤ 1 + V z + q ^ 2 := by positivity
  calc m / (c + 1) * V (z + d) ≤ m / (c + 1) * (c * (1 + V z + q ^ 2)) := by gcongr
    _ = m * (c / (c + 1)) * (1 + V z + q ^ 2) := by ring
    _ ≤ m * 1 * (1 + V z + q ^ 2) := by gcongr; exact (div_le_one (by positivity)).mpr (by linarith)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h1 v, mul_le_mul_of_nonneg_right h2 (sq_nonneg q)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : Ω → ℝ} {r₁ r₂ : ℝ → ℝ → E × E → Ω → E} {e₀ R l : ℝ}

/-- The kicks grow at most linearly in the state. -/
theorem cap_le (K : KickM P q r₁ r₂ s p G e₀ R l) {t e : ℝ} (ht : |t| ≤ 1) (e0 : 0 < e) (he : e ≤ e₀) (z : E × E) (w : Ω) :
    ‖z.2‖ + ‖r₁ t e z w‖ + ‖r₂ t e z w‖ ≤ (1 + 2 * R) * (√(1 + ‖z‖ ^ 2) + q w) := by
  have R0 := K.R0
  have q0 := K.qn w
  have e1 : e * q w ≤ q w := mul_le_of_le_one_left q0 (he.trans K.e1)
  have a := (K.cap₁ t ht e e0 he z w).trans (mul_le_mul_of_nonneg_left (add_le_add e1 le_rfl) R0)
  have b := (K.cap₂ t ht e e0 he z w).trans (mul_le_mul_of_nonneg_left (add_le_add e1 le_rfl) R0)
  have c : ‖z.2‖ ≤ √(1 + ‖z‖ ^ 2) := (norm_snd_le z).trans (le_sqrt_of_sq_le (by linarith))
  linarith

/-- The exponential moment of the random numbers. -/
theorem W_int (K : KickM P q r₁ r₂ s p G e₀ R l) : Integrable (fun w => exp (l * q w ^ 2)) P :=
  ⟨by have := K.mq; fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (exp_pos _).le)).mpr K.expq⟩

/-- The state after the step is a measurable function of the random numbers. -/
theorem step_meas (K : KickM P q r₁ r₂ s p G e₀ R l) (t e : ℝ) (z : E × E) : Measurable fun w => next e z (r₁ t e z w) (r₂ t e z w) :=
  (next_meas (e := e) (K.m₁ t e) (K.m₂ t e)).comp (measurable_prodMk_left (x := z))

/-- **Exponential moments of the energy after one step.** For every `θ > 0` there are `η > 0` and `A` such that the mean of `exp (η V)` after one step from `z`
is at most `A exp (θ V z)`, for all targets `|t| ≤ 1`, all steps `0 < e ≤ e₀` and all `z`. This is the field `tame` of `LamDefs.KitP`. -/
theorem tame [IsProbabilityMeasure P] (K : KickM P q r₁ r₂ s p G e₀ R l) (H : En V s p G c₀ C₀) :
    ∀ θ, 0 < θ → ∃ η A, 0 < η ∧ 0 ≤ A ∧ ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₀ → ∀ z,
      ∫⁻ y, ENNReal.ofReal (exp (η * V y)) ∂kern P e (r₁ t e) (r₂ t e) z ≤ ENNReal.ofReal (A * exp (θ * V z)) := by
  intro θ θ0
  have R0 := K.R0
  have cV := H.smooth.continuous
  obtain ⟨η, η0, hη⟩ := grow_exp H (by positivity : 0 ≤ 1 + 2 * R) θ0 K.l0
  obtain ⟨I, hI⟩ : ∃ I, I = ∫⁻ w, ENNReal.ofReal (exp (l * q w ^ 2)) ∂P := ⟨_, rfl⟩
  have If : I ≠ ⊤ := by rw [hI]; exact K.expq.ne
  refine ⟨η, exp θ * I.toReal, η0, by positivity, fun t ht e e0 he z => ?_⟩
  have e1 := he.trans K.e1
  have mn := step_meas K t e z
  rw [kern_apply P (K.m₁ t e) (K.m₂ t e), lintegral_map (by fun_prop) mn]
  calc _ ≤ ∫⁻ w, ENNReal.ofReal (exp θ * exp (θ * V z)) * ENNReal.ofReal (exp (l * q w ^ 2)) ∂P := by
        refine lintegral_mono fun w => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [next_eq e0.ne']
        exact hη z _ (q w) (K.qn w) ((seg_le e0 e1 ⟨e0.le, le_rfl⟩ z _ _).trans (cap_le K ht e0 he z w))
    _ = ENNReal.ofReal (exp θ * exp (θ * V z)) * ENNReal.ofReal I.toReal := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hI, ENNReal.ofReal_toReal If]
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

end energy

end RTS.LamTame
