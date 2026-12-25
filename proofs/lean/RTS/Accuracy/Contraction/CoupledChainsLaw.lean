import RTS.Directional.MiniBatchStep.RandomFieldSteps

/-!
# Coupled chains and the stationary law (paper: `thm:contraction`)

`twin F` drives two copies of a chain with the same randomness. If a cost `G` of the pair shrinks by the
factor `ρ` in one step, the optimal transport cost shrinks by `ρ` in one step. With a function `V` that keeps
the chain in bounded sets there is exactly one stationary law, and every start converges to it.
-/

open MeasureTheory Measure ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace RTS.RateTransport

open RandomStep

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Z × Ω → Z}

/-- Two copies driven by the same randomness. -/
def twin (F : Z × Ω → Z) (p : (Z × Z) × Ω) : Z × Z := (F (p.1.1, p.2), F (p.1.2, p.2))

theorem twin_meas (hF : Measurable F) : Measurable (twin F) := by unfold twin; fun_prop

theorem pow_markov (P : Kernel Z Z) [IsMarkovKernel P] : ∀ n, IsMarkovKernel (P ^ n)
  | 0 => by rw [pow_zero]; exact (inferInstance : IsMarkovKernel Kernel.id)
  | n + 1 => by
      have := pow_markov P n
      rw [pow_succ]; exact (inferInstance : IsMarkovKernel ((P ^ n : Kernel Z Z) ∘ₖ P))

theorem lint_pow_succ (P : Kernel Z Z) (n : ℕ) {f : Z → ℝ≥0∞} (mf : Measurable f) (z : Z) :
    ∫⁻ y, f y ∂(P ^ (n + 1)) z = ∫⁻ w, ∫⁻ y, f y ∂(P ^ n) w ∂P z := by
  rw [pow_succ]; exact Kernel.lintegral_comp _ _ _ mf

theorem lint_pow_zero (P : Kernel Z Z) {f : Z → ℝ≥0∞} (mf : Measurable f) (z : Z) :
    ∫⁻ y, f y ∂(P ^ 0) z = f z := by
  rw [pow_zero]; exact (Kernel.lintegral_id' mf z)

theorem marg_fst (hF : Measurable F) {f : Z → ℝ≥0∞} (mf : Measurable f) (n : ℕ) (p : Z × Z) :
    ∫⁻ q, f q.1 ∂(rk μ (twin F) ^ n) p = ∫⁻ y, f y ∂(rk μ F ^ n) p.1 := by
  induction n generalizing p with
  | zero => rw [lint_pow_zero _ (f := fun q : Z × Z => f q.1) (mf.comp measurable_fst), lint_pow_zero _ mf]
  | succ n ih =>
    have mg : Measurable fun w => ∫⁻ y, f y ∂(rk μ F ^ n) w := mf.lintegral_kernel
    rw [lint_pow_succ _ _ (f := fun q : Z × Z => f q.1) (mf.comp measurable_fst), lint_pow_succ _ _ mf, lint_rk hF mg]
    simp only [ih]
    exact lint_rk (twin_meas hF) (mg.comp measurable_fst) p

theorem marg_snd (hF : Measurable F) {f : Z → ℝ≥0∞} (mf : Measurable f) (n : ℕ) (p : Z × Z) :
    ∫⁻ q, f q.2 ∂(rk μ (twin F) ^ n) p = ∫⁻ y, f y ∂(rk μ F ^ n) p.2 := by
  induction n generalizing p with
  | zero => rw [lint_pow_zero _ (f := fun q : Z × Z => f q.2) (mf.comp measurable_snd), lint_pow_zero _ mf]
  | succ n ih =>
    have mg : Measurable fun w => ∫⁻ y, f y ∂(rk μ F ^ n) w := mf.lintegral_kernel
    rw [lint_pow_succ _ _ (f := fun q : Z × Z => f q.2) (mf.comp measurable_snd), lint_pow_succ _ _ mf, lint_rk hF mg]
    simp only [ih]
    exact lint_rk (twin_meas hF) (mg.comp measurable_snd) p

/-- The cost after `n` steps. -/
theorem cost_pow {G : Z × Z → ℝ≥0∞} (mG : Measurable G) {ρ : ℝ≥0∞}
    (h : ∀ p, ∫⁻ q, G q ∂rk μ (twin F) p ≤ ρ * G p) (n : ℕ) (p : Z × Z) :
    ∫⁻ q, G q ∂(rk μ (twin F) ^ n) p ≤ ρ ^ n * G p := by
  induction n generalizing p with
  | zero => rw [lint_pow_zero _ mG, pow_zero, one_mul]
  | succ n ih =>
    rw [lint_pow_succ _ _ mG]
    calc _ ≤ ∫⁻ w, ρ ^ n * G w ∂rk μ (twin F) p := lintegral_mono fun w => ih w
      _ = ρ ^ n * ∫⁻ w, G w ∂rk μ (twin F) p := lintegral_const_mul _ mG
      _ ≤ ρ ^ n * (ρ * G p) := by gcongr; exact h p
      _ = _ := by rw [pow_succ, mul_assoc]

/-- The couplings of two laws. -/
def Cpl (a b : Measure Z) : Set (Measure (Z × Z)) := {Q | Q.map Prod.fst = a ∧ Q.map Prod.snd = b}

/-- The optimal transport cost. With `G (x, y) = ‖x - y‖²` it is the square of the Wasserstein distance. -/
noncomputable def Wc (G : Z × Z → ℝ≥0∞) (a b : Measure Z) : ℝ≥0∞ := ⨅ Q ∈ Cpl a b, ∫⁻ p, G p ∂Q

theorem Wc_le {G : Z × Z → ℝ≥0∞} {a b : Measure Z} {Q : Measure (Z × Z)} (h : Q ∈ Cpl a b) :
    Wc G a b ≤ ∫⁻ p, G p ∂Q := iInf₂_le Q h

theorem lint_fst {a b : Measure Z} {Q : Measure (Z × Z)} (h : Q ∈ Cpl a b) {f : Z → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ p, f p.1 ∂Q = ∫⁻ y, f y ∂a := by rw [← h.1, lintegral_map mf measurable_fst]

theorem lint_snd {a b : Measure Z} {Q : Measure (Z × Z)} (h : Q ∈ Cpl a b) {f : Z → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ p, f p.2 ∂Q = ∫⁻ y, f y ∂b := by rw [← h.2, lintegral_map mf measurable_snd]

theorem lint_comp (P : Kernel Z Z) (a : Measure Z) {f : Z → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ y, f y ∂(P ∘ₘ a) = ∫⁻ z, ∫⁻ y, f y ∂P z ∂a := lintegral_bind P.aemeasurable mf.aemeasurable

/-- Coupled chains couple the laws. -/
theorem cpl_pow (hF : Measurable F) {a b : Measure Z} {Q : Measure (Z × Z)} (h : Q ∈ Cpl a b) (n : ℕ) :
    (rk μ (twin F) ^ n : Kernel (Z × Z) (Z × Z)) ∘ₘ Q ∈
      Cpl ((rk μ F ^ n : Kernel Z Z) ∘ₘ a) ((rk μ F ^ n : Kernel Z Z) ∘ₘ b) := by
  constructor
  · refine Measure.ext_of_lintegral _ fun f mf => ?_
    rw [lintegral_map mf measurable_fst, lint_comp _ _ mf, lint_comp _ _ (f := fun q : Z × Z => f q.1) (mf.comp measurable_fst),
      ← lint_fst h mf.lintegral_kernel]
    exact lintegral_congr fun p => marg_fst hF mf n p
  · refine Measure.ext_of_lintegral _ fun f mf => ?_
    rw [lintegral_map mf measurable_snd, lint_comp _ _ mf, lint_comp _ _ (f := fun q : Z × Z => f q.2) (mf.comp measurable_snd),
      ← lint_snd h mf.lintegral_kernel]
    exact lintegral_congr fun p => marg_snd hF mf n p

theorem cost_cpl_pow {G : Z × Z → ℝ≥0∞} (mG : Measurable G) {ρ : ℝ≥0∞}
    (h : ∀ p, ∫⁻ q, G q ∂rk μ (twin F) p ≤ ρ * G p) (n : ℕ) (Q : Measure (Z × Z)) :
    ∫⁻ p, G p ∂((rk μ (twin F) ^ n : Kernel (Z × Z) (Z × Z)) ∘ₘ Q) ≤ ρ ^ n * ∫⁻ p, G p ∂Q := by
  rw [lint_comp _ _ mG, ← lintegral_const_mul _ mG]
  exact lintegral_mono fun p => cost_pow mG h n p

/-- **Contraction of the transport cost.** -/
theorem Wc_pow (hF : Measurable F) {G : Z × Z → ℝ≥0∞} (mG : Measurable G) {ρ : ℝ≥0∞} (ρ0 : ρ ≠ 0) (ρ1 : ρ ≠ ⊤)
    (h : ∀ p, ∫⁻ q, G q ∂rk μ (twin F) p ≤ ρ * G p) (n : ℕ) (a b : Measure Z) :
    Wc G ((rk μ F ^ n : Kernel Z Z) ∘ₘ a) ((rk μ F ^ n : Kernel Z Z) ∘ₘ b) ≤ ρ ^ n * Wc G a b := by
  have k0 : ρ ^ n ≠ 0 := pow_ne_zero _ ρ0
  have k1 : ρ ^ n ≠ ⊤ := ENNReal.pow_ne_top ρ1
  rw [mul_comm, ← ENNReal.div_le_iff k0 k1]
  refine le_iInf₂ fun Q hQ => ?_
  rw [ENNReal.div_le_iff k0 k1, mul_comm]
  exact (Wc_le (cpl_pow hF hQ n)).trans (cost_cpl_pow mG h n Q)

section lipschitz

variable [NormedAddCommGroup Z] [BorelSpace Z] [SecondCountableTopology Z]

omit [NormedAddCommGroup Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem cpl_prob {a b : Measure Z} [IsProbabilityMeasure a] {Q : Measure (Z × Z)} (h : Q ∈ Cpl a b) : IsProbabilityMeasure Q := by
  refine ⟨?_⟩
  have := congrArg (fun m => m Set.univ) h.1
  simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using this

/-- A coupling bounds the difference of the means of a Lipschitz function by the mean distance. -/
theorem lip_cpl1 {a b : Measure Z} {Q : Measure (Z × Z)} (h : Q ∈ Cpl a b) {f : Z → ℝ} {L : ℝ}
    (L0 : 0 ≤ L) (Lf : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) (cf : Continuous f) (ia : Integrable f a) (ib : Integrable f b)
    {R : ℝ} (R0 : 0 ≤ R) (b1 : ∫⁻ p, ‖p.1 - p.2‖ₑ ∂Q ≤ ENNReal.ofReal R) :
    |∫ y, f y ∂a - ∫ y, f y ∂b| ≤ L * R := by
  have i1 : Integrable (fun p : Z × Z => f p.1) Q := by
    rw [← h.1] at ia; exact ia.comp_measurable measurable_fst
  have i2 : Integrable (fun p : Z × Z => f p.2) Q := by
    rw [← h.2] at ib; exact ib.comp_measurable measurable_snd
  have e1 : ∫ y, f y ∂a = ∫ p, f p.1 ∂Q := by
    rw [← h.1, integral_map measurable_fst.aemeasurable cf.aestronglyMeasurable]
  have e2 : ∫ y, f y ∂b = ∫ p, f p.2 ∂Q := by
    rw [← h.2, integral_map measurable_snd.aemeasurable cf.aestronglyMeasurable]
  rw [e1, e2, ← integral_sub i1 i2]
  have m : Measurable fun p : Z × Z => ‖p.1 - p.2‖ₑ := by fun_prop
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc ∫⁻ p, ENNReal.ofReal ‖f p.1 - f p.2‖ ∂Q ≤ ∫⁻ p, ENNReal.ofReal L * ‖p.1 - p.2‖ₑ ∂Q := by
        refine lintegral_mono fun p => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_mul L0]
        exact ENNReal.ofReal_le_ofReal (Lf _ _)
    _ = ENNReal.ofReal L * ∫⁻ p, ‖p.1 - p.2‖ₑ ∂Q := lintegral_const_mul _ m
    _ ≤ ENNReal.ofReal L * ENNReal.ofReal R := by gcongr
    _ = _ := (ENNReal.ofReal_mul L0).symm

/-- The same with the mean square distance. -/
theorem lip_cpl {a b : Measure Z} [IsProbabilityMeasure a] {Q : Measure (Z × Z)} (h : Q ∈ Cpl a b) {f : Z → ℝ} {L : ℝ}
    (L0 : 0 ≤ L) (Lf : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) (cf : Continuous f) (ia : Integrable f a) (ib : Integrable f b)
    {R : ℝ} (R0 : 0 ≤ R) (hR : ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂Q ≤ ENNReal.ofReal (R ^ 2)) :
    |∫ y, f y ∂a - ∫ y, f y ∂b| ≤ L * R := by
  have pQ := cpl_prob h
  have m : Measurable fun p : Z × Z => ‖p.1 - p.2‖ₑ := by fun_prop
  refine lip_cpl1 h L0 Lf cf ia ib R0 ?_
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq Q Real.HolderConjugate.two_two m.aemeasurable
    (g := fun _ => 1) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ, ENNReal.rpow_two, one_pow] at this
  refine this.trans ?_
  calc _ ≤ ENNReal.ofReal (R ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hR (by norm_num)
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq R0]

/-- Two laws with the same means of bounded Lipschitz functions agree. -/
theorem eq_of_lip {a b : Measure Z} [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    (h : ∀ f : Z → ℝ, (∃ C : ℝ, ∀ x y, dist (f x) (f y) ≤ C) → (∃ L, LipschitzWith L f) → ∫ y, f y ∂a = ∫ y, f y ∂b) :
    a = b := by
  let a' : ProbabilityMeasure Z := ⟨a, inferInstance⟩
  let b' : ProbabilityMeasure Z := ⟨b, inferInstance⟩
  have t : Tendsto (fun _ : ℕ => a') atTop (𝓝 b') := by
    refine tendsto_iff_forall_lipschitz_integral_tendsto.mpr fun f hf hL => ?_
    have : ∫ y, f y ∂(a' : Measure Z) = ∫ y, f y ∂(b' : Measure Z) := h f hf hL
    rw [this]; exact tendsto_const_nhds
  have t' : Tendsto (fun _ : ℕ => a') atTop (𝓝 a') := tendsto_const_nhds
  exact congrArg (fun c : ProbabilityMeasure Z => (c : Measure Z)) (tendsto_nhds_unique t' t)

end lipschitz

end RTS.RateTransport
