import RTS.Models.PoissonModels.ModelDefs

/-!
# Moments and the semigroup of the chain for a drift in the form of Foster (first part of `MdlDec`)

`Foster` is the drift of the weight `exp (θ V)` for one exponent `θ`. Every member of a family satisfies it with the constants of the
family (`Foster.of_mem`), for all steps `1/n` with `n ≥ n₀`, where `n₀` may depend on the member. `moment` bounds the mean of the weight
after any number of steps. The other statements concern functions below `A exp (θ V)` (`Schedules.Gr`): they are integrable along the
chain, and their expectations have the semigroup property.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.MdlDecFoster

open ShiftedNoise KineticChain Schedules MdlDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The weight `exp (θ V)` decreases on average in one step of size `1/n`, up to a constant, for all `n ≥ n₀`. -/
structure Foster (s : E → E) (γ : ℝ) (V : E × E → ℝ) (θ κ K : ℝ) (n₀ : ℕ) : Prop where
  cs : Continuous s
  cV : Continuous V
  V0 : ∀ z, 0 ≤ V z
  θ0 : 0 < θ
  κ0 : 0 < κ
  κ1 : κ ≤ 1
  K0 : 0 ≤ K
  n2 : 2 ≤ n₀
  drift : ∀ n ≥ n₀, ∀ z, ∫⁻ ζ, ENNReal.ofReal (exp (θ * V (stp s γ (1 / n) z ζ))) ∂stdGaussian E ≤
    ENNReal.ofReal ((1 - κ / n) * exp (θ * V z) + K / n)

variable {s : E → E} {γ : ℝ} {V : E × E → ℝ} {θ κ K : ℝ} {n₀ : ℕ}

/-- The members of a family have the drift with the constants of the family. -/
theorem Foster.of_mem {c : Con} (hc : c.Ok) (h : Mem c γ s V) (h0 : 0 < θ) (h1 : θ ≤ c.θ₀) :
    ∃ n₀, Foster s γ V θ (c.κ θ) (c.K θ) n₀ := by
  obtain ⟨n₀, hn⟩ := h.drift θ h0 h1
  obtain ⟨S', hS⟩ := h.force
  exact ⟨max n₀ 2, hS.smooth.continuous, h.cont, h.nonneg, h0, (hc.κ0 θ h0 h1).1, (hc.κ0 θ h0 h1).2, hc.K0 θ h0 h1,
    le_max_right _ _, fun n h z => hn n ((le_max_left _ _).trans h) z⟩

namespace Foster

omit [BorelSpace E] in
theorem pos (F : Foster s γ V θ κ K n₀) {n : ℕ} (hn : n₀ ≤ n) : (0 : ℝ) < n := by
  have := F.n2; exact_mod_cast (by omega : 0 < n)

omit [BorelSpace E] in
theorem rate (F : Foster s γ V θ κ K n₀) {n : ℕ} (hn : n₀ ≤ n) : 0 ≤ 1 - κ / n ∧ 1 - κ / n ≤ 1 := by
  have n0 := F.pos hn
  have n1 : (1 : ℝ) ≤ n := by have := F.n2; exact_mod_cast (by omega : 1 ≤ n)
  have a : κ / n ≤ 1 := by rw [div_le_one n0]; linarith [F.κ1]
  have b : 0 ≤ κ / n := div_nonneg F.κ0.le n0.le
  exact ⟨by linarith, by linarith⟩

omit [BorelSpace E] in
theorem one_le (F : Foster s γ V θ κ K n₀) (z : E × E) : 1 ≤ exp (θ * V z) := one_le_exp (mul_nonneg F.θ0.le (F.V0 z))

omit [BorelSpace E] in
theorem Kκ (F : Foster s γ V θ κ K n₀) : 0 ≤ K / κ := div_nonneg F.K0 F.κ0.le

/-- The mean of the weight after `m` steps. -/
theorem moment (F : Foster s γ V θ κ K n₀) {n : ℕ} (hn : n₀ ≤ n) (z : E × E) (m : ℕ) :
    ∫⁻ o, ENNReal.ofReal (exp (θ * V (pth s γ (1 / n) z m o))) ∂PN E ≤
      ENNReal.ofReal ((1 - κ / n) ^ m * exp (θ * V z) + K / κ) := by
  obtain ⟨q0, q1⟩ := F.rate hn
  have n0 := F.pos hn
  have k0 := F.Kκ
  have κ0 := F.κ0
  have Kn : 0 ≤ K / n := div_nonneg F.K0 n0.le
  have mV := F.cV.measurable
  induction m with
  | zero =>
    simp only [pth, pow_zero, one_mul, lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  | succ m ih =>
    have l := lintegral_next (measurable_pth (γ := γ) (h := 1 / n) F.cs z m)
      (f := fun p => ENNReal.ofReal (exp (θ * V (stp s γ (1 / n) p.1 p.2))))
      ((mV.comp (continuous_stp (γ := γ) (h := 1 / n) F.cs).measurable).const_mul θ).exp.ennreal_ofReal
    calc _ = _ := l
      _ ≤ ∫⁻ o, (ENNReal.ofReal (1 - κ / n) * ENNReal.ofReal (exp (θ * V (pth s γ (1 / n) z m o))) +
          ENNReal.ofReal (K / n)) ∂PN E := by
          refine lintegral_mono fun o => (F.drift n hn _).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_add (mul_nonneg q0 (exp_pos _).le) Kn, ENNReal.ofReal_mul q0]
      _ = ENNReal.ofReal (1 - κ / n) * ∫⁻ o, ENNReal.ofReal (exp (θ * V (pth s γ (1 / n) z m o))) ∂PN E +
          ENNReal.ofReal (K / n) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; simp
      _ ≤ ENNReal.ofReal (1 - κ / n) * ENNReal.ofReal ((1 - κ / n) ^ m * exp (θ * V z) + K / κ) +
          ENNReal.ofReal (K / n) := by gcongr
      _ = _ := by
          have p : 0 ≤ (1 - κ / n) ^ m * exp (θ * V z) + K / κ := by positivity
          rw [← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_add (mul_nonneg q0 p) Kn]
          congr 1
          rw [pow_succ]; field_simp; ring

/-- A bound for the mean of the weight that does not depend on the number of steps. -/
theorem moment' (F : Foster s γ V θ κ K n₀) {n : ℕ} (hn : n₀ ≤ n) (z : E × E) (m : ℕ) :
    ∫⁻ o, ENNReal.ofReal (exp (θ * V (pth s γ (1 / n) z m o))) ∂PN E ≤ ENNReal.ofReal ((1 + K / κ) * exp (θ * V z)) := by
  obtain ⟨q0, q1⟩ := F.rate hn
  refine (F.moment hn z m).trans (ENNReal.ofReal_le_ofReal ?_)
  have a1 := mul_le_mul_of_nonneg_right (pow_le_one₀ q0 q1 : (1 - κ / n) ^ m ≤ 1) (exp_pos (θ * V z)).le
  have a2 := mul_le_mul_of_nonneg_left (F.one_le z) F.Kκ
  linarith

theorem measurable_pth' (F : Foster s γ V θ κ K n₀) (n : ℕ) (z : E × E) (m : ℕ) : Measurable (pth s γ (1 / n) z m) :=
  (measurable_pth (γ := γ) (h := 1 / n) F.cs z m).mono (past_le m) le_rfl

/-- Functions below the weight are integrable along the chain. -/
theorem integrable (F : Foster s γ V θ κ K n₀) {n : ℕ} (hn : n₀ ≤ n) {A : ℝ} {f : E × E → ℝ} (hf : Gr V θ A f) (z : E × E)
    (m : ℕ) : Integrable (fun o => f (pth s γ (1 / n) z m o)) (PN E) := by
  have mm := F.measurable_pth' n z m
  have i1 : Integrable (fun o => exp (θ * V (pth s γ (1 / n) z m o))) (PN E) := by
    refine ⟨((F.cV.measurable.comp mm).const_mul θ).exp.aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (.of_forall fun o => (exp_pos _).le)).mpr
      ((F.moment' hn z m).trans_lt ENNReal.ofReal_lt_top)
  exact (i1.const_mul A).mono' (hf.1.comp mm).aestronglyMeasurable (.of_forall fun o => hf.2 _)

/-- The weight itself. -/
theorem gr_weight (F : Foster s γ V θ κ K n₀) : Gr V θ 1 fun z => exp (θ * V z) :=
  ⟨(F.cV.measurable.const_mul θ).exp, fun z => by rw [one_mul, abs_of_pos (exp_pos _)]⟩

omit [BorelSpace E] in
theorem gr_const (F : Foster s γ V θ κ K n₀) (c : ℝ) : Gr V θ |c| fun _ => c := ⟨measurable_const, fun z => by
  have := mul_le_mul_of_nonneg_left (F.one_le z) (abs_nonneg c); linarith⟩

theorem Ex_weight (F : Foster s γ V θ κ K n₀) {n : ℕ} (hn : n₀ ≤ n) (m : ℕ) (z : E × E) :
    Ex s γ n (fun z => exp (θ * V z)) m z ≤ (1 - κ / n) ^ m * exp (θ * V z) + K / κ := by
  obtain ⟨q0, -⟩ := F.rate hn
  have me : Measurable fun o => exp (θ * V (pth s γ (1 / n) z m o)) :=
    ((F.cV.measurable.comp (F.measurable_pth' n z m)).const_mul θ).exp
  rw [Ex, integral_eq_lintegral_of_nonneg_ae (.of_forall fun o => (exp_pos _).le) me.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (by positivity) F.Kκ) (F.moment hn z m)

theorem Ex_mono (F : Foster s γ V θ κ K n₀) {n : ℕ} (hn : n₀ ≤ n) {B : ℝ} {f g : E × E → ℝ} (hg : Gr V θ B g)
    (h : ∀ z, |f z| ≤ g z) (m : ℕ) (z : E × E) : |Ex s γ n f m z| ≤ Ex s γ n g m z :=
  norm_integral_le_of_norm_le (μ := PN E) (f := fun o => f (pth s γ (1 / n) z m o)) (F.integrable hn hg z m)
    (.of_forall fun _ => h _)

/-- Expectations of functions below the weight are below the weight. -/
theorem Ex_le (F : Foster s γ V θ κ K n₀) {n : ℕ} (hn : n₀ ≤ n) {A : ℝ} {f : E × E → ℝ} (hf : Gr V θ A f) (m : ℕ) :
    Gr V θ (A * (1 + K / κ)) (Ex s γ n f m) := by
  obtain ⟨q0, q1⟩ := F.rate hn
  have A0 := hf.nonneg
  refine ⟨measurable_Ex F.cs hf.1 m, fun z => ?_⟩
  have g : Gr V θ A fun z => A * exp (θ * V z) := ⟨F.gr_weight.1.const_mul A, fun z => by
    rw [abs_of_nonneg (by positivity)]⟩
  refine (F.Ex_mono hn g hf.2 m z).trans ?_
  have e : Ex s γ n (fun z => A * exp (θ * V z)) m z = A * Ex s γ n (fun z => exp (θ * V z)) m z := integral_const_mul _ _
  rw [e, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((F.Ex_weight hn m z).trans ?_) A0
  have a1 := mul_le_mul_of_nonneg_right (pow_le_one₀ q0 q1 : (1 - κ / n) ^ m ≤ 1) (exp_pos (θ * V z)).le
  have a2 := mul_le_mul_of_nonneg_left (F.one_le z) F.Kκ
  linarith

theorem Ex_sub (F : Foster s γ V θ κ K n₀) {n : ℕ} (hn : n₀ ≤ n) {A B : ℝ} {f g : E × E → ℝ} (hf : Gr V θ A f)
    (hg : Gr V θ B g) (m : ℕ) (z : E × E) :
    Ex s γ n (fun z => f z - g z) m z = Ex s γ n f m z - Ex s γ n g m z :=
  integral_sub (F.integrable hn hf z m) (F.integrable hn hg z m)

theorem Ex_succ (F : Foster s γ V θ κ K n₀) {n : ℕ} (hn : n₀ ≤ n) {A : ℝ} {f : E × E → ℝ} (hf : Gr V θ A f) (m : ℕ)
    (z : E × E) : Ex s γ n f (m + 1) z = Ex s γ n (Ex s γ n f 1) m z := by
  have ms := (continuous_stp (γ := γ) (h := 1 / n) F.cs).measurable
  have l := integral_next (measurable_pth (γ := γ) (h := 1 / n) F.cs z m) (f := fun p => f (stp s γ (1 / n) p.1 p.2))
    (hf.1.comp ms) (F.integrable hn hf z (m + 1))
  refine Eq.trans l (integral_congr_ae (.of_forall fun o => ?_))
  have k := integral_next (n := 0) (X := fun _ : ℕ → E => pth s γ (1 / n) z m o) measurable_const
    (f := fun p => f (stp s γ (1 / n) p.1 p.2)) (hf.1.comp ms) (F.integrable hn hf (pth s γ (1 / n) z m o) 1)
  simp only [integral_const, probReal_univ, one_smul] at k
  exact k.symm

omit [BorelSpace E] in
theorem Ex_zero (n : ℕ) (f : E × E → ℝ) : Ex s γ n f 0 = f := funext fun z => by simp [Ex, pth]

/-- Expectations after `m + l` steps. -/
theorem semigroup (F : Foster s γ V θ κ K n₀) {n : ℕ} (hn : n₀ ≤ n) {A : ℝ} {f : E × E → ℝ} (hf : Gr V θ A f) (m l : ℕ)
    (z : E × E) : Ex s γ n f (m + l) z = Ex s γ n (Ex s γ n f l) m z := by
  induction l generalizing A f with
  | zero => rw [Ex_zero, add_zero]
  | succ l ih =>
    rw [← add_assoc, F.Ex_succ hn hf, ih (F.Ex_le hn hf 1)]
    congr 1
    funext z'
    exact (F.Ex_succ hn hf l z').symm

end Foster

end RTS.MdlDecFoster
