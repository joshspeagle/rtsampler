import RTS.Bias.RadialTargets.RotationInvariantLaws

/-!
# Kernels that commute with rotations (paper: `lem:gc-reduction`, `prop:gc-ergodic`)

`T` is a Markov kernel on a space of dimension `D ≥ 3` with `T (g x) = g_* T x` for all isometries. Suppose that from the shell `|x| ∈ [a₀, b₀]` the
kernel reaches, with a positive probability, points that are almost orthogonal to `x`. Two such steps give a law whose direction dominates the uniform
law on a belt around `x` (`ang2`), independently of the length, and four such steps dominate a law with a uniform direction (`ang4`). One more step
transfers a lower bound for the law of the length to the whole space (`minor5`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.BiasEqui

open Sampler Existence LargeSquare RadialLaw BiasIso

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section belt

theorem belt_one (hD : 3 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1) : (unif E).real {v | (9 / 10 : ℝ) < |⟪(v : E), e⟫|} ≤ 100 / 243 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have i0 : Integrable (fun v : Dir E => ⟪(v : E), e⟫ ^ 2) (unif E) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_one₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans ?_)
    rw [norm_dir, he, one_mul]
  have m := mul_meas_ge_le_integral_of_nonneg (μ := unif E) (f := fun v : Dir E => ⟪(v : E), e⟫ ^ 2) (.of_forall fun v => sq_nonneg _) i0 ((9 / 10) ^ 2)
  rw [SphereMoments.second, he] at m
  have sub : {v : Dir E | (9 / 10 : ℝ) < |⟪(v : E), e⟫|} ⊆ {v | (9 / 10 : ℝ) ^ 2 ≤ ⟪(v : E), e⟫ ^ 2} := fun v hv => by
    rw [mem_setOf_eq] at hv ⊢
    rw [← sq_abs ⟪(v : E), e⟫]; exact pow_le_pow_left₀ (by norm_num) hv.le 2
  have m2 := measureReal_mono (μ := unif E) sub
  have D3 : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have : (1 : ℝ) ^ 2 / Module.finrank ℝ E ≤ 1 / 3 := by rw [one_pow]; exact one_div_le_one_div_of_le (by norm_num) D3
  obtain ⟨P, hP⟩ : ∃ P, P = (unif E).real {v : Dir E | (9 / 10 : ℝ) ^ 2 ≤ ⟪(v : E), e⟫ ^ 2} := ⟨_, rfl⟩
  rw [← hP] at m m2
  nlinarith

/-- Two belts around different axes overlap. -/
theorem belt (hD : 3 ≤ Module.finrank ℝ E) {e e' : E} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) :
    ENNReal.ofReal (1 / 10) ≤ unif E {v | |⟪(v : E), e⟫| ≤ 9 / 10 ∧ |⟪(v : E), e'⟫| ≤ 9 / 10} := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have mA : ∀ a : E, MeasurableSet {v : Dir E | (9 / 10 : ℝ) < |⟪(v : E), a⟫|} := fun a => measurableSet_lt measurable_const (by fun_prop)
  have h1 := belt_one hD he
  have h2 := belt_one hD he'
  have c : {v : Dir E | |⟪(v : E), e⟫| ≤ 9 / 10 ∧ |⟪(v : E), e'⟫| ≤ 9 / 10} =
      ({v : Dir E | (9 / 10 : ℝ) < |⟪(v : E), e⟫|} ∪ {v : Dir E | (9 / 10 : ℝ) < |⟪(v : E), e'⟫|})ᶜ := by
    ext v; simp only [mem_setOf_eq, mem_compl_iff, mem_union, not_or, not_lt]
  rw [c, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [probReal_compl_eq_one_sub ((mA e).union (mA e'))]
  have := measureReal_union_le (μ := unif E) {v : Dir E | (9 / 10 : ℝ) < |⟪(v : E), e⟫|} {v | (9 / 10 : ℝ) < |⟪(v : E), e'⟫|}
  norm_num at h1 h2 this ⊢
  linarith

end belt

/-- The kernel commutes with isometries. -/
def Equi (T : Kernel E E) : Prop := ∀ (g : E ≃ₗᵢ[ℝ] E) (x : E), (T x).map g = T (g x)

section polar

/-- The mean of `F` over the vectors of length `ρ` that have cosine `τ` with `e`. -/
noncomputable def pol (F : E → ℝ≥0∞) (e : E) (ρ τ : ℝ) : ℝ≥0∞ := ∫⁻ w : Dir (hyp e), F (ρ • (τ • e + √(1 - τ ^ 2) • ((w : hyp e) : E))) ∂unif (hyp e)

theorem meas_pol {F : E → ℝ≥0∞} (hF : Measurable F) (e : E) : Measurable fun p : ℝ × ℝ => pol F e p.1 p.2 := by
  have : Measurable fun p : (ℝ × ℝ) × Dir (hyp e) => F (p.1.1 • (p.1.2 • e + √(1 - p.1.2 ^ 2) • ((p.2 : hyp e) : E))) := hF.comp (by fun_prop)
  exact this.lintegral_prod_right'

theorem pol_axis (hD : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1) {lam : Measure E} [IsFiniteMeasure lam]
    (hinv : ∀ g : E ≃ₗᵢ[ℝ] E, g e = e → lam.map g = lam) {F : E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂lam = ∫⁻ z, pol F e ‖z‖ (⟪z, e⟫ / ‖z‖) ∂lam := by
  rw [iso_axis hD he hinv hF]
  refine lintegral_congr fun z => ?_
  unfold pol
  refine lintegral_congr fun w => ?_
  congr 1
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have n0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have e1 : ‖z‖ * √(1 - (⟪z, e⟫ / ‖z‖) ^ 2) = √(‖z‖ ^ 2 - ⟪e, z⟫ ^ 2) := by
    rw [← Real.sqrt_sq n0.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq n0.le, real_inner_comm]
    congr 1; field_simp
  rw [smul_add, smul_smul, smul_smul, e1, mul_div_cancel₀ _ n0.ne', real_inner_comm]

theorem unif_inv [Nontrivial E] (g : E ≃ₗᵢ[ℝ] E) : ((unif E).map fun v : Dir E => (v : E)).map g = (unif E).map fun v : Dir E => (v : E) := by
  have mr : Measurable (rotD g : Dir E → Dir E) := (g.continuous.comp continuous_subtype_val).measurable.subtype_mk
  have mc : Measurable fun v : Dir E => (v : E) := measurable_subtype_coe
  rw [Measure.map_map g.continuous.measurable mc]
  conv_rhs => rw [← unif_rot g]
  rw [Measure.map_map mc mr]
  rfl

/-- The uniform law in polar coordinates around `e`. -/
theorem pol_unif (hD : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1) {F : E → ℝ≥0∞} (hF : Measurable F) (ρ : ℝ) {k : ℝ → ℝ≥0∞} (hk : Measurable k) :
    ∫⁻ v : Dir E, F (ρ • (v : E)) * k ⟪(v : E), e⟫ ∂unif E = ∫⁻ τ, pol F e ρ τ * k τ ∂cosLaw (Module.finrank ℝ E) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have mc : Measurable fun v : Dir E => (v : E) := measurable_subtype_coe
  have mF : Measurable fun y : E => F (ρ • y) := hF.comp (measurable_const_smul ρ)
  have mG : Measurable fun y : E => F (ρ • y) * k ⟪y, e⟫ := mF.mul (hk.comp (by fun_prop))
  have h := iso_axis hD he (lam := (unif E).map fun v : Dir E => (v : E)) (fun g _ => unif_inv g) mG
  have mH : Measurable fun y : E => ∫⁻ w : Dir (hyp e), F (ρ • (⟪e, y⟫ • e + √(‖y‖ ^ 2 - ⟪e, y⟫ ^ 2) • ((w : hyp e) : E))) *
      k ⟪⟪e, y⟫ • e + √(‖y‖ ^ 2 - ⟪e, y⟫ ^ 2) • ((w : hyp e) : E), e⟫ ∂unif (hyp e) := by
    have : Measurable fun p : E × Dir (hyp e) => F (ρ • (⟪e, p.1⟫ • e + √(‖p.1‖ ^ 2 - ⟪e, p.1⟫ ^ 2) • ((p.2 : hyp e) : E))) *
      k ⟪⟪e, p.1⟫ • e + √(‖p.1‖ ^ 2 - ⟪e, p.1⟫ ^ 2) • ((p.2 : hyp e) : E), e⟫ := mG.comp (g := fun y : E => F (ρ • y) * k ⟪y, e⟫) (by fun_prop)
    exact this.lintegral_prod_right'
  rw [lintegral_map mG mc, lintegral_map mH mc] at h
  have mK : Measurable fun τ => pol F e ρ τ * k τ :=
    ((meas_pol hF e).comp (g := fun p : ℝ × ℝ => pol F e p.1 p.2) (f := fun τ : ℝ => (ρ, τ)) measurable_prodMk_left).mul hk
  rw [h, ← law_cosine hD he, lintegral_map mK (measurable_cosine e)]
  refine lintegral_congr fun v => ?_
  have mP : Measurable fun w : Dir (hyp e) => F (ρ • (⟪(v : E), e⟫ • e + √(1 - ⟪(v : E), e⟫ ^ 2) • ((w : hyp e) : E))) := hF.comp (by fun_prop)
  unfold pol
  rw [← lintegral_mul_const _ mP]
  refine lintegral_congr fun w => ?_
  have e1 := repl_inner he (v : E) w
  rw [real_inner_comm] at e1
  rw [e1, norm_dir, one_pow, real_inner_comm (v : E) e]

end polar

section steps

/-- The shell `a ≤ |z| ≤ b`, restricted to vectors that are almost orthogonal to `y`. -/
def band (y : E) (a b : ℝ) : Set E := {z | a ≤ ‖z‖ ∧ ‖z‖ ≤ b ∧ |⟪z, y⟫| ≤ ‖z‖ * ‖y‖ / 10}

theorem meas_band2 (a b : ℝ) : MeasurableSet {p : E × E | p.2 ∈ band p.1 a b} := by
  have h1 : MeasurableSet {p : E × E | a ≤ ‖p.2‖} := measurableSet_le measurable_const (by fun_prop)
  have h2 : MeasurableSet {p : E × E | ‖p.2‖ ≤ b} := measurableSet_le (by fun_prop) measurable_const
  have h3 : MeasurableSet {p : E × E | |⟪p.2, p.1⟫| ≤ ‖p.2‖ * ‖p.1‖ / 10} := measurableSet_le (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem meas_band (y : E) (a b : ℝ) : MeasurableSet (band y a b) := measurable_prodMk_left (meas_band2 a b)

/-- The indicator of the band. -/
noncomputable def ib (y : E) (a b : ℝ) (z : E) : ℝ≥0∞ := (band y a b).indicator 1 z

theorem meas_ib2 (a b : ℝ) : Measurable fun p : E × E => ib p.1 a b p.2 := by
  have : (fun p : E × E => ib p.1 a b p.2) = {p : E × E | p.2 ∈ band p.1 a b}.indicator 1 := by
    funext p; unfold ib; by_cases h : p.2 ∈ band p.1 a b
    · rw [indicator_of_mem h, indicator_of_mem (show p ∈ {p : E × E | p.2 ∈ band p.1 a b} from h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (show p ∉ {p : E × E | p.2 ∈ band p.1 a b} from h)]
  rw [this]; exact measurable_one.indicator (meas_band2 a b)

theorem meas_ib (y : E) (a b : ℝ) : Measurable (ib y a b) := (meas_ib2 a b).comp measurable_prodMk_left

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ib_rot (g : E ≃ₗᵢ[ℝ] E) (y z : E) (a b : ℝ) : ib (g y) a b (g z) = ib y a b z := by
  have : g z ∈ band (g y) a b ↔ z ∈ band y a b := by simp [band]
  unfold ib
  by_cases h : z ∈ band y a b
  · rw [indicator_of_mem h, indicator_of_mem (this.mpr h)]; rfl
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (this.mp h')]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ib_le (y z : E) (a b : ℝ) : ib y a b z ≤ 1 := by
  unfold ib; exact indicator_le_self' (fun _ _ => zero_le) z

variable (T : Kernel E E)

/-- Two steps through the bands `[a₁, b₁]` and `[a₂, b₂]`, applied to a function of the length. -/
noncomputable def Kap (a₁ b₁ a₂ b₂ : ℝ) (H : ℝ → ℝ≥0∞) (x : E) : ℝ≥0∞ := ∫⁻ y, ib x a₁ b₁ y * ∫⁻ z, ib y a₂ b₂ z * H ‖z‖ ∂T y ∂T x

variable {T} [IsMarkovKernel T]

theorem meas_in {a b : ℝ} {H : ℝ → ℝ≥0∞} (hH : Measurable H) : Measurable fun y : E => ∫⁻ z, ib y a b z * H ‖z‖ ∂T y :=
  Measurable.lintegral_kernel_prod_right' (κ := T) (f := fun p : E × E => ib p.1 a b p.2 * H ‖p.2‖)
    ((meas_ib2 a b).mul (hH.comp measurable_snd.norm))

theorem meas_Kap {a₁ b₁ a₂ b₂ : ℝ} {H : ℝ → ℝ≥0∞} (hH : Measurable H) : Measurable (Kap T a₁ b₁ a₂ b₂ H) :=
  Measurable.lintegral_kernel_prod_right' (κ := T) (f := fun p : E × E => ib p.1 a₁ b₁ p.2 * ∫⁻ z, ib p.2 a₂ b₂ z * H ‖z‖ ∂T p.2)
    ((meas_ib2 a₁ b₁).mul ((meas_in hH).comp measurable_snd))

theorem Kap_mono {a₁ b₁ a₂ b₂ : ℝ} {H H' : ℝ → ℝ≥0∞} (h : ∀ ρ, a₂ ≤ ρ → ρ ≤ b₂ → H ρ ≤ H' ρ) (x : E) :
    Kap T a₁ b₁ a₂ b₂ H x ≤ Kap T a₁ b₁ a₂ b₂ H' x := by
  unfold Kap
  refine lintegral_mono fun y => mul_le_mul' le_rfl (lintegral_mono fun z => ?_)
  by_cases hz : z ∈ band y a₂ b₂
  · exact mul_le_mul' le_rfl (h _ hz.1 hz.2.1)
  · simp only [ib, indicator_of_notMem hz, zero_mul]; exact le_rfl

theorem Kap_const {a₁ b₁ a₂ b₂ : ℝ} {H : ℝ → ℝ≥0∞} (hH : Measurable H) (c : ℝ≥0∞) (x : E) :
    Kap T a₁ b₁ a₂ b₂ (fun ρ => c * H ρ) x = c * Kap T a₁ b₁ a₂ b₂ H x := by
  unfold Kap
  have e : ∀ y, ∫⁻ z, ib y a₂ b₂ z * (c * H ‖z‖) ∂T y = c * ∫⁻ z, ib y a₂ b₂ z * H ‖z‖ ∂T y := fun y => by
    have m1 : Measurable fun z : E => ib y a₂ b₂ z * H ‖z‖ := (meas_ib y a₂ b₂).mul (hH.comp measurable_norm)
    rw [← lintegral_const_mul _ m1]
    exact lintegral_congr fun z => mul_left_comm _ _ _
  simp only [e]
  have m2 : Measurable fun y : E => ib x a₁ b₁ y * ∫⁻ z, ib y a₂ b₂ z * H ‖z‖ ∂T y := (meas_ib x a₁ b₁).mul (meas_in hH)
  rw [← lintegral_const_mul _ m2]
  exact lintegral_congr fun z => mul_left_comm _ _ _

/-- A rotation can be moved from the start to the integrand. -/
theorem equi_lint (hT : Equi T) (g : E ≃ₗᵢ[ℝ] E) (x : E) {F : E → ℝ≥0∞} (hF : Measurable F) : ∫⁻ y, F y ∂T (g x) = ∫⁻ y, F (g y) ∂T x := by
  rw [← hT g x, lintegral_map hF g.continuous.measurable]

theorem Kap_rot (hT : Equi T) {a₁ b₁ a₂ b₂ : ℝ} {H : ℝ → ℝ≥0∞} (hH : Measurable H) (g : E ≃ₗᵢ[ℝ] E) (x : E) :
    Kap T a₁ b₁ a₂ b₂ H (g x) = Kap T a₁ b₁ a₂ b₂ H x := by
  unfold Kap
  have m2 : Measurable fun y : E => ib (g x) a₁ b₁ y * ∫⁻ z, ib y a₂ b₂ z * H ‖z‖ ∂T y := (meas_ib (g x) a₁ b₁).mul (meas_in hH)
  rw [equi_lint hT g x m2]
  refine lintegral_congr fun y => ?_
  have m1 : Measurable fun z : E => ib (g y) a₂ b₂ z * H ‖z‖ := (meas_ib (g y) a₂ b₂).mul (hH.comp measurable_norm)
  rw [ib_rot, equi_lint hT g y m1]
  simp only [ib_rot, LinearIsometryEquiv.norm_map]

/-- The law after two steps is invariant under the isometries that fix the start. -/
theorem two_inv (hT : Equi T) (g : E ≃ₗᵢ[ℝ] E) {x : E} (hg : g x = x) : ((T x).bind T).map g = (T x).bind T := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have mg := g.continuous.measurable
  have mFg : Measurable fun y => F (g y) := hF.comp mg
  rw [lintegral_map hF mg, Measure.lintegral_bind T.measurable.aemeasurable mFg.aemeasurable,
    Measure.lintegral_bind T.measurable.aemeasurable hF.aemeasurable]
  conv_rhs => rw [← hg]
  rw [equi_lint hT g x hF.lintegral_kernel]
  exact lintegral_congr fun y => (equi_lint hT g y hF).symm

/-- One step from `y`, seen from a different axis `e`. -/
theorem second_step (hD : 3 ≤ Module.finrank ℝ E) (hT : Equi T) {c : ℝ≥0∞}
    (hc : ∀ c₁ c₂ : ℝ, |c₁| ≤ 1 / 10 → |c₂| ≤ 1 / 10 → ∀ G : ℝ → ℝ≥0∞, Measurable G →
      c * ∫⁻ τ, mid.indicator G τ ∂cosLaw (Module.finrank ℝ E) ≤ ∫⁻ t, G (c₂ * c₁ + √(1 - c₂ ^ 2) * √(1 - c₁ ^ 2) * t) ∂cosLaw (Module.finrank ℝ E - 1))
    {e : E} (he : ‖e‖ = 1) {y : E} (hy : y ≠ 0) (hye : |⟪y, e⟫| ≤ ‖y‖ / 10) {a b : ℝ} (a0 : 0 < a) {G : ℝ → ℝ → ℝ≥0∞}
    (hG : Measurable fun p : ℝ × ℝ => G p.1 p.2) :
    ∫⁻ z, ib y a b z * (c * ∫⁻ τ, mid.indicator (G ‖z‖) τ ∂cosLaw (Module.finrank ℝ E)) ∂T y ≤ ∫⁻ z, ib y a b z * G ‖z‖ (⟪z, e⟫ / ‖z‖) ∂T y := by
  have ny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  obtain ⟨v, hv⟩ : ∃ v, v = ‖y‖⁻¹ • y := ⟨_, rfl⟩
  have nv : ‖v‖ = 1 := by rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ny.ne']
  have yv : y = ‖y‖ • v := by rw [hv, smul_smul, mul_inv_cancel₀ ny.ne', one_smul]
  have inv : ∀ g : E ≃ₗᵢ[ℝ] E, g v = v → (T y).map g = T y := fun g hg => by
    have : g y = y := by rw [yv, map_smul, hg]
    rw [hT g y, this]
  have mG : Measurable fun z : E => ib y a b z * G ‖z‖ (⟪z, e⟫ / ‖z‖) :=
    (meas_ib y a b).mul (hG.comp (g := fun p : ℝ × ℝ => G p.1 p.2) (f := fun z : E => (‖z‖, ⟪z, e⟫ / ‖z‖)) (by fun_prop))
  rw [iso_axis (by omega) nv inv mG]
  refine lintegral_mono fun z => ?_
  have ibe : ∀ w : Dir (hyp v), ib y a b (⟪v, z⟫ • v + √(‖z‖ ^ 2 - ⟪v, z⟫ ^ 2) • ((w : hyp v) : E)) = ib y a b z := fun w => by
    have n1 := repl_norm nv z w
    have n2 := repl_inner nv z w
    have : (⟪v, z⟫ • v + √(‖z‖ ^ 2 - ⟪v, z⟫ ^ 2) • ((w : hyp v) : E)) ∈ band y a b ↔ z ∈ band y a b := by
      unfold band
      rw [mem_setOf_eq, mem_setOf_eq, n1]
      have e1 : ⟪⟪v, z⟫ • v + √(‖z‖ ^ 2 - ⟪v, z⟫ ^ 2) • ((w : hyp v) : E), y⟫ = ⟪z, y⟫ := by
        rw [yv, inner_smul_right, inner_smul_right, real_inner_comm, n2, real_inner_comm]
      rw [e1]
    unfold ib
    by_cases h : z ∈ band y a b
    · rw [indicator_of_mem h, indicator_of_mem (this.mpr h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (this.mp h')]
  simp only [ibe]
  by_cases hz : z ∈ band y a b
  swap
  · have : ib y a b z = 0 := by unfold ib; exact indicator_of_notMem hz _
    simp only [this, zero_mul, lintegral_zero, le_refl]
  have ib1 : ib y a b z = 1 := by unfold ib; exact indicator_of_mem hz _
  simp only [ib1, one_mul]
  obtain ⟨h1, -, h3⟩ := hz
  have nz : 0 < ‖z‖ := lt_of_lt_of_le a0 h1
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = ⟪v, e⟫ := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = ⟪v, z⟫ / ‖z‖ := ⟨_, rfl⟩
  have b1 : |c₁| ≤ 1 / 10 := by
    rw [hc₁, hv, real_inner_smul_left, abs_mul, abs_inv, abs_norm, ← div_eq_inv_mul, div_le_iff₀ ny]; linarith
  have b2 : |c₂| ≤ 1 / 10 := by
    rw [hc₂, hv, real_inner_smul_left, abs_div, abs_mul, abs_inv, abs_norm, abs_norm, div_le_iff₀ nz, ← div_eq_inv_mul, div_le_iff₀ ny, real_inner_comm]
    linarith
  have mGz : Measurable (G ‖z‖) := hG.comp measurable_prodMk_left
  refine (hc c₁ c₂ b1 b2 (G ‖z‖) mGz).trans (le_of_eq ?_)
  have mH : Measurable fun s => G ‖z‖ (c₂ * c₁ + √(1 - c₂ ^ 2) * s) := mGz.comp (by fun_prop)
  have hcs := hyp_cos hD nv he mH
  rw [← hc₁] at hcs
  have e2 : ∀ t, c₂ * c₁ + √(1 - c₂ ^ 2) * √(1 - c₁ ^ 2) * t = c₂ * c₁ + √(1 - c₂ ^ 2) * (√(1 - c₁ ^ 2) * t) := fun t => by ring
  simp only [e2]
  rw [← hcs]
  refine lintegral_congr fun w => ?_
  rw [repl_norm nv]
  congr 1
  have e3 : √(‖z‖ ^ 2 - ⟪v, z⟫ ^ 2) = ‖z‖ * √(1 - c₂ ^ 2) := by
    rw [← Real.sqrt_sq nz.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq nz.le, hc₂]
    congr 1; field_simp
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, e3, ← hc₁, hc₂]
  field_simp

end steps

end RTS.BiasEqui
