import RTS.Bias.RadialTargets.RotationEquivariantKernels

/-!
# A Doeblin condition for kernels that commute with rotations (paper: `prop:gc-ergodic`)

* `ang2`: two steps, both almost orthogonal, give a law whose direction dominates the uniform law on the belt `|⟪v, x⟫| ≤ 9|x|/10`, independently of
  the length.
* `ang4`: four such steps dominate a law with a uniform direction.
* `minor5`: with a lower bound for the law of the length in the fifth step, `T⁵ x ≥ ε ν` for all `x` in a shell.
* `minor`: with a lower bound for the probability to reach the shell, `T^{n+5} x ≥ ε ν` for all `x` in a ball.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.BiasMinor

open Sampler Existence LargeSquare RadialLaw BiasIso BiasEqui

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {T : Kernel E E} [IsMarkovKernel T]

/-- The indicator of the belt. -/
noncomputable def kb (τ : ℝ) : ℝ≥0∞ := mid.indicator 1 τ

theorem meas_kb : Measurable kb := measurable_one.indicator meas_mid

/-- The mean of `F(ρ v)` over the directions `v` in the belt around `e`. -/
noncomputable def Fb (F : E → ℝ≥0∞) (e : E) (ρ : ℝ) : ℝ≥0∞ := ∫⁻ v : Dir E, F (ρ • (v : E)) * kb ⟪(v : E), e⟫ ∂unif E

/-- The mean of `F(ρ v)` over all directions `v`. -/
noncomputable def Fm (F : E → ℝ≥0∞) (ρ : ℝ) : ℝ≥0∞ := ∫⁻ v : Dir E, F (ρ • (v : E)) ∂unif E

theorem meas_Fb2 {F : E → ℝ≥0∞} (hF : Measurable F) : Measurable fun p : E × ℝ => Fb F p.1 p.2 := by
  have h1 : Measurable fun p : (E × ℝ) × Dir E => F (p.1.2 • (p.2 : E)) := hF.comp (by fun_prop)
  have h2 : Measurable fun p : (E × ℝ) × Dir E => kb ⟪(p.2 : E), p.1.1⟫ := meas_kb.comp (by fun_prop)
  have h3 : Measurable fun p : (E × ℝ) × Dir E => F (p.1.2 • (p.2 : E)) * kb ⟪(p.2 : E), p.1.1⟫ := h1.mul h2
  exact Measurable.lintegral_prod_right' (ν := unif E) h3

theorem meas_Fb {F : E → ℝ≥0∞} (hF : Measurable F) (e : E) : Measurable (Fb F e) :=
  (meas_Fb2 hF).comp (g := fun p : E × ℝ => Fb F p.1 p.2) (f := fun ρ : ℝ => (e, ρ)) measurable_prodMk_left

theorem meas_Fm {F : E → ℝ≥0∞} (hF : Measurable F) : Measurable (Fm F) := by
  have h1 : Measurable fun p : ℝ × Dir E => F (p.1 • (p.2 : E)) := hF.comp (by fun_prop)
  exact h1.lintegral_prod_right'

/-- Two steps through bands. -/
theorem ang2 (hD : 3 ≤ Module.finrank ℝ E) (hT : Equi T) {c : ℝ≥0∞} (ct : c ≠ ⊤)
    (hc : ∀ c₁ c₂ : ℝ, |c₁| ≤ 1 / 10 → |c₂| ≤ 1 / 10 → ∀ G : ℝ → ℝ≥0∞, Measurable G →
      c * ∫⁻ τ, mid.indicator G τ ∂cosLaw (Module.finrank ℝ E) ≤ ∫⁻ t, G (c₂ * c₁ + √(1 - c₂ ^ 2) * √(1 - c₁ ^ 2) * t) ∂cosLaw (Module.finrank ℝ E - 1))
    {e : E} (he : ‖e‖ = 1) {r : ℝ} (r0 : 0 < r) {a₁ b₁ a₂ b₂ : ℝ} (a1 : 0 < a₁) (a2 : 0 < a₂) {F : E → ℝ≥0∞} (hF : Measurable F) :
    c * Kap T a₁ b₁ a₂ b₂ (Fb F e) (r • e) ≤ ∫⁻ y, ∫⁻ z, F z ∂T y ∂T (r • e) := by
  obtain ⟨x, hx⟩ : ∃ x, x = r • e := ⟨_, rfl⟩
  rw [← hx]
  have mb : Measurable (Fb F e) := meas_Fb hF e
  have inv : ∀ g : E ≃ₗᵢ[ℝ] E, g e = e → ((T x).bind T).map g = (T x).bind T := fun g hg => two_inv hT g (by rw [hx, map_smul, hg])
  haveI : IsFiniteMeasure ((T x).bind T) := inferInstanceAs (IsFiniteMeasure (T ∘ₘ T x))
  have h1 := pol_axis (by omega) he inv hF
  have mP : Measurable fun z : E => pol F e ‖z‖ (⟪z, e⟫ / ‖z‖) :=
    (meas_pol hF e).comp (g := fun p : ℝ × ℝ => pol F e p.1 p.2) (f := fun z : E => (‖z‖, ⟪z, e⟫ / ‖z‖)) (by fun_prop)
  rw [Measure.lintegral_bind T.measurable.aemeasurable hF.aemeasurable, Measure.lintegral_bind T.measurable.aemeasurable mP.aemeasurable] at h1
  rw [h1, ← Kap_const mb]
  unfold Kap
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ band x a₁ b₁
  swap
  · simp only [ib, indicator_of_notMem hy, zero_mul]; exact zero_le
  have i1 : ib x a₁ b₁ y = 1 := by unfold ib; exact indicator_of_mem hy _
  rw [i1, one_mul]
  have ny : 0 < ‖y‖ := lt_of_lt_of_le a1 hy.1
  have hye : |⟪y, e⟫| ≤ ‖y‖ / 10 := by
    have := hy.2.2
    rw [hx, inner_smul_right, abs_mul, abs_of_pos r0, norm_smul, he, mul_one, Real.norm_of_nonneg r0.le] at this
    have h2 : r * |⟪y, e⟫| ≤ r * (‖y‖ / 10) := by linarith
    exact le_of_mul_le_mul_left h2 r0
  have h2 := second_step hD hT hc he (norm_pos_iff.mp ny) hye (a := a₂) (b := b₂) a2 (meas_pol hF e)
  have e1 : ∀ ρ, Fb F e ρ = ∫⁻ τ, mid.indicator (pol F e ρ) τ ∂cosLaw (Module.finrank ℝ E) := fun ρ => by
    unfold Fb
    rw [pol_unif (by omega) he hF ρ meas_kb]
    refine lintegral_congr fun τ => ?_
    unfold kb
    by_cases h : τ ∈ mid
    · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  simp only [e1]
  refine h2.trans (lintegral_mono fun z => ?_)
  exact mul_le_of_le_one_left zero_le (ib_le _ _ _ _)

section swap

variable {V : Type*} [MeasurableSpace V] {Q : Measure V} [SFinite Q]

omit [SFinite Q] in
theorem meas_int (a b : ℝ) {J : V → ℝ → ℝ≥0∞} (hJ : Measurable fun p : V × ℝ => J p.1 p.2) :
    Measurable fun p : (V × E) × E => ib p.1.2 a b p.2 * J p.1.1 ‖p.2‖ := by
  have h1 : Measurable fun p : (V × E) × E => ib p.1.2 a b p.2 :=
    (meas_ib2 a b).comp (g := fun p : E × E => ib p.1 a b p.2) (f := fun p : (V × E) × E => (p.1.2, p.2)) (by fun_prop)
  have h2 : Measurable fun p : (V × E) × E => J p.1.1 ‖p.2‖ :=
    hJ.comp (g := fun p : V × ℝ => J p.1 p.2) (f := fun p : (V × E) × E => (p.1.1, ‖p.2‖)) (by fun_prop)
  exact h1.mul h2

omit [SFinite Q] in
theorem meas_mid2 (a b : ℝ) {J : V → ℝ → ℝ≥0∞} (hJ : Measurable fun p : V × ℝ => J p.1 p.2) :
    Measurable fun p : V × E => ∫⁻ z, ib p.2 a b z * J p.1 ‖z‖ ∂T p.2 := by
  have := Measurable.lintegral_kernel_prod_right' (κ := T.comap (Prod.snd : V × E → E) measurable_snd) (meas_int a b hJ)
  simpa only [Kernel.comap_apply] using this

/-- The mean over a parameter commutes with one step. -/
theorem swap_one {ν : Measure E} [SFinite ν] {k : E → ℝ≥0∞} (hk : Measurable k) {J : V → E → ℝ≥0∞} (hJ : Measurable fun p : V × E => J p.1 p.2) :
    ∫⁻ v, ∫⁻ y, k y * J v y ∂ν ∂Q = ∫⁻ y, k y * ∫⁻ v, J v y ∂Q ∂ν := by
  have m : Measurable fun p : V × E => k p.2 * J p.1 p.2 := (hk.comp measurable_snd).mul hJ
  rw [lintegral_lintegral_swap (f := fun (v : V) (y : E) => k y * J v y) m.aemeasurable]
  refine lintegral_congr fun y => ?_
  have m1 : Measurable fun v : V => J v y := hJ.comp (g := fun p : V × E => J p.1 p.2) (f := fun v : V => (v, y)) measurable_prodMk_right
  rw [lintegral_const_mul _ m1]

/-- The mean over a parameter commutes with `Kap`. -/
theorem Kap_swap {a₁ b₁ a₂ b₂ : ℝ} {J : V → ℝ → ℝ≥0∞} (hJ : Measurable fun p : V × ℝ => J p.1 p.2) (x : E) :
    ∫⁻ v, Kap T a₁ b₁ a₂ b₂ (J v) x ∂Q = Kap T a₁ b₁ a₂ b₂ (fun ρ => ∫⁻ v, J v ρ ∂Q) x := by
  have hJ2 : Measurable fun p : V × E => J p.1 ‖p.2‖ := hJ.comp (g := fun p : V × ℝ => J p.1 p.2) (f := fun p : V × E => (p.1, ‖p.2‖)) (by fun_prop)
  have h1 := swap_one (Q := Q) (ν := T x) (meas_ib x a₁ b₁) (J := fun v y => ∫⁻ z, ib y a₂ b₂ z * J v ‖z‖ ∂T y) (meas_mid2 a₂ b₂ hJ)
  have h2 : ∀ y : E, ∫⁻ v, ∫⁻ z, ib y a₂ b₂ z * J v ‖z‖ ∂T y ∂Q = ∫⁻ z, ib y a₂ b₂ z * ∫⁻ v, J v ‖z‖ ∂Q ∂T y := fun y =>
    swap_one (Q := Q) (ν := T y) (meas_ib y a₂ b₂) (J := fun v z => J v ‖z‖) hJ2
  unfold Kap
  rw [h1]
  simp only [h2]

end swap

/-- Two belts in a row see every direction. -/
theorem belt_mean (hD : 3 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1) {F : E → ℝ≥0∞} (hF : Measurable F) (ρ : ℝ) :
    ENNReal.ofReal (1 / 10) * Fm F ρ ≤ ∫⁻ v : Dir E, kb ⟪(v : E), e⟫ * Fb F v ρ ∂unif E := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have mF : Measurable fun w : Dir E => F (ρ • (w : E)) := hF.comp (by fun_prop)
  have m1 : ∀ v : Dir E, Measurable fun w : Dir E => F (ρ • (w : E)) * kb ⟪(w : E), v⟫ := fun v => mF.mul (meas_kb.comp (by fun_prop))
  have m2 : Measurable fun p : Dir E × Dir E => kb ⟪(p.1 : E), e⟫ * (F (ρ • (p.2 : E)) * kb ⟪(p.2 : E), p.1⟫) :=
    (meas_kb.comp (g := kb) (f := fun p : Dir E × Dir E => ⟪(p.1 : E), e⟫) (by fun_prop)).mul ((mF.comp measurable_snd).mul
      (meas_kb.comp (g := kb) (f := fun p : Dir E × Dir E => ⟪(p.2 : E), p.1⟫) (by fun_prop)))
  have e1 : ∀ v : Dir E, kb ⟪(v : E), e⟫ * Fb F v ρ = ∫⁻ w : Dir E, kb ⟪(v : E), e⟫ * (F (ρ • (w : E)) * kb ⟪(w : E), v⟫) ∂unif E := fun v => by
    unfold Fb; rw [lintegral_const_mul _ (m1 v)]
  simp only [e1]
  rw [lintegral_lintegral_swap (f := fun (v w : Dir E) => kb ⟪(v : E), e⟫ * (F (ρ • (w : E)) * kb ⟪(w : E), v⟫)) m2.aemeasurable]
  unfold Fm
  rw [← lintegral_const_mul _ mF]
  refine lintegral_mono fun w => ?_
  have m3a : Measurable fun v : Dir E => kb ⟪(v : E), e⟫ := meas_kb.comp (by fun_prop)
  have m3b : Measurable fun v : Dir E => kb ⟪(w : E), v⟫ := meas_kb.comp (by fun_prop)
  have m3 : Measurable fun v : Dir E => kb ⟪(v : E), e⟫ * kb ⟪(w : E), v⟫ := m3a.mul m3b
  have e2 : ∀ v : Dir E, kb ⟪(v : E), e⟫ * (F (ρ • (w : E)) * kb ⟪(w : E), v⟫) = F (ρ • (w : E)) * (kb ⟪(v : E), e⟫ * kb ⟪(w : E), v⟫) := fun v =>
    mul_left_comm _ _ _
  simp only [e2]
  rw [lintegral_const_mul _ m3, mul_comm]
  refine mul_le_mul' le_rfl ((belt hD he (norm_dir w)).trans ?_)
  have mA : MeasurableSet {v : Dir E | |⟪(v : E), e⟫| ≤ 9 / 10 ∧ |⟪(v : E), (w : E)⟫| ≤ 9 / 10} :=
    (measurableSet_le (f := fun v : Dir E => |⟪(v : E), e⟫|) (by fun_prop) measurable_const).inter
      (measurableSet_le (f := fun v : Dir E => |⟪(v : E), (w : E)⟫|) (by fun_prop) measurable_const)
  rw [← lintegral_indicator_one mA]
  refine lintegral_mono fun v => ?_
  by_cases hv : v ∈ {v : Dir E | |⟪(v : E), e⟫| ≤ 9 / 10 ∧ |⟪(v : E), (w : E)⟫| ≤ 9 / 10}
  · have h1 : ⟪(v : E), e⟫ ∈ mid := hv.1
    have h2 : ⟪(w : E), (v : E)⟫ ∈ mid := by rw [real_inner_comm]; exact hv.2
    rw [indicator_of_mem hv, kb, kb, indicator_of_mem h1, indicator_of_mem h2]; simp
  · rw [indicator_of_notMem hv]; exact zero_le

/-- `Kap` depends on the length of the start only. -/
theorem Kap_norm (hT : Equi T) {a₁ b₁ a₂ b₂ : ℝ} {H : ℝ → ℝ≥0∞} (hH : Measurable H) {x x' : E} (h : ‖x‖ = ‖x'‖) :
    Kap T a₁ b₁ a₂ b₂ H x = Kap T a₁ b₁ a₂ b₂ H x' := by
  obtain ⟨g, hg⟩ := exists_rot h
  rw [← hg, Kap_rot hT hH]

/-- Four steps through bands. -/
theorem ang4 (hD : 3 ≤ Module.finrank ℝ E) (hT : Equi T) {c : ℝ≥0∞} (ct : c ≠ ⊤)
    (hc : ∀ c₁ c₂ : ℝ, |c₁| ≤ 1 / 10 → |c₂| ≤ 1 / 10 → ∀ G : ℝ → ℝ≥0∞, Measurable G →
      c * ∫⁻ τ, mid.indicator G τ ∂cosLaw (Module.finrank ℝ E) ≤ ∫⁻ t, G (c₂ * c₁ + √(1 - c₂ ^ 2) * √(1 - c₁ ^ 2) * t) ∂cosLaw (Module.finrank ℝ E - 1))
    {e : E} (he : ‖e‖ = 1) {r : ℝ} (r0 : 0 < r) {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ} (a1 : 0 < a₁) (a2 : 0 < a₂) (a3 : 0 < a₃) (a4 : 0 < a₄)
    {F : E → ℝ≥0∞} (hF : Measurable F) :
    c * Kap T a₁ b₁ a₂ b₂ (fun ρ => c * (ENNReal.ofReal (1 / 10) * Kap T a₃ b₃ a₄ b₄ (Fm F) (ρ • e))) (r • e) ≤
      ∫⁻ y₁, ∫⁻ y₂, ∫⁻ y₃, ∫⁻ y₄, F y₄ ∂T y₃ ∂T y₂ ∂T y₁ ∂T (r • e) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have mF2 : Measurable fun x => ∫⁻ y, ∫⁻ z, F z ∂T y ∂T x := hF.lintegral_kernel.lintegral_kernel
  refine le_trans ?_ (ang2 hD hT ct hc he r0 (b₁ := b₁) (b₂ := b₂) a1 a2 mF2)
  refine mul_le_mul' le_rfl (Kap_mono (fun ρ h1 _ => ?_) _)
  have ρ0 : 0 < ρ := lt_of_lt_of_le a2 h1
  have mm := meas_Fm hF
  -- insert the lower bound for the two inner steps
  have s1 : ∫⁻ v : Dir E, c * (kb ⟪(v : E), e⟫ * Kap T a₃ b₃ a₄ b₄ (Fb F v) (ρ • e)) ∂unif E ≤ Fb (fun x => ∫⁻ y, ∫⁻ z, F z ∂T y ∂T x) e ρ := by
    unfold Fb
    refine lintegral_mono fun v => ?_
    have h2 := ang2 hD hT ct hc (norm_dir v) ρ0 (b₁ := b₃) (b₂ := b₄) a3 a4 hF
    rw [Kap_norm hT (meas_Fb hF v) (x := ρ • (v : E)) (x' := ρ • e) (by rw [norm_smul, norm_smul, norm_dir, he])] at h2
    calc c * (kb ⟪(v : E), e⟫ * Kap T a₃ b₃ a₄ b₄ (Fb F v) (ρ • e)) = c * Kap T a₃ b₃ a₄ b₄ (Fb F v) (ρ • e) * kb ⟪(v : E), e⟫ := by ring
      _ ≤ _ := mul_le_mul' h2 le_rfl
  refine le_trans ?_ s1
  rw [lintegral_const_mul' _ _ ct]
  refine mul_le_mul' le_rfl ?_
  have e1 : ∀ v : Dir E, kb ⟪(v : E), e⟫ * Kap T a₃ b₃ a₄ b₄ (Fb F v) (ρ • e) = Kap T a₃ b₃ a₄ b₄ (fun σ => kb ⟪(v : E), e⟫ * Fb F v σ) (ρ • e) :=
    fun v => (Kap_const (meas_Fb hF v) _ _).symm
  have mJ : Measurable fun p : Dir E × ℝ => kb ⟪(p.1 : E), e⟫ * Fb F p.1 p.2 :=
    (meas_kb.comp (g := kb) (f := fun p : Dir E × ℝ => ⟪(p.1 : E), e⟫) (by fun_prop)).mul
      ((meas_Fb2 hF).comp (g := fun p : E × ℝ => Fb F p.1 p.2) (f := fun p : Dir E × ℝ => ((p.1 : E), p.2)) (by fun_prop))
  simp only [e1]
  rw [Kap_swap (J := fun (v : Dir E) σ => kb ⟪(v : E), e⟫ * Fb F v σ) mJ, ← Kap_const mm]
  exact Kap_mono (fun σ _ _ => belt_mean hD he hF σ) _

/-- From the shell `a ≤ |x| ≤ b` the kernel reaches the band `[a', b']` with probability at least `p`. -/
def Ang (T : Kernel E E) (a b a' b' : ℝ) (p : ℝ≥0∞) : Prop := ∀ x, a ≤ ‖x‖ → ‖x‖ ≤ b → p ≤ T x (band x a' b')

theorem Kap_low {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} {p₁ p₂ : ℝ≥0∞} (h1 : Ang T a₀ b₀ a₁ b₁ p₁) (h2 : Ang T a₁ b₁ a₂ b₂ p₂) {H : ℝ → ℝ≥0∞} {m : ℝ≥0∞} (hH : Measurable H)
    (hm : ∀ ρ, a₂ ≤ ρ → ρ ≤ b₂ → m ≤ H ρ) {x : E} (x1 : a₀ ≤ ‖x‖) (x2 : ‖x‖ ≤ b₀) : p₁ * (p₂ * m) ≤ Kap T a₁ b₁ a₂ b₂ H x := by
  refine le_trans ?_ (Kap_mono (H := fun _ => m) hm x)
  have key : ∀ (y : E) (a b : ℝ) (k : ℝ≥0∞), ∫⁻ z, ib y a b z * k ∂T y = T y (band y a b) * k := fun y a b k => by
    rw [lintegral_mul_const _ (meas_ib y a b)]
    congr 1
    unfold ib
    exact lintegral_indicator_one (meas_band y a b)
  unfold Kap
  simp only [key]
  calc p₁ * (p₂ * m) ≤ T x (band x a₁ b₁) * (p₂ * m) := mul_le_mul' (h1 x x1 x2) le_rfl
    _ = ∫⁻ y, ib x a₁ b₁ y * (p₂ * m) ∂T x := (key x a₁ b₁ _).symm
    _ ≤ _ := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ band x a₁ b₁
        · exact mul_le_mul' le_rfl (mul_le_mul' (h2 y hy.1 hy.2.1) le_rfl)
        · simp only [ib, indicator_of_notMem hy, zero_mul]; exact le_rfl

/-- The law with a uniform direction and a length that is uniform on `I`. -/
noncomputable def shell (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (I : Set ℝ) : Measure E := ((volume.restrict I).prod (unif E)).map fun p => p.1 • (p.2 : E)

theorem lint_shell [Nontrivial E] (I : Set ℝ) {F : E → ℝ≥0∞} (hF : Measurable F) : ∫⁻ y, F y ∂shell E I = ∫⁻ r in I, Fm F r := by
  have h1 : Measurable fun p : ℝ × Dir E => F (p.1 • (p.2 : E)) := hF.comp (by fun_prop)
  rw [shell, lintegral_map hF (by fun_prop), lintegral_prod _ h1.aemeasurable]
  rfl

/-- The law of the length after one step from the shell `a ≤ |x| ≤ b` dominates the uniform law on `I`. -/
def Rad (T : Kernel E E) (a b : ℝ) (I : Set ℝ) (ε : ℝ≥0∞) : Prop :=
  ∀ x, a ≤ ‖x‖ → ‖x‖ ≤ b → ∀ H : ℝ → ℝ≥0∞, Measurable H → ε * ∫⁻ r in I, H r ≤ ∫⁻ y, H ‖y‖ ∂T x

/-- One step from a uniform direction. -/
theorem rad_step [Nontrivial E] (hT : Equi T) {a b : ℝ} (a0 : 0 ≤ a) {I : Set ℝ} {ε : ℝ≥0∞} (h : Rad T a b I ε) {F : E → ℝ≥0∞} (hF : Measurable F) {ρ : ℝ}
    (h1 : a ≤ ρ) (h2 : ρ ≤ b) : ε * ∫⁻ y, F y ∂shell E I ≤ Fm (fun x => ∫⁻ y, F y ∂T x) ρ := by
  -- the law after the step is invariant under rotations
  let lam : Measure E := ((unif E).map fun v : Dir E => ρ • (v : E)).bind T
  have mv : Measurable fun v : Dir E => ρ • (v : E) := by fun_prop
  haveI : IsProbabilityMeasure ((unif E).map fun v : Dir E => ρ • (v : E)) := (Measure.isProbabilityMeasure_map_iff mv.aemeasurable).mpr inferInstance
  haveI : IsFiniteMeasure lam := inferInstanceAs (IsFiniteMeasure (T ∘ₘ ((unif E).map fun v : Dir E => ρ • (v : E))))
  have hl : ∀ {G : E → ℝ≥0∞}, Measurable G → ∫⁻ y, G y ∂lam = ∫⁻ v : Dir E, ∫⁻ y, G y ∂T (ρ • (v : E)) ∂unif E := fun {G} hG => by
    change ∫⁻ y, G y ∂(((unif E).map fun v : Dir E => ρ • (v : E)).bind T) = _
    rw [Measure.lintegral_bind T.measurable.aemeasurable hG.aemeasurable, lintegral_map hG.lintegral_kernel mv]
  have inv : ∀ g : E ≃ₗᵢ[ℝ] E, lam.map g = lam := fun g => by
    refine Measure.ext_of_lintegral _ fun G hG => ?_
    have mg := g.continuous.measurable
    have mGg : Measurable fun y => G (g y) := hG.comp mg
    rw [lintegral_map hG mg, hl mGg, hl hG]
    have mr : Measurable (rotD g : Dir E → Dir E) := (g.continuous.comp continuous_subtype_val).measurable.subtype_mk
    have m1 : Measurable fun v : Dir E => ∫⁻ y, G y ∂T (ρ • (v : E)) := hG.lintegral_kernel.comp mv
    conv_rhs => rw [← unif_rot g, lintegral_map m1 mr]
    refine lintegral_congr fun v => ?_
    rw [← equi_lint hT g _ hG, map_smul]; rfl
  have mm := meas_Fm hF
  have m2 : Measurable fun y : E => Fm F ‖y‖ := mm.comp measurable_norm
  change _ ≤ ∫⁻ v : Dir E, ∫⁻ y, F y ∂T (ρ • (v : E)) ∂unif E
  rw [← hl hF, iso_all inv hF]
  change _ ≤ ∫⁻ y, Fm F ‖y‖ ∂lam
  rw [hl m2, lint_shell I hF]
  obtain ⟨m, hm⟩ : ∃ m, m = ε * ∫⁻ r in I, Fm F r := ⟨_, rfl⟩
  have nv : ∀ v : Dir E, ‖ρ • (v : E)‖ = ρ := fun v => by rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (a0.trans h1)]
  have low : ∀ v : Dir E, m ≤ ∫⁻ y, Fm F ‖y‖ ∂T (ρ • (v : E)) := fun v => by
    rw [hm]; exact h _ (by rw [nv]; exact h1) (by rw [nv]; exact h2) _ mm
  rw [← hm]
  calc m = ∫⁻ _ : Dir E, m ∂unif E := by rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := lintegral_mono low

/-- Five steps from a shell. -/
theorem minor5 (hD : 3 ≤ Module.finrank ℝ E) (hT : Equi T) {c : ℝ≥0∞} (ct : c ≠ ⊤)
    (hc : ∀ c₁ c₂ : ℝ, |c₁| ≤ 1 / 10 → |c₂| ≤ 1 / 10 → ∀ G : ℝ → ℝ≥0∞, Measurable G →
      c * ∫⁻ τ, mid.indicator G τ ∂cosLaw (Module.finrank ℝ E) ≤ ∫⁻ t, G (c₂ * c₁ + √(1 - c₂ ^ 2) * √(1 - c₁ ^ 2) * t) ∂cosLaw (Module.finrank ℝ E - 1))
    {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ} (a0 : 0 < a₀) (a1 : 0 < a₁) (a2 : 0 < a₂) (a3 : 0 < a₃) (a4 : 0 < a₄) {p₁ p₂ p₃ p₄ ε : ℝ≥0∞}
    (h1 : Ang T a₀ b₀ a₁ b₁ p₁) (h2 : Ang T a₁ b₁ a₂ b₂ p₂) (h3 : Ang T a₂ b₂ a₃ b₃ p₃) (h4 : Ang T a₃ b₃ a₄ b₄ p₄) {I : Set ℝ}
    (h5 : Rad T a₄ b₄ I ε) {x : E} (x1 : a₀ ≤ ‖x‖) (x2 : ‖x‖ ≤ b₀) :
    (c * (p₁ * (p₂ * (c * (ENNReal.ofReal (1 / 10) * (p₃ * (p₄ * ε))))))) • shell E I ≤ (T ^ 5) x := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  obtain ⟨F, hFd⟩ : ∃ F : E → ℝ≥0∞, F = A.indicator 1 := ⟨_, rfl⟩
  have hF : Measurable F := by rw [hFd]; exact measurable_one.indicator hA
  have eA : ∀ μ : Measure E, μ A = ∫⁻ y, F y ∂μ := fun μ => by rw [hFd, lintegral_indicator_one hA]
  rw [eA, eA]
  have n0 : 0 < ‖x‖ := lt_of_lt_of_le a0 x1
  obtain ⟨e, he⟩ : ∃ e, e = ‖x‖⁻¹ • x := ⟨_, rfl⟩
  have ne : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']
  have xe : x = ‖x‖ • e := by rw [he, smul_smul, mul_inv_cancel₀ n0.ne', one_smul]
  have mG : Measurable fun y => ∫⁻ z, F z ∂T y := hF.lintegral_kernel
  have key := ang4 hD hT ct hc ne n0 (b₁ := b₁) (b₂ := b₂) (b₃ := b₃) (b₄ := b₄) a1 a2 a3 a4 mG
  rw [← xe] at key
  have pw : ∫⁻ y, F y ∂(T ^ 5) x = ∫⁻ y₁, ∫⁻ y₂, ∫⁻ y₃, ∫⁻ y₄, ∫⁻ y₅, F y₅ ∂T y₄ ∂T y₃ ∂T y₂ ∂T y₁ ∂T x := by
    have st : ∀ (n : ℕ) (x : E) {G : E → ℝ≥0∞}, Measurable G → ∫⁻ y, G y ∂(T ^ (n + 1)) x = ∫⁻ y, ∫⁻ z, G z ∂T y ∂(T ^ n) x := fun n x G hG => by
      rw [BiasHarris.pow_apply', Measure.lintegral_bind T.measurable.aemeasurable hG.aemeasurable]
    have m1 := hF.lintegral_kernel (κ := T)
    have m2 := m1.lintegral_kernel (κ := T)
    have m3 := m2.lintegral_kernel (κ := T)
    have m4 := m3.lintegral_kernel (κ := T)
    have m5 := m4.lintegral_kernel (κ := T)
    rw [st 4 x hF, st 3 x m1, st 2 x m2, st 1 x m3, st 0 x m4, pow_zero]
    change ∫⁻ y, _ ∂(Kernel.id x) = _
    rw [Kernel.id_apply, lintegral_dirac' _ m5]
  rw [pw]
  refine le_trans ?_ key
  have mFm := meas_Fm mG
  -- the innermost factor
  have s1 : ∀ ρ, a₂ ≤ ρ → ρ ≤ b₂ → p₃ * (p₄ * (ε * ∫⁻ y, F y ∂shell E I)) ≤ Kap T a₃ b₃ a₄ b₄ (Fm fun y => ∫⁻ z, F z ∂T y) (ρ • e) := fun ρ r1 r2 => by
    have nr : ‖ρ • e‖ = ρ := by rw [norm_smul, ne, mul_one, Real.norm_of_nonneg (a2.le.trans r1)]
    exact Kap_low h3 h4 mFm (fun σ s1 s2 => rad_step hT a4.le h5 hF s1 s2) (by rw [nr]; exact r1) (by rw [nr]; exact r2)
  have mK : Measurable fun ρ => c * (ENNReal.ofReal (1 / 10) * Kap T a₃ b₃ a₄ b₄ (Fm fun y => ∫⁻ z, F z ∂T y) (ρ • e)) :=
    (((meas_Kap mFm).comp (g := Kap T a₃ b₃ a₄ b₄ (Fm fun y => ∫⁻ z, F z ∂T y)) (f := fun ρ : ℝ => ρ • e) (by fun_prop)).const_mul _).const_mul _
  have s2 := Kap_low h1 h2 mK (m := c * (ENNReal.ofReal (1 / 10) * (p₃ * (p₄ * (ε * ∫⁻ y, F y ∂shell E I)))))
    (fun ρ r1 r2 => mul_le_mul' le_rfl (mul_le_mul' le_rfl (s1 ρ r1 r2))) x1 x2
  calc c * (p₁ * (p₂ * (c * (ENNReal.ofReal (1 / 10) * (p₃ * (p₄ * ε)))))) * ∫⁻ y, F y ∂shell E I =
      c * (p₁ * (p₂ * (c * (ENNReal.ofReal (1 / 10) * (p₃ * (p₄ * (ε * ∫⁻ y, F y ∂shell E I))))))) := by ring
    _ ≤ _ := mul_le_mul' le_rfl s2

/-- The kernel reaches the shell `a₀ ≤ |x| ≤ b₀` in `n` steps, and five more steps give a Doeblin condition. -/
theorem minor {n : ℕ} {R a₀ b₀ : ℝ} {p₀ : ℝ≥0∞} (h0 : ∀ x : E, ‖x‖ ≤ R → p₀ ≤ (T ^ n) x {y | a₀ ≤ ‖y‖ ∧ ‖y‖ ≤ b₀}) {η : Measure E}
    (h5 : ∀ x : E, a₀ ≤ ‖x‖ → ‖x‖ ≤ b₀ → η ≤ (T ^ 5) x) (x : E) (hx : ‖x‖ ≤ R) : p₀ • η ≤ (T ^ (5 + n)) x := by
  refine Measure.le_iff.mpr fun A hA => ?_
  have mB : MeasurableSet {y : E | a₀ ≤ ‖y‖ ∧ ‖y‖ ≤ b₀} := (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  rw [BiasHarris.pow_add_apply, Measure.smul_apply, smul_eq_mul, Measure.bind_apply hA (T ^ 5).measurable.aemeasurable]
  calc p₀ * η A ≤ (T ^ n) x {y | a₀ ≤ ‖y‖ ∧ ‖y‖ ≤ b₀} * η A := mul_le_mul' (h0 x hx) le_rfl
    _ = ∫⁻ _ in {y : E | a₀ ≤ ‖y‖ ∧ ‖y‖ ≤ b₀}, η A ∂(T ^ n) x := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ y in {y : E | a₀ ≤ ‖y‖ ∧ ‖y‖ ≤ b₀}, (T ^ 5) y A ∂(T ^ n) x := setLIntegral_mono' mB fun y hy => h5 y hy.1 hy.2 A
    _ ≤ _ := setLIntegral_le_lintegral _ _

end RTS.BiasMinor
