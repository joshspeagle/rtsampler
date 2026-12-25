import RTS.HighDim.Recurrence.ReturnAfterPeriod
import RTS.HighDim.Recurrence.RadialShell
import RTS.HighDim.Recurrence.RadialRecurrence

/-!
# The radial motion in orbital units (paper: `res:recurrence`)

For `L(x) = D γ(|x|²/D) + c` the deviation `Y = |x|²/D - ρ₀` and `Q = x·u/√D` solve, in the time `θ = t/√D`, the equations of
`LargeCenter.Sol` with `h(y) = 2γ'(ρ₀+y)(ρ₀+y)` and `k(y) = 2γ'(ρ₀+y)`. `loc` gives the expansion of the coefficients for `γ'`
three times differentiable at `ρ₀`, with the frequency `w² = 4 (γ'(ρ₀) + ρ₀ γ''(ρ₀))`. `pointwise` transfers the bounds of
`LargeReturn.returns` to every start.
-/

open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace Topology

namespace RTS.LargeRadialLocal

open Sampler FlowMap GaussianStart LargePeriod LargeShell LargeCenter LargeReturn LargeRecurrence

/-! ### The expansion of the coefficients -/

theorem step {f f' : ℝ → ℝ} {r C : ℝ} {n : ℕ} (hC : 0 ≤ C) (hd : ∀ y, |y| ≤ r → HasDerivAt f (f' y) y)
    (hb : ∀ y, |y| ≤ r → |f' y| ≤ C * |y| ^ n) (h0 : f 0 = 0) (y : ℝ) (hy : |y| ≤ r) : |f y| ≤ C * |y| ^ (n + 1) := by
  have sm : ∀ t ∈ uIcc 0 y, |t| ≤ |y| := fun t ht => by
    rcases le_total 0 y with l | l
    · rw [uIcc_of_le l] at ht; rw [abs_of_nonneg ht.1, abs_of_nonneg l]; exact ht.2
    · rw [uIcc_of_ge l] at ht; rw [abs_of_nonpos ht.2, abs_of_nonpos l]; linarith [ht.1]
  have key := (convex_uIcc 0 y).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := C * |y| ^ n)
    (fun t ht => (hd t ((sm t ht).trans hy)).hasDerivWithinAt) (fun t ht => by
      rw [Real.norm_eq_abs]
      refine (hb t ((sm t ht).trans hy)).trans ?_
      have := pow_le_pow_left₀ (abs_nonneg t) (sm t ht) n
      gcongr) left_mem_uIcc right_mem_uIcc
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at key
  rw [pow_succ, ← mul_assoc]; exact key

/-- The second-order expansion with a cubic remainder. -/
theorem taylor3 {F : ℝ → ℝ} {x : ℝ} (hF : ContDiffAt ℝ 3 F x) : ∃ C ≥ 0, ∃ r > 0, ∀ y, |y| ≤ r →
    |F (x + y) - F x - deriv F x * y - deriv (deriv F) x / 2 * y ^ 2| ≤ C * |y| ^ 3 := by
  have dd : ∀ {G : ℝ → ℝ} {n m : ℕ}, ContDiffAt ℝ n G x → m + 1 = n → ContDiffAt ℝ m (deriv G) x := fun {G n m} hG h => by
    have h1 : ContDiffAt ℝ m (fderiv ℝ G) x := hG.fderiv_right (by exact_mod_cast h.le)
    have h2 := h1.clm_apply (contDiffAt_const (c := (1 : ℝ)))
    exact h2
  have hF' : ContDiffAt ℝ (3 : ℕ) F x := hF
  have h1 : ContDiffAt ℝ (2 : ℕ) (deriv F) x := dd hF' rfl
  have h2 : ContDiffAt ℝ (1 : ℕ) (deriv (deriv F)) x := dd h1 rfl
  obtain ⟨K, t, ht, hK⟩ := (show ContDiffAt ℝ 1 (deriv (deriv F)) x from h2).exists_lipschitzOnWith
  have e1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y :=
    (hF'.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have e2 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (deriv F) y :=
    (h1.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  obtain ⟨e, e0, he⟩ := Metric.eventually_nhds_iff.mp (e1.and (e2.and ht))
  have ball : ∀ y, |y| ≤ e / 2 → dist (x + y) x < e := fun y hy => by rw [Real.dist_eq, add_sub_cancel_left]; linarith
  have sh : ∀ y : ℝ, HasDerivAt (fun y => x + y) 1 y := fun y => (hasDerivAt_id' y).const_add x
  have s1 := step (f := fun y => deriv F (x + y) - deriv F x - deriv (deriv F) x * y)
    (f' := fun y => deriv (deriv F) (x + y) - deriv (deriv F) x) (r := e / 2) (C := K) (n := 1) K.2 (fun y hy => by
      have a := (he (ball y hy)).2.1.hasDerivAt.comp y (sh y)
      refine ((a.sub_const _).sub ((hasDerivAt_id' y).const_mul (deriv (deriv F) x))).congr_deriv (by ring)) (fun y hy => by
      have := hK.dist_le_mul _ (he (ball y hy)).2.2 x (mem_of_mem_nhds ht)
      rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at this
      rwa [pow_one]) (by simp)
  have s0 := step (f := fun y => F (x + y) - F x - deriv F x * y - deriv (deriv F) x / 2 * y ^ 2)
    (f' := fun y => deriv F (x + y) - deriv F x - deriv (deriv F) x * y) (r := e / 2) (C := K) (n := 2) K.2 (fun y hy => by
      have a := (he (ball y hy)).1.hasDerivAt.comp y (sh y)
      refine (((a.sub_const _).sub ((hasDerivAt_id' y).const_mul (deriv F x))).sub
        ((hasDerivAt_pow 2 y).const_mul (deriv (deriv F) x / 2))).congr_deriv (by push_cast; ring)) s1 (by simp)
  exact ⟨K, K.2, e / 2, by positivity, s0⟩

variable {γ γ' : ℝ → ℝ} {ρ₀ : ℝ}

/-- The frequency of the radial motion at the circular orbit, `w² = 4 (γ'(ρ₀) + ρ₀ γ''(ρ₀))`. -/
noncomputable def ww (γ' : ℝ → ℝ) (ρ₀ : ℝ) : ℝ := √(4 * (γ' ρ₀ + ρ₀ * deriv γ' ρ₀))

theorem ww_pos (h : Shell γ γ' ρ₀) : 0 < ww γ' ρ₀ ∧ ww γ' ρ₀ ^ 2 = 4 * (γ' ρ₀ + ρ₀ * deriv γ' ρ₀) := by
  have p := h.pos
  have d : 0 ≤ deriv γ' ρ₀ := by
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds p)]; exact h.mono.derivWithin_nonneg
  have c : 0 < γ' ρ₀ := by rw [h.crit']; positivity
  have : 0 < 4 * (γ' ρ₀ + ρ₀ * deriv γ' ρ₀) := by positivity
  exact ⟨sqrt_pos.mpr this, sq_sqrt this.le⟩

theorem loc (h : Shell γ γ' ρ₀) (hc : ContDiffAt ℝ 3 γ' ρ₀) : ∃ b₂ C₃ r₀, Loc (fun y => 2 * γ' (ρ₀ + y) * (ρ₀ + y))
    (fun y => 2 * γ' (ρ₀ + y)) (ww γ' ρ₀) b₂ (2 * γ' ρ₀) C₃ r₀ := by
  obtain ⟨w0, w2⟩ := ww_pos h
  have hF : ContDiffAt ℝ 3 (fun ρ => 2 * γ' ρ * ρ) ρ₀ := (contDiffAt_const.mul hc).mul contDiffAt_id
  have dF : deriv (fun ρ => 2 * γ' ρ * ρ) ρ₀ = ww γ' ρ₀ ^ 2 / 2 := by
    have d1 := (hc.differentiableAt (by norm_num)).hasDerivAt
    have := ((d1.const_mul 2).mul (hasDerivAt_id' ρ₀)).deriv
    rw [w2]; refine this.trans ?_; ring
  obtain ⟨C, C0, r, r0, hC⟩ := taylor3 hF
  obtain ⟨K, t, ht, hK⟩ := (hc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).exists_lipschitzOnWith
  obtain ⟨e, e0, he⟩ := Metric.mem_nhds_iff.mp ht
  have hcr := h.crit
  refine ⟨deriv (deriv fun ρ => 2 * γ' ρ * ρ) ρ₀ / 2, max C (2 * K), min r (e / 2), w0, by positivity, le_max_of_le_left C0,
    fun y hy => ?_, fun y hy => ?_⟩
  · have := hC y (hy.trans (min_le_left _ _))
    rw [dF] at this
    rw [show 2 * γ' ρ₀ * ρ₀ = 1 by linarith] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hy2 := hy.trans (min_le_right _ _)
    have := hK.dist_le_mul (ρ₀ + y)
      (he (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]; linarith)) ρ₀ (mem_of_mem_nhds ht)
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at this
    rw [← mul_sub, abs_mul, abs_two]
    calc 2 * |γ' (ρ₀ + y) - γ' ρ₀| ≤ 2 * (K * |y|) := by gcongr
      _ = 2 * K * |y| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

/-! ### The motion of the target -/

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The flow of the target at the arc `√D θ`. -/
noncomputable def ft (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (γ' : ℝ → ℝ) (θ : ℝ) :
    Phase E → Phase E := fE E (gD' γ' (Module.finrank ℝ E)) (√(Module.finrank ℝ E) * θ)

/-- `Y = |x|²/D - ρ₀` and `Q = x·u/√D`. -/
noncomputable def yy (ρ₀ : ℝ) (z : Phase E) : ℝ := ‖z.1‖ ^ 2 / Module.finrank ℝ E - ρ₀
noncomputable def qs (z : Phase E) : ℝ := ⟪z.1, (z.2 : E)⟫ / √(Module.finrank ℝ E)

theorem ft_zero (h : Shell γ γ' ρ₀) (z : Phase E) : ft E γ' 0 z = z := by
  rw [ft, mul_zero]; exact fl_zero (h.lipD _) z

theorem sol (h : Shell γ γ' ρ₀) (hD : 2 ≤ Module.finrank ℝ E) (z : Phase E) :
    Sol (fun y => 2 * γ' (ρ₀ + y) * (ρ₀ + y)) (fun y => 2 * γ' (ρ₀ + y)) (1 / (Module.finrank ℝ E - 1))
      (fun θ => yy ρ₀ (ft E γ' θ z)) (fun θ => qs (ft E γ' θ z)) := by
  have hD' : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by linarith
  have s0 : 0 < √(Module.finrank ℝ E : ℝ) := sqrt_pos.mpr D0
  have s2 : √(Module.finrank ℝ E : ℝ) ^ 2 = Module.finrank ℝ E := sq_sqrt D0.le
  have lin : ∀ θ : ℝ, HasDerivAt (fun θ => √(Module.finrank ℝ E : ℝ) * θ) √(Module.finrank ℝ E) θ := fun θ => by
    simpa using (hasDerivAt_id' θ).const_mul √(Module.finrank ℝ E : ℝ)
  have d := fun θ => fl_deriv (E := E) (c := (cod E : ℝ)⁻¹) (h.deriv D0 0) (h.lipD _) z (√(Module.finrank ℝ E) * θ)
  constructor
  · intro θ
    have := (((d θ).1.comp θ (lin θ)).div_const (Module.finrank ℝ E : ℝ)).sub_const ρ₀
    refine this.congr_deriv ?_
    have e : ∀ q r D : ℝ, 0 < r → r ^ 2 = D → 2 * q * r / D = 2 * (q / r) := fun q r D hr h => by rw [← h]; field_simp
    exact e _ _ _ s0 s2
  · intro θ
    have := ((d θ).2.comp θ (lin θ)).div_const √(Module.finrank ℝ E : ℝ)
    refine this.congr_deriv ?_
    rw [mul_div_cancel_right₀ _ s0.ne']
    have cE : (cod E : ℝ) = Module.finrank ℝ E - 1 := by unfold cod; rw [Nat.cast_sub (by omega)]; simp
    have e : ∀ G R q D : ℝ, D ≠ 0 → D - 1 ≠ 0 → 1 - 2 * (D - 1)⁻¹ * G * (R - q ^ 2) =
        1 - (1 + 1 / (D - 1)) * (2 * G * (R / D) - 2 * G * (q ^ 2 / D)) := fun G R q D h1 h2 => by field_simp; ring
    change acq (cod E : ℝ)⁻¹ (gD' γ' (Module.finrank ℝ E)) (ft E γ' θ z) = _
    generalize ft E γ' θ z = zt
    have h1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by linarith
    simp only [acq, yy, qs, gD', add_sub_cancel, div_pow, s2, cE]
    exact e _ _ _ _ D0.ne' h1

theorem yy_bound (h : Shell γ γ' ρ₀) (hD : 2 ≤ Module.finrank ℝ E) (z : Phase E) (θ : ℝ) :
    |yy ρ₀ (ft E γ' θ z)| ≤ 3 * ρ₀ + 2 * |yy ρ₀ z| + 2 * θ ^ 2 := by
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have p := h.pos
  have b := norm_flow_le
    (RTS.FlowInvariance.lip_smul (cod E : ℝ)⁻¹ (RTS.FlowRadial.lip_rs (E := E) (h.lipD (Module.finrank ℝ E))))
    (√(Module.finrank ℝ E) * θ) z
  have b2 : ‖(ft E γ' θ z).1‖ ^ 2 ≤ 2 * ‖z.1‖ ^ 2 + 2 * (Module.finrank ℝ E * θ ^ 2) := by
    have h1 : ‖(ft E γ' θ z).1‖ ^ 2 ≤ (‖z.1‖ + |√(Module.finrank ℝ E) * θ|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) b 2
    have h2 : |√(Module.finrank ℝ E : ℝ) * θ| ^ 2 = Module.finrank ℝ E * θ ^ 2 := by rw [sq_abs, mul_pow, sq_sqrt D0.le]
    nlinarith [sq_nonneg (‖z.1‖ - |√(Module.finrank ℝ E : ℝ) * θ|)]
  have b3 : ‖(ft E γ' θ z).1‖ ^ 2 / Module.finrank ℝ E ≤ 2 * (‖z.1‖ ^ 2 / Module.finrank ℝ E) + 2 * θ ^ 2 := by
    rw [div_le_iff₀ D0]
    have : (2 * (‖z.1‖ ^ 2 / Module.finrank ℝ E) + 2 * θ ^ 2) * Module.finrank ℝ E =
        2 * ‖z.1‖ ^ 2 + 2 * (Module.finrank ℝ E * θ ^ 2) := by
      field_simp
    rw [this]; exact b2
  have b4 : 0 ≤ ‖(ft E γ' θ z).1‖ ^ 2 / (Module.finrank ℝ E : ℝ) := by positivity
  have b5 := le_abs_self (yy ρ₀ z)
  rw [yy, abs_le]
  constructor
  · have := abs_nonneg (yy ρ₀ z); nlinarith [sq_nonneg θ]
  · have : ‖z.1‖ ^ 2 / (Module.finrank ℝ E : ℝ) = yy ρ₀ z + ρ₀ := by rw [yy]; ring
    linarith

/-- **The motion from every start**, up to an arc of `Θ` orbital units. -/
theorem pointwise (h : Shell γ γ' ρ₀) (hc : ContDiffAt ℝ 3 γ' ρ₀) {Θ : ℝ} (hΘ : 2 * π / ww γ' ρ₀ ≤ Θ) : ∃ C > 0,
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E], 2 ≤ Module.finrank ℝ E → ∀ z : Phase E,
      (∀ θ ∈ Icc 0 Θ, |yy ρ₀ (ft E γ' θ z) - ly (ww γ' ρ₀) (yy ρ₀ z) (qs z) θ| ≤ C * (amp ρ₀ z ^ 2 + amp ρ₀ z ^ 3)) ∧
      |yy ρ₀ (ft E γ' (2 * π / ww γ' ρ₀) z) - yy ρ₀ z| ≤ C * (amp ρ₀ z ^ 3 + amp ρ₀ z ^ 4) := by
  obtain ⟨b₂, C₃, r₀, H⟩ := loc h hc
  obtain ⟨w0, -⟩ := ww_pos h
  have p := h.pos
  obtain ⟨C, C1, a₁, a0, R⟩ := returns H hΘ
  obtain ⟨w, hw⟩ : ∃ w, w = ww γ' ρ₀ := ⟨_, rfl⟩
  rw [← hw] at w0 hΘ R ⊢
  have T0 : 0 < 2 * π / w := by positivity
  obtain ⟨W, hW⟩ : ∃ W, W = 3 * ρ₀ + 2 * Θ ^ 2 + 3 + 2 / w := ⟨_, rfl⟩
  have W0 : 0 < W := by rw [hW]; positivity
  refine ⟨C + W / a₁ ^ 2 + W / a₁ ^ 3, by positivity, fun E _ _ _ hD z => ?_⟩
  have hD' : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have D1 : (0 : ℝ) < Module.finrank ℝ E - 1 := by linarith
  obtain ⟨A, hA⟩ : ∃ A, A = amp ρ₀ z := ⟨_, rfl⟩
  have hA' : A = |yy ρ₀ z| + |qs z| + 1 / √(Module.finrank ℝ E - 1) := by
    rw [hA, amp, qs, yy, abs_div, abs_of_nonneg (sqrt_nonneg (Module.finrank ℝ E : ℝ))]; rfl
  have n0 : 0 < 1 / √(Module.finrank ℝ E - 1 : ℝ) := by positivity
  have A0 : 0 < A := by rw [hA']; positivity
  have y0 : |yy ρ₀ z| ≤ A := by rw [hA']; linarith [abs_nonneg (qs z)]
  have q0 : |qs z| ≤ A := by rw [hA']; linarith [abs_nonneg (yy ρ₀ z)]
  have ν0 : 1 / ((Module.finrank ℝ E : ℝ) - 1) ≤ A ^ 2 := by
    have h1 : 1 / √(Module.finrank ℝ E - 1 : ℝ) ≤ A := by rw [hA']; linarith [abs_nonneg (yy ρ₀ z), abs_nonneg (qs z)]
    have h2 := pow_le_pow_left₀ n0.le h1 2
    rwa [div_pow, one_pow, sq_sqrt D1.le] at h2
  rw [← hA]
  have p1 : 0 ≤ W / a₁ ^ 2 := by positivity
  have p2 : 0 ≤ W / a₁ ^ 3 := by positivity
  have C0 : 0 ≤ C := by linarith
  rcases le_or_gt A a₁ with hs | hs
  · obtain ⟨r1, r2⟩ := R (1 / (Module.finrank ℝ E - 1)) A _ _ (by positivity) A0 hs ν0 (sol h hD z)
      (by rw [ft_zero h]; exact y0) (by rw [ft_zero h]; exact q0)
    rw [ft_zero h] at r2
    simp only [ft_zero h] at r1
    refine ⟨fun θ hθ => (r1 θ hθ).trans ?_, r2.trans ?_⟩
    · exact mul_le_mul (by linarith) (by linarith [pow_pos A0 3]) (by positivity) (by positivity)
    · exact mul_le_mul (by linarith) (by linarith [pow_pos A0 4]) (by positivity) (by positivity)
  · have big : ∀ n : ℕ, 1 ≤ A ^ n / a₁ ^ n := fun n => by
      rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ a0.le hs.le n
    have crude : ∀ θ ∈ Icc 0 Θ, |yy ρ₀ (ft E γ' θ z)| ≤ 3 * ρ₀ + 2 * Θ ^ 2 + 2 * A := fun θ hθ => by
      have := yy_bound h hD z θ
      have h2 : θ ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ hθ.1 hθ.2 2
      linarith
    constructor
    · intro θ hθ
      have l : |ly w (yy ρ₀ z) (qs z) θ| ≤ (1 + 2 / w) * A := by
        have pr : ∀ {p q B : ℝ}, |p| ≤ B → |q| ≤ 1 → |p * q| ≤ B := fun {p q B} hp hq => by
          rw [abs_mul]; exact (mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)).trans (by rw [mul_one])
        have u1 : |2 / w * qs z| ≤ 2 / w * A := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / w)]; exact mul_le_mul_of_nonneg_left q0 (by positivity)
        refine ((abs_add_le _ _).trans (add_le_add (pr y0 (abs_cos_le_one _)) (pr u1 (abs_sin_le_one _)))).trans (by linarith)
      have t : |yy ρ₀ (ft E γ' θ z) - ly w (yy ρ₀ z) (qs z) θ| ≤ W * (1 + A) := by
        refine (abs_sub _ _).trans ?_
        have := crude θ hθ
        have h3 : 0 < 2 / w := by positivity
        rw [hW]; nlinarith [mul_pos p A0, mul_nonneg (sq_nonneg Θ) A0.le]
      have h4 : W * (1 + A) ≤ W / a₁ ^ 2 * (A ^ 2 + A ^ 3) := by
        have := mul_le_mul_of_nonneg_left (big 2) (by positivity : 0 ≤ W * (1 + A))
        calc W * (1 + A) = W * (1 + A) * 1 := (mul_one _).symm
          _ ≤ W * (1 + A) * (A ^ 2 / a₁ ^ 2) := this
          _ = _ := by ring
      refine (t.trans h4).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · have t : |yy ρ₀ (ft E γ' (2 * π / w) z) - yy ρ₀ z| ≤ W * (1 + A) := by
        refine (abs_sub _ _).trans ?_
        have := crude (2 * π / w) ⟨T0.le, hΘ⟩
        have h3 : 0 < 2 / w := by positivity
        rw [hW]; nlinarith [mul_pos p A0, mul_nonneg (sq_nonneg Θ) A0.le, mul_pos h3 A0]
      have h4 : W * (1 + A) ≤ W / a₁ ^ 3 * (A ^ 3 + A ^ 4) := by
        have := mul_le_mul_of_nonneg_left (big 3) (by positivity : 0 ≤ W * (1 + A))
        calc W * (1 + A) = W * (1 + A) * 1 := (mul_one _).symm
          _ ≤ W * (1 + A) * (A ^ 3 / a₁ ^ 3) := this
          _ = _ := by ring
      refine (t.trans h4).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end

end RTS.LargeRadialLocal
