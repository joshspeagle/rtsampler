import Mathlib

/-!
# Differential equations: linear equations, nearby initial values, and derivatives in the initial value

For `z' = F z` with `F` continuously differentiable on a finite-dimensional space:
a solution on `[0, T]` persists for nearby initial values (`exists_near`), and along a curve of initial values the
solution is differentiable in the parameter, with a derivative that solves the variational equation
`w' = DF(z) w` (`hasDerivWithinAt_initial`). Linear equations have global solutions (`linear_exists`).
-/

open Set Filter Topology Metric MeasureTheory
open scoped NNReal

namespace RTS.FlowDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Linear equations -/

/-- Terms of the Dyson series of `w' = A(t) w`, `w 0 = v`. -/
noncomputable def dyson (A : ℝ → V →L[ℝ] V) (v : V) : ℕ → ℝ → V
  | 0 => fun _ => v
  | n + 1 => fun t => ∫ s in (0 : ℝ)..t, A s (dyson A v n s)

section linear

variable [CompleteSpace V] {A : ℝ → V →L[ℝ] V} (hA : Continuous A) (v : V)
include hA

theorem dyson_cont (n : ℕ) : Continuous (dyson A v n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact intervalIntegral.continuous_primitive (fun a b => (hA.clm_apply ih).intervalIntegrable a b) 0

theorem dyson_deriv (n : ℕ) (t : ℝ) : HasDerivAt (dyson A v (n + 1)) (A t (dyson A v n t)) t := by
  have c := hA.clm_apply (dyson_cont hA v n)
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _)
    c.continuousAt

theorem dyson_bound {K T : ℝ} (hK : ∀ s, |s| ≤ T → ‖A s‖ ≤ K) (n : ℕ) {t : ℝ} (ht : |t| ≤ T) :
    ‖dyson A v n t‖ ≤ ‖v‖ * (K * |t|) ^ n / n.factorial := by
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hK t ht)
  induction n generalizing t with
  | zero => simp [dyson]
  | succ n ih =>
    have c := hA.clm_apply (dyson_cont hA v n)
    have h1 : ∀ s ∈ uIoc 0 t, ‖A s (dyson A v n s)‖ ≤ ‖v‖ * K ^ (n + 1) / n.factorial * |s - 0| ^ n := fun s hs => by
      have hs' : |s| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      refine (mul_le_mul (hK s (hs'.trans ht)) (ih (hs'.trans ht)) (norm_nonneg _) K0).trans (le_of_eq ?_)
      rw [sub_zero, mul_pow]; ring
    calc ‖dyson A v (n + 1) t‖ ≤ ∫ s in uIoc 0 t, ‖A s (dyson A v n s)‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ s in uIoc 0 t, ‖v‖ * K ^ (n + 1) / n.factorial * |s - 0| ^ n := by
          refine setIntegral_mono_on ?_ ?_ measurableSet_uIoc h1
          · exact (c.norm.intervalIntegrable 0 t).def'
          · have : Continuous fun s : ℝ => ‖v‖ * K ^ (n + 1) / n.factorial * |s - 0| ^ n := by fun_prop
            exact (this.intervalIntegrable 0 t).def'
      _ = _ := by
          rw [integral_const_mul, integral_pow_abs_sub_uIoc, sub_zero, Nat.factorial_succ]
          push_cast; field_simp; ring

/-- **Linear equations have global solutions.** -/
theorem linear_exists : ∃ w : ℝ → V, w 0 = v ∧ ∀ t, HasDerivAt w (A t (w t)) t := by
  refine ⟨fun t => ∑' n, dyson A v n t, ?_, fun t => ?_⟩
  · beta_reduce
    rw [tsum_eq_single 0]
    · rfl
    · intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      exact intervalIntegral.integral_same
  let T := |t| + 1
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hA.continuousOn
  have hK : ∀ s, |s| ≤ T → ‖A s‖ ≤ K := fun s hs => hK s (abs_le.mp hs)
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hK t (by simp [T]))
  let u : ℕ → ℝ := fun n => K * (‖v‖ * ((K * T) ^ (n - 1) / (n - 1).factorial))
  have hu : Summable u := by
    refine (summable_nat_add_iff 1).mp ?_
    simpa [u] using (((Real.summable_pow_div_factorial (K * T)).mul_left ‖v‖).mul_left K)
  let g' : ℕ → ℝ → V := fun n s => match n with
    | 0 => 0
    | n + 1 => A s (dyson A v n s)
  have T0 : 0 ≤ T := by positivity
  have b : ∀ n s, |s| ≤ T → ‖dyson A v n s‖ ≤ ‖v‖ * ((K * T) ^ n / n.factorial) := fun n s hs => by
    refine (dyson_bound hA v hK n hs).trans ?_
    rw [mul_div_assoc]; gcongr
  have hs : ∀ s, |s| ≤ T → Summable fun n => dyson A v n s := fun s hs =>
    Summable.of_norm_bounded ((Real.summable_pow_div_factorial (K * T)).mul_left ‖v‖) fun n => b n s hs
  have key := hasDerivAt_tsum_of_isPreconnected (g := dyson A v) (g' := g') hu (isOpen_Ioo (a := -T) (b := T))
    isPreconnected_Ioo (fun n s _ => by
      cases n with
      | zero => exact hasDerivAt_const s v
      | succ n => exact dyson_deriv hA v n s) (fun n s hs => by
      have hs' : |s| ≤ T := (abs_lt.mpr hs).le
      cases n with
      | zero => simp only [g', norm_zero, u]; positivity
      | succ n =>
        simp only [g', u, Nat.add_sub_cancel]
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hK s hs') (b n s hs') (norm_nonneg _) K0))
    (y₀ := 0) (by constructor <;> simp only [T] <;> linarith [abs_nonneg t]) (hs 0 (by simpa using T0))
    (y := t) (by constructor <;> simp only [T] <;> linarith [neg_abs_le t, le_abs_self t])
  refine key.congr_deriv ?_
  have ht : |t| ≤ T := by simp [T]
  have sg : Summable fun n => g' n t := by
    refine (summable_nat_add_iff 1).mp ?_
    exact (A t).summable (hs t ht)
  rw [sg.tsum_eq_zero_add]
  change (0 : V) + ∑' n, A t (dyson A v n t) = _
  rw [zero_add, ← (A t).map_tsum (hs t ht)]

end linear

/-! ### Bounded Lipschitz fields -/

/-- A bounded Lipschitz field has solutions on every interval. -/
theorem exists_bounded [CompleteSpace V] {G : V → V} {K L : ℝ≥0} (hl : LipschitzWith K G) (hb : ∀ z, ‖G z‖ ≤ L) (a : V)
    {t₀ t₁ : ℝ} (h0 : t₀ ≤ 0) (h1 : 0 ≤ t₁) :
    ∃ y : ℝ → V, y 0 = a ∧ ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt y (G (y t)) (Icc t₀ t₁) t := by
  have h : IsPicardLindelof (fun _ : ℝ => G) (tmin := t₀) (tmax := t₁) ⟨0, h0, h1⟩ a
      (L * Real.toNNReal (max t₁ (-t₀))) 0 L K := by
    refine IsPicardLindelof.of_time_independent (fun z _ => hb z) hl.lipschitzOnWith ?_
    simp only [sub_zero, zero_sub, NNReal.coe_mul, NNReal.coe_zero]
    rw [Real.coe_toNNReal _ (h1.trans (le_max_left _ _))]
  exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

theorem right_deriv {f : ℝ → V} {f' : V} {a b t : ℝ} (h : HasDerivWithinAt f f' (Icc a b) t) (ht : t ∈ Ico a b) :
    HasDerivWithinAt f f' (Ici t) t := h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- A continuously differentiable field, cut off outside a ball, is bounded and Lipschitz. -/
theorem cutoff [FiniteDimensional ℝ V] {F : V → V} (hF : ContDiff ℝ 1 F) {r : ℝ} (hr : 0 < r) :
    ∃ χ : V → ℝ, (∀ z, ‖z‖ ≤ r → χ z = 1) ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ ContDiff ℝ 1 χ ∧
      ∃ K L : ℝ≥0, LipschitzWith K (fun z => χ z • F z) ∧ ∀ z, ‖χ z • F z‖ ≤ L := by
  let f : ContDiffBump (0 : V) := ⟨r, r + 1, hr, by linarith⟩
  have cd : ContDiff ℝ 1 fun z => f z • F z := f.contDiff.smul hF
  have cs : HasCompactSupport fun z => f z • F z := f.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := cd.lipschitzWith_of_hasCompactSupport cs one_ne_zero
  obtain ⟨L, hL⟩ := cs.exists_bound_of_continuous cd.continuous
  refine ⟨f, fun z hz => f.one_of_mem_closedBall (by simpa using hz), fun z => ⟨f.nonneg, f.le_one⟩, f.contDiff,
      K, L.toNNReal, hK,
    fun z => (hL z).trans (Real.le_coe_toNNReal L)⟩

/-- **Nearby initial values.** A solution on `[0, T]` persists for all initial values near its own, inside one ball. -/
theorem exists_near [FiniteDimensional ℝ V] {F : V → V} (hF : ContDiff ℝ 1 F) {T : ℝ} (hT : 0 ≤ T) {z : ℝ → V}
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (F (z t)) (Icc 0 T) t) :
    ∃ δ > 0, ∃ ρ, ∀ a, ‖a - z 0‖ < δ → ∃ y : ℝ → V, y 0 = a ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt y (F (y t)) (Icc 0 T) t) ∧ ∀ t ∈ Icc 0 T, ‖y t‖ ≤ ρ := by
  have := FiniteDimensional.complete ℝ V
  have cz : ContinuousOn z (Icc 0 T) := fun t ht => (hz t ht).continuousWithinAt
  obtain ⟨r, hr⟩ := isCompact_Icc.exists_bound_of_continuousOn cz
  have r0 : 0 ≤ r := (norm_nonneg _).trans (hr 0 ⟨le_rfl, hT⟩)
  obtain ⟨χ, h1, -, -, K, L, hK, hL⟩ := cutoff hF (r := r + 1) (by linarith)
  refine ⟨Real.exp (-(K * T)), Real.exp_pos _, r + 1, fun a ha => ?_⟩
  obtain ⟨y, y0, hy⟩ := exists_bounded hK hL a le_rfl hT
  have cy : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht).continuousWithinAt
  have hz' : ∀ t ∈ Ico 0 T, HasDerivWithinAt z (χ (z t) • F (z t)) (Ici t) t := fun t ht => by
    rw [h1 (z t) ((hr t ⟨ht.1, ht.2.le⟩).trans (by linarith)), one_smul]
    exact right_deriv (hz t ⟨ht.1, ht.2.le⟩) ht
  have near := dist_le_of_trajectories_ODE (v := fun _ z => χ z • F z) (K := K) (fun _ => hK) cy
    (fun t ht => right_deriv (hy t ⟨ht.1, ht.2.le⟩) ht) cz hz' (δ := ‖a - z 0‖) (by rw [y0, dist_eq_norm])
  have b : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ r + 1 := fun t ht => by
    have h2 := near t ht
    rw [dist_eq_norm, sub_zero] at h2
    have h3 : ‖a - z 0‖ * Real.exp (K * t) ≤ 1 := by
      calc _ ≤ Real.exp (-(K * T)) * Real.exp (K * T) := by
            gcongr
            exact ht.2
        _ = 1 := by rw [← Real.exp_add]; simp
    have h4 := norm_le_norm_add_norm_sub' (y t) (z t)
    linarith [hr t ht]
  refine ⟨y, y0, fun t ht => ?_, b⟩
  have := hy t ht
  rwa [h1 (y t) (b t ht), one_smul] at this

/-! ### The derivative in the initial value -/

/-- **Variational equation.** `Z s` solves `z' = F z` on `[0, T]` for the parameters `s ∈ N`, inside one ball. If
the initial values have the derivative `v` at `s₀` and `w` solves `w' = DF(Z s₀) w` from `v`, then the derivative of
`s ↦ Z s t` at `s₀` is `w t`. -/
theorem hasDerivWithinAt_initial [ProperSpace V] {F : V → V} {F' : V → V →L[ℝ] V} (hF : ∀ z, HasFDerivAt F (F' z) z)
    (cF : Continuous F') {N : Set ℝ} {s₀ : ℝ} (hs : s₀ ∈ N) {T ρ : ℝ} {Z : ℝ → ℝ → V}
    (hρ : ∀ s ∈ N, ∀ t ∈ Icc 0 T, ‖Z s t‖ ≤ ρ)
    (hZ : ∀ s ∈ N, ∀ t ∈ Icc 0 T, HasDerivWithinAt (Z s) (F (Z s t)) (Icc 0 T) t) {v : V}
    (h0 : HasDerivWithinAt (fun s => Z s 0) v N s₀) {w : ℝ → V} (w0 : w 0 = v)
    (hw : ∀ t ∈ Icc 0 T, HasDerivWithinAt w (F' (Z s₀ t) (w t)) (Icc 0 T) t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => Z s t) (w t) N s₀ := by
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : V) ρ).exists_bound_of_continuousOn cF.continuousOn
  set M := |M0| + 1
  have M1 : 1 ≤ M := by simp [M]
  have hM : ∀ z, ‖z‖ ≤ ρ → ‖F' z‖ ≤ M := fun z hz =>
    (hM0 z (by simpa using hz)).trans ((le_abs_self _).trans (by simp [M]))
  have mB : ∀ {s}, s ∈ N → ∀ {t}, t ∈ Icc 0 T → Z s t ∈ closedBall (0 : V) ρ := fun hs _ ht => by simpa using hρ _ hs _ ht
  have T0 : 0 ≤ T := ht.1.trans ht.2
  -- growth of differences
  have gw : ∀ {f f' : ℝ → V} {a e : ℝ}, 0 ≤ a → 0 ≤ e → (∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t) → ‖f 0‖ ≤ a →
      (∀ t ∈ Ico 0 T, ‖f' t‖ ≤ M * ‖f t‖ + e) → ∀ t ∈ Icc 0 T, ‖f t‖ ≤ (a + e) * Real.exp (M * T) := by
    intro f f' a e ha he hf h0 hb t ht
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (fun t ht => (hf t ht).continuousWithinAt)
      (fun t ht => right_deriv (hf t ⟨ht.1, ht.2.le⟩) ht) h0 hb t ht
    rw [gronwallBound_of_K_ne_0 (by linarith : M ≠ 0), sub_zero] at h
    refine h.trans ?_
    have e1 : Real.exp (M * t) ≤ Real.exp (M * T) := Real.exp_le_exp.mpr (by nlinarith [ht.2])
    have e2 : e / M ≤ e := div_le_self he M1
    have e3 : 0 ≤ e / M := by positivity
    have e4 : 1 ≤ Real.exp (M * t) := Real.one_le_exp (by nlinarith [ht.1])
    nlinarith [Real.exp_pos (M * T), mul_le_mul e2 e1 (by positivity) he, mul_le_mul_of_nonneg_left e1 ha]
  have near : ∀ s ∈ N, ∀ t ∈ Icc 0 T, ‖Z s t - Z s₀ t‖ ≤ ‖Z s 0 - Z s₀ 0‖ * Real.exp (M * T) := fun s hsN t ht => by
    have := gw (f := fun t => Z s t - Z s₀ t) (e := 0) (norm_nonneg _) le_rfl
      (fun t ht => (hZ s hsN t ht).fun_sub (hZ s₀ hs t ht)) le_rfl (fun t ht => by
        rw [add_zero]
        exact (convex_closedBall (0 : V) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun z _ => (hF z).hasFDerivWithinAt) (fun z hz => hM z (by simpa using hz)) (mB hs ⟨ht.1, ht.2.le⟩)
          (mB hsN ⟨ht.1, ht.2.le⟩)) t ht
    simpa using this
  have uc := (isCompact_closedBall (0 : V) ρ).uniformContinuousOn_of_continuous cF.continuousOn
  rw [hasDerivWithinAt_iff_isLittleO] at h0 ⊢
  rw [Asymptotics.isLittleO_iff]
  intro η hη
  set X := Real.exp (M * T)
  have X0 : 0 < X := Real.exp_pos _
  -- smallness of the two errors
  set ε := η / (2 * X * (X * (‖v‖ + 1)))
  have ε0 : 0 < ε := by positivity
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuousOn_iff_le.mp uc ε ε0
  have a1 := Asymptotics.isLittleO_iff.mp h0 (c := min 1 (η / (2 * X))) (by positivity)
  have a2 : ∀ᶠ s in 𝓝[N] s₀, |s - s₀| < δ / (X * (‖v‖ + 1)) := by
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [Metric.ball_mem_nhds s₀ (show 0 < δ / (X * (‖v‖ + 1)) by positivity)] with s hs
    simpa [Real.dist_eq] using hs
  filter_upwards [a1, a2, self_mem_nhdsWithin] with s h1 h2 hsN
  rw [Real.norm_eq_abs] at h1 ⊢
  have i1 : ‖Z s 0 - Z s₀ 0‖ ≤ (‖v‖ + 1) * |s - s₀| := by
    have := norm_le_norm_add_norm_sub' (Z s 0 - Z s₀ 0) ((s - s₀) • v)
    have e1 : ‖(s - s₀) • v‖ = |s - s₀| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
    have e2 : min 1 (η / (2 * X)) * |s - s₀| ≤ 1 * |s - s₀| := by gcongr; exact min_le_left _ _
    linarith
  have i2 : ∀ t ∈ Icc 0 T, ‖Z s t - Z s₀ t‖ ≤ X * (‖v‖ + 1) * |s - s₀| := fun t ht =>
    (near s hsN t ht).trans (by nlinarith [i1])
  have i3 : ∀ t ∈ Icc 0 T, ‖Z s t - Z s₀ t‖ ≤ δ := fun t ht => (i2 t ht).trans (by
    rw [lt_div_iff₀ (by positivity)] at h2; linarith)
  have main := gw (f := fun t => Z s t - Z s₀ t - (s - s₀) • w t) (a := η / (2 * X) * |s - s₀|)
    (e := ε * (X * (‖v‖ + 1) * |s - s₀|)) (by positivity) (by positivity)
    (fun t ht => ((hZ s hsN t ht).fun_sub (hZ s₀ hs t ht)).fun_sub ((hw t ht).const_smul (s - s₀)))
    (by
      rw [w0]; refine h1.trans ?_
      gcongr; exact min_le_right _ _)
    (fun t ht => by
      have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
      have e : F (Z s t) - F (Z s₀ t) - (s - s₀) • F' (Z s₀ t) (w t) = F' (Z s₀ t) (Z s t - Z s₀ t - (s - s₀) • w t) +
          (F (Z s t) - F (Z s₀ t) - F' (Z s₀ t) (Z s t - Z s₀ t)) := by
        simp only [map_sub, map_smul]; abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hM _ (hρ s₀ hs t ht'))
      · let C := closedBall (0 : V) ρ ∩ closedBall (Z s₀ t) δ
        have hC : Convex ℝ C := (convex_closedBall _ _).inter (convex_closedBall _ _)
        have := hC.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := F) (f' := F') (φ := F' (Z s₀ t)) (C := ε)
          (fun z _ => (hF z).hasFDerivWithinAt) (fun z hz => by
            rw [← dist_eq_norm]; exact hδ z hz.1 _ (mB hs ht') hz.2)
          (x := Z s₀ t) (y := Z s t) ⟨mB hs ht', by simpa using δ0.le⟩ ⟨mB hsN ht', by
            simpa [dist_eq_norm] using i3 t ht'⟩
        exact this.trans (by gcongr; exact i2 t ht')) t ht
  refine main.trans (le_of_eq ?_)
  simp only [ε]; field_simp; ring

/-! ### Global solutions -/

/-- Solutions on all intervals `(-T, T)` with the same start fit together. -/
theorem glue {F : V → V} (hF : ∀ ρ, ∃ K, LipschitzOnWith K F (closedBall 0 ρ)) {z₀ : V}
    (h : ∀ T > 0, ∃ z : ℝ → V, z 0 = z₀ ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt z (F (z t)) t) :
    ∃ z : ℝ → V, z 0 = z₀ ∧ ∀ t, HasDerivAt z (F (z t)) t := by
  choose! y y0 hy using h
  have agree : ∀ {S T : ℝ}, 0 < S → S ≤ T → EqOn (y S) (y T) (Ioo (-S) S) := fun {S T} hS hST t ht => by
    obtain ⟨S', h1, h2⟩ := exists_between (abs_lt.mpr ht)
    have S0 : 0 < S' := (abs_nonneg t).trans_lt h1
    have sub1 : Icc (-S') S' ⊆ Ioo (-S) S := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have sub2 : Icc (-S') S' ⊆ Ioo (-T) T := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have c1 : ContinuousOn (y S) (Icc (-S') S') := fun r hr => (hy S hS r (sub1 hr)).continuousAt.continuousWithinAt
    have c2 : ContinuousOn (y T) (Icc (-S') S') := fun r hr =>
      (hy T (hS.trans_le hST) r (sub2 hr)).continuousAt.continuousWithinAt
    obtain ⟨r1, b1⟩ := isCompact_Icc.exists_bound_of_continuousOn c1
    obtain ⟨r2, b2⟩ := isCompact_Icc.exists_bound_of_continuousOn c2
    obtain ⟨K, hK⟩ := hF (max r1 r2)
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => closedBall 0 (max r1 r2)) (t₀ := 0) (fun _ _ => hK)
      ⟨by linarith, S0⟩ (fun r hr => ⟨hy S hS r (sub1 (Ioo_subset_Icc_self hr)), ?_⟩)
      (fun r hr => ⟨hy T (hS.trans_le hST) r (sub2 (Ioo_subset_Icc_self hr)), ?_⟩) (by rw [y0 S hS, y0 T (hS.trans_le hST)])
      (abs_lt.mp h1)
    · simpa using (b1 r (Ioo_subset_Icc_self hr)).trans (le_max_left r1 r2)
    · simpa using (b2 r (Ioo_subset_Icc_self hr)).trans (le_max_right r1 r2)
  refine ⟨fun t => y (|t| + 1) t, y0 _ (by positivity), fun t => ?_⟩
  have p : 0 < |t| + 2 := by positivity
  have mt : t ∈ Ioo (-(|t| + 2)) (|t| + 2) := by constructor <;> linarith [neg_abs_le t, le_abs_self t]
  have ev : (fun r => y (|r| + 1) r) =ᶠ[𝓝 t] y (|t| + 2) := by
    have : ∀ᶠ r in 𝓝 t, |r| < |t| + 1 := continuous_abs.continuousAt.eventually (gt_mem_nhds (by simp))
    filter_upwards [this] with r hr
    exact agree (by positivity) (by linarith) ⟨by linarith [neg_abs_le r], by linarith [le_abs_self r]⟩
  have := (hy _ p t mt).congr_of_eventuallyEq ev
  rwa [← ev.eq_of_nhds] at this

end RTS.FlowDiff
