import RTS.Accuracy.ExplicitBias.HamiltonianMotion
import RTS.Accuracy.BiasSize.PoissonGradientEveryFriction

/-!
# The motion preserves the target with a normal velocity (paper: `thm:explicit-bias`)

`eu` is one step of the symplectic Euler method, a drift followed by a kick. Each part is a shear, so the step preserves the volume
(`eu_pres`). The steps converge to the motion (`eu_lim`), which therefore preserves the volume (`fl_vol`). The energy is constant along the
motion, so it preserves `π × N(0, I)` for `π = e^{-U}` (`fl_pres`).
-/

open MeasureTheory Measure Set Filter Topology Metric Real ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace RTS.NearLiou

open NearFlow

section steps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One step of the symplectic Euler method. -/
def eu (s : E → E) (δ : ℝ) (z : E × E) : E × E := (z.1 + δ • z.2, z.2 + δ • s (z.1 + δ • z.2))

variable {s : E → E} {M : ℝ}

/-- The mean value inequality in the form used here. -/
theorem mvt {f f' : ℝ → E} {a b C : ℝ} (ab : a ≤ b) (hf : ∀ u, HasDerivAt f (f' u) u) (hb : ∀ u ∈ Icc a b, ‖f' u‖ ≤ C) :
    ‖f b - f a‖ ≤ C * (b - a) :=
  norm_image_sub_le_of_norm_deriv_le_segment' (fun u _ => (hf u).hasDerivWithinAt) (fun u hu => hb u ⟨hu.1, hu.2.le⟩) b ⟨ab, le_rfl⟩

theorem eu_lip (H : Fld s M) {δ : ℝ} (d0 : 0 ≤ δ) (z w : E × E) : ‖eu s δ z - eu s δ w‖ ≤ exp ((1 + M) * δ) * ‖z - w‖ := by
  have M0 := H.M0
  obtain ⟨N, hN⟩ : ∃ N, N = ‖z - w‖ := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; exact norm_nonneg _
  have a1 : ‖z.1 - w.1‖ ≤ N := by rw [hN]; exact norm_fst_le (z - w)
  have a2 : ‖z.2 - w.2‖ ≤ N := by rw [hN]; exact norm_snd_le (z - w)
  have b1 : ‖(z.1 + δ • z.2) - (w.1 + δ • w.2)‖ ≤ (1 + δ) * N := by
    calc _ = ‖(z.1 - w.1) + δ • (z.2 - w.2)‖ := by congr 1; module
      _ ≤ N + δ * N := (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg d0]; gcongr)
      _ = _ := by ring
  have b2 : ‖(z.2 + δ • s (z.1 + δ • z.2)) - (w.2 + δ • s (w.1 + δ • w.2))‖ ≤ N + δ * (M * ((1 + δ) * N)) := by
    calc _ = ‖(z.2 - w.2) + δ • (s (z.1 + δ • z.2) - s (w.1 + δ • w.2))‖ := by congr 1; module
      _ ≤ _ := (norm_add_le _ _).trans (by
        rw [norm_smul, Real.norm_of_nonneg d0]
        gcongr
        exact (H.lip _ _).trans (by gcongr))
  have e1 : (1 + δ) * (1 + M * δ) ≤ exp ((1 + M) * δ) := by
    have h1 := add_one_le_exp δ
    have h2 := add_one_le_exp (M * δ)
    calc _ ≤ exp δ * exp (M * δ) := by gcongr <;> linarith
      _ = _ := by rw [← exp_add]; congr 1; ring
  rw [← hN]
  refine max_le (b1.trans ?_) (b2.trans ?_)
  · refine mul_le_mul_of_nonneg_right (le_trans ?_ e1) N0
    nlinarith [mul_nonneg M0 d0, mul_nonneg d0 (mul_nonneg M0 d0)]
  · calc _ = (1 + M * δ * (1 + δ)) * N := by ring
      _ ≤ (1 + δ) * (1 + M * δ) * N := by gcongr; nlinarith
      _ ≤ _ := by gcongr

variable [FiniteDimensional ℝ E]

/-- The error of one step along a motion. -/
theorem eu_loc (H : Fld s M) {A B r δ : ℝ} (z : E × E) (d0 : 0 ≤ δ) (hA : ∀ u ∈ Icc r (r + δ), ‖s (fl s u z).1‖ ≤ A)
    (hB : ∀ u ∈ Icc r (r + δ), ‖(fl s u z).2‖ ≤ B) : ‖fl s (r + δ) z - eu s δ (fl s r z)‖ ≤ (A + 2 * M * B) * δ ^ 2 := by
  have M0 := H.M0
  have rd : r ≤ r + δ := by linarith
  have A0 : 0 ≤ A := (norm_nonneg _).trans (hA r ⟨le_rfl, rd⟩)
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB r ⟨le_rfl, rd⟩)
  have p1 : ∀ u ∈ Icc r (r + δ), ‖(fl s u z).2 - (fl s r z).2‖ ≤ A * δ := fun u hu => by
    refine (mvt hu.1 (fl_vel H z) fun w hw => hA w ⟨hw.1, hw.2.trans hu.2⟩).trans ?_
    gcongr; linarith [hu.2]
  have q1 : ∀ u ∈ Icc r (r + δ), ‖(fl s u z).1 - (fl s r z).1‖ ≤ B * δ := fun u hu => by
    refine (mvt hu.1 (fl_pos H z) fun w hw => hB w ⟨hw.1, hw.2.trans hu.2⟩).trans ?_
    gcongr; linarith [hu.2]
  have q2 : ‖(fl s (r + δ) z).1 - ((fl s r z).1 + δ • (fl s r z).2)‖ ≤ A * δ * δ := by
    have d : ∀ u, HasDerivAt (fun u => (fl s u z).1 - (u - r) • (fl s r z).2) ((fl s u z).2 - (fl s r z).2) u := fun u => by
      have h2 := (((hasDerivAt_id u).sub_const r).smul_const (fl s r z).2)
      exact ((fl_pos H z u).sub h2).congr_deriv (by simp)
    have := mvt rd d p1
    simp only [add_sub_cancel_left, sub_self, zero_smul, sub_zero] at this
    convert this using 2; abel
  have p2 : ‖(fl s (r + δ) z).2 - ((fl s r z).2 + δ • s ((fl s r z).1 + δ • (fl s r z).2))‖ ≤ 2 * M * B * δ * δ := by
    have d : ∀ u, HasDerivAt (fun u => (fl s u z).2 - (u - r) • s ((fl s r z).1 + δ • (fl s r z).2))
        (s (fl s u z).1 - s ((fl s r z).1 + δ • (fl s r z).2)) u := fun u => by
      have h2 := (((hasDerivAt_id u).sub_const r).smul_const (s ((fl s r z).1 + δ • (fl s r z).2)))
      exact ((fl_vel H z u).sub h2).congr_deriv (by simp)
    have := mvt rd d (C := 2 * M * B * δ) fun u hu => by
      refine (H.lip _ _).trans ?_
      have : ‖(fl s u z).1 - ((fl s r z).1 + δ • (fl s r z).2)‖ ≤ B * δ + δ * B := by
        rw [← sub_sub]
        refine (norm_sub_le _ _).trans (add_le_add (q1 u hu) ?_)
        rw [norm_smul, Real.norm_of_nonneg d0]
        gcongr; exact hB r ⟨le_rfl, rd⟩
      calc _ ≤ M * (B * δ + δ * B) := by gcongr
        _ = _ := by ring
    simp only [add_sub_cancel_left, sub_self, zero_smul, sub_zero] at this
    convert this using 2; abel
  refine max_le (q2.trans ?_) (p2.trans ?_)
  · have : 0 ≤ 2 * M * B * δ ^ 2 := by positivity
    nlinarith
  · have : 0 ≤ A * δ ^ 2 := by positivity
    nlinarith

/-- **Convergence of the steps.** -/
theorem eu_lim (H : Fld s M) {T : ℝ} (T0 : 0 ≤ T) (z : E × E) : Tendsto (fun n : ℕ => (eu s (T / n))^[n] z) atTop (𝓝 (fl s T z)) := by
  have M0 := H.M0
  have cq : Continuous fun u => (fl s u z).1 := continuous_iff_continuousAt.mpr fun u => (fl_pos H z u).continuousAt
  have cp : Continuous fun u => (fl s u z).2 := continuous_iff_continuousAt.mpr fun u => (fl_vel H z u).continuousAt
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn (H.C1.continuous.comp cq).continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn cp.continuousOn
  have A0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 ⟨le_rfl, T0⟩)
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, T0⟩)
  obtain ⟨C, hC⟩ : ∃ C, C = A + 2 * M * B := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  have key : ∀ n : ℕ, 0 < n → ∀ k : ℕ, k ≤ n → ‖fl s (k * (T / n)) z - (eu s (T / n))^[k] z‖ ≤
      C * (T / n) ^ 2 * k * exp ((1 + M) * (T / n) * k) := fun n hn k => by
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have d0 : 0 ≤ T / n := by positivity
    induction k with
    | zero => intro _; simp [fl_zero H]
    | succ k ih =>
      intro hk
      have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      have top : k * (T / n) + T / n ≤ T := by
        calc _ = (k + 1) * (T / n) := by ring
          _ ≤ n * (T / n) := by gcongr
          _ = T := by field_simp
      have k0 : 0 ≤ k * (T / n) := by positivity
      have l := eu_loc H (A := A) (B := B) (r := k * (T / n)) z d0 (fun u hu => hA u ⟨k0.trans hu.1, hu.2.trans top⟩)
        fun u hu => hB u ⟨k0.trans hu.1, hu.2.trans top⟩
      have m := (eu_lip H d0 (fl s (k * (T / n)) z) ((eu s (T / n))^[k] z)).trans
        (mul_le_mul_of_nonneg_left (ih (by omega)) (exp_pos _).le)
      rw [Function.iterate_succ_apply']
      have e : ((k + 1 : ℕ) : ℝ) * (T / n) = k * (T / n) + T / n := by push_cast; ring
      rw [e]
      have ex : exp ((1 + M) * (T / n)) * (C * (T / n) ^ 2 * k * exp ((1 + M) * (T / n) * k)) =
          C * (T / n) ^ 2 * k * exp ((1 + M) * (T / n) * (k + 1 : ℕ)) := by
        have : exp ((1 + M) * (T / n) * (k + 1 : ℕ)) = exp ((1 + M) * (T / n)) * exp ((1 + M) * (T / n) * k) := by
          rw [← exp_add]; congr 1; push_cast; ring
        rw [this]; ring
      have one : 1 ≤ exp ((1 + M) * (T / n) * (k + 1 : ℕ)) := one_le_exp (by positivity)
      calc _ = ‖(fl s (k * (T / n) + T / n) z - eu s (T / n) (fl s (k * (T / n)) z)) +
              (eu s (T / n) (fl s (k * (T / n)) z) - eu s (T / n) ((eu s (T / n))^[k] z))‖ := by congr 1; abel
        _ ≤ C * (T / n) ^ 2 * 1 + C * (T / n) ^ 2 * k * exp ((1 + M) * (T / n) * (k + 1 : ℕ)) := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [mul_one, hC]; exact l
            · rw [← ex]; exact m
        _ ≤ C * (T / n) ^ 2 * exp ((1 + M) * (T / n) * (k + 1 : ℕ)) + C * (T / n) ^ 2 * k * exp ((1 + M) * (T / n) * (k + 1 : ℕ)) := by
            gcongr
        _ = _ := by push_cast; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim0 : Tendsto (fun n : ℕ => C * T ^ 2 * exp ((1 + M) * T) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ lim0
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := key n hn n le_rfl
  have e1 : (n : ℝ) * (T / n) = T := by field_simp
  rw [e1] at h
  rw [norm_sub_rev]
  refine h.trans (le_of_eq ?_)
  have e2 : (1 + M) * (T / n) * n = (1 + M) * T := by field_simp
  rw [e2]; field_simp

end steps

section measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {s : E → E} {M : ℝ}

/-- One step preserves the volume. -/
theorem eu_pres (cs : Continuous s) (δ : ℝ) :
    MeasurePreserving (eu s δ) ((volume : Measure E).prod volume) ((volume : Measure E).prod volume) := by
  have sh : ∀ g : E → E, Continuous g → MeasurePreserving (fun z : E × E => (z.1, z.2 + g z.1)) ((volume : Measure E).prod volume)
      ((volume : Measure E).prod volume) := fun g cg =>
    (MeasurePreserving.id (volume : Measure E)).skew_product (g := fun x v => v + g x) (by fun_prop)
      (.of_forall fun x => map_add_right_eq_self volume (g x))
  have sw : MeasurePreserving (Prod.swap : E × E → E × E) ((volume : Measure E).prod volume) ((volume : Measure E).prod volume) :=
    measurePreserving_swap
  exact (sh (fun x => δ • s x) (cs.const_smul δ)).comp (sw.comp ((sh (fun v => δ • v) (continuous_const_smul δ)).comp sw))

theorem open_le_pos (H : Fld s M) {T : ℝ} (T0 : 0 ≤ T) {A : Set (E × E)} (hA : IsOpen A) :
    ((volume : Measure E).prod volume) (fl s T ⁻¹' A) ≤ ((volume : Measure E).prod volume) A := by
  have cs := H.C1.continuous
  have ce : ∀ n : ℕ, Continuous (eu s (T / n))^[n] := fun n => Continuous.iterate (by unfold eu; fun_prop) n
  have mA : Measurable (A.indicator (1 : E × E → ℝ≥0∞)) := measurable_one.indicator hA.measurableSet
  have step : ∀ n : ℕ, ∫⁻ z, A.indicator 1 ((eu s (T / n))^[n] z) ∂((volume : Measure E).prod volume) =
      ((volume : Measure E).prod volume) A := fun n => by
    rw [((eu_pres cs (T / n)).iterate n).lintegral_comp mA]
    exact lintegral_indicator_one hA.measurableSet
  have low : ∀ z, (fl s T ⁻¹' A).indicator 1 z ≤ liminf (fun n : ℕ => A.indicator (1 : E × E → ℝ≥0∞) ((eu s (T / n))^[n] z)) atTop := by
    intro z
    by_cases hz : fl s T z ∈ A
    · have h1 : ∀ᶠ n : ℕ in atTop, (eu s (T / n))^[n] z ∈ A := (eu_lim H T0 z).eventually (hA.mem_nhds hz)
      have h3 : Tendsto (fun n : ℕ => A.indicator (1 : E × E → ℝ≥0∞) ((eu s (T / n))^[n] z)) atTop (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h1] with n hn
        simp [hn]
      rw [h3.liminf_eq]
      exact indicator_le_self' (fun _ _ => zero_le_one) z
    · simp [hz]
  calc _ = ∫⁻ z, (fl s T ⁻¹' A).indicator 1 z ∂((volume : Measure E).prod volume) :=
        (lintegral_indicator_one ((fl_cont H T).measurable hA.measurableSet)).symm
    _ ≤ ∫⁻ z, liminf (fun n : ℕ => A.indicator (1 : E × E → ℝ≥0∞) ((eu s (T / n))^[n] z)) atTop ∂((volume : Measure E).prod volume) :=
        lintegral_mono low
    _ ≤ liminf (fun n : ℕ => ∫⁻ z, A.indicator (1 : E × E → ℝ≥0∞) ((eu s (T / n))^[n] z) ∂((volume : Measure E).prod volume)) atTop :=
        lintegral_liminf_le fun n => mA.comp (ce n).measurable
    _ = _ := by simp only [step, liminf_const]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The motion backwards in time is the motion with the opposite velocity. -/
theorem fl_neg (H : Fld s M) (t : ℝ) (z : E × E) :
    fl s (-t) z = ((fl s t (z.1, -z.2)).1, -(fl s t (z.1, -z.2)).2) := by
  have h : ∀ t, HasDerivAt (fun t => ((fl s (-t) (z.1, -z.2)).1, -(fl s (-t) (z.1, -z.2)).2))
      (ham s ((fl s (-t) (z.1, -z.2)).1, -(fl s (-t) (z.1, -z.2)).2)) t := fun t => by
    have a1 : HasDerivAt (fun t => (fl s (-t) (z.1, -z.2)).1) (-(fl s (-t) (z.1, -z.2)).2) t := by
      simpa [Function.comp_def] using (fl_pos H (z.1, -z.2) (-t)).scomp t (hasDerivAt_neg t)
    have a2 : HasDerivAt (fun t => -(fl s (-t) (z.1, -z.2)).2) (s (fl s (-t) (z.1, -z.2)).1) t := by
      have k := (fl_vel H (z.1, -z.2) (-t)).scomp t (hasDerivAt_neg t)
      simp only [Function.comp_def] at k
      simpa using k.fun_neg
    exact a1.prodMk a2
  have k := fl_unique H h (-t)
  simp only [neg_neg, neg_zero, fl_zero H] at k
  exact k.symm

theorem open_le (H : Fld s M) (t : ℝ) {A : Set (E × E)} (hA : IsOpen A) :
    ((volume : Measure E).prod volume) (fl s t ⁻¹' A) ≤ ((volume : Measure E).prod volume) A := by
  rcases le_total 0 t with h | h
  · exact open_le_pos H h hA
  have fp : MeasurePreserving (fun z : E × E => (z.1, -z.2)) ((volume : Measure E).prod volume) ((volume : Measure E).prod volume) :=
    (MeasurePreserving.id (volume : Measure E)).prod (Measure.measurePreserving_neg volume)
  have cf : Continuous fun z : E × E => (z.1, -z.2) := by fun_prop
  have hf : ∀ B : Set (E × E), IsOpen B → ((volume : Measure E).prod volume) ((fun z : E × E => (z.1, -z.2)) ⁻¹' B) =
      ((volume : Measure E).prod volume) B := fun B hB => fp.measure_preimage hB.measurableSet.nullMeasurableSet
  have e : fl s t ⁻¹' A = (fun z : E × E => (z.1, -z.2)) ⁻¹' (fl s (-t) ⁻¹' ((fun z : E × E => (z.1, -z.2)) ⁻¹' A)) := by
    ext z
    have := fl_neg H (-t) z
    rw [neg_neg] at this
    simp only [mem_preimage, this]
  have oA := hA.preimage cf
  rw [e, hf _ (oA.preimage (fl_cont H (-t)))]
  exact (open_le_pos H (by linarith) oA).trans_eq (hf A hA)

/-- The motion at a fixed time as a homeomorphism. -/
noncomputable def flHomeo (H : Fld s M) (t : ℝ) : (E × E) ≃ₜ (E × E) where
  toFun := fl s t
  invFun := fl s (-t)
  left_inv := fl_inv' H t
  right_inv := fl_inv H t
  continuous_toFun := fl_cont H t
  continuous_invFun := fl_cont H (-t)

/-- **The motion preserves the volume.** -/
theorem fl_vol (H : Fld s M) (t : ℝ) : MeasurePreserving (fl s t) ((volume : Measure E).prod volume) ((volume : Measure E).prod volume) := by
  refine ⟨(fl_cont H t).measurable, ?_⟩
  have o1 : OuterRegular (((volume : Measure E).prod volume).map (fl s t)) := OuterRegular.map (flHomeo H t) _
  refine OuterRegular.ext_isOpen fun A hA => ?_
  rw [Measure.map_apply (fl_cont H t).measurable hA.measurableSet]
  refine le_antisymm (open_le H t hA) ?_
  have h := open_le H (-t) (hA.preimage (fl_cont H t))
  have e : fl s (-t) ⁻¹' (fl s t ⁻¹' A) = A := by
    ext z; simp only [mem_preimage, fl_inv H]
  rwa [e] at h

/-- **The motion preserves the target with a normal velocity.** -/
theorem fl_pres (H : Fld s M) {U : E → ℝ} (hU : ∀ x, HasGradientAt U (-(s x)) x) {pr : Measure E} [IsProbabilityMeasure pr]
    (hp : pr = volume.tilted fun x => -U x) (t : ℝ) : MeasurePreserving (fl s t) (pr.prod (stdGaussian E)) (pr.prod (stdGaussian E)) := by
  have cU : Continuous U := continuous_iff_continuousAt.mpr fun x => (hU x).continuousAt
  obtain ⟨Z₁, h1⟩ : ∃ Z₁ : ℝ, Z₁ = ∫ x : E, exp (-U x) := ⟨_, rfl⟩
  obtain ⟨Z₂, h2⟩ : ∃ Z₂ : ℝ, Z₂ = ∫ x : E, exp (-(‖x‖ ^ 2 / 2)) := ⟨_, rfl⟩
  have Z2 : 0 ≤ Z₂ := by rw [h2]; exact integral_nonneg fun x => (exp_pos _).le
  have Z1 : 0 ≤ Z₁ := by rw [h1]; exact integral_nonneg fun x => (exp_pos _).le
  obtain ⟨W, hW⟩ : ∃ W : E × E → ℝ≥0∞, W = fun z => ENNReal.ofReal (exp (-(U z.1 + ‖z.2‖ ^ 2 / 2)) / (Z₁ * Z₂)) := ⟨_, rfl⟩
  have mW : Measurable W := by rw [hW]; exact (by fun_prop : Continuous fun z : E × E => exp (-(U z.1 + ‖z.2‖ ^ 2 / 2)) / (Z₁ * Z₂)).measurable.ennreal_ofReal
  have den : ∀ f : E × E → ℝ≥0∞, Measurable f → ∫⁻ z, f z ∂(pr.prod (stdGaussian E)) = ∫⁻ z, W z * f z ∂((volume : Measure E).prod volume) := by
    intro f mf
    rw [lintegral_prod _ mf.aemeasurable, lintegral_prod (fun z => W z * f z) (mW.mul mf).aemeasurable, hp, lintegral_tilted]
    refine lintegral_congr fun x => ?_
    rw [← HypoGrad.gauss_law, lintegral_tilted, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun v => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (exp_pos _).le (integral_nonneg fun x => (exp_pos _).le)), ← h1, ← h2, hW]
    congr 2
    rw [div_mul_div_comm, ← exp_add]; congr 2; ring
  have eW : ∀ z, W (fl s t z) = W z := fun z => by rw [hW]; simp only [fl_energy H hU]
  have mf := (fl_cont H t).measurable
  refine ⟨mf, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf mf, den (fun z => f (fl s t z)) (hf.comp mf), den _ hf,
    ← (fl_vol H t).lintegral_comp (f := fun z => W z * f z) (mW.mul hf)]
  refine lintegral_congr fun z => ?_
  change W z * f (fl s t z) = W (fl s t z) * f (fl s t z)
  rw [eW]

end measure

end RTS.NearLiou
