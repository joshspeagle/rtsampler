import RTS.Dynamics.ProductTargets.CoordinateLimitFunction

/-!
# The limit functions of one coordinate along the flow of `x' = v`, `v' = s x` (paper: `thm:product`)

`fl s t z` is the limit of the leapfrog paths at time `t` as the step size vanishes. The paths converge at rate `O(η)` (`pa_fl`),
`fl` solves the equation for `t ≥ 0` (`fl_deriv`), and it is the only solution (`fl_unique`). `Ut` and `mf` are the limits of the
corrector `U_n` and of its projection `m_n`. They satisfy `U_t(z) = ∫₀ᵗ (θ̄₀(φ_r z) - m(t-r) χ₀(φ_r z)) dr` (`Ut_eq`) and
`m(t) = E[(v² - 1) U_t]` (`mf_eq`). `V_flow` and `disp_flow` identify the limits of `CoordLimit.V_lim` and `CoordLimit.disp_lim`.
-/

open Real MeasureTheory Finset Filter Topology

namespace RTS.AdjFlow

open ScoreMoments LeapMap LeapFun StepFun PairLaw PairMeans Corrector Coarse Expansion StepTime StepLimit CoordLimit

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ}

/-! ### Limits over the step sizes `1/(n+1)` -/

noncomputable def en (n : ℕ) : Eta := ⟨1 / (n + 1), by positivity, by
  rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩

theorem en_pos (n : ℕ) : 0 < (en n).1 := by simp only [en]; positivity

theorem en_lim : Tendsto (fun n => (en n).1) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- A family that varies by `O(η + η')` has a limit, at rate `O(η)`. -/
theorem lim_rate {F : Type*} [NormedAddCommGroup F] [CompleteSpace F] {f : Eta → F} {K : ℝ}
    (h : ∀ η η' : Eta, 0 < η.1 → 0 < η'.1 → ‖f η - f η'‖ ≤ K * (η.1 + η'.1)) :
    Tendsto (fun n => f (en n)) atTop (𝓝 (limUnder atTop fun n => f (en n))) ∧
    ∀ η : Eta, 0 < η.1 → ‖f η - limUnder atTop fun n => f (en n)‖ ≤ K * η.1 := by
  have K0 : 0 ≤ K := by
    have a := (norm_nonneg _).trans (h (en 0) (en 0) (en_pos 0) (en_pos 0))
    exact nonneg_of_mul_nonneg_left a (by linarith [en_pos 0])
  have b : Tendsto (fun N => K * ((en N).1 + (en N).1)) atTop (𝓝 0) := by
    simpa using (en_lim.add en_lim).const_mul K
  have mono : ∀ {n N : ℕ}, N ≤ n → (en n).1 ≤ (en N).1 := fun {n N} hn => by simp only [en]; gcongr
  have cs : CauchySeq fun n => f (en n) := cauchySeq_of_le_tendsto_0 _ (fun n m N hn hm => by
    rw [dist_eq_norm]
    refine (h _ _ (en_pos n) (en_pos m)).trans ?_
    gcongr
    exacts [mono hn, mono hm]) b
  have T := cs.tendsto_limUnder
  refine ⟨T, fun η h0 => ?_⟩
  have a : Tendsto (fun n => K * (η.1 + (en n).1)) atTop (𝓝 (K * (η.1 + 0))) := (en_lim.const_add η.1).const_mul K
  rw [add_zero] at a
  exact le_of_tendsto_of_tendsto' (T.const_sub (f η)).norm a fun n => h η (en n) h0 (en_pos n)

/-! ### The flow -/

/-- The field of `x' = v`, `v' = s x`. -/
def X (s : ℝ → ℝ) (z : Z) : Z := (z.2, s z.1)

/-- **The flow** at time `t`: the limit of the leapfrog paths. -/
noncomputable def fl (s : ℝ → ℝ) (t : ℝ) (z : Z) : Z := limUnder atTop fun n => pa s (en n) z t

theorem pa_neg {η : Eta} (h0 : 0 < η.1) (z : Z) {t : ℝ} (ht : t ≤ 0) : pa s η z t = z := by
  rw [pa, Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht h0.le)]; rfl

theorem fl_neg (z : Z) {t : ℝ} (ht : t ≤ 0) : fl s t z = z := by
  have : (fun n => pa s (en n) z t) = fun _ => z := funext fun n => pa_neg (en_pos n) z ht
  rw [fl, this]; exact tendsto_const_nhds.limUnder_eq

theorem fl_zero (z : Z) : fl s 0 z = z := fl_neg z le_rfl

/-- **The leapfrog paths converge to the flow at rate `O(η)`.** -/
theorem pa_fl (P : Pot L s s1 s2 s3 M) (Θ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (η : Eta) (z : Z), 0 < η.1 → ∀ t ∈ Set.Icc 0 Θ,
    ‖pa s η z t - fl s t z‖ ≤ C * η.1 * w s z := by
  obtain ⟨C, C0, h⟩ := path_diff P Θ
  refine ⟨C, C0, fun η z h0 t ht => ?_⟩
  exact ((lim_rate (f := fun η => pa s η z t) (K := C * w s z) fun η η' h0 h0' =>
    (h η η' z h0 h0' t ht).trans_eq (by ring)).2 η h0).trans_eq (by ring)

theorem pa_lim (P : Pot L s s1 s2 s3 M) (z : Z) (t : ℝ) : Tendsto (fun n => pa s (en n) z t) atTop (𝓝 (fl s t z)) := by
  rcases le_total t 0 with ht | ht
  · have : (fun n => pa s (en n) z t) = fun _ => z := funext fun n => pa_neg (en_pos n) z ht
    rw [fl_neg z ht, this]; exact tendsto_const_nhds
  · obtain ⟨C, C0, h⟩ := path_diff P t
    exact (lim_rate (f := fun η => pa s η z t) (K := C * w s z) fun η η' h0 h0' =>
      (h η η' z h0 h0' t ⟨ht, le_rfl⟩).trans_eq (by ring)).1

theorem fl_meas (P : Pot L s s1 s2 s3 M) (z : Z) : Measurable fun t => fl s t z :=
  measurable_of_tendsto_metrizable (fun n => meas_step (fun j => (S s (en n).1)^[j] z) (en n).1)
    (tendsto_pi_nhds.mpr fun t => pa_lim P z t)

theorem w_fl (P : Pot L s s1 s2 s3 M) (Θ : ℝ) : ∃ E, 1 ≤ E ∧ ∀ (z : Z), ∀ t ≤ Θ, w s (fl s t z) ≤ E * w s z := by
  obtain ⟨E, E1, hE⟩ := w_pa P Θ
  refine ⟨E, E1, fun z t ht => ?_⟩
  rcases le_total t 0 with h | h
  · rw [fl_neg z h]; exact le_mul_of_one_le_left (w0 s z).le E1
  · exact le_of_tendsto' (((cont_w P).tendsto _).comp (pa_lim P z t)) fun n => hE (en n) z (en_pos n) t ⟨h, ht⟩

theorem norm_X (z : Z) : ‖X s z‖ ≤ w s z := by
  rw [Prod.norm_def, norm_eq_abs, norm_eq_abs]
  have a := abs_nonneg z.2
  have b := abs_nonneg (s z.1)
  unfold w X; exact max_le (by linarith) (by linarith)

theorem X_lip (P : Pot L s s1 s2 s3 M) : LipschitzWith M.toNNReal (X s) := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [Real.coe_toNNReal _ P.M0.le, dist_eq_norm, dist_eq_norm]
  have M1 := P.M1
  have a := norm_fst_le (z - z')
  have b := norm_snd_le (z - z')
  have n0 := norm_nonneg (z - z')
  rw [Prod.norm_def]
  refine max_le (b.trans (by nlinarith)) ((P.lip _ _).trans ?_)
  have := P.M0.le
  gcongr; exact a

theorem Q_lim (P : Pot L s s1 s2 s3 M) {y : ℕ → Z} {z : Z} (h : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun n => Q s (en n).1 (y n)) atTop (𝓝 (X s z)) := by
  have cs := P.cs
  have c : Continuous fun p : ℝ × Z => Q s p.1 p.2 := by unfold Q mid; fun_prop
  have e : Q s 0 z = X s z := by simp [Q, mid, X]
  have := (c.tendsto (0, z)).comp (en_lim.prodMk_nhds h)
  simpa only [Function.comp_def, e] using this

/-- The integral equation. -/
theorem fl_int (P : Pot L s s1 s2 s3 M) (z : Z) {t : ℝ} (ht : 0 ≤ t) :
    fl s t z = z + ∫ r in (0 : ℝ)..t, X s (fl s r z) := by
  have M0 := P.M0
  obtain ⟨E, E1, hE⟩ := iter_unif P t
  have mem : t ∈ Set.Icc 0 t := ⟨ht, le_rfl⟩
  have bQ : ∀ η : Eta, 0 < η.1 → ∀ j ≤ ⌊t / η.1⌋₊, ‖Q s η.1 ((S s η.1)^[j] z)‖ ≤ 2 * M * E * w s z := fun η h0 j hj =>
    (norm_Q P η.2.1 η.2.2 _).trans (by
      have := (hE η.1 j η.2.1 η.2.2 (fl_le h0 mem hj)).2 z
      calc _ ≤ 2 * M * (E * w s z) := by gcongr
        _ = _ := by ring)
  have a : Tendsto (fun n => ∫ r in (0 : ℝ)..t, Q s (en n).1 (pa s (en n) z r)) atTop
      (𝓝 (∫ r in (0 : ℝ)..t, X s (fl s r z))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * M * E * w s z)
      (.of_forall fun n => (sm_step (fun j => Q s (en n).1 ((S s (en n).1)^[j] z)) (en n).1).aestronglyMeasurable)
      (.of_forall fun n => .of_forall fun r hr => ?_) intervalIntegrable_const (.of_forall fun r _ => Q_lim P (pa_lim P z r))
    rw [Set.uIoc_of_le ht] at hr
    exact bQ (en n) (en_pos n) _ (floor_le (en_pos n) hr.2)
  have b : Tendsto (fun n => (∫ r in (0 : ℝ)..t, Q s (en n).1 (pa s (en n) z r)) - (pa s (en n) z t - z)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => (en n).1 * (2 * M * E * w s z)) (fun n => ?_) ?_
    · have := sum_int (g := fun j => Q s (en n).1 ((S s (en n).1)^[j] z)) (en_pos n) ht (bQ _ (en_pos n))
      rw [sum_Q] at this
      exact this
    · simpa using en_lim.mul_const (2 * M * E * w s z)
  have := tendsto_nhds_unique b (a.sub ((pa_lim P z t).sub_const z))
  rw [sub_eq_zero.mp this.symm]; abel

/-- **`fl` solves `x' = v`, `v' = s x`** for `t ≥ 0`. -/
theorem fl_deriv (P : Pot L s s1 s2 s3 M) (z : Z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => fl s t z) (X s (fl s t z)) (Set.Ici 0) t := by
  have cX : Continuous (X s) := (X_lip P).continuous
  have I : ∀ a b, IntervalIntegrable (fun r => X s (fl s r z)) volume a b := fun a b => by
    obtain ⟨E, E1, hE⟩ := w_fl P (max a b)
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := E * w s z) (by simp) (cX.measurable.comp (fl_meas P z)).aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_uIoc).mpr (.of_forall fun r hr => (norm_X _).trans (hE z r hr.2))
  let y : ℝ → Z := fun t => z + ∫ r in (0 : ℝ)..t, X s (fl s r z)
  have cy : Continuous y := continuous_const.add (intervalIntegral.continuous_primitive I 0)
  have e : ∀ t, 0 ≤ t → fl s t z = y t := fun t ht => fl_int P z ht
  have c : Continuous fun r => X s (y r) := cX.comp cy
  have d : HasDerivAt (fun t => z + ∫ r in (0 : ℝ)..t, X s (y r)) (X s (y t)) t :=
    (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _)
      c.continuousAt).const_add z
  have e' : ∀ t, 0 ≤ t → fl s t z = z + ∫ r in (0 : ℝ)..t, X s (y r) := fun t ht => by
    rw [fl_int P z ht]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le ht] at hr
    change X s (fl s r z) = X s (y r)
    rw [e r hr.1]
  rw [e t ht]
  exact d.hasDerivWithinAt.congr (fun r hr => e' r hr) (e' t ht)

/-- **Uniqueness.** -/
theorem fl_unique (P : Pot L s s1 s2 s3 M) {z : Z} {Θ : ℝ} {y : ℝ → Z} (h0 : y 0 = z)
    (hy : ∀ t ∈ Set.Icc 0 Θ, HasDerivWithinAt y (X s (y t)) (Set.Icc 0 Θ) t) : ∀ t ∈ Set.Icc 0 Θ, y t = fl s t z := by
  have d : ∀ t ∈ Set.Icc 0 Θ, HasDerivWithinAt (fun t => fl s t z) (X s (fl s t z)) (Set.Icc 0 Θ) t := fun t ht =>
    (fl_deriv P z ht.1).mono Set.Icc_subset_Ici_self
  have r : ∀ {f : ℝ → Z} {f' : Z} {t : ℝ}, HasDerivWithinAt f f' (Set.Icc 0 Θ) t → t ∈ Set.Ico 0 Θ →
      HasDerivWithinAt f f' (Set.Ici t) t := fun h ht => h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  exact ODE_solution_unique (v := fun _ => X s) (K := M.toNNReal) (fun _ => X_lip P) (fun t ht => (hy t ht).continuousWithinAt)
    (fun t ht => r (hy t (Set.Ico_subset_Icc_self ht)) ht) (fun t ht => (d t ht).continuousWithinAt)
    (fun t ht => r (d t (Set.Ico_subset_Icc_self ht)) ht) (by rw [h0, fl_zero])

/-! ### Functions along the flow -/

def zz : Eta := ⟨0, le_rfl, zero_le_one⟩

/-- A family of functions along the leapfrog paths. -/
theorem along_lim (P : Pot L s s1 s2 s3 M) {f : Eta → Z → ℝ} (h : UB s f) (d : UD s f) (z : Z) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => f (en n) (pa s (en n) z t)) atTop (𝓝 (f zz (fl s t z))) := by
  obtain ⟨q, D, D0, d⟩ := d
  obtain ⟨E, E1, hE⟩ := w_pa P t
  obtain ⟨p', C', h'⟩ := h
  have x1 : Tendsto (fun n => f zz (pa s (en n) z t)) atTop (𝓝 (f zz (fl s t z))) :=
    ((h' zz).diff.continuous.tendsto _).comp (pa_lim P z t)
  have x2 : Tendsto (fun n => f (en n) (pa s (en n) z t) - f zz (pa s (en n) z t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => D * (en n).1 * (E * w s z) ^ q) (fun n => ?_) ?_
    · refine (d _ _ _).trans ?_
      have a := (w0 s (pa s (en n) z t)).le
      have b := (en_pos n).le
      have e : (en n).1 + zz.1 = (en n).1 := add_zero _
      rw [e]; gcongr; exact hE (en n) z (en_pos n) t ⟨ht, le_rfl⟩
    · have := (en_lim.const_mul D).mul_const ((E * w s z) ^ q)
      simpa using this
  simpa using x2.add x1

/-- The leading term `θ̄₀ = -s' s v/4 - s'' v³/24 - (κ/12) s v`. -/
noncomputable def th0 (L s s1 s2 : ℝ → ℝ) (z : Z) : ℝ :=
  -(1 / 4) * (s1 z.1 * s z.1 * z.2) - 1 / 24 * (s2 z.1 * z.2 ^ 3) - kap L s / 12 * (s z.1 * z.2)

theorem chi_zero (z : Z) : chi s 0 z = s z.1 * z.2 := by simp [chi, mid]

theorem vt_zero (z : Z) : vt L s s1 s2 0 z = th0 L s s1 s2 z := by
  have r : Rm s2 (z.1, 0) = -s2 z.1 / 6 := by
    have : ∀ r : ℝ, (1 - r) ^ 2 / 2 * -s2 (z.1 + r * 0) = -s2 z.1 / 2 * (1 - r) ^ 2 := fun r => by rw [mul_zero, add_zero]; ring
    simp only [Rm, this]
    rw [intervalIntegral.integral_const_mul]
    have c : ∫ r in (0 : ℝ)..1, (1 - r) ^ 2 = 1 / 3 := by
      rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ 2) 1]; norm_num
    rw [c]; ring
  have n : nv s 0 z = z.2 := by simp [nv]
  have m : mid 0 z = z.1 := by simp [mid]
  rw [vt, chi_zero, ths, n, m, th0]
  simp only [zero_div, neg_zero, zero_mul, r]; ring

/-! ### The corrector in the limit -/

/-- The limit `U_t` of the corrector. -/
noncomputable def Ut (L s s1 s2 : ℝ → ℝ) (t : ℝ) (z : Z) : ℝ := limUnder atTop fun n => U L s s1 s2 (en n).1 ⌊t / (en n).1⌋₊ z

/-- The limit `m(t)` of its projection. -/
noncomputable def mf (L s s1 s2 : ℝ → ℝ) (t : ℝ) : ℝ := limUnder atTop fun n => mt L s s1 s2 (en n) t

theorem U_lim (P : Pot L s s1 s2 s3 M) {t : ℝ} (ht : 0 ≤ t) :
    (∀ z, Tendsto (fun n => U L s s1 s2 (en n).1 ⌊t / (en n).1⌋₊ z) atTop (𝓝 (Ut L s s1 s2 t z))) ∧
    Tendsto (fun n => mt L s s1 s2 (en n) t) atTop (𝓝 (mf L s s1 s2 t)) := by
  obtain ⟨p, C, C0, h⟩ := U_diff P t
  have mem : t ∈ Set.Icc 0 t := ⟨ht, le_rfl⟩
  exact ⟨fun z => (lim_rate (f := fun η : Eta => U L s s1 s2 η.1 ⌊t / η.1⌋₊ z) (K := C * w s z ^ p) fun η η' h0 h0' =>
      ((h η η' h0 h0' t mem).1 z).trans_eq (by ring)).1,
    (lim_rate (f := fun η : Eta => mt L s s1 s2 η t) (K := C) fun η η' h0 h0' => (h η η' h0 h0' t mem).2).1⟩

/-- **`U_t` is an integral along the flow.** -/
theorem Ut_eq (P : Pot L s s1 s2 s3 M) {t : ℝ} (ht : 0 ≤ t) (z : Z) : Ut L s s1 s2 t z =
    ∫ r in (0 : ℝ)..t, (th0 L s s1 s2 (fl s r z) - mf L s s1 s2 (t - r) * (s (fl s r z).1 * (fl s r z).2)) := by
  obtain ⟨p, C, C0, hU⟩ := U_bounds P t
  obtain ⟨p1, C1, C10, h1⟩ := along P t (ub_vt P) (ud_vt P)
  obtain ⟨p2, C2, C20, h2⟩ := along P t (ub_chi P) (ud_chi P)
  obtain ⟨p3, C3, C30, h3⟩ := U_int P t
  have mem : t ∈ Set.Icc 0 t := ⟨ht, le_rfl⟩
  have b : Tendsto (fun n => ∫ r in (0 : ℝ)..t, Fi L s s1 s2 (en n) z t r) atTop
      (𝓝 (∫ r in (0 : ℝ)..t, (th0 L s s1 s2 (fl s r z) - mf L s s1 s2 (t - r) * (s (fl s r z).1 * (fl s r z).2)))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C1 * w s z ^ p1 + C * (C2 * w s z ^ p2))
      (.of_forall fun n => (Fi_meas (en n) z t).aestronglyMeasurable) (.of_forall fun n => .of_forall fun r hr => ?_)
      intervalIntegrable_const (.of_forall fun r hr => ?_)
    · rw [Set.uIoc_of_le ht] at hr
      have hr' : r ∈ Set.Icc 0 t := ⟨hr.1.le, hr.2⟩
      have hs : t - r ∈ Set.Icc 0 t := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      rw [norm_eq_abs, Fi]
      refine (abs_sub _ _).trans (add_le_add (h1 _ (en n) z (en_pos n) (en_pos n) r hr').2 ?_)
      rw [abs_mul]
      exact mul_le_mul (hU (en n) _ (fl_le (en_pos n) hs le_rfl)).2 (h2 _ (en n) z (en_pos n) (en_pos n) r hr').2
        (abs_nonneg _) C0
    · rw [Set.uIoc_of_le ht] at hr
      have x1 := along_lim P (ub_vt (L := L) P) (ud_vt P) z hr.1.le
      have x2 := along_lim P (ub_chi P) (ud_chi P) z hr.1.le
      have e1 : vt L s s1 s2 zz.1 (fl s r z) = th0 L s s1 s2 (fl s r z) := vt_zero _
      have e2 : chi s zz.1 (fl s r z) = s (fl s r z).1 * (fl s r z).2 := chi_zero _
      rw [e1] at x1
      rw [e2] at x2
      exact x1.sub ((U_lim P (by linarith [hr.2] : 0 ≤ t - r)).2.mul x2)
  have c : Tendsto (fun n => U L s s1 s2 (en n).1 ⌊t / (en n).1⌋₊ z - ∫ r in (0 : ℝ)..t, Fi L s s1 s2 (en n) z t r) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => C3 * (en n).1 * w s z ^ p3) (fun n => h3 (en n) z (en_pos n) t mem) ?_
    simpa using (en_lim.const_mul C3).mul_const (w s z ^ p3)
  refine tendsto_nhds_unique ((U_lim P ht).1 z) ?_
  simpa using c.add b

/-- **`m(t)` is the projection of `U_t`.** -/
theorem mf_eq (P : Pot L s s1 s2 s3 M) {t : ℝ} (ht : 0 ≤ t) :
    mf L s s1 s2 t = ∫ y, (y.2 ^ 2 - 1) * Ut L s s1 s2 t y ∂mu L := by
  obtain ⟨p, C, C0, hU⟩ := U_bounds P t
  have hn := fun n => hU (en n) _ (fl_le (en_pos n) ⟨ht, le_rfl⟩ le_rfl)
  refine tendsto_nhds_unique (U_lim P ht).2 ?_
  refine tendsto_integral_of_dominated_convergence (fun y => w s y ^ 2 * (C * w s y ^ p)) (fun n => ?_) ?_
    (fun n => .of_forall fun y => ?_) (.of_forall fun y => ((U_lim P ht).1 y).const_mul _)
  · have := gb_meas (hn n).1
    exact (by fun_prop : Measurable fun y : Z => (y.2 ^ 2 - 1) * U L s s1 s2 (en n).1 ⌊t / (en n).1⌋₊ y).aestronglyMeasurable
  · refine ((w_int P (p + 2)).const_mul C).congr (.of_forall fun y => ?_)
    simp only; ring
  · rw [norm_eq_abs, abs_mul]
    have := (w0 s y).le
    gcongr
    exacts [v_le y, (hn n).1.b0 y]

/-- The limit function of one coordinate, `V_ϑ = U_ϑ - m(ϑ) (v² - 1)/2`. -/
noncomputable def Vt (L s s1 s2 : ℝ → ℝ) (ϑ : ℝ) (z : Z) : ℝ := Ut L s s1 s2 ϑ z - mf L s s1 s2 ϑ / 2 * (z.2 ^ 2 - 1)

/-- **The limit in `CoordLimit.V_lim` is `V_ϑ`.** -/
theorem V_flow (P : Pot L s s1 s2 s3 M) {ϑ : ℝ} (t0 : 0 ≤ ϑ) : ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ Measurable (Vt L s s1 s2 ϑ) ∧
    (∀ z, |Vt L s s1 s2 ϑ z| ≤ C * w s z ^ p) ∧
    ∀ (η : Eta) (n : ℕ), 0 < η.1 → Ks ϑ η.1 n → ∀ z, |V L s s1 s2 η.1 n z - Vt L s s1 s2 ϑ z| ≤ C * η.1 * w s z ^ p := by
  obtain ⟨f, p, C, C0, mf', hf, h⟩ := V_lim P t0
  have e : f = Vt L s s1 s2 ϑ := by
    funext z
    have a : Tendsto (fun n => V L s s1 s2 (en n).1 ⌊ϑ / (en n).1⌋₊ z) atTop (𝓝 (f z)) := by
      have : Tendsto (fun n => V L s s1 s2 (en n).1 ⌊ϑ / (en n).1⌋₊ z - f z) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun n => C * (en n).1 * w s z ^ p) (fun n => h (en n) _ (en_pos n) (.inl rfl) z) ?_
        simpa using (en_lim.const_mul C).mul_const (w s z ^ p)
      simpa using this.add_const (f z)
    exact tendsto_nhds_unique a (((U_lim P t0).1 z).sub (((U_lim P t0).2.div_const 2).mul_const _))
  rw [← e]; exact ⟨p, C, C0, mf', hf, h⟩

/-- **The limit in `CoordLimit.disp_lim` is the displacement under the flow.** -/
theorem disp_flow (P : Pot L s s1 s2 s3 M) {ϑ : ℝ} (t0 : 0 ≤ ϑ) : ∃ C : ℝ, 0 ≤ C ∧ Measurable (fun z => (fl s ϑ z).1 - z.1) ∧
    (∀ z, |(fl s ϑ z).1 - z.1| ≤ C * w s z) ∧
    ∀ (η : Eta) (n : ℕ), 0 < η.1 → Ks ϑ η.1 n → ∀ z, |(((S s η.1)^[n] z).1 - z.1) - ((fl s ϑ z).1 - z.1)| ≤ C * η.1 * w s z := by
  obtain ⟨f, C, C0, mf', hf, h⟩ := disp_lim P t0
  have e : f = fun z => (fl s ϑ z).1 - z.1 := by
    funext z
    have a : Tendsto (fun n => (pa s (en n) z ϑ).1 - z.1) atTop (𝓝 (f z)) := by
      have : Tendsto (fun n => ((pa s (en n) z ϑ).1 - z.1) - f z) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun n => C * (en n).1 * w s z) (fun n => h (en n) _ (en_pos n) (.inl rfl) z) ?_
        simpa using (en_lim.const_mul C).mul_const (w s z)
      simpa using this.add_const (f z)
    exact tendsto_nhds_unique a (((continuous_fst.tendsto _).comp (pa_lim P z ϑ)).sub_const z.1)
  exact ⟨C, C0, by rw [← e]; exact mf', fun z => by rw [← congrFun e z]; exact hf z,
    fun η n h0 hn z => by rw [← congrFun e z]; exact h η n h0 hn z⟩

end RTS.AdjFlow
