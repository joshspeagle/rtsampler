import RTS.Dynamics.ProductTargets.CoordinateSmallStep

/-!
# The limit function of one coordinate (paper: `thm:product`)

`V_lim`: as the step size vanishes at a fixed trajectory length, `V` converges at rate `O(η)` with polynomial growth.
`disp_lim`: so does the displacement of the coordinate.
-/

open Real MeasureTheory Finset

namespace RTS.CoordLimit

open ScoreMoments LeapMap LeapFun StepFun PairLaw PairMeans Corrector Coarse Expansion StepTime StepLimit

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ}

/-- First-order bound between any two points. -/
theorem far_dist (P : Pot L s s1 s2 s3 M) {p : ℕ} {C W : ℝ} {f : Z → ℝ} (h : GB s p C f) {y y' : Z} (hy : w s y ≤ W)
    (hy' : w s y' ≤ W) : |f y' - f y| ≤ 2 * C * BB M ^ p * W ^ p * ‖y' - y‖ := by
  have C0 := h.nonneg
  have w1 := (w0 s y).le
  have w1' := (w0 s y').le
  have W0 : 0 ≤ W := w1.trans hy
  have B1 : 1 ≤ BB M ^ p := one_le_pow₀ (BB1 P)
  have n0 := norm_nonneg (y' - y)
  rcases le_total ‖y' - y‖ (w s y) with g | g
  · refine (h.dist P g).trans ?_
    have : C * BB M ^ p * w s y ^ p * ‖y' - y‖ ≤ C * BB M ^ p * W ^ p * ‖y' - y‖ := by gcongr
    have : 0 ≤ C * BB M ^ p * W ^ p * ‖y' - y‖ := by positivity
    linarith
  · have g1 : 1 ≤ ‖y' - y‖ := (one_le_w s y).trans g
    have a : |f y' - f y| ≤ C * W ^ p + C * W ^ p :=
      (abs_sub _ _).trans (add_le_add ((h.b0 y').trans (by gcongr)) ((h.b0 y).trans (by gcongr)))
    have b : C * W ^ p * 1 ≤ C * W ^ p * (BB M ^ p * ‖y' - y‖) := by gcongr; nlinarith
    linarith

theorem w_pa (P : Pot L s s1 s2 s3 M) (Θ : ℝ) : ∃ E, 1 ≤ E ∧ ∀ (η : Eta) (z : Z), 0 < η.1 → ∀ t ∈ Set.Icc 0 Θ,
    w s (pa s η z t) ≤ E * w s z := by
  obtain ⟨E, E1, hE⟩ := iter_unif P Θ
  exact ⟨E, E1, fun η z h0 t ht => (hE η.1 _ η.2.1 η.2.2 (fl_le h0 ht le_rfl)).2 z⟩

/-- A family along the paths of two step sizes. -/
theorem along (P : Pot L s s1 s2 s3 M) (Θ : ℝ) {f : Eta → Z → ℝ} (h : UB s f) (d : UD s f) : ∃ p C, 0 ≤ C ∧
    ∀ (η η' : Eta) (z : Z), 0 < η.1 → 0 < η'.1 → ∀ t ∈ Set.Icc 0 Θ,
    |f η (pa s η z t) - f η' (pa s η' z t)| ≤ C * (η.1 + η'.1) * w s z ^ p ∧ |f η (pa s η z t)| ≤ C * w s z ^ p := by
  obtain ⟨p, C, h⟩ := h
  obtain ⟨q, D, D0, d⟩ := d
  obtain ⟨E, E1, hE⟩ := w_pa P Θ
  obtain ⟨F, F0, hF⟩ := path_diff P Θ
  have C0 := (h ⟨1, zero_le_one, le_rfl⟩).nonneg
  have B0 : 0 ≤ BB M := by linarith [BB1 P]
  refine ⟨p + q + 1, 2 * C * BB M ^ p * E ^ p * F + D * E ^ q + C * E ^ p, by positivity, fun η η' z h0 h0' t ht => ?_⟩
  have w1 := (w0 s z).le
  have e0 := h0.le
  have e0' := h0'.le
  have a1 : |f η (pa s η z t) - f η (pa s η' z t)| ≤ (2 * C * BB M ^ p * E ^ p * F) * (η.1 + η'.1) * w s z ^ (p + q + 1) := by
    refine (far_dist P (h η) (hE η' z h0' t ht) (hE η z h0 t ht)).trans ?_
    calc _ ≤ 2 * C * BB M ^ p * (E * w s z) ^ p * (F * (η.1 + η'.1) * w s z) := by gcongr; exact hF η η' z h0 h0' t ht
      _ = (2 * C * BB M ^ p * E ^ p * F) * (η.1 + η'.1) * w s z ^ (p + 1) := by rw [mul_pow]; ring
      _ ≤ _ := up (by positivity) (by omega) z
  have a2 : |f η (pa s η' z t) - f η' (pa s η' z t)| ≤ (D * E ^ q) * (η.1 + η'.1) * w s z ^ (p + q + 1) := by
    refine (d η η' _).trans ?_
    have w2 := (w0 s (pa s η' z t)).le
    calc _ ≤ D * (η.1 + η'.1) * (E * w s z) ^ q := by gcongr; exact hE η' z h0' t ht
      _ = (D * E ^ q) * (η.1 + η'.1) * w s z ^ q := by rw [mul_pow]; ring
      _ ≤ _ := up (by positivity) (by omega) z
  have a3 : |f η (pa s η z t)| ≤ C * E ^ p * w s z ^ (p + q + 1) := by
    refine ((h η).b0 _).trans ?_
    have w2 := (w0 s (pa s η z t)).le
    calc _ ≤ C * (E * w s z) ^ p := by gcongr; exact hE η z h0 t ht
      _ = C * E ^ p * w s z ^ p := by rw [mul_pow]; ring
      _ ≤ _ := up (by positivity) (by omega) z
  constructor
  · have := abs_add_le (f η (pa s η z t) - f η (pa s η' z t)) (f η (pa s η' z t) - f η' (pa s η' z t))
    rw [sub_add_sub_cancel] at this
    have : 0 ≤ C * E ^ p * (η.1 + η'.1) * w s z ^ (p + q + 1) := by positivity
    rw [add_mul, add_mul, add_mul, add_mul]
    linarith
  · refine a3.trans ?_
    gcongr
    have : 0 ≤ 2 * C * BB M ^ p * E ^ p * F + D * E ^ q := by positivity
    linarith

theorem proj_sub (P : Pot L s s1 s2 s3 M) {f g : Z → ℝ} {p : ℕ} {C D : ℝ} (hf : GB s p C f) (hg : GB s p C g)
    (h : ∀ z, |f z - g z| ≤ D * w s z ^ p) :
    |(∫ y, (y.2 ^ 2 - 1) * f y ∂mu L) - ∫ y, (y.2 ^ 2 - 1) * g y ∂mu L| ≤ mom L s (p + 2) * D := by
  have C0 := hf.nonneg
  have I : ∀ f : Z → ℝ, GB s p C f → Integrable (fun y : Z => (y.2 ^ 2 - 1) * f y) (mu L) := fun f hf => by
    have := gb_meas hf
    refine int_of P (by fun_prop) (C := C) (p := 2 + p) fun z => ?_
    have := (w0 s z).le
    rw [abs_mul, pow_add]
    calc _ ≤ w s z ^ 2 * (C * w s z ^ p) := by gcongr; exacts [v_le z, hf.b0 z]
      _ = _ := by ring
  rw [← integral_sub (I f hf) (I g hg)]
  have := proj_le P h
  refine le_of_eq_of_le ?_ this
  congr 2; funext y; ring

/-- One more step changes `U` by `O(η)`. -/
theorem U_step (P : Pot L s s1 s2 s3 M) (Θ : ℝ) : ∃ p C, 0 ≤ C ∧ ∀ (η : Eta) (n : ℕ), (n + 1 : ℕ) * η.1 ≤ Θ →
    (∀ z, |U L s s1 s2 η.1 (n + 1) z - U L s s1 s2 η.1 n z| ≤ C * η.1 * w s z ^ p) ∧
    |m L s s1 s2 η.1 (n + 1) - m L s s1 s2 η.1 n| ≤ C * η.1 := by
  have M0 := P.M0
  obtain ⟨p, C, C0, hU⟩ := U_bounds P Θ
  obtain ⟨p1, C1, C10, h1⟩ := UB.bd (ub_vt P)
  obtain ⟨p2, C2, C20, h2⟩ := UB.bd (ub_chi P)
  have B0 : 0 ≤ BB M := by linarith [BB1 P]
  have c0 : 0 ≤ cc M := by unfold cc; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * C * BB M ^ p * (1 + cc M) ^ p * (2 * M) + C1 + C * C2 := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; positivity
  have m0 := mom_nonneg L s (p + p1 + p2 + 1 + 2)
  refine ⟨p + p1 + p2 + 1, D * (1 + mom L s (p + p1 + p2 + 1 + 2)), by positivity, fun η n hn => ?_⟩
  have e0 := η.2.1
  have e1 := η.2.2
  have hn' : n * η.1 ≤ Θ := le_trans (by push_cast; nlinarith) hn
  have a : ∀ z, |U L s s1 s2 η.1 (n + 1) z - U L s s1 s2 η.1 n z| ≤ D * η.1 * w s z ^ (p + p1 + p2 + 1) := fun z => by
    have w1 := (w0 s z).le
    have x1 : |U L s s1 s2 η.1 n (S s η.1 z) - U L s s1 s2 η.1 n z| ≤
        (2 * C * BB M ^ p * (1 + cc M) ^ p * (2 * M)) * η.1 * w s z ^ (p + p1 + p2 + 1) := by
      have b1 : w s z ≤ (1 + cc M) * w s z := by nlinarith
      have b2 : w s (S s η.1 z) ≤ (1 + cc M) * w s z := (w_S P e0 e1 z).trans (by gcongr; nlinarith)
      refine (far_dist P (hU η n hn').1 b1 b2).trans ?_
      have b3 : ‖S s η.1 z - z‖ ≤ η.1 * (2 * M * w s z) := by
        rw [S_eq, add_sub_cancel_left, norm_smul, norm_eq_abs, abs_of_nonneg e0]
        gcongr; exact norm_Q P e0 e1 z
      calc _ ≤ 2 * C * BB M ^ p * ((1 + cc M) * w s z) ^ p * (η.1 * (2 * M * w s z)) := by gcongr
        _ = (2 * C * BB M ^ p * (1 + cc M) ^ p * (2 * M)) * η.1 * w s z ^ (p + 1) := by rw [mul_pow]; ring
        _ ≤ _ := up (by positivity) (by omega) z
    have x2 : |η.1 * (vt L s s1 s2 η.1 z - m L s s1 s2 η.1 n * chi s η.1 z)| ≤
        (C1 + C * C2) * η.1 * w s z ^ (p + p1 + p2 + 1) := by
      rw [abs_mul, abs_of_nonneg e0]
      have y1 := (h1 η z).trans (up C10 (by omega : p1 ≤ p + p1 + p2 + 1) z)
      have y2 := (h2 η z).trans (up C20 (by omega : p2 ≤ p + p1 + p2 + 1) z)
      calc _ ≤ η.1 * (C1 * w s z ^ (p + p1 + p2 + 1) + C * (C2 * w s z ^ (p + p1 + p2 + 1))) := by
            gcongr
            refine (abs_sub _ _).trans (add_le_add y1 ?_)
            rw [abs_mul]
            exact mul_le_mul (hU η n hn').2 y2 (abs_nonneg _) C0
        _ = _ := by ring
    have : U L s s1 s2 η.1 (n + 1) z - U L s s1 s2 η.1 n z = (U L s s1 s2 η.1 n (S s η.1 z) - U L s s1 s2 η.1 n z) +
        η.1 * (vt L s s1 s2 η.1 z - m L s s1 s2 η.1 n * chi s η.1 z) := by rw [U_succ]; ring
    rw [this]
    refine (abs_add_le _ _).trans ((add_le_add x1 x2).trans_eq ?_)
    rw [hD]; ring
  constructor
  · intro z
    refine (a z).trans ?_
    have := (w0 s z).le
    gcongr
    nlinarith
  · have := proj_sub P ((hU η (n + 1) hn).1.mono (by omega : p ≤ p + p1 + p2 + 1) le_rfl)
      ((hU η n hn').1.mono (by omega) le_rfl) a
    refine this.trans ?_
    have : 0 ≤ D * η.1 := by positivity
    nlinarith

theorem ibd {f : ℝ → ℝ} {B t : ℝ} (t0 : 0 ≤ t) (mf : Measurable f) (h : ∀ r ∈ Set.Icc 0 t, |f r| ≤ B) :
    IntervalIntegrable f volume 0 t := by
  rw [intervalIntegrable_iff, Set.uIoc_of_le t0]
  refine Measure.integrableOn_of_bounded (M := B) (by simp) mf.aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun r hr => h r ⟨hr.1.le, hr.2⟩)

/-- `m` as a function of time. -/
noncomputable def mt (L s s1 s2 : ℝ → ℝ) (η : Eta) (t : ℝ) : ℝ := m L s s1 s2 η.1 ⌊t / η.1⌋₊

theorem mt_meas (η : Eta) : Measurable (mt L s s1 s2 η) := meas_step (fun n => m L s s1 s2 η.1 n) η.1

/-- The integrand of `U`. -/
noncomputable def Fi (L s s1 s2 : ℝ → ℝ) (η : Eta) (z : Z) (t r : ℝ) : ℝ :=
  vt L s s1 s2 η.1 (pa s η z r) - mt L s s1 s2 η (t - r) * chi s η.1 (pa s η z r)

theorem Fi_meas (η : Eta) (z : Z) (t : ℝ) : Measurable (Fi L s s1 s2 η z t) :=
  (meas_step (fun n => vt L s s1 s2 η.1 ((S s η.1)^[n] z)) η.1).sub
    (((mt_meas η).comp (measurable_const.sub measurable_id)).mul (meas_step (fun n => chi s η.1 ((S s η.1)^[n] z)) η.1))

set_option maxHeartbeats 1600000 in
theorem U_int (P : Pot L s s1 s2 s3 M) (Θ : ℝ) : ∃ p C, 0 ≤ C ∧ ∀ (η : Eta) (z : Z), 0 < η.1 → ∀ t ∈ Set.Icc 0 Θ,
    |U L s s1 s2 η.1 ⌊t / η.1⌋₊ z - ∫ r in (0 : ℝ)..t, Fi L s s1 s2 η z t r| ≤ C * η.1 * w s z ^ p := by
  obtain ⟨p, C, C0, hU⟩ := U_bounds P Θ
  obtain ⟨p1, C1, C10, h1⟩ := along P Θ (ub_vt P) (ud_vt P)
  obtain ⟨p2, C2, C20, h2⟩ := along P Θ (ub_chi P) (ud_chi P)
  obtain ⟨p3, C3, C30, h3⟩ := U_step P Θ
  refine ⟨p1 + p2, C1 + (C * C2 + C3 * C2 * |Θ|), by positivity, fun η z h0 t ht => ?_⟩
  have e0 := h0.le
  have w1 := (w0 s z).le
  have val : ∀ j : ℕ, pa s η z (j * η.1) = (S s η.1)^[j] z := fun j => by
    unfold pa; rw [mul_div_cancel_right₀ _ h0.ne', Nat.floor_natCast]
  have mem : ∀ j ≤ ⌊t / η.1⌋₊, (j : ℝ) * η.1 ∈ Set.Icc 0 Θ := fun j hj => ⟨by positivity, fl_le h0 ht hj⟩
  have b1 : ∀ j ≤ ⌊t / η.1⌋₊, |vt L s s1 s2 η.1 ((S s η.1)^[j] z)| ≤ C1 * w s z ^ p1 := fun j hj => by
    have := (h1 η η z h0 h0 _ (mem j hj)).2; rwa [val] at this
  have b2 : ∀ j ≤ ⌊t / η.1⌋₊, |chi s η.1 ((S s η.1)^[j] z)| ≤ C2 * w s z ^ p2 := fun j hj => by
    have := (h2 η η z h0 h0 _ (mem j hj)).2; rwa [val] at this
  have x1 := sum_int (g := fun j => vt L s s1 s2 η.1 ((S s η.1)^[j] z)) h0 ht.1 b1
  have x2 := conv_int (h := fun n => m L s s1 s2 η.1 n) (g := fun j => chi s η.1 ((S s η.1)^[j] z)) (H := C) (d := C3) h0 ht.1
    (fun j hj => (hU η j (mem j hj).2).2) b2 C30 (fun j hj => (h3 η j (mem (j + 1) hj).2).2)
  have I1 : IntervalIntegrable (fun r => vt L s s1 s2 η.1 (pa s η z r)) volume 0 t :=
    ibd ht.1 (meas_step (fun n => vt L s s1 s2 η.1 ((S s η.1)^[n] z)) η.1) fun r hr =>
      (h1 η η z h0 h0 r ⟨hr.1, hr.2.trans ht.2⟩).2
  have I2 : IntervalIntegrable (fun r => mt L s s1 s2 η (t - r) * chi s η.1 (pa s η z r)) volume 0 t :=
    ibd (B := C * (C2 * w s z ^ p2)) ht.1 (((mt_meas η).comp (measurable_const.sub measurable_id)).mul
      (meas_step (fun n => chi s η.1 ((S s η.1)^[n] z)) η.1)) fun r hr => by
      rw [abs_mul]
      exact mul_le_mul (hU η _ (fl_le h0 ⟨by linarith [hr.2], by linarith [hr.1, ht.2]⟩ le_rfl)).2
        (h2 η η z h0 h0 r ⟨hr.1, hr.2.trans ht.2⟩).2 (abs_nonneg _) C0
  have e : ∫ r in (0 : ℝ)..t, Fi L s s1 s2 η z t r = (∫ r in (0 : ℝ)..t, vt L s s1 s2 η.1 (pa s η z r)) -
      ∫ r in (0 : ℝ)..t, mt L s s1 s2 η (t - r) * chi s η.1 (pa s η z r) := intervalIntegral.integral_sub I1 I2
  have eU : U L s s1 s2 η.1 ⌊t / η.1⌋₊ z = (∑ j ∈ range ⌊t / η.1⌋₊, η.1 • vt L s s1 s2 η.1 ((S s η.1)^[j] z)) -
      ∑ j ∈ range ⌊t / η.1⌋₊, η.1 * (m L s s1 s2 η.1 (⌊t / η.1⌋₊ - 1 - j) * chi s η.1 ((S s η.1)^[j] z)) := by
    rw [U_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by rw [smul_eq_mul]; ring
  have x1 : |(∫ r in (0 : ℝ)..t, vt L s s1 s2 η.1 (pa s η z r)) -
      ∑ j ∈ range ⌊t / η.1⌋₊, η.1 • vt L s s1 s2 η.1 ((S s η.1)^[j] z)| ≤ η.1 * (C1 * w s z ^ p1) := x1
  have x2 : |(∫ r in (0 : ℝ)..t, mt L s s1 s2 η (t - r) * chi s η.1 (pa s η z r)) -
      ∑ j ∈ range ⌊t / η.1⌋₊, η.1 * (m L s s1 s2 η.1 (⌊t / η.1⌋₊ - 1 - j) * chi s η.1 ((S s η.1)^[j] z))| ≤
      η.1 * (C * (C2 * w s z ^ p2)) + C3 * η.1 * (C2 * w s z ^ p2) * t := x2
  have y1 := up (s := s) C10 (by omega : p1 ≤ p1 + p2) z
  have y2 := up (s := s) C20 (by omega : p2 ≤ p1 + p2) z
  have x1' := x1.trans (mul_le_mul_of_nonneg_left y1 e0)
  have x2' : η.1 * (C * (C2 * w s z ^ p2)) + C3 * η.1 * (C2 * w s z ^ p2) * t ≤
      η.1 * (C * (C2 * w s z ^ (p1 + p2))) + C3 * η.1 * (C2 * w s z ^ (p1 + p2)) * |Θ| := by
    have := ht.1
    gcongr; exact ht.2.trans (le_abs_self _)
  have z1 := abs_le.mp x1'
  have z2 := abs_le.mp (x2.trans x2')
  rw [e, eU, abs_le]
  constructor <;> nlinarith [z1.1, z1.2, z2.1, z2.2]

set_option maxHeartbeats 1600000 in
/-- **Two step sizes.** -/
theorem U_diff (P : Pot L s s1 s2 s3 M) (Θ : ℝ) : ∃ p C, 0 ≤ C ∧ ∀ (η η' : Eta), 0 < η.1 → 0 < η'.1 → ∀ t ∈ Set.Icc 0 Θ,
    (∀ z, |U L s s1 s2 η.1 ⌊t / η.1⌋₊ z - U L s s1 s2 η'.1 ⌊t / η'.1⌋₊ z| ≤ C * (η.1 + η'.1) * w s z ^ p) ∧
    |mt L s s1 s2 η t - mt L s s1 s2 η' t| ≤ C * (η.1 + η'.1) := by
  obtain ⟨p, C, C0, hU⟩ := U_bounds P Θ
  obtain ⟨p1, C1, C10, h1⟩ := along P Θ (ub_vt P) (ud_vt P)
  obtain ⟨p2, C2, C20, h2⟩ := along P Θ (ub_chi P) (ud_chi P)
  obtain ⟨p3, C3, C30, h3⟩ := U_int P Θ
  obtain ⟨q, hq⟩ : ∃ q, q = p + p1 + p2 + p3 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = C3 + |Θ| * (C1 + C * C2) + C2 := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have m0 := mom_nonneg L s (q + 2)
  obtain ⟨c, hc⟩ : ∃ c, c = mom L s (q + 2) * K + 1 := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  obtain ⟨G, hG⟩ : ∃ G, G = 2 * c * exp (2 * c * Θ) := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  refine ⟨q, K * (1 + G * |Θ|) + G, by positivity, fun η η' h0 h0' => ?_⟩
  have e0 := h0.le
  have e0' := h0'.le
  have mb : ∀ η : Eta, 0 < η.1 → ∀ t ∈ Set.Icc 0 Θ, |mt L s s1 s2 η t| ≤ C := fun η h0 t ht =>
    (hU η _ (fl_le h0 ht le_rfl)).2
  let δ : ℝ → ℝ := fun t => |mt L s s1 s2 η t - mt L s s1 s2 η' t|
  have δm : Measurable δ := by
    have a := mt_meas (L := L) (s := s) (s1 := s1) (s2 := s2) η
    have b := mt_meas (L := L) (s := s) (s1 := s1) (s2 := s2) η'
    exact continuous_abs.measurable.comp (a.sub b)
  have δB : ∀ t ∈ Set.Icc 0 Θ, δ t ≤ C + C := fun t ht => (abs_sub _ _).trans (add_le_add (mb η h0 t ht) (mb η' h0' t ht))
  have δI : ∀ t ∈ Set.Icc 0 Θ, IntervalIntegrable δ volume 0 t := fun t ht =>
    ibd ht.1 δm fun r hr => by
      rw [abs_of_nonneg (abs_nonneg _)]; exact δB r ⟨hr.1, hr.2.trans ht.2⟩
  have pre : ∀ t ∈ Set.Icc 0 Θ, ∀ z, |U L s s1 s2 η.1 ⌊t / η.1⌋₊ z - U L s s1 s2 η'.1 ⌊t / η'.1⌋₊ z| ≤
      (K * ((η.1 + η'.1) + ∫ r in (0 : ℝ)..t, δ r)) * w s z ^ q := fun t ht z => by
    have w1 := (w0 s z).le
    have t0 := ht.1
    have u3 := up (s := s) C30 (by omega : p3 ≤ q) z
    have u1 := up (s := s) C10 (by omega : p1 ≤ q) z
    have u2 := up (s := s) C20 (by omega : p2 ≤ q) z
    obtain ⟨W, hW⟩ : ∃ W, W = w s z ^ q := ⟨_, rfl⟩
    rw [← hW] at u1 u2 u3 ⊢
    have W0 : 0 ≤ W := by rw [hW]; positivity
    have FB : ∀ η : Eta, 0 < η.1 → IntervalIntegrable (Fi L s s1 s2 η z t) volume 0 t := fun η h0 =>
      ibd (B := C1 * W + C * (C2 * W)) t0 (Fi_meas η z t) fun r hr => by
        have hr' : r ∈ Set.Icc 0 Θ := ⟨hr.1, hr.2.trans ht.2⟩
        refine (abs_sub _ _).trans (add_le_add ((h1 η η z h0 h0 r hr').2.trans u1) ?_)
        rw [abs_mul]
        exact mul_le_mul (mb η h0 _ ⟨by linarith [hr.2], by linarith [hr.1, ht.2]⟩) ((h2 η η z h0 h0 r hr').2.trans u2)
          (abs_nonneg _) C0
    have rI : IntervalIntegrable (fun r => δ (t - r)) volume 0 t := by
      have := (δI t ht).comp_sub_left t
      simp only [sub_zero, sub_self] at this
      exact this.symm
    have ptw : ∀ r ∈ Set.Icc 0 t, |Fi L s s1 s2 η z t r - Fi L s s1 s2 η' z t r| ≤
        (C1 + C * C2) * (η.1 + η'.1) * W + C2 * W * δ (t - r) := fun r hr => by
      have hr' : r ∈ Set.Icc 0 Θ := ⟨hr.1, hr.2.trans ht.2⟩
      have hs : t - r ∈ Set.Icc 0 Θ := ⟨by linarith [hr.2], by linarith [hr.1, ht.2]⟩
      have a1 := (h1 η η' z h0 h0' r hr').1
      have a2 := (h2 η η' z h0 h0' r hr').1
      have a3 := (h2 η η z h0 h0 r hr').2.trans u2
      have a4 := mb η' h0' _ hs
      have k1 : C1 * (η.1 + η'.1) * w s z ^ p1 ≤ C1 * (η.1 + η'.1) * W := by
        calc _ = (η.1 + η'.1) * (C1 * w s z ^ p1) := by ring
          _ ≤ (η.1 + η'.1) * (C1 * W) := by gcongr
          _ = _ := by ring
      have k2 : C2 * (η.1 + η'.1) * w s z ^ p2 ≤ C2 * (η.1 + η'.1) * W := by
        calc _ = (η.1 + η'.1) * (C2 * w s z ^ p2) := by ring
          _ ≤ (η.1 + η'.1) * (C2 * W) := by gcongr
          _ = _ := by ring
      have dec : Fi L s s1 s2 η z t r - Fi L s s1 s2 η' z t r =
          (vt L s s1 s2 η.1 (pa s η z r) - vt L s s1 s2 η'.1 (pa s η' z r)) -
          ((mt L s s1 s2 η (t - r) - mt L s s1 s2 η' (t - r)) * chi s η.1 (pa s η z r) +
            mt L s s1 s2 η' (t - r) * (chi s η.1 (pa s η z r) - chi s η'.1 (pa s η' z r))) := by unfold Fi; ring
      rw [dec]
      refine (abs_sub _ _).trans ?_
      have q1 : |(mt L s s1 s2 η (t - r) - mt L s s1 s2 η' (t - r)) * chi s η.1 (pa s η z r)| ≤ δ (t - r) * (C2 * W) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left a3 (abs_nonneg _)
      have q2 : |mt L s s1 s2 η' (t - r) * (chi s η.1 (pa s η z r) - chi s η'.1 (pa s η' z r))| ≤
          C * (C2 * (η.1 + η'.1) * W) := by
        rw [abs_mul]; exact mul_le_mul a4 (a2.trans k2) (abs_nonneg _) C0
      have := abs_add_le ((mt L s s1 s2 η (t - r) - mt L s s1 s2 η' (t - r)) * chi s η.1 (pa s η z r))
        (mt L s s1 s2 η' (t - r) * (chi s η.1 (pa s η z r) - chi s η'.1 (pa s η' z r)))
      linarith
    have I : |(∫ r in (0 : ℝ)..t, Fi L s s1 s2 η z t r) - ∫ r in (0 : ℝ)..t, Fi L s s1 s2 η' z t r| ≤
        (C1 + C * C2) * (η.1 + η'.1) * W * t + C2 * W * ∫ r in (0 : ℝ)..t, δ r := by
      rw [← intervalIntegral.integral_sub (FB η h0) (FB η' h0')]
      refine (intervalIntegral.abs_integral_le_integral_abs t0).trans ?_
      refine (intervalIntegral.integral_mono_on t0 ((FB η h0).sub (FB η' h0')).abs
        ((intervalIntegrable_const (c := (C1 + C * C2) * (η.1 + η'.1) * W)).add (rI.const_mul (C2 * W))) ptw).trans_eq ?_
      rw [intervalIntegral.integral_add intervalIntegrable_const (rI.const_mul _), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left (fun r => δ r) t]
      simp only [sub_zero, sub_self, smul_eq_mul]; ring
    have a := (h3 η z h0 t ht)
    have b := (h3 η' z h0' t ht)
    have a' : C3 * η.1 * w s z ^ p3 ≤ C3 * η.1 * W := by
      calc _ = η.1 * (C3 * w s z ^ p3) := by ring
        _ ≤ η.1 * (C3 * W) := by gcongr
        _ = _ := by ring
    have b' : C3 * η'.1 * w s z ^ p3 ≤ C3 * η'.1 * W := by
      calc _ = η'.1 * (C3 * w s z ^ p3) := by ring
        _ ≤ η'.1 * (C3 * W) := by gcongr
        _ = _ := by ring
    have T : (C1 + C * C2) * (η.1 + η'.1) * W * t ≤ (C1 + C * C2) * (η.1 + η'.1) * W * |Θ| := by
      gcongr; exact ht.2.trans (le_abs_self _)
    have J0 : 0 ≤ ∫ r in (0 : ℝ)..t, δ r := intervalIntegral.integral_nonneg t0 fun r _ => abs_nonneg _
    obtain ⟨J, hJ⟩ : ∃ J, J = ∫ r in (0 : ℝ)..t, δ r := ⟨_, rfl⟩
    rw [← hJ] at I J0 ⊢
    have x1 : 0 ≤ C2 * (η.1 + η'.1) * W := by positivity
    have x2 : 0 ≤ (C3 + |Θ| * (C1 + C * C2)) * J * W := by positivity
    have fin : C3 * η.1 * W + C3 * η'.1 * W + ((C1 + C * C2) * (η.1 + η'.1) * W * |Θ| + C2 * W * J) ≤
        K * (η.1 + η'.1 + J) * W := by rw [hK]; nlinarith
    have a1 := abs_le.mp (a.trans a')
    have b1 := abs_le.mp (b.trans b')
    have I1 := abs_le.mp I
    refine le_trans ?_ fin
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, b1.1, b1.2, I1.1, I1.2]
  have pj : ∀ t ∈ Set.Icc 0 Θ, δ t ≤ mom L s (q + 2) * (K * ((η.1 + η'.1) + ∫ r in (0 : ℝ)..t, δ r)) := fun t ht =>
    proj_sub P ((hU η _ (fl_le h0 ht le_rfl)).1.mono (by omega : p ≤ q) le_rfl)
      ((hU η' _ (fl_le h0' ht le_rfl)).1.mono (by omega) le_rfl) (pre t ht)
  have g := vgron (Δ := δ) (a := c * (η.1 + η'.1)) (C := c) (B := C + C) (T := Θ) (by positivity) c0 (by positivity) δB δI
    fun t ht => by
      have J0 : 0 ≤ ∫ r in (0 : ℝ)..t, δ r := intervalIntegral.integral_nonneg ht.1 fun r _ => abs_nonneg _
      refine (pj t ht).trans ?_
      rw [hc]; nlinarith
  have g' : ∀ t ∈ Set.Icc 0 Θ, δ t ≤ G * (η.1 + η'.1) := fun t ht => (g t ht).trans_eq (by rw [hG]; ring)
  intro t ht
  have J : ∫ r in (0 : ℝ)..t, δ r ≤ G * (η.1 + η'.1) * |Θ| := by
    refine (intervalIntegral.integral_mono_on ht.1 (δI t ht) intervalIntegrable_const fun r hr =>
      g' r ⟨hr.1, hr.2.trans ht.2⟩).trans ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    gcongr; exact ht.2.trans (le_abs_self _)
  constructor
  · intro z
    have w1 := (w0 s z).le
    refine (pre t ht z).trans ?_
    calc _ ≤ K * ((η.1 + η'.1) + G * (η.1 + η'.1) * |Θ|) * w s z ^ q := by gcongr
      _ = K * (1 + G * |Θ|) * (η.1 + η'.1) * w s z ^ q := by ring
      _ ≤ _ := by gcongr; linarith
  · refine (g' t ht).trans ?_
    gcongr
    have : 0 ≤ K * (1 + G * |Θ|) := by positivity
    linarith

theorem lim_of {F : Eta → Z → ℝ} {K : ℝ} {p : ℕ} (mF : ∀ η, 0 < η.1 → Measurable (F η))
    (h : ∀ η η' : Eta, 0 < η.1 → 0 < η'.1 → ∀ z, |F η z - F η' z| ≤ K * (η.1 + η'.1) * w s z ^ p) :
    ∃ f : Z → ℝ, Measurable f ∧ ∀ η : Eta, 0 < η.1 → ∀ z, |F η z - f z| ≤ K * η.1 * w s z ^ p := by
  let e : ℕ → Eta := fun n => ⟨1 / (n + 1), by positivity, by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
  have ep : ∀ n, 0 < (e n).1 := fun n => by simp only [e]; positivity
  have e0 : Filter.Tendsto (fun n => (e n).1) Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have cs : ∀ z, CauchySeq fun n => F (e n) z := fun z => by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have a : Filter.Tendsto (fun n => K * ((e n).1 + (e n).1) * w s z ^ p) Filter.atTop (nhds (K * (0 + 0) * w s z ^ p)) :=
      ((e0.add e0).const_mul K).mul_const _
    rw [add_zero, mul_zero, zero_mul] at a
    obtain ⟨N, hN⟩ := (a.eventually_lt_const hε).exists
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    refine (h _ _ (ep n) (ep N) z).trans_lt (lt_of_le_of_lt ?_ hN)
    have K0 : 0 ≤ K := by
      have := (abs_nonneg _).trans (h (e 0) (e 0) (ep 0) (ep 0) z)
      have b : 0 < ((e 0).1 + (e 0).1) * w s z ^ p := mul_pos (by linarith [ep 0]) (pow_pos (w0 s z) p)
      rw [mul_assoc] at this
      exact nonneg_of_mul_nonneg_left this b
    have w1 := (w0 s z).le
    have : (e n).1 ≤ (e N).1 := by simp only [e]; gcongr
    gcongr
  choose f hf using fun z => cauchySeq_tendsto_of_complete (cs z)
  refine ⟨f, measurable_of_tendsto_metrizable (fun n => mF _ (ep n)) (tendsto_pi_nhds.mpr hf), fun η h0 z => ?_⟩
  have a : Filter.Tendsto (fun n => K * (η.1 + (e n).1) * w s z ^ p) Filter.atTop (nhds (K * (η.1 + 0) * w s z ^ p)) :=
    ((e0.const_add η.1).const_mul K).mul_const _
  rw [add_zero] at a
  exact le_of_tendsto_of_tendsto' ((hf z).const_sub (F η z)).abs a fun n => h η (e n) h0 (ep n) z

/-- Numbers of steps for a trajectory length. -/
def Ks (ϑ η : ℝ) (n : ℕ) : Prop := n = ⌊ϑ / η⌋₊ ∨ n = ⌊ϑ / η⌋₊ + 1

theorem Ks_le {ϑ : ℝ} (t0 : 0 ≤ ϑ) {η : Eta} (h0 : 0 < η.1) {n : ℕ} (h : Ks ϑ η.1 n) : n * η.1 ≤ ϑ + 1 := by
  have a := fl_le h0 (⟨t0, le_rfl⟩ : ϑ ∈ Set.Icc 0 ϑ) le_rfl
  have := η.2.2
  rcases h with h | h <;> rw [h] <;> push_cast <;> linarith

theorem tri {v f a b : ℝ} (h : |v - f| ≤ a) (k : |v| ≤ b) : |f| ≤ b + a := by
  have := abs_sub_abs_le_abs_sub f v
  rw [abs_sub_comm f v] at this
  linarith

set_option maxHeartbeats 800000 in
/-- **The limit function of one coordinate.** -/
theorem V_lim (P : Pot L s s1 s2 s3 M) {ϑ : ℝ} (t0 : 0 ≤ ϑ) : ∃ (f : Z → ℝ) (p : ℕ) (C : ℝ), 0 ≤ C ∧ Measurable f ∧
    (∀ z, |f z| ≤ C * w s z ^ p) ∧
    ∀ (η : Eta) (n : ℕ), 0 < η.1 → Ks ϑ η.1 n → ∀ z, |V L s s1 s2 η.1 n z - f z| ≤ C * η.1 * w s z ^ p := by
  obtain ⟨p, C, C0, hU⟩ := U_bounds P (ϑ + 1)
  obtain ⟨p1, C1, C10, h1⟩ := U_diff P (ϑ + 1)
  obtain ⟨p2, C2, C20, h2⟩ := U_step P (ϑ + 1)
  have mem : ϑ ∈ Set.Icc 0 (ϑ + 1) := ⟨t0, by linarith⟩
  have vb : ∀ {a b c d D : ℝ} {q : ℕ} (z : Z), 0 ≤ D → |a - c| ≤ D * w s z ^ q → |b - d| ≤ D →
      |(a - b / 2 * (z.2 ^ 2 - 1)) - (c - d / 2 * (z.2 ^ 2 - 1))| ≤ 2 * D * w s z ^ (q + 2) := fun {a b c d D q} z D0 h h' => by
    have w1 := (w0 s z).le
    have : (a - b / 2 * (z.2 ^ 2 - 1)) - (c - d / 2 * (z.2 ^ 2 - 1)) = (a - c) - (b - d) / 2 * (z.2 ^ 2 - 1) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have x := h.trans (up D0 (by omega : q ≤ q + 2) z)
    have y : |b - d| / 2 * |z.2 ^ 2 - 1| ≤ D / 2 * w s z ^ 2 := by gcongr; exact v_le z
    have y' := up (s := s) (by positivity : 0 ≤ D / 2) (by omega : 2 ≤ q + 2) z
    have : 0 ≤ D * w s z ^ (q + 2) := by positivity
    linarith
  have mV : ∀ (η : Eta) (n : ℕ), n * η.1 ≤ ϑ + 1 → Measurable (V L s s1 s2 η.1 n) := fun η n hn => by
    have := gb_meas (hU η n hn).1
    unfold V; fun_prop
  obtain ⟨f, mf, hf⟩ := lim_of (s := s) (F := fun η z => V L s s1 s2 η.1 ⌊ϑ / η.1⌋₊ z) (K := 2 * C1) (p := p1 + 2)
    (fun η h0 => mV η _ (Ks_le t0 h0 (.inl rfl))) (fun η η' h0 h0' z => by
      have e0 := add_nonneg h0.le h0'.le
      have := vb z (by positivity) ((h1 η η' h0 h0' ϑ mem).1 z) (h1 η η' h0 h0' ϑ mem).2
      exact this.trans_eq (by ring))
  have key : ∀ (η : Eta) (n : ℕ), 0 < η.1 → Ks ϑ η.1 n → ∀ z,
      |V L s s1 s2 η.1 n z - f z| ≤ (2 * C1 + 2 * C2) * η.1 * w s z ^ (p + p1 + p2 + 2) := fun η n h0 hn z => by
    have w1 := (w0 s z).le
    have e0 := h0.le
    have a := (hf η h0 z).trans (up (by positivity) (by omega : p1 + 2 ≤ p + p1 + p2 + 2) z)
    have z0 : 0 ≤ 2 * C2 * η.1 * w s z ^ (p + p1 + p2 + 2) := by positivity
    rcases hn with rfl | hn
    · rw [add_mul, add_mul]; linarith
    · have hs := h2 η ⌊ϑ / η.1⌋₊ (Ks_le t0 h0 (.inr rfl))
      have b := (vb z (by positivity) (hs.1 z) hs.2).trans (up (by positivity) (by omega : p2 + 2 ≤ p + p1 + p2 + 2) z)
      have := abs_add_le (V L s s1 s2 η.1 (⌊ϑ / η.1⌋₊ + 1) z - V L s s1 s2 η.1 ⌊ϑ / η.1⌋₊ z)
        (V L s s1 s2 η.1 ⌊ϑ / η.1⌋₊ z - f z)
      rw [sub_add_sub_cancel] at this
      rw [hn, add_mul, add_mul]
      unfold V at this a ⊢
      linarith
  refine ⟨f, p + p1 + p2 + 2, 2 * C + (2 * C1 + 2 * C2), by positivity, mf, fun z => ?_, fun η n h0 hn z => (key η n h0 hn z).trans ?_⟩
  · have a := key ⟨1, zero_le_one, le_rfl⟩ _ one_pos (.inl rfl) z
    have hh := hU ⟨1, zero_le_one, le_rfl⟩ _ (Ks_le t0 one_pos (.inl rfl))
    have b := vb (c := 0) (d := 0) z C0 (by rw [sub_zero]; exact hh.1.b0 z) (by rw [sub_zero]; exact hh.2)
    have b := b.trans (up (by positivity) (by omega : p + 2 ≤ p + p1 + p2 + 2) z)
    simp only [zero_div, zero_mul, sub_zero] at b
    refine (tri a b).trans_eq ?_
    simp only [mul_one]; ring
  · have w1 := (w0 s z).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h0.le) (by positivity)

/-- **The limit displacement of one coordinate.** -/
theorem disp_lim (P : Pot L s s1 s2 s3 M) {ϑ : ℝ} (t0 : 0 ≤ ϑ) : ∃ (f : Z → ℝ) (C : ℝ), 0 ≤ C ∧ Measurable f ∧
    (∀ z, |f z| ≤ C * w s z) ∧
    ∀ (η : Eta) (n : ℕ), 0 < η.1 → Ks ϑ η.1 n → ∀ z, |(((S s η.1)^[n] z).1 - z.1) - f z| ≤ C * η.1 * w s z := by
  have M0 := P.M0
  obtain ⟨C, C0, hC⟩ := path_diff P (ϑ + 1)
  obtain ⟨E, E1, hE⟩ := iter_unif P (ϑ + 1)
  have mem : ϑ ∈ Set.Icc 0 (ϑ + 1) := ⟨t0, by linarith⟩
  obtain ⟨f, mf, hf⟩ := lim_of (s := s) (F := fun η z => (pa s η z ϑ).1 - z.1) (K := C) (p := 1)
    (fun η h0 => (measurable_fst.comp ((cont_S P η.1).iterate _).measurable).sub measurable_fst) (fun η η' h0 h0' z => by
      have := (norm_fst_le _).trans (hC η η' z h0 h0' ϑ mem)
      rw [pow_one, sub_sub_sub_cancel_right]; exact this)
  have st : ∀ (η : Eta) (n : ℕ), (n + 1 : ℕ) * η.1 ≤ ϑ + 1 → ∀ z, ‖(S s η.1)^[n + 1] z - (S s η.1)^[n] z‖ ≤
      2 * M * E * η.1 * w s z := fun η n hn z => by
    have e0 := η.2.1
    have hn' : n * η.1 ≤ ϑ + 1 := le_trans (by push_cast; nlinarith) hn
    rw [Function.iterate_succ_apply', S_eq, add_sub_cancel_left, norm_smul, norm_eq_abs, abs_of_nonneg e0]
    calc _ ≤ η.1 * (2 * M * (E * w s z)) := by
          gcongr; exact (norm_Q P e0 η.2.2 _).trans (by gcongr; exact (hE η.1 n e0 η.2.2 hn').2 z)
      _ = _ := by ring
  have key : ∀ (η : Eta) (n : ℕ), 0 < η.1 → Ks ϑ η.1 n → ∀ z,
      |(((S s η.1)^[n] z).1 - z.1) - f z| ≤ (C + 2 * M * E) * η.1 * w s z := fun η n h0 hn z => by
    have w1 := (w0 s z).le
    have a := hf η h0 z
    rw [pow_one] at a
    have z0 : 0 ≤ 2 * M * E * η.1 * w s z := by have := h0.le; positivity
    rcases hn with rfl | hn
    · rw [add_mul, add_mul]; unfold pa at a; linarith
    · have b := (norm_fst_le _).trans (st η _ (Ks_le t0 h0 (.inr rfl)) z)
      rw [Prod.fst_sub, norm_eq_abs] at b
      have := abs_add_le (((S s η.1)^[⌊ϑ / η.1⌋₊ + 1] z).1 - ((S s η.1)^[⌊ϑ / η.1⌋₊] z).1)
        ((((S s η.1)^[⌊ϑ / η.1⌋₊] z).1 - z.1) - f z)
      rw [show ∀ a b c d : ℝ, a - b + (b - c - d) = a - c - d from fun a b c d => by ring] at this
      rw [hn, add_mul, add_mul]
      unfold pa at a; linarith
  have nr : ∀ (η : Eta) (n : ℕ), n * η.1 ≤ ϑ + 1 → ∀ z, ‖(S s η.1)^[n] z - z‖ ≤ (ϑ + 1) * (2 * M * E * w s z) := fun η n hn z => by
    have w1 := (w0 s z).le
    have e0 := η.2.1
    rw [← sum_Q]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _j ∈ range n, η.1 * (2 * M * E * w s z) := by
          refine sum_le_sum fun j hj => ?_
          have hj' : j * η.1 ≤ ϑ + 1 := le_trans (by
            have : (j : ℝ) ≤ n := by exact_mod_cast (mem_range.mp hj).le
            gcongr) hn
          rw [norm_smul, norm_eq_abs, abs_of_nonneg e0]
          gcongr
          refine (norm_Q P e0 η.2.2 _).trans ?_
          calc _ ≤ 2 * M * (E * w s z) := by gcongr; exact (hE η.1 j e0 η.2.2 hj').2 z
            _ = _ := by ring
      _ = (n * η.1) * (2 * M * E * w s z) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ _ := by gcongr
  refine ⟨f, (C + 2 * M * E) + (ϑ + 1) * (2 * M * E), by positivity, mf, fun z => ?_, fun η n h0 hn z => (key η n h0 hn z).trans ?_⟩
  · have a := key ⟨1, zero_le_one, le_rfl⟩ _ one_pos (.inl rfl) z
    have b := (norm_fst_le _).trans (nr ⟨1, zero_le_one, le_rfl⟩ _ (Ks_le t0 one_pos (.inl rfl)) z)
    rw [Prod.fst_sub, norm_eq_abs] at b
    refine (tri a b).trans_eq ?_
    simp only [mul_one]; ring
  · have : 0 ≤ (ϑ + 1) * (2 * M * E) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h0.le) (w0 s z).le

end RTS.CoordLimit
