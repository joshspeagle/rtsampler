import RTS.Dynamics.ProductTargets.LeapfrogCoordinate

/-!
# Functions of controlled growth and the energy error of one leapfrog step (paper: `thm:product`)

`GB p C f`: `f` and its derivative grow at most like `C w^p`, and the derivative is Lipschitz at distances
below `w` with a constant of this growth. The energy error of a leapfrog step divided by `η³` is of this
class, uniformly in `η`.
-/

open Real MeasureTheory

namespace RTS.LeapFun

open ScoreMoments LeapMap

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ}

structure GB (s : ℝ → ℝ) (p : ℕ) (C : ℝ) (f : Z → ℝ) : Prop where
  diff : Differentiable ℝ f
  b0 : ∀ z, |f z| ≤ C * w s z ^ p
  b1 : ∀ z, ‖fderiv ℝ f z‖ ≤ C * w s z ^ p
  l1 : ∀ z z', ‖z' - z‖ ≤ w s z → ‖fderiv ℝ f z' - fderiv ℝ f z‖ ≤ C * w s z ^ p * ‖z' - z‖

/-- The factor by which `w` grows over a distance `w`. -/
noncomputable def BB (M : ℝ) : ℝ := 1 + 2 * M

theorem w_near (P : Pot L s s1 s2 s3 M) {z z' : Z} (h : ‖z' - z‖ ≤ w s z) : w s z' ≤ BB M * w s z := by
  have M0 := P.M0
  refine (w_lip P z z').trans ?_
  have : 2 * M * ‖z' - z‖ ≤ 2 * M * w s z := by gcongr
  unfold BB; linarith

theorem BB1 (P : Pot L s s1 s2 s3 M) : 1 ≤ BB M := by have := P.M0; unfold BB; linarith

theorem w_seg (P : Pot L s s1 s2 s3 M) {z z' y : Z} (hz : ‖z' - z‖ ≤ w s z) (hy : y ∈ segment ℝ z z') :
    w s y ≤ BB M * w s z ∧ ‖y - z‖ ≤ ‖z' - z‖ := by
  have a : ‖y - z‖ ≤ ‖z' - z‖ := by
    rw [segment_eq_image'] at hy
    obtain ⟨t, ⟨t0, t1⟩, rfl⟩ := hy
    simp only [add_sub_cancel_left]
    rw [norm_smul, norm_eq_abs, abs_of_nonneg t0]
    exact mul_le_of_le_one_left (norm_nonneg _) t1
  exact ⟨w_near P (a.trans hz), a⟩

namespace GB

variable {p q : ℕ} {C D : ℝ} {f g : Z → ℝ}

theorem nonneg (h : GB s p C f) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h.b0 0)) (pow_pos (w0 s 0) p)

theorem mono (h : GB s p C f) (hp : p ≤ q) (hC : C ≤ D) : GB s q D f := by
  have C0 := h.nonneg
  have D0 := C0.trans hC
  have a : ∀ z, C * w s z ^ p ≤ D * w s z ^ q := fun z =>
    mul_le_mul hC (pow_le_pow_right₀ (one_le_w s z) hp) (pow_nonneg (w0 s z).le _) D0
  exact ⟨h.diff, fun z => (h.b0 z).trans (a z), fun z => (h.b1 z).trans (a z), fun z z' hz =>
    (h.l1 z z' hz).trans (mul_le_mul_of_nonneg_right (a z) (norm_nonneg _))⟩

theorem add (h : GB s p C f) (k : GB s p D g) : GB s p (C + D) fun z => f z + g z := by
  have d : ∀ z, HasFDerivAt (fun z => f z + g z) (fderiv ℝ f z + fderiv ℝ g z) z := fun z =>
    (h.diff z).hasFDerivAt.add (k.diff z).hasFDerivAt
  refine ⟨fun z => (d z).differentiableAt, fun z => ?_, fun z => ?_, fun z z' hz => ?_⟩
  · rw [add_mul]; exact (abs_add_le _ _).trans (add_le_add (h.b0 z) (k.b0 z))
  · rw [(d z).fderiv, add_mul]; exact (norm_add_le _ _).trans (add_le_add (h.b1 z) (k.b1 z))
  · rw [(d z).fderiv, (d z').fderiv, add_sub_add_comm, add_mul, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.l1 z z' hz) (k.l1 z z' hz))

theorem const_mul (h : GB s p C f) (c : ℝ) : GB s p (|c| * C) fun z => c * f z := by
  have d : ∀ z, HasFDerivAt (fun z => c * f z) (c • fderiv ℝ f z) z := fun z => (h.diff z).hasFDerivAt.const_mul c
  refine ⟨fun z => (d z).differentiableAt, fun z => ?_, fun z => ?_, fun z z' hz => ?_⟩
  · rw [abs_mul, mul_assoc]; gcongr; exact h.b0 z
  · rw [(d z).fderiv, norm_smul, norm_eq_abs, mul_assoc]; gcongr; exact h.b1 z
  · have e : c • fderiv ℝ f z' - c • fderiv ℝ f z = c • (fderiv ℝ f z' - fderiv ℝ f z) := by module
    rw [(d z).fderiv, (d z').fderiv, e, norm_smul, norm_eq_abs, mul_assoc, mul_assoc, ← mul_assoc C]
    gcongr; exact h.l1 z z' hz

/-- First-order bound for nearby points. -/
theorem dist (h : GB s p C f) (P : Pot L s s1 s2 s3 M) {z z' : Z} (hz : ‖z' - z‖ ≤ w s z) :
    |f z' - f z| ≤ C * BB M ^ p * w s z ^ p * ‖z' - z‖ := by
  have C0 := h.nonneg
  rw [mul_assoc C, ← mul_pow]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (s := segment ℝ z z') (fun x _ => h.diff x)
    (fun y hy => (h.b1 y).trans (by
      have := (w_seg P hz hy).1
      have := (w0 s y).le
      gcongr)) (convex_segment _ _) (left_mem_segment ℝ z z') (right_mem_segment ℝ z z')

/-- Second-order bound for nearby points. -/
theorem taylor (h : GB s p C f) (P : Pot L s s1 s2 s3 M) {z z' : Z} (hz : ‖z' - z‖ ≤ w s z) :
    |f z' - f z - fderiv ℝ f z (z' - z)| ≤ C * w s z ^ p * ‖z' - z‖ ^ 2 := by
  have C0 := h.nonneg
  have w1 := (w0 s z).le
  have := Convex.norm_image_sub_le_of_norm_fderiv_le' (s := segment ℝ z z') (φ := fderiv ℝ f z)
    (C := C * w s z ^ p * ‖z' - z‖) (fun x _ => h.diff x)
    (fun y hy => by
      obtain ⟨_, b⟩ := w_seg P hz hy
      exact (h.l1 z y (b.trans hz)).trans (by gcongr))
    (convex_segment _ _) (left_mem_segment ℝ z z') (right_mem_segment ℝ z z')
  refine (le_of_eq_of_le rfl this).trans_eq ?_
  ring

theorem mul (h : GB s p C f) (k : GB s q D g) (P : Pot L s s1 s2 s3 M) :
    GB s (p + q) (2 * (C * D) * (BB M ^ p + BB M ^ q)) fun z => f z * g z := by
  have C0 := h.nonneg
  have D0 := k.nonneg
  have B1 := BB1 P
  have bp : 1 ≤ BB M ^ p := one_le_pow₀ B1
  have bq : 1 ≤ BB M ^ q := one_le_pow₀ B1
  have CD : 0 ≤ C * D := by positivity
  have d : ∀ z, HasFDerivAt (fun z => f z * g z) (f z • fderiv ℝ g z + g z • fderiv ℝ f z) z := fun z =>
    (h.diff z).hasFDerivAt.mul (k.diff z).hasFDerivAt
  refine ⟨fun z => (d z).differentiableAt, fun z => ?_, fun z => ?_, fun z z' hz => ?_⟩
  · have w1 := (w0 s z).le
    rw [abs_mul]
    calc _ ≤ (C * w s z ^ p) * (D * w s z ^ q) := by gcongr; exacts [h.b0 z, k.b0 z]
      _ = 2 * (C * D) * (1 / 2) * w s z ^ (p + q) := by ring
      _ ≤ _ := by gcongr; linarith
  · have w1 := (w0 s z).le
    rw [(d z).fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs]
    calc _ ≤ (C * w s z ^ p) * (D * w s z ^ q) + (D * w s z ^ q) * (C * w s z ^ p) := by
          gcongr; exacts [h.b0 z, k.b1 z, k.b0 z, h.b1 z]
      _ = 2 * (C * D) * 1 * w s z ^ (p + q) := by ring
      _ ≤ _ := by gcongr; linarith
  · have w1 := (w0 s z).le
    have w2 := (w0 s z').le
    have wn := w_near P hz
    have N := norm_nonneg (z' - z)
    rw [(d z).fderiv, (d z').fderiv]
    have e : f z' • fderiv ℝ g z' + g z' • fderiv ℝ f z' - (f z • fderiv ℝ g z + g z • fderiv ℝ f z) =
        (f z' • (fderiv ℝ g z' - fderiv ℝ g z) + (f z' - f z) • fderiv ℝ g z) +
        (g z' • (fderiv ℝ f z' - fderiv ℝ f z) + (g z' - g z) • fderiv ℝ f z) := by module
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    rw [norm_smul, norm_smul, norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, norm_eq_abs, norm_eq_abs]
    have f1 : |f z'| ≤ C * (BB M * w s z) ^ p := (h.b0 z').trans (by gcongr)
    have g1 : |g z'| ≤ D * (BB M * w s z) ^ q := (k.b0 z').trans (by gcongr)
    calc _ ≤ ((C * (BB M * w s z) ^ p) * (D * w s z ^ q * ‖z' - z‖) +
            (C * BB M ^ p * w s z ^ p * ‖z' - z‖) * (D * w s z ^ q)) +
          ((D * (BB M * w s z) ^ q) * (C * w s z ^ p * ‖z' - z‖) +
            (D * BB M ^ q * w s z ^ q * ‖z' - z‖) * (C * w s z ^ p)) := by
          gcongr
          exacts [k.l1 z z' hz, h.dist P hz, k.b1 z, h.l1 z z' hz, k.dist P hz, h.b1 z]
      _ = _ := by rw [mul_pow, mul_pow]; ring

/-- Composition with a map of bounded derivative. -/
theorem comp (h : GB s p C f) (P : Pot L s s1 s2 s3 M) {T : Z → Z} {E : ℝ} (E1 : 1 ≤ E) (hT : LB E T)
    (wT : ∀ z, w s (T z) ≤ E * w s z) : GB s p (3 * C * E ^ (p + 2) * BB M ^ p) fun z => f (T z) := by
  have C0 := h.nonneg
  have B1 := BB1 P
  have bp : 1 ≤ BB M ^ p := one_le_pow₀ B1
  have Ep : 1 ≤ E ^ p := one_le_pow₀ E1
  have d : ∀ z, HasFDerivAt (fun z => f (T z)) ((fderiv ℝ f (T z)).comp (fderiv ℝ T z)) z := fun z =>
    (h.diff (T z)).hasFDerivAt.comp z (hT.diff z).hasFDerivAt
  have wp : ∀ z, w s (T z) ^ p ≤ E ^ p * w s z ^ p := fun z => by
    rw [← mul_pow]; have := (w0 s (T z)).le; gcongr; exact wT z
  have E2 : ∀ k ≤ 2, C * E ^ p * E ^ k ≤ 3 * C * E ^ (p + 2) * BB M ^ p := fun k hk => by
    calc _ ≤ C * E ^ p * E ^ 2 := by gcongr
      _ = 1 * (C * E ^ (p + 2)) * 1 := by ring
      _ ≤ 3 * (C * E ^ (p + 2)) * BB M ^ p := by gcongr; norm_num
      _ = _ := by ring
  refine ⟨fun z => (d z).differentiableAt, fun z => ?_, fun z => ?_, fun z z' hz => ?_⟩
  · have w1 := (w0 s z).le
    calc _ ≤ C * w s (T z) ^ p := h.b0 _
      _ ≤ C * (E ^ p * w s z ^ p) := by gcongr; exact wp z
      _ = C * E ^ p * E ^ 0 * w s z ^ p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (E2 0 (by norm_num)) (by positivity)
  · have w1 := (w0 s z).le
    rw [(d z).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ C * (E ^ p * w s z ^ p) * E := by
          gcongr; exacts [(h.b1 _).trans (by gcongr; exact wp z), hT.b z]
      _ = C * E ^ p * E ^ 1 * w s z ^ p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (E2 1 (by norm_num)) (by positivity)
  · have w1 := (w0 s z).le
    have w2 := (w0 s z').le
    have wn := w_near P hz
    obtain ⟨N, hN⟩ : ∃ N, N = ‖z' - z‖ := ⟨_, rfl⟩
    have N0 : 0 ≤ N := hN ▸ norm_nonneg _
    have dT := hT.dist z' z
    rw [← hN] at dT ⊢
    rw [(d z).fderiv, (d z').fderiv]
    have e : (fderiv ℝ f (T z')).comp (fderiv ℝ T z') - (fderiv ℝ f (T z)).comp (fderiv ℝ T z) =
        (fderiv ℝ f (T z') - fderiv ℝ f (T z)).comp (fderiv ℝ T z') +
          (fderiv ℝ f (T z)).comp (fderiv ℝ T z' - fderiv ℝ T z) := by
      ext <;> simp
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
      (ContinuousLinearMap.opNorm_comp_le _ _)).trans ?_)
    have a : ‖fderiv ℝ f (T z') - fderiv ℝ f (T z)‖ ≤ 2 * (C * E ^ p * BB M ^ p * w s z ^ p) * (E * N) := by
      have X : 0 ≤ C * E ^ p * w s z ^ p := by positivity
      by_cases c : ‖T z' - T z‖ ≤ w s (T z)
      · calc _ ≤ C * w s (T z) ^ p * ‖T z' - T z‖ := h.l1 _ _ c
          _ ≤ C * (E ^ p * w s z ^ p) * (E * N) := by gcongr; exact wp z
          _ = 1 * (C * E ^ p * w s z ^ p * 1) * (E * N) := by ring
          _ ≤ 2 * (C * E ^ p * w s z ^ p * BB M ^ p) * (E * N) := by gcongr; norm_num
          _ = _ := by ring
      · have one : 1 ≤ E * N := by linarith [one_le_w s (T z)]
        calc _ ≤ C * w s (T z') ^ p + C * w s (T z) ^ p :=
              (norm_sub_le _ _).trans (add_le_add (h.b1 _) (h.b1 _))
          _ ≤ C * (E ^ p * (BB M * w s z) ^ p) + C * (E ^ p * (1 * w s z) ^ p) := by
              gcongr
              · exact (wp z').trans (by gcongr)
              · rw [one_mul]; exact wp z
          _ ≤ C * (E ^ p * (BB M * w s z) ^ p) + C * (E ^ p * (BB M * w s z) ^ p) := by gcongr
          _ = 2 * (C * E ^ p * BB M ^ p * w s z ^ p) * 1 := by rw [mul_pow]; ring
          _ ≤ _ := by gcongr
    have b := hT.l z' z
    rw [← hN] at b
    calc _ ≤ 2 * (C * E ^ p * BB M ^ p * w s z ^ p) * (E * N) * E + C * (E ^ p * w s z ^ p) * (E * N) := by
          gcongr
          exacts [hT.b z', (h.b1 _).trans (by gcongr; exact wp z)]
      _ = 2 * (C * E ^ (p + 2) * BB M ^ p) * (w s z ^ p * N) + C * E ^ p * E ^ 1 * 1 * (w s z ^ p * N) := by ring
      _ ≤ 2 * (C * E ^ (p + 2) * BB M ^ p) * (w s z ^ p * N) + C * E ^ p * E ^ 2 * BB M ^ p * (w s z ^ p * N) := by
          gcongr <;> norm_num
      _ = _ := by ring

end GB

/-- A bounded function of class `LB` has growth zero. -/
theorem of_lb {C : ℝ} {f : Z → ℝ} (h : LB C f) (b : ∀ z, |f z| ≤ C) : GB s 0 C f :=
  ⟨h.diff, fun z => by simpa using b z, fun z => by simpa using h.b z, fun z z' _ => by simpa using h.l z' z⟩

/-- A function of class `LB` with linear growth. -/
theorem of_lb1 {C : ℝ} {f : Z → ℝ} (h : LB C f) (b : ∀ z, |f z| ≤ C * w s z) : GB s 1 C f := by
  have C0 := h.nonneg
  have e : ∀ z, C ≤ C * w s z ^ 1 := fun z => by rw [pow_one]; nlinarith [one_le_w s z]
  exact ⟨h.diff, fun z => by simpa using b z, fun z => (h.b z).trans (e z), fun z z' _ =>
    (h.l z' z).trans (mul_le_mul_of_nonneg_right (e z) (norm_nonneg _))⟩

/-- A family of functions with uniform bounds. -/
def UB {ι : Type*} (s : ℝ → ℝ) (f : ι → Z → ℝ) : Prop := ∃ p C, ∀ i, GB s p C (f i)

namespace UB

variable {ι : Type*} {f g : ι → Z → ℝ}

theorem add (h : UB s f) (k : UB s g) : UB s fun i z => f i z + g i z := by
  obtain ⟨p, C, h⟩ := h
  obtain ⟨q, D, k⟩ := k
  exact ⟨max p q, C + D, fun i => ((h i).mono (le_max_left _ _) le_rfl).add ((k i).mono (le_max_right _ _) le_rfl)⟩

theorem mul (h : UB s f) (k : UB s g) (P : Pot L s s1 s2 s3 M) : UB s fun i z => f i z * g i z := by
  obtain ⟨p, C, h⟩ := h
  obtain ⟨q, D, k⟩ := k
  exact ⟨_, _, fun i => (h i).mul (k i) P⟩

theorem const_mul (h : UB s f) {c : ι → ℝ} {K : ℝ} (hc : ∀ i, |c i| ≤ K) : UB s fun i z => c i * f i z := by
  obtain ⟨p, C, h⟩ := h
  exact ⟨p, K * C, fun i => ((h i).const_mul (c i)).mono le_rfl (mul_le_mul_of_nonneg_right (hc i) (h i).nonneg)⟩

theorem reindex {κ : Type*} (h : UB s f) (e : κ → ι) : UB s fun k => f (e k) := by
  obtain ⟨p, C, h⟩ := h
  exact ⟨p, C, fun k => h _⟩

end UB

/-- Composition of two maps with bounded derivatives. -/
theorem LB_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {C D : ℝ} {T : Z → Z} {f : Z → F} (h : LB D f)
    (k : LB C T) : LB (D * C + D * C * C) fun z => f (T z) := by
  have C0 := k.nonneg
  have D0 := h.nonneg
  have d : ∀ z, HasFDerivAt (fun z => f (T z)) ((fderiv ℝ f (T z)).comp (fderiv ℝ T z)) z := fun z =>
    (h.diff (T z)).hasFDerivAt.comp z (k.diff z).hasFDerivAt
  refine ⟨fun z => (d z).differentiableAt, fun z => ?_, fun z z' => ?_⟩
  · rw [(d z).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ D * C := by gcongr; exacts [h.b _, k.b z]
      _ ≤ _ := by have : 0 ≤ D * C * C := by positivity
                  linarith
  · rw [(d z).fderiv, (d z').fderiv]
    have e : (fderiv ℝ f (T z)).comp (fderiv ℝ T z) - (fderiv ℝ f (T z')).comp (fderiv ℝ T z') =
        (fderiv ℝ f (T z)).comp (fderiv ℝ T z - fderiv ℝ T z') +
          (fderiv ℝ f (T z) - fderiv ℝ f (T z')).comp (fderiv ℝ T z') := by
      refine ContinuousLinearMap.ext fun x => ?_
      simp only [_root_.sub_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
        _root_.map_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
      (ContinuousLinearMap.opNorm_comp_le _ _)).trans ?_)
    calc _ ≤ D * (C * ‖z - z'‖) + D * (C * ‖z - z'‖) * C := by
          gcongr
          exacts [h.b _, k.l z z', (h.l _ _).trans (by gcongr; exact k.dist z z'), k.b z']
      _ = _ := by ring

/-! ### The Taylor remainder of the potential -/

/-- `∫₀¹ (1-r)²/2 (-s2 (y + r d)) dr`. -/
noncomputable def Rm (s2 : ℝ → ℝ) (z : Z) : ℝ := ∫ r in (0 : ℝ)..1, (1 - r) ^ 2 / 2 * -s2 (z.1 + r * z.2)

theorem rem_lb (P : Pot L s s1 s2 s3 M) (m3 : Continuous s3) : LB (4 * M) (Rm s2) ∧ ∀ z, |Rm s2 z| ≤ 4 * M := by
  have M0 := P.M0
  let ℓ : ℝ → Z →L[ℝ] ℝ := fun r => fst' + r • snd'
  have nℓ : ∀ r ∈ Set.uIoc (0 : ℝ) 1, ‖ℓ r‖ ≤ 2 := fun r hr => by
    rw [Set.uIoc_of_le zero_le_one] at hr
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_eq_abs, abs_of_pos hr.1]
    nlinarith [n1, n2, hr.1, hr.2, norm_nonneg (snd' : Z →L[ℝ] ℝ)]
  have cℓ : Continuous ℓ := by fun_prop
  have eℓ : ∀ r z, ℓ r z = z.1 + r * z.2 := fun r z => by simp [ℓ]
  have wt : ∀ r ∈ Set.uIoc (0 : ℝ) 1, |(1 - r) ^ 2 / 2| ≤ 1 := fun r hr => by
    rw [Set.uIoc_of_le zero_le_one] at hr
    rw [abs_of_nonneg (by positivity)]
    nlinarith [hr.1, hr.2]
  let G : Z → ℝ → Z →L[ℝ] ℝ := fun z r => ((1 - r) ^ 2 / 2 * -s3 (z.1 + r * z.2)) • ℓ r
  have cG : ∀ z, Continuous (G z) := fun z => by fun_prop
  have cs2 := P.c2
  have dI : ∀ z, HasFDerivAt (Rm s2) (∫ r in (0 : ℝ)..1, G z r) z := fun z => by
    refine (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := G)
      (bound := fun _ => 1 * M * 2) (s := Set.univ) Filter.univ_mem (.of_forall fun x => ?_) ?_ ?_ ?_ ?_ ?_)
    · exact (by fun_prop : Continuous fun r => (1 - r) ^ 2 / 2 * -s2 (x.1 + r * x.2)).aestronglyMeasurable
    · exact (by fun_prop : Continuous fun r => (1 - r) ^ 2 / 2 * -s2 (z.1 + r * z.2)).intervalIntegrable _ _
    · exact (cG z).aestronglyMeasurable
    · refine .of_forall fun r hr x _ => ?_
      rw [norm_smul, norm_mul, norm_eq_abs, norm_eq_abs, abs_neg]
      gcongr
      exacts [wt r hr, P.b3 _, nℓ r hr]
    · exact continuous_const.intervalIntegrable _ _
    · refine .of_forall fun r hr x _ => ?_
      have a : HasFDerivAt (fun z : Z => z.1 + r * z.2) (ℓ r) x := by
        have := (ℓ r).hasFDerivAt (x := x)
        exact this.congr_of_eventuallyEq (.of_forall fun z => (eℓ r z).symm)
      have k : HasFDerivAt (fun z : Z => s2 (z.1 + r * z.2)) (s3 (x.1 + r * x.2) • ℓ r) x :=
        (P.d3 (x.1 + r * x.2)).comp_hasFDerivAt x a
      refine (k.fun_neg.const_mul ((1 - r) ^ 2 / 2)).congr_fderiv ?_
      change ((1 - r) ^ 2 / 2) • -(s3 (x.1 + r * x.2) • ℓ r) = ((1 - r) ^ 2 / 2 * -s3 (x.1 + r * x.2)) • ℓ r
      module
  refine ⟨⟨fun z => (dI z).differentiableAt, fun z => ?_, fun z z' => ?_⟩, fun z => ?_⟩
  · rw [(dI z).fderiv]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 * M * 2) fun r hr => ?_).trans ?_
    · rw [norm_smul, norm_mul, norm_eq_abs, norm_eq_abs, abs_neg]
      gcongr
      exacts [wt r hr, P.b3 _, nℓ r hr]
    · norm_num; linarith
  · rw [(dI z).fderiv, (dI z').fderiv, ← intervalIntegral.integral_sub ((cG z).intervalIntegrable _ _)
      ((cG z').intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 * (M * (2 * ‖z - z'‖)) * 2)
      fun r hr => ?_).trans ?_
    · have e : G z r - G z' r = ((1 - r) ^ 2 / 2 * (s3 (z'.1 + r * z'.2) - s3 (z.1 + r * z.2))) • ℓ r := by
        change ((1 - r) ^ 2 / 2 * -s3 (z.1 + r * z.2)) • ℓ r - ((1 - r) ^ 2 / 2 * -s3 (z'.1 + r * z'.2)) • ℓ r = _
        module
      rw [e, norm_smul, norm_mul, norm_eq_abs, norm_eq_abs]
      have k : |s3 (z'.1 + r * z'.2) - s3 (z.1 + r * z.2)| ≤ M * (2 * ‖z - z'‖) := by
        refine (P.l3 _ _).trans ?_
        rw [← eℓ, ← eℓ, ← _root_.map_sub, norm_sub_rev z z']
        gcongr
        exact ((ℓ r).le_opNorm _).trans (by gcongr; exact nℓ r hr)
      gcongr
      exacts [wt r hr, nℓ r hr]
    · have := norm_nonneg (z - z'); norm_num; nlinarith
  · rw [← norm_eq_abs, Rm]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 * M) fun r hr => ?_).trans ?_
    · rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_neg]
      gcongr
      exacts [wt r hr, P.b2 _]
    · norm_num; linarith

/-- Taylor's formula of third order for the potential. -/
theorem taylor3 (P : Pot L s s1 s2 s3 M) (y d : ℝ) :
    L (y + d) - L y + s y * d = -(1 / 2) * s1 y * d ^ 2 + d ^ 3 * Rm s2 (y, d) := by
  let ψ : ℝ → ℝ := fun r => L (y + r * d) - (1 - r) * d * s (y + r * d) - (1 - r) ^ 2 / 2 * d ^ 2 * s1 (y + r * d)
  have a : ∀ r, HasDerivAt (fun r => y + r * d) d r := fun r => by
    simpa using ((hasDerivAt_id' r).mul_const d).const_add y
  have o : ∀ r, HasDerivAt (fun r : ℝ => 1 - r) (-1) r := fun r => by simpa using (hasDerivAt_id' r).const_sub 1
  have h : ∀ r, HasDerivAt ψ (d ^ 3 * ((1 - r) ^ 2 / 2 * -s2 (y + r * d))) r := fun r => by
    have k0 := (P.d0 (y + r * d)).comp r (a r)
    have k0 : HasDerivAt (fun r => L (y + r * d)) (-s (y + r * d) * d) r := k0
    have j1 : HasDerivAt (fun r => s (y + r * d)) (s1 (y + r * d) * d) r := (P.d1 (y + r * d)).comp r (a r)
    have j2 : HasDerivAt (fun r => s1 (y + r * d)) (s2 (y + r * d) * d) r := (P.d2 (y + r * d)).comp r (a r)
    have k1 := ((o r).mul_const d).fun_mul j1
    have k2 := ((((o r).fun_pow 2).div_const 2).mul_const (d ^ 2)).fun_mul j2
    have := (k0.fun_sub k1).fun_sub k2
    convert this using 1
    norm_num; ring
  have cs2 := P.c2
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun r _ => h r)
    ((by fun_prop : Continuous fun r => d ^ 3 * ((1 - r) ^ 2 / 2 * -s2 (y + r * d))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at this
  simp only [Rm]
  rw [this]
  simp only [ψ]
  ring_nf

end RTS.LeapFun
