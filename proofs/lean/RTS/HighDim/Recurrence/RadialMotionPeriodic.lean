import RTS.Dynamics.Flow.RadialTargetFlow
import RTS.Dynamics.PolarGaussian.GaussianPolarStart

/-!
# The radial motion on a radial target is periodic (paper: `res:recurrence`)

`L(x) = g(|x|²)` with `g` convex on `[0, ∞)` and `g'(r₁) > 0` for some `r₁`. Along a ray with `m = R - q² > 0`, `q` vanishes at
arbitrarily late times (`zero_after`), the motion is symmetric about every zero of `q`, and `(R, q)` is periodic
(`periodic_orbit`). `period` is the least positive period, and `1` on the orbits with constant `(R, q)`. It is measurable
and constant along orbits.
-/

open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace Topology

namespace RTS.LargePeriod

open RTS.Sampler RTS.FlowMap RTS.FlowInvariance RTS.FlowRadial

/-! ### The planar system -/

section planar

variable {R q a : ℝ → ℝ}

/-- If `R' = 2q`, `q' = a`, `a` decreases with `R`, and `R` is bounded above, then a positive `q` vanishes later. -/
theorem zero_after (dR : ∀ t, HasDerivAt R (2 * q t) t) (dq : ∀ t, HasDerivAt q (a t) t) (mono : ∀ s t, R s ≤ R t → a t ≤ a s)
    {B : ℝ} (bR : ∀ t, R t ≤ B) {t₀ : ℝ} (h0 : 0 < q t₀) : ∃ t > t₀, q t = 0 := by
  by_contra H
  push Not at H
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun t => (dq t).continuousAt
  have cR : Continuous R := continuous_iff_continuousAt.mpr fun t => (dR t).continuousAt
  have pos : ∀ t, t₀ ≤ t → 0 < q t := fun t ht => by
    by_contra h
    push Not at h
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc' ht cq.continuousOn ⟨h, h0.le⟩
    rcases eq_or_lt_of_le hs.1 with rfl | h1
    · exact h0.ne' e
    · exact H s h1 e
  have conv : Convex ℝ (Ici t₀) := convex_Ici t₀
  have mR : MonotoneOn R (Ici t₀) := monotoneOn_of_deriv_nonneg conv cR.continuousOn
    (fun t _ => (dR t).differentiableAt.differentiableWithinAt) fun t ht => by
      rw [interior_Ici] at ht
      rw [(dR t).deriv]; have := pos t (le_of_lt ht); positivity
  have a0 : ∀ t, t₀ ≤ t → 0 ≤ a t := fun t₁ h1 => by
    by_contra h
    push Not at h
    have b : ∀ t, t₁ ≤ t → q t - q t₁ ≤ a t₁ * (t - t₁) := fun t ht =>
      (convex_Ici t₁).image_sub_le_mul_sub_of_deriv_le cq.continuousOn
        (fun s _ => (dq s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Ici] at hs
          rw [(dq s).deriv]
          exact mono _ _ (mR h1 (h1.trans (le_of_lt hs)) (le_of_lt hs))) t₁ self_mem_Ici t ht ht
    have h2 : t₁ ≤ t₁ + q t₁ / (-a t₁) := le_add_of_nonneg_right (div_nonneg (pos _ h1).le (by linarith))
    have h3 := b _ h2
    have e : a t₁ * (q t₁ / (-a t₁)) = -q t₁ := by have := h.ne; field_simp
    rw [add_sub_cancel_left, e] at h3
    have := pos _ (h1.trans h2)
    linarith
  have mq : ∀ t, t₀ ≤ t → q t₀ ≤ q t := fun t ht => (monotoneOn_of_deriv_nonneg conv cq.continuousOn
    (fun t _ => (dq t).differentiableAt.differentiableWithinAt) fun t ht => by
      rw [interior_Ici] at ht
      rw [(dq t).deriv]; exact a0 t (le_of_lt ht)) self_mem_Ici ht ht
  have lin : ∀ t, t₀ ≤ t → 2 * q t₀ * (t - t₀) ≤ R t - R t₀ := fun t ht =>
    conv.mul_sub_le_image_sub_of_le_deriv cR.continuousOn (fun s _ => (dR s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Ici] at hs
        rw [(dR s).deriv]; have := mq s (le_of_lt hs); linarith) t₀ self_mem_Ici t ht ht
  have h1 : t₀ ≤ t₀ + (B - R t₀ + 1) / (2 * q t₀) :=
    le_add_of_nonneg_right (div_nonneg (by linarith [bR t₀]) (by positivity))
  have h2 := lin _ h1
  rw [add_sub_cancel_left, mul_div_cancel₀ _ (by positivity : 2 * q t₀ ≠ 0)] at h2
  linarith [bR (t₀ + (B - R t₀ + 1) / (2 * q t₀))]

/-- A nonzero `q` vanishes later. -/
theorem zero_after' (dR : ∀ t, HasDerivAt R (2 * q t) t) (dq : ∀ t, HasDerivAt q (a t) t) (mono : ∀ s t, R s ≤ R t → a t ≤ a s)
    {B : ℝ} (bR : ∀ t, |R t| ≤ B) {t₀ : ℝ} (h0 : q t₀ ≠ 0) : ∃ t > t₀, q t = 0 := by
  rcases lt_or_gt_of_ne h0 with h | h
  · obtain ⟨t, h1, h2⟩ := zero_after (R := fun t => -R t) (q := fun t => -q t) (a := fun t => -a t) (B := B)
      (fun t => (dR t).neg.congr_deriv (by ring)) (fun t => (dq t).neg)
      (fun s t h => neg_le_neg (mono t s (neg_le_neg_iff.mp h))) (fun t => (neg_le_abs _).trans (bR t)) (t₀ := t₀) (by linarith)
    exact ⟨t, h1, neg_eq_zero.mp h2⟩
  · exact zero_after dR dq mono (fun t => (le_abs_self _).trans (bR t)) h

/-- `q` vanishes after every time, unless `q` and `q'` vanish together. -/
theorem zero_next (dR : ∀ t, HasDerivAt R (2 * q t) t) (dq : ∀ t, HasDerivAt q (a t) t) (mono : ∀ s t, R s ≤ R t → a t ≤ a s)
    {B : ℝ} (bR : ∀ t, |R t| ≤ B) (ne : ∀ t, q t = 0 → a t ≠ 0) (t₀ : ℝ) : ∃ t > t₀, q t = 0 := by
  by_cases h0 : q t₀ = 0
  · have h1 := (dq t₀).eventually_ne (c := 0) (ne t₀ h0)
    have h2 : ∀ᶠ t in 𝓝[>] t₀, q t ≠ 0 := h1.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
    obtain ⟨s, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
    obtain ⟨t, h5, h6⟩ := zero_after' dR dq mono bR h3
    exact ⟨t, lt_trans h4 h5, h6⟩
  · exact zero_after' dR dq mono bR h0

end planar

/-- `g' e^{2cg}` increases if `g` is convex. -/
theorem mono_prod {g g' : ℝ → ℝ} (dg : ∀ r, HasDerivAt g (g' r) r) (hm : MonotoneOn g' (Ici 0)) {c : ℝ} (hc : 0 ≤ c) {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) : g' r * exp (2 * c * g r) ≤ g' s * exp (2 * c * g s) := by
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t => (dg t).continuousAt
  have e1 := exp_pos (2 * c * g r)
  have e2 := exp_pos (2 * c * g s)
  have h1 : g' r ≤ g' s := hm hr (hr.trans hrs) hrs
  rcases le_total (g' r) 0 with h | h
  · rcases le_total 0 (g' s) with h' | h'
    · exact (mul_nonpos_of_nonpos_of_nonneg h e1.le).trans (mul_nonneg h' e2.le)
    · have anti : g s ≤ g r := by
        have := (convex_Icc r s).image_sub_le_mul_sub_of_deriv_le cg.continuousOn
          (fun t _ => (dg t).differentiableAt.differentiableWithinAt) (C := 0) (fun t ht => by
            rw [interior_Icc] at ht
            rw [(dg t).deriv]; exact (hm (hr.trans ht.1.le) (hr.trans hrs) ht.2.le).trans h') r (left_mem_Icc.mpr hrs) s
          (right_mem_Icc.mpr hrs) hrs
        linarith
      have e3 : exp (2 * c * g s) ≤ exp (2 * c * g r) := exp_le_exp.mpr (by nlinarith)
      nlinarith
  · have mono : g r ≤ g s := by
      have := (convex_Icc r s).mul_sub_le_image_sub_of_le_deriv cg.continuousOn
        (fun t _ => (dg t).differentiableAt.differentiableWithinAt) (C := 0) (fun t ht => by
          rw [interior_Icc] at ht
          rw [(dg t).deriv]; exact h.trans (hm hr (hr.trans ht.1.le) ht.1.le)) r (left_mem_Icc.mpr hrs) s
        (right_mem_Icc.mpr hrs) hrs
      linarith
    have e3 : exp (2 * c * g r) ≤ exp (2 * c * g s) := exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul h1 e3 e1.le (h.trans h1)

/-- The tangent at `r₁` lies below a convex `g`. -/
theorem tangent_le {g g' : ℝ → ℝ} (dg : ∀ r, HasDerivAt g (g' r) r) (hm : MonotoneOn g' (Ici 0)) {r₁ r : ℝ} (h1 : 0 ≤ r₁)
    (hr : 0 ≤ r) : g r₁ + g' r₁ * (r - r₁) ≤ g r := by
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t => (dg t).continuousAt
  rcases le_total r₁ r with h | h
  · have := (convex_Icc r₁ r).mul_sub_le_image_sub_of_le_deriv cg.continuousOn
      (fun t _ => (dg t).differentiableAt.differentiableWithinAt) (C := g' r₁) (fun t ht => by
        rw [interior_Icc] at ht
        rw [(dg t).deriv]; exact hm h1 (h1.trans ht.1.le) ht.1.le) r₁ (left_mem_Icc.mpr h) r (right_mem_Icc.mpr h) h
    linarith
  · have := (convex_Icc r r₁).image_sub_le_mul_sub_of_deriv_le cg.continuousOn
      (fun t _ => (dg t).differentiableAt.differentiableWithinAt) (C := g' r₁) (fun t ht => by
        rw [interior_Icc] at ht
        rw [(dg t).deriv]; exact hm (hr.trans ht.1.le) h1 ht.2.le) r (left_mem_Icc.mpr h) r₁ (right_mem_Icc.mpr h) h
    linarith

/-! ### The radial motion -/

section flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {g g' : ℝ → ℝ} {c : ℝ}

/-- The flow of the ray tracer on `L(x) = g(|x|²)`. -/
noncomputable def fl (c : ℝ) (g' : ℝ → ℝ) (t : ℝ) (z : Phase E) : Phase E := flow (fun x => c • rs g' x) t z

/-- `q' = 1 - 2 c g'(R) (R - q²)`. -/
noncomputable def acq (c : ℝ) (g' : ℝ → ℝ) (z : Phase E) : ℝ :=
  1 - 2 * c * g' (‖z.1‖ ^ 2) * (‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2)

section
variable (dg : ∀ r, HasDerivAt g (g' r) r) (hg' : LocallyLipschitz g')
include dg hg'

theorem fl_deriv (z : Phase E) (t : ℝ) :
    HasDerivAt (fun t => ‖(fl c g' t z).1‖ ^ 2) (2 * ⟪(fl c g' t z).1, ((fl c g' t z).2 : E)⟫) t ∧
    HasDerivAt (fun t => ⟪(fl c g' t z).1, ((fl c g' t z).2 : E)⟫) (acq c g' (fl c g' t z)) t := by
  obtain ⟨-, h1, h2, -⟩ := radial_targets (c := c) dg hg' z rfl
  exact ⟨h1 t, h2 t⟩

/-- `m = I e^{2cg(R)}` along the ray. -/
theorem fl_inv (z : Phase E) (t : ℝ) : ‖(fl c g' t z).1‖ ^ 2 - ⟪(fl c g' t z).1, ((fl c g' t z).2 : E)⟫ ^ 2 =
    (‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2) * exp (-(2 * c * g (‖z.1‖ ^ 2))) * exp (2 * c * g (‖(fl c g' t z).1‖ ^ 2)) := by
  obtain ⟨-, -, -, h⟩ := radial_targets (c := c) dg hg' z rfl
  have := h t
  change _ = (_ * exp _) * _
  rw [← this, mul_assoc, ← exp_add]
  simp [fl]

omit dg in
theorem fl_zero (z : Phase E) : fl c g' 0 z = z := flow_zero (lip_smul c (lip_rs hg')) z

omit dg in
theorem fl_add (s t : ℝ) (z : Phase E) : fl c g' (s + t) z = fl c g' t (fl c g' s z) := flow_add (lip_smul c (lip_rs hg')) s t z

omit dg in
theorem fl_cont : Continuous fun p : ℝ × Phase E => fl c g' p.1 p.2 := continuous_flow (lip_smul c (lip_rs hg'))

/-- `(R, q)` along the flow is determined by its start. -/
theorem fl_det {z z' : Phase E} (h : Rq z = Rq z') (t : ℝ) : Rq (fl c g' t z) = Rq (fl c g' t z') := reduced dg hg' h t

/-- The motion is symmetric about a zero of `q`. -/
theorem fl_symm (z : Phase E) {t₀ : ℝ} (h0 : ⟪(fl c g' t₀ z).1, ((fl c g' t₀ z).2 : E)⟫ = 0) (t : ℝ) :
    ‖(fl c g' (t₀ + t) z).1‖ ^ 2 = ‖(fl c g' (t₀ - t) z).1‖ ^ 2 ∧
      ⟪(fl c g' (t₀ + t) z).1, ((fl c g' (t₀ + t) z).2 : E)⟫ = -⟪(fl c g' (t₀ - t) z).1, ((fl c g' (t₀ - t) z).2 : E)⟫ := by
  have u := unique_global (lip_planar c hg') (γ := fun t => Rq (fl c g' (t₀ + t) z))
    (γ' := fun t => (‖(fl c g' (t₀ - t) z).1‖ ^ 2, -⟪(fl c g' (t₀ - t) z).1, ((fl c g' (t₀ - t) z).2 : E)⟫))
    (fun t => by
      obtain ⟨h1, h2⟩ := fl_deriv (c := c) dg hg' z (t₀ + t)
      exact (h1.comp_const_add t₀ t).prodMk (h2.comp_const_add t₀ t))
    (fun t => by
      obtain ⟨h1, h2⟩ := fl_deriv (c := c) dg hg' z (t₀ - t)
      refine ((h1.comp_const_sub t₀ t).prodMk (h2.comp_const_sub t₀ t).neg).congr_deriv ?_
      simp only [planar, acq, neg_neg]
      refine Prod.ext ?_ ?_ <;> simp only <;> ring)
    (by simp only [Rq, add_zero, sub_zero, h0, neg_zero]) t
  exact ⟨congrArg Prod.fst u, congrArg Prod.snd u⟩

/-- **The radial motion is periodic.** `g` is convex on `[0, ∞)`, `g'(r₁) > 0` for some `r₁ ≥ 0`, and `x` is not parallel to
`u`. -/
theorem periodic_orbit (hm : MonotoneOn g' (Ici 0)) {r₁ : ℝ} (h1 : 0 ≤ r₁) (hr₁ : 0 < g' r₁) (hc : 0 < c) {z : Phase E}
    (hz : 0 < ‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2) : ∃ P > 0, ∀ t, Rq (fl c g' (t + P) z) = Rq (fl c g' t z) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, R = fun t => ‖(fl c g' t z).1‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ, q = fun t => ⟪(fl c g' t z).1, ((fl c g' t z).2 : E)⟫ := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = (‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2) * exp (-(2 * c * g (‖z.1‖ ^ 2))) := ⟨_, rfl⟩
  have I0 : 0 < I := by rw [hI]; positivity
  have R0 : ∀ t, 0 ≤ R t := fun t => by rw [hR]; positivity
  have inv : ∀ t, R t - q t ^ 2 = I * exp (2 * c * g (R t)) := fun t => by rw [hR, hq, hI]; exact fl_inv dg hg' z t
  have dR : ∀ t, HasDerivAt R (2 * q t) t := fun t => by rw [hR, hq]; exact (fl_deriv dg hg' z t).1
  have dq : ∀ t, HasDerivAt q (1 - 2 * c * I * (g' (R t) * exp (2 * c * g (R t)))) t := fun t => by
    have := (fl_deriv (c := c) dg hg' z t).2
    have e : acq c g' (fl c g' t z) = 1 - 2 * c * I * (g' (R t) * exp (2 * c * g (R t))) := by
      have := inv t
      have e2 : acq c g' (fl c g' t z) = 1 - 2 * c * g' (R t) * (R t - q t ^ 2) := by rw [hR, hq]; rfl
      rw [e2, this]; ring
    rw [e] at this; rw [hq]; exact this
  have mono : ∀ s t, R s ≤ R t → 1 - 2 * c * I * (g' (R t) * exp (2 * c * g (R t))) ≤
      1 - 2 * c * I * (g' (R s) * exp (2 * c * g (R s))) := fun s t h => by
    have := mul_le_mul_of_nonneg_left (mono_prod dg hm hc.le (R0 s) h) (by positivity : 0 ≤ 2 * c * I)
    linarith
  -- `R` is bounded
  obtain ⟨B, hB⟩ : ∃ B, ∀ t, |R t| ≤ B := by
    obtain ⟨A, hA⟩ : ∃ A, A = I * exp (2 * c * (g r₁ - g' r₁ * r₁)) := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β, β = 2 * c * g' r₁ := ⟨_, rfl⟩
    have A0 : 0 < A := by rw [hA]; positivity
    have β0 : 0 < β := by rw [hβ]; positivity
    refine ⟨2 / (A * β ^ 2), fun t => ?_⟩
    rw [abs_of_nonneg (R0 t), le_div_iff₀ (by positivity)]
    have k1 := inv t
    have k2 : exp (2 * c * (g r₁ - g' r₁ * r₁)) * exp (β * R t) ≤ exp (2 * c * g (R t)) := by
      rw [← exp_add]
      refine exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left (tangent_le dg hm h1 (R0 t)) (by positivity : 0 ≤ 2 * c)
      rw [hβ]; linarith
    have k3 := quadratic_le_exp_of_nonneg (mul_nonneg β0.le (R0 t))
    have k4 : A * exp (β * R t) ≤ R t := by
      have := mul_le_mul_of_nonneg_left k2 I0.le
      rw [hA]; nlinarith [sq_nonneg (q t)]
    have k5 : A * (β * R t) ^ 2 / 2 ≤ R t := by nlinarith [mul_nonneg β0.le (R0 t)]
    rcases eq_or_lt_of_le (R0 t) with h | h
    · rw [← h]; norm_num
    · have : (R t * (A * β ^ 2)) * R t ≤ 2 * R t := by nlinarith
      exact le_of_mul_le_mul_right this h
  by_cases ne : ∀ t, q t = 0 → 1 - 2 * c * I * (g' (R t) * exp (2 * c * g (R t))) ≠ 0
  · obtain ⟨t₀, -, q0⟩ := zero_next dR dq mono hB ne 0
    obtain ⟨t₁, h01, q1⟩ := zero_next dR dq mono hB ne t₀
    have s0 := fl_symm (c := c) dg hg' z (t₀ := t₀) (by rw [hq] at q0; exact q0)
    have s1 := fl_symm (c := c) dg hg' z (t₀ := t₁) (by rw [hq] at q1; exact q1)
    refine ⟨2 * (t₁ - t₀), by linarith, fun t => ?_⟩
    have a1 := s1 (t + t₁ - 2 * t₀)
    have a0 := s0 (t₀ - t)
    rw [show t₁ + (t + t₁ - 2 * t₀) = t + 2 * (t₁ - t₀) by ring, show t₁ - (t + t₁ - 2 * t₀) = 2 * t₀ - t by ring] at a1
    rw [show t₀ + (t₀ - t) = 2 * t₀ - t by ring, show t₀ - (t₀ - t) = t by ring] at a0
    exact Prod.ext (a1.1.trans a0.1) (by simp only [Rq]; rw [a1.2, a0.2, neg_neg])
  · push Not at ne
    obtain ⟨t₀, q0, a0⟩ := ne
    have const : ∀ t, Rq (fl c g' (t₀ + t) z) = (R t₀, 0) := fun t => by
      refine unique_global (lip_planar c hg') (γ := fun t => Rq (fl c g' (t₀ + t) z)) (γ' := fun _ => (R t₀, 0)) (fun t => ?_)
        (fun t => ?_) ?_ t
      · obtain ⟨h1, h2⟩ := fl_deriv (c := c) dg hg' z (t₀ + t)
        exact (h1.comp_const_add t₀ t).prodMk (h2.comp_const_add t₀ t)
      · have e : planar c g' (R t₀, 0) = 0 := by
          have := inv t₀
          rw [q0] at this
          simp only [planar]
          refine Prod.ext (by simp) ?_
          simp only [Prod.snd_zero]
          rw [this, ← a0]; ring
        rw [e]; exact hasDerivAt_const _ _
      · have q0' : ⟪(fl c g' t₀ z).1, ((fl c g' t₀ z).2 : E)⟫ = 0 := by rw [hq] at q0; exact q0
        simp only [add_zero, Rq]
        rw [q0', hR]
    refine ⟨1, one_pos, fun t => ?_⟩
    have e1 := const (t + 1 - t₀)
    have e2 := const (t - t₀)
    rw [add_sub_cancel] at e1 e2
    rw [e1, e2]

end

/-! ### The period -/

/-- The positive periods of `(R, q)` along the orbit of `z`. -/
def pers (c : ℝ) (g' : ℝ → ℝ) (z : Phase E) : Set ℝ := {t | 0 < t ∧ Rq (fl c g' t z) = Rq z}

open Classical in
/-- The least positive period of `(R, q)` along the orbit of `z`, and `1` if there is no least one, which happens if `(R, q)` is
constant. -/
noncomputable def period (c : ℝ) (g' : ℝ → ℝ) (z : Phase E) : ℝ := if sInf (pers c g' z) = 0 then 1 else sInf (pers c g' z)

theorem pers_bdd (z : Phase E) : BddBelow (pers c g' z) := ⟨0, fun _ h => h.1.le⟩

theorem sInf_nonneg' (z : Phase E) : 0 ≤ sInf (pers c g' z) := Real.sInf_nonneg fun _ h => h.1.le

theorem period_pos (z : Phase E) : 0 < period c g' z := by
  unfold period
  split_ifs with h
  · exact one_pos
  · exact lt_of_le_of_ne (sInf_nonneg' z) (Ne.symm h)

section
variable (dg : ∀ r, HasDerivAt g (g' r) r) (hg' : LocallyLipschitz g')
include dg hg'

omit dg in
theorem Rq_cont : Continuous fun p : ℝ × Phase E => Rq (fl c g' p.1 p.2) := by
  have h := fl_cont (E := E) (c := c) hg'
  unfold Rq; fun_prop

/-- A period at the start is a period at every time. -/
theorem per_all {z : Phase E} {P : ℝ} (h : Rq (fl c g' P z) = Rq z) (t : ℝ) : Rq (fl c g' (t + P) z) = Rq (fl c g' t z) := by
  rw [add_comm, fl_add hg', fl_det dg hg' h]

theorem pers_inv (s : ℝ) (z : Phase E) : pers c g' (fl c g' s z) = pers c g' z := by
  ext t
  simp only [pers, mem_setOf_eq, and_congr_right_iff]
  intro _
  constructor
  · intro h
    have h1 := fl_det (c := c) dg hg' h (-s)
    rw [← fl_add hg', ← fl_add hg', ← fl_add hg'] at h1
    rw [show s + (t + -s) = t by ring, add_neg_cancel, fl_zero hg'] at h1
    exact h1
  · intro h
    rw [← fl_add hg', per_all dg hg' h]

theorem period_inv (s : ℝ) (z : Phase E) : period c g' (fl c g' s z) = period c g' z := by
  simp only [period, pers_inv dg hg']

/-- On an orbit with a period, `period` is a period. -/
theorem period_per {z : Phase E} (hz : (pers c g' z).Nonempty) (t : ℝ) :
    Rq (fl c g' (t + period c g' z) z) = Rq (fl c g' t z) := by
  have ck : Continuous fun t => Rq (fl c g' t z) := (Rq_cont hg').comp (by fun_prop : Continuous fun t : ℝ => (t, z))
  refine per_all dg hg' ?_ t
  have cl : IsClosed {t : ℝ | Rq (fl c g' t z) = Rq z} := isClosed_eq ck continuous_const
  unfold period
  split_ifs with h
  · -- arbitrarily small periods: the motion is constant
    let G : AddSubgroup ℝ :=
      { carrier := {t : ℝ | Rq (fl c g' t z) = Rq z}
        add_mem' := fun {a b} ha hb => by
          simp only [mem_setOf_eq] at ha hb ⊢
          rw [per_all dg hg' hb]; exact ha
        zero_mem' := by simp only [mem_setOf_eq, fl_zero hg']
        neg_mem' := fun {a} ha => by
          simp only [mem_setOf_eq] at ha ⊢
          have := per_all dg hg' ha (-a)
          rw [neg_add_cancel, fl_zero hg'] at this
          exact this.symm }
    have dG : Dense (G : Set ℝ) := AddSubgroup.dense_of_not_isolated_zero G fun ε hε => by
      obtain ⟨t, ht, h1⟩ := exists_lt_of_csInf_lt hz (h ▸ hε : sInf (pers c g' z) < ε)
      exact ⟨t, ht.2, ht.1, h1⟩
    exact (closure_minimal (s := (G : Set ℝ)) (fun t ht => ht) cl) (dG 1)
  · exact (closure_minimal (s := pers c g' z) (fun t ht => ht.2) cl) (csInf_mem_closure hz (pers_bdd z))

omit dg in
theorem closed_hit (a b : ℝ) : IsClosed {z : Phase E | ∃ t ∈ Icc a b, Rq (fl c g' t z) = Rq z} := by
  have c1 : Continuous fun p : Icc a b × Phase E => Rq (fl c g' p.1 p.2) :=
    (Rq_cont hg').comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have c2 : Continuous fun p : Icc a b × Phase E => Rq p.2 := by unfold Rq; fun_prop
  have cl : IsClosed {p : Icc a b × Phase E | Rq (fl c g' p.1 p.2) = Rq p.2} := isClosed_eq c1 c2
  have := isClosedMap_snd_of_compactSpace _ cl
  convert this using 1
  ext z
  simp only [mem_setOf_eq, mem_image, Prod.exists, exists_eq_right, Subtype.exists, exists_prop]

variable [MeasurableSpace E] [BorelSpace E]

omit dg in
theorem measurable_period : Measurable (period (E := E) c g') := by
  have hit : ∀ a b : ℝ, MeasurableSet {z : Phase E | ∃ t ∈ Icc a b, Rq (fl c g' t z) = Rq z} := fun a b =>
    (closed_hit hg' a b).measurableSet
  have ne : MeasurableSet {z : Phase E | (pers c g' z).Nonempty} := by
    have e : {z : Phase E | (pers c g' z).Nonempty} =
        ⋃ k : ℕ, {z : Phase E | ∃ t ∈ Icc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1), Rq (fl c g' t z) = Rq z} := by
      ext z
      simp only [mem_setOf_eq, mem_iUnion]
      constructor
      · rintro ⟨t, t0, ht⟩
        obtain ⟨k, hk⟩ := exists_nat_gt (max t (1 / t))
        have h1 := (le_max_left _ _).trans_lt hk
        have h2 := (le_max_right _ _).trans_lt hk
        refine ⟨k, t, ⟨?_, by linarith⟩, ht⟩
        rw [div_lt_iff₀ t0] at h2
        rw [div_le_iff₀ (by positivity)]; nlinarith
      · rintro ⟨k, t, ht, h⟩
        exact ⟨t, lt_of_lt_of_le (by positivity) ht.1, h⟩
    rw [e]; exact MeasurableSet.iUnion fun k => hit _ _
  have m0 : Measurable fun z : Phase E => sInf (pers c g' z) := by
    refine measurable_of_Iio fun a => ?_
    rcases le_or_gt a 0 with ha | ha
    · convert MeasurableSet.empty
      ext z
      simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact ha.trans (sInf_nonneg' z)
    · have e : (fun z : Phase E => sInf (pers c g' z)) ⁻¹' Iio a = {z | (pers c g' z).Nonempty}ᶜ ∪
          ⋃ k : ℕ, {z : Phase E | ∃ t ∈ Icc (1 / ((k : ℝ) + 1)) (a - 1 / ((k : ℝ) + 1)), Rq (fl c g' t z) = Rq z} := by
        ext z
        simp only [mem_preimage, mem_Iio, mem_union, mem_compl_iff, mem_setOf_eq, mem_iUnion]
        constructor
        · intro h
          by_cases hz : (pers c g' z).Nonempty
          · right
            obtain ⟨t, ⟨t0, ht⟩, h1⟩ := exists_lt_of_csInf_lt hz h
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min t0 (sub_pos.mpr h1))
            have h2 := hk.trans_le (min_le_left _ _)
            have h3 := hk.trans_le (min_le_right _ _)
            exact ⟨k, t, ⟨h2.le, by linarith⟩, ht⟩
          · exact Or.inl hz
        · rintro (h | ⟨k, t, ht, h⟩)
          · rw [not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]; exact ha
          · have k0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
            exact (csInf_le (pers_bdd z) ⟨lt_of_lt_of_le k0 ht.1, h⟩).trans_lt (by linarith [ht.2])
      rw [e]; exact ne.compl.union (MeasurableSet.iUnion fun k => hit _ _)
  have s0 : MeasurableSet {z : Phase E | sInf (pers c g' z) = 0} := m0 (measurableSet_singleton 0)
  unfold period
  exact Measurable.ite s0 measurable_const m0

end

end flow

end RTS.LargePeriod
