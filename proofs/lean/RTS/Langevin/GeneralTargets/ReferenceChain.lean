import RTS.Accuracy.ExplicitBias.HamiltonianPreservesTarget
import RTS.Accuracy.ExplicitBias.GaussianMeansSmooth
/-!
# The reference chain (paper: `thm:langevin-general`)

The reference chain is a splitting method for the kinetic Langevin equation `dx = v dt`, `dv = s(x) dt - γ v dt + √(2γ) dB`. One step
`ref s γ h` follows the motion `x' = v`, `v' = s(x)` for the time `h/2`, replaces `v` by `e^{-γh} v + √(1 - e^{-2γh}) ζ`, which is the exact
solution of the friction and noise part for the time `h`, and follows the motion for the time `h/2` again.

* `ref_pres`: every step preserves the law `π ⊗ N(0, I)`, with `π ∝ e^{-U}` and `s = -∇U`.
* `ref_vel`, `ref_pos`: one step in the form `v' = v + h s(x) - γ h v + √(1 - e^{-2γh}) ζ + O(h²)` and `x' = x + (h/2)(v + v') + O(h²)`. The
  constants depend only on the Lipschitz constant of `s` and on `γ`.
-/
open MeasureTheory Measure Real ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace RTS.GelRef
open NearFlow NearLiou

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {M γ h : ℝ}

/-- **One step of the reference chain** from `z = (x, v)` with the normal vector `ζ`. -/
noncomputable def ref (s : E → E) (γ h : ℝ) (z : E × E) (ζ : E) : E × E :=
  fl s (h / 2) ((fl s (h / 2) z).1, exp (-(γ * h)) • (fl s (h / 2) z).2 + √(1 - exp (-(2 * γ * h))) • ζ)

section size
variable [FiniteDimensional ℝ E]

/-- The motion leaves a point at most linearly. -/
theorem fl_near (H : Fld s M) (z : E × E) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2) :
    ‖fl s t z - z‖ ≤ t * (‖z.2‖ + ‖s z.1‖) * exp ((1 + M) / 2) := by
  have M0 := H.M0
  have K0 : 0 < 1 + M := by linarith
  have g0 : ‖ham s z‖ ≤ ‖z.2‖ + ‖s z.1‖ := by
    rw [ham, Prod.norm_mk]; exact max_le (by linarith [norm_nonneg (s z.1)]) (by linarith [norm_nonneg z.2])
  have d : ∀ r, HasDerivAt (fun r => fl s r z - z) (ham s (fl s r z)) r := fun r => ((fl_spec H z).2 r).sub_const z
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun r => fl s r z - z) (f' := fun r => ham s (fl s r z)) (δ := 0) (K := 1 + M)
    (ε := ‖z.2‖ + ‖s z.1‖) (a := 0) (b := t) (fun r _ => (d r).continuousAt.continuousWithinAt) (fun r _ => (d r).hasDerivWithinAt)
    (by simp [fl_zero H z]) (fun r _ => by
      have k := ham_lip H (fl s r z) z
      have := norm_add_le (ham s (fl s r z) - ham s z) (ham s z)
      rw [sub_add_cancel] at this
      linarith) t ⟨t0, le_rfl⟩
  simp only [gronwallBound_of_K_ne_0 K0.ne', sub_zero, zero_mul, zero_add] at h
  refine h.trans ?_
  have e1 : exp ((1 + M) * t) - 1 ≤ (1 + M) * t * exp ((1 + M) * t) := by
    have a := add_one_le_exp (-((1 + M) * t))
    have b := exp_pos ((1 + M) * t)
    have c : exp (-((1 + M) * t)) * exp ((1 + M) * t) = 1 := by rw [← exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_right a b.le]
  have e2 : exp ((1 + M) * t) ≤ exp ((1 + M) / 2) := exp_le_exp.mpr (by nlinarith)
  have G0 : 0 ≤ ‖z.2‖ + ‖s z.1‖ := by positivity
  calc (‖z.2‖ + ‖s z.1‖) / (1 + M) * (exp ((1 + M) * t) - 1) ≤ (‖z.2‖ + ‖s z.1‖) / (1 + M) * ((1 + M) * t * exp ((1 + M) / 2)) := by
        have := e1.trans (mul_le_mul_of_nonneg_left e2 (by positivity))
        gcongr
    _ = _ := by field_simp

/-- The constant of the motion on a time of at most `1/2`. -/
noncomputable def lc (M : ℝ) : ℝ := (1 + M) * exp ((1 + M) / 2)

theorem one_lc (M0 : 0 ≤ M) : 1 ≤ lc M := by
  have : 1 ≤ exp ((1 + M) / 2) := one_le_exp (by positivity)
  rw [lc]; nlinarith

/-- **The motion for a short time.** -/
theorem fl_short (H : Fld s M) (z : E × E) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2) :
    ‖(fl s t z).1 - z.1‖ ≤ t * lc M * (‖z.2‖ + ‖s z.1‖) ∧ ‖(fl s t z).2 - z.2‖ ≤ t * lc M * (‖z.2‖ + ‖s z.1‖) ∧
      ‖(fl s t z).1 - z.1 - t • z.2‖ ≤ t ^ 2 * lc M * (‖z.2‖ + ‖s z.1‖) ∧
        ‖(fl s t z).2 - z.2 - t • s z.1‖ ≤ t ^ 2 * lc M * (‖z.2‖ + ‖s z.1‖) := by
  have M0 := H.M0
  obtain ⟨G, hG⟩ : ∃ G, G = ‖z.2‖ + ‖s z.1‖ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = exp ((1 + M) / 2) := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  have e0 : 0 ≤ e := by rw [he]; positivity
  have L : lc M = (1 + M) * e := by rw [lc, he]
  have k1 : e ≤ lc M := by rw [L]; nlinarith
  have k2 : M * e ≤ lc M := by rw [L]; nlinarith
  have n : ∀ r, 0 ≤ r → r ≤ t → ‖(fl s r z).1 - z.1‖ ≤ r * G * e ∧ ‖(fl s r z).2 - z.2‖ ≤ r * G * e := fun r r0 rt => by
    have h := fl_near H z r0 (rt.trans t1)
    rw [← hG, ← he] at h
    exact ⟨(norm_fst_le (fl s r z - z)).trans h, (norm_snd_le (fl s r z - z)).trans h⟩
  have lin : ∀ (v : E) (r : ℝ), HasDerivAt (fun r : ℝ => r • v) v r := fun v r => by simpa using (hasDerivAt_id r).smul_const v
  rw [← hG]
  have w1 : t * G * e ≤ t * lc M * G := by
    calc _ = t * e * G := by ring
      _ ≤ _ := by gcongr
  refine ⟨(n t t0 le_rfl).1.trans w1, (n t t0 le_rfl).2.trans w1, ?_, ?_⟩
  · have m := mvt (f := fun r => (fl s r z).1 - z.1 - r • z.2) (f' := fun r => (fl s r z).2 - z.2) (C := t * G * e) t0
      (fun r => ((fl_pos H z r).sub_const z.1).sub (lin z.2 r)) fun r hr => ((n r hr.1 hr.2).2).trans (by gcongr; exact hr.2)
    simp only [fl_zero H z, sub_self, zero_smul, sub_zero] at m
    calc _ ≤ t * G * e * t := m
      _ = t ^ 2 * e * G := by ring
      _ ≤ _ := by gcongr
  · have m := mvt (f := fun r => (fl s r z).2 - z.2 - r • s z.1) (f' := fun r => s (fl s r z).1 - s z.1) (C := M * (t * G * e)) t0
      (fun r => ((fl_vel H z r).sub_const z.2).sub (lin (s z.1) r)) fun r hr =>
        (H.lip _ _).trans (mul_le_mul_of_nonneg_left (((n r hr.1 hr.2).1).trans (by gcongr; exact hr.2)) M0)
    simp only [fl_zero H z, sub_self, zero_smul, sub_zero] at m
    calc _ ≤ M * (t * G * e) * t := m
      _ = t ^ 2 * (M * e) * G := by ring
      _ ≤ _ := by gcongr

/-- The constant of the remainder of one step. -/
noncomputable def rc (M γ : ℝ) : ℝ := 2 * (1 + M) * lc M ^ 2 + lc M + γ ^ 2 + γ

omit [FiniteDimensional ℝ E] in
theorem exp_facts (g0 : 0 ≤ γ) (h0 : 0 ≤ h) : 0 < exp (-(γ * h)) ∧ exp (-(γ * h)) ≤ 1 ∧ |exp (-(γ * h)) - 1| ≤ γ * h ∧
    |exp (-(γ * h)) - 1 + γ * h| ≤ (γ * h) ^ 2 ∧ 0 ≤ 1 - exp (-(2 * γ * h)) ∧ exp (-(γ * h)) ^ 2 + √(1 - exp (-(2 * γ * h))) ^ 2 = 1 := by
  obtain ⟨x, hx⟩ : ∃ x, x = γ * h := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have a := add_one_le_exp (-x)
  have b := exp_pos (-x)
  have c : exp (-x) ≤ 1 := by rw [exp_le_one_iff]; linarith
  have q := quadratic_le_exp_of_nonneg x0
  have k : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  have e : exp (-(2 * γ * h)) = exp (-x) ^ 2 := by rw [← exp_nat_mul, hx]; congr 1; push_cast; ring
  have d : exp (-x) ≤ 1 - x + x ^ 2 := by
    have m : 1 ≤ (1 - x + x ^ 2) * exp x := by
      have : 0 ≤ 1 - x + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
      nlinarith [mul_le_mul_of_nonneg_left q this, pow_nonneg x0 3, pow_nonneg x0 4]
    nlinarith [mul_le_mul_of_nonneg_left m b.le]
  rw [e, ← hx]
  have f : 0 ≤ 1 - exp (-x) ^ 2 := by nlinarith
  refine ⟨b, c, ?_, ?_, f, by rw [sq_sqrt f]; ring⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]

/-- The velocity after one step, from the parts of the step. -/
theorem vel_comb {L W c r : ℝ} (M0 : 0 ≤ M) (L1 : 1 ≤ L) (g0 : 0 ≤ γ) (h0 : 0 ≤ h) (W0 : 0 ≤ W) (c0 : 0 ≤ c) (c1 : c ≤ 1)
    (c2 : |c - 1| ≤ γ * h) (c3 : |c - 1 + γ * h| ≤ (γ * h) ^ 2) {v s0 s1 v1 v2 v3 ζ : E} (hv : ‖v‖ ≤ W) (hs : ‖s0‖ ≤ W) (e2 : v2 = c • v1 + r • ζ)
    (A1 : ‖s1 - s0‖ ≤ M * (h / 2 * L * W)) (A2 : ‖v1 - v - (h / 2) • s0‖ ≤ h ^ 2 * (L / 4 * W))
    (A3 : ‖v3 - v2 - (h / 2) • s1‖ ≤ h ^ 2 * ((1 + M) * L ^ 2 / 2 * W)) :
    ‖v3 - (v + h • s0 - (γ * h) • v + r • ζ)‖ ≤ h ^ 2 * (2 * (1 + M) * L ^ 2 * W + L * W + γ ^ 2 * W + γ * W) := by
  have hh : 0 ≤ h / 2 := by linarith
  have e : v3 - (v + h • s0 - (γ * h) • v + r • ζ) = (v3 - v2 - (h / 2) • s1) + (h / 2) • (s1 - s0) +
      c • (v1 - v - (h / 2) • s0) + (c - 1 + γ * h) • v + ((c - 1) * (h / 2)) • s0 := by rw [e2]; module
  have n1 : ‖(h / 2) • (s1 - s0)‖ ≤ h ^ 2 * (M * (L / 4 * W)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    calc _ ≤ h / 2 * (M * (h / 2 * L * W)) := mul_le_mul_of_nonneg_left A1 hh
      _ = _ := by ring
  have n2 : ‖c • (v1 - v - (h / 2) • s0)‖ ≤ h ^ 2 * (L / 4 * W) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg c0]
    exact (mul_le_of_le_one_left (norm_nonneg _) c1).trans A2
  have n3 : ‖(c - 1 + γ * h) • v‖ ≤ h ^ 2 * (γ ^ 2 * W) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ (γ * h) ^ 2 * W := mul_le_mul c3 hv (norm_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have n4 : ‖((c - 1) * (h / 2)) • s0‖ ≤ h ^ 2 * (γ / 2 * W) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hh]
    calc _ ≤ γ * h * (h / 2) * W := mul_le_mul (mul_le_mul_of_nonneg_right c2 hh) hs (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have t1 := norm_add_le ((v3 - v2 - (h / 2) • s1) + (h / 2) • (s1 - s0) + c • (v1 - v - (h / 2) • s0) + (c - 1 + γ * h) • v)
    (((c - 1) * (h / 2)) • s0)
  have t2 : ‖(v3 - v2 - (h / 2) • s1) + (h / 2) • (s1 - s0) + c • (v1 - v - (h / 2) • s0) + (c - 1 + γ * h) • v‖ ≤ _ := norm_add₄_le
  have LL : L * W ≤ L ^ 2 * W := mul_le_mul_of_nonneg_right (by nlinarith) W0
  have q : (1 + M) * L ^ 2 / 2 * W + M * (L / 4 * W) + L / 4 * W + γ ^ 2 * W + γ / 2 * W ≤
      2 * (1 + M) * L ^ 2 * W + L * W + γ ^ 2 * W + γ * W := by
    have p1 := mul_le_mul_of_nonneg_left LL M0
    have p2 : 0 ≤ M * (L ^ 2 * W) := by positivity
    have p3 : 0 ≤ L * W := by positivity
    have p4 : 0 ≤ γ * W := by positivity
    linarith
  have q2 := mul_le_mul_of_nonneg_left q (sq_nonneg h)
  rw [e]
  linarith

/-- The position after one step, from the parts of the step. -/
theorem pos_comb {L W : ℝ} (M0 : 0 ≤ M) (L1 : 1 ≤ L) (g0 : 0 ≤ γ) (h0 : 0 ≤ h) (W0 : 0 ≤ W) {x x1 x3 v v2 v3 : E}
    (A1 : ‖x1 - x - (h / 2) • v‖ ≤ h ^ 2 * (L / 4 * W)) (A2 : ‖x3 - x1 - (h / 2) • v2‖ ≤ h ^ 2 * ((1 + M) * L ^ 2 / 2 * W))
    (A3 : ‖v3 - v2‖ ≤ h * ((1 + M) * L ^ 2 * W)) :
    ‖x3 - (x + (h / 2) • (v + v3))‖ ≤ h ^ 2 * (2 * (1 + M) * L ^ 2 * W + L * W + γ ^ 2 * W + γ * W) := by
  have hh : 0 ≤ h / 2 := by linarith
  have e : x3 - (x + (h / 2) • (v + v3)) = (x3 - x1 - (h / 2) • v2) + (x1 - x - (h / 2) • v) + (-(h / 2)) • (v3 - v2) := by module
  have n1 : ‖(-(h / 2)) • (v3 - v2)‖ ≤ h ^ 2 * ((1 + M) * L ^ 2 / 2 * W) := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hh]
    calc _ ≤ h / 2 * (h * ((1 + M) * L ^ 2 * W)) := mul_le_mul_of_nonneg_left A3 hh
      _ = _ := by ring
  have t : ‖(x3 - x1 - (h / 2) • v2) + (x1 - x - (h / 2) • v) + (-(h / 2)) • (v3 - v2)‖ ≤ _ := norm_add₃_le
  have q : (1 + M) * L ^ 2 / 2 * W + L / 4 * W + (1 + M) * L ^ 2 / 2 * W ≤ 2 * (1 + M) * L ^ 2 * W + L * W + γ ^ 2 * W + γ * W := by
    have p2 : 0 ≤ M * (L ^ 2 * W) := by positivity
    have p3 : 0 ≤ L ^ 2 * W := by positivity
    have p4 : 0 ≤ L * W := by positivity
    have p5 : 0 ≤ γ ^ 2 * W := by positivity
    have p6 : 0 ≤ γ * W := by positivity
    linarith
  have q2 := mul_le_mul_of_nonneg_left q (sq_nonneg h)
  rw [e]
  linarith

omit [FiniteDimensional ℝ E] in
/-- The size of the velocity and of the score after the refresh. -/
theorem size_comb {L W c r : ℝ} (H : Fld s M) (L1 : 1 ≤ L) (h0 : 0 ≤ h) (h1 : h ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    {x v x1 v1 ζ : E} (hW : W = ‖v‖ + ‖s x‖ + ‖ζ‖) (A1 : ‖x1 - x‖ ≤ h / 2 * L * W) (A2 : ‖v1 - v‖ ≤ h / 2 * L * W) :
    ‖c • v1 + r • ζ‖ + ‖s x1‖ ≤ 2 * ((1 + M) * L) * W := by
  have M0 := H.M0
  have W0 : 0 ≤ W := by rw [hW]; positivity
  have k : h / 2 * L * W ≤ 1 / 2 * L * W := by gcongr
  have u1 : ‖c • v1 + r • ζ‖ ≤ ‖v1‖ + ‖ζ‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg c0, abs_of_nonneg r0]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) c1) (mul_le_of_le_one_left (norm_nonneg _) r1)
  have u2 := norm_le_norm_add_norm_sub' v1 v
  have u3 := norm_le_norm_add_norm_sub' (s x1) (s x)
  have u4 := (H.lip x1 x).trans (mul_le_mul_of_nonneg_left (A1.trans k) M0)
  have q1 : W ≤ L * W := le_mul_of_one_le_left W0 L1
  have q2 : 0 ≤ M * (L * W) := by positivity
  linarith

/-- **One step of the reference chain** to second order in `h`, with constants that do not depend on the dimension. -/
theorem ref_step (H : Fld s M) (g0 : 0 ≤ γ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (z : E × E) (ζ : E) :
    ‖(ref s γ h z ζ).2 - (z.2 + h • s z.1 - (γ * h) • z.2 + √(1 - exp (-(2 * γ * h))) • ζ)‖ ≤
        rc M γ * h ^ 2 * (‖z.2‖ + ‖s z.1‖ + ‖ζ‖) ∧
      ‖(ref s γ h z ζ).1 - (z.1 + (h / 2) • (z.2 + (ref s γ h z ζ).2))‖ ≤ rc M γ * h ^ 2 * (‖z.2‖ + ‖s z.1‖ + ‖ζ‖) := by
  have M0 := H.M0
  obtain ⟨L, hL⟩ : ∃ L, L = lc M := ⟨_, rfl⟩
  have L1 : 1 ≤ L := by rw [hL]; exact one_lc M0
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := exp_facts g0 h0
  obtain ⟨c, hc⟩ : ∃ c, c = exp (-(γ * h)) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 - exp (-(2 * γ * h))) := ⟨_, rfl⟩
  rw [← hc] at c0 c1 c2 c3 c5
  rw [← hr] at c5
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have r1 : r ≤ 1 := by nlinarith [sq_nonneg c]
  obtain ⟨W, hW⟩ : ∃ W, W = ‖z.2‖ + ‖s z.1‖ + ‖ζ‖ := ⟨_, rfl⟩
  have GW : ‖z.2‖ + ‖s z.1‖ ≤ W := by rw [hW]; linarith [norm_nonneg ζ]
  have W0 : 0 ≤ W := by rw [hW]; positivity
  have hh : 0 ≤ h / 2 := by linarith
  have L0 : 0 ≤ L := by linarith
  obtain ⟨a1, a2, a3, a4⟩ := fl_short H z hh (by linarith)
  have er : ref s γ h z ζ = fl s (h / 2) ((fl s (h / 2) z).1, c • (fl s (h / 2) z).2 + r • ζ) := by rw [ref, hc, hr]
  obtain ⟨-, b2, b3, b4⟩ := fl_short H ((fl s (h / 2) z).1, c • (fl s (h / 2) z).2 + r • ζ) hh (by linarith)
  rw [er, ← hr, ← hW]
  rw [← hL] at a1 a2 a3 a4 b2 b3 b4
  have w1 : h / 2 * L * (‖z.2‖ + ‖s z.1‖) ≤ h / 2 * L * W := mul_le_mul_of_nonneg_left GW (by positivity)
  have w2 : (h / 2) ^ 2 * L * (‖z.2‖ + ‖s z.1‖) ≤ h ^ 2 * (L / 4 * W) :=
    (mul_le_mul_of_nonneg_left GW (by positivity)).trans (le_of_eq (by ring))
  have G2 := size_comb H L1 h0 h1 c0.le c1 r0 r1 hW (a1.trans w1) (a2.trans w1)
  have w3 := mul_le_mul_of_nonneg_left G2 (by positivity : 0 ≤ (h / 2) ^ 2 * L)
  have w4 := mul_le_mul_of_nonneg_left G2 (by positivity : 0 ≤ h / 2 * L)
  have w5 : (h / 2) ^ 2 * L * (2 * ((1 + M) * L) * W) = h ^ 2 * ((1 + M) * L ^ 2 / 2 * W) := by ring
  have w6 : h / 2 * L * (2 * ((1 + M) * L) * W) = h * ((1 + M) * L ^ 2 * W) := by ring
  have tot : rc M γ * h ^ 2 * W = h ^ 2 * (2 * (1 + M) * L ^ 2 * W + L * W + γ ^ 2 * W + γ * W) := by rw [rc, ← hL]; ring
  rw [tot]
  exact ⟨vel_comb M0 L1 g0 h0 W0 c0.le c1 c2 c3 (by linarith [norm_nonneg (s z.1)]) (by linarith [norm_nonneg z.2]) rfl
      ((H.lip _ _).trans (mul_le_mul_of_nonneg_left (a1.trans w1) M0)) (a4.trans w2) (b4.trans (w3.trans w5.le)),
    pos_comb M0 L1 g0 h0 W0 (a3.trans w2) (b3.trans (w3.trans w5.le)) (b2.trans (w4.trans w6.le))⟩

theorem ref_cont (H : Fld s M) (γ h : ℝ) : Continuous fun q : (E × E) × E => ref s γ h q.1 q.2 := by
  have c := fl_cont H (h / 2)
  unfold ref
  fun_prop

end size

section law
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Every step of the reference chain preserves `π ⊗ N(0, I)`.** -/
theorem ref_pres (H : Fld s M) {U : E → ℝ} (hU : ∀ x, HasGradientAt U (-(s x)) x) {pr : Measure E} [IsProbabilityMeasure pr]
    (hp : pr = volume.tilted fun x => -U x) (g0 : 0 ≤ γ) (h0 : 0 ≤ h) :
    MeasurePreserving (fun q : (E × E) × E => ref s γ h q.1 q.2) ((pr.prod (stdGaussian E)).prod (stdGaussian E))
      (pr.prod (stdGaussian E)) := by
  obtain ⟨-, -, -, -, -, c5⟩ := exp_facts g0 h0
  obtain ⟨c, hc⟩ : ∃ c, c = exp (-(γ * h)) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 - exp (-(2 * γ * h))) := ⟨_, rfl⟩
  rw [← hc, ← hr] at c5
  have P := fl_pres H hU hp (h / 2)
  have P1 := P.prod (MeasurePreserving.id (stdGaussian E))
  have P2 := measurePreserving_prodAssoc pr (stdGaussian E) (stdGaussian E)
  have G : MeasurePreserving (fun p : E × E => c • p.1 + r • p.2) ((stdGaussian E).prod (stdGaussian E)) (stdGaussian E) := by
    refine ⟨by fun_prop, ?_⟩
    have := NearGauss.gauss_sum (A := c • ContinuousLinearMap.id ℝ E) (B := r • ContinuousLinearMap.id ℝ E)
      (fun x y => by simp [real_inner_smul_left, real_inner_smul_right]) (fun x y => by simp [real_inner_smul_left, real_inner_smul_right])
      (fun x => by
        have : ‖c • x‖ ^ 2 + ‖r • x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← add_mul, c5, one_mul]
        simpa using this)
    simpa using this
  have P3 := (MeasurePreserving.id pr).prod G
  have := P.comp (P3.comp (P2.comp P1))
  subst hc hr
  exact this

end law

end RTS.GelRef
