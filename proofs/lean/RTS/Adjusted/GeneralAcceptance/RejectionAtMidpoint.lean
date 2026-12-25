import RTS.Adjusted.GeneralAcceptance.DirectionGradients

/-!
# The rejection rate of one step at a fixed midpoint (paper: `thm:acceptance`)

A step of arc `2 r` with the midpoint `y` has the energy error `av U s r y w - av U s r y (-w)`, where `w` is the direction after half of the
kick (`AccMid`). This module bounds the asymmetry of the function `w ↦ exp (-av U s r y w)` on the sphere of directions, for every midpoint `y` at
which the rapidity `δ = r |s y| / d` of half the kick is at most `1/2` (`d = D - 1`).

* `axis`: the kick at `y` as a kick along a unit axis `e` with the rapidity `δ`, so that `av` is the function `pot` of `AccPointGrad`.
* `rad_mean`, `cur_mean`: the mean squares of the two parts of the energy error. The radial part is explicit. The part of the curvature is an odd
  function, so the Poincaré inequality bounds it by its gradient, and the key estimate bounds the gradient.
* `asym_sharp`, `asym`: the energy error has an `L²` norm of at most `(r³/d) (3.06 N + 4.6 M σ + (4/3) σ³) ≤ 5 sz` with `σ = |s y| / √d`.
* `holder`: the reverse Hölder inequality for `exp (-av)`.
* `total`, `total_lint`: `∫ |exp (-av w) - exp (-av (-w))| dw ≤ (25/4) sz ∫ exp (-av w) dw`.
-/

open MeasureTheory Measure Real Set
open scoped RealInnerProductSpace ENNReal

namespace RTS.AccPoint

open Sampler AccDefs AccKick AccKickRad AccPointKey AccPointSeg AccPointGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : E → ℝ} {s : E → E} {M N : ℝ} {r : ℝ} {y : E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem nontriv [NormedSpace ℝ E] (hD : 2 ≤ Module.finrank ℝ E) : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem cod_pos (hD : 2 ≤ Module.finrank ℝ E) : (0 : ℝ) < cod E := by
  unfold cod; exact_mod_cast (by omega : 0 < Module.finrank ℝ E - 1)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem dl_nonneg (s : E → E) (r0 : 0 ≤ r) (y : E) : 0 ≤ dl s r y := by unfold dl; positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The axis of the kick.** The kick with the field at `y` is the kick along a unit vector `e` with the rapidity `dl s r y`. If the score vanishes
at `y`, then every unit vector is an axis. -/
theorem axis (U : E → ℝ) (s : E → E) (hD : 2 ≤ Module.finrank ℝ E) (r0 : 0 ≤ r) (y : E) : ∃ e : E, ‖e‖ = 1 ∧ r • s y = (cod E * dl s r y) • e ∧
    ∀ w : Dir E, av U s r y w = pot U r y e (dl s r y) (cod E) w := by
  have := nontriv hD
  have c0 := cod_pos hD
  obtain ⟨g, hg⟩ : ∃ g, g = r • fld s () y := ⟨_, rfl⟩
  have ng : ‖g‖ = dl s r y := by
    rw [hg, fld, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg r0, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr c0), dl]; ring
  have cg : (cod E : ℝ) • g = r • s y := by
    rw [hg, fld, smul_smul, smul_smul]; congr 1; field_simp
  rcases eq_or_ne g 0 with h | h
  · obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    have d0 : dl s r y = 0 := by rw [← ng, h, norm_zero]
    refine ⟨e, he, by rw [← cg, h, d0]; simp, fun w => ?_⟩
    rw [av, kk, ← hg, h, KK_zero, d0, pot, kick_zero]
    simp [ZK, Z]
  · refine ⟨‖g‖⁻¹ • g, norm_smul_inv_norm h, ?_, fun w => ?_⟩
    · rw [← cg, ← ng, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), mul_one]
    · rw [av, kk, ← hg, pot, ← ng]; rfl

/-! ### The mean squares of the two parts -/

/-- The size of the part of the radial direction: `‖d rad‖ ≤ (4/3) √d δ³` in `L²` of the sphere. -/
theorem rad_mean [Nontrivial E] {e : E} (he : ‖e‖ = 1) {δ : ℝ} (δ0 : 0 ≤ δ) (hc : Continuous fun w : Dir E => cod E * rad e w δ) :
    ∫ w : Dir E, (cod E * rad e w δ) ^ 2 ∂unif E ≤ (4 / 3 * √(cod E) * δ ^ 3) ^ 2 := by
  have d0 : (0 : ℝ) ≤ cod E := Nat.cast_nonneg _
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have dD : (cod E : ℝ) ≤ Module.finrank ℝ E := by unfold cod; exact_mod_cast Nat.sub_le _ _
  have p : ∀ w : Dir E, (cod E * rad e w δ) ^ 2 ≤ cod E ^ 2 * (4 / 3 * δ ^ 3) ^ 2 * ⟪(w : E), e⟫ ^ 2 := fun w => by
    have h := pow_le_pow_left₀ (abs_nonneg _) (rad_le he (norm_dir w) δ0) 2
    rw [sq_abs, show (4 / 3 * |⟪(w : E), e⟫| * δ ^ 3) ^ 2 = (4 / 3 * δ ^ 3) ^ 2 * |⟪(w : E), e⟫| ^ 2 by ring, sq_abs] at h
    rw [mul_pow, mul_assoc]; gcongr
  have c2 : Continuous fun w : Dir E => ⟪(w : E), e⟫ ^ 2 := by fun_prop
  calc ∫ w : Dir E, (cod E * rad e w δ) ^ 2 ∂unif E ≤ ∫ w : Dir E, cod E ^ 2 * (4 / 3 * δ ^ 3) ^ 2 * ⟪(w : E), e⟫ ^ 2 ∂unif E :=
        integral_mono (AccSphere.int_dir (hc.pow 2)) ((AccSphere.int_dir c2).const_mul _) p
    _ = (4 / 3 * δ ^ 3) ^ 2 * (cod E * (cod E / Module.finrank ℝ E)) := by
        rw [integral_const_mul, SphereMoments.second, he]; ring
    _ ≤ (4 / 3 * δ ^ 3) ^ 2 * (cod E * 1) := by gcongr; exact (div_le_one D0).mpr dD
    _ = _ := by rw [show (4 / 3 * √(cod E) * δ ^ 3) ^ 2 = (4 / 3 * δ ^ 3) ^ 2 * √(cod E) ^ 2 by ring, sq_sqrt d0]; ring

/-- The size of the part of the curvature, by the Poincaré inequality and the key estimate. -/
theorem cur_mean (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1) (r0 : 0 ≤ r) {δ : ℝ} (δ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) :
    ∫ w : Dir E, cur U s r y e δ w ^ 2 ∂unif E ≤ ((r ^ 2 * (153 / 50 * (r * N) / √(cod E)) + 23 / 5 * M * r ^ 2 * δ) / √(cod E)) ^ 2 := by
  have := nontriv hD
  have c0 := cod_pos hD
  have s0 := sqrt_pos.mpr c0
  have M0 := T.M0.le
  have N0 := T.N0
  obtain ⟨cb, mb⟩ := seg_mean (y := y) T he r0 (κ := 33 / 20) (by rw [abs_of_nonneg δ0]; exact exp_le hδ)
  obtain ⟨β, hβ⟩ : ∃ β : Dir E → ℝ, β = fun u : Dir E => ∫ θ in (0 : ℝ)..1, ‖bt s r y e δ θ (u : E)‖ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 153 / 50 * (r * N) / √(cod E) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 23 / 5 * M * r ^ 2 * δ := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by rw [hb]; positivity
  have c1 : 0 ≤ c := by rw [hc]; positivity
  rw [← hb, ← hc]
  have cβ : Continuous β := by rw [hβ]; exact cb
  -- the mean square of the matrix term
  have m2 : ∫ u, β u ^ 2 ∂unif E ≤ b ^ 2 := by
    rw [hb, div_pow, sq_sqrt c0.le, le_div_iff₀ c0, mul_comm]
    simp only [hβ]
    refine mb.trans ?_
    have : 0 ≤ (r * N) ^ 2 := sq_nonneg _
    nlinarith
  have m1 : ∫ u, β u ∂unif E ≤ b := (abs_le_of_sq_le_sq' ((sq_mean_le (memLp_dir cβ)).trans m2) b0).2
  -- the Poincaré inequality
  have cG : Continuous fun u => (r ^ 2 * β u + c) ^ 2 := by fun_prop
  have P := AccSphere.poincare_odd hD (f := cur U s r y e δ) (G := fun u => r ^ 2 * β u + c) (fun u => smooth_cur T he (norm_dir u))
    (fun u => cur_neg _) (AccSphere.int_dir cG) fun u v hv => by
      rw [hβ, hc]; exact cur_grad T he (norm_dir u) r0 δ0 hδ hv
  have G2 : ∫ u, (r ^ 2 * β u + c) ^ 2 ∂unif E ≤ (r ^ 2 * b + c) ^ 2 := by
    have e1 : ∀ u, (r ^ 2 * β u + c) ^ 2 = (r ^ 4 * β u ^ 2 + 2 * c * r ^ 2 * β u) + c ^ 2 := fun u => by ring
    have i1 : Integrable (fun u => r ^ 4 * β u ^ 2) (unif E) := AccSphere.int_dir (by fun_prop)
    have i2 : Integrable (fun u => 2 * c * r ^ 2 * β u) (unif E) := AccSphere.int_dir (by fun_prop)
    have i3 : Integrable (fun u => r ^ 4 * β u ^ 2 + 2 * c * r ^ 2 * β u) (unif E) := i1.add i2
    simp only [e1]
    rw [integral_add i3 (integrable_const _), integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    have h1 := mul_le_mul_of_nonneg_left m2 (by positivity : 0 ≤ r ^ 4)
    have h2 := mul_le_mul_of_nonneg_left m1 (by positivity : 0 ≤ 2 * c * r ^ 2)
    linarith
  rw [div_pow, sq_sqrt c0.le, le_div_iff₀ c0, mul_comm]
  exact P.trans G2

/-! ### The energy error -/

/-- **The energy error at a fixed midpoint** in `L²` of the sphere of directions, with a separate constant for each of the three terms. -/
theorem asym_sharp (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) (r0 : 0 ≤ r) (hd : dl s r y ≤ 1 / 2) :
    (Continuous fun w : Dir E => av U s r y w) ∧ √(∫ w, (av U s r y w - av U s r y (-w)) ^ 2 ∂unif E) ≤
      r ^ 3 / cod E * (153 / 50 * N + 23 / 5 * M * (‖s y‖ / √(cod E)) + 4 / 3 * (‖s y‖ / √(cod E)) ^ 3) := by
  have := nontriv hD
  have c0 := cod_pos hD
  have s0 := sqrt_pos.mpr c0
  have M0 := T.M0.le
  have N0 := T.N0
  have δ0 := dl_nonneg s r0 y
  obtain ⟨e, he, hs, hv⟩ := axis U s hD r0 y
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = dl s r y := ⟨_, rfl⟩
  rw [← hδ] at hs hv δ0 hd
  have ca : Continuous fun w : Dir E => av U s r y w := by
    simp only [hv]; exact AccSphere.cont_dir fun u => (smooth_pot T he (norm_dir u) _).continuousAt
  have cn : Continuous fun w : Dir E => av U s r y (-w) := ca.comp continuous_neg
  have cc : Continuous fun w : Dir E => cur U s r y e δ w := AccSphere.cont_dir fun u => (smooth_cur T he (norm_dir u)).continuousAt
  have e1 : ∀ w : Dir E, av U s r y w - av U s r y (-w) = cod E * rad e w δ + cur U s r y e δ w := fun w => by
    rw [hv, hv]; exact split hs _
  have cr : Continuous fun w : Dir E => cod E * rad e w δ := by
    have h : (fun w : Dir E => cod E * rad e w δ) = fun w : Dir E => av U s r y w - av U s r y (-w) - cur U s r y e δ w := by
      funext w; rw [e1]; ring
    rw [h]; exact (ca.sub cn).sub cc
  refine ⟨ca, ?_⟩
  simp only [e1]
  refine (GapSmall.tri (memLp_dir cr) (memLp_dir cc)).trans ((add_le_add (sqrt_le_iff.mpr ⟨by positivity, rad_mean he δ0 cr⟩)
    (sqrt_le_iff.mpr ⟨by positivity, cur_mean T hD he r0 δ0 hd⟩)).trans_eq ?_)
  obtain ⟨q, hq⟩ : ∃ q, q = √(cod E) := ⟨_, rfl⟩
  have q2 : (cod E : ℝ) = q ^ 2 := by rw [hq, sq_sqrt c0.le]
  have q0 : q ≠ 0 := by rw [hq]; exact s0.ne'
  rw [hδ, dl, ← hq, q2]
  field_simp
  ring

/-- **The asymmetry at a fixed midpoint**, `‖av w - av (-w)‖ ≤ 5 sz` in `L²` of the sphere of directions. -/
theorem asym (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) (r0 : 0 ≤ r) (hd : dl s r y ≤ 1 / 2) :
    ∫ w, (av U s r y w - av U s r y (-w)) ^ 2 ∂unif E ≤ (5 * sz M N s r y) ^ 2 := by
  have M0 := T.M0.le
  have N0 := T.N0
  have h := (asym_sharp T hD r0 hd).2
  have k : r ^ 3 / cod E * (153 / 50 * N + 23 / 5 * M * (‖s y‖ / √(cod E)) + 4 / 3 * (‖s y‖ / √(cod E)) ^ 3) ≤ 5 * sz M N s r y := by
    have a : 0 ≤ M * (‖s y‖ / √(cod E)) := by positivity
    have b : 0 ≤ (‖s y‖ / √(cod E)) ^ 3 := by positivity
    calc _ ≤ r ^ 3 / cod E * (5 * (N + M * (‖s y‖ / √(cod E)) + (‖s y‖ / √(cod E)) ^ 3)) := by gcongr; linarith
      _ = _ := by rw [sz]; ring
  exact (sqrt_le_iff.mp (h.trans k)).2

/-! ### The reverse Hölder inequality -/

/-- **The reverse Hölder inequality at a fixed midpoint**, general form. The potential `av` has derivatives of at most `3 gz` along the sphere. -/
theorem holder_gen (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) (r0 : 0 ≤ r) (hd : dl s r y ≤ 1 / 2) :
    ((cod E : ℝ) - (3 * gz M s r y) ^ 2) * ∫ w, exp (-(2 * av U s r y w)) ∂unif E ≤ cod E * (∫ w, exp (-av U s r y w) ∂unif E) ^ 2 := by
  have c0 := cod_pos hD
  have M0 := T.M0.le
  have δ0 := dl_nonneg s r0 y
  obtain ⟨e, he, hs, hv⟩ := axis U s hD r0 y
  simp only [hv]
  refine AccSphere.revHolder_gen hD (a := pot U r y e (dl s r y) (cod E)) (fun u => smooth_pot T he (norm_dir u) _) fun u w hw => ?_
  refine (pot_grad T he (norm_dir u) r0 δ0 hd c0.le hs hw).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h : cod E * dl s r y ^ 2 = r ^ 2 * (‖s y‖ ^ 2 / cod E) := by rw [dl]; field_simp
  have a : 0 ≤ r ^ 2 * M := by positivity
  rw [h, gz]
  linarith

theorem holder_sharp (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) (r0 : 0 ≤ r) (hd : dl s r y ≤ 1 / 2)
    (small : (5 * gz M s r y) ^ 2 ≤ cod E) : ∫ w, exp (-(2 * av U s r y w)) ∂unif E ≤ 25 / 16 * (∫ w, exp (-av U s r y w) ∂unif E) ^ 2 := by
  have c0 := cod_pos hD
  have h := holder_gen T hD r0 hd
  have I0 : 0 ≤ ∫ w, exp (-(2 * av U s r y w)) ∂unif E := integral_nonneg fun w => (exp_pos _).le
  have k : 16 / 25 * (cod E : ℝ) ≤ cod E - (3 * gz M s r y) ^ 2 := by nlinarith
  have h' := (mul_le_mul_of_nonneg_right k I0).trans h
  have h2 : (cod E : ℝ) * (16 / 25 * ∫ w, exp (-(2 * av U s r y w)) ∂unif E) ≤ cod E * (∫ w, exp (-av U s r y w) ∂unif E) ^ 2 := by linarith
  have := le_of_mul_le_mul_left h2 c0
  linarith

/-- **The reverse Hölder inequality at a fixed midpoint.** -/
theorem holder (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) (r0 : 0 ≤ r) (hd : dl s r y ≤ 1 / 2) (small : (5 * gz M s r y) ^ 2 ≤ cod E) :
    ∫ w, exp (-(2 * av U s r y w)) ∂unif E ≤ 2 * (∫ w, exp (-av U s r y w) ∂unif E) ^ 2 :=
  (holder_sharp T hD r0 hd small).trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

/-! ### The asymmetry of the density -/

/-- The logarithmic mean is at most the arithmetic mean: `|e^p - e^q| ≤ |p - q| (e^p + e^q) / 2`. -/
theorem exp_sub_le (p q : ℝ) : |exp p - exp q| ≤ |p - q| * ((exp p + exp q) / 2) := by
  wlog h : q ≤ p generalizing p q
  · rw [abs_sub_comm, abs_sub_comm p, add_comm]; exact this q p (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
  have k := mul_le_mul_of_nonneg_left (AccKickRad.sinh_le (x := (p - q) / 2) (by linarith)) (exp_pos ((p + q) / 2)).le
  have e1 : exp p = exp ((p + q) / 2) * exp ((p - q) / 2) := by rw [← exp_add]; ring_nf
  have e2 : exp q = exp ((p + q) / 2) * exp (-((p - q) / 2)) := by rw [← exp_add]; ring_nf
  rw [sinh_eq, cosh_eq] at k
  rw [e1, e2]
  linarith

/-- **The rejection rate of one step at a fixed midpoint**, with a separate constant for each of the three terms: the function `exp (-av)` on the sphere
of directions is almost symmetric under `w ↦ -w`. -/
theorem total_sharp (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) (r0 : 0 ≤ r) (hd : dl s r y ≤ 1 / 2) (small : (5 * gz M s r y) ^ 2 ≤ cod E) :
    ∫ w, |exp (-av U s r y w) - exp (-av U s r y (-w))| ∂unif E ≤
      r ^ 3 / cod E * (153 / 40 * N + 23 / 4 * M * (‖s y‖ / √(cod E)) + 5 / 3 * (‖s y‖ / √(cod E)) ^ 3) * ∫ w, exp (-av U s r y w) ∂unif E := by
  have := nontriv hD
  obtain ⟨ca, h1⟩ := asym_sharp T hD r0 hd
  have h2 := holder_sharp T hD r0 hd small
  obtain ⟨a, ha⟩ : ∃ a : Dir E → ℝ, a = fun w => av U s r y w := ⟨_, rfl⟩
  have ea : ∀ w, av U s r y w = a w := fun w => by rw [ha]
  simp only [ea] at h1 h2 ca ⊢
  have cn : Continuous fun w : Dir E => a (-w) := ca.comp continuous_neg
  have cd : Continuous fun w : Dir E => |a w - a (-w)| := (ca.sub cn).abs
  have ce : Continuous fun w : Dir E => exp (-a w) := by fun_prop
  have ce' : Continuous fun w : Dir E => exp (-a (-w)) := by fun_prop
  have J0 : 0 ≤ ∫ w, exp (-a w) ∂unif E := integral_nonneg fun w => (exp_pos _).le
  -- the logarithmic mean, then the symmetry of the uniform law
  have i1 : Integrable (fun w => |a w - a (-w)| * exp (-a w)) (unif E) := AccSphere.int_dir (cd.mul ce)
  have i2 : Integrable (fun w => |a w - a (-w)| * exp (-a (-w))) (unif E) := AccSphere.int_dir (cd.mul ce')
  have s1 : ∫ w, |exp (-a w) - exp (-a (-w))| ∂unif E ≤ ∫ w, |a w - a (-w)| * exp (-a w) ∂unif E := by
    have k : ∫ w, |a w - a (-w)| * exp (-a (-w)) ∂unif E = ∫ w, |a w - a (-w)| * exp (-a w) ∂unif E := by
      rw [← AccSphere.int_neg fun w => |a w - a (-w)| * exp (-a w)]
      simp only [neg_neg, abs_sub_comm]
    calc ∫ w, |exp (-a w) - exp (-a (-w))| ∂unif E
        ≤ ∫ w, (1 / 2 * (|a w - a (-w)| * exp (-a w)) + 1 / 2 * (|a w - a (-w)| * exp (-a (-w)))) ∂unif E := by
          refine integral_mono (AccSphere.int_dir (ce.sub ce').abs) ((i1.const_mul _).add (i2.const_mul _)) fun w => ?_
          refine (exp_sub_le _ _).trans_eq ?_
          rw [neg_sub_neg, abs_sub_comm]; ring
      _ = _ := by rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, k]; ring
  -- the Cauchy-Schwarz inequality
  have s2 := (le_abs_self _).trans (GapSmall.cs (memLp_dir cd) (memLp_dir ce)).2
  have s3 : √(∫ w, |a w - a (-w)| ^ 2 ∂unif E) ≤ r ^ 3 / cod E * (153 / 50 * N + 23 / 5 * M * (‖s y‖ / √(cod E)) + 4 / 3 * (‖s y‖ / √(cod E)) ^ 3) := by
    simpa only [sq_abs] using h1
  have s4 : √(∫ w, exp (-a w) ^ 2 ∂unif E) ≤ 5 / 4 * ∫ w, exp (-a w) ∂unif E := by
    have e : ∀ w, exp (-a w) ^ 2 = exp (-(2 * a w)) := fun w => by rw [← exp_natCast_mul]; congr 1; push_cast; ring
    simp only [e]
    refine sqrt_le_iff.mpr ⟨by positivity, h2.trans_eq (by ring)⟩
  refine s1.trans (s2.trans ((mul_le_mul s3 s4 (sqrt_nonneg _) ((sqrt_nonneg _).trans s3)).trans_eq ?_))
  ring

/-- **The rejection rate of one step at a fixed midpoint** in terms of `sz`, with the integrability of both sides. -/
theorem total (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) (r0 : 0 ≤ r) (hd : dl s r y ≤ 1 / 2) (small : (5 * gz M s r y) ^ 2 ≤ cod E) :
    ∫ w, |exp (-av U s r y w) - exp (-av U s r y (-w))| ∂unif E ≤ 25 / 4 * sz M N s r y * ∫ w, exp (-av U s r y w) ∂unif E ∧
      Integrable (fun w => |exp (-av U s r y w) - exp (-av U s r y (-w))|) (unif E) ∧ Integrable (fun w => exp (-av U s r y w)) (unif E) := by
  have := nontriv hD
  have M0 := T.M0.le
  have N0 := T.N0
  have ca := (asym_sharp T hD r0 hd).1
  have ce : Continuous fun w : Dir E => exp (-av U s r y w) := by fun_prop
  refine ⟨(total_sharp T hD r0 hd small).trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun w => (exp_pos _).le)),
    AccSphere.int_dir (ce.sub (ce.comp continuous_neg)).abs, AccSphere.int_dir ce⟩
  have a : 0 ≤ M * (‖s y‖ / √(cod E)) := by positivity
  have b : 0 ≤ (‖s y‖ / √(cod E)) ^ 3 := by positivity
  calc _ ≤ r ^ 3 / cod E * (25 / 4 * (N + M * (‖s y‖ / √(cod E)) + (‖s y‖ / √(cod E)) ^ 3)) := by gcongr; linarith
    _ = _ := by rw [sz]; ring

/-- A bound of the asymmetry for Bochner integrals as one for Lebesgue integrals. -/
theorem lint_of (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) (r0 : 0 ≤ r) (hd : dl s r y ≤ 1 / 2) {C : ℝ} (C0 : 0 ≤ C)
    (h : ∫ w, |exp (-av U s r y w) - exp (-av U s r y (-w))| ∂unif E ≤ C * ∫ w, exp (-av U s r y w) ∂unif E) :
    ∫⁻ w, ENNReal.ofReal |exp (-av U s r y w) - exp (-av U s r y (-w))| ∂unif E ≤
      ENNReal.ofReal C * ∫⁻ w, ENNReal.ofReal (exp (-av U s r y w)) ∂unif E := by
  have := nontriv hD
  have ca := (asym_sharp T hD r0 hd).1
  have ce : Continuous fun w : Dir E => exp (-av U s r y w) := by fun_prop
  have i1 : Integrable (fun w => |exp (-av U s r y w) - exp (-av U s r y (-w))|) (unif E) := AccSphere.int_dir (ce.sub (ce.comp continuous_neg)).abs
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (.of_forall fun w => abs_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (AccSphere.int_dir ce) (.of_forall fun w => (exp_pos _).le), ← ENNReal.ofReal_mul C0]
  exact ENNReal.ofReal_le_ofReal h

theorem sz_nonneg (T : Smo U s M N) (r0 : 0 ≤ r) (y : E) : 0 ≤ sz M N s r y := by
  have M0 := T.M0.le
  have N0 := T.N0
  unfold sz; positivity

/-- `total` for Lebesgue integrals. -/
theorem total_lint (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) (r0 : 0 ≤ r) (hd : dl s r y ≤ 1 / 2) (small : (5 * gz M s r y) ^ 2 ≤ cod E) :
    ∫⁻ w, ENNReal.ofReal |exp (-av U s r y w) - exp (-av U s r y (-w))| ∂unif E ≤
      ENNReal.ofReal (25 / 4 * sz M N s r y) * ∫⁻ w, ENNReal.ofReal (exp (-av U s r y w)) ∂unif E :=
  lint_of T hD r0 hd (mul_nonneg (by norm_num) (sz_nonneg T r0 y)) (total T hD r0 hd small).1

/-- `total_sharp` for Lebesgue integrals. -/
theorem total_sharp_lint (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) (r0 : 0 ≤ r) (hd : dl s r y ≤ 1 / 2) (small : (5 * gz M s r y) ^ 2 ≤ cod E) :
    ∫⁻ w, ENNReal.ofReal |exp (-av U s r y w) - exp (-av U s r y (-w))| ∂unif E ≤
      ENNReal.ofReal (r ^ 3 / cod E * (153 / 40 * N + 23 / 4 * M * (‖s y‖ / √(cod E)) + 5 / 3 * (‖s y‖ / √(cod E)) ^ 3)) *
        ∫⁻ w, ENNReal.ofReal (exp (-av U s r y w)) ∂unif E := by
  have M0 := T.M0.le
  have N0 := T.N0
  exact lint_of T hD r0 hd (by positivity) (total_sharp T hD r0 hd small)

end RTS.AccPoint
