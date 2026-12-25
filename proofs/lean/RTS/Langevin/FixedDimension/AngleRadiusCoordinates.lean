import RTS.Langevin.FixedDimension.SmoothFamilies
import RTS.Langevin.FixedDimension.LeavesPoles
import RTS.Concentration.FixedStep.RotationalSymmetry
import RTS.Bias.AveragedStep.NoisyKickExpansions
/-!
# Angle and squared radius as coordinates of the pair (part of `res:finiteD`(i))

`x·u = √R sin ψ` with `R = |x|²`. In the coordinates `(ψ, R)` the noise of one step enters the angle additively up to second
order: `ψ' = ψ + η·n + F (h, (ψ, R), η)` and `R' = R + h H (h, (ψ, R), η)` with smooth `F` and `H` (`step_coord`),
`F (0, p, 0) = 0` and `D_η F (0, p, 0) = 0` (`F_zero`, `F_der`), and `H (0, p, 0) = 2 √R sin ψ`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal ContDiff

namespace RTS.FinDCoord
open Sampler AvgKick AvgTaylor FinDBase FinDExpand FinDPole NoisyStep TextNoiseSym

/-- A smooth positive function that equals `x` for `x ≥ c`. -/
noncomputable def cut (c x : ℝ) : ℝ := x * smoothTransition ((2 * x - c) / c) + c * (1 - smoothTransition ((2 * x - c) / c))
/-- A smooth positive function that equals `√x` for `x ≥ c`. -/
noncomputable def rt (c x : ℝ) : ℝ := √(cut c x)

variable {c : ℝ}

theorem cut_eq (c0 : 0 < c) {x : ℝ} (h : c ≤ x) : cut c x = x := by
  have : 1 ≤ (2 * x - c) / c := by rw [le_div_iff₀ c0]; linarith
  rw [cut, smoothTransition.one_of_one_le this]; ring

theorem cut_pos (c0 : 0 < c) (x : ℝ) : 0 < cut c x := by
  have a := smoothTransition.nonneg ((2 * x - c) / c)
  have b := smoothTransition.le_one ((2 * x - c) / c)
  rcases le_or_gt x (c / 2) with h | h
  · have : (2 * x - c) / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) c0.le
    rw [cut, smoothTransition.zero_of_nonpos this]; simpa using c0
  · have x0 : 0 < x := by linarith
    rw [cut]
    rcases a.eq_or_lt with h1 | h1
    · rw [← h1]; simpa using c0
    · have h2 := mul_pos x0 h1
      have h3 := mul_nonneg c0.le (by linarith : 0 ≤ 1 - smoothTransition ((2 * x - c) / c))
      linarith

theorem rt_pos (c0 : 0 < c) (x : ℝ) : 0 < rt c x := sqrt_pos.mpr (cut_pos c0 x)
theorem rt_eq (c0 : 0 < c) {x : ℝ} (h : c ≤ x) : rt c x = √x := by rw [rt, cut_eq c0 h]

theorem contDiff_rt (c0 : 0 < c) {k : ℕ∞} : ContDiff ℝ k (rt c) := by
  have h1 : ContDiff ℝ k fun x : ℝ => smoothTransition ((2 * x - c) / c) :=
    smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const c)
  have h2 : ContDiff ℝ k (cut c) := (contDiff_id.mul h1).add (contDiff_const.mul (contDiff_const.sub h1))
  exact h2.sqrt fun x => (cut_pos c0 x).ne'

theorem hasDerivAt_rt (c0 : 0 < c) {x : ℝ} (h : c < x) : HasDerivAt (rt c) (1 / (2 * √x)) x := by
  refine (hasDerivAt_sqrt (c0.trans h).ne').congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds h] with y hy
  exact rt_eq c0 hy.le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The position after the first half drift. -/
noncomputable def Yc (c : ℝ) (u n : Dir E) (z : ℝ × (ℝ × ℝ) × E) : E :=
  (rt c z.2.1.2 * sin z.2.1.1 + z.1 / 2) • (u : E) + (rt c z.2.1.2 * cos z.2.1.1) • (n : E)
/-- Its component along the new direction. -/
noncomputable def Pc (c κ : ℝ) (u n : Dir E) (z : ℝ × (ℝ × ℝ) × E) : ℝ :=
  ⟪Yc c u n z, Ut (-((κ * z.1) • Yc c u n z) + z.2.2) u⟫
/-- The squared normal part after the step. -/
noncomputable def Gc (c κ : ℝ) (u n : Dir E) (z : ℝ × (ℝ × ℝ) × E) : ℝ := ‖Yc c u n z‖ ^ 2 - Pc c κ u n z ^ 2
/-- The change of the angle without the linear noise term. -/
noncomputable def Fc (c κ : ℝ) (u n : Dir E) (z : ℝ × (ℝ × ℝ) × E) : ℝ :=
  arctan ((Pc c κ u n z + z.1 / 2) * (rt c (Gc c κ u n z))⁻¹) - z.2.1.1 - ⟪z.2.2, (n : E)⟫
/-- The change of the squared radius divided by `h`. -/
noncomputable def Hc (c κ : ℝ) (u n : Dir E) (z : ℝ × (ℝ × ℝ) × E) : ℝ := rt c z.2.1.2 * sin z.2.1.1 + (Pc c κ u n z + z.1 / 2)
/-- The pair with angle `ψ` and squared radius `R`. -/
noncomputable def ch (p : ℝ × ℝ) : ℝ × ℝ := (p.2, √p.2 * sin p.1)

variable {κ : ℝ} {u n : Dir E}

theorem contDiff_Yc (c0 : 0 < c) {k : ℕ∞} : ContDiff ℝ k (Yc c u n) := by
  have r : ContDiff ℝ k fun z : ℝ × (ℝ × ℝ) × E => rt c z.2.1.2 := (contDiff_rt c0).comp (by fun_prop)
  have s : ContDiff ℝ k fun z : ℝ × (ℝ × ℝ) × E => sin z.2.1.1 := contDiff_sin.comp (by fun_prop)
  have o : ContDiff ℝ k fun z : ℝ × (ℝ × ℝ) × E => cos z.2.1.1 := contDiff_cos.comp (by fun_prop)
  exact (((r.mul s).add (contDiff_fst.div_const 2)).smul contDiff_const).add ((r.mul o).smul contDiff_const)

theorem contDiff_Pc (c0 : 0 < c) {k : ℕ∞} : ContDiff ℝ k (Pc c κ u n) := by
  have y : ContDiff ℝ k (Yc c u n) := contDiff_Yc c0
  have w : ContDiff ℝ k fun z : ℝ × (ℝ × ℝ) × E => -((κ * z.1) • Yc c u n z) + z.2.2 :=
    (((contDiff_const.mul contDiff_fst).smul y).neg).add (by fun_prop)
  exact y.inner ℝ (AvgKickMean.cd_Ut w contDiff_const)

theorem contDiff_Gc (c0 : 0 < c) {k : ℕ∞} : ContDiff ℝ k (Gc c κ u n) :=
  ((contDiff_Yc c0).norm_sq ℝ).sub ((contDiff_Pc c0).pow 2)

theorem contDiff_Fc (c0 : 0 < c) {k : ℕ∞} : ContDiff ℝ k (Fc c κ u n) := by
  have r : ContDiff ℝ k fun z => (rt c (Gc c κ u n z))⁻¹ :=
    ((contDiff_rt c0).comp (contDiff_Gc c0)).inv fun z => (rt_pos c0 _).ne'
  have a : ContDiff ℝ k fun z => arctan ((Pc c κ u n z + z.1 / 2) * (rt c (Gc c κ u n z))⁻¹) :=
    contDiff_arctan.comp (((contDiff_Pc c0).add (contDiff_fst.div_const 2)).mul r)
  have b : ContDiff ℝ k fun z : ℝ × (ℝ × ℝ) × E => ⟪z.2.2, (n : E)⟫ := ContDiff.inner ℝ (by fun_prop) contDiff_const
  exact (a.sub (by fun_prop)).sub b

theorem contDiff_Hc (c0 : 0 < c) {k : ℕ∞} : ContDiff ℝ k (Hc c κ u n) := by
  have r : ContDiff ℝ k fun z : ℝ × (ℝ × ℝ) × E => rt c z.2.1.2 := (contDiff_rt c0).comp (by fun_prop)
  have s : ContDiff ℝ k fun z : ℝ × (ℝ × ℝ) × E => sin z.2.1.1 := contDiff_sin.comp (by fun_prop)
  exact (r.mul s).add ((contDiff_Pc c0).add (contDiff_fst.div_const 2))

theorem plane (hun : ⟪(u : E), (n : E)⟫ = 0) (a b : ℝ) : ⟪a • (u : E) + b • (n : E), (u : E)⟫ = a ∧
    (∀ w, ⟪a • (u : E) + b • (n : E), w⟫ = a * ⟪(u : E), w⟫ + b * ⟪(n : E), w⟫) ∧ ‖a • (u : E) + b • (n : E)‖ ^ 2 =
        a ^ 2 + b ^ 2 := by
  have hu : ⟪(u : E), (u : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir]; norm_num
  have g : ∀ w, ⟪a • (u : E) + b • (n : E), w⟫ = a * ⟪(u : E), w⟫ + b * ⟪(n : E), w⟫ := fun w => by
    rw [inner_add_left, inner_smul_left, inner_smul_left]; simp
  refine ⟨by rw [g, hu, real_inner_comm, hun]; ring, g, ?_⟩
  rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hun, norm_dir, norm_dir, norm_eq_abs,
      norm_eq_abs,
    mul_one, mul_one, sq_abs, sq_abs]; ring

theorem Pc_zero (hun : ⟪(u : E), (n : E)⟫ = 0) (ψ R : ℝ) : Pc c κ u n (0, (ψ, R), 0) = rt c R * sin ψ := by
  simp only [Pc, Yc, mul_zero, zero_smul, neg_zero, add_zero, zero_div]
  rw [Ut_dir, KK_zero, (plane hun _ _).1]

theorem H_zero (hun : ⟪(u : E), (n : E)⟫ = 0) (ψ R : ℝ) : Hc c κ u n (0, (ψ, R), 0) = 2 * rt c R * sin ψ := by
  rw [Hc, Pc_zero hun]; ring

theorem G_zero (hun : ⟪(u : E), (n : E)⟫ = 0) (ψ R : ℝ) : Gc c κ u n (0, (ψ, R), 0) = rt c R ^ 2 * cos ψ ^ 2 := by
  rw [Gc, Pc_zero hun, Yc]
  simp only [zero_div, add_zero]
  rw [(plane hun _ _).2.2]; ring

theorem F_zero (hun : ⟪(u : E), (n : E)⟫ = 0) (c0 : 0 < c) {ψ R : ℝ} (hR : c ≤ R) (hq : c ≤ R * cos ψ ^ 2) (h1 : -(π / 2) < ψ)
    (h2 : ψ < π / 2) :
    Fc c κ u n (0, (ψ, R), 0) = 0 := by
  have R0 : 0 < R := c0.trans_le hR
  have hc : 0 < cos ψ := cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have e : rt c (R * cos ψ ^ 2) = √R * cos ψ := by rw [rt_eq c0 hq, sqrt_mul R0.le, sqrt_sq hc.le]
  rw [Fc, Pc_zero hun, G_zero hun, rt_eq c0 hR, sq_sqrt R0.le, e]
  have : (√R * sin ψ + 0 / 2) * (√R * cos ψ)⁻¹ = tan ψ := by
    have := (sqrt_pos.mpr R0).ne'
    rw [tan_eq_sin_div_cos]; field_simp; ring
  simp only [inner_zero_left, sub_zero]
  rw [this, arctan_tan h1 h2, sub_self]

theorem F_der (hun : ⟪(u : E), (n : E)⟫ = 0) (c0 : 0 < c) {ψ R : ℝ} (hR : c ≤ R) (hq : c < R * cos ψ ^ 2) (h1 : -(π / 2) < ψ)
    (h2 : ψ < π / 2)
    (w : E) : fderiv ℝ (Fc c κ u n) (0, (ψ, R), 0) (0, 0, w) = 0 := by
  have R0 : 0 < R := c0.trans_le hR
  have hc : 0 < cos ψ := cos_pos_of_mem_Ioo ⟨h1, h2⟩
  rw [← FinDSmooth.der_eq]
  refine der_one (contDiff_Fc c0 (k := 1)) _ _ ?_
  obtain ⟨q, hqd⟩ : ∃ q, q = √R * cos ψ := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = √R * sin ψ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : E, Y = Q • (u : E) + q • (n : E) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hqd]; have := sqrt_pos.mpr R0; positivity
  have q2 : q ^ 2 = R * cos ψ ^ 2 := by rw [hqd, mul_pow, sq_sqrt R0.le]
  have Q2 : q ^ 2 + Q ^ 2 = R := by rw [q2, hQd, mul_pow, sq_sqrt R0.le, ← mul_add, add_comm, sin_sq_add_cos_sq, mul_one]
  obtain ⟨p1, p2, p3⟩ := plane hun Q q
  rw [← hY] at p1 p2 p3
  have e : ∀ t : ℝ, Fc c κ u n ((0, (ψ, R), 0) + t • (0, 0, w)) =
      arctan (⟪Y, (KK (t • w) u : E)⟫ * (rt c (R - ⟪Y, (KK (t • w) u : E)⟫ ^ 2))⁻¹) - ψ - t * ⟪w, (n : E)⟫ := fun t => by
    have z : ((0, (ψ, R), 0) : ℝ × (ℝ × ℝ) × E) + t • (0, 0, w) = (0, (ψ, R), t • w) := by ext <;> simp
    have y : Yc c u n (0, (ψ, R), t • w) = Y := by
      rw [Yc, hY, hQd, hqd]; simp only [rt_eq c0 hR, zero_div, add_zero]
    have p : Pc c κ u n (0, (ψ, R), t • w) = ⟪Y, (KK (t • w) u : E)⟫ := by
      rw [Pc, y]; simp only [mul_zero, zero_smul, neg_zero, zero_add]; rw [Ut_dir]
    rw [z, Fc, Gc, y, p, p3]
    simp only [zero_div, add_zero, real_inner_smul_left]
    rw [add_comm (Q ^ 2), Q2]
  simp only [e]
  have d0 := d_ray Y w u 0
  rw [zero_smul, KK_zero, p1, p2] at d0
  have v0 : ⟪Y, (KK ((0 : ℝ) • w) u : E)⟫ = Q := by rw [zero_smul, KK_zero, p1]
  have d1 : HasDerivAt (fun t : ℝ => R - ⟪Y, (KK (t • w) u : E)⟫ ^ 2) (-(2 * Q * (q * ⟪(n : E), w⟫))) 0 := by
    refine ((d0.pow 2).const_sub R).congr_deriv ?_
    rw [v0]; push_cast; ring
  have v1 : R - ⟪Y, (KK ((0 : ℝ) • w) u : E)⟫ ^ 2 = q ^ 2 := by rw [v0]; linarith
  have d2 : HasDerivAt (rt c) (1 / (2 * q)) (R - ⟪Y, (KK ((0 : ℝ) • w) u : E)⟫ ^ 2) := by
    rw [v1]
    have := hasDerivAt_rt c0 (x := q ^ 2) (by rw [q2]; exact hq)
    rwa [sqrt_sq q0.le] at this
  have v3 : rt c (R - Q ^ 2) = q := by
    rw [show R - Q ^ 2 = q ^ 2 by linarith, rt_eq c0 (by rw [q2]; exact hq.le), sqrt_sq q0.le]
  have d3 := ((d2.comp (0 : ℝ) d1).inv (by simp only [Function.comp]; rw [v0, v3]; exact q0.ne'))
  have d4 := ((d0.mul d3).arctan.sub_const ψ).sub ((hasDerivAt_id (0 : ℝ)).mul_const ⟪w, (n : E)⟫)
  refine d4.congr_deriv ?_
  simp only [Function.comp, Pi.inv_apply, Pi.mul_apply]
  rw [v0, v3, real_inner_comm (n : E) w]
  have q1 := q0.ne'
  have r1 : q ^ 2 + Q ^ 2 ≠ 0 := by rw [Q2]; exact R0.ne'
  field_simp
  ring

theorem H_der (hun : ⟪(u : E), (n : E)⟫ = 0) (c0 : 0 < c) (ψ R : ℝ) :
    fderiv ℝ (Hc c κ u n) (0, (ψ, R), 0) (0, (1, 0), 0) = 2 * rt c R * cos ψ := by
  rw [← FinDSmooth.der_eq]
  refine der_one (contDiff_Hc c0 (k := 1)) _ _ ?_
  have z : ∀ t : ℝ, ((0, (ψ, R), 0) : ℝ × (ℝ × ℝ) × E) + t • (0, (1, 0), 0) = (0, (ψ + t, R), 0) := fun t => by ext <;> simp
  simp only [z, H_zero hun]
  have d := ((hasDerivAt_id (0 : ℝ)).const_add ψ).sin.const_mul (2 * rt c R)
  refine d.congr_deriv ?_
  simp

/-- **One step in the coordinates `(ψ, R)`.** -/
theorem step_coord (hun : ⟪(u : E), (n : E)⟫ = 0) (c0 : 0 < c) {ψ R : ℝ} (hR : c ≤ R) (hc : 0 ≤ cos ψ) (h τ : ℝ) (ζ : E)
    (hq : c ≤ Gc c κ u n (h, (ψ, R), τ • ζ)) :
    obs (stp h τ (κ * h) (sec u n (ch (ψ, R))) ζ) =
      ch (ψ + ⟪τ • ζ, (n : E)⟫ + Fc c κ u n (h, (ψ, R), τ • ζ), R + h * Hc c κ u n (h, (ψ, R), τ • ζ)) := by
  have R0 : 0 < R := c0.trans_le hR
  have s : sec u n (ch (ψ, R)) = ((√R * sin ψ) • (u : E) + (√R * cos ψ) • (n : E), u) := by
    have : R - (√R * sin ψ) ^ 2 = R * cos ψ ^ 2 := by rw [mul_pow, sq_sqrt R0.le, cos_sq']; ring
    rw [sec, ch]; simp only
    rw [this, sqrt_mul R0.le, sqrt_sq hc]
  set z : ℝ × (ℝ × ℝ) × E := (h, (ψ, R), τ • ζ) with hz
  have m : md h (sec u n (ch (ψ, R))) = Yc c u n z := by
    rw [s, md, Yc, hz]; simp only [rt_eq c0 hR]
    rw [add_smul]; abel
  have v : ⟪md h (sec u n (ch (ψ, R))), (nd h τ (κ * h) (sec u n (ch (ψ, R))) ζ : E)⟫ = Pc c κ u n z := by
    have : nd h τ (κ * h) (sec u n (ch (ψ, R))) ζ = KK (-((κ * h) • Yc c u n z) + τ • ζ) u := by
      rw [nd, m]; rfl
    rw [this, m, Pc, Ut_dir]
  obtain ⟨f1, f2⟩ := stp_facts h τ (κ * h) (sec u n (ch (ψ, R))) ζ
  rw [v] at f1 f2
  rw [m] at f2
  have g : qs (stp h τ (κ * h) (sec u n (ch (ψ, R))) ζ) = Gc c κ u n z := f2
  set s' := stp h τ (κ * h) (sec u n (ch (ψ, R))) ζ with hs'
  set P := Pc c κ u n z with hP
  set G := Gc c κ u n z with hG
  have G0 : 0 < G := c0.trans_le hq
  have a1 : ψ + ⟪τ • ζ, (n : E)⟫ + Fc c κ u n z = arctan ((P + h / 2) * (√G)⁻¹) := by
    rw [Fc, ← hP, ← hG, rt_eq c0 hq]; simp only [hz]; ring
  have a2 : R + h * Hc c κ u n z = (P + h / 2) ^ 2 + G := by
    have : ‖Yc c u n z‖ ^ 2 = (√R * sin ψ + h / 2) ^ 2 + (√R * cos ψ) ^ 2 := by
      rw [Yc, (plane hun _ _).2.2]; simp only [hz, rt_eq c0 hR]
    have e : G = (√R * sin ψ + h / 2) ^ 2 + (√R * cos ψ) ^ 2 - P ^ 2 := by rw [hG, Gc, this]
    have r : (√R * sin ψ) ^ 2 + (√R * cos ψ) ^ 2 = R := by
      rw [mul_pow, mul_pow, ← mul_add, sin_sq_add_cos_sq, sq_sqrt R0.le, mul_one]
    rw [Hc, ← hP, e]; simp only [hz, rt_eq c0 hR]
    linear_combination (-1 : ℝ) * r
  have b1 : ‖s'.1‖ ^ 2 = (P + h / 2) ^ 2 + G := by rw [← f1, ← g, qs]; ring
  have b2 : √((P + h / 2) ^ 2 + G) * sin (arctan ((P + h / 2) * (√G)⁻¹)) = P + h / 2 := by
    have r : 0 < √G := sqrt_pos.mpr G0
    have e : 1 + ((P + h / 2) * (√G)⁻¹) ^ 2 = ((P + h / 2) ^ 2 + G) / G := by
      rw [mul_pow, inv_pow, sq_sqrt G0.le]; field_simp; ring
    have k : 0 < (P + h / 2) ^ 2 + G := by positivity
    have k1 := (sqrt_pos.mpr k).ne'
    rw [sin_arctan, e, sqrt_div k.le]
    field_simp
  have c1 : obs s' = (‖s'.1‖ ^ 2, Qs s') := rfl
  rw [c1, f1, b1, ch]
  simp only
  rw [a1, a2, b2]

end RTS.FinDCoord
