import RTS.Dynamics.PolarGaussian.TanhBijection
import RTS.Basics.Analysis.PartialDerivatives

/-!
# The limit map of the noise-free step (paper: `thm:limit-chain`(i))

In the limit of large dimension one DKD step on `N(0, I)` acts on `R = |x|²/D`, `Q = x·u/√D` by
`F`. The fixed point is computed for every step size, with the derivative there.
-/

open Real Filter Topology

namespace RTS.LimitOrbit

/-- Radius squared and normal velocity at the midpoint. -/
noncomputable def rr (h R Q : ℝ) : ℝ := R + h * Q + h ^ 2 / 4
noncomputable def pp (h Q : ℝ) : ℝ := Q + h / 2

/-- `y·u'/√D` after the kick, as a function of the midpoint values `r = |y|²/D`, `p = y·u/√D`.
The kick has rapidity `δ = h √r` toward the origin. -/
noncomputable def ee (h r p : ℝ) : ℝ :=
  (p * cosh (h * √r) - √r * sinh (h * √r)) / (cosh (h * √r) - p / √r * sinh (h * √r))

/-- The limit map. -/
noncomputable def F (h : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (rr h z.1 z.2 + h * ee h (rr h z.1 z.2) (pp h z.2) + h ^ 2 / 4,
    ee h (rr h z.1 z.2) (pp h z.2) + h / 2)

/-- `ee` in rapidity form: `√r tanh (η - h√r)` for `p = √r tanh η`. -/
theorem ee_tanh {h r η : ℝ} (hr : 0 < r) : ee h r (√r * tanh η) = √r * tanh (η - h * √r) := by
  have hs : √r ≠ 0 := (sqrt_pos.mpr hr).ne'
  have h1 := (cosh_pos η).ne'
  have h2 := (cosh_pos (η - h * √r)).ne'
  rw [cosh_sub] at h2
  rw [ee, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, sinh_sub, cosh_sub]
  have e1 : cosh (h * √r) - √r * (sinh η / cosh η) / √r * sinh (h * √r) =
      (cosh η * cosh (h * √r) - sinh η * sinh (h * √r)) / cosh η := by field_simp
  have e2 : √r * (sinh η / cosh η) * cosh (h * √r) - √r * sinh (h * √r) =
      √r * (sinh η * cosh (h * √r) - cosh η * sinh (h * √r)) / cosh η := by field_simp
  rw [e1, e2, div_div_div_cancel_right₀ h1, mul_div_assoc]

theorem mono : StrictMonoOn (fun δ : ℝ => 2 * δ * tanh (δ / 2)) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha : 0 ≤ a := ha
  have t1 : tanh (a / 2) < tanh (b / 2) := tanh_strictMono (by linarith)
  have t0 : 0 ≤ tanh (a / 2) := by simpa using tanh_strictMono.monotone (by linarith : (0:ℝ) ≤ a / 2)
  change 2 * a * tanh (a / 2) < 2 * b * tanh (b / 2)
  nlinarith

/-- The equation `2 δ tanh (δ/2) = h²` has exactly one positive solution. -/
theorem exists_unique_rapidity {h : ℝ} (hh : 0 < h) :
    ∃! δ : ℝ, 0 < δ ∧ 2 * δ * tanh (δ / 2) = h ^ 2 := by
  have cont : Continuous fun δ : ℝ => 2 * δ * tanh (δ / 2) := by
    have := continuous_tanh
    fun_prop
  -- a point where the function exceeds `h²`
  have big : ∃ b : ℝ, 0 < b ∧ h ^ 2 ≤ 2 * b * tanh (b / 2) := by
    refine ⟨2 * (1 + h ^ 2), by positivity, ?_⟩
    have t1 : tanh 1 ≤ tanh (2 * (1 + h ^ 2) / 2) :=
      tanh_strictMono.monotone (by nlinarith [sq_nonneg h])
    have t2 : (1:ℝ) / 4 ≤ tanh 1 := by
      rw [tanh_eq_sinh_div_cosh, le_div_iff₀ (cosh_pos _), sinh_eq, cosh_eq]
      have e1 := add_one_le_exp (1:ℝ)
      have e2 : exp (-1:ℝ) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
      linarith
    nlinarith [sq_nonneg h]
  obtain ⟨b, b0, hb⟩ := big
  obtain ⟨δ, hδ, e⟩ := intermediate_value_Icc b0.le cont.continuousOn
    (show h ^ 2 ∈ Set.Icc (2 * 0 * tanh (0 / 2)) (2 * b * tanh (b / 2)) from
      ⟨by rw [mul_zero, zero_mul]; positivity, hb⟩)
  have e : 2 * δ * tanh (δ / 2) = h ^ 2 := e
  have δ0 : 0 < δ := by
    rcases hδ.1.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, zero_mul] at e; exact absurd e (by positivity)
    · exact h0
  refine ⟨δ, ⟨δ0, e⟩, fun δ' ⟨h1, h2⟩ => ?_⟩
  exact mono.injOn (Set.mem_Ici.mpr h1.le) (Set.mem_Ici.mpr δ0.le) (h2.trans e.symm)

variable {h δ : ℝ}

/-- Radius squared at the midpoint of the fixed orbit. -/
theorem mid_eq (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) :
    δ / sinh δ + h ^ 2 / 4 = (δ / h) ^ 2 := by
  have ht : 0 < tanh (δ / 2) := tanh_pos (by linarith)
  have hs : 0 < sinh δ := sinh_pos_iff.mpr d0
  have h1 := sinh_of_half δ
  have h2 : 0 < 1 - tanh (δ / 2) ^ 2 := by linarith [tanh_sq_lt_one (δ / 2)]
  have e : sinh δ = 2 * tanh (δ / 2) / (1 - tanh (δ / 2) ^ 2) := by rw [eq_div_iff h2.ne', h1]
  rw [div_pow, ← hd, e]
  field_simp
  ring

/-- `thm:limit-chain`(i): `(R_c, 0)` with `R_c = δ / sinh δ` is a fixed point. -/
theorem fixed (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) :
    F h (δ / sinh δ, 0) = (δ / sinh δ, 0) := by
  have hr : rr h (δ / sinh δ) 0 = (δ / h) ^ 2 := by rw [← mid_eq h0 d0 hd, rr]; ring
  have hq : √((δ / h) ^ 2) = δ / h := sqrt_sq (by positivity)
  have ht : pp h 0 = √((δ / h) ^ 2) * tanh (δ / 2) := by
    rw [hq, pp]; field_simp; nlinarith [hd]
  have he : ee h ((δ / h) ^ 2) (pp h 0) = -(h / 2) := by
    rw [ht, ee_tanh (by positivity), hq, show δ / 2 - h * (δ / h) = -(δ / 2) by field_simp; ring,
      tanh_neg]
    field_simp; nlinarith [hd]
  simp only [F, hr, he]
  refine Prod.ext ?_ (by simp)
  simp only
  rw [← mid_eq h0 d0 hd]; ring

/-- `thm:limit-chain`(i): the normalizer of the kick is one on the fixed orbit. -/
theorem normalizer (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) :
    cosh (h * (δ / h)) - pp h 0 / (δ / h) * sinh (h * (δ / h)) = 1 := by
  have h2 : 0 < 1 - tanh (δ / 2) ^ 2 := by linarith [tanh_sq_lt_one (δ / 2)]
  have e1 := cosh_of_half δ
  have e2 := sinh_of_half δ
  have e3 : pp h 0 / (δ / h) = tanh (δ / 2) := by rw [pp]; field_simp; nlinarith [hd]
  rw [e3, mul_div_cancel₀ _ h0.ne']
  refine mul_right_cancel₀ h2.ne' ?_
  linear_combination e1 - tanh (δ / 2) * e2

/-- `thm:limit-chain`(i): the fixed point is unique among all states with `Q² < R`. -/
theorem fixed_unique (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) {R Q : ℝ}
    (hm : Q ^ 2 < R) (hF : F h (R, Q) = (R, Q)) : R = δ / sinh δ ∧ Q = 0 := by
  obtain ⟨r, hrd⟩ : ∃ r, r = rr h R Q := ⟨_, rfl⟩
  obtain ⟨p, hpd⟩ : ∃ p, p = pp h Q := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrd, rr]; nlinarith [sq_nonneg (Q + h / 2)]
  have hp : p ^ 2 < r := by rw [hrd, hpd, rr, pp]; nlinarith
  have e1 : ee h r p + h / 2 = Q := by rw [hrd, hpd]; exact congrArg Prod.snd hF
  have e2 : r + h * ee h r p + h ^ 2 / 4 = R := by rw [hrd, hpd]; exact congrArg Prod.fst hF
  have hQ : Q = 0 := by
    have : h * (2 * Q) = 0 := by
      have e3 : r = R + h * Q + h ^ 2 / 4 := hrd
      have e4 : ee h r p = Q - h / 2 := by linarith
      rw [e4, e3] at e2; linarith
    simpa [h0.ne'] using this
  have hs := sqrt_pos.mpr hr
  have hs2 : √r ^ 2 = r := sq_sqrt hr.le
  -- the rapidity at the midpoint
  have hlt : |p / √r| < 1 := by
    rw [abs_div, abs_of_pos hs, div_lt_one hs]
    exact abs_lt_of_sq_lt_sq (by rwa [hs2]) hs.le
  have hη := tanh_atanh hlt
  set η := atanh (p / √r)
  have pe : p = √r * tanh η := by rw [hη]; field_simp
  have pq : p = h / 2 := by rw [hpd, pp, hQ, zero_add]
  have ev : √r * tanh (η - h * √r) = -(√r * tanh η) := by
    rw [← ee_tanh hr, ← pe]; rw [hQ] at e1; linarith
  have et : tanh (η - h * √r) = tanh (-η) := by
    rw [tanh_neg]; exact mul_left_cancel₀ hs.ne' (by linarith)
  have eη : h * √r = 2 * η := by linarith [tanh_injective et]
  -- so `h √r` solves the same equation
  have hd' : 0 < h * √r ∧ 2 * (h * √r) * tanh (h * √r / 2) = h ^ 2 := by
    refine ⟨by positivity, ?_⟩
    have e5 : h * √r / 2 = η := by linarith
    rw [e5]
    have : √r * tanh η = h / 2 := by rw [← pe, pq]
    calc 2 * (h * √r) * tanh η = 2 * h * (√r * tanh η) := by ring
      _ = h ^ 2 := by rw [this]; ring
  have eδ : h * √r = δ := (exists_unique_rapidity h0).unique hd' ⟨d0, hd⟩
  refine ⟨?_, hQ⟩
  have hm2 := mid_eq h0 d0 hd
  have e6 : r = (δ / h) ^ 2 := by rw [← eδ, mul_div_cancel_left₀ _ h0.ne', hs2]
  rw [hrd, rr, hQ] at e6
  linarith

/-- `h` times the derivative of `ee` in `r` at the fixed orbit, with `T = tanh (δ/2)`. -/
noncomputable def kap (δ : ℝ) : ℝ := -(2 * tanh (δ / 2) ^ 2 + δ * tanh (δ / 2) * (1 - tanh (δ / 2) ^ 2))

theorem ee_deriv (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) :
    D2 (fun w => ee h w.1 w.2) (kap δ / h) 1 ((δ / h) ^ 2, h / 2) := by
  have hq0 : 0 < δ / h := by positivity
  have hq : √((δ / h) ^ 2) = δ / h := sqrt_sq hq0.le
  have hr : (0:ℝ) < (δ / h) ^ 2 := by positivity
  have hδ : h * (δ / h) = δ := mul_div_cancel₀ _ h0.ne'
  have hz := normalizer h0 d0 hd
  rw [hδ, pp, zero_add] at hz
  have s1 : D2 (fun w => √w.1) (h / (2 * δ)) 0 ((δ / h) ^ 2, h / 2) := by
    refine (D2.comp (f := fun w => w.1) (hasDerivAt_sqrt hr.ne') D2.fst).cg ?_ (by simp)
    rw [hq]; field_simp
  have s2 : D2 (fun w => h * √w.1) (h * (h / (2 * δ))) 0 ((δ / h) ^ 2, h / 2) :=
    ((D2.const h).mul s1).cg (by simp) (by simp)
  have hc : D2 (fun w => cosh (h * √w.1)) (sinh δ * (h * (h / (2 * δ)))) 0 ((δ / h) ^ 2, h / 2) :=
    (D2.comp (f := fun w => h * √w.1) (hasDerivAt_cosh _) s2).cg (by simp only [hq, hδ]) (by simp)
  have hs : D2 (fun w => sinh (h * √w.1)) (cosh δ * (h * (h / (2 * δ)))) 0 ((δ / h) ^ 2, h / 2) :=
    (D2.comp (f := fun w => h * √w.1) (hasDerivAt_sinh _) s2).cg (by simp only [hq, hδ]) (by simp)
  have num := (D2.snd.mul hc).sub (s1.mul hs)
  have den := hc.sub ((D2.snd.div s1 (by simp only [hq]; exact hq0.ne')).mul hs)
  have tot := num.div den (by simp only [hq, hδ, hz]; exact one_ne_zero)
  have e1 := cosh_of_half δ
  have e2 := sinh_of_half δ
  have h2 : 0 < 1 - tanh (δ / 2) ^ 2 := by linarith [tanh_sq_lt_one (δ / 2)]
  have e3 : cosh δ = (1 + tanh (δ / 2) ^ 2) / (1 - tanh (δ / 2) ^ 2) := by rw [eq_div_iff h2.ne', e1]
  have e4 : sinh δ = 2 * tanh (δ / 2) / (1 - tanh (δ / 2) ^ 2) := by rw [eq_div_iff h2.ne', e2]
  have ht : 0 < tanh (δ / 2) := tanh_pos (by linarith)
  have e5 : δ = h ^ 2 / (2 * tanh (δ / 2)) := by rw [← hd]; field_simp
  refine tot.cg ?_ ?_
  · simp only [hq, hδ, hz, kap]
    rw [e3, e4]
    generalize tanh (δ / 2) = T at *
    rw [e5]
    field_simp
    ring
  · simp only [hq, hδ, hz]
    rw [e3, e4]
    generalize tanh (δ / 2) = T at *
    rw [e5]
    field_simp
    ring

/-- The derivative of the limit map at the fixed point, as a matrix. -/
noncomputable def J (h δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + kap δ, h * (2 + kap δ); kap δ / h, 1 + kap δ]

/-- `thm:limit-chain`(i): the four partial derivatives of the limit map at its fixed point. -/
theorem deriv (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) :
    D2 (fun z => (F h z).1) (J h δ 0 0) (J h δ 0 1) (δ / sinh δ, 0) ∧
    D2 (fun z => (F h z).2) (J h δ 1 0) (J h δ 1 1) (δ / sinh δ, 0) := by
  have hr : rr h (δ / sinh δ) 0 = (δ / h) ^ 2 := by rw [← mid_eq h0 d0 hd, rr]; ring
  have hp : pp h 0 = h / 2 := by rw [pp, zero_add]
  have dr : D2 (fun z => rr h z.1 z.2) 1 h (δ / sinh δ, 0) :=
    ((D2.fst.add ((D2.const h).mul D2.snd)).add (D2.const (h ^ 2 / 4))).cg (by simp) (by simp)
  have dp : D2 (fun z => pp h z.2) 0 1 (δ / sinh δ, 0) :=
    (D2.snd.add (D2.const (h / 2))).cg (by simp) (by simp)
  have de : D2 (fun z => ee h (rr h z.1 z.2) (pp h z.2)) (kap δ / h) (kap δ + 1) (δ / sinh δ, 0) := by
    refine (D2.subst (F := fun w => ee h w.1 w.2) (A := kap δ / h) (B := 1) ?_ dr dp).cg ?_ ?_
    · simp only [hr, hp]; exact ee_deriv h0 d0 hd
    · ring
    · field_simp
  constructor
  · refine ((dr.add ((D2.const h).mul de)).add (D2.const (h ^ 2 / 4))).cg ?_ ?_
    · simp only [J, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
      field_simp; ring
    · simp only [J, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
  · refine (de.add (D2.const (h / 2))).cg ?_ ?_ <;> simp [J, add_comm]

/-- `thm:limit-chain`(i): determinant one, and trace `-2 + (4 - h²) sech² (δ/2)`. -/
theorem det_trace (h0 : 0 < h) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) :
    (J h δ).det = 1 ∧ (J h δ).trace = -2 + (4 - h ^ 2) * (1 / cosh (δ / 2) ^ 2) := by
  constructor
  · rw [J, Matrix.det_fin_two_of]; field_simp; ring
  · have hc : 1 / cosh (δ / 2) ^ 2 = 1 - tanh (δ / 2) ^ 2 := by
      have h1 := (cosh_pos (δ / 2)).ne'
      have h2 := cosh_sq (δ / 2)
      rw [tanh_eq_sinh_div_cosh]; field_simp; linarith
    rw [J, Matrix.trace_fin_two_of, hc, ← hd, kap]; ring

/-- `thm:limit-chain`(i): the trace lies in `(-2, 2)` for `h < 2`, equals `-2` at `h = 2`, and is
below `-2` for `h > 2`. With determinant one this is the stability of the fixed point. -/
theorem stable_iff (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) :
    (|(J h δ).trace| < 2 ↔ h < 2) ∧ ((J h δ).trace = -2 ↔ h = 2) ∧ ((J h δ).trace < -2 ↔ 2 < h) := by
  have hc : 0 < 1 / cosh (δ / 2) ^ 2 := by have := cosh_pos (δ / 2); positivity
  have hc1 : 1 / cosh (δ / 2) ^ 2 < 1 := by
    have h1 : 1 < cosh (δ / 2) := one_lt_cosh.mpr (by linarith)
    rw [div_lt_one (by positivity)]; nlinarith
  rw [(det_trace h0 hd).2]
  set s := 1 / cosh (δ / 2) ^ 2
  have k : ∀ x : ℝ, 0 < 4 - x ^ 2 ↔ |x| < 2 := fun x => by
    rw [sub_pos, show (4:ℝ) = 2 ^ 2 by norm_num, sq_lt_sq, abs_two]
  refine ⟨⟨fun h1 => ?_, fun h1 => ?_⟩, ⟨fun h1 => ?_, fun h1 => ?_⟩, ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · by_contra hh
    have : 4 - h ^ 2 ≤ 0 := by nlinarith
    have := mul_nonpos_of_nonpos_of_nonneg this hc.le
    linarith [neg_abs_le (-2 + (4 - h ^ 2) * s)]
  · have h2 : 0 < 4 - h ^ 2 := by nlinarith
    rw [abs_lt]; constructor <;> nlinarith [mul_pos h2 hc, sq_pos_of_pos h0]
  · have : (4 - h ^ 2) * s = 0 := by linarith
    rcases mul_eq_zero.mp this with h2 | h2
    · nlinarith
    · exact absurd h2 hc.ne'
  · rw [h1]; norm_num
  · by_contra hh
    have h2 : 0 ≤ 4 - h ^ 2 := by nlinarith
    linarith [mul_nonneg h2 hc.le]
  · have h2 : 4 - h ^ 2 < 0 := by nlinarith
    linarith [mul_neg_of_neg_of_pos h2 hc]

/-- The angle of one step on the fixed orbit, `2 gd (δ/2)` with `gd x = arcsin (tanh x)`. -/
noncomputable def angle (δ : ℝ) : ℝ := 2 * arcsin (tanh (δ / 2))

theorem cos_angle (δ : ℝ) : cos (angle δ) = 1 - 2 * tanh (δ / 2) ^ 2 := by
  have h := abs_lt.mp (abs_tanh_lt_one (δ / 2))
  rw [angle, cos_two_mul, cos_sq', sin_arcsin h.1.le h.2.le]; ring

theorem sin_angle (δ : ℝ) : sin (angle δ) = 2 * tanh (δ / 2) * √(1 - tanh (δ / 2) ^ 2) := by
  have h := abs_lt.mp (abs_tanh_lt_one (δ / 2))
  rw [angle, sin_two_mul, sin_arcsin h.1.le h.2.le, cos_arcsin]

end RTS.LimitOrbit
