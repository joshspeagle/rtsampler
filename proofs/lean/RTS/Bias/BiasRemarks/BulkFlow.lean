import RTS.Dynamics.GaussianPlane.SturmReducedFlow
import RTS.Concentration.LimitMap.LyapunovAlongFlow

/-!
# The bulk flow (paper: `e:bulk-flow`, `ss:concentration`, `pf:concentration`)

In `R = |x|²/D`, `Q = q/√D` and `m = R - Q²` the bulk flow is `R' = 2 Q`, `Q' = 1 - m - γ Q`, the field `V γ`.

* `conserved`, `closed_loop`: for `γ = 0` the function `J = m e^{-R}` is constant, and an orbit with `m > 0` other than the
  point `(1, 0)` is periodic. It is the whole level set of `J`, which meets `Q = 0` on both sides of `(1, 0)`.
* `rate`: for every `γ` the function `log J` has the derivative `2 γ Q²/m`.
* `exists_orbit`, `attraction`: for `γ > 0` the orbit from any point with `m > 0` exists for all `t ≥ 0` and tends to
  `(1, 0)`.
* `coercive`: `𝓥 = 𝓗 + ε Q g(R)` is large where `m` is small and where `R` is large.
-/

open Real Set Filter Topology MeasureTheory

namespace RTS.TextNoiseBulk

/-- The field of `e:bulk-flow` in `(R, Q)`. -/
def V (γ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (2 * z.2, 1 - (z.1 - z.2 ^ 2) - γ * z.2)

/-- `m e^{-R}`. -/
noncomputable def J (z : ℝ × ℝ) : ℝ := (z.1 - z.2 ^ 2) * exp (-z.1)

theorem V_zero (z : ℝ × ℝ) : V 0 z = SturmFlow.field 1 z := by simp [V, SturmFlow.field]

variable {γ : ℝ} {z : ℝ → ℝ × ℝ}

theorem fst_deriv {w : ℝ × ℝ} {t : ℝ} (h : HasDerivAt z w t) : HasDerivAt (fun t => (z t).1) w.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t h

theorem snd_deriv {w : ℝ × ℝ} {t : ℝ} (h : HasDerivAt z w t) : HasDerivAt (fun t => (z t).2) w.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t h

/-- Along the field, possibly slowed by a factor `k`, `J' = 2 k γ Q² e^{-R}`. -/
theorem J_deriv {k t : ℝ} (h : HasDerivAt z (k • V γ (z t)) t) :
    HasDerivAt (fun t => J (z t)) (2 * k * γ * (z t).2 ^ 2 * exp (-(z t).1)) t := by
  have h1 := fst_deriv h
  have h2 := snd_deriv h
  refine ((h1.fun_sub (h2.fun_pow 2)).fun_mul h1.fun_neg.exp).congr_deriv ?_
  simp only [V, Prod.smul_mk, smul_eq_mul]
  push_cast; ring

/-- **The rate of `log ((m/D) e^{-R/D})`** (`e:bulk-flow`) is `2 γ Q²/m`. -/
theorem rate {t : ℝ} (h : HasDerivAt z (V γ (z t)) t) (hm : 0 < (z t).1 - (z t).2 ^ 2) :
    HasDerivAt (fun t => log (J (z t))) (2 * γ * ((z t).2 ^ 2 / ((z t).1 - (z t).2 ^ 2))) t := by
  have h1 := J_deriv (k := 1) (by rwa [one_smul])
  have j0 : J (z t) ≠ 0 := (mul_pos hm (exp_pos _)).ne'
  refine (h1.log j0).congr_deriv ?_
  have := hm.ne'
  have := (exp_pos (-(z t).1)).ne'
  rw [J]; field_simp

/-- `J ≥ c > 0` bounds `R`. -/
theorem J_bound {w : ℝ × ℝ} {c : ℝ} (hc : 0 < c) (h : c ≤ J w) :
    0 < w.1 - w.2 ^ 2 ∧ w.1 ≤ 2 * log (2 / c) := by
  have m0 : 0 < w.1 - w.2 ^ 2 := pos_of_mul_pos_left (hc.trans_le h) (exp_pos _).le
  refine ⟨m0, ?_⟩
  have h1 : c ≤ w.1 * exp (-w.1) := h.trans (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg w.2]) (exp_pos _).le)
  have h2 : w.1 / 2 ≤ exp (w.1 / 2) := by linarith [add_one_le_exp (w.1 / 2)]
  have h3 : c ≤ 2 * exp (-(w.1 / 2)) := by
    have e : exp (w.1 / 2) * exp (-w.1) = exp (-(w.1 / 2)) := by rw [← exp_add]; congr 1; ring
    nlinarith [mul_le_mul_of_nonneg_right h2 (exp_pos (-w.1)).le]
  have h4 : exp (w.1 / 2) ≤ 2 / c := by
    rw [le_div_iff₀ hc]
    have e : exp (w.1 / 2) * exp (-(w.1 / 2)) = 1 := by rw [← exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left h3 (exp_pos (w.1 / 2)).le]
  have := (le_log_iff_exp_le (by positivity)).mpr h4
  linarith

/-- For `t ≥ 0`, `J` does not decrease and the orbit stays in a bounded set. -/
theorem trap (hγ : 0 ≤ γ) {k : ℝ → ℝ} (hk : ∀ t, 0 ≤ k t) (hz : ∀ t, 0 ≤ t → HasDerivAt z (k t • V γ (z t)) t) (h : 0 < J (z 0))
    {t : ℝ} (ht : 0 ≤ t) : J (z 0) ≤ J (z t) ∧ 0 < (z t).1 - (z t).2 ^ 2 ∧ (z t).1 ≤ 2 * log (2 / J (z 0)) := by
  have mono : MonotoneOn (fun t => J (z t)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t ht => (J_deriv (hz t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (J_deriv (hz t (interior_subset ht))).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(J_deriv (hz t (interior_subset ht))).deriv]
    have := hk t
    positivity
  have h1 := mono self_mem_Ici ht ht
  exact ⟨h1, J_bound h h1⟩

/-! ### No friction: closed loops -/

section free

/-- **`m e^{-R}` is conserved** at `γ = 0` (`e:bulk-flow`). -/
theorem conserved (hz : ∀ t, HasDerivAt z (V 0 (z t)) t) (t : ℝ) : J (z t) = J (z 0) := by
  have hd : ∀ t, HasDerivAt (fun t => J (z t)) 0 t := fun t => by
    refine (J_deriv (γ := 0) (k := 1) (by rw [one_smul]; exact hz t)).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0

/-- A function with a limit whose derivative has a limit has a derivative that tends to zero. -/
theorem lim_deriv {f f' : ℝ → ℝ} {a l l' : ℝ} (hd : ∀ t, a < t → HasDerivAt f (f' t) t) (hf : Tendsto f atTop (𝓝 l))
    (hf' : Tendsto f' atTop (𝓝 l')) : l' = 0 := by
  have h : ∀ t, a < t → ∃ s, t < s ∧ f' s = f (t + 1) - f t := fun t ht => by
    obtain ⟨s, hs, e⟩ := exists_hasDerivAt_eq_slope f f' (show t < t + 1 by linarith)
      (fun r hr => (hd r (ht.trans_le hr.1)).continuousAt.continuousWithinAt) (fun r hr => hd r (ht.trans hr.1))
    exact ⟨s, hs.1, by rw [e]; simp⟩
  choose! ξ h1 h2 using h
  have a1 : Tendsto ξ atTop atTop :=
    tendsto_atTop_mono' _ ((eventually_gt_atTop a).mono fun t ht => (h1 t ht).le) tendsto_id
  have a2 : Tendsto (fun t => f (t + 1) - f t) atTop (𝓝 (l - l)) :=
    (hf.comp (tendsto_atTop_add_const_right _ _ tendsto_id)).sub hf
  rw [sub_self] at a2
  have a3 : Tendsto (fun t => f' (ξ t)) atTop (𝓝 0) :=
    a2.congr' ((eventually_gt_atTop a).mono fun t ht => (h2 t ht).symm)
  exact tendsto_nhds_unique (hf'.comp a1) a3

/-- `J < e^{-1}` away from the fixed point. -/
theorem J_lt {w : ℝ × ℝ} (h : w ≠ (1, 0)) : J w < exp (-1) := by
  have e : exp (-1) = exp (w.1 - 1) * exp (-w.1) := by rw [← exp_add]; congr 1; ring
  rw [J, e]
  refine mul_lt_mul_of_pos_right ?_ (exp_pos _)
  by_cases h1 : w.1 = 1
  · have h2 : w.2 ≠ 0 := fun h2 => h (Prod.ext h1 h2)
    have := pow_pos (abs_pos.mpr h2) 2
    rw [sq_abs] at this
    rw [h1]; simp; linarith [this]
  · have := add_one_lt_exp (sub_ne_zero.mpr h1)
    linarith [sq_nonneg w.2]

/-- After every time the orbit crosses `Q = 0` again. -/
theorem returns (hz : ∀ t, HasDerivAt z (V 0 (z t)) t) (h : 0 < J (z 0)) (h1 : z 0 ≠ (1, 0)) (a : ℝ) :
    ∃ t, a < t ∧ (z t).2 = 0 := by
  by_contra hne
  push Not at hne
  set c := J (z 0) with hc
  have dR : ∀ t, HasDerivAt (fun t => (z t).1) (2 * (z t).2) t := fun t => fst_deriv (hz t)
  have dQ : ∀ t, HasDerivAt (fun t => (z t).2) (1 - c * exp (z t).1) t := fun t => by
    refine (snd_deriv (hz t)).congr_deriv ?_
    have := conserved hz t
    rw [← hc, J] at this
    simp only [V]
    rw [← this, mul_assoc, ← exp_add]; simp
  have cR : Continuous fun t => (z t).1 := continuous_iff_continuousAt.mpr fun t => (dR t).continuousAt
  have cQ : Continuous fun t => (z t).2 := continuous_iff_continuousAt.mpr fun t => (dQ t).continuousAt
  have bd : ∀ t, 0 < (z t).1 - (z t).2 ^ 2 ∧ (z t).1 ≤ 2 * log (2 / c) := fun t => J_bound h (conserved hz t).ge
  -- one sign after `a`
  obtain ⟨s, hs, hQ⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ t, a < t → 0 < s * (z t).2 := by
    have pre := (isPreconnected_Ioi (a := a)).image _ cQ.continuousOn
    rcases (hne (a + 1) (by linarith)).lt_or_gt with h0 | h0
    · refine ⟨-1, .inr rfl, fun t ht => ?_⟩
      by_contra hn
      have : (0 : ℝ) ∈ (fun t => (z t).2) '' Ioi a :=
        pre.ordConnected.out ⟨a + 1, by simp, rfl⟩ ⟨t, ht, rfl⟩ ⟨h0.le, by linarith⟩
      obtain ⟨r, hr, e⟩ := this
      exact hne r hr e
    · refine ⟨1, .inl rfl, fun t ht => ?_⟩
      by_contra hn
      have : (0 : ℝ) ∈ (fun t => (z t).2) '' Ioi a :=
        pre.ordConnected.out ⟨t, ht, rfl⟩ ⟨a + 1, by simp, rfl⟩ ⟨by linarith, h0.le⟩
      obtain ⟨r, hr, e⟩ := this
      exact hne r hr e
  have s2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  -- `s R` is monotone after `a` and bounded, so `R` has a limit
  obtain ⟨l, hl⟩ : ∃ l, Tendsto (fun t => (z t).1) atTop (𝓝 l) := by
    have mono : MonotoneOn (fun t => s * (z t).1) (Ici a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici a) (continuous_const.mul cR).continuousOn
        (fun t _ => ((dR t).const_mul s).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Ici] at ht
      rw [((dR t).const_mul s).deriv]
      linarith [hQ t ht]
    have m2 : Monotone fun t => s * (z (max t a)).1 := fun t t' htt =>
      mono (mem_Ici.mpr (le_max_right t a)) (mem_Ici.mpr (le_max_right t' a)) (max_le_max_right a htt)
    have bdd : BddAbove (range fun t => s * (z (max t a)).1) := by
      refine ⟨2 * log (2 / c), ?_⟩
      rintro _ ⟨t, rfl⟩
      obtain ⟨b1, b2⟩ := bd (max t a)
      have : 0 < (z (max t a)).1 := by linarith [sq_nonneg (z (max t a)).2]
      rcases hs with rfl | rfl <;> simp only [one_mul, neg_mul] <;> linarith
    have t1 := tendsto_atTop_ciSup m2 bdd
    refine ⟨s * ⨆ t, s * (z (max t a)).1, ((t1.const_mul s).congr' ?_)⟩
    filter_upwards [eventually_ge_atTop a] with t ht
    rw [max_eq_left ht, ← mul_assoc, s2, one_mul]
  have lE : Tendsto (fun t => c * exp (z t).1) atTop (𝓝 (c * exp l)) :=
    ((continuous_exp.tendsto l).comp hl).const_mul c
  have sq : ∀ t, (z t).2 ^ 2 = (z t).1 - c * exp (z t).1 := fun t => by
    have := conserved hz t
    rw [← hc, J] at this
    rw [← this, mul_assoc, ← exp_add]; simp
  have lQ : Tendsto (fun t => (z t).2) atTop (𝓝 (s * √(l - c * exp l))) := by
    have t1 := ((continuous_sqrt.tendsto _).comp (hl.sub lE)).const_mul s
    refine t1.congr' ?_
    filter_upwards [eventually_gt_atTop a] with t ht
    have p := hQ t ht
    have e : (z t).1 - c * exp (z t).1 = (s * (z t).2) ^ 2 := by rw [← sq t, mul_pow, pow_two s, s2, one_mul]
    simp only [Function.comp_apply]
    rw [e, sqrt_sq p.le, ← mul_assoc, s2, one_mul]
  have z1 := lim_deriv (a := a) (fun t _ => dR t) hl (lQ.const_mul 2)
  have z2 := lim_deriv (a := a) (fun t _ => dQ t) lQ (tendsto_const_nhds.sub lE)
  have s0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have z3 : √(l - c * exp l) = 0 := by
    have := (mul_eq_zero.mp z1).resolve_left two_ne_zero
    exact (mul_eq_zero.mp this).resolve_left s0
  have l0 : 0 ≤ l - c * exp l := ge_of_tendsto' (hl.sub lE) fun t => by rw [← sq t]; positivity
  have z4 : l - c * exp l = 0 := (sqrt_eq_zero l0).mp z3
  have l1 : l = 1 := by linarith
  have c1 : c = exp (-1) := by
    rw [l1] at z2
    rw [exp_neg]; exact eq_inv_of_mul_eq_one_left (by linarith)
  exact (J_lt h1).ne c1

/-- Reflection of the orbit at a time with `Q = 0`. -/
theorem reflect (hz : ∀ t, HasDerivAt z (V 0 (z t)) t) {a : ℝ} (ha : (z a).2 = 0) (s : ℝ) :
    z (a + s) = ((z (a - s)).1, -(z (a - s)).2) := by
  have h1 : ∀ s, HasDerivAt (fun s => z (a + s)) (SturmFlow.field 1 (z (a + s))) s := fun s => by
    rw [← V_zero]; exact (hz (a + s)).comp_const_add a s
  have h2 : ∀ s, HasDerivAt (fun s => ((z (a - s)).1, -(z (a - s)).2))
      (SturmFlow.field 1 ((z (a - s)).1, -(z (a - s)).2)) s := fun s => by
    have d := (hz (a - s)).comp_const_sub a s
    refine ((fst_deriv d).prodMk (snd_deriv d).fun_neg).congr_deriv ?_
    simp [V, SturmFlow.field]
  have := SturmFlow.flow_unique h1 h2 (by simp only [add_zero, sub_zero]; rw [ha]; exact Prod.ext rfl (by simp [ha]))
  exact congrFun this s

/-- Two points with `x e^{-x} = y e^{-y}` and `0 < x < y` lie on different sides of one. -/
theorem sides {x y : ℝ} (x0 : 0 < x) (h : x < y) (e : x * exp (-x) = y * exp (-y)) : x < 1 ∧ 1 < y := by
  have y0 := x0.trans h
  have e1 : log y - y = log x - x := by
    have := congrArg log e
    rw [log_mul x0.ne' (exp_pos _).ne', log_mul y0.ne' (exp_pos _).ne', log_exp, log_exp] at this
    linarith
  have a1 := log_lt_sub_one_of_pos (div_pos y0 x0) (by rw [Ne, div_eq_one_iff_eq x0.ne']; exact h.ne')
  have a2 := log_lt_sub_one_of_pos (div_pos x0 y0) (by rw [Ne, div_eq_one_iff_eq y0.ne']; exact h.ne)
  rw [log_div y0.ne' x0.ne'] at a1
  rw [log_div x0.ne' y0.ne'] at a2
  constructor
  · by_contra hx
    have : y / x - 1 ≤ y - x := by
      rw [div_sub_one x0.ne', div_le_iff₀ x0]; nlinarith [not_lt.mp hx]
    linarith
  · by_contra hy
    have : x / y - 1 ≤ x - y := by
      rw [div_sub_one y0.ne', div_le_iff₀ y0]; nlinarith [not_lt.mp hy]
    linarith

/-- **Closed loops around `(1, 0)`** (`e:bulk-flow` at `γ = 0`): an orbit with `m > 0` other than the fixed point is
periodic, it is the whole level set of `m e^{-R}`, and it meets `Q = 0` on both sides of `(1, 0)`. -/
theorem closed_loop (hz : ∀ t, HasDerivAt z (V 0 (z t)) t) (h : (z 0).2 ^ 2 < (z 0).1) (h1 : z 0 ≠ (1, 0)) :
    (∃ T, 0 < T ∧ ∀ t, z (t + T) = z t) ∧ (∃ a b, 0 < a ∧ a < 1 ∧ 1 < b ∧ (a, 0) ∈ range z ∧ (b, 0) ∈ range z) ∧
      range z = {w | J w = J (z 0)} := by
  have c0 : 0 < J (z 0) := mul_pos (by linarith) (exp_pos _)
  have dR : ∀ t, HasDerivAt (fun t => (z t).1) (2 * (z t).2) t := fun t => fst_deriv (hz t)
  have cR : Continuous fun t => (z t).1 := continuous_iff_continuousAt.mpr fun t => (dR t).continuousAt
  obtain ⟨a, -, ha⟩ := returns hz c0 h1 0
  obtain ⟨b, hab, hb⟩ := returns hz c0 h1 a
  have per : ∀ t, z (t + 2 * (b - a)) = z t := fun t => by
    have e1 := reflect hz hb (t + b - 2 * a)
    have e2 := reflect hz ha (a - t)
    rw [show b + (t + b - 2 * a) = t + 2 * (b - a) by ring, show b - (t + b - 2 * a) = a + (a - t) by ring, e2,
      show a - (a - t) = t by ring] at e1
    rw [e1]; simp
  have T0 : 0 < 2 * (b - a) := by linarith
  -- extremes of `R`
  have ex : ∀ s : ℝ, ∃ t, ∀ r, s * (z r).1 ≤ s * (z t).1 := fun s => by
    have cs : ContinuousOn (fun r => s * (z r).1) (Icc 0 (2 * (b - a))) := (continuous_const.mul cR).continuousOn
    obtain ⟨t, -, ht⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr T0.le) cs
    refine ⟨t, fun r => ?_⟩
    have hp : Function.Periodic z (2 * (b - a)) := per
    obtain ⟨r', hr', e⟩ := hp.exists_mem_Ico₀ T0 r
    rw [e]; exact ht (Ico_subset_Icc_self hr')
  have crit : ∀ {s t : ℝ}, s ≠ 0 → (∀ r, s * (z r).1 ≤ s * (z t).1) → (z t).2 = 0 := fun {s t} hs hm => by
    have : IsLocalMax (fun r => s * (z r).1) t := .of_forall hm
    have := this.hasDerivAt_eq_zero ((dR t).const_mul s)
    simpa [hs] using this
  obtain ⟨tM, hM⟩ := ex 1
  obtain ⟨tm, hm⟩ := ex (-1)
  have qM := crit one_ne_zero hM
  have qm := crit (by norm_num : (-1 : ℝ) ≠ 0) hm
  simp only [one_mul, neg_mul, neg_le_neg_iff] at hM hm
  have jM : (z tM).1 * exp (-(z tM).1) = J (z 0) := by rw [← conserved hz tM, J, qM]; ring
  have jm : (z tm).1 * exp (-(z tm).1) = J (z 0) := by rw [← conserved hz tm, J, qm]; ring
  have p0 : 0 < (z tm).1 := by
    have := (J_bound c0 (conserved hz tm).ge).1; linarith [sq_nonneg (z tm).2]
  have lt : (z tm).1 < (z tM).1 := by
    refine lt_of_le_of_ne (hM tm) fun e => ?_
    have cst : ∀ r, (z r).1 = (z tm).1 := fun r => le_antisymm ((hM r).trans e.ge) (hm r)
    have q0 : ∀ r, (z r).2 = 0 := fun r => by
      have d := (dR r).congr_of_eventuallyEq (.of_forall fun r => (cst r).symm) (f₁ := fun _ => (z tm).1)
      have := d.unique (hasDerivAt_const r _)
      linarith
    have d2 := snd_deriv (hz 0)
    have d3 := (d2.congr_of_eventuallyEq (.of_forall fun r => (q0 r).symm) (f₁ := fun _ => (0 : ℝ))).unique
      (hasDerivAt_const 0 _)
    simp only [V, q0 0] at d3
    exact h1 (Prod.ext (by simpa using (by linarith : (z 0).1 = 1)) (q0 0))
  obtain ⟨s1, s2⟩ := sides p0 lt (jm.trans jM.symm)
  refine ⟨⟨_, T0, per⟩, ⟨_, _, p0, s1, s2, ⟨tm, Prod.ext rfl qm⟩, ⟨tM, Prod.ext rfl qM⟩⟩, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t, rfl⟩; exact conserved hz t
  · intro w hw
    have hw : J w = J (z 0) := hw
    have w1 := (J_bound c0 hw.ge).1
    have w0 : 0 < w.1 := by linarith [sq_nonneg w.2]
    have wJ : J (z 0) ≤ w.1 * exp (-w.1) :=
      hw ▸ mul_le_mul_of_nonneg_right (by linarith [sq_nonneg w.2]) (exp_pos _).le
    have cW : Continuous fun x : ℝ => x * exp (-x) := by fun_prop
    -- `w.1` lies between the extremes
    have lo : (z tm).1 ≤ w.1 := by
      by_contra hn
      have hn := not_le.mp hn
      -- a point of the interval `[w.1, R_min]` where the function equals its value at the maximum would contradict `sides`
      have := one_lt_exp_iff.mpr (sub_pos.mpr hn)
      have k : w.1 * exp (-w.1) < (z tm).1 * exp (-(z tm).1) := by
        have l := log_lt_sub_one_of_pos (div_pos w0 p0) (by rw [Ne, div_eq_one_iff_eq p0.ne']; exact hn.ne)
        have l2 : w.1 / (z tm).1 - 1 ≤ w.1 - (z tm).1 := by
          rw [div_sub_one p0.ne', div_le_iff₀ p0]; nlinarith
        rw [log_div w0.ne' p0.ne'] at l
        rw [← exp_log w0, ← exp_log p0, ← exp_add, ← exp_add, exp_lt_exp, exp_log w0, exp_log p0]; linarith
      linarith
    have hi : w.1 ≤ (z tM).1 := by
      by_contra hn
      have hn := not_le.mp hn
      have q0 : 0 < (z tM).1 := p0.trans lt
      have k : w.1 * exp (-w.1) < (z tM).1 * exp (-(z tM).1) := by
        have l := log_lt_sub_one_of_pos (div_pos w0 q0) (by rw [Ne, div_eq_one_iff_eq q0.ne']; exact hn.ne')
        have l2 : w.1 / (z tM).1 - 1 ≤ w.1 - (z tM).1 := by
          rw [div_sub_one q0.ne', div_le_iff₀ q0]; nlinarith
        rw [log_div w0.ne' q0.ne'] at l
        rw [← exp_log w0, ← exp_log q0, ← exp_add, ← exp_add, exp_lt_exp, exp_log w0, exp_log q0]; linarith
      linarith
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge cR ⟨tm, lo⟩ ⟨tM, hi⟩
    have sq : (z t).2 ^ 2 = w.2 ^ 2 := by
      have := (conserved hz t).trans hw.symm
      rw [J, J] at this
      simp only at ht
      rw [ht] at this
      have := mul_right_cancel₀ (exp_pos _).ne' this
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e | e
    · exact ⟨t, Prod.ext ht e⟩
    · refine ⟨a + (a - t), ?_⟩
      rw [reflect hz ha, show a - (a - t) = t by ring]
      exact Prod.ext ht (by simp [e])

end free

/-! ### Positive friction: attraction -/

section damped

/-- **Orbits exist for all `t ≥ 0`.** -/
theorem exists_orbit (hγ : 0 ≤ γ) {z₀ : ℝ × ℝ} (h : z₀.2 ^ 2 < z₀.1) :
    ∃ z : ℝ → ℝ × ℝ, z 0 = z₀ ∧ ∀ t, 0 ≤ t → HasDerivAt z (V γ (z t)) t := by
  have c0 : 0 < J z₀ := mul_pos (by linarith) (exp_pos _)
  set B := 2 * log (2 / J z₀)
  have cV : ContDiff ℝ 1 (V γ) := by unfold V; fun_prop
  have B0 : 0 < B := by
    obtain ⟨b1, b2⟩ := J_bound c0 le_rfl
    linarith [sq_nonneg z₀.2]
  obtain ⟨χ, h1, h01, -, K, L, hK, hL⟩ := FlowDiff.cutoff cV (r := B + 1) (by linarith)
  obtain ⟨y, y0, hy⟩ := FlowDiff.glue (F := fun z => χ z • V γ z) (fun _ => ⟨K, hK.lipschitzOnWith⟩) (z₀ := z₀) fun T hT => by
    obtain ⟨y, y0, hy⟩ := FlowDiff.exists_bounded hK hL z₀ (t₀ := -T) (t₁ := T) (by linarith) hT.le
    exact ⟨y, y0, fun t ht => (hy t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  refine ⟨y, y0, fun t ht => ?_⟩
  obtain ⟨-, b1, b2⟩ := trap hγ (k := fun t => χ (y t)) (fun t => (h01 _).1) (fun t _ => hy t) (by rwa [y0]) ht
  rw [y0] at b2
  have a0 : 0 ≤ (y t).1 := by linarith [sq_nonneg (y t).2]
  have hn : ‖y t‖ ≤ B + 1 := by
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg a0]
    exact ⟨by linarith, abs_le_of_sq_le_sq (by nlinarith) (by linarith)⟩
  have := hy t
  rwa [h1 _ hn, one_smul] at this

/-- Lower bounds for `𝓥`. -/
theorem VV_lower {ε R Q : ℝ} (hε : 0 ≤ ε) (hm : 0 < R - Q ^ 2) :
    -log (R - Q ^ 2) - ε ^ 2 / 4 ≤ LyapunovStep.VV ε R Q ∧ R - log R - ε * √R ≤ LyapunovStep.VV ε R Q := by
  have R0 : 0 < R := by linarith [sq_nonneg Q]
  have q : |Q| ≤ √R := abs_le_sqrt (by linarith)
  have g : |(R - 1) / (R + 1)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < R + 1), div_le_one (by linarith), abs_le]
    constructor <;> linarith
  have ph : |LyapunovStep.Ph R Q| ≤ √R := by
    rw [LyapunovStep.Ph, abs_mul]
    calc |Q| * |(R - 1) / (R + 1)| ≤ √R * 1 := by gcongr
      _ = √R := mul_one _
  have p1 : -(ε * √R) ≤ ε * LyapunovStep.Ph R Q := by
    have := (abs_le.mp ph).1
    nlinarith
  have l : log (R - Q ^ 2) ≤ log R := log_le_log hm (by linarith [sq_nonneg Q])
  have s : √R ^ 2 = R := sq_sqrt R0.le
  rw [LyapunovStep.VV, LyapunovStep.HH]
  constructor
  · nlinarith [sq_nonneg (√R - ε / 2)]
  · linarith

/-- **`𝓥 → ∞` as `m → 0` or `R → ∞`** (`pf:concentration`): a bound on `𝓥` keeps `m` away from zero and `R` bounded. -/
theorem coercive {ε : ℝ} (hε : 0 ≤ ε) (M : ℝ) : ∃ δ B : ℝ, 0 < δ ∧ ∀ R Q : ℝ, 0 < R - Q ^ 2 → LyapunovStep.VV ε R Q ≤ M →
    δ ≤ R - Q ^ 2 ∧ R ≤ B := by
  refine ⟨exp (-(M + ε ^ 2 / 4)), 4 * (M + ε ^ 2) + 4 * log 4, exp_pos _, fun R Q hm hV => ?_⟩
  obtain ⟨a, b⟩ := VV_lower hε hm
  have R0 : 0 < R := by linarith [sq_nonneg Q]
  refine ⟨(le_log_iff_exp_le hm).mp (by linarith), ?_⟩
  have s : √R ^ 2 = R := sq_sqrt R0.le
  have l : log R ≤ R / 4 - 1 + log 4 := by
    have := log_le_sub_one_of_pos (by positivity : 0 < R / 4)
    rw [log_div R0.ne' (by norm_num)] at this
    linarith
  have : ε * √R ≤ ε ^ 2 + R / 4 := by nlinarith [sq_nonneg (√R / 2 - ε)]
  linarith

/-- Squared distance to the circular orbit. -/
def dd (w : ℝ × ℝ) : ℝ := (w.1 - 1) ^ 2 + w.2 ^ 2

/-- Its derivative along the flow. -/
def dd' (γ : ℝ) (w : ℝ × ℝ) : ℝ := 2 * (w.1 - 1) * w.2 + 2 * w.2 * w.2 ^ 2 - 2 * γ * w.2 ^ 2

theorem dd_nonneg (w : ℝ × ℝ) : 0 ≤ dd w := by unfold dd; positivity

theorem dd_deriv {t : ℝ} (h : HasDerivAt z (V γ (z t)) t) : HasDerivAt (fun t => dd (z t)) (dd' γ (z t)) t := by
  refine ((((fst_deriv h).sub_const 1).fun_pow 2).fun_add ((snd_deriv h).fun_pow 2)).congr_deriv ?_
  simp only [V, dd']; push_cast; ring

theorem dd'_le (hγ : 0 ≤ γ) {w : ℝ × ℝ} {B : ℝ} (hB : 0 ≤ B) (q : |w.2| ≤ 1 + B) :
    |dd' γ w| ≤ (1 + 2 * (1 + B) + 2 * γ) * dd w := by
  have g : w.2 ^ 2 ≤ dd w := by unfold dd; linarith [sq_nonneg (w.1 - 1)]
  have b1 : |2 * (w.1 - 1) * w.2| ≤ dd w := by
    rw [abs_le]; unfold dd
    constructor <;> nlinarith [sq_nonneg (w.1 - 1 + w.2), sq_nonneg (w.1 - 1 - w.2)]
  have b2 : |2 * w.2 * w.2 ^ 2| ≤ 2 * (1 + B) * dd w := by
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg w.2)]
    gcongr
  have b3 : |2 * γ * w.2 ^ 2| ≤ 2 * γ * dd w := by
    rw [abs_of_nonneg (by positivity)]
    gcongr
  have := (abs_sub (2 * (w.1 - 1) * w.2 + 2 * w.2 * w.2 ^ 2) (2 * γ * w.2 ^ 2)).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) b3)
  unfold dd'
  linarith

/-- The Lyapunov function has an integrable derivative, which dominates the squared distance. -/
theorem lyap (hγ : 0 < γ) (hz : ∀ t, 0 ≤ t → HasDerivAt z (V γ (z t)) t) {B : ℝ} (B0 : 0 < B)
    (tr : ∀ t, 0 ≤ t → 0 < (z t).1 - (z t).2 ^ 2 ∧ (z t).1 ≤ B) :
    ∃ (v : ℝ → ℝ) (C : ℝ), IntegrableOn v (Ioi 0) ∧ ∀ t, 0 ≤ t → dd (z t) ≤ C * -v t := by
  obtain ⟨ε, ε0, e1, e2⟩ : ∃ ε, 0 < ε ∧ ε ≤ 2 * γ / 8 ∧ ε * (4 * γ ^ 2) ≤ 2 * γ := by
    refine ⟨min (γ / 4) (1 / (2 * γ)), by positivity, (min_le_left _ _).trans (by linarith), ?_⟩
    calc min (γ / 4) (1 / (2 * γ)) * (4 * γ ^ 2) ≤ 1 / (2 * γ) * (4 * γ ^ 2) := by gcongr; exact min_le_right _ _
      _ = 2 * γ := by field_simp; ring
  have dis : ∀ t, 0 ≤ t → ∃ v, HasDerivAt (fun s => LyapunovStep.VV ε (z s).1 (z s).2) v t ∧
      v ≤ -(ε / 12 * min 1 (dd (z t))) := fun t ht =>
    LyapunovFlow.dissipation hγ ε0 e1 e2 (fst_deriv (hz t ht)) (snd_deriv (hz t ht)) (tr t ht).1
  choose! v hv hv2 using dis
  have v0 : ∀ t, 0 ≤ t → v t ≤ 0 := fun t ht => (hv2 t ht).trans (by
    have := mul_nonneg (by positivity : 0 ≤ ε / 12) (le_min zero_le_one (dd_nonneg (z t)))
    linarith)
  have anti : AntitoneOn (fun s => LyapunovStep.VV ε (z s).1 (z s).2) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun t ht => (hv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hv t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hv t (interior_subset ht)).deriv]; exact v0 t (interior_subset ht)
  have low : ∀ t, 0 ≤ t → -log B - ε ^ 2 / 4 ≤ LyapunovStep.VV ε (z t).1 (z t).2 := fun t ht => by
    obtain ⟨a, b⟩ := tr t ht
    have l : log ((z t).1 - (z t).2 ^ 2) ≤ log B := log_le_log a (by linarith [sq_nonneg (z t).2])
    linarith [(VV_lower ε0.le a).1]
  obtain ⟨l, hl⟩ : ∃ l, Tendsto (fun s => LyapunovStep.VV ε (z s).1 (z s).2) atTop (𝓝 l) := by
    have m2 : Antitone fun t => LyapunovStep.VV ε (z (max t 0)).1 (z (max t 0)).2 := fun t t' htt =>
      anti (mem_Ici.mpr (le_max_right t 0)) (mem_Ici.mpr (le_max_right t' 0)) (max_le_max_right 0 htt)
    have bdd : BddBelow (range fun t => LyapunovStep.VV ε (z (max t 0)).1 (z (max t 0)).2) :=
      ⟨-log B - ε ^ 2 / 4, by rintro _ ⟨t, rfl⟩; exact low _ (le_max_right t 0)⟩
    refine ⟨_, (tendsto_atTop_ciInf m2 bdd).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [max_eq_left ht]
  refine ⟨v, (1 + ((B + 1) ^ 2 + B)) * (12 / ε),
    integrableOn_Ioi_deriv_of_nonpos' (fun t ht => hv t ht) (fun t ht => v0 t (le_of_lt ht)) hl, fun t ht => ?_⟩
  obtain ⟨a, b⟩ := tr t ht
  have R0 : 0 < (z t).1 := by linarith [sq_nonneg (z t).2]
  have gb : dd (z t) ≤ (B + 1) ^ 2 + B := by
    have : ((z t).1 - 1) ^ 2 ≤ (B + 1) ^ 2 := by
      rw [← sq_abs ((z t).1 - 1)]
      gcongr
      rw [abs_le]; constructor <;> linarith
    unfold dd; linarith
  have c : dd (z t) ≤ (1 + ((B + 1) ^ 2 + B)) * min 1 (dd (z t)) := by
    rcases le_total 1 (dd (z t)) with g | g
    · rw [min_eq_left g]; linarith
    · rw [min_eq_right g]
      exact le_mul_of_one_le_left (dd_nonneg _) (by nlinarith)
  have d : min 1 (dd (z t)) ≤ 12 / ε * -v t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ε0]
    linarith [hv2 t ht]
  calc dd (z t) ≤ (1 + ((B + 1) ^ 2 + B)) * min 1 (dd (z t)) := c
    _ ≤ (1 + ((B + 1) ^ 2 + B)) * (12 / ε * -v t) := by gcongr
    _ = _ := by ring

/-- **Every orbit tends to the circular orbit** (`e:bulk-flow` for `γ > 0`). -/
theorem attraction (hγ : 0 < γ) (hz : ∀ t, 0 ≤ t → HasDerivAt z (V γ (z t)) t) (h : (z 0).2 ^ 2 < (z 0).1) :
    Tendsto z atTop (𝓝 (1, 0)) := by
  have c0 : 0 < J (z 0) := mul_pos (by linarith) (exp_pos _)
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * log (2 / J (z 0)) := ⟨_, rfl⟩
  have tr : ∀ t, 0 ≤ t → 0 < (z t).1 - (z t).2 ^ 2 ∧ (z t).1 ≤ B := fun t ht => hB ▸
    (trap hγ.le (k := fun _ => 1) (fun _ => zero_le_one) (fun t ht => by rw [one_smul]; exact hz t ht) c0 ht).2
  have B0 : 0 < B := by obtain ⟨a, b⟩ := tr 0 le_rfl; linarith [sq_nonneg (z 0).2]
  obtain ⟨v, C, iv, hv⟩ := lyap hγ hz B0 tr
  have cz : ContinuousOn z (Ioi 0) := fun t ht => (hz t (le_of_lt ht)).continuousAt.continuousWithinAt
  have qb : ∀ t, 0 ≤ t → |(z t).2| ≤ 1 + B := fun t ht => by
    obtain ⟨a, b⟩ := tr t ht
    exact abs_le_of_sq_le_sq (by nlinarith) (by linarith)
  have c1 : Continuous dd := by unfold dd; fun_prop
  have c2 : Continuous (dd' γ) := by unfold dd'; fun_prop
  have iG : IntegrableOn (fun t => dd (z t)) (Ioi 0) := by
    refine (iv.neg.const_mul C).mono' ((c1.comp_continuousOn cz).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_of_nonneg (dd_nonneg _)]; exact hv t (le_of_lt ht)
  have iG' : IntegrableOn (fun t => dd' γ (z t)) (Ioi 0) := by
    refine (iG.const_mul (1 + 2 * (1 + B) + 2 * γ)).mono'
      ((c2.comp_continuousOn cz).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact dd'_le hγ.le B0.le (qb t (le_of_lt ht))
  have lim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun t (ht : 0 < t) => dd_deriv (hz t ht.le)) iG' iG
  have ls : Tendsto (fun t => √(dd (z t))) atTop (𝓝 0) := by
    have := (continuous_sqrt.tendsto 0).comp lim
    rwa [sqrt_zero] at this
  refine (Prod.tendsto_iff _ _).mpr ⟨?_, ?_⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) ls)
    rw [norm_eq_abs]; exact abs_le_sqrt (by unfold dd; linarith [sq_nonneg (z t).2])
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) ls)
    rw [norm_eq_abs]; exact abs_le_sqrt (by simp only [sub_zero]; unfold dd; linarith [sq_nonneg ((z t).1 - 1)])

end damped

end RTS.TextNoiseBulk
