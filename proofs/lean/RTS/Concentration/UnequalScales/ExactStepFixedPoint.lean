import RTS.Concentration.UnequalScales.SamplerStep
import RTS.Concentration.UnequalScales.PassLimit

/-!
# Variances that a step with the exact score does not change (paper on constant-speed samplers, online appendix, `sec:f-full`)

The target is normal, and the coordinates belong to finitely many groups with the curvatures `l g` and the fractions `p g`. In the limit of many
dimensions a step changes the averages `|x|²/D`, `⟨x, v⟩/D`, `|v|²/D` over the groups by a fixed map (`stepFun`). For exact scores this map has an
explicit fixed point (`rest`): `⟨x, v⟩/D` is zero, `|v|²/D` is `p g`, and `|x|²/D` is `p g (T/l g - h²/4)`. Here `T = (δ/2) coth(δ/2)`, and `δ > 0`
solves `2 δ tanh(δ/2) = G h²` with `G = Σ p l`.

* `exists_delta`: the number `δ` exists.
* `coth_bounds`, `expansion`: `T = 1 + G h²/12` up to at most `(G h²)²/100`.
* `stepFun_rest`: the fixed point.
* `mo_step`: the averages after a step are `stepFun` of the averages before the step.
-/

open Filter Topology Set Real
open scoped RealInnerProductSpace
open RTS.DstarSmooth (S At Bt Zt S_one S_two)
open RTS.LyapunovStep (a1 a2)

namespace RTS.FullRefreshScales

open UnequalScales

/-! ### The number `(δ/2) coth (δ/2)` -/

/-- The number `T = (δ/2) coth (δ/2)`. -/
noncomputable def cothHalf (δ : ℝ) : ℝ := δ / 2 * cosh (δ / 2) / sinh (δ / 2)

theorem nonneg_of_deriv {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (f0 : f 0 = 0) (h : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have m : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => (hf y).continuousAt.continuousWithinAt)
    (fun y _ => (hf y).differentiableAt.differentiableWithinAt) fun y hy => by rw [(hf y).deriv]; exact h y (interior_subset hy)
  have := m (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  rwa [f0] at this

theorem sinh_le {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x * cosh x := by
  have := nonneg_of_deriv (f := fun x => x * cosh x - sinh x) (f' := fun x => x * sinh x)
    (fun x => (((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)).congr_deriv (by simp)) (by simp)
    (fun x hx => mul_nonneg hx (sinh_nonneg_iff.mpr hx)) hx
  linarith

theorem cosh_le {x : ℝ} (hx : 0 ≤ x) : x * cosh x ≤ (1 + x ^ 2 / 3) * sinh x := by
  have p : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 1 + x ^ 2 / 3) (2 * x / 3) x := fun x =>
    (((hasDerivAt_pow 2 x).div_const 3).const_add 1).congr_deriv (by norm_num)
  have := nonneg_of_deriv (f := fun x => (1 + x ^ 2 / 3) * sinh x - x * cosh x) (f' := fun x => x / 3 * (x * cosh x - sinh x))
    (fun x => (((p x).mul (hasDerivAt_sinh x)).sub ((hasDerivAt_id x).mul (hasDerivAt_cosh x))).congr_deriv (by simp only [id]; ring)) (by simp)
    (fun x hx => mul_nonneg (by positivity) (sub_nonneg.mpr (sinh_le hx))) hx
  linarith

theorem le_cosh {x : ℝ} (hx : 0 ≤ x) : (1 + x ^ 2 / 3 - x ^ 4 / 45) * sinh x ≤ x * cosh x := by
  have p : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 1 + 4 * x ^ 2 / 15) (8 * x / 15) x := fun x =>
    ((((hasDerivAt_pow 2 x).const_mul 4).div_const 15).const_add 1).congr_deriv (by norm_num; ring)
  have q : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x - x ^ 3 / 15) (1 - x ^ 2 / 5) x := fun x =>
    ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 15)).congr_deriv (by norm_num; ring)
  have m : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 + 4 * x ^ 2 / 15) * sinh x - (x - x ^ 3 / 15) * cosh x := fun x hx =>
    nonneg_of_deriv (f := fun x => (1 + 4 * x ^ 2 / 15) * sinh x - (x - x ^ 3 / 15) * cosh x)
      (f' := fun x => 7 * x / 15 * (x * cosh x - sinh x) + x ^ 3 / 15 * sinh x)
      (fun x => (((p x).mul (hasDerivAt_sinh x)).sub ((q x).mul (hasDerivAt_cosh x))).congr_deriv (by ring)) (by simp)
      (fun x hx => add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (sinh_le hx))) (mul_nonneg (by positivity) (sinh_nonneg_iff.mpr hx))) hx
  have r : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 1 + x ^ 2 / 3 - x ^ 4 / 45) (2 * x / 3 - 4 * x ^ 3 / 45) x := fun x =>
    ((((hasDerivAt_pow 2 x).div_const 3).const_add 1).sub ((hasDerivAt_pow 4 x).div_const 45)).congr_deriv (by norm_num)
  have := nonneg_of_deriv (f := fun x => x * cosh x - (1 + x ^ 2 / 3 - x ^ 4 / 45) * sinh x)
    (f' := fun x => x / 3 * ((1 + 4 * x ^ 2 / 15) * sinh x - (x - x ^ 3 / 15) * cosh x))
    (fun x => (((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub ((r x).mul (hasDerivAt_sinh x))).congr_deriv (by simp only [id]; ring)) (by simp)
    (fun x hx => mul_nonneg (by positivity) (m x hx)) hx
  linarith

theorem coth_bounds {δ : ℝ} (hδ : 0 < δ) :
    1 ≤ cothHalf δ ∧ 1 + δ ^ 2 / 12 - δ ^ 4 / 720 ≤ cothHalf δ ∧ cothHalf δ ≤ 1 + δ ^ 2 / 12 := by
  have h2 : 0 < δ / 2 := by positivity
  have s : 0 < sinh (δ / 2) := sinh_pos_iff.mpr h2
  unfold cothHalf
  refine ⟨(le_div_iff₀ s).mpr ?_, (le_div_iff₀ s).mpr ?_, (div_le_iff₀ s).mpr ?_⟩
  · rw [one_mul]; exact sinh_le h2.le
  · calc _ = (1 + (δ / 2) ^ 2 / 3 - (δ / 2) ^ 4 / 45) * sinh (δ / 2) := by ring
      _ ≤ _ := le_cosh h2.le
  · calc _ ≤ (1 + (δ / 2) ^ 2 / 3) * sinh (δ / 2) := cosh_le h2.le
      _ = _ := by ring

/-- The equation `2 δ tanh(δ/2) = a` has a positive solution for every `a > 0`. -/
theorem exists_delta {a : ℝ} (ha : 0 < a) : ∃ δ : ℝ, 0 < δ ∧ 2 * δ * sinh (δ / 2) = a * cosh (δ / 2) := by
  have c : ContinuousOn (fun δ : ℝ => 2 * δ * sinh (δ / 2) - a * cosh (δ / 2)) (Icc 0 (a + 2)) := by fun_prop
  have f0 : 2 * (0 : ℝ) * sinh (0 / 2) - a * cosh (0 / 2) ≤ 0 := by simp [ha.le]
  have f1 : 0 ≤ 2 * (a + 2) * sinh ((a + 2) / 2) - a * cosh ((a + 2) / 2) := by
    have y1 : 1 ≤ (a + 2) / 2 := by linarith
    have s : (a + 2) / 2 ≤ sinh ((a + 2) / 2) := self_le_sinh_iff.mpr (by linarith)
    have e : cosh ((a + 2) / 2) = sinh ((a + 2) / 2) + exp (-((a + 2) / 2)) := by rw [← cosh_sub_sinh]; ring
    have e1 : exp (-((a + 2) / 2)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left e1 ha.le, mul_nonneg ha.le (sub_nonneg.mpr (y1.trans s))]
  obtain ⟨δ, hδ, h⟩ := intermediate_value_Icc (by linarith) c ⟨f0, f1⟩
  have h : 2 * δ * sinh (δ / 2) - a * cosh (δ / 2) = 0 := h
  refine ⟨δ, lt_of_le_of_ne hδ.1 fun h0 => ?_, sub_eq_zero.mp h⟩
  rw [← h0] at h
  simp at h
  exact ha.ne' h

section number

variable {a δ : ℝ} (hδ : 0 < δ) (e : 2 * δ * sinh (δ / 2) = a * cosh (δ / 2))
include hδ e

theorem sq_delta : δ ^ 2 = a * cothHalf δ := by
  have s : sinh (δ / 2) ≠ 0 := (sinh_pos_iff.mpr (by positivity)).ne'
  rw [cothHalf, mul_div_assoc', eq_div_iff s]
  linear_combination δ / 2 * e

/-- **The size of the number**: `T = 1 + a/12` up to at most `a²/100`. -/
theorem expansion (a0 : 0 < a) (a1 : a ≤ 1) : |cothHalf δ - (1 + a / 12)| ≤ a ^ 2 / 100 := by
  obtain ⟨T1, low, up⟩ := coth_bounds hδ
  have q := sq_delta hδ e
  rw [show δ ^ 4 = (δ ^ 2) ^ 2 by ring, q] at low
  rw [q] at up
  obtain ⟨T, hT⟩ : ∃ T, T = cothHalf δ := ⟨_, rfl⟩
  rw [← hT] at T1 low up ⊢
  have T2 : T ≤ 12 / 11 := by nlinarith
  have b : 0 ≤ a * (T - 1) := mul_nonneg a0.le (by linarith)
  have b' : a * (T - 1) ≤ a * (a * T / 12) := mul_le_mul_of_nonneg_left (by linarith) a0.le
  have b2 : a ^ 2 * T ≤ a ^ 2 * (12 / 11) := mul_le_mul_of_nonneg_left T2 (sq_nonneg a)
  have b3 : (a * T) ^ 2 ≤ a ^ 2 * (12 / 11) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) T2 2) (sq_nonneg a)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg a]

/-- The normalizer and the coefficients of the turn at the fixed point. -/
theorem turn_rest : Zt (-(a / 2)) (δ ^ 2) = 1 ∧ At (-(a / 2)) (δ ^ 2) = 1 ∧ Bt (-(a / 2)) (δ ^ 2) * cothHalf δ = 1 := by
  have d2 : 0 < δ ^ 2 := by positivity
  have s : 0 < sinh (δ / 2) := sinh_pos_iff.mpr (by positivity)
  have c : 0 < cosh (δ / 2) := cosh_pos _
  have s2 : sinh δ = 2 * sinh (δ / 2) * cosh (δ / 2) := by rw [← sinh_two_mul]; congr 1; ring
  have c2 : cosh δ = 1 + 2 * sinh (δ / 2) ^ 2 := by
    have := cosh_two_mul (δ / 2)
    rw [mul_div_cancel₀ δ (two_ne_zero' ℝ), cosh_sq] at this
    rw [this]; ring
  have w : a / 2 = δ * sinh (δ / 2) / cosh (δ / 2) := by rw [eq_div_iff c.ne']; linear_combination -(1 / 2) * e
  have S1 : S 1 (δ ^ 2) = 2 * sinh (δ / 2) * cosh (δ / 2) / δ := by rw [S_one d2, a1, sqrt_sq hδ.le, s2]
  have S2 : S 2 (δ ^ 2) = 2 * sinh (δ / 2) ^ 2 / δ ^ 2 := by rw [S_two d2, a2, sqrt_sq hδ.le, c2]; ring
  have Z1 : Zt (-(a / 2)) (δ ^ 2) = 1 := by rw [Zt, S1, S2, w]; field_simp; ring
  refine ⟨Z1, by rw [At, Z1, inv_one], ?_⟩
  rw [Bt, Z1, S1, S2, w, cothHalf]
  have h := cosh_sq (δ / 2)
  field_simp
  linear_combination h

end number

/-! ### The step in the limit of many dimensions -/

variable {ι : Type*} [Fintype ι] (m : Groups ι)

/-- The averages at the fixed point. -/
noncomputable def rest (h T : ℝ) : Moments ι := (fun g => m.p g * (T / m.l g - h ^ 2 / 4), fun _ => 0, m.p)

/-- The averages after a step with the exact score, as a function of `D/(D - 1)` and of the averages before the step. -/
noncomputable def stepFun (h : ℝ) (q : ℝ × Moments ι) : Moments ι :=
  (fun g => (nextN m h (q.1, q.2, 0)).1 g, fun g => yvN m h (q.1, q.2, 0) g + h / 2 * vvN m h (q.1, q.2, 0) g, fun g => vvN m h (q.1, q.2, 0) g)

variable {m}

theorem sig_zero (hn : m.γn = 0) (h : ℝ) : sig m h = 0 := by simp [sig, hn]

section fixed

variable {h δ : ℝ} (hn : m.γn = 0) (hδ : 0 < δ) (e : 2 * δ * sinh (δ / 2) = h ^ 2 * (∑ g, m.p g * m.l g) * cosh (δ / 2))
include hn hδ e

theorem args_rest : wN m h (1, rest m h (cothHalf δ), 0) = -(h ^ 2 * (∑ g, m.p g * m.l g) / 2) ∧
    xN m h (1, rest m h (cothHalf δ), 0) = δ ^ 2 := by
  have s0 := sig_zero hn h
  constructor
  · simp only [wN, vs, midB, rest, s0, zero_mul, add_zero, zero_add, one_mul]
    have k : ∑ g, -(m.l g * (h / 2 * m.p g)) = -(h / 2 * ∑ g, m.p g * m.l g) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun g _ => by ring
    rw [k]; ring
  · rw [sq_delta hδ e]
    simp only [xN, ss, midA, rest, s0, zero_mul, mul_zero, sub_zero, add_zero, one_mul, zero_pow two_ne_zero]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    have := (m.l_pos g).ne'
    field_simp
    ring

/-- **The fixed point of a step with the exact score.** -/
theorem stepFun_rest : Zt (wN m h (1, rest m h (cothHalf δ), 0)) (xN m h (1, rest m h (cothHalf δ), 0)) = 1 ∧
    stepFun m h (1, rest m h (cothHalf δ)) = rest m h (cothHalf δ) := by
  obtain ⟨ew, ex⟩ := args_rest hn hδ e
  obtain ⟨tz, ta, tb⟩ := turn_rest hδ e
  have s0 := sig_zero hn h
  obtain ⟨T, hT⟩ : ∃ T, T = cothHalf δ := ⟨_, rfl⟩
  have T0 : T ≠ 0 := by rw [hT]; linarith [(coth_bounds hδ).1]
  obtain ⟨B, hB⟩ : ∃ B, B = Bt (-(h ^ 2 * (∑ g, m.p g * m.l g) / 2)) (δ ^ 2) := ⟨_, rfl⟩
  rw [← hT] at ew ex ⊢
  rw [← hB, ← hT] at tb
  have yv : ∀ g, yvN m h (1, rest m h T, 0) g = -(h / 2 * m.p g) := fun g => by
    rw [yvN, ew, ex, ta, ← hB]
    simp only [ys, midA, midB, rest, s0, zero_mul, mul_zero, add_zero, zero_add, one_mul]
    have := (m.l_pos g).ne'
    field_simp
    linear_combination (-8 * h * m.p g) * tb
  have vv : ∀ g, vvN m h (1, rest m h T, 0) g = m.p g := fun g => by
    rw [vvN, ew, ex, ta, ← hB]
    simp only [vs, ss, midA, midB, rest, s0, zero_mul, mul_zero, sub_zero, add_zero, zero_add, one_mul, mul_one, one_pow, zero_pow two_ne_zero]
    have := (m.l_pos g).ne'
    field_simp
    linear_combination (4 * m.p g * h ^ 2 * m.l g * B) * tb
  refine ⟨by rw [ew, ex, tz], Prod.ext (funext fun g => ?_) (Prod.ext (funext fun g => ?_) (funext fun g => vv g))⟩
  · change midA (h, rest m h T) g + h * yvN m h (1, rest m h T, 0) g + h ^ 2 / 4 * vvN m h (1, rest m h T, 0) g = _
    rw [yv, vv]; simp only [midA, rest]; ring
  · change yvN m h (1, rest m h T, 0) g + h / 2 * vvN m h (1, rest m h T, 0) g = 0
    rw [yv, vv]; ring

/-- The averages after the step are continuous at the fixed point. -/
theorem stepFun_cont : ContinuousAt (stepFun m h) (1, rest m h (cothHalf δ)) := by
  have Z0 : Zt (wN m h (1, rest m h (cothHalf δ), 0)) (xN m h (1, rest m h (cothHalf δ), 0)) ≠ 0 := by
    rw [(stepFun_rest hn hδ e).1]; exact one_ne_zero
  have c : Continuous fun q : ℝ × Moments ι => ((q.1, q.2, 0) : Arg ι) := by fun_prop
  have y : ∀ g, ContinuousAt (fun q : ℝ × Moments ι => yvN m h (q.1, q.2, 0) g) (1, rest m h (cothHalf δ)) := fun g =>
    ContinuousAt.comp (f := fun q : ℝ × Moments ι => ((q.1, q.2, 0) : Arg ι)) (g := fun q => yvN m h q g) (contAt_yvN Z0) c.continuousAt
  have v : ∀ g, ContinuousAt (fun q : ℝ × Moments ι => vvN m h (q.1, q.2, 0) g) (1, rest m h (cothHalf δ)) := fun g =>
    ContinuousAt.comp (f := fun q : ℝ × Moments ι => ((q.1, q.2, 0) : Arg ι)) (g := fun q => vvN m h q g) (contAt_vvN Z0) c.continuousAt
  have a : ∀ g, ContinuousAt (fun q : ℝ × Moments ι => midA (h, q.2) g) (1, rest m h (cothHalf δ)) := fun g =>
    Continuous.continuousAt (by unfold midA; fun_prop)
  exact (continuousAt_pi.mpr fun g => ((a g).add ((y g).const_mul h)).add ((v g).const_mul (h ^ 2 / 4))).prodMk
    ((continuousAt_pi.mpr fun g => (y g).add ((v g).const_mul (h / 2))).prodMk (continuousAt_pi.mpr fun g => v g))

end fixed

/-! ### The averages after a step of the sampler -/

variable [DecidableEq ι] {d : ℕ}

omit [Fintype ι] in
theorem av_zero_right (grp : Fin d → ι) (u : EuclideanSpace ℝ (Fin d)) : av grp u 0 = 0 := by funext g; simp [av]

/-- **The averages after a step with the exact score.** -/
theorem mo_step (hd : 2 ≤ d) {h : ℝ} (h0 : 0 < h) (grp : Fin d → ι) (z : State (EuclideanSpace ℝ (Fin d))) :
    mo grp (step h (score m.l grp) z) = stepFun m h ((d : ℝ) / (d - 1), mo grp z) := by
  have ns : noisy (score m.l grp) (sig m h) 0 = score m.l grp := by funext y; simp [noisy]
  obtain ⟨a, b, c⟩ := av_step m hd h0 grp z 0 ((d : ℝ) / (d - 1), mo grp z, 0) rfl rfl (av_zero_right grp _).symm (av_zero_right grp _).symm
    (av_zero_right grp _).symm
  rw [ns] at a b c
  refine Prod.ext (funext c) (Prod.ext (funext fun g => ?_) (funext b))
  change av grp (step h (score m.l grp) z).1 (step h (score m.l grp) z).2 g = yvN m h _ g + h / 2 * vvN m h _ g
  rw [← a g, ← b g]
  conv_lhs => rw [show (step h (score m.l grp) z).1 = mid h z + (h / 2) • (step h (score m.l grp) z).2 from rfl]
  rw [av_add_left, av_smul_left]

end RTS.FullRefreshScales
