import RTS.Dynamics.LinearLangevin.LangevinFullRefresh

/-!
# The autocorrelation time of a direction with variance `l` (paper: `sec:f-practice`, the cost per effective sample)

The paper writes `λ` for the variance `l`. The coordinate follows `dx = v dt`, `dv = -(x/l + γ v) dt + (2γ)^{1/2} dW`.

* `integral_correlation`: every solution of `c'' + γ c' + c/l = 0` with `c(0) = 1` and `c'(0) = 0` is integrable on `(0, ∞)`, and its integral is
  `γ l`. There is such a solution, and on `[0, ∞)` there is only one (`exists_correlation`, `correlation_eq`).
* `stationary_iff`: the only stationary distribution of `(x, v)` is `N(0, l) × N(0, 1)`.
* `stationary_correlation`: in the stationary solution the correlation of `x(0)` and `x(t)` is this function `c(t)`.
* `cost`: an effective sample takes the time `2 γ l`, which costs `(γ/γ_n) l` passes through the `N` observations. At `γ = γ_n = 1` these are `l`
  passes.

The proof rescales the time. In the variables `x(√l s)/√l` and `v(√l s)` the equation has `l = 1` and the friction `γ √l`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace RTS.WideDirectionTime

open Langevin

/-! ### The equation for the correlation -/

/-- **The equation** `c'' + γ c' + c/l = 0` on `[0, ∞)` with `c(0) = 1` and `c'(0) = 0`. The function `c'` is the derivative of `c`, one-sided at
zero. -/
structure IsCorrelation (γ l : ℝ) (c c' : ℝ → ℝ) : Prop where
  deriv : ∀ t, 0 ≤ t → HasDerivWithinAt c (c' t) (Ici 0) t
  deriv₂ : ∀ t, 0 ≤ t → HasDerivWithinAt c' (-(γ * c' t) - c t / l) (Ici 0) t
  zero : c 0 = 1
  zero' : c' 0 = 0

/-- The solution `C(t/√l)`, where `C` is the solution for `l = 1` and the friction `γ √l`, and its derivative. -/
noncomputable def wide (γ l t : ℝ) : ℝ := C (γ * √l) (t / √l)

noncomputable def wide' (γ l t : ℝ) : ℝ := -S (γ * √l) (t / √l) / √l

variable {γ l : ℝ}

theorem wide_deriv (γ l t : ℝ) : HasDerivAt (wide γ l) (wide' γ l t) t := by
  refine ((hasDerivAt_C (γ * √l) (t / √l)).comp t ((hasDerivAt_id t).div_const (√l))).congr_deriv ?_
  rw [wide']; ring

theorem wide_deriv₂ (hl : 0 < l) (γ t : ℝ) : HasDerivAt (wide' γ l) (-(γ * wide' γ l t) - wide γ l t / l) t := by
  have r := (Real.sqrt_pos.mpr hl).ne'
  have s := Real.sq_sqrt hl.le
  refine ((((hasDerivAt_S (γ * √l) (t / √l)).comp t ((hasDerivAt_id t).div_const (√l))).fun_neg).div_const (√l)).congr_deriv ?_
  have e : ∀ c s : ℝ, -((c - γ * √l * s) * (1 / √l)) / √l = -(γ * (-s / √l)) - c / √l ^ 2 := fun c s => by field_simp; ring
  rw [wide', wide, e, s]

/-- The equation has a solution. -/
theorem exists_correlation (hl : 0 < l) (γ : ℝ) : IsCorrelation γ l (wide γ l) (wide' γ l) :=
  ⟨fun t _ => (wide_deriv γ l t).hasDerivWithinAt, fun t _ => (wide_deriv₂ hl γ t).hasDerivWithinAt, by rw [wide, zero_div, C_zero],
    by rw [wide', zero_div, S_zero, neg_zero, zero_div]⟩

/-- The equation has only one solution on `[0, ∞)`, because `|d'|² + d²/l` decreases for the difference `d` of two solutions. -/
theorem correlation_eq (hγ : 0 ≤ γ) (hl : 0 < l) {c c' : ℝ → ℝ} (h : IsCorrelation γ l c c') {t : ℝ} (ht : 0 ≤ t) : c t = wide γ l t := by
  have w := exists_correlation hl γ
  have d : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => (c' s - wide' γ l s) ^ 2 + (c s - wide γ l s) ^ 2 / l)
      (-(2 * γ * (c' s - wide' γ l s) ^ 2)) (Ici 0) s :=
    fun s hs => by
      refine ((((h.deriv₂ s hs).fun_sub (w.deriv₂ s hs)).fun_pow 2).fun_add
          ((((h.deriv s hs).fun_sub (w.deriv s hs)).fun_pow 2).div_const l)).congr_deriv ?_
      push_cast; ring
  have a := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ)) (fun s hs => (d s hs).continuousWithinAt)
    (fun s hs => (d s (interior_subset hs)).mono interior_subset) (fun s _ => by have := mul_nonneg hγ (sq_nonneg (c' s - wide' γ l s)); linarith)
  have b := a self_mem_Ici ht ht
  simp only [h.zero, h.zero', w.zero, w.zero', sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at b
  have p : (c t - wide γ l t) ^ 2 / l ≤ 0 := by linarith [sq_nonneg (c' t - wide' γ l t)]
  have q : (c t - wide γ l t) ^ 2 ≤ 0 := by rwa [div_le_iff₀ hl, zero_mul] at p
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm q (sq_nonneg _)))

/-- **The integral of the correlation is `γ l`.** For all `γ > 0` and `l > 0`, every solution of `c'' + γ c' + c/l = 0` on `[0, ∞)` with `c(0) = 1`
and `c'(0) = 0` is integrable on `(0, ∞)`, and `∫₀^∞ c dt = γ l`. -/
theorem integral_correlation (hγ : 0 < γ) (hl : 0 < l) {c c' : ℝ → ℝ} (h : IsCorrelation γ l c c') :
    IntegrableOn c (Ioi 0) ∧ ∫ t in Ioi 0, c t = γ * l := by
  have r := Real.sqrt_pos.mpr hl
  have eq : EqOn (wide γ l) c (Ioi 0) := fun t ht => (correlation_eq hγ.le hl h (mem_Ioi.mp ht).le).symm
  obtain ⟨ε, ε0, K, -, H⟩ := flow_decay (mul_pos hγ r)
  have cw : Continuous (wide γ l) := continuous_iff_continuousAt.mpr fun t => (wide_deriv γ l t).continuousAt
  have i : IntegrableOn (wide γ l) (Ioi 0) := by
    refine ((exp_neg_integrableOn_Ioi 0 (div_pos ε0 r)).const_mul K).mono' cw.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine (H (t / √l) (div_nonneg (mem_Ioi.mp ht).le r.le) 0 0).trans (le_of_eq ?_)
    congr 2; ring
  have lim : ∀ j, Tendsto (fun t => flow (γ * √l) (t / √l) 0 j) atTop (𝓝 0) := fun j =>
    (flow_tendsto (mul_pos hγ r) 0 j).comp (tendsto_id.atTop_div_const r)
  -- `-l (c' + γ c)` is an antiderivative of `c`.
  have F : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t => -l * (wide' γ l t + γ * wide γ l t)) (wide γ l t) t := fun t _ =>
    (((wide_deriv₂ hl γ t).fun_add ((wide_deriv γ l t).const_mul γ)).const_mul (-l)).congr_deriv (by field_simp; ring)
  have z : Tendsto (fun t => -l * (wide' γ l t + γ * wide γ l t)) atTop (𝓝 0) := by
    have := ((((lim 1).neg.div_const √l).add ((lim 0).const_mul γ)).const_mul (-l))
    simpa [wide, wide', C, S] using this
  refine ⟨i.congr_fun eq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi eq, integral_Ioi_of_hasDerivAt_of_tendsto' F i z, (exists_correlation hl γ).zero,
    (exists_correlation hl γ).zero']
  ring

/-- **The cost.** In steps of size `h` with batches of `B` observations the noise friction is `γ_n = (N/B) h/2`, and a unit of time costs `B/h`
gradients. An effective sample takes the time `2 ∫₀^∞ c dt = 2 γ l`. It costs `(γ/γ_n) l N` gradients, which is `l N` at `γ = γ_n = 1`. -/
theorem cost {N B h γn : ℝ} (hγ : 0 < γ) (hl : 0 < l) (hB : 0 < B) (hh : 0 < h) (hN : 0 < N) (e : N / B * h / 2 = γn) {c c' : ℝ → ℝ}
    (H : IsCorrelation γ l c c') :
    2 * ∫ t in Ioi 0, c t = 2 * γ * l ∧ B / h * (2 * ∫ t in Ioi 0, c t) = γ / γn * l * N ∧
      (γ = 1 → γn = 1 → B / h * (2 * ∫ t in Ioi 0, c t) = l * N) := by
  have g : B / h * (2 * (γ * l)) = γ / γn * l * N := by rw [← e]; field_simp
  rw [(integral_correlation hγ hl H).2]
  refine ⟨by ring, g, fun h1 h2 => ?_⟩
  rw [g, h1, h2]; ring

/-! ### The Langevin equation of the direction -/

/-- `(x, v)` solves `dx = v dt`, `dv = -(k x + γ v) dt + a db` along one continuous path `b`. For a direction with variance `l` the curvature is
`k = 1/l`. -/
structure Solves (k γ a : ℝ) (b x v : ℝ → ℝ) : Prop where
  cx : Continuous x
  cv : Continuous v
  hx : ∀ t, 0 ≤ t → x t = x 0 + ∫ s in (0 : ℝ)..t, v s
  hv : ∀ t, 0 ≤ t → v t = v 0 - (∫ s in (0 : ℝ)..t, (k * x s + γ * v s)) + a * b t

theorem solves_one {γ a : ℝ} {b x v : ℝ → ℝ} : Solves 1 γ a b x v ↔ Langevin.Solves γ a b x v := by
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1, h2, h3, by simpa only [one_mul] using h4⟩

/-- **The change of the time.** -/
theorem Solves.rescale {k a r : ℝ} (r0 : 0 < r) {b x v : ℝ → ℝ} (h : Solves k γ a b x v) :
    Solves (k * r ^ 2) (γ * r) a (fun s => b (r * s)) (fun s => x (r * s) / r) (fun s => v (r * s)) := by
  have m : Continuous fun s : ℝ => r * s := continuous_const.mul continuous_id
  refine ⟨(h.cx.comp m).div_const r, h.cv.comp m, fun t ht => ?_, fun t ht => ?_⟩
  · have i := intervalIntegral.integral_comp_mul_left (a := 0) (b := t) v r0.ne'
    rw [i, h.hx (r * t) (by positivity), mul_zero, smul_eq_mul]; ring
  · have i := intervalIntegral.integral_comp_mul_left (a := 0) (b := t) (fun s => k * x s + γ * v s) r0.ne'
    have e : ∫ s in (0 : ℝ)..t, (k * r ^ 2 * (x (r * s) / r) + γ * r * v (r * s)) = ∫ s in (r * 0)..(r * t), (k * x s + γ * v s) := by
      rw [smul_eq_mul, eq_inv_mul_iff_mul_eq₀ r0.ne', ← intervalIntegral.integral_const_mul] at i
      rw [← i]
      refine intervalIntegral.integral_congr fun s _ => ?_
      field_simp
    rw [e, h.hv (r * t) (by positivity), mul_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **The Langevin equation of a direction with variance `l`**: `dx = v dt`, `dv = -(x/l + γ v) dt + (2γ)^{1/2} dB`. For almost every path of the
Brownian motion `B`, `Z z ω` solves it from every start `z = (x, v)`. -/
def IsSolution (γ l : ℝ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ z, Solves l⁻¹ γ √(2 * γ) (WienerIntegral.path B ω) (fun t => Z z ω t 0) (fun t => Z z ω t 1) ∧ Z z ω 0 = z

/-- The equation has a solution. -/
theorem exists_isSolution [IsProbabilityMeasure P] (γ : ℝ) (hl : 0 < l) (hB : IsBrownianReal B P) : ∃ Z, IsSolution γ l B P Z := by
  classical
  have r := Real.sqrt_pos.mpr hl
  have k : ∀ (z : Fin 2 → ℝ) (ω : Ω), ∃ y : ℝ → Fin 2 → ℝ, (Continuous (WienerIntegral.path B ω) ∧ WienerIntegral.path B ω 0 = 0) →
      Solves l⁻¹ γ √(2 * γ) (WienerIntegral.path B ω) (fun t => y t 0) (fun t => y t 1) ∧ y 0 = z := fun z ω => by
    by_cases hω : Continuous (WienerIntegral.path B ω) ∧ WienerIntegral.path B ω 0 = 0
    · obtain ⟨x, v, h1, h2, h3⟩ := exists_solution (γ * √l) √(2 * γ) (b := fun s => WienerIntegral.path B ω (√l * s))
        (hω.1.comp (by fun_prop)) (by simp [hω.2]) (z 0 / √l) (z 1)
      have q := (solves_one.mpr h1).rescale (inv_pos.mpr r)
      rw [one_mul, inv_pow, Real.sq_sqrt hl.le, mul_assoc, mul_inv_cancel₀ r.ne', mul_one] at q
      simp only [← mul_assoc, mul_inv_cancel₀ r.ne', one_mul] at q
      refine ⟨fun t => ![x ((√l)⁻¹ * t) / (√l)⁻¹, v ((√l)⁻¹ * t)], fun _ => ⟨by simpa using q, ?_⟩⟩
      funext i; fin_cases i
      · simp [h2]; field_simp
      · simp [h3]
    · exact ⟨0, fun h => absurd h hω⟩
  choose Z hZ using k
  refine ⟨Z, ?_⟩
  filter_upwards [good_paths hB] with ω hω z using hZ z ω hω

/-- The start `(√l x, v)` that belongs to the start `(x, v)` for `l = 1`, and back. -/
noncomputable def J (r : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ := ![r * z 0, z 1]

theorem J_meas (r : ℝ) : Measurable (J r) := by
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact (measurable_pi_apply (0 : Fin 2)).const_mul (M := ℝ) r
  · exact measurable_pi_apply 1

theorem J_inv {r s : ℝ} (h : r * s = 1) (z : Fin 2 → ℝ) : J r (J s z) = z := by
  funext i; fin_cases i <;> simp [J, ← mul_assoc, h]

/-- A solution for the variance `l` gives a solution for the variance one. -/
theorem to_one (hl : 0 < l) (hγ : 0 ≤ γ) (hB : IsBrownianReal B P) {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (hZ : IsSolution γ l B P Z) :
    ∃ B' : ℝ≥0 → Ω → ℝ, IsBrownianReal B' P ∧ ∃ a, a ^ 2 = 2 * (γ * √l) * 1 ∧
      Langevin.IsSolution (γ * √l) a B' P fun z ω s => J (√l)⁻¹ (Z (J √l z) ω (√l * s)) := by
  have r := Real.sqrt_pos.mpr hl
  have q := Real.sqrt_pos.mpr r
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, (ρ : ℝ) = √l := ⟨_, Real.coe_toNNReal _ r.le⟩
  refine ⟨_, hB.smul (c := ρ) (by rw [ne_eq, ← NNReal.coe_eq_zero, hρ]; exact r.ne'), √(2 * γ) * √√l, ?_, ?_⟩
  · rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt r.le]; ring
  · filter_upwards [hZ] with ω h z
    obtain ⟨h1, h2⟩ := h (J √l z)
    refine ⟨?_, by simp only [mul_zero, h2]; exact J_inv (inv_mul_cancel₀ r.ne') z⟩
    have k := h1.rescale r
    rw [Real.sq_sqrt hl.le, inv_mul_cancel₀ hl.ne'] at k
    have e := solves_one.mp k
    refine ⟨by simpa [J, div_eq_inv_mul] using e.cx, by simpa [J] using e.cv, by simpa [J, div_eq_inv_mul] using e.hx, fun t ht => ?_⟩
    have p : √(2 * γ) * √√l * WienerIntegral.path (fun t ω => (√(ρ : ℝ))⁻¹ * B (ρ * t) ω) ω t =
        √(2 * γ) * WienerIntegral.path B ω (√l * t) := by
      have n : (√l * t).toNNReal = ρ * t.toNNReal := by rw [← hρ, Real.toNNReal_mul ρ.coe_nonneg, Real.toNNReal_coe]
      rw [WienerIntegral.path, WienerIntegral.path, n, hρ]
      field_simp
    rw [p]
    simpa [J, div_eq_inv_mul] using e.hv t ht

/-- **The stationary start**: `x` has the distribution `N(0, l)`, and `v` is independent with the distribution `N(0, 1)`. -/
noncomputable def start (l : ℝ) : Measure (Fin 2 → ℝ) := Measure.pi ![gaussianReal 0 l.toNNReal, gaussianReal 0 1]

theorem start_eq (hl : 0 < l) : start l = (therm 1).map (J √l) := by
  have t : therm 1 = Measure.pi fun _ : Fin 2 => gaussianReal 0 1 := by
    have e : (LinearLaw.act (√1 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) = ContinuousLinearMap.id ℝ _ := by
      ext z i; fin_cases i <;> simp [LinearLaw.act_apply, Matrix.one_apply]
    rw [therm, LinearLaw.block, e, stdGaussian_line]
    exact Measure.map_id
  have f : J √l = fun z i => (![fun x => √l * x, id] : Fin 2 → ℝ → ℝ) i (z i) := by
    funext z i; fin_cases i <;> rfl
  have m : ∀ i, Measurable ((![fun x => √l * x, id] : Fin 2 → ℝ → ℝ) i) := fun i => by
    fin_cases i
    · exact measurable_const_mul (√l)
    · exact measurable_id
  have fin : ∀ i, IsProbabilityMeasure ((gaussianReal 0 1).map ((![fun x => √l * x, id] : Fin 2 → ℝ → ℝ) i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (m i).aemeasurable).mpr inferInstance
  rw [t, f, Measure.pi_map_pi fun i => (m i).aemeasurable, start]
  congr 1
  funext i; fin_cases i
  · change gaussianReal 0 l.toNNReal = (gaussianReal 0 1).map (√l * ·)
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext; simp [Real.sq_sqrt hl.le, hl.le]
  · exact Measure.map_id.symm

instance (l : ℝ) : IsProbabilityMeasure (start l) := by
  have : ∀ i, IsProbabilityMeasure ((![gaussianReal 0 l.toNNReal, gaussianReal 0 1] : Fin 2 → Measure ℝ) i) := fun i => by
    fin_cases i <;> (simp; infer_instance)
  unfold start; infer_instance

variable [IsProbabilityMeasure P]

omit [MeasurableSpace Ω] in
/-- The solution for the variance `l` in terms of the one for the variance one. -/
theorem back (hl : 0 < l) (Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ) (z : Fin 2 → ℝ) (ω : Ω) (t : ℝ) :
    Z z ω t = J √l (J (√l)⁻¹ (Z (J √l (J (√l)⁻¹ z)) ω (√l * (t / √l)))) := by
  have r := (Real.sqrt_pos.mpr hl).ne'
  rw [J_inv (mul_inv_cancel₀ r), J_inv (mul_inv_cancel₀ r), mul_div_cancel₀ t r]

theorem solution_meas (hγ : 0 ≤ γ) (hl : 0 < l) (hB : IsBrownianReal B P) {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (hZ : IsSolution γ l B P Z)
    (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t) : AEMeasurable (fun p : (Fin 2 → ℝ) × Ω => Z p.1 p.2 t) (μ.prod P) := by
  obtain ⟨B', hB', a, -, hY⟩ := to_one hl hγ hB hZ
  have pr : IsProbabilityMeasure (μ.map (J (√l)⁻¹)) := (Measure.isProbabilityMeasure_map_iff (J_meas _).aemeasurable).mpr inferInstance
  have m := aemeasurable_solution hB' hY (μ.map (J (√l)⁻¹)) (div_nonneg ht (Real.sqrt_nonneg l))
  have e : (μ.map (J (√l)⁻¹)).prod P = (μ.prod P).map (Prod.map (J (√l)⁻¹) id) := by
    rw [← Measure.map_prod_map _ _ (J_meas _) measurable_id, Measure.map_id]
  rw [e] at m
  exact ((J_meas √l).comp_aemeasurable (m.comp_aemeasurable ((J_meas _).prodMap measurable_id).aemeasurable)).congr
    (.of_forall fun p => (back hl Z p.1 p.2 t).symm)

/-- **The stationary distribution** of `(x, v)` is `N(0, l) × N(0, 1)`, and there is no other. The left side says that a start with the distribution
`μ` that is independent of the Brownian motion gives the distribution `μ` at the time `t`. -/
theorem stationary_iff (hγ : 0 < γ) (hl : 0 < l) (hB : IsBrownianReal B P) {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (hZ : IsSolution γ l B P Z)
    {t : ℝ} (ht : 0 < t) (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] : (μ.prod P).map (fun p => Z p.1 p.2 t) = μ ↔ μ = start l := by
  have r := Real.sqrt_pos.mpr hl
  obtain ⟨B', hB', a, ha, hY⟩ := to_one hl hγ.le hB hZ
  have pr : IsProbabilityMeasure (μ.map (J (√l)⁻¹)) := (Measure.isProbabilityMeasure_map_iff (J_meas _).aemeasurable).mpr inferInstance
  have s := stationary (mul_pos hγ r) zero_le_one ha hB' hY (div_pos ht r) (μ.map (J (√l)⁻¹))
  have inv : ∀ {x y : ℝ} (_ : x * y = 1) (ρ : Measure (Fin 2 → ℝ)), (ρ.map (J y)).map (J x) = ρ := fun {x y} h ρ => by
    rw [Measure.map_map (J_meas x) (J_meas y), show J x ∘ J y = id from funext (J_inv h), Measure.map_id]
  have e : (μ.map (J (√l)⁻¹)).prod P = (μ.prod P).map (Prod.map (J (√l)⁻¹) id) := by
    rw [← Measure.map_prod_map _ _ (J_meas _) measurable_id, Measure.map_id]
  have m := aemeasurable_solution hB' hY (μ.map (J (√l)⁻¹)) (div_pos ht r).le
  have k : ((μ.map (J (√l)⁻¹)).prod P).map (fun p => J (√l)⁻¹ (Z (J √l p.1) p.2 (√l * (t / √l)))) =
      ((μ.prod P).map fun p => Z p.1 p.2 t).map (J (√l)⁻¹) := by
    rw [e] at m ⊢
    rw [AEMeasurable.map_map_of_aemeasurable m ((J_meas _).prodMap measurable_id).aemeasurable,
      AEMeasurable.map_map_of_aemeasurable (J_meas _).aemeasurable (solution_meas hγ.le hl hB hZ μ ht.le)]
    congr 1; funext p
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, J_inv (mul_inv_cancel₀ r.ne'), mul_div_cancel₀ t r.ne']
  rw [k] at s
  rw [start_eq hl]
  constructor
  · intro h
    rw [h] at s
    rw [← s.mp rfl, inv (mul_inv_cancel₀ r.ne')]
  · intro h
    have h' : μ.map (J (√l)⁻¹) = therm 1 := by rw [h, inv (inv_mul_cancel₀ r.ne')]
    have q := congrArg (Measure.map (J √l)) (s.mpr h')
    rwa [inv (mul_inv_cancel₀ r.ne'), inv (mul_inv_cancel₀ r.ne')] at q

/-- **The stationary correlation solves the equation.** Let `(x, v)` solve the Langevin equation of a direction with variance `l` from the stationary
start. For every solution `c` of `c'' + γ c' + c/l = 0` with `c(0) = 1` and `c'(0) = 0`, the correlation of `x(0)` and `x(t)` is `c(t)`. -/
theorem stationary_correlation (hγ : 0 < γ) (hl : 0 < l) (hB : IsBrownianReal B P) {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ}
    (hZ : IsSolution γ l B P Z) {c c' : ℝ → ℝ} (h : IsCorrelation γ l c c') {t : ℝ} (ht : 0 ≤ t) :
    corr ((start l).prod P) (fun p => Z p.1 p.2 0 0) (fun p => Z p.1 p.2 t 0) = c t := by
  have r := Real.sqrt_pos.mpr hl
  obtain ⟨B', hB', a, ha, hY⟩ := to_one hl hγ.le hB hZ
  have k := (corr_solution (mul_pos hγ r).le one_pos ha hB' hY (div_nonneg ht r.le)).1
  have e : (start l).prod P = ((therm 1).prod P).map (Prod.map (J √l) id) := by
    rw [start_eq hl, ← Measure.map_prod_map _ _ (J_meas _) measurable_id, Measure.map_id]
  have mz : ∀ {s : ℝ}, 0 ≤ s → AEMeasurable (fun p : (Fin 2 → ℝ) × Ω => Z p.1 p.2 s 0) ((start l).prod P) := fun hs =>
    (measurable_pi_apply (0 : Fin 2)).comp_aemeasurable (solution_meas hγ.le hl hB hZ (start l) hs)
  have m0 := mz le_rfl
  have mt := mz ht
  have mJ : AEMeasurable (Prod.map (J √l) id : (Fin 2 → ℝ) × Ω → (Fin 2 → ℝ) × Ω) ((therm 1).prod P) :=
      ((J_meas _).prodMap measurable_id).aemeasurable
  rw [correlation_eq hγ.le hl h ht, wide, ← k]
  rw [e] at m0 mt ⊢
  simp only [J, mul_zero, mul_div_cancel₀ t r.ne', Matrix.cons_val_zero]
  rw [corr, corr, covariance_map_fun m0.aestronglyMeasurable mt.aestronglyMeasurable mJ, variance_map m0 mJ, variance_map mt mJ,
    covariance_const_mul_left, covariance_const_mul_right, variance_const_mul, variance_const_mul]
  have f : ∀ x y : ℝ, (√l)⁻¹ ^ 2 * x * ((√l)⁻¹ ^ 2 * y) = ((√l)⁻¹ * (√l)⁻¹) ^ 2 * (x * y) := fun x y => by ring
  rw [f, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), ← mul_assoc, mul_div_mul_left _ _ (by positivity)]
  rfl

end RTS.WideDirectionTime
