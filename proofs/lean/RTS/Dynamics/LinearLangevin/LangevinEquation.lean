import RTS.Basics.LinearChains.LinearChainLaw
import RTS.Basics.LinearChains.WienerIntegral

/-!
# The kinetic Langevin equation on a Gaussian (paper: `e:langevin`, `eq:aniso-langevin`)

`dx = v dt`, `dv = -x dt - γ v dt + c dB`. The flow matrix without noise, its covariance identity and decay, the
representation of every solution through an integral against the Brownian motion, the law of the solution, and the
stationary law `N(0, T I₂)` with `c² = 2 γ T`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal

set_option linter.unusedSectionVars false

namespace RTS.Langevin

section flow

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The drift of `(x, v)`. -/
def drift (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, -γ]

/-- The flow of the noise-free equation. -/
noncomputable def flow (γ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := NormedSpace.exp (t • drift γ)

theorem flow_zero (γ : ℝ) : flow γ 0 = 1 := by simp [flow, NormedSpace.exp_zero]

theorem flow_add (γ s t : ℝ) : flow γ (s + t) = flow γ s * flow γ t := by
  rw [flow, flow, flow, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left s).smul_right t)

theorem flow_pow (γ t : ℝ) (n : ℕ) : flow γ t ^ n = flow γ (n * t) := by
  induction n with
  | zero => simp [flow_zero]
  | succ n ih => rw [pow_succ, ih, ← flow_add]; congr 1; push_cast; ring

theorem hasDerivAt_right (γ t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t => flow γ t i j) ((flow γ t * drift γ) i j) t := by
  haveI : CompleteSpace (Matrix (Fin 2) (Fin 2) ℝ) := FiniteDimensional.complete ℝ _
  let ψ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ ℝ i j
  exact (LinearMap.toContinuousLinearMap ψ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (𝕂 := ℝ) (drift γ) t)

theorem hasDerivAt_left (γ t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t => flow γ t i j) ((drift γ * flow γ t) i j) t := by
  haveI : CompleteSpace (Matrix (Fin 2) (Fin 2) ℝ) := FiniteDimensional.complete ℝ _
  let ψ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ ℝ i j
  exact (LinearMap.toContinuousLinearMap ψ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (drift γ) t)

end flow

variable (γ : ℝ)

/-- `∂ₜ E(i, 0) = -E(i, 1)`. -/
theorem deriv_zero (t : ℝ) (i : Fin 2) : HasDerivAt (fun t => flow γ t i 0) (-flow γ t i 1) t := by
  refine (hasDerivAt_right γ t i 0).congr_deriv ?_
  simp [Matrix.mul_apply, Fin.sum_univ_two, drift]

/-- `∂ₜ E(i, 1) = E(i, 0) - γ E(i, 1)`. -/
theorem deriv_one (t : ℝ) (i : Fin 2) : HasDerivAt (fun t => flow γ t i 1) (flow γ t i 0 - γ * flow γ t i 1) t := by
  refine (hasDerivAt_right γ t i 1).congr_deriv ?_
  simp [Matrix.mul_apply, Fin.sum_univ_two, drift]; ring

theorem flow_one_zero (t : ℝ) : flow γ t 1 0 = -flow γ t 0 1 := by
  have h := (hasDerivAt_left γ t 0 0).unique (deriv_zero γ t 0)
  simpa [Matrix.mul_apply, Fin.sum_univ_two, drift] using h

theorem flow_one_one (t : ℝ) : flow γ t 1 1 = flow γ t 0 0 - γ * flow γ t 0 1 := by
  have h := (hasDerivAt_left γ t 0 1).unique (deriv_one γ t 0)
  simpa [Matrix.mul_apply, Fin.sum_univ_two, drift] using h

theorem continuous_flow (i j : Fin 2) : Continuous fun t => flow γ t i j :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_right γ t i j).continuousAt

/-- `E(p + s) E(q + s)ᵀ` changes at the rate `-2 γ (E(p + s) e₂) (E(q + s) e₂)ᵀ`. -/
theorem deriv_cov (p q s : ℝ) (i j : Fin 2) : HasDerivAt (fun s => (flow γ (p + s) * (flow γ (q + s))ᵀ) i j)
    (-(2 * γ * (flow γ (p + s) i 1 * flow γ (q + s) j 1))) s := by
  have a0 := (deriv_zero γ (p + s) i).comp_const_add p s
  have a1 := (deriv_one γ (p + s) i).comp_const_add p s
  have b0 := (deriv_zero γ (q + s) j).comp_const_add q s
  have b1 := (deriv_one γ (q + s) j).comp_const_add q s
  have h := (a0.fun_mul b0).fun_add (a1.fun_mul b1)
  have e : (fun s => (flow γ (p + s) * (flow γ (q + s))ᵀ) i j) =
      fun s => flow γ (p + s) i 0 * flow γ (q + s) j 0 + flow γ (p + s) i 1 * flow γ (q + s) j 1 := by
    funext s; simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [e]
  exact h.congr_deriv (by ring)

theorem cov_integral (p q a : ℝ) (i j : Fin 2) : 2 * γ * ∫ s in (0 : ℝ)..a, flow γ (p + s) i 1 * flow γ (q + s) j 1 =
    (flow γ p * (flow γ q)ᵀ) i j - (flow γ (p + a) * (flow γ (q + a))ᵀ) i j := by
  have c : Continuous fun s => -(2 * γ * (flow γ (p + s) i 1 * flow γ (q + s) j 1)) := by
    have h1 := (continuous_flow γ i 1).comp (continuous_const.add continuous_id : Continuous fun s : ℝ => p + s)
    have h2 := (continuous_flow γ j 1).comp (continuous_const.add continuous_id : Continuous fun s : ℝ => q + s)
    exact (continuous_const.mul (h1.mul h2)).neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => deriv_cov γ p q s i j) (c.intervalIntegrable 0 a)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, add_zero, add_zero] at h
  linarith

/-! ### Solutions -/

/-- `(x, v)` solves `dx = v dt`, `dv = -x dt - γ v dt + c db` along one continuous path `b`. -/
structure Solves (c : ℝ) (b x v : ℝ → ℝ) : Prop where
  cx : Continuous x
  cv : Continuous v
  hx : ∀ t, 0 ≤ t → x t = x 0 + ∫ s in (0 : ℝ)..t, v s
  hv : ∀ t, 0 ≤ t → v t = v 0 - (∫ s in (0 : ℝ)..t, (x s + γ * v s)) + c * b t

/-- The integrand of row `i` of the solution at time `t`, and its derivative. -/
noncomputable def G (t : ℝ) (i : Fin 2) (s : ℝ) : ℝ := flow γ (t - s) i 1

noncomputable def G' (t : ℝ) (i : Fin 2) (s : ℝ) : ℝ := -(flow γ (t - s) i 0 - γ * flow γ (t - s) i 1)

theorem hasDerivAt_G (t : ℝ) (i : Fin 2) (s : ℝ) : HasDerivAt (G γ t i) (G' γ t i s) s := by
  have h := (deriv_one γ (t - s) i).comp_const_sub t s
  exact h

theorem continuous_G' (t : ℝ) (i : Fin 2) : Continuous (G' γ t i) := by
  have h : ∀ j, Continuous fun s => flow γ (t - s) i j := fun j =>
    (continuous_flow γ i j).comp (continuous_const.sub continuous_id)
  exact ((h 0).sub (continuous_const.mul (h 1))).neg

/-- **Every solution is `E(t) z₀` plus an integral against the path.** -/
theorem represent {c : ℝ} {b x v : ℝ → ℝ} (h : Solves γ c b x v) (cb : Continuous b) (b0 : b 0 = 0) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin 2) : ![x t, v t] i = flow γ t i 0 * x 0 + flow γ t i 1 * v 0 + c * WienerIntegral.wint (G γ t i) (G' γ t i) t b := by
  let w : ℝ → ℝ := fun s => v s - c * b s
  have cw : Continuous w := h.cv.sub (continuous_const.mul cb)
  have dx : ∀ s ∈ Set.Ioo 0 t, HasDerivAt x (v s) s := fun s hs => by
    have h1 : HasDerivAt (fun s => x 0 + ∫ r in (0 : ℝ)..s, v r) (v s) s :=
      (intervalIntegral.integral_hasDerivAt_right (h.cv.intervalIntegrable _ _) (h.cv.stronglyMeasurableAtFilter _ _)
        h.cv.continuousAt).const_add _
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hs.1] with r hr using h.hx r hr.le
  have dw : ∀ s ∈ Set.Ioo 0 t, HasDerivAt w (-(x s + γ * v s)) s := fun s hs => by
    have cc : Continuous fun s => x s + γ * v s := h.cx.add (continuous_const.mul h.cv)
    have h1 : HasDerivAt (fun s => v 0 - ∫ r in (0 : ℝ)..s, (x r + γ * v r)) (-(x s + γ * v s)) s :=
      (intervalIntegral.integral_hasDerivAt_right (cc.intervalIntegrable _ _) (cc.stronglyMeasurableAtFilter _ _)
        cc.continuousAt).const_sub _
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hs.1] with r hr
    change v r - c * b r = _
    rw [h.hv r hr.le]; ring
  have e0 : ∀ s, HasDerivAt (fun s => flow γ (t - s) i 0) (flow γ (t - s) i 1) s := fun s => by
    have := (deriv_zero γ (t - s) i).comp_const_sub t s
    simpa using this
  have e1 : ∀ s, HasDerivAt (fun s => flow γ (t - s) i 1) (G' γ t i s) s := hasDerivAt_G γ t i
  have ce : ∀ j, Continuous fun s => flow γ (t - s) i j := fun j =>
    (continuous_flow γ i j).comp (continuous_const.sub continuous_id)
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (f := fun s => flow γ (t - s) i 0 * x s + flow γ (t - s) i 1 * w s) (f' := fun s => -(c * (G' γ t i s * b s)))
    (((ce 0).mul h.cx).add ((ce 1).mul cw)).continuousOn
    (fun s hs => (((e0 s).fun_mul (dx s hs)).fun_add ((e1 s).fun_mul (dw s hs))).congr_deriv (by simp only [w, G']; ring))
    ((continuous_const.mul ((continuous_G' γ t i).mul cb)).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at key
  simp only [sub_self, sub_zero, flow_zero, w, b0, mul_zero] at key
  rw [WienerIntegral.wint, G, sub_self, flow_zero]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · simp [Matrix.one_apply] at key ⊢; linarith
  · simp [Matrix.one_apply] at key ⊢; linarith

/-- **A solution exists** for every continuous path and every start. -/
theorem exists_solution (c : ℝ) {b : ℝ → ℝ} (cb : Continuous b) (b0 : b 0 = 0) (x₀ v₀ : ℝ) :
    ∃ x v, Solves γ c b x v ∧ x 0 = x₀ ∧ v 0 = v₀ := by
  let f : Fin 2 → ℝ → ℝ := fun j s => (flow γ (-s) j 0 - γ * flow γ (-s) j 1) * b s
  have cf : ∀ j, Continuous (f j) := fun j =>
    (((continuous_flow γ j 0).comp continuous_neg).sub (continuous_const.mul ((continuous_flow γ j 1).comp continuous_neg))).mul cb
  let I : Fin 2 → ℝ → ℝ := fun j t => ![x₀, v₀] j + c * ∫ s in (0 : ℝ)..t, f j s
  have dI : ∀ j t, HasDerivAt (I j) (c * f j t) t := fun j t =>
    ((intervalIntegral.integral_hasDerivAt_right ((cf j).intervalIntegrable _ _) ((cf j).stronglyMeasurableAtFilter _ _)
      (cf j).continuousAt).const_mul c).const_add _
  let z : Fin 2 → ℝ → ℝ := fun i t => flow γ t i 0 * I 0 t + flow γ t i 1 * I 1 t
  have inv : ∀ t i j, flow γ t i 0 * flow γ (-t) 0 j + flow γ t i 1 * flow γ (-t) 1 j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j :=
    fun t i j => by
      have := congrFun (congrFun (flow_add γ t (-t)) i) j
      rw [add_neg_cancel, flow_zero, Matrix.mul_apply, Fin.sum_univ_two] at this
      exact this.symm
  have dz : ∀ i t, HasDerivAt (z i) ((drift γ * flow γ t) i 0 * I 0 t + (drift γ * flow γ t) i 1 * I 1 t +
      c * (((1 : Matrix (Fin 2) (Fin 2) ℝ) i 0 - γ * (1 : Matrix (Fin 2) (Fin 2) ℝ) i 1) * b t)) t := fun i t => by
    refine (((hasDerivAt_left γ t i 0).fun_mul (dI 0 t)).fun_add ((hasDerivAt_left γ t i 1).fun_mul (dI 1 t))).congr_deriv ?_
    rw [← inv t i 0, ← inv t i 1]; simp only [f]; ring
  have dz0 : ∀ t, HasDerivAt (z 0) (z 1 t + c * b t) t := fun t =>
    (dz 0 t).congr_deriv (by simp [Matrix.mul_apply, Fin.sum_univ_two, drift, z])
  have dz1 : ∀ t, HasDerivAt (z 1) (-(z 0 t + γ * (z 1 t + c * b t))) t := fun t =>
    (dz 1 t).congr_deriv (by simp [Matrix.mul_apply, Fin.sum_univ_two, drift, z]; ring)
  have c0 : Continuous (z 0) := continuous_iff_continuousAt.mpr fun t => (dz0 t).continuousAt
  have c1 : Continuous (z 1) := continuous_iff_continuousAt.mpr fun t => (dz1 t).continuousAt
  have cv : Continuous fun t => z 1 t + c * b t := c1.add (continuous_const.mul cb)
  refine ⟨z 0, fun t => z 1 t + c * b t, ⟨c0, cv, fun t _ => ?_, fun t _ => ?_⟩, ?_, ?_⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => dz0 s) (cv.intervalIntegrable _ _)]; ring
  · have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => dz1 s)
      ((c0.add (continuous_const.mul cv)).neg.intervalIntegrable _ _)
    rw [intervalIntegral.integral_neg] at this
    simp only [b0, mul_zero, add_zero]
    linarith
  · simp [z, I, flow_zero]
  · simp [z, I, flow_zero, b0]

end RTS.Langevin
