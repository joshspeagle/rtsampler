import RTS.Directional.OtherKicks.StationaryMeans
import RTS.Directional.OtherKicks.SmallStepLaw

/-!
# mCCAdL and NOGIN follow the damped linear dynamics (paper on the thermostat: `sec:relation`, online appendix: `sec:s-skewed`)

The target is `N(m, H⁻¹)`, and the errors do not depend on the position. Then both samplers are affine in the state, and one step moves the difference `w`
of two states with the same draws along the linear dynamics with friction, up to a vector of length `K (h² + min (1, |Ẑ|/2)) |w|`.

* `exp_facts`, `balanced_facts`: the matrices `exp (-Ẑ/2)` and `f(Ẑ)` shorten every vector, and they are close to the numbers `1` and `exp (-γh)`.
* `mccadl_near`, `nogin_near`: the estimates for one step of the two samplers.
-/

open MeasureTheory Measure ProbabilityTheory Filter Topology Asymptotics
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.OtherKicks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : Type*} [Fintype J] {H : E →L[ℝ] E} {m : E} {γ h a : ℝ}

/-- The number `min (1, |Ẑ|/2)`, which bounds the damping that the estimate causes. -/
noncomputable def cap (h : ℝ) (ε : J → E) : ℝ := min 1 (1 / 2 * ‖Zhat h ε‖)

theorem cap_range (h : ℝ) (ε : J → E) : 0 ≤ cap h ε ∧ cap h ε ≤ 1 := ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

/-- A constant for the distance of a step from the linear dynamics. -/
noncomputable def rate (H : E →L[ℝ] E) (γ : ℝ) : ℝ := 2 * (1 + ‖H‖) + γ ^ 2 + γ * ‖H‖ + ‖H‖

theorem rate_nonneg (hγ : 0 ≤ γ) : 0 ≤ rate H γ := by unfold rate; positivity

/-- **From the velocity to the state.** The step ends with half a drift, so an estimate for the velocity gives one for the state. -/
theorem near_state (hγ : 0 ≤ γ) (h0 : 0 ≤ h) (h1 : h ≤ 1) {w e : E × E} {ψ : ℝ} (ψ0 : 0 ≤ ψ)
    (hv : ‖e.2 - (w.2 + h • (-(γ • w.2) - H w.1))‖ ≤ rate H γ * (h ^ 2 + ψ) * ‖w‖)
    (hx : ‖e.1 - (w.1 + h • w.2)‖ ≤ h / 2 * ‖e.2 - (w.2 + h • (-(γ • w.2) - H w.1))‖ + h ^ 2 * (γ + ‖H‖) * ‖w‖) :
    ‖e - (w + h • flow H γ w)‖ ≤ (rate H γ + γ + ‖H‖) * (h ^ 2 + ψ) * ‖w‖ := by
  have R0 := rate_nonneg (H := H) hγ
  have n0 := norm_nonneg w
  have M0 := norm_nonneg H
  have p : 0 ≤ (γ + ‖H‖) * ψ * ‖w‖ := by positivity
  have p' : 0 ≤ (γ + ‖H‖) * h ^ 2 * ‖w‖ := by positivity
  refine max_le (hx.trans ?_) (hv.trans ?_)
  · have q : h / 2 * ‖e.2 - (w.2 + h • (-(γ • w.2) - H w.1))‖ ≤ 1 * (rate H γ * (h ^ 2 + ψ) * ‖w‖) :=
      mul_le_mul (by linarith) hv (norm_nonneg _) zero_le_one
    linarith
  · linarith

theorem exp_small (hγ : 0 ≤ γ) (h0 : 0 ≤ h) : 0 ≤ Real.exp (-(γ * h)) - 1 + γ * h ∧ Real.exp (-(γ * h)) - 1 + γ * h ≤ (γ * h) ^ 2 / 2 ∧
    0 ≤ 1 - Real.exp (-(γ * h)) ∧ 1 - Real.exp (-(γ * h)) ≤ γ * h := by
  have u := mul_nonneg hγ h0
  have a := exp_neg_le u
  have b := Real.add_one_le_exp (-(γ * h))
  have c : Real.exp (-(γ * h)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

section damping

variable [FiniteDimensional ℝ E]

/-- The matrix `exp (-Ẑ/2)` shortens every vector, and it is close to the identity. -/
theorem exp_facts (h : ℝ) (ε : J → E) (u : E) : ‖NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε) u‖ ≤ ‖u‖ ∧
    ‖NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε) u - u‖ ≤ cap h ε * ‖u‖ := by
  have f := isFn_exp (Zhat h ε) (-(1 / 2))
  have one : IsFn (Zhat h ε) (fun _ => 1) 1 := fun l x _ _ => (one_smul ℝ x).symm
  have d : IsFn (Zhat h ε) (fun l => Real.exp (-(1 / 2) * l) - 1) (NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε) - 1) := fun l x l0 hx => by
    change NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε) x - x = _
    rw [f l x l0 hx, sub_smul, one_smul]
  have z : IsFn (Zhat h ε) (fun l => 1 / 2 * l) ((1 / 2 : ℝ) • Zhat h ε) := fun l x _ hx => by
    change (1 / 2 : ℝ) • Zhat h ε x = _
    rw [hx, smul_smul]
  have e : ∀ l : ℝ, 0 ≤ l → 0 < Real.exp (-(1 / 2) * l) ∧ Real.exp (-(1 / 2) * l) ≤ 1 ∧ 1 - 1 / 2 * l ≤ Real.exp (-(1 / 2) * l) := fun l l0 =>
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith), by linarith [Real.add_one_le_exp (-(1 / 2) * l)]⟩
  refine ⟨norm_le (Zhat_psd h ε) f one (fun l l0 => ?_) u, ?_⟩
  · rw [abs_of_pos (e l l0).1, abs_one]; exact (e l l0).2.1
  have t1 : ‖NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε) u - u‖ ≤ 1 * ‖u‖ := by
    rw [one_mul]
    refine norm_le (Zhat_psd h ε) d one (fun l l0 => ?_) u
    rw [abs_one, abs_le]; constructor <;> linarith [e l l0]
  have t2 : ‖NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε) u - u‖ ≤ 1 / 2 * ‖Zhat h ε‖ * ‖u‖ := by
    refine (norm_le (Zhat_psd h ε) d z (fun l l0 => ?_) u).trans ?_
    · rw [abs_of_nonneg (by positivity : 0 ≤ 1 / 2 * l), abs_le]; constructor <;> linarith [e l l0]
    · change ‖(1 / 2 : ℝ) • Zhat h ε u‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_assoc]
      exact mul_le_mul_of_nonneg_left ((Zhat h ε).le_opNorm u) (by norm_num)
  rw [cap, min_mul_of_nonneg _ _ (norm_nonneg u)]
  exact le_min t1 t2

theorem tanh_ratio (s : ℝ) : (1 - Real.tanh s) / (1 + Real.tanh s) = Real.exp (-(2 * s)) := by
  have c := (Real.cosh_pos s).ne'
  have h1 : 1 - Real.tanh s = Real.exp (-s) / Real.cosh s := by rw [← Real.cosh_sub_sinh, Real.tanh_eq_sinh_div_cosh]; field_simp
  have h2 : 1 + Real.tanh s = Real.exp s / Real.cosh s := by rw [← Real.cosh_add_sinh, Real.tanh_eq_sinh_div_cosh]; field_simp
  rw [h1, h2, div_div_div_cancel_right₀ c, ← Real.exp_sub]; congr 1; ring

/-- The matrix `f(Ẑ)` of NOGIN shortens every vector, and it is close to the number `exp (-γh)`. -/
theorem balanced_facts (hγ : 0 ≤ γ) (h0 : 0 < h) (ε : J → E) (u : E) : ‖balanced (Real.tanh (γ * h / 2)) (Zhat h ε) u‖ ≤ ‖u‖ ∧
    ‖balanced (Real.tanh (γ * h / 2)) (Zhat h ε) u - Real.exp (-(γ * h)) • u‖ ≤ 2 * cap h ε * ‖u‖ := by
  obtain ⟨t0, t1⟩ := tanh_range hγ h0
  have r : (1 - Real.tanh (γ * h / 2)) / (1 + Real.tanh (γ * h / 2)) = Real.exp (-(γ * h)) := by rw [tanh_ratio]; congr 1; ring
  have one : IsFn (Zhat h ε) (fun _ => 1) 1 := fun l x _ _ => (one_smul ℝ x).symm
  have b : ‖balanced (Real.tanh (γ * h / 2)) (Zhat h ε) u‖ ≤ ‖u‖ := norm_le (Zhat_psd h ε) (isFn_balanced (Zhat_psd h ε) t0) one (fun l l0 => by
    have p : 0 < 1 + Real.tanh (γ * h / 2) + l / 4 := by positivity
    rw [abs_one, abs_div, abs_of_pos p, div_le_one p, abs_le]; constructor <;> linarith) u
  have c : Real.exp (-(γ * h)) ≤ 1 := Real.exp_le_one_iff.mpr (by have := mul_nonneg hγ h0.le; linarith)
  have f := (nogin_damping (E := E) (J := J) hγ).first h h0 ε u
  beta_reduce at f
  rw [r] at f
  have t2 : ‖balanced (Real.tanh (γ * h / 2)) (Zhat h ε) u - Real.exp (-(γ * h)) • u‖ ≤ 2 * ‖u‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have := mul_le_mul_of_nonneg_right c (norm_nonneg u)
    linarith
  have t3 : ‖balanced (Real.tanh (γ * h / 2)) (Zhat h ε) u - Real.exp (-(γ * h)) • u‖ ≤ ‖Zhat h ε‖ * ‖u‖ := by
    have q := (Zhat h ε).le_opNorm u
    have := norm_nonneg (Zhat h ε u)
    linarith
  refine ⟨b, ?_⟩
  rw [mul_assoc, cap, min_mul_of_nonneg _ _ (norm_nonneg u), mul_min_of_nonneg _ _ zero_le_two]
  exact le_min (by linarith) (by linarith)

/-! ### The distance from the linear dynamics -/

theorem push_le {w : E × E} : ‖w.1‖ ≤ ‖w‖ ∧ ‖w.2‖ ≤ ‖w‖ ∧ ‖H w.1‖ ≤ ‖H‖ * ‖w‖ ∧ ‖H w.2‖ ≤ ‖H‖ * ‖w‖ :=
  ⟨norm_fst_le w, norm_snd_le w, (H.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le w) (norm_nonneg _)),
    (H.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_snd_le w) (norm_nonneg _))⟩

/-- **mCCAdL and the linear dynamics.** -/
theorem mccadl_near (hγ : 0 ≤ γ) (h0 : 0 < h) (h1 : h ≤ 1) (z z' : E × E) (ω : (J → E) × E × E) :
    ‖mccadl H m γ h (z, ω) - mccadl H m γ h (z', ω) - ((z - z') + h • flow H γ (z - z'))‖ ≤
      (rate H γ + γ + ‖H‖) * (h ^ 2 + cap h ω.1) * ‖z - z'‖ := by
  obtain ⟨F, hF⟩ : ∃ F, F = NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ω.1) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = Real.exp (-(γ * h)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (-(γ * h / 2)) := ⟨_, rfl⟩
  have cc : α = c * c := by rw [hα, hc, ← Real.exp_add]; congr 1; ring
  obtain ⟨w, hw⟩ : ∃ w, w = z - z' := ⟨_, rfl⟩
  have w1 : w.1 = z.1 - z'.1 := by rw [hw]; rfl
  have w2 : w.2 = z.2 - z'.2 := by rw [hw]; rfl
  obtain ⟨p, hp⟩ : ∃ p, p = w.2 - h • H w.1 := ⟨_, rfl⟩
  have e2 : (mccadl H m γ h (z, ω) - mccadl H m γ h (z', ω)).2 = α • F p := by
    change (mccadl H m γ h (z, ω)).2 - (mccadl H m γ h (z', ω)).2 = _
    simp only [mccadl, ← hF, ← hc, hp, w1, w2, cc, map_add, map_sub, map_smul, smul_add, smul_sub]
    module
  have e1 : (mccadl H m γ h (z, ω) - mccadl H m γ h (z', ω)).1 = w.1 + (h / 2) • p + (h / 2) • (α • F p) := by
    rw [← e2]
    change (mccadl H m γ h (z, ω)).1 - (mccadl H m γ h (z', ω)).1 = w.1 + (h / 2) • p +
      (h / 2) • ((mccadl H m γ h (z, ω)).2 - (mccadl H m γ h (z', ω)).2)
    simp only [mccadl, hp, w1, w2, map_sub]
    module
  obtain ⟨n1, n2, n3, -⟩ := push_le (H := H) (w := w)
  obtain ⟨k0, k1, k2, k3⟩ := exp_small hγ h0.le
  rw [← hα] at k0 k1 k2 k3
  have α0 : 0 ≤ α := by rw [hα]; exact (Real.exp_pos _).le
  have F1 : ‖F p - p‖ ≤ cap h ω.1 * ‖p‖ := by rw [hF]; exact (exp_facts h ω.1 p).2
  obtain ⟨c0, c1⟩ := cap_range h ω.1
  have pn : ‖p‖ ≤ (1 + ‖H‖) * ‖w‖ := by
    rw [hp]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg h0.le]
    have := mul_le_mul h1 n3 (norm_nonneg _) zero_le_one
    linarith
  have D : α • F p - (w.2 + h • (-(γ • w.2) - H w.1)) = α • (F p - p) + (α - 1 + γ * h) • w.2 + ((1 - α) * h) • H w.1 := by
    rw [smul_sub]; conv_lhs => rw [← sub_add_sub_cancel (α • F p) (α • p)]
    rw [hp]; module
  rw [← hw]
  refine near_state hγ h0.le h1 c0 ?_ ?_
  · rw [e2, D]
    refine norm_add₃_le.trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg α0, Real.norm_of_nonneg k0, Real.norm_of_nonneg (mul_nonneg k2 h0.le)]
    have q1 : α * ‖F p - p‖ ≤ 1 * (cap h ω.1 * ((1 + ‖H‖) * ‖w‖)) :=
      mul_le_mul (by linarith) (F1.trans (mul_le_mul_of_nonneg_left pn c0)) (norm_nonneg _) zero_le_one
    have q2 : (α - 1 + γ * h) * ‖w.2‖ ≤ (γ * h) ^ 2 / 2 * ‖w‖ := mul_le_mul k1 n2 (norm_nonneg _) (by positivity)
    have q3 : (1 - α) * h * ‖H w.1‖ ≤ γ * h * h * (‖H‖ * ‖w‖) := mul_le_mul (mul_le_mul_of_nonneg_right k3 h0.le) n3 (norm_nonneg _) (by positivity)
    have r : rate H γ * (h ^ 2 + cap h ω.1) * ‖w‖ = cap h ω.1 * ((1 + ‖H‖) * ‖w‖) + (γ * h) ^ 2 / 2 * ‖w‖ + γ * h * h * (‖H‖ * ‖w‖) +
        ((1 + ‖H‖ + γ ^ 2 + γ * ‖H‖ + ‖H‖) * cap h ω.1 + (2 * (1 + ‖H‖) + γ ^ 2 / 2 + ‖H‖) * h ^ 2) * ‖w‖ := by unfold rate; ring
    have r0 : 0 ≤ ((1 + ‖H‖ + γ ^ 2 + γ * ‖H‖ + ‖H‖) * cap h ω.1 + (2 * (1 + ‖H‖) + γ ^ 2 / 2 + ‖H‖) * h ^ 2) * ‖w‖ := by positivity
    linarith
  · rw [e1, e2]
    have X : w.1 + (h / 2) • p + (h / 2) • (α • F p) - (w.1 + h • w.2) =
        (h / 2) • (α • F p - (w.2 + h • (-(γ • w.2) - H w.1))) + (-(h ^ 2 / 2 * γ)) • w.2 + (-h ^ 2) • H w.1 := by rw [hp]; module
    rw [X]
    refine norm_add₃_le.trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ h / 2), norm_neg, norm_neg,
      Real.norm_of_nonneg (by positivity : 0 ≤ h ^ 2 / 2 * γ), Real.norm_of_nonneg (sq_nonneg h)]
    have q1 := mul_le_mul_of_nonneg_left n2 (by positivity : 0 ≤ h ^ 2 / 2 * γ)
    have q2 := mul_le_mul_of_nonneg_left n3 (sq_nonneg h)
    have q3 : 0 ≤ h ^ 2 / 2 * γ * ‖w‖ := by positivity
    linarith

/-- **NOGIN and the linear dynamics.** -/
theorem nogin_near (hγ : 0 ≤ γ) (h0 : 0 < h) (h1 : h ≤ 1) (z z' : E × E) (ω : (J → E) × E) :
    ‖nogin H m γ h (z, ω) - nogin H m γ h (z', ω) - ((z - z') + h • flow H γ (z - z'))‖ ≤
      (rate H γ + γ + ‖H‖) * (h ^ 2 + cap h ω.1) * ‖z - z'‖ := by
  obtain ⟨F, hF⟩ : ∃ F, F = balanced (Real.tanh (γ * h / 2)) (Zhat h ω.1) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = Real.exp (-(γ * h)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = z - z' := ⟨_, rfl⟩
  have w1 : w.1 = z.1 - z'.1 := by rw [hw]; rfl
  have w2 : w.2 = z.2 - z'.2 := by rw [hw]; rfl
  obtain ⟨b, hb⟩ : ∃ b, b = -((h / 2) • H w.1 + (h ^ 2 / 4) • H w.2) := ⟨_, rfl⟩
  have e2 : (nogin H m γ h (z, ω) - nogin H m γ h (z', ω)).2 = F (w.2 + b) + b := by
    change (nogin H m γ h (z, ω)).2 - (nogin H m γ h (z', ω)).2 = _
    simp only [nogin, ← hF, hb, w1, w2, map_add, map_sub, map_neg, map_smul, smul_add, smul_sub]
    module
  have e1 : (nogin H m γ h (z, ω) - nogin H m γ h (z', ω)).1 = w.1 + (h / 2) • w.2 + (h / 2) • (F (w.2 + b) + b) := by
    rw [← e2]
    change (nogin H m γ h (z, ω)).1 - (nogin H m γ h (z', ω)).1 = w.1 + (h / 2) • w.2 +
      (h / 2) • ((nogin H m γ h (z, ω)).2 - (nogin H m γ h (z', ω)).2)
    simp only [nogin, w1, w2]
    module
  obtain ⟨n1, n2, n3, n4⟩ := push_le (H := H) (w := w)
  obtain ⟨k0, k1, k2, k3⟩ := exp_small hγ h0.le
  rw [← hα] at k0 k1 k2 k3
  have α0 : 0 ≤ α := by rw [hα]; exact (Real.exp_pos _).le
  obtain ⟨q, hq⟩ : ∃ q, q = w.2 + b := ⟨_, rfl⟩
  have F1 : ‖F q - α • q‖ ≤ 2 * cap h ω.1 * ‖q‖ := by rw [hF, hα]; exact (balanced_facts hγ h0 ω.1 q).2
  obtain ⟨c0, c1⟩ := cap_range h ω.1
  have h2 : h ^ 2 ≤ 1 := by nlinarith
  have W0 : 0 ≤ ‖H‖ * ‖w‖ := by positivity
  have qn : ‖q‖ ≤ (1 + ‖H‖) * ‖w‖ := by
    rw [hq, hb]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    have t := norm_add_le ((h / 2) • H w.1) ((h ^ 2 / 4) • H w.2)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ h / 2), Real.norm_of_nonneg (by positivity : 0 ≤ h ^ 2 / 4)] at t
    have t1 : h / 2 * ‖H w.1‖ ≤ 1 / 2 * (‖H‖ * ‖w‖) := mul_le_mul (by linarith) n3 (norm_nonneg _) (by norm_num)
    have t2 : h ^ 2 / 4 * ‖H w.2‖ ≤ 1 / 4 * (‖H‖ * ‖w‖) := mul_le_mul (by linarith) n4 (norm_nonneg _) (by norm_num)
    linarith
  have D : F q + b - (w.2 + h • (-(γ • w.2) - H w.1)) =
      (F q - α • q) + (α - 1 + γ * h) • w.2 + (((1 - α) * h / 2) • H w.1 + (-((1 + α) * h ^ 2 / 4)) • H w.2) := by
    obtain ⟨y, hy⟩ : ∃ y, y = F q := ⟨_, rfl⟩
    rw [← hy, hq, hb]; module
  rw [← hw]
  rw [← hq] at e1 e2
  refine near_state hγ h0.le h1 c0 ?_ ?_
  · rw [e2, D]
    refine norm_add₃_le.trans ?_
    have t := norm_add_le (((1 - α) * h / 2) • H w.1) ((-((1 + α) * h ^ 2 / 4)) • H w.2)
    rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ (1 - α) * h / 2),
      Real.norm_of_nonneg (by positivity : 0 ≤ (1 + α) * h ^ 2 / 4)] at t
    rw [norm_smul, Real.norm_of_nonneg k0]
    have q1 : 2 * cap h ω.1 * ‖q‖ ≤ 2 * cap h ω.1 * ((1 + ‖H‖) * ‖w‖) := mul_le_mul_of_nonneg_left qn (by positivity)
    have q2 : (α - 1 + γ * h) * ‖w.2‖ ≤ (γ * h) ^ 2 / 2 * ‖w‖ := mul_le_mul k1 n2 (norm_nonneg _) (by positivity)
    have q3 : (1 - α) * h / 2 * ‖H w.1‖ ≤ γ * h * h / 2 * (‖H‖ * ‖w‖) := by
      refine mul_le_mul ?_ n3 (norm_nonneg _) (by positivity)
      have := mul_le_mul_of_nonneg_right k3 h0.le
      linarith
    have q4 : (1 + α) * h ^ 2 / 4 * ‖H w.2‖ ≤ h ^ 2 / 2 * (‖H‖ * ‖w‖) := by
      refine mul_le_mul ?_ n4 (norm_nonneg _) (by positivity)
      have := mul_le_mul_of_nonneg_right (by linarith : 1 + α ≤ 2) (sq_nonneg h)
      linarith
    have r : rate H γ * (h ^ 2 + cap h ω.1) * ‖w‖ = 2 * cap h ω.1 * ((1 + ‖H‖) * ‖w‖) + (γ * h) ^ 2 / 2 * ‖w‖ +
        (γ * h * h / 2 * (‖H‖ * ‖w‖) + h ^ 2 / 2 * (‖H‖ * ‖w‖)) +
        ((γ ^ 2 + γ * ‖H‖ + ‖H‖) * cap h ω.1 + (2 * (1 + ‖H‖) + γ ^ 2 / 2 + γ * ‖H‖ / 2 + ‖H‖ / 2) * h ^ 2) * ‖w‖ := by unfold rate; ring
    have r0 : 0 ≤ ((γ ^ 2 + γ * ‖H‖ + ‖H‖) * cap h ω.1 + (2 * (1 + ‖H‖) + γ ^ 2 / 2 + γ * ‖H‖ / 2 + ‖H‖ / 2) * h ^ 2) * ‖w‖ := by positivity
    linarith
  · rw [e1, e2]
    have X : w.1 + (h / 2) • w.2 + (h / 2) • (F q + b) - (w.1 + h • w.2) =
        (h / 2) • (F q + b - (w.2 + h • (-(γ • w.2) - H w.1))) + (-(h ^ 2 / 2 * γ)) • w.2 + (-(h ^ 2 / 2)) • H w.1 := by module
    rw [X]
    refine norm_add₃_le.trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ h / 2), norm_neg, norm_neg,
      Real.norm_of_nonneg (by positivity : 0 ≤ h ^ 2 / 2 * γ), Real.norm_of_nonneg (by positivity : 0 ≤ h ^ 2 / 2)]
    have q1 := mul_le_mul_of_nonneg_left n2 (by positivity : 0 ≤ h ^ 2 / 2 * γ)
    have q2 := mul_le_mul_of_nonneg_left n3 (by positivity : 0 ≤ h ^ 2 / 2)
    have q3 : 0 ≤ h ^ 2 / 2 * γ * ‖w‖ := by positivity
    have q4 : 0 ≤ h ^ 2 / 2 * (‖H‖ * ‖w‖) := by positivity
    linarith

end damping

end RTS.OtherKicks
