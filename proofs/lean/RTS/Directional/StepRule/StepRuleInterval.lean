import RTS.Directional.StepRule.MeasuredStepRule
import RTS.Dynamics.GaussianPlane.RefreshedCosineLaw
import RTS.Dynamics.PolarGaussian.TanhBijection

/-!
# The step rule selects an interval of steps (paper: text after `thm:step-rule`)

The algorithm measures the largest eigenvalues at `h = 1`: `μ a` for the mean of the two half estimates of a batch `a`, and `lam b` for one half
estimate. The two conditions of `AlgoRule.rule` then read `h² E μ ≤ 0.4` and `E (h² lam - 3/2)₊ ≤ 0.41 tanh (γ h / 2)`. If they hold at a step,
they hold at every smaller one, and they hold for all small steps. So the largest admissible step exists and bisection finds it.
-/

open Finset Real Filter Topology

namespace RTS.AlgoRuleStep

variable {A B : Type*} [Fintype A] [Fintype B] {r μ : A → ℝ} {p lam : B → ℝ} {γ : ℝ}

/-- The two conditions at the step `h`. -/
def Ok (r μ : A → ℝ) (p lam : B → ℝ) (γ h : ℝ) : Prop :=
  ∑ a, r a * (h ^ 2 * μ a) ≤ 0.4 ∧ ∑ b, p b * max (h ^ 2 * lam b - 3 / 2) 0 ≤ 0.41 * tanh (γ * h / 2)

/-- `tanh` grows at most linearly: `tanh (c u) ≥ c tanh u` for `0 ≤ c ≤ 1` and `u ≥ 0`. -/
theorem tanh_scale {c u : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (hu : 0 ≤ u) : c * tanh u ≤ tanh (c * u) := by
  have h : ConcaveOn ℝ (Set.Ici 0) tanh := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) continuous_tanh.continuousOn
      (fun z _ => (RadialLaw.hasDerivAt_tanh z).differentiableAt.differentiableWithinAt) ?_
    intro x hx y hy hxy
    rw [interior_Ici] at hx hy
    rw [(RadialLaw.hasDerivAt_tanh x).deriv, (RadialLaw.hasDerivAt_tanh y).deriv]
    have a := cosh_le_cosh.mpr (by rw [abs_of_pos hx, abs_of_pos hy]; exact hxy : |x| ≤ |y|)
    have := cosh_pos x
    gcongr
  have k := h.2 (Set.mem_Ici.mpr hu) (Set.mem_Ici.mpr le_rfl) c0 (sub_nonneg.mpr c1) (by ring)
  simpa using k

/-- The conditions pass to smaller steps. -/
theorem mono (r0 : ∀ a, 0 ≤ r a) (m0 : ∀ a, 0 ≤ μ a) (p0 : ∀ b, 0 ≤ p b) (l0 : ∀ b, 0 ≤ lam b) (hγ : 0 < γ) {h h' : ℝ} (h0 : 0 < h') (hh : h' ≤ h) (ok : Ok r μ p lam γ h) :
    Ok r μ p lam γ h' := by
  have hp : 0 < h := h0.trans_le hh
  obtain ⟨c, hc⟩ : ∃ c, c = h' / h := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have c1 : c ≤ 1 := by rw [hc]; exact (div_le_one hp).mpr hh
  have e : h' = c * h := by rw [hc]; field_simp
  have sq : h' ^ 2 ≤ h ^ 2 := by gcongr
  refine ⟨(sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sq (m0 b)) (r0 b)).trans ok.1, ?_⟩
  have a : ∀ b, max (h' ^ 2 * lam b - 3 / 2) 0 ≤ c * max (h ^ 2 * lam b - 3 / 2) 0 := fun b => by
    refine max_le ?_ (mul_nonneg c0 (le_max_right _ _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) c0)
    have k : h' ^ 2 * lam b ≤ c * (h ^ 2 * lam b) := by
      rw [e, mul_pow]
      have : 0 ≤ h ^ 2 * lam b := mul_nonneg (sq_nonneg _) (l0 b)
      nlinarith [mul_nonneg c0 (sub_nonneg.mpr c1)]
    linarith
  calc _ ≤ ∑ b, p b * (c * max (h ^ 2 * lam b - 3 / 2) 0) := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (a b) (p0 b)
    _ = c * ∑ b, p b * max (h ^ 2 * lam b - 3 / 2) 0 := by rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
    _ ≤ c * (0.41 * tanh (γ * h / 2)) := mul_le_mul_of_nonneg_left ok.2 c0
    _ = 0.41 * (c * tanh (γ * h / 2)) := by ring
    _ ≤ 0.41 * tanh (c * (γ * h / 2)) := by
      have := tanh_scale c0 c1 (by positivity : 0 ≤ γ * h / 2)
      gcongr
    _ = _ := by rw [e]; ring_nf

/-- The conditions hold for all small steps. -/
theorem small (hγ : 0 < γ) (r μ : A → ℝ) (p lam : B → ℝ) : ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → Ok r μ p lam γ h := by
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + ∑ b, |lam b| + ∑ a, |r a * μ a| := ⟨_, rfl⟩
  have s1 : 0 ≤ ∑ b, |lam b| := sum_nonneg fun _ _ => abs_nonneg _
  have s2 : 0 ≤ ∑ a, |r a * μ a| := sum_nonneg fun _ _ => abs_nonneg _
  have M1 : 1 ≤ M := by linarith
  refine ⟨√(0.4 / M), Real.sqrt_pos.mpr (by positivity), fun h h0 h1 => ?_⟩
  have q : h ^ 2 * M ≤ 0.4 := by
    have : h ^ 2 ≤ 0.4 / M := by
      have := pow_le_pow_left₀ h0.le h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rwa [le_div_iff₀ (by linarith)] at this
  constructor
  · calc ∑ a, r a * (h ^ 2 * μ a) = h ^ 2 * ∑ a, r a * μ a := by rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
      _ ≤ h ^ 2 * M := by
        have : ∑ a, r a * μ a ≤ ∑ a, |r a * μ a| := sum_le_sum fun a _ => le_abs_self _
        gcongr; linarith
      _ ≤ _ := q
  · have z : ∀ b, max (h ^ 2 * lam b - 3 / 2) 0 = 0 := fun b => by
      refine max_eq_right ?_
      have k : lam b ≤ M := by
        have := single_le_sum (f := fun b => |lam b|) (fun b _ => abs_nonneg _) (mem_univ b)
        have := le_abs_self (lam b)
        linarith
      have := mul_le_mul_of_nonneg_left k (sq_nonneg h)
      linarith
    simp only [z, mul_zero, sum_const_zero]
    have : 0 ≤ tanh (γ * h / 2) := by rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_nonneg_iff.mpr (by positivity)) (cosh_pos _).le
    positivity

/-- If the noise is not zero, the admissible steps form an interval `(0, h_max]`. -/
theorem interval (r0 : ∀ a, 0 ≤ r a) (m0 : ∀ a, 0 ≤ μ a) (p0 : ∀ b, 0 ≤ p b) (l0 : ∀ b, 0 ≤ lam b) (hγ : 0 < γ)
    (pos : 0 < ∑ a, r a * μ a) : ∃ hmax, 0 < hmax ∧ ∀ h, 0 < h → (Ok r μ p lam γ h ↔ h ≤ hmax) := by
  obtain ⟨h₀, h00, hs⟩ := small hγ r μ p lam
  let S : Set ℝ := {h | 0 < h ∧ Ok r μ p lam γ h}
  have ne : S.Nonempty := ⟨h₀, h00, hs h₀ h00 le_rfl⟩
  have up : ∀ h ∈ S, h ≤ √(0.4 / ∑ a, r a * μ a) := fun h hh => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ pos, mul_sum]
    refine le_trans (le_of_eq (sum_congr rfl fun a _ => ?_)) hh.2.1
    ring
  have bdd : BddAbove S := ⟨_, up⟩
  have cont : IsClosed {h : ℝ | Ok r μ p lam γ h} := by
    have a : IsClosed {h : ℝ | ∑ a, r a * (h ^ 2 * μ a) ≤ 0.4} := isClosed_le (by fun_prop) continuous_const
    have b : IsClosed {h : ℝ | ∑ b, p b * max (h ^ 2 * lam b - 3 / 2) 0 ≤ 0.41 * tanh (γ * h / 2)} :=
      isClosed_le (by fun_prop) (continuous_const.mul (continuous_tanh.comp (by fun_prop)))
    exact a.inter b
  have spos : 0 < sSup S := h00.trans_le (le_csSup bdd ⟨h00, hs h₀ h00 le_rfl⟩)
  have sub : S ⊆ {h : ℝ | Ok r μ p lam γ h} := fun h hh => hh.2
  have sup : Ok r μ p lam γ (sSup S) := cont.closure_subset_iff.mpr sub (csSup_mem_closure ne bdd)
  exact ⟨sSup S, spos, fun h h0 => ⟨fun ok => le_csSup bdd ⟨h0, ok⟩, fun le => mono r0 m0 p0 l0 hγ h0 le sup⟩⟩

end RTS.AlgoRuleStep
