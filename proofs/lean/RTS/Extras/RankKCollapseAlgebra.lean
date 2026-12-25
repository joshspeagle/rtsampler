import RTS.Dynamics.Step.ExactKick
import RTS.Dynamics.Flow.KickFieldDivergence

/-!
# Collapse under rank-`k` noise (paper: `prop:collapse`)
-/

open Real Module
open scoped RealInnerProductSpace

namespace RTS.Collapse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The kick along `g`, with rapidity `h |g|`. -/
noncomputable def kickBy (h : ℝ) (g u : E) : E := kick (h * ‖g‖) (‖g‖⁻¹ • g) u

/-- One DKD step whose kick direction is the score at the midpoint plus noise `w`, times `c`. -/
noncomputable def step (h c : ℝ) (s : E → E) (w : E) (z : E × E) : E × E :=
  let y := z.1 + (h / 2) • z.2
  let u' := kickBy h (c • (s y + w)) z.2
  (y + (h / 2) • u', u')

theorem kickBy_mem {V : Submodule ℝ E} {g u : E} (h : ℝ) (hg : g ∈ V) (hu : u ∈ V) :
    kickBy h g u ∈ V :=
  V.smul_mem _ (V.add_mem hu (V.smul_mem _ (V.smul_mem _ hg)))

/-- `prop:collapse`(i), discrete chain. The score is `s x = sd x + sn x` with `sd x ∈ V` and `sn`
unchanged by moves in `V`. If the null score vanishes and `u ∈ V`, then after any number of steps
with noise in `V` both still hold, and `x` has moved only within `V`. -/
theorem manifold_invariant {V : Submodule ℝ E} {s sd sn : E → E} (hs : ∀ x, s x = sd x + sn x)
    (hd : ∀ x, sd x ∈ V) (hn : ∀ x, ∀ v ∈ V, sn (x + v) = sn x) (h c : ℝ) {w : ℕ → E}
    (hw : ∀ k, w k ∈ V) {z : ℕ → E × E} (hz : ∀ k, z (k + 1) = step h c s (w k) (z k))
    (h0 : (z 0).2 ∈ V) (h1 : sn (z 0).1 = 0) (k : ℕ) :
    (z k).2 ∈ V ∧ sn (z k).1 = 0 ∧ (z k).1 - (z 0).1 ∈ V := by
  induction k with
  | zero => simp [h0, h1]
  | succ k ih =>
    obtain ⟨a, b, d⟩ := ih
    have e1 : (h / 2) • (z k).2 ∈ V := V.smul_mem _ a
    have e2 : s ((z k).1 + (h / 2) • (z k).2) ∈ V := by
      rw [hs, hn _ _ e1, b, add_zero]; exact hd _
    have e3 := kickBy_mem h (V.smul_mem c (V.add_mem e2 (hw k))) a
    have e4 := V.smul_mem (h / 2) e3
    rw [hz]
    refine ⟨e3, ?_, ?_⟩
    · change sn ((z k).1 + (h / 2) • (z k).2 + _) = 0
      rw [hn _ _ e4, hn _ _ e1, b]
    · change (z k).1 + (h / 2) • (z k).2 + _ - (z 0).1 ∈ V
      have := V.add_mem (V.add_mem d e1) e4
      convert this using 1; abel

/-- `prop:collapse`(ii): on the manifold the noise covariance `C = (D/k) P_V` has
`P_u C u = 0` and `u·C u = D/k`, so `tr (P_u C) = tr C - D/k`. -/
theorem noise_isotropic (V : Submodule ℝ E) [V.HasOrthogonalProjection] (b : ℝ) {u : E}
    (hu : ‖u‖ = 1) (hV : u ∈ V) :
    let Cu := b • V.starProjection u
    Cu - ⟪u, Cu⟫ • u = 0 ∧ ⟪u, Cu⟫ = b := by
  have e : V.starProjection u = u := Submodule.starProjection_eq_self_iff.mpr hV
  simp [e, inner_smul_right, hu]

/-- `prop:collapse`(ii): the flow with bending constant `c` on the `k`-dimensional sphere bundle
preserves `p^{(k - 1) c}`: the derivative of its logarithm cancels the divergence. -/
theorem power_invariant [FiniteDimensional ℝ E] (c : ℝ) (s : E) {u : E} (hu : ‖u‖ = 1) :
    (((finrank ℝ E : ℝ) - 1) * c) * ⟪u, s⟫ +
      LinearMap.trace ℝ E (c • dkickField s u : E →L[ℝ] E).toLinearMap = 0 := by
  have := flow_divergence_free c s hu
  rw [inner_smul_right] at this
  linarith

/-- `prop:collapse`(iii): raising a Gaussian density of variance `v` to the power
`(k - 1)/(D - 1)` gives variance `(D - 1)/(k - 1) v`. -/
theorem gaussian_power {D k v : ℝ} (hD : 1 < D) (hk : 1 < k) (hv : 0 < v) (x : ℝ) :
    exp (-x ^ 2 / (2 * v)) ^ ((k - 1) / (D - 1)) =
      exp (-x ^ 2 / (2 * ((D - 1) / (k - 1) * v))) := by
  have : 0 < D - 1 := by linarith
  have : 0 < k - 1 := by linarith
  rw [← exp_mul]; congr 1; field_simp

end RTS.Collapse
