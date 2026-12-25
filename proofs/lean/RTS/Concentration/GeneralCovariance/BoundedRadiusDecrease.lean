import RTS.Concentration.GeneralCovariance.CovCoreDecrease

/-!
# The decrease of a bounded function at bounded radii with the printed weight
(paper on constant-speed samplers, online appendix, `lem:s-bounded-radius`)

`V(R, Q) = -(R - Q²) e^{-R} + ε Q (R - 1) e^{-2R}` with `ε = γ_n / (5 + γ²/2)`, where `γ = γ_n + Γ`, and `D(R, Q) = γ_n Q² e^{-R} + (ε/2) (R - 1)² e^{-2R}`. These are
`DstarFlow.Vb` and `DstarFlow.Db`. The function is cut off at the radius `R = M₂` with any smooth nondecreasing `χ` that is zero on `(-∞, 0]` and one on `[1, ∞)`.

* `value_le`: `|V| ≤ 2` where `Q² ≤ R`.
* `along_flow`: `V` falls at least at the rate `D` along the flow `R' = 2 Q`, `Q' = 1 - (R - Q²) - g Q` for every friction `g` in `[γ_n, γ]`.
* `one_step`: over one noisy step the cut-off function rises by at most `C h + C' h/D` everywhere, and for `R < M₂ - 1` it falls by `h D(z)` up to `C h² + C' h/D`.
-/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.BoundedRadiusDecrease

open Sampler NoisyStep StepMoments DstarState DstarFlow CoordDrift StepUNoise StepUCore

/-- The weight of the cross term, `ε = γ_n / (5 + γ²/2)` with `γ = γ_n + Γ`. -/
noncomputable def cross (γn Γ : ℝ) : ℝ := γn / (5 + (γn + Γ) ^ 2 / 2)

theorem cross_ok {γn Γ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) :
    0 < cross γn Γ ∧ cross γn Γ ≤ 1 / 3 ∧ cross γn Γ * (5 + (γn + Γ) ^ 2 / 2) ≤ γn := by
  have p : 0 < 5 + (γn + Γ) ^ 2 / 2 := by positivity
  refine ⟨by unfold cross; positivity, ?_, by unfold cross; rw [div_mul_cancel₀ _ p.ne']⟩
  unfold cross
  rw [div_le_iff₀ p]
  nlinarith [sq_nonneg (γn - 3), mul_nonneg hγ.le hΓ, sq_nonneg Γ]

/-- `|V| ≤ 2` at every state. -/
theorem value_le {e : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 1) {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) : |Vb e z| ≤ 2 := by
  have h := DstarGlue.Vc_bdd (M₂ := z.1 + 1) e0 hz
  rw [Vc_eq (show z.1 ≤ z.1 + 1 - 1 by linarith)] at h
  linarith

/-- **The decrease along the flow** with the printed `ε = γ_n/(5 + γ²/2)`, `γ = γ_n + Γ`, for every friction `γ_n + g` between `γ_n` and `γ`. -/
theorem along_flow {γn Γ g : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (g0 : 0 ≤ g) (g1 : g ≤ Γ) {R Q : ℝ} (hR : 0 ≤ R) :
    fderiv ℝ (Vb (cross γn Γ)) (R, Q) (2 * Q, 1 - (R - Q ^ 2) - (γn + g) * Q) ≤ -Db γn (cross γn Γ) (R, Q) :=
  have H := cross_ok hγ hΓ
  flow_decr hγ H.1 H.2.2 g0 g1 hR

/-- **A smooth cut-off**: nondecreasing, zero on `(-∞, 0]` and one on `[1, ∞)`. -/
structure Cut (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 χ
  mono : Monotone χ
  zero : ∀ t ≤ 0, χ t = 0
  one : ∀ t, 1 ≤ t → χ t = 1

/-- Such functions exist. -/
theorem cut_smooth : Cut smoothTransition where
  smooth := smoothTransition.contDiff
  mono := by
    refine monotone_iff_forall_lt.mpr fun a b hab => ?_
    rcases le_or_gt a 0 with ha | ha
    · rw [smoothTransition.zero_of_nonpos ha]; exact smoothTransition.nonneg b
    · have b0 : 0 < b := ha.trans hab
      have hd : ∀ t : ℝ, 0 < expNegInvGlue t + expNegInvGlue (1 - t) := smoothTransition.pos_denom
      have m : Monotone expNegInvGlue := by
        intro s t hst
        rcases le_or_gt s 0 with hs | hs
        · rw [expNegInvGlue.zero_of_nonpos hs]; exact expNegInvGlue.nonneg t
        · have ht : 0 < t := hs.trans_le hst
          simp only [expNegInvGlue, not_le.mpr hs, not_le.mpr ht, ite_false]
          exact exp_le_exp.mpr (neg_le_neg (inv_anti₀ hs hst))
      have m1 := m hab.le
      have m2 := m (by linarith : 1 - b ≤ 1 - a)
      have n1 := expNegInvGlue.nonneg a
      have n2 := expNegInvGlue.nonneg (1 - b)
      unfold smoothTransition
      rw [div_le_div_iff₀ (hd a) (hd b)]
      have := mul_le_mul m1 m2 n2 (expNegInvGlue.nonneg b)
      linarith
  zero := fun _ h => smoothTransition.zero_of_nonpos h
  one := fun _ h => smoothTransition.one_of_one_le h

/-- `V_c = χ(M₂ - R) V`. -/
noncomputable def cutV (χ : ℝ → ℝ) (e M₂ : ℝ) (z : ℝ × ℝ) : ℝ := χ (M₂ - z.1) * Vb e z

theorem cutV_smooth {χ : ℝ → ℝ} (hχ : Cut χ) (e M₂ : ℝ) : ContDiff ℝ 2 (cutV χ e M₂) := by
  have h1 : ContDiff ℝ 2 fun z : ℝ × ℝ => χ (M₂ - z.1) := hχ.smooth.comp (by fun_prop : ContDiff ℝ 2 fun z : ℝ × ℝ => M₂ - z.1)
  exact h1.mul (contDiff_Vb e)

theorem cutV_eq {χ : ℝ → ℝ} (hχ : Cut χ) {e M₂ : ℝ} {z : ℝ × ℝ} (h : z.1 ≤ M₂ - 1) : cutV χ e M₂ z = Vb e z := by
  rw [cutV, hχ.one _ (by linarith), one_mul]

theorem cutV_zero {χ : ℝ → ℝ} (hχ : Cut χ) {e M₂ : ℝ} {z : ℝ × ℝ} (h : M₂ ≤ z.1) : cutV χ e M₂ z = 0 := by
  rw [cutV, hχ.zero _ (by linarith), zero_mul]

theorem cutV_le {χ : ℝ → ℝ} (hχ : Cut χ) {e M₂ : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 1) {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) :
    |cutV χ e M₂ z| ≤ 2 := by
  have h0 : 0 ≤ χ (M₂ - z.1) := by
    rw [← hχ.zero (min (M₂ - z.1) 0) (min_le_right _ _)]; exact hχ.mono (min_le_left _ _)
  have h1 : χ (M₂ - z.1) ≤ 1 := by
    rw [← hχ.one (max (M₂ - z.1) 1) (le_max_right _ _)]; exact hχ.mono (le_max_left _ _)
  rw [cutV, abs_mul, abs_of_nonneg h0]
  calc χ (M₂ - z.1) * |Vb e z| ≤ 1 * 2 := mul_le_mul h1 (value_le e0 e1 hz) (abs_nonneg _) zero_le_one
    _ = 2 := one_mul _

/-- **One noisy step** with the printed `ε` and any cut-off. The numbers `C` and `h₁` depend on `γ_n`, `Γ`, `M₂` and `χ` only, and `C'` also depends on the bound `c'` of
the noise matrix. -/
theorem one_step {γn Γ M₂ : ℝ} {χ : ℝ → ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (hM₂ : 0 ≤ M₂) (hχ : Cut χ) :
    ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧ ∀ c' : ℝ, ∃ C', 0 ≤ C' ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Ns K c' d → h ≤ h₁ → ∀ s : E × Dir E,
      ∫ ω, cutV χ (cross γn Γ) M₂ (obs (stepK h σ d κ ν K (s, ω))) ∂NL E ≤
        cutV χ (cross γn Γ) M₂ (obs s) + C * h + C' * (h / d ^ 2) ∧
      ((obs s).1 < M₂ - 1 → ∫ ω, cutV χ (cross γn Γ) M₂ (obs (stepK h σ d κ ν K (s, ω))) ∂NL E ≤
        cutV χ (cross γn Γ) M₂ (obs s) - h * Db γn (cross γn Γ) (obs s) + C * h ^ 2 + C' * (h / d ^ 2)) := by
  obtain ⟨e0, -, e2⟩ := cross_ok hγ hΓ
  obtain ⟨C, h₁, C0, h10, h11, H⟩ := core_gen hγ hΓ hM₂ (cutV_smooth hχ (cross γn Γ) M₂) fun z hz => cutV_zero hχ hz
  refine ⟨2 * C, h₁, by positivity, h10, h11, fun c' => ?_⟩
  obtain ⟨C', C'0, H⟩ := H c'
  refine ⟨C', C'0, fun E _ _ _ _ _ K h σ d κ ν P NK hh s => ?_⟩
  obtain ⟨F, G⟩ := H E K h σ d κ ν P NK hh s
  have h0 := P.par.h0
  have h1 : h ≤ 1 := hh.trans h11
  have h2 : C * h ^ 2 ≤ C * h := mul_le_mul_of_nonneg_left (by nlinarith) C0
  have h3 : 0 ≤ C * h ^ 2 := by positivity
  constructor
  · have k := mul_le_mul_of_nonneg_left ((le_abs_self _).trans G) h0.le
    linarith
  · intro hc
    obtain ⟨g0, g1, -⟩ := gr_spec P
    have R0 : 0 ≤ (obs s).1 := (sq_nonneg _).trans (obs_le s)
    have ne : ∀ᶠ y : ℝ × ℝ in 𝓝 (obs s), y.1 < M₂ - 1 := (continuous_fst.tendsto (obs s)).eventually (gt_mem_nhds hc)
    have ev : cutV χ (cross γn Γ) M₂ =ᶠ[𝓝 (obs s)] Vb (cross γn Γ) := by filter_upwards [ne] with y hy using cutV_eq hχ hy.le
    have k1 : fderiv ℝ (cutV χ (cross γn Γ) M₂) (obs s) (wf (γn + gr h d ν) (obs s)) ≤ -Db γn (cross γn Γ) (obs s) := by
      rw [ev.fderiv_eq]; exact flow_decr hγ e0 e2 g0 g1 R0
    have k2 := mul_le_mul_of_nonneg_left k1 h0.le
    linarith

end RTS.BoundedRadiusDecrease
