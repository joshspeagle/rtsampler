import RTS.LargeData.AllTimes.LongLangevinDefinitions
import RTS.Langevin.GeneralTargets.LangevinBatchExamples
/-!
# Which targets are strongly log-concave (paper: `thm:long-langevin`)

* `of_hess`: if the Hessian of the potential satisfies `m |v|² ≤ v · H v` at every point, the target satisfies the hypothesis `CTar` of the
  theorems about long runs. The upper bound `M` is the Lipschitz constant of the score.
* `gauss_ctar`: the standard normal law, `m = M = 1`. Every positive friction is enough (`thr_self`).
* `log_ctar`: the posterior of logistic regression with a normal prior of precision `p`, `m = p` and `M = p + Λ/4`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.LngEx
open Sampler GelScore LngDefs RateExample

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {s : E → E} {U : E → ℝ} {m M : ℝ}

/-- The two-sided condition of the mixing theorems is the same condition: `⟪a - m d, M d - a⟫ = ((M - m)/2)² |d|² - |a - (M + m)/2 d|²`. -/
theorem of_tgt (T : Tar U s M) (h : RateTarget.Tgt s m M) : CTar U s m M where
  toTar := T
  m0 := h.m0
  mM := h.mM
  conv x y := by
    have a := h.two x y
    have mM := h.mM
    refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) (norm_nonneg _))
    obtain ⟨d, hd⟩ : ∃ d, d = x - y := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = s y - s x := ⟨_, rfl⟩
    rw [← hd, ← hb] at a
    rw [← hd, show s x - s y = -b by rw [hb]; abel]
    have e : ‖-b + ((M + m) / 2) • d‖ ^ 2 = ((M - m) / 2 * ‖d‖) ^ 2 - ⟪b - m • d, M • d - b⟫ := by
      rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_neg_left,
        inner_neg_right, RCLike.conj_to_real]
      rw [real_inner_comm b d]
      ring
    rw [e]; linarith

/-- The Hessian of the potential is symmetric. -/
theorem hess_sym (T : Tar U s M) (x a c : E) : ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫ := by
  have h1 : ∀ y, HasFDerivAt U (-(innerSL ℝ (s y))) y := fun y =>
    (T.grad y).hasFDerivAt.congr_fderiv (by ext w; simp)
  have h2 : HasFDerivAt (fun y => -(innerSL ℝ (s y))) (-((innerSL ℝ).comp (fderiv ℝ s x))) x :=
    (((innerSL ℝ).hasFDerivAt).comp x ((T.C1.differentiable one_ne_zero x).hasFDerivAt)).neg
  have k : -⟪fderiv ℝ s x a, c⟫ = -⟪fderiv ℝ s x c, a⟫ := second_derivative_symmetric h1 h2 a c
  rw [neg_inj.mp k, real_inner_comm]

/-- The derivative of the score is bounded by the Lipschitz constant. -/
theorem hess_hi (T : Tar U s M) (x v : E) : ⟪-(fderiv ℝ s x v), v⟫ ≤ M * ‖v‖ ^ 2 := by
  have l : LipschitzWith ⟨M, T.M0.le⟩ s := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm]; exact T.lip x y
  have n : ‖fderiv ℝ s x‖ ≤ M := norm_fderiv_le_of_lipschitz ℝ l
  calc ⟪-(fderiv ℝ s x v), v⟫ ≤ ‖-(fderiv ℝ s x v)‖ * ‖v‖ := real_inner_le_norm _ _
    _ = ‖fderiv ℝ s x v‖ * ‖v‖ := by rw [norm_neg]
    _ ≤ (‖fderiv ℝ s x‖ * ‖v‖) * ‖v‖ := by gcongr; exact (fderiv ℝ s x).le_opNorm v
    _ ≤ (M * ‖v‖) * ‖v‖ := by gcongr
    _ = _ := by ring

/-- **The condition of the paper.** The score `s = -∇U` has the Lipschitz constant `M`, and the Hessian `-Ds` of the potential satisfies
`m |v|² ≤ v · (-Ds(x)) v` for all `x` and `v`. -/
theorem of_hess (T : Tar U s M) (m0 : 0 < m) (mM : m ≤ M) (lo : ∀ x v, m * ‖v‖ ^ 2 ≤ ⟪-(fderiv ℝ s x v), v⟫) : CTar U s m M :=
  of_tgt T (RateTarget.tgt_of_hessian (H := fun x => -(fderiv ℝ s x)) m0 mM
    (fun x => by rw [neg_neg]; exact (T.C1.differentiable one_ne_zero x).hasFDerivAt)
    (fun x u v => by simp only [_root_.neg_apply, inner_neg_left, inner_neg_right, hess_sym T]) lo fun x v => hess_hi T x v)

/-- **The standard normal law** satisfies the hypothesis with `m = M = 1`. -/
theorem gauss_ctar : CTar (fun x : E => ‖x‖ ^ 2 / 2) (fun x => -x) 1 1 where
  toTar := gauss_tar
  m0 := one_pos
  mM := le_rfl
  conv x y := by
    have : -x - -y + ((1 + 1) / 2 : ℝ) • (x - y) = 0 := by module
    rw [this]; simp

/-- For `m = M` the condition on the friction is `γ ≥ 0`. -/
theorem thr_self (m0 : 0 < m) : thr m m = 0 := by
  rw [thr, div_self m0.ne', sub_self, Real.zero_rpow (by norm_num), max_self, mul_zero]

theorem thr_nonneg (m0 : 0 < m) (mM : m ≤ M) : 0 ≤ thr m M := by
  have : 0 ≤ M / m - 1 := by rw [sub_nonneg, le_div_iff₀ m0]; linarith
  unfold thr
  positivity

variable {ι : Type*} [Fintype ι]

/-- **Logistic regression with a normal prior.** The prior has the mean `μ₀` and the precision `p`. The vector `b i` is the row `i` of the design
matrix times the sign of its label, and `Λ` is an upper bound for the eigenvalues of `∑ i, b i (b i)ᵀ`. The hypothesis holds with `m = p` and
`M = p + Λ/4`. -/
theorem log_ctar {p Λ : ℝ} (p0 : 0 < p) (μ₀ : E) (b : ι → E) (hΛ : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) (Λ0 : 0 ≤ Λ) :
    CTar (pot p μ₀ b) (scr p μ₀ b) p (p + Λ / 4) :=
  of_tgt (GelEx.logTar p0 μ₀ b hΛ Λ0) (tgt p0 μ₀ b hΛ Λ0)

end RTS.LngEx
