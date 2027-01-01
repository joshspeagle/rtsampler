import RTS.Optimality.LowerBound.BoundOnePerturbation

/-!
# The constant of the information bound for posterior averages on every target (paper: `thm:info`)

The target `π ∝ exp (-L)` has a continuously differentiable potential, and `f` is integrable under `π`. For a smooth function `ψ` with compact
support let `π_ε ∝ exp (-L - ε ψ)`. A method (`InfoOracle.Method`) chooses points and batch sizes from its start and the earlier answers. The
answer to `(x, b)` is the mean of `b` scores of `π_ε` at `x` with Gaussian errors of covariance `Σ₁(x) = A(x) A(x)ᵀ` (`InfoDirection.oracle`, and
`scores` for `Σ₁ = σ₁² I`). The method estimates `E_{π_ε} f` from its start and all answers.

* `V A L f` is the value of the bound, the supremum of `Cov_π (f, ψ)² / E_π (∇ψ · Σ₁⁻¹ ∇ψ)`. `InfoValue.Target.V_iso` and
  `InfoGauss.V_gauss` compute it.

The module `InfoTypical` proves the bound, with a condition at the target `π` itself.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.InfoMain

open InfoOracle InfoTilt InfoDirection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section iso
variable {σ₁ : ℝ}

/-- A nonzero multiple of the identity as a unit. -/
noncomputable def isoUnit (σ0 : 0 < σ₁) : (E →L[ℝ] E)ˣ where
  val := σ₁ • 1
  inv := σ₁⁻¹ • 1
  val_inv := by rw [smul_mul_smul_comm, mul_inv_cancel₀ σ0.ne', one_smul, one_mul]
  inv_val := by rw [smul_mul_smul_comm, inv_mul_cancel₀ σ0.ne', one_smul, one_mul]

omit [FiniteDimensional ℝ E] in
theorem isUnit_iso (σ0 : 0 < σ₁) : IsUnit (σ₁ • (1 : E →L[ℝ] E)) := ⟨isoUnit σ0, rfl⟩

omit [FiniteDimensional ℝ E] in
theorem inverse_iso (σ0 : 0 < σ₁) : Ring.inverse (σ₁ • (1 : E →L[ℝ] E)) = σ₁⁻¹ • 1 := Ring.inverse_unit (isoUnit σ0)

theorem info_iso (σ0 : 0 < σ₁) (ψ : E → ℝ) (x : E) : info (fun _ => σ₁ • (1 : E →L[ℝ] E)) ψ x = σ₁⁻¹ ^ 2 * ‖gradient ψ x‖ ^ 2 := by
  rw [info, inverse_iso σ0]
  change ‖σ₁⁻¹ • gradient ψ x‖ ^ 2 = _
  rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]

variable [MeasurableSpace E] [BorelSpace E]

/-- **The oracle for isotropic errors.** At the parameter `ε` the answer to a question `(x, b)` is the mean of `b` scores of the target
`π_ε ∝ exp (-L - ε ψ)` at `x`, where the scores of single data have independent Gaussian errors with covariance `σ₁² I`. -/
noncomputable def scores {L ψ : E → ℝ} (cL : ContDiff ℝ 1 L) (cψ : ContDiff ℝ 1 ψ) (σ0 : 0 < σ₁) : Family E :=
  oracle cL cψ (A := fun _ => σ₁ • 1) continuous_const fun _ => isUnit_iso σ0

end iso

variable [MeasurableSpace E] [BorelSpace E] {L ψ f : E → ℝ} {A : E → E →L[ℝ] E}

/-- **The value of the information bound**: the supremum of `Cov_π (f, ψ)² / E_π (∇ψ · Σ₁⁻¹ ∇ψ)` over the smooth functions `ψ` with compact support
and `E_π (∇ψ · Σ₁⁻¹ ∇ψ) > 0`, where `Σ₁ = A Aᵀ`. It can be infinite. -/
noncomputable def V (A : E → E →L[ℝ] E) (L f : E → ℝ) : ℝ≥0∞ :=
  ⨆ (ψ : E → ℝ) (_ : ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ 0 < ∫ x, info A ψ x ∂volume.tilted fun x => -L x),
    ENNReal.ofReal (cov[f, ψ; volume.tilted fun x => -L x] ^ 2 / ∫ x, info A ψ x ∂volume.tilted fun x => -L x)

theorem V_of_isLUB {q : ℝ} (h : IsLUB {v | ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
    0 < ∫ x, info A ψ x ∂(volume.tilted fun x => -L x) ∧
    v = cov[f, ψ; volume.tilted fun x => -L x] ^ 2 / ∫ x, info A ψ x ∂volume.tilted fun x => -L x} q) : V A L f = ENNReal.ofReal q := by
  refine le_antisymm (iSup₂_le fun ψ hψ => ENNReal.ofReal_le_ofReal (h.1 ⟨ψ, hψ.1, hψ.2.1, hψ.2.2, rfl⟩)) (le_of_forall_lt fun c hc => ?_)
  have c1 : c ≠ ∞ := (hc.trans ENNReal.ofReal_lt_top).ne
  obtain ⟨v, ⟨ψ, cψ, sψ, J0, rfl⟩, h2⟩ := (lt_isLUB_iff h).mp ((ENNReal.lt_ofReal_iff_toReal_lt c1).mp hc)
  exact ((ENNReal.lt_ofReal_iff_toReal_lt c1).mpr h2).trans_le
    (le_iSup₂ (f := fun (ψ : E → ℝ) (_ : ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ 0 < ∫ x, info A ψ x ∂volume.tilted fun x => -L x) =>
      ENNReal.ofReal (cov[f, ψ; volume.tilted fun x => -L x] ^ 2 / ∫ x, info A ψ x ∂volume.tilted fun x => -L x)) ψ ⟨cψ, sψ, J0⟩)

/-- The information of one datum is a bounded function of the point, and integrable. -/
theorem int_info (cψ : ContDiff ℝ 1 ψ) (sψ : HasCompactSupport ψ) (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) (μ : Measure E)
    [IsFiniteMeasure μ] : Integrable (info A ψ) μ := by
  have c : Continuous (info A ψ) := ((continuous_inverse cA iA).clm_apply (continuous_gradient cψ)).norm.pow 2
  refine c.integrable_of_hasCompactSupport (sψ.mono' fun x hx => support_fderiv_subset ℝ ?_)
  refine fun z => hx ?_
  rw [info, gradient, show fderiv ℝ ψ x = 0 from z]; simp

end RTS.InfoMain
