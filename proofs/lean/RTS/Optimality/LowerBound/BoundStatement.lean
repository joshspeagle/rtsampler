import RTS.Optimality.LowerBound.BoundValueClass
import RTS.Optimality.LowerBound.BoundTypicalInformation

/-!
# The information bound for averages on targets of class (b), for each large number of data (paper: `thm:info`)

The target belongs to class (b), the errors of the scores of single data are Gaussian with covariance `σ₁² I`, `f(x)` is a function of the class
`𝒮`, and `𝒱(f)` is the number of `prop:two-sided`, the supremum of `Cov_π (f, u)² / E_π |∇u|²` (`DuoValue.value`).

* Part (i), the value of the bound: `InfoValue.Target.V_value` and `InfoValue.Target.value_solution`.
* `points_follow` is part (ii): methods whose points follow the target. The condition concerns the run at the target `π` itself.
* `any_points` is part (iii): every method that uses at most `n` data.

The general forms, for every target and for errors whose covariance depends on the position, are in `InfoTypical` and `InfoMain`. The module
`InfoSharp` shows that the bound in part (ii) is attained and that the hypotheses can hold, and `InfoFree` finds the best points on the line.
The main text states the theorem for sequences of methods, without the numbers `c`, `p` and `n₀`. That form is in `InfoLimit`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.InfoTheorem

open InfoOracle InfoTilt InfoDirection InfoValue InfoMain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {L ψ f : E → ℝ} {s : E → E} {σ₁ : ℝ}

/-- **The information bound for averages, for methods whose points follow the target** (`thm:info`(ii)). For every `η > 0` and `K ≥ 0` there are a
smooth function `ψ` with compact support and numbers `c`, `p`, `n₀ > 0` such that the following holds for every `n ≥ n₀`, every `κ` in `[0, K]` and
every method. If `∑ b_k |∇ψ(x_k)|² > (1 + κ) n E_π |∇ψ|²` has probability at most `p` in the run at the target `π`, then the mean squared error of the
method as an estimate of `E_{π_ε} f` is at least `(1 - η) / (1 + κ) · σ₁² 𝒱(f) / n` for some `ε` with `|ε| ≤ c / √n`. -/
theorem points_follow.{v} (T : Target L s) (hf : Pos f) (σ0 : 0 < σ₁) {η : ℝ} (hη : 0 < η) {K : ℝ} (K0 : 0 ≤ K) :
    ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ ∃ cψ : ContDiff ℝ 1 ψ,
      ∃ c > 0, ∃ p > 0, ∃ n₀ > 0, ∀ n : ℝ, n₀ ≤ n → ∀ κ : ℝ, 0 ≤ κ → κ ≤ K → ∀ M : Method.{_, v} E,
      M.P {ω | ENNReal.ofReal ((1 + κ) * (n * ∫ x, ‖gradient ψ x‖ ^ 2 ∂volume.tilted fun x => -L x)) <
        M.used (scores (T.smooth.of_le (by simp)) cψ σ0) (fun x => ‖gradient ψ x‖ ^ 2) 0 ω} ≤ ENNReal.ofReal p →
      ∃ ε, |ε| ≤ c / √n ∧ ENNReal.ofReal ((1 - η) / (1 + κ) * (σ₁ ^ 2 * DuoValue.value L f / n)) ≤
        M.mse (scores (T.smooth.of_le (by simp)) cψ σ0) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) := by
  have := T.prob
  rcases (DuoValue.value_nonneg (U := L) (f := f)).eq_or_lt with z | z
  · refine ⟨0, contDiff_const, HasCompactSupport.zero, contDiff_const, 1, one_pos, 1, one_pos, 1, one_pos,
      fun n hn κ hκ _ M _ => ⟨0, ?_, ?_⟩⟩
    · rw [abs_zero]; positivity
    · rw [← z]; simp
  have pos : 0 < σ₁ ^ 2 * DuoValue.value L f := by positivity
  obtain ⟨ψ, cψ, sψ, -, c1, c, c0, p, p0, n₀, n0, h⟩ := information_bound_typical (T.smooth.of_le (by simp)) T.integrable
    ((T.mem hf).integrable one_le_two) (A := fun _ => σ₁ • (1 : E →L[ℝ] E)) continuous_const (fun _ => isUnit_iso σ0)
    (v := (1 - η) * (σ₁ ^ 2 * DuoValue.value L f)) (by
      rw [T.V_value hf σ0]
      exact (ENNReal.ofReal_lt_ofReal_iff pos).mpr (by nlinarith)) K0
  refine ⟨ψ, cψ, sψ, c1, c, c0, p, p0, n₀, n0, fun n hn κ hκ hK M hM => ?_⟩
  have G0 : 0 < σ₁⁻¹ ^ 2 := by positivity
  obtain ⟨ε, e1, e2⟩ := h n hn κ hκ hK M ((measure_mono fun ω hω => by
    rw [Set.mem_setOf_eq] at hω ⊢
    have k : M.used (scores (T.smooth.of_le (by simp)) c1 σ0) (info (fun _ => σ₁ • (1 : E →L[ℝ] E)) ψ) 0 ω ≤
        ENNReal.ofReal (σ₁⁻¹ ^ 2) * M.used (scores (T.smooth.of_le (by simp)) c1 σ0) (fun x => ‖gradient ψ x‖ ^ 2) 0 ω :=
      M.used_mono _ G0.le (fun x => (info_iso σ0 ψ x).le) 0 ω
    have k2 := hω.trans_le k
    simp only [info_iso σ0] at k2
    rw [integral_const_mul, show ∀ I : ℝ, (1 + κ) * (n * (σ₁⁻¹ ^ 2 * I)) = σ₁⁻¹ ^ 2 * ((1 + κ) * (n * I)) from fun I => by ring,
      ENNReal.ofReal_mul G0.le] at k2
    exact lt_of_mul_lt_mul_left' k2).trans hM)
  refine ⟨ε, e1, le_trans (le_of_eq ?_) e2⟩
  have np : 0 < n := n0.trans_le hn
  have k0 : 0 < 1 + κ := by linarith
  congr 1
  field_simp

/-- **The information bound for averages, for every method** (`thm:info`(iii)). Let `ψ` be smooth with compact support and `|∇ψ| ≤ 1`, and let
`η > 0`. There are `c`, `p`, `n₀ > 0` such that the following holds for every `n ≥ n₀` and every method. If the run at the target `π` uses more than `n`
data with probability at most `p`, then the mean squared error is at least `(1 - η) σ₁² Cov_π (f, ψ)² / n` for some `ε` with `|ε| ≤ c / √n`. -/
theorem any_points.{v} (cL : ContDiff ℝ 1 L) (iL : Integrable fun x => exp (-L x)) (cψ : ContDiff ℝ 1 ψ) (sψ : HasCompactSupport ψ)
    (hψ : ∀ x, ‖gradient ψ x‖ ≤ 1) (hf : Integrable f (volume.tilted fun x => -L x)) (σ0 : 0 < σ₁) {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∃ p > 0, ∃ n₀ > 0, ∀ n : ℝ, n₀ ≤ n → ∀ M : Method.{_, v} E,
      M.P {ω | ENNReal.ofReal n < M.used (scores cL cψ σ0) (fun _ => 1) 0 ω} ≤ ENNReal.ofReal p →
      ∃ ε, |ε| ≤ c / √n ∧ ENNReal.ofReal ((1 - η) * (σ₁ ^ 2 * cov[f, ψ; volume.tilted fun x => -L x] ^ 2 / n)) ≤
        M.mse (scores cL cψ σ0) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) := by
  rcases (sq_nonneg (cov[f, ψ; volume.tilted fun x => -L x])).eq_or_lt with z | z
  · refine ⟨1, one_pos, 1, one_pos, 1, one_pos, fun n hn M _ => ⟨0, ?_, ?_⟩⟩
    · rw [abs_zero]; positivity
    · rw [← z]; simp
  obtain ⟨c, c0, p, p0, n₀, n0, h⟩ := information_bound_free_typical cL iL cψ sψ hψ hf σ0
    (v := (1 - η) * cov[f, ψ; volume.tilted fun x => -L x] ^ 2) (by nlinarith)
  refine ⟨c, c0, p, p0, n₀, n0, fun n hn M hM => ?_⟩
  obtain ⟨ε, e1, e2⟩ := h n hn M hM
  refine ⟨ε, e1, le_trans (le_of_eq ?_) e2⟩
  congr 1; ring

end RTS.InfoTheorem
