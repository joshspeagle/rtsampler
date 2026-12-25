import RTS.Collapse.LowRankNoise.TransverseCollapse
import RTS.Basics.Analysis.RouthHurwitzCubic
import RTS.Basics.LinearChains.StableMatrices
import RTS.Basics.LinearChains.LinearChainLaw

/-!
# Second moments of one transverse mode (paper: `res:collapse`)

`mode_exact` writes the exact action of the generator on `X²`, `X U`, `U²` for a mode of a quadratic null potential
as a closed linear system plus two remainders, which carry the factors `c u·s` and `|P_{V^⊥} u|²`. The rest concerns
the closed system `m' = M m`: its solutions decay for `k > 3` (`decay`), converge to a multiple of `(1, 0, ω²)` for
`k = 3` (`marginal`), and for `k = 2` there is a growing solution (`growth`).
-/

open Real Matrix
open scoped RealInnerProductSpace

namespace RTS.AnisoMoments

/-- The matrix of the closed second-moment system for `(E X², E XU, E U²)`. -/
def mom (p q w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![0, 2, 0; -w ^ 2, -p, 1; 0, -2 * w ^ 2, -q]

theorem mom_mulVec (p q w : ℝ) (m : Fin 3 → ℝ) :
    mom p q w *ᵥ m = ![2 * m 1, m 2 - w ^ 2 * m 0 - p * m 1, -2 * w ^ 2 * m 1 - q * m 2] := by
  funext i
  fin_cases i <;> simp [mom, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The eigenvalues of the moment system are the roots of `Routh.poly`. -/
theorem mom_spectrum (p q w : ℝ) {z : ℂ} (hz : z ∈ spectrum ℂ ((mom p q w).map ((↑) : ℝ → ℂ))) :
    Routh.poly p q w z = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly] at hz
  rw [Matrix.det_fin_three] at hz
  simp [mom] at hz
  rw [Routh.poly]
  linear_combination hz

variable {γ w : ℝ}

/-- `res:collapse`: for `k > 3` every solution of the closed moment system decays exponentially. -/
theorem decay {k : ℝ} (hk : 3 < k) (hγ : 0 < γ) (hw : w ≠ 0) :
    ∃ ε > 0, ∃ C ≥ 0, ∀ m : ℝ → Fin 3 → ℝ,
      (∀ t, HasDerivAt m (mom ((k - 2) * γ) (2 * (k - 3) * γ) w *ᵥ m t) t) →
      ∀ t, 0 ≤ t → ‖m t‖ ≤ C * exp (-(ε * t)) * ‖m 0‖ :=
  StableFlow.ode_decay _ fun _ hz => Routh.decay hk hγ hw (mom_spectrum _ _ _ hz)

/-- For `k = 3` the quantity `E U² + ω² E X²` is constant along the closed moment system. -/
theorem energy {m : ℝ → Fin 3 → ℝ} (hm : ∀ t, HasDerivAt m (mom ((3 - 2) * γ) (2 * (3 - 3) * γ) w *ᵥ m t) t) (t : ℝ) :
    m t 2 + w ^ 2 * m t 0 = m 0 2 + w ^ 2 * m 0 0 := by
  have h : ∀ t, HasDerivAt (fun t => m t 2 + w ^ 2 * m t 0) 0 t := fun t => by
    have h1 := hasDerivAt_pi.mp (hm t)
    refine ((h1 2).add ((h1 0).const_mul (w ^ 2))).congr_deriv ?_
    rw [mom_mulVec]; simp; ring
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0

/-- `res:collapse`: for `k = 3` every solution converges to the constant solution `E₀ / (2 ω²) (1, 0, ω²)`, where
`E₀ = E U² + ω² E X²` at time zero. The second moments neither decay to zero nor grow. -/
theorem marginal (hγ : 0 < γ) (hw : w ≠ 0) :
    ∃ ε > 0, ∃ C ≥ 0, ∀ m : ℝ → Fin 3 → ℝ,
      (∀ t, HasDerivAt m (mom ((3 - 2) * γ) (2 * (3 - 3) * γ) w *ᵥ m t) t) → ∀ t, 0 ≤ t →
      let e := m 0 2 + w ^ 2 * m 0 0
      ‖(![m t 0 - e / (2 * w ^ 2), m t 1] : Fin 2 → ℝ)‖ ≤
        C * exp (-(ε * t)) * ‖(![m 0 0 - e / (2 * w ^ 2), m 0 1] : Fin 2 → ℝ)‖ ∧ m t 2 - e / 2 =
          -(w ^ 2 * (m t 0 - e / (2 * w ^ 2))) := by
  have w2 : 0 < w ^ 2 := by positivity
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; -2 * w ^ 2, -γ]
  have hA : ∀ z ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), z.re < 0 := fun z hz => by
    rw [LinearLaw.spectrum_two] at hz
    have ht : A.trace = -γ := by simp [A, Matrix.trace_fin_two]
    have hd : A.det = 4 * w ^ 2 := by simp [A, Matrix.det_fin_two]; ring
    rw [ht, hd] at hz
    by_cases h0 : z = 0
    · rw [h0] at hz
      have : ((4 * w ^ 2 : ℝ) : ℂ) = 0 := by simpa using hz
      exact absurd (Complex.ofReal_eq_zero.mp this) (by positivity)
    · refine (Routh.marginal hγ hw).2 z h0 ?_
      rw [Routh.poly]; push_cast at hz ⊢
      linear_combination z * hz
  obtain ⟨ε, e0, C, C0, H⟩ := StableFlow.ode_decay A hA
  refine ⟨ε, e0, C, C0, fun m hm t ht => ?_⟩
  intro e
  refine ⟨?_, ?_⟩
  · refine H (fun t => ![m t 0 - e / (2 * w ^ 2), m t 1]) (fun t => ?_) t ht
    have h1 := hasDerivAt_pi.mp (hm t)
    have h2 := energy hm t
    refine hasDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · refine ((h1 0).sub_const (e / (2 * w ^ 2))).congr_deriv ?_
      rw [mom_mulVec]; simp [A, Matrix.mulVec, dotProduct]
    · refine (h1 1).congr_deriv ?_
      rw [mom_mulVec]
      simp [A, Matrix.mulVec, dotProduct]
      have h3 : m t 2 = e - w ^ 2 * m t 0 := by linarith
      rw [h3]; field_simp; ring
  · have h2 := energy hm t
    have h3 : m t 2 = e - w ^ 2 * m t 0 := by linarith
    rw [h3]; field_simp; ring

/-- `res:collapse`: for `k = 2` the closed moment system has a growing solution `e^{μ t} m₀` whose initial value is
the matrix of second moments of a nondegenerate law. -/
theorem growth (hγ : 0 < γ) (hw : w ≠ 0) :
    ∃ μ > 0, ∃ m₀ : Fin 3 → ℝ, 0 < m₀ 0 ∧ 0 < m₀ 2 ∧ m₀ 1 ^ 2 < m₀ 0 * m₀ 2 ∧
      ∀ t, HasDerivAt (fun t : ℝ => exp (μ * t) • m₀)
        (mom ((2 - 2) * γ) (2 * (2 - 3) * γ) w *ᵥ (exp (μ * t) • m₀)) t := by
  have w2 : 0 < w ^ 2 := by positivity
  obtain ⟨μ, h0, hμ⟩ := Routh.growth hγ hw
  have hr : μ ^ 3 - 2 * γ * μ ^ 2 + 4 * w ^ 2 * μ - 4 * w ^ 2 * γ = 0 := by
    have : ((μ ^ 3 - 2 * γ * μ ^ 2 + 4 * w ^ 2 * μ - 4 * w ^ 2 * γ : ℝ) : ℂ) = 0 := by
      rw [Routh.poly] at hμ; push_cast at hμ ⊢; linear_combination hμ
    exact_mod_cast this
  refine ⟨μ, h0, ![1, μ / 2, μ ^ 2 / 2 + w ^ 2], ?_, ?_, ?_, fun t => ?_⟩
  · simp
  · simp; positivity
  · simp; nlinarith [sq_nonneg μ]
  · have h1 : HasDerivAt (fun t : ℝ => exp (μ * t)) (exp (μ * t) * μ) t := by
      simpa using ((hasDerivAt_id t).const_mul μ).exp
    refine (h1.smul_const _).congr_deriv ?_
    rw [Matrix.mulVec_smul, mul_smul]
    congr 1
    rw [mom_mulVec]
    funext i
    fin_cases i
    · simp; ring
    · simp; ring
    · simp; linarith

/-! ### The exact equations of a mode -/

section exact
open Sampler AnisoKick AnisoGenerator AnisoCollapse AnisoModes AnisoTransverse
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : Submodule ℝ E}

/-- `res:collapse`: the exact action of the generator (`λ = 1/2`) on the second moments of a mode `e` with
`s·e = -(ω²/c) X`. The remainders are the terms with `c u·s` and `|P_{V^⊥} u|²`. -/
theorem mode_exact {c τ r ω : ℝ} (hc : c ≠ 0) {s : E → E} {x₀ e : E} (he : e ∈ Vᗮ)
    (hs : ∀ x, ⟪s x, e⟫ = -(ω ^ 2 / c) * ⟪x - x₀, e⟫) (z : Phase E) :
    let X := ⟪z.1 - x₀, e⟫
    let U := ⟪(z.2 : E), e⟫
    let k := (Module.finrank ℝ V : ℝ)
    let g := rate c τ r
    let N := ‖Vᗮ.starProjection (z.2 : E)‖ ^ 2
    let G := gen (1 / 2) c τ s (fun _ => r • V.starProjection)
    G (fun z => ⟪z.1 - x₀, e⟫ ^ 2) (up z) = 2 * (X * U) ∧
    G (fun z => ⟪z.1 - x₀, e⟫ * ⟪z.2, e⟫) (up z) = U ^ 2 - ω ^ 2 * X ^ 2 - (k - 2) * g * (X * U) -
      (c * ⟪(z.2 : E), s z.1⟫ + 2 * g * N) * (X * U) ∧
    G (fun z => ⟪z.2, e⟫ ^ 2) (up z) = -2 * ω ^ 2 * (X * U) - 2 * (k - 3) * g * U ^ 2 -
      2 * (c * ⟪(z.2 : E), s z.1⟫ + 3 * g * N) * U ^ 2 := by
  intro X U k g N G
  have hN : qd V (z.2 : E) = 1 - N := by
    have := one_sub_qd (V := V) (norm_dir z.2)
    simp only [N]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [show G (fun z => ⟪z.1 - x₀, e⟫ ^ 2) (up z) = _ from mode_X2 (1 / 2) c τ r s x₀ e z]; ring
  · rw [show G (fun z => ⟪z.1 - x₀, e⟫ * ⟪z.2, e⟫) (up z) = _ from mode_XU (1 / 2) c τ r s x₀ he z, hs, hN]
    simp only [X, U, k, g]; field_simp; ring
  · rw [show G (fun z => ⟪z.2, e⟫ ^ 2) (up z) = _ from mode_U2 (1 / 2) c τ r s he z, hs, hN]
    simp only [X, U, k, g]; field_simp; ring

end exact

end RTS.AnisoMoments
