import RTS.Directional.StepRule.StepRuleStatement
import RTS.Dynamics.PolarGaussian.PowerIterationRandomStart

/-!
# A curvature estimate for Hessians of any sign (paper: `lem:power`, `alg:directional`)

`lem:power` needs a positive semidefinite `H`. The ratio `ρ = ‖Hᵏ⁺¹ u‖ / ‖Hᵏ u‖` comes from the same products as the Rayleigh quotient.
It is never below the Rayleigh quotient, never above the largest absolute eigenvalue `Λ`, and `ρ ≥ α^(1/(2k+2)) Λ` for every symmetric `H`.
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.PowerIter RTS.CutSharp RTS.NoiseLimit RTS.HalvesRule
open scoped RealInnerProductSpace

namespace RTS.RevANorm

section symmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem pow_eig (H : E →ₗ[ℝ] E) {μ : ℝ} {e : E} (hHe : H e = μ • e) (j : ℕ) : (H ^ j) e = μ ^ j • e := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hHe, smul_smul, pow_succ]

omit [FiniteDimensional ℝ E] in
theorem iter_inner (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric) {μ : ℝ} {e : E} (hHe : H e = μ • e) (u : E) (j : ℕ) :
    ⟪(H ^ j) u, e⟫ = ⟪u, e⟫ * μ ^ j := by
  rw [(hH.pow j) u e, pow_eig H hHe, inner_smul_right]; ring

omit [FiniteDimensional ℝ E] in
/-- The iterates of a start with a component along `e` do not vanish. -/
theorem iter_ne (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric) {μ : ℝ} {e : E} (hHe : H e = μ • e) (μ0 : μ ≠ 0) {u : E} (α0 : ⟪u, e⟫ ≠ 0) (j : ℕ) :
    (H ^ j) u ≠ 0 := fun k => by
  have q := iter_inner H hH hHe u j
  rw [k, inner_zero_left] at q
  exact mul_ne_zero α0 (pow_ne_zero j μ0) q.symm

/-- **Power iteration for every symmetric operator.** `Λ` is the largest absolute eigenvalue, `e` a unit eigenvector for it, `u` a unit start with
`Hᵏ u ≠ 0`, and `ρ = ‖Hᵏ⁺¹ u‖ / ‖Hᵏ u‖`. -/
theorem norm_ratio (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric) {Λ : ℝ} (hΛ : ∀ μ x, x ≠ 0 → H x = μ • x → |μ| ≤ Λ) {μ : ℝ} {e u : E} (he : ‖e‖ = 1)
    (hHe : H e = μ • e) (hμ : |μ| = Λ) (hu : ‖u‖ = 1) (k : ℕ) (hk : (H ^ k) u ≠ 0) {ρ : ℝ} (hρ : ρ = ‖(H ^ (k + 1)) u‖ / ‖(H ^ k) u‖) :
    0 ≤ ρ ∧ ρ ≤ Λ ∧ ⟪u, e⟫ ^ 2 * Λ ^ (2 * k + 2) ≤ ρ ^ (2 * k + 2) := by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n := ⟨_, rfl⟩
  let b := hH.eigenvectorBasis hn
  let l := hH.eigenvalues hn
  have hb : ∀ i, H (b i) = l i • b i := fun i => hH.apply_eigenvectorBasis hn i
  have bn : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have b0 : ∀ i, b i ≠ 0 := fun i h => by have := bn i; rw [h, norm_zero] at this; norm_num at this
  have co : ∀ (k : ℕ) (x : E) i, ⟪b i, (H ^ k) x⟫ = l i ^ k * ⟪b i, x⟫ := fun k x i => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ← hH, hb, real_inner_smul_left, ih, pow_succ]; ring
  let a : Fin n → ℝ := fun i => ⟪b i, u⟫ ^ 2
  have a0 : ∀ i, 0 ≤ a i := fun i => sq_nonneg _
  have nrm : ∀ x : E, ‖x‖ ^ 2 = ∑ i, ⟪b i, x⟫ ^ 2 := fun x => (b.sum_sq_inner_right x).symm
  have a1 : ∑ i, a i = 1 := by
    have := nrm u
    rw [hu] at this
    simp only [a]; linarith
  have m : ∀ j, mom a (fun i => l i ^ 2) j = ‖(H ^ j) u‖ ^ 2 := fun j => by
    rw [nrm, mom]
    exact sum_congr rfl fun i _ => by rw [co]; simp only [a]; ring
  have l2 : ∀ i, 0 ≤ l i ^ 2 := fun i => sq_nonneg _
  have Λ0 : 0 ≤ Λ := hμ ▸ abs_nonneg μ
  have lΛ : ∀ i, l i ^ 2 ≤ Λ ^ 2 := fun i => by
    rw [← sq_abs (l i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hΛ _ _ (b0 i) (hb i)) 2
  have hpos : 0 < mom a (fun i => l i ^ 2) k := by rw [m]; positivity
  obtain ⟨p1, -⟩ := power a0 a1 l2 k hpos lΛ
  have p2 := power_sum a0 a1 l2 k hpos
  have e2 : mom a (fun i => l i ^ 2) (k + 1) / mom a (fun i => l i ^ 2) k = ρ ^ 2 := by rw [m, m, hρ, div_pow]
  rw [e2] at p1 p2
  have ρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  refine ⟨ρ0, le_of_pow_le_pow_left₀ two_ne_zero Λ0 p1, ?_⟩
  have c1 : (⟪u, e⟫ * μ ^ (k + 1)) ^ 2 ≤ ‖(H ^ (k + 1)) u‖ ^ 2 := by
    rw [← iter_inner H hH hHe, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans (by rw [he, mul_one])) 2
  calc ⟪u, e⟫ ^ 2 * Λ ^ (2 * k + 2) = (⟪u, e⟫ * μ ^ (k + 1)) ^ 2 := by
        rw [← hμ, show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, sq_abs, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (k + 1)]
    _ ≤ _ := c1
    _ = mom a (fun i => l i ^ 2) (k + 1) := (m _).symm
    _ ≤ (ρ ^ 2) ^ (k + 1) := p2
    _ = _ := by rw [← pow_mul]; ring_nf

omit [FiniteDimensional ℝ E] in
/-- The Rayleigh quotient is at most the ratio of the norms. -/
theorem quotient_le (H : E →ₗ[ℝ] E) (x : E) : ⟪x, H x⟫ / ‖x‖ ^ 2 ≤ ‖H x‖ / ‖x‖ := by
  by_cases x0 : x = 0
  · simp [x0]
  have p : 0 < ‖x‖ := norm_pos_iff.mpr x0
  rw [div_le_div_iff₀ (by positivity) p]
  nlinarith [real_inner_le_norm x (H x)]

/-- **`lem:power` for every symmetric `H` that is not zero**, with `α = (u · e)² > 0`. -/
theorem ratio (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric) {Λ : ℝ} (hΛ : ∀ μ x, x ≠ 0 → H x = μ • x → |μ| ≤ Λ) {μ : ℝ} {e u : E} (he : ‖e‖ = 1)
    (hHe : H e = μ • e) (hμ : |μ| = Λ) (μ0 : μ ≠ 0) (hu : ‖u‖ = 1) (α0 : ⟪u, e⟫ ≠ 0) (k : ℕ) :
    (⟪u, e⟫ ^ 2) ^ (1 / (2 * k + 2) : ℝ) * Λ ≤ ‖(H ^ (k + 1)) u‖ / ‖(H ^ k) u‖ ∧ ‖(H ^ (k + 1)) u‖ / ‖(H ^ k) u‖ ≤ Λ ∧
      ⟪(H ^ k) u, H ((H ^ k) u)⟫ / ‖(H ^ k) u‖ ^ 2 ≤ ‖(H ^ (k + 1)) u‖ / ‖(H ^ k) u‖ := by
  obtain ⟨h1, h2, h3⟩ := norm_ratio H hH hΛ he hHe hμ hu k (iter_ne H hH hHe μ0 α0 k) rfl
  refine ⟨le_of_pow_le_pow_left₀ (n := 2 * k + 2) (by omega) h1 (le_trans (le_of_eq ?_) h3), h2, ?_⟩
  · rw [mul_pow, ← rpow_natCast ((⟪u, e⟫ ^ 2) ^ (1 / (2 * k + 2) : ℝ)), ← rpow_mul (sq_nonneg _)]
    congr 1
    rw [show (1 / (2 * k + 2) : ℝ) * ((2 * k + 2 : ℕ) : ℝ) = 1 by push_cast; field_simp, rpow_one]
  · rw [pow_succ' H k, Module.End.mul_apply]
    exact quotient_le H _

end symmetric

end RTS.RevANorm
