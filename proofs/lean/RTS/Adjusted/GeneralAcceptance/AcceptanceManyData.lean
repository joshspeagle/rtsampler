import RTS.Adjusted.GeneralAcceptance.AcceptanceCorollaries

/-!
# Many data: rows of equal length (paper: `cor:acceptance-examples`, part (iii))

For ridge functions the ratio `N M^{-3/2}` is at most `m₃ m₂^{-3/2}` times `A/√Λ` (`ratio_lev`). Here `A` is the largest length of the vectors `aₙ`, and `Λ`
is the largest eigenvalue of `∑ₙ aₙ aₙᵀ`. The trace of this matrix is `∑ₙ |aₙ|²`, and it is at most `D Λ` (`trace_le`). So for `n` vectors of equal
length `A/√Λ ≤ √(D/n)` (`lev_le`).

`logistic_many`: for a logistic regression with `n` rows of equal length the rejection rate in the setting of `AccMain.length` is at most
`(5 + (4/5) √(D/n))/2 · ϑ ℓ²`. For `n` much larger than `D` this is close to the bound `(5/2) ϑ ℓ²` for a normal law (`AccEx.normal`).
-/

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace RTS.AccExMany

open AccDefs AccExRidge AccExClass AccEx

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The sum of the squared lengths of the vectors `aₙ` is the trace of `∑ₙ aₙ aₙᵀ`, so it is at most `D Λ`. -/
theorem trace_le [FiniteDimensional ℝ E] {a : ι → E} {Λ : ℝ} (frame : ∀ x, ∑ n, ⟪a n, x⟫ ^ 2 ≤ Λ * ‖x‖ ^ 2) : ∑ n, ‖a n‖ ^ 2 ≤ Module.finrank ℝ E * Λ := by
  calc ∑ n, ‖a n‖ ^ 2 = ∑ n, ∑ i, ⟪a n, stdOrthonormalBasis ℝ E i⟫ ^ 2 := Finset.sum_congr rfl fun n _ => by
        rw [← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_left (a n)]
        exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
    _ = ∑ i, ∑ n, ⟪a n, stdOrthonormalBasis ℝ E i⟫ ^ 2 := Finset.sum_comm
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E), Λ := Finset.sum_le_sum fun i _ => (frame _).trans (by simp)
    _ = _ := by simp

/-- For `n` vectors of the same length `A` the number `A/√Λ` is at most `√(D/n)`. -/
theorem lev_le [FiniteDimensional ℝ E] [Nonempty ι] {a : ι → E} {A Λ : ℝ} (Λ0 : 0 < Λ) (len : ∀ n, ‖a n‖ = A)
    (frame : ∀ x, ∑ n, ⟪a n, x⟫ ^ 2 ≤ Λ * ‖x‖ ^ 2) : A / √Λ ≤ √(Module.finrank ℝ E / Fintype.card ι) := by
  have h := trace_le frame
  simp only [len, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have c : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine le_sqrt_of_sq_le ?_
  rw [div_pow, sq_sqrt Λ0.le, div_le_div_iff₀ Λ0 c]
  linarith

/-- **The ratio of the two constants for ridge functions with the lengths of the vectors**: `m₃ Λ A ≤ (m₃ / m₂^{3/2}) (A/√Λ) (λ + m₂ Λ)^{3/2}`. -/
theorem ratio_lev {lam m₂ m₃ A Λ : ℝ} (l0 : 0 ≤ lam) (h2 : 0 < m₂) (h3 : 0 ≤ m₃) (Λ0 : 0 < Λ) (A0 : 0 ≤ A) :
    m₃ * Λ * A ≤ m₃ / m₂ ^ (3 / 2 : ℝ) * (A / √Λ) * (lam + m₂ * Λ) ^ (3 / 2 : ℝ) := by
  have e : (m₂ * Λ) ^ (3 / 2 : ℝ) = m₂ ^ (3 / 2 : ℝ) * (Λ * √Λ) := by
    rw [mul_rpow h2.le Λ0.le, pow_eq Λ0.le, pow_succ, sq_sqrt Λ0.le]
  have p : 0 < m₂ ^ (3 / 2 : ℝ) := rpow_pos_of_pos h2 _
  have q : 0 < √Λ := sqrt_pos.mpr Λ0
  calc m₃ * Λ * A = m₃ / m₂ ^ (3 / 2 : ℝ) * (A / √Λ) * (m₂ * Λ) ^ (3 / 2 : ℝ) := by rw [e]; field_simp
    _ ≤ _ := by gcongr; linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ℓ ϑ h : ℝ} {K : ℕ}

/-- **Logistic regression with many data.** For `n` rows of the same length, any labels and a normal prior, the rejection rate is at most
`(5 + (4/5) √(D/n))/2 · ϑ ℓ²`. -/
theorem logistic_many [Nonempty ι] {a : ι → E} {y : ι → ℝ} {lam A Λ : ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (l0 : 0 < lam) (A0 : 0 < A) (len : ∀ i, ‖a i‖ = A)
    (Λ0 : 0 ≤ Λ) (hΛ : ∀ x, ∑ i, ⟪a i, x⟫ ^ 2 ≤ Λ * ‖x‖ ^ 2) (hD : 2 ≤ Module.finrank ℝ E) (S : Steps (lam + 1 / 4 * Λ) (Module.finrank ℝ E) ℓ ϑ h K) :
    1 - pacc (nlp a y lam) (LogisticBias.full (fun i => LogisticBias.score (a i) (y i)) lam) h K ≤
      (5 + 4 / 5 * √(Module.finrank ℝ E / Fintype.card ι)) / 2 * ϑ * ℓ ^ 2 := by
  have L0 : 0 < Λ := sqrt_pos.mp (A0.trans_le ((len (Classical.arbitrary ι)).ge.trans (len_le Λ0 hΛ _)))
  have q : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 := by
    rw [pow_eq (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]; norm_num
  refine rate (AccExClass.logistic hy l0 A0.le (fun i => (len i).le) Λ0 hΛ) hD ?_ S
  refine (ratio_lev l0.le (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 10) L0 A0.le).trans ?_
  rw [q]
  have := lev_le L0 len hΛ
  calc (1 / 10 : ℝ) / (1 / 8) * (A / √Λ) * (lam + 1 / 4 * Λ) ^ (3 / 2 : ℝ) = 4 / 5 * (A / √Λ) * (lam + 1 / 4 * Λ) ^ (3 / 2 : ℝ) := by norm_num
    _ ≤ _ := by gcongr

end RTS.AccExMany
