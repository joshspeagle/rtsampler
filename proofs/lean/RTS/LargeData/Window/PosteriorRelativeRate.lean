import RTS.Paper.Thermostat.ManyData

/-!
# The covariance matrix of the posterior for many data, with a rate

This file belongs to the first online appendix of the paper on mini-batches, `thm:s-data`(v).

Let the losses satisfy the condition `eq:regular` of the paper (`Paper.Thermostat.Regular`), let `L` be convex, and let `H` be the Hessian of `L` at the minimum `m`. Then the covariance
matrix of the posterior lies between `1 - C / √N` and `1 + C / √N` times `H⁻¹`, and `√N` times the distance of the posterior mean from `m` is at most `C / √N`. The number `C`
depends only on `κ`, `lam`, `r` and the space.

* `BigPost.rate` compares the posterior with the normal law `N(m, H⁻¹)`. It bounds `N u · S u - N u · H⁻¹ u` by `C |u|² / √N`.
* `posterior_covariance`: since `H ≤ N κ`, we have `|u|² ≤ κ N u · H⁻¹ u`, and the bound becomes relative.
* `data_of_signs`: a data set that satisfies all hypotheses.
-/

open MeasureTheory Measure Real Finset ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.PosteriorRelativeRate

open Paper.Thermostat

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **`thm:s-data`(v).** For a convex loss the covariance matrix of the posterior and its mean are those of `N(m, H⁻¹)` up to a relative error of `C / √N`. -/
theorem posterior_covariance (κ lam r : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {ς : ℝ} {ι : Type u} [Fintype ι] [Nonempty ι] {loss : ι → E → ℝ} {m : E}, Regular loss m κ lam ς r →
    ConvexOn ℝ Set.univ (total loss) → ∀ Hinv : E →L[ℝ] E, hessian (total loss) m * Hinv = 1 →
      IsProbabilityMeasure (posterior (total loss)) ∧ MemLp id 2 (posterior (total loss)) ∧
      (1 - C / √(Fintype.card ι)) • Hinv ≤ covMatrix (posterior (total loss)) id ∧
      covMatrix (posterior (total loss)) id ≤ (1 + C / √(Fintype.card ι)) • Hinv ∧
      √(Fintype.card ι) * ‖∫ x, x ∂posterior (total loss) - m‖ ≤ C / √(Fintype.card ι) := by
  obtain ⟨C, C0, hC⟩ := BigPost.rate (E := E) κ lam r
  refine ⟨C * (1 + |κ|), by positivity, fun {ς ι} _ _ {loss m} A cv Hinv inverse => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card ι := ⟨_, rfl⟩
  have N0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have s0 : 0 < √N := sqrt_pos.mpr N0
  have κ0 : 0 < κ := zero_lt_one.trans_le A.one_le
  have D := A.data Fintype.card_pos
  have gr : ∀ x, HasGradientAt (total loss) (∑ i, gradient (loss i) x) x := fun x => by
    rw [← gradient_total A.smooth]; exact (A.total_smooth.differentiable (by norm_num)).differentiableAt.hasGradientAt
  obtain ⟨pr, -, -, -, cov, mean⟩ := hC D gr cv
  obtain ⟨pr', F⟩ := posterior_moments A Fintype.card_pos cv
  have inv : ∀ x, hessian (total loss) m (Hinv x) = x := fun x => congrArg (fun T : E →L[ℝ] E => T x) inverse
  -- the inverse of the mean Hessian is `N H⁻¹`
  have hI : ∀ x, ((Fintype.card ι : ℝ)⁻¹ • hessian (total loss) m) ((N • Hinv) x) = x := fun x => by
    rw [_root_.smul_apply, _root_.smul_apply, map_smul, inv, ← hN, smul_smul, inv_mul_cancel₀ N0.ne', one_smul]
  have symI : ∀ x y, ⟪Hinv x, y⟫ = ⟪x, Hinv y⟫ := fun x y => by conv_lhs => rw [← inv y, ← A.sym_m, inv]
  have sI : ∀ (t : ℝ) x y, ⟪(t • Hinv) x, y⟫ = ⟪x, (t • Hinv) y⟫ := fun t x y => by
    rw [_root_.smul_apply, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right, symI]
  -- the relative bound
  have rel : ∀ u, |Var[fun x => ⟪u, x⟫; posterior (total loss)] - ⟪u, Hinv u⟫| ≤ C * (1 + |κ|) / √N * ⟪u, Hinv u⟫ := fun u => by
    have a := (cov (N • Hinv) hI u).2
    have b := BigPost.inv_low κ0 D.symm (fun x => (mul_nonneg A.lam_pos.le (sq_nonneg _)).trans (D.low x)) D.top hI u
    rw [_root_.smul_apply, real_inner_smul_right] at a b
    rw [← hN] at a
    change |N * Var[fun x => ⟪u, x⟫; posterior (total loss)] - N * ⟪u, Hinv u⟫| ≤ _ at a
    rw [← mul_sub, abs_mul, abs_of_pos N0] at a
    have c : 0 ≤ N * ⟪u, Hinv u⟫ := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans b) κ0
    refine le_of_mul_le_mul_left ?_ N0
    calc _ ≤ C / √N * ‖u‖ ^ 2 := a
      _ ≤ C / √N * (κ * (N * ⟪u, Hinv u⟫)) := by gcongr
      _ ≤ C / √N * ((1 + |κ|) * (N * ⟪u, Hinv u⟫)) := by gcongr; linarith [le_abs_self κ]
      _ = _ := by ring
  refine ⟨pr', F, le_of_form (sI _) (covMatrix_sym F) fun u => ?_, le_of_form (covMatrix_sym F) (sI _) fun u => ?_, ?_⟩
  · have a := (abs_le.mp (rel u)).1
    rw [covMatrix_form F, _root_.smul_apply, real_inner_smul_right, ← hN]
    change _ ≤ Var[fun x => ⟪u, x⟫; posterior (total loss)]
    linarith
  · have a := (abs_le.mp (rel u)).2
    rw [covMatrix_form F, _root_.smul_apply, real_inner_smul_right, ← hN]
    change Var[fun x => ⟪u, x⟫; posterior (total loss)] ≤ _
    linarith
  · have e : ∫ x, x ∂posterior (total loss) - m = ∫ x, (x - m) ∂BigPostGen.post (total loss) := by
      have i1 : Integrable (fun x : E => x) (posterior (total loss)) := F.integrable one_le_two
      change _ = ∫ x, (x - m) ∂posterior (total loss)
      rw [integral_sub i1 (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [e]
    refine mean.trans ?_
    rw [← hN]
    gcongr
    nlinarith [abs_nonneg κ]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The hypotheses can hold.** The data `± e_a`, each of them `n` times, and the losses `|x - z_i|² / 2` satisfy the condition `eq:regular` with the same constants for every `n`, and
the sum of the losses is convex. -/
theorem data_of_signs [Nontrivial E] (n : ℕ) : Regular (fun i x => ‖x - signs E n i‖ ^ 2 / 2) 0 1 1 (1 / Module.finrank ℝ E) 1 ∧
    ConvexOn ℝ Set.univ (total fun i x => ‖x - signs E n i‖ ^ 2 / 2) := by
  refine ⟨regular_signs n, ?_⟩
  have a : ∀ i, ConvexOn ℝ Set.univ fun x : E => ‖x - signs E n i‖ ^ 2 / 2 := fun i => by
    have b : ConvexOn ℝ Set.univ fun x : E => ‖x - signs E n i‖ := by
      have k := (convexOn_univ_norm (E := E)).translate_left (-signs E n i)
      simp only [Set.preimage_univ] at k
      exact k.congr fun x _ => by simp [sub_eq_add_neg]
    have c := (b.pow (fun _ _ => norm_nonneg _) 2).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine c.congr fun x _ => ?_
    simp only [Pi.pow_apply, smul_eq_mul]; ring
  refine ⟨convex_univ, fun x _ y _ s t s0 t0 st => ?_⟩
  simp only [total, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => (a i).2 (Set.mem_univ x) (Set.mem_univ y) s0 t0 st

end RTS.PosteriorRelativeRate
