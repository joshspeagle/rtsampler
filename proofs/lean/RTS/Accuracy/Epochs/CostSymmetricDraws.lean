import RTS.Accuracy.Epochs.CostDoubleEpoch
import RTS.Accuracy.Epochs.CostDraws
import RTS.Accuracy.Epochs.HeatStationary

/-!
# The price of symmetric epochs, part 7: draws at the ends of the double epochs, and an example (online appendix: `prop:f-symmetric`)

* `symmetric_average_unchanged`: the errors of both halves of a symmetric epoch add up to zero, so long averages of the position over all steps
  are the same with and without the errors, up to `C / K` for `K` steps.
* `ends_draw_times`: the Langevin equation observed only at the ends of the double epochs has the same autocorrelation times in the limit of short
  epochs, `2 γ / lam` for the position and `γ / lam + 1 / γ` for its square.
* `symmetric_example`: the hypotheses of `symmetric_limit` and `symmetric_stationary` hold for the posterior `N(0, 1)` on the line.
-/

open MeasureTheory Measure ProbabilityTheory Finset Filter Topology Matrix
open scoped RealInnerProductSpace

namespace RTS.EpochCost

open EpoHeat ChainStep KineticRefresh RefreshExpansion EpoWord EpoLaw EpoData EpoShuffle BatchVar

/-! ### Averages over all steps -/

section average

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {u : E} {σ γ h : ℝ} {D K : Type*} [Fintype D] [Fintype K] {m : ℕ}

/-- The errors of the batches of an epoch add up to zero. -/
theorem epoch_sum {ε : D → E} (z : ∑ d, ε d = 0) (o : Fin m × K ≃ D) : ∑ i, ⟪u, av ε (blk o i)⟫ = 0 := by
  simp only [av, real_inner_smul_right, blk]
  rw [← mul_sum, ← inner_sum, ← Fintype.sum_prod_type' fun (i : Fin m) (j : K) => ε (o (i, j)), Equiv.sum_comp o ε, z, inner_zero_right, mul_zero]

/-- The batch of step `t` for symmetric epochs: double epoch `j` uses the batches of the order `o j`, first forwards and then backwards. -/
def symBatchAt (m0 : 0 < m) (o : ℕ → (Fin m × K ≃ D)) (t : ℕ) : K → D :=
  if t / m % 2 = 0 then blk (o (t / m / 2)) ⟨t % m, Nat.mod_lt t m0⟩ else blk (o (t / m / 2)) (Fin.rev ⟨t % m, Nat.mod_lt t m0⟩)

/-- **Symmetric epochs do not change the averages of the position** over all steps, as for shuffled epochs in `average_unchanged`. -/
theorem symmetric_average_unchanged (hs : ∀ x, ⟪u, s x⟫ = -((σ ^ 2)⁻¹ * ⟪u, x⟫)) (σ0 : 0 < σ) (hγ : 0 < γ) (h0 : 0 < h) (h2 : h < 2 * σ)
    (m0 : 0 < m) {ε : D → E} (z : ∑ d, ε d = 0) (c : ℝ) : ∃ C, ∀ (o : ℕ → (Fin m × K ≃ D)) (ξ : ℕ → E) (y : E × E) (T : ℕ),
      |(T : ℝ)⁻¹ * ∑ k ∈ range T, ⟪u, (run s (av ε) γ h (symBatchAt m0 o) ξ y k).1 + c • (run s (av ε) γ h (symBatchAt m0 o) ξ y k).2⟫ -
        (T : ℝ)⁻¹ * ∑ k ∈ range T, ⟪u, (run s (fun _ => 0) γ h (symBatchAt m0 o) ξ y k).1 +
          c • (run s (fun _ => 0) γ h (symBatchAt m0 o) ξ y k).2⟫| ≤ C / T := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, ∀ b : K → D, |⟪u, av ε b⟫| ≤ A := by
    obtain ⟨A, hA⟩ := (Set.finite_range fun b : K → D => |⟪u, av ε b⟫|).bddAbove
    exact ⟨A, fun b => hA ⟨b, rfl⟩⟩
  obtain ⟨C, hC⟩ := sums_unchanged hs σ0 hγ h0 h2 m0 (av ε) hA c
  refine ⟨C, fun o ξ y T => ?_⟩
  have key := hC (symBatchAt m0 o) (fun k => ?_) ξ y T
  · rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left key (by positivity)
  · have e : ∀ i : Fin m, ⟪u, av ε (symBatchAt m0 o (m * k + i))⟫ =
        if k % 2 = 0 then ⟪u, av ε (blk (o (k / 2)) i)⟫ else ⟪u, av ε (blk (o (k / 2)) i.rev)⟫ := fun i => by
      have e1 : (m * k + i) / m = k := by rw [Nat.mul_add_div m0, Nat.div_eq_of_lt i.2, add_zero]
      have e2 : (m * k + i) % m = i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
      have e3 : (⟨(m * k + i) % m, Nat.mod_lt _ m0⟩ : Fin m) = i := Fin.ext e2
      rw [symBatchAt, e1, e3]
      split_ifs <;> rfl
    rw [Finset.sum_range fun i => ⟪u, av ε (symBatchAt m0 o (m * k + i))⟫]
    simp only [e]
    split_ifs
    · exact epoch_sum z _
    · exact (Equiv.sum_comp Fin.revPerm fun i => ⟪u, av ε (blk (o (k / 2)) i)⟫).trans (epoch_sum z _)

end average

/-! ### Draws at the ends of the double epochs -/

theorem flow_slope (γ : ℝ) {t : ℕ → ℝ} (tpos : ∀ j, 0 < t j) (t0 : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun j => (t j)⁻¹ • (Langevin.flow γ (t j) - 1)) atTop (𝓝 (Langevin.drift γ)) := by
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  have d := (Langevin.hasDerivAt_left γ 0 a b).tendsto_slope_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨t0, .of_forall fun j => (tpos j).ne'⟩)
  rw [Langevin.flow_zero, mul_one] at d
  refine d.congr fun j => ?_
  simp

/-- **The time for a draw at the ends of the double epochs.** `C (γ / √lam) (t √lam)` is the autocorrelation function of the position in a direction
with the precision `lam`. If only the times `0, t, 2 t, …` count, then `t` times the integrated autocorrelation time converges to the same limits as
in `draw_times` when `t → 0`. For symmetric epochs `t = 2 T`. -/
theorem ends_draw_times {γ lam : ℝ} (hγ : 0 < γ) (l0 : 0 < lam) {t : ℕ → ℝ} (tpos : ∀ j, 0 < t j) (t0 : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun j => t j * (2 * ∑' k : ℕ, Langevin.C (γ / √lam) (k * (t j * √lam)) - 1)) atTop (𝓝 (2 * γ / lam)) ∧
      Tendsto (fun j => t j * (2 * ∑' k : ℕ, Langevin.C (γ / √lam) (k * (t j * √lam)) ^ 2 - 1)) atTop (𝓝 (γ / lam + 1 / γ)) := by
  have s0 : 0 < √lam := Real.sqrt_pos.mpr l0
  have h := times_scaled hγ l0 tpos t0 (A := fun j => Langevin.flow (γ / √lam) (t j * √lam))
    (flow_slope _ (fun j => mul_pos (tpos j) s0) (by simpa using t0.mul_const √lam))
  simp only [Langevin.flow_pow] at h
  exact h

/-! ### An example -/

/-- **The hypotheses hold together** for the posterior `N(0, 1)` on the line with `2 n` data for every `n ≥ 1`, batches of one datum and
`γ = h = 1`. The chain of the double epochs has a stationary law with second moments, and the variance of the position under it is the limit in
`symmetric_limit`. -/
theorem symmetric_example (n : ℕ) (n0 : 0 < n) : ∃ ξ : Fin 1 × Bool × Fin n → ℝ, WellSpecified (1 : ℝ →L[ℝ] ℝ) ξ ∧
    ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ symEpoch (fun x : ℝ => -(1 : ℝ →L[ℝ] ℝ) x) ξ 1 1 (2 * n) Unit ∘ₘ μ = μ ∧
      Var[fun z : ℝ × ℝ => ⟪(1 : ℝ), z.1⟫; μ] =
        (1 : ℝ)⁻¹ * (1 - 1 * 1 ^ 2 / 4 + symStepExcess (1 / √1) (1 * √1) (2 * n) (Fintype.card Unit)) := by
  obtain ⟨ξ, W⟩ := data_exist (OrthonormalBasis.singleton (Fin 1) ℝ) (lam := fun _ => 1) (fun _ => zero_le_one) (Λ := (1 : ℝ →L[ℝ] ℝ))
    (fun i => by simp) n
  have c : Fintype.card (Fin 1 × Bool × Fin n) = 2 * n * Fintype.card Unit := by simp
  have : Nonempty (Fin 1 × Bool × Fin n) := ⟨(0, true, ⟨0, n0⟩)⟩
  obtain ⟨μ, ⟨pμ, hμ, S⟩, -⟩ := stationary_law (a := av ξ) (γ := 1) (h := 1) (p := pe (2 * n) Unit (Fin 1 × Bool × Fin n))
    (v := fun ω => double (blk ω)) one_pos one_pos one_lt_two (pe_wt c) (by omega : 0 < 2 * n + 2 * n)
  have sym : ∀ x y : ℝ, ⟪(1 : ℝ →L[ℝ] ℝ) x, y⟫ = ⟪x, (1 : ℝ →L[ℝ] ℝ) y⟫ := fun x y => rfl
  have hμ' : symEpoch (fun x : ℝ => -(1 : ℝ →L[ℝ] ℝ) x) ξ 1 1 (2 * n) Unit ∘ₘ μ = μ := hμ
  exact ⟨ξ, W, μ, pμ, S, hμ', symmetric_stationary (K := Unit) (m := 2 * n) (γ := 1) (h := 1) (lam := 1) (u := (1 : ℝ)) sym (by simp) one_pos
    (by simp) one_pos one_pos (by rw [Real.sqrt_one]; norm_num) (by omega) c W μ S hμ'⟩

end RTS.EpochCost
