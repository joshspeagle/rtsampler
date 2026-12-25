import RTS.Bias.Shadow.ModifiedDensity

/-!
# The energy error is the sum of the one-step defects (paper: Section 2.2)

The step is `FlowSteps.st F l`, the pass over a list `l` of drifts and exact kicks with the field `F`, and `lt F l` is the sum of `log Z` over its kicks.
`energy_sum`: the energy error `W = L(x_K) - L(x_0) + (D-1) ∑_k log Z_k` of `K` steps is the sum of the one-step defects of `ρ₀ = e^{-L} ⊗ Unif`
at the points `z_0, …, z_{K-1}` of the trajectory.
`defect_traj`: the same for every positive density, with the `K` steps as one composition.
-/

open Real Set

namespace RTS.TextCleanWork

open RTS.Sampler RTS.FlowMap RTS.FlowSteps RTS.ShadowMain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → E}

theorem pass_append (l l' : List Sub) (z : Phase E) :
    st F (l ++ l') z = st F l' (st F l z) ∧ lt F (l ++ l') z = lt F l z + lt F l' (st F l z) := by
  induction l generalizing z with
  | nil =>
    have h : lt F [] z = 0 := rfl
    have h' : st F [] z = z := rfl
    rw [List.nil_append, h, h', zero_add]
    exact ⟨rfl, rfl⟩
  | cons m l ih =>
    rw [List.cons_append, st_cons, lt_cons, st_cons, lt_cons, (ih _).1, (ih _).2]
    exact ⟨rfl, by ring⟩

/-- `K` steps as one composition. -/
def traj (K : ℕ) (l : List Sub) : List Sub := (List.replicate K l).flatten

theorem pass_traj (l : List Sub) (K : ℕ) (z : Phase E) :
    st F (traj K l) z = (st F l)^[K] z ∧ lt F (traj K l) z = ∑ k ∈ Finset.range K, lt F l ((st F l)^[k] z) := by
  induction K generalizing z with
  | zero => exact ⟨rfl, rfl⟩
  | succ K ih =>
    have e : traj (K + 1) l = l ++ traj K l := by simp [traj, List.replicate_succ]
    rw [e, (pass_append l _ z).1, (pass_append l _ z).2, (ih _).1, (ih _).2]
    refine ⟨(Function.iterate_succ_apply _ _ _).symm, ?_⟩
    rw [Finset.sum_range_succ', add_comm]
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]

theorem defect_log {ρ : Phase E → ℝ} (h0 : ∀ z, 0 < ρ z) (l : List Sub) (z : Phase E) :
    defect ρ F l z = log (ρ z) - log (ρ (st F l z)) + cod E * lt F l z := by
  rw [defect, jac, log_div (mul_pos (h0 _) (exp_pos _)).ne' (h0 _).ne', log_mul (h0 _).ne' (exp_pos _).ne', log_exp]
  ring

/-- The defect of a positive density over `K` steps is the sum of its one-step defects along the trajectory. -/
theorem defect_traj {ρ : Phase E → ℝ} (h0 : ∀ z, 0 < ρ z) (l : List Sub) (K : ℕ) (z : Phase E) :
    defect ρ F (traj K l) z = ∑ k ∈ Finset.range K, defect ρ F l ((st F l)^[k] z) := by
  rw [defect_log h0, (pass_traj l K z).1, (pass_traj l K z).2]
  simp only [defect_log h0, ← Function.iterate_succ_apply' (st F l)]
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun k => log (ρ ((st F l)^[k] z))), Finset.mul_sum]
  rfl

/-- Section 2.2: the energy error `eq:W` of `K` steps is the sum of the one-step defects of `ρ₀` along the trajectory. -/
theorem energy_sum (L : E → ℝ) (l : List Sub) (K : ℕ) (z : Phase E) :
    L ((st F l)^[K] z).1 - L z.1 + cod E * ∑ k ∈ Finset.range K, lt F l ((st F l)^[k] z) =
      ∑ k ∈ Finset.range K, defect (fun z : Phase E => exp (-L z.1)) F l ((st F l)^[k] z) := by
  have h0 : ∀ z : Phase E, 0 < exp (-L z.1) := fun z => exp_pos _
  rw [← defect_traj h0, defect_log h0, (pass_traj l K z).1, (pass_traj l K z).2, log_exp, log_exp]
  ring

end RTS.TextCleanWork
