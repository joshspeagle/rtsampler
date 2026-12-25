import RTS.Adjusted.NoisyTests.CostBoundExamples

/-!
# An example for `cor:efficiency`

To record `n` states the sampler makes one query of size `n b` at its initial state and records `start + n b / (σ₁² + n b) a₁` in
each of the `n` records. Then `n Var(x̄) → σ₁² / b`, the cost per record is `b`, and the bound of `cor:efficiency` holds with
equality when `Var(x₁) = 1 + ε`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.ExEfficiency

open Oracle ShiftedNoise GaussianStart OracleExamples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- One query of size `n b`. -/
noncomputable def S (b : ℝ) (b0 : 0 ≤ b) (n : ℕ) : Equi Unit E := one (n * b) (by positivity)

/-- The offset of every record from the initial state. -/
noncomputable def off (σ b : ℝ) (n : ℕ) (_ : Fin n) (z : Unit × (ℕ → E)) : E := (n * b / (σ ^ 2 + n * b)) • z.2 0

/-- The average of the `n` records. -/
noncomputable def xb (σ b : ℝ) (b0 : 0 ≤ b) (c e : E) (n : ℕ) (ω : (E × Unit) × (ℕ → E)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j, ⟪c + ω.1.1 + off σ b n j (ω.1.2, run (S b b0 n).toSampler σ c (c + ω.1.1, ω.1.2) ω.2 1), e⟫

theorem grads_eq (σ b : ℝ) (b0 : 0 ≤ b) (n : ℕ) (c : E) (w : E × Unit) (ζ : ℕ → E) : grads (S b b0 n).toSampler σ c 1 w ζ = n * b := by
  rw [grads, sum_range_one]
  change (if (0:ℕ) = 0 then (n * b : ℝ) else 0) = n * b
  exact if_pos rfl

variable {σ b : ℝ} (ν : Measure Unit) [IsProbabilityMeasure ν]

/-- The law of the initial state relative to the center, the auxiliary randomness and the noise. -/
noncomputable abbrev Pr (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure Unit) : Measure ((E × Unit) × (ℕ → E)) :=
  ((lawOf (p0 : E → ℝ)).prod ν).prod (PN E)

theorem variance (σ0 : 0 < σ) (b0 : 0 < b) (c : E) {e : E} (he : ‖e‖ = 1) (n : ℕ) :
    MemLp (xb σ b b0.le c e n) 2 (Pr E ν) ∧ (n ≠ 0 → Var[xb σ b b0.le c e n; Pr E ν] = σ ^ 2 / (σ ^ 2 + n * b)) := by
  have : IsProbabilityMeasure (lawOf (p0 : E → ℝ)) := by rw [law_p0]; infer_instance
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨?_, fun h => absurd rfl h⟩
    have : xb σ b b0.le c e 0 = fun _ => (0 : ℝ) := by funext ω; simp [xb]
    rw [this]; exact memLp_const 0
  have n0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have B0 : 0 < n * b := by positivity
  obtain ⟨L, h⟩ := attained (E := E) σ0 B0 c he (xbar := xb σ b b0.le c e n) (fun ω => by
    rw [xb]
    have k : ∀ v : ℝ, (n : ℝ)⁻¹ * ∑ _j : Fin n, v = ((1 : ℕ) : ℝ)⁻¹ * ∑ _j : Fin 1, v := fun v => by
      rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      field_simp
    exact k ⟪c + ω.1.1 + (n * b / (σ ^ 2 + n * b)) • run (one (n * b) B0.le).toSampler σ c (c + ω.1.1, ω.1.2) ω.2 1 0, e⟫) ν
  refine ⟨L, fun _ => ?_⟩
  have g : ∫ ω : (E × Unit) × (ℕ → E), grads (one (n * b) B0.le).toSampler σ c 1 (c + ω.1.1, ω.1.2) ω.2 ∂Pr E ν = n * b := by
    have := fun ω : (E × Unit) × (ℕ → E) => grads_eq σ b b0.le n c (c + ω.1.1, ω.1.2) ω.2
    refine (integral_congr_ae (.of_forall this)).trans ?_
    rw [integral_const, probReal_univ, one_smul]
  rw [g, mul_one] at h
  rw [eq_div_iff (by positivity)]; exact h

/-- The hypotheses of `cor:efficiency` hold with `avar = σ₁² / b` and the cost `b` per record, and its bound is an equality. -/
theorem attains (σ0 : 0 < σ) (b0 : 0 < b) (c : E) {e : E} (he : ‖e‖ = 1) {ε : ℝ} (ε0 : 0 ≤ ε) :
    Tendsto (fun n : ℕ => n * Var[xb σ b b0.le c e n; Pr E ν]) atTop (𝓝 (σ ^ 2 / b)) ∧
    Tendsto (fun n : ℕ => (∫ ω : (E × Unit) × (ℕ → E), grads (S b b0.le n).toSampler σ c 1 (c + ω.1.1, ω.1.2) ω.2 ∂Pr E ν) / n) atTop
      (𝓝 b) ∧
    (1 + ε) / (σ ^ 2 / b * b) ≤ (1 + ε) / σ ^ 2 ∧ (1 + ε) / (σ ^ 2 / b * b) = (1 + ε) / σ ^ 2 := by
  have : IsProbabilityMeasure (lawOf (p0 : E → ℝ)) := by rw [law_p0]; infer_instance
  have h1 : Tendsto (fun n : ℕ => n * Var[xb σ b b0.le c e n; Pr E ν]) atTop (𝓝 (σ ^ 2 / b)) := by
    have t : Tendsto (fun n : ℕ => σ ^ 2 / (σ ^ 2 / n + b)) atTop (𝓝 (σ ^ 2 / (0 + b))) :=
      tendsto_const_nhds.div ((tendsto_const_div_atTop_nhds_zero_nat _).add_const b) (by simpa using b0.ne')
    rw [zero_add] at t
    refine t.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [(variance ν σ0 b0 c he n).2 hn]
    field_simp
  have h2 : Tendsto (fun n : ℕ => (∫ ω : (E × Unit) × (ℕ → E), grads (S b b0.le n).toSampler σ c 1 (c + ω.1.1, ω.1.2) ω.2 ∂Pr E ν) / n)
      atTop (𝓝 b) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp only [grads_eq]
    rw [integral_const, probReal_univ, one_smul]
    field_simp
  refine ⟨h1, h2, ?_, by field_simp⟩
  exact (efficiency (E := E) (S b b0.le) σ0 p0_meas p0_pos (ν := ν) c he (fun _ => 1) (B := fun n => n * b)
    (fun n w ζ => (grads_eq σ b b0.le n c w ζ).le) zero_le_one (info_start he) (o := off σ b)
    (fun n j => by unfold off; fun_prop) (xbar := xb σ b b0.le c e) (fun n ω => rfl) (fun n => (variance ν σ0 b0 c he n).1) h1 h2
    (by positivity) le_rfl 0).1

end RTS.ExEfficiency
