import RTS.Cost.Subsampling.BoundForBatchMethods
import RTS.Cost.Subsampling.NonGaussianNoiseBound

/-!
# The floor for other error distributions

Paper on constant-speed samplers, Online Appendix 2, Proposition "Floor for other error distributions" (`prop:f-laws`).

The target is `N(m, I)` with an unknown center `m`. A question at the point `x` with a batch of `b` data has the `b` answers `m - x + z_j`, or a function `Φ` of the question and
of these answers. The errors `z_j` are independent and have a positive density `ρ` with the information `I` for shifts along a direction `e`.

* `RTS.BatchMethods.Method` says what a method is, `Method.answers` are its answers, `Method.data` is the number of data that it uses, and `Method.result` is its
  estimate. The batch sizes have no limit. `reply` is the answer to a question.
* `floor_for_errors`: the proposition, with the inequality `1/I ≤ Var z₁`. The bound itself is `RTS.BatchBound.coordinate_bound`.
* `normal_errors`: the equality for normal errors.
* `ask_once`: a method that satisfies the conditions.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.FloorForErrors

open BatchMethods (Method)
open CostSequential (draws run)
open CostOracle (Informed run_const)
open CostLocation (HasInfo ans)
open CostGaussian (phi lawOf_phi measurable_phi info_phi)
open Oracle (lawOf chi lintegral_lawOf)

set_option linter.unusedSectionVars false

/-! ### The answers -/

section Definitions

variable {E R : Type*} [NormedAddCommGroup E]

/-- **The answer** to the question at the point `q.1` with a batch of `q.2` data, for the errors `z 0, z 1, …`. It is a function `Φ` of the question and of the answers
`m - x + z_j` for the single data `j < q.2`, with zeros in the other places. For `Φ = Prod.snd` the method sees all of these answers. -/
noncomputable def reply (Φ : (E × ℕ) × (ℕ → E) → R) (m : E) (q : E × ℕ) (z : ℕ → E) : R :=
  Φ (q, fun j => if j < q.2 then m - q.1 + z j else 0)

end Definitions

/-! ### The bound -/

variable {E R : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace R]

/-- The answers to a batch have the information `I` per datum. The answers to the single data are independent, and a function of them has at most the same information. -/
theorem informed_reply {ρ : E → ℝ} [IsProbabilityMeasure (lawOf ρ)] (mρ : Measurable ρ) (ρ0 : ∀ z, 0 < ρ z) {e : E} {I : ℝ} (I0 : 0 ≤ I)
    (hI : HasInfo ρ e I) {Φ : (E × ℕ) × (ℕ → E) → R} (mΦ : Measurable Φ) :
    ∃ Λ, Informed (draws (lawOf ρ)) (reply Φ) e Λ (fun q : E × ℕ => (q.2 : ℝ)) I := by
  have a : (fun (θ : E) (q : E × ℕ) (ζ : ℕ → E) =>
      Φ (q, run (fun _ (_ : Unit × (ℕ → E)) => q.1) (ans (ContinuousLinearMap.id ℝ E) θ) 0 () ζ q.2)) = reply Φ := by
    funext θ q ζ
    have : run (fun _ (_ : Unit × (ℕ → E)) => q.1) (ans (ContinuousLinearMap.id ℝ E) θ) 0 () ζ q.2 =
        fun j => if j < q.2 then θ - q.1 + ζ j else 0 := by
      funext j
      rw [run_const, ans, ContinuousLinearMap.id_apply, neg_sub]
    rw [this, reply]
  obtain ⟨Λ, h⟩ : ∃ Λ, Informed (draws (lawOf ρ)) (fun (θ : E) (q : E × ℕ) (ζ : ℕ → E) =>
      Φ (q, run (fun _ (_ : Unit × (ℕ → E)) => q.1) (ans (ContinuousLinearMap.id ℝ E) θ) 0 () ζ q.2)) e Λ
      (fun q : E × ℕ => (q.2 : ℝ) * 1) I :=
    ⟨_, ((CostLocation.informed mρ ρ0 (ContinuousLinearMap.id ℝ E) (δ := e) I0 hI).batch 0).map mΦ⟩
  rw [a] at h
  simp only [mul_one] at h
  exact ⟨Λ, h⟩

/-- **Floor for other error distributions** (`prop:f-laws`). The errors of the data are independent and have the positive density `ρ`, and
`I = lim t⁻² ∫ (ρ(z - t e) - ρ(z))²/ρ(z) dz` exists and is finite. The coordinate `z₁` is taken along any direction `e` of length one. -/
theorem floor_for_errors {ρ : E → ℝ} [IsProbabilityMeasure (lawOf ρ)] (mρ : Measurable ρ) (ρ0 : ∀ z, 0 < ρ z) {e : E} (he : ‖e‖ = 1) {I : ℝ}
    (I0 : 0 ≤ I) (hI : Tendsto (fun t : ℝ => (∫⁻ z, ENNReal.ofReal ((ρ (z - t • e) - ρ z) ^ 2 / ρ z)) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0)
      (𝓝 (ENNReal.ofReal I))) (square : MemLp (fun z : E => ⟪z, e⟫) 2 (lawOf ρ)) :
    -- A method that estimates a coordinate of `m` with a mean squared error of at most `1/k`, for every center `m` in a set `C` that contains
    -- a line in the direction `e`, such as the whole space,
    (∀ {W R : Type*} [MeasurableSpace W] [MeasurableSpace R] {Φ : (E × ℕ) × (ℕ → E) → R}, Measurable Φ → ∀ (A : Method W E R) (μ : Measure W)
      [IsProbabilityMeasure μ] (k n : ℝ) (x : E) (C : Set E), 0 < k → (∀ t : ℝ, x + t • e ∈ C) →
      (∀ m ∈ C, ∀ᵐ ω ∂μ.prod (draws (draws (lawOf ρ))), A.Stops (reply Φ m) ω) →
      (∀ m ∈ C, ∫⁻ ω, (A.data (reply Φ m) ω : ℝ≥0∞) ∂μ.prod (draws (draws (lawOf ρ))) ≤ ENNReal.ofReal n) →
      (∀ m ∈ C, ∫⁻ ω, ENNReal.ofReal ((A.result (reply Φ m) ω - ⟪e, m⟫) ^ 2) ∂μ.prod (draws (draws (lawOf ρ))) ≤ ENNReal.ofReal (1 / k)) →
        -- uses at least `k/I` data on average,
        k / I ≤ n) ∧
    -- and `1/I` is at most the variance of the coordinate of an error.
    0 < I ∧ 1 / I ≤ Var[fun z : E => ⟪z, e⟫; lawOf ρ] := by
  have l := CostLocation.least mρ ρ0 I0 hI e square
  rw [real_inner_self_eq_norm_sq, he, one_pow, one_pow] at l
  have I1 : 0 < I := by
    refine lt_of_le_of_ne I0 fun h => ?_
    rw [← h, mul_zero] at l
    exact absurd l (by norm_num)
  refine ⟨fun mΦ A μ _ k n x C hk hC stops data error => ?_, I1, by rwa [div_le_iff₀ I1]⟩
  obtain ⟨Λ, H⟩ := informed_reply mρ ρ0 I0 hI mΦ
  exact BatchBound.coordinate_bound H he A μ hC hk stops data error

/-! ### Normal errors -/

/-- The density of `N(0, σ² I)`. -/
noncomputable def normalDensity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (σ : ℝ) (z : E) : ℝ :=
  (σ ^ Module.finrank ℝ E)⁻¹ * phi (σ⁻¹ • z)

theorem scale_int {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z = ENNReal.ofReal (σ ^ Module.finrank ℝ E) * ∫⁻ x, f (σ • x) := by
  have p : 0 < σ ^ Module.finrank ℝ E := by positivity
  have h := Measure.map_addHaar_smul (volume : Measure E) hσ.ne'
  have e : ∫⁻ x, f (σ • x) = ENNReal.ofReal |(σ ^ Module.finrank ℝ E)⁻¹| * ∫⁻ z, f z := by
    rw [← smul_eq_mul, ← lintegral_smul_measure, ← h, lintegral_map hf (measurable_const_smul σ)]
  rw [e, ← mul_assoc, ← ENNReal.ofReal_mul p.le, abs_of_pos (inv_pos.mpr p), mul_inv_cancel₀ p.ne', ENNReal.ofReal_one, one_mul]

/-- **Equality for normal errors.** For the distribution `N(0, σ² I)` of the errors `I = 1/σ²`, and `1/I` is the variance `σ²` of a coordinate. -/
theorem normal_errors {σ : ℝ} (hσ : 0 < σ) {e : E} (he : ‖e‖ = 1) :
    lawOf (normalDensity E σ) = (stdGaussian E).map (fun x => σ • x) ∧ Measurable (normalDensity E σ) ∧ (∀ z : E, 0 < normalDensity E σ z) ∧
      HasInfo (normalDensity E σ) e (1 / σ ^ 2) ∧ MemLp (fun z : E => ⟪z, e⟫) 2 (lawOf (normalDensity E σ)) ∧
      1 / (1 / σ ^ 2) = Var[fun z : E => ⟪z, e⟫; lawOf (normalDensity E σ)] := by
  have p : 0 < σ ^ Module.finrank ℝ E := by positivity
  have md : Measurable (normalDensity E σ) := (measurable_phi.comp (measurable_const_smul _)).const_mul _
  have d0 : ∀ z : E, 0 < normalDensity E σ z := fun z => mul_pos (inv_pos.mpr p) (exp_pos _)
  have ms : Measurable fun x : E => σ • x := measurable_const_smul σ
  have L : lawOf (normalDensity E σ) = (stdGaussian E).map (fun x => σ • x) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_lawOf md hf, lintegral_map hf ms, ← lawOf_phi, lintegral_lawOf (H := fun a : E => f (σ • a)) measurable_phi (hf.comp ms),
      scale_int (f := fun y : E => ENNReal.ofReal (normalDensity E σ y) * f y) hσ (md.ennreal_ofReal.mul hf),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul p.le, normalDensity, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul, ← mul_assoc, mul_inv_cancel₀ p.ne',
      one_mul]
  have X : ∀ u : E, chi (normalDensity E σ) u = chi (phi : E → ℝ) (σ⁻¹ • u) := fun u => by
    have mu : Measurable fun z : E => ENNReal.ofReal ((normalDensity E σ (z - u) - normalDensity E σ z) ^ 2 / normalDensity E σ z) :=
      ((((md.comp (measurable_id.sub_const u)).sub md).pow_const 2).div md).ennreal_ofReal
    rw [chi, chi, scale_int hσ mu, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul p.le, normalDensity, normalDensity, smul_sub, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
    congr 1
    have q : phi x ≠ 0 := (exp_pos _).ne'
    generalize phi (x - σ⁻¹ • u) = a
    generalize phi x = b at q ⊢
    generalize σ ^ Module.finrank ℝ E = c at p ⊢
    have := p.ne'
    field_simp
  have hI : HasInfo (normalDensity E σ) e (1 / σ ^ 2) := by
    have h := info_phi (σ⁻¹ • e)
    have q : ‖σ⁻¹ • e‖ ^ 2 = 1 / σ ^ 2 := by rw [norm_smul, he, mul_one, norm_inv, norm_eq_abs, abs_of_pos hσ, inv_pow, one_div]
    rw [q] at h
    refine h.congr fun t => ?_
    rw [X, smul_comm]
  have g2 : MemLp (fun x : E => ⟪x, e⟫) 2 (stdGaussian E) := by
    have h : MemLp (id : E → E) 2 (stdGaussian E) := IsGaussian.memLp_two_id
    exact h.inner_const e
  have mi : Measurable fun z : E => ⟪z, e⟫ := by fun_prop
  have c : (fun z : E => ⟪z, e⟫) ∘ (fun x : E => σ • x) = fun x : E => σ * ⟪x, e⟫ := by
    funext x; simp only [Function.comp_apply, real_inner_smul_left]
  refine ⟨L, md, d0, hI, ?_, ?_⟩
  · rw [L, memLp_map_measure_iff mi.aestronglyMeasurable ms.aemeasurable, c]
    exact g2.const_mul σ
  · have v := variance_dual_stdGaussian (innerSL ℝ e)
    rw [innerSL_apply_norm, he, one_pow] at v
    have v' : Var[fun x : E => ⟪x, e⟫; stdGaussian E] = 1 := by
      rw [← v]; congr 1; funext x; exact real_inner_comm _ _
    rw [L, variance_map mi.aemeasurable ms.aemeasurable, c, variance_const_mul, v', mul_one, one_div_one_div]

/-! ### The conditions can hold -/

/-- The method that asks once, at the point zero and with a batch of one datum, and returns the coordinate of the answer. -/
noncomputable def askOnce (e : E) : Method Unit E (ℕ → E) := BatchMethods.once Unit 0 1 (f := fun a => ⟪e, a 0⟫) (by fun_prop)

/-- **The conditions of the proposition can hold.** For errors with the density `ρ` the method `askOnce` stops after one datum, and the square of its error has the mean `E z₁²`,
for every center. With normal errors, `k = 1/σ²` and `n = 1`, the bound `k/I ≤ n` is an equality. -/
theorem ask_once {ρ : E → ℝ} [IsProbabilityMeasure (lawOf ρ)] (e m : E) :
    (∀ᵐ ω ∂(Measure.dirac ()).prod (draws (draws (lawOf ρ))), (askOnce e).Stops (reply Prod.snd m) ω) ∧
      ∫⁻ ω, ((askOnce e).data (reply Prod.snd m) ω : ℝ≥0∞) ∂(Measure.dirac ()).prod (draws (draws (lawOf ρ))) = 1 ∧
      ∫⁻ ω, ENNReal.ofReal (((askOnce e).result (reply Prod.snd m) ω - ⟪e, m⟫) ^ 2) ∂(Measure.dirac ()).prod (draws (draws (lawOf ρ))) =
        ∫⁻ z, ENNReal.ofReal (⟪e, z⟫ ^ 2) ∂lawOf ρ := by
  have mg : Measurable (reply (Prod.snd : (E × ℕ) × (ℕ → E) → _) m (0, 1)) := measurable_pi_iff.mpr fun j => by
    unfold reply; dsimp only; split_ifs <;> fun_prop
  obtain ⟨h1, h2, h3⟩ := BatchMethods.once_mean (0 : E) 1 (f := fun a : ℕ → E => ⟪e, a 0⟫) (by fun_prop) (reply Prod.snd m) (ν := draws (lawOf ρ))
    (Measure.dirac ()) mg (F := fun y => ENNReal.ofReal ((y - ⟪e, m⟫) ^ 2)) (by fun_prop)
  refine ⟨h1, h2.trans Nat.cast_one, h3.trans ?_⟩
  have r : ∀ z : ℕ → E, ⟪e, reply Prod.snd m (0, 1) z 0⟫ - ⟪e, m⟫ = ⟪e, z 0⟫ := fun z => by
    simp only [reply, zero_lt_one, ite_true, sub_zero, inner_add_right, add_sub_cancel_left]
  simp only [r]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => lawOf ρ) 0).lintegral_comp (f := fun z : E => ENNReal.ofReal (⟪e, z⟫ ^ 2)) (by fun_prop)

end RTS.FloorForErrors
