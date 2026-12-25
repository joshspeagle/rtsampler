import RTS.Bias.ReferenceSamplers.SghmcStationaryLaw
/-!
# SGHMC has no stationary law for large steps

Paper on constant speed, Online Appendix 1, `thm:s-others`(iii). The steps are those of `Sghmc.update`, `x' = x + h p` and
`p' = (1 - γ h) p + h (-x' + σ ζ) + √Q₀ ξ`, and `Q = h² σ² + Q₀` is the variance of the noise in `p'`.

* `growing_chain`: a linear chain `y' = a y + c ξ` with `|a| ≥ 1` and `c ≠ 0` has no stationary law. Its characteristic function would satisfy
  `|φ(t)| ≤ exp(-n c² |t|²/2)` for every `n`, so it would vanish outside of the origin.
* `real_root`: if `h² + 2 γ h ≥ 4`, the characteristic polynomial `z² - (2 - γ h - h²) z + 1 - γ h` of the step has a real zero `z₀ ≤ -1`, because its
  value at `-1` is `4 - 2 γ h - h² ≤ 0`.
* `one_step`: for such a zero the combination `y = h x + (1 - z₀) p` is a chain of its own, `y' = z₀ y + (1 - z₀) (h σ ζ + √Q₀ ξ)`.
* `no_stationary`: so there is no stationary law for `h² + 2 γ h ≥ 4` and `Q > 0`.
* `stationary_law_iff`: there is a stationary law if and only if `h² + 2 γ h < 4`.
-/
open MeasureTheory ProbabilityTheory Real Matrix Filter Topology

namespace RTS.SghmcNoStationaryLaw
open Reference LinearLaw Sghmc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The characteristic function of a stationary law decreases by the noise of any number of steps. -/
theorem charFun_le {a c : ℝ} (ha : 1 ≤ |a|) {μ : Measure E} [IsProbabilityMeasure μ] (hμ : arStep a c μ = μ) (n : ℕ) :
    ∀ t : E, ‖charFun μ t‖ ≤ exp (-(n * (c ^ 2 * ‖t‖ ^ 2 / 2))) := by
  induction n with
  | zero => intro t; simpa using norm_charFun_le_one (μ := μ) t
  | succ n ih =>
    intro t
    have k := charFun_arStep a c μ t
    rw [hμ, charFun_gauss] at k
    have na : ‖t‖ ^ 2 ≤ ‖a • t‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ ha)
    rw [k, norm_mul, Complex.norm_exp_ofReal]
    calc _ ≤ exp (-(n * (c ^ 2 * ‖a • t‖ ^ 2 / 2))) * exp (-(c ^ 2 * ‖t‖ ^ 2) / 2) := by gcongr; exact ih (a • t)
      _ ≤ exp (-(n * (c ^ 2 * ‖t‖ ^ 2 / 2))) * exp (-(c ^ 2 * ‖t‖ ^ 2) / 2) := by gcongr
      _ = _ := by rw [← exp_add]; congr 1; push_cast; ring

/-- **A linear chain that does not contract has no stationary law**, if noise enters in every step. -/
theorem growing_chain [Nontrivial E] {a c : ℝ} (ha : 1 ≤ |a|) (hc : c ≠ 0) (μ : Measure E) [IsProbabilityMeasure μ] : arStep a c μ ≠ μ := by
  intro hμ
  have e2 : ∀ t : E, t ≠ 0 → charFun μ t = 0 := fun t ht => by
    have p : 0 < c ^ 2 * ‖t‖ ^ 2 / 2 := by have := norm_pos_iff.mpr ht; positivity
    have l : Tendsto (fun n : ℕ => exp (-(n * (c ^ 2 * ‖t‖ ^ 2 / 2)))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const p)
    exact norm_le_zero_iff.mp (ge_of_tendsto' l fun n => charFun_le ha hμ n t)
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have lim : Tendsto (fun n : ℕ => charFun μ (((n : ℝ) + 1)⁻¹ • e)) atTop (𝓝 (charFun μ 0)) := by
    have t1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have t2 := t1.smul_const e
    rw [zero_smul] at t2
    exact (continuous_charFun.tendsto (0 : E)).comp t2
  have z : ∀ n : ℕ, charFun μ (((n : ℝ) + 1)⁻¹ • e) = 0 := fun n => e2 _ (smul_ne_zero (by positivity) he)
  simp only [z] at lim
  have := tendsto_nhds_unique lim tendsto_const_nhds
  simp [charFun_zero] at this

/-- **A real zero at or below `-1`** of the characteristic polynomial of a step. -/
theorem real_root {h γ : ℝ} (hs : 4 ≤ h ^ 2 + 2 * γ * h) : ∃ z₀ : ℝ, z₀ ≤ -1 ∧ z₀ ^ 2 - (2 - γ * h - h ^ 2) * z₀ + (1 - γ * h) = 0 := by
  obtain ⟨T, hT⟩ : ∃ T, T = 2 - γ * h - h ^ 2 := ⟨_, rfl⟩
  have d : (T + 2) ^ 2 ≤ T ^ 2 - 4 * (1 - γ * h) := by nlinarith
  have s := sq_sqrt ((sq_nonneg (T + 2)).trans d)
  have r : T + 2 ≤ √(T ^ 2 - 4 * (1 - γ * h)) := (le_abs_self _).trans (abs_le_sqrt d)
  refine ⟨(T - √(T ^ 2 - 4 * (1 - γ * h))) / 2, by linarith, ?_⟩
  rw [← hT]
  linear_combination (1 / 4 : ℝ) * s

variable {h γ σ Q₀ z₀ : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The combination `h x + (1 - z₀) p`** of the state after a step. -/
theorem comb (hz : z₀ ^ 2 - (2 - γ * h - h ^ 2) * z₀ + (1 - γ * h) = 0) (z w : Fin 2 → E) :
    h • update h γ σ Q₀ z w 0 + (1 - z₀) • update h γ σ Q₀ z w 1 =
      z₀ • (h • z 0 + (1 - z₀) • z 1) + ∑ i, (![(1 - z₀) * (h * σ), (1 - z₀) * √Q₀] : Fin 2 → ℝ) i • w i := by
  have e : ((1 - z₀) * (1 - γ * h - h ^ 2) + h ^ 2) • z 1 = (z₀ * (1 - z₀)) • z 1 := by congr 1; linear_combination hz
  simp only [update, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two]
  linear_combination (norm := module) e

/-- **One step for this combination** is a step of the linear chain `y' = z₀ y + c ξ` with `c² = (1 - z₀)² (h² σ² + Q₀)`. -/
theorem one_step (hz : z₀ ^ 2 - (2 - γ * h - h ^ 2) * z₀ + (1 - γ * h) = 0) (hQ : 0 ≤ Q₀) {c : ℝ} (hc : c ^ 2 = (1 - z₀) ^ 2 * (h ^ 2 * σ ^ 2 + Q₀))
    (μ : Measure (Fin 2 → E)) [IsProbabilityMeasure μ] :
    (law h γ σ Q₀ μ).map (fun z => h • z 0 + (1 - z₀) • z 1) = arStep z₀ c (μ.map fun z => h • z 0 + (1 - z₀) • z 1) := by
  obtain ⟨a, ha⟩ : ∃ a : Fin 2 → ℝ, a = ![(1 - z₀) * (h * σ), (1 - z₀) * √Q₀] := ⟨_, rfl⟩
  have g := gauss_sum (E := E) a (c := c) (by
    rw [ha, hc]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_pow, sq_sqrt hQ]
    ring)
  have mu : Measurable fun q : (Fin 2 → E) × (Fin 2 → E) => update h γ σ Q₀ q.1 q.2 := by
    unfold update; exact measurable_pi_iff.mpr fun i => by fin_cases i <;> simp <;> fun_prop
  have e1 : (law h γ σ Q₀ μ).map (fun z => h • z 0 + (1 - z₀) • z 1) =
      ((μ.map fun z => h • z 0 + (1 - z₀) • z 1).prod (gauss E c)).map fun p => z₀ • p.1 + p.2 := by
    rw [law, Measure.map_map (by fun_prop) mu, ← g, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext q
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, ha]
    exact comb hz q.1 q.2
  have : IsProbabilityMeasure (μ.map fun z : Fin 2 → E => h • z 0 + (1 - z₀) • z 1) := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have e2 : (μ.map fun z : Fin 2 → E => h • z 0 + (1 - z₀) • z 1).prod (gauss E c) =
      ((μ.map fun z : Fin 2 → E => h • z 0 + (1 - z₀) • z 1).prod (stdGaussian E)).map (Prod.map id (c • ·)) := by
    rw [gauss, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_id]
  rw [e1, e2, Measure.map_map (by fun_prop) (by fun_prop), arStep]
  rfl

/-- **No stationary law for large steps**: if `h² + 2 γ h ≥ 4` and the noise in a step has a positive variance `h² σ² + Q₀`, SGHMC has no stationary
probability law. -/
theorem no_stationary [Nontrivial E] (hQ : 0 ≤ Q₀) (hn : 0 < h ^ 2 * σ ^ 2 + Q₀) (hs : 4 ≤ h ^ 2 + 2 * γ * h)
    (μ : Measure (Fin 2 → E)) [IsProbabilityMeasure μ] : law h γ σ Q₀ μ ≠ μ := by
  obtain ⟨z₀, z1, hz⟩ := real_root hs
  have v : 0 < (1 - z₀) ^ 2 * (h ^ 2 * σ ^ 2 + Q₀) := mul_pos (pow_pos (by linarith) 2) hn
  have : IsProbabilityMeasure (μ.map fun z : Fin 2 → E => h • z 0 + (1 - z₀) • z 1) := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  intro hμ
  refine growing_chain (a := z₀) (c := √((1 - z₀) ^ 2 * (h ^ 2 * σ ^ 2 + Q₀))) ?_ (sqrt_pos.mpr v).ne' (μ.map fun z : Fin 2 → E => h • z 0 + (1 - z₀) • z 1) ?_
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [← one_step hz hQ (sq_sqrt v.le) μ, hμ]

/-- **The condition in the theorem is sharp**: SGHMC has a stationary probability law if and only if `h² + 2 γ h < 4`. -/
theorem stationary_law_iff [Nontrivial E] (h0 : 0 < h) (hγ : 0 < γ) (hQ : 0 ≤ Q₀) (hn : 0 < h ^ 2 * σ ^ 2 + Q₀) :
    (∃ μ : Measure (Fin 2 → E), IsProbabilityMeasure μ ∧ law h γ σ Q₀ μ = μ) ↔ h ^ 2 + 2 * γ * h < 4 := by
  constructor
  · rintro ⟨μ, hp, hμ⟩
    by_contra c
    exact no_stationary hQ hn (not_lt.mp c) μ hμ
  · intro hs
    have hp : IsProbabilityMeasure (block E (root h γ σ Q₀)) := by
      rw [block]; exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    exact ⟨_, hp, (stationary_iff h0 hγ hQ hs _).mpr rfl⟩

/-- The conditions of `no_stationary` hold for example for `h = 1`, `γ = 2`, `σ = 1` and `Q₀ = 0`, where all of the noise comes from the scores. -/
example (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] : law 1 2 1 0 μ ≠ μ :=
  no_stationary le_rfl (by norm_num) (by norm_num) μ

end RTS.SghmcNoStationaryLaw
