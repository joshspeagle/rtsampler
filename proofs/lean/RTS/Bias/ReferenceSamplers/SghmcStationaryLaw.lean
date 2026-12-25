import RTS.Basics.LinearChains.LinearChainLaw

/-!
# The stationary law of SGHMC (paper: `prop:sghmc`, `prop:reference`(iii), `tab:baselines`)
-/

open MeasureTheory ProbabilityTheory Real Matrix

namespace RTS.Sghmc

open LinearLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- One step of `eq:sghmc` on `(y, p)`: position `y' = y + h p`, momentum
`p' = (1 - γ h) p + h ŝ(y') + √Q₀ ξ` with the noisy score `ŝ(y) = -y + σ ζ`. -/
noncomputable def update (h γ σ Q₀ : ℝ) (z w : Fin 2 → E) : Fin 2 → E :=
  ![z 0 + h • z 1, (1 - γ * h) • z 1 + h • (-(z 0 + h • z 1) + σ • w 0) + √Q₀ • w 1]

/-- The step on laws. -/
noncomputable def law (h γ σ Q₀ : ℝ) (μ : Measure (Fin 2 → E)) : Measure (Fin 2 → E) :=
  (μ.prod (Measure.pi fun _ : Fin 2 => stdGaussian E)).map fun z => update h γ σ Q₀ z.1 z.2

/-- `prop:sghmc`(i): on the mid-drift record `m = y + (h/2) p` a step is a half drift, the kick at
the new position, and a half drift. -/
theorem mid_record (h γ σ Q₀ : ℝ) (z w : Fin 2 → E) :
    update h γ σ Q₀ z w 0 = (z 0 + (h / 2) • z 1) + (h / 2) • z 1 ∧
    update h γ σ Q₀ z w 1 =
      (1 - γ * h) • z 1 + h • (-(update h γ σ Q₀ z w 0) + σ • w 0) + √Q₀ • w 1 := by
  constructor
  · simp only [update, Matrix.cons_val_zero]; module
  · simp [update]

theorem transpose_two (a b c d : ℝ) : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![a, c; b, d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Transition matrix and noise matrix. -/
noncomputable def tr (h γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, h; -h, 1 - γ * h - h ^ 2]
noncomputable def noise (h σ Q₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; h * σ, √Q₀]

theorem law_eq (h γ σ Q₀ : ℝ) (μ : Measure (Fin 2 → E)) [IsProbabilityMeasure μ] :
    law h γ σ Q₀ μ = step (act (tr h γ)) (block E (noise h σ Q₀)) μ := by
  have e1 : μ.prod (block E (noise h σ Q₀)) =
      (μ.prod (Measure.pi fun _ : Fin 2 => stdGaussian E)).map (Prod.map id (act (noise h σ Q₀))) := by
    rw [block, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_id]
  rw [step, e1, Measure.map_map (by fun_prop) (by fun_prop), law]
  congr 1
  funext z
  funext i
  fin_cases i
  · simp [update, act_apply, Fin.sum_univ_two, tr, noise]
  · simp [update, act_apply, Fin.sum_univ_two, tr, noise]
    module

/-- A square root of the stationary covariance, with `W` the stationary variance of the momentum. -/
noncomputable def W (h γ σ Q₀ : ℝ) : ℝ :=
  2 * (h ^ 2 * σ ^ 2 + Q₀) / (γ * h * (4 - 2 * γ * h - h ^ 2))
noncomputable def root (h γ σ Q₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![√(W h γ σ Q₀) * √((4 - 2 * γ * h - h ^ 2) / 4), √(W h γ σ Q₀) * (h / 2); 0, -√(W h γ σ Q₀)]

variable {h γ σ Q₀ : ℝ}

theorem root_cov (h0 : 0 < h) (hγ : 0 < γ) (hQ : 0 ≤ Q₀) (hs : h ^ 2 + 2 * γ * h < 4) :
    root h γ σ Q₀ * (root h γ σ Q₀)ᵀ = !![(2 - γ * h) / 2 * W h γ σ Q₀, -(h / 2) * W h γ σ Q₀;
      -(h / 2) * W h γ σ Q₀, W h γ σ Q₀] := by
  have hd : 0 < 4 - 2 * γ * h - h ^ 2 := by linarith
  have hW : 0 ≤ W h γ σ Q₀ := by unfold W; positivity
  have e1 := mul_self_sqrt hW
  have e2 := mul_self_sqrt (by linarith : 0 ≤ (4 - 2 * γ * h - h ^ 2) / 4)
  rw [root]
  generalize √(W h γ σ Q₀) = w at *
  generalize √((4 - 2 * γ * h - h ^ 2) / 4) = d at *
  rw [← e1, transpose_two, Matrix.mul_fin_two]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination w ^ 2 * e2
  · ring
  · ring

/-- `prop:sghmc`(ii): for `h² + 2 γ h < 4` the chain has exactly one stationary law, a centered
Gaussian. -/
theorem stationary_iff (h0 : 0 < h) (hγ : 0 < γ) (hQ : 0 ≤ Q₀) (hs : h ^ 2 + 2 * γ * h < 4)
    (μ : Measure (Fin 2 → E)) [IsProbabilityMeasure μ] :
    law h γ σ Q₀ μ = μ ↔ μ = block E (root h γ σ Q₀) := by
  rw [law_eq]
  refine LinearLaw.stationary_iff (fun z hz => ?_) ?_ μ
  · rw [spectrum_two] at hz
    refine (Reference.sghmc_stable_iff h0 hγ).mpr hs z ?_
    rw [← hz, tr, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
    push_cast; ring
  · rw [root_cov h0 hγ hQ hs]
    have hd : 0 < 4 - 2 * γ * h - h ^ 2 := by linarith
    have hW : W h γ σ Q₀ * (γ * h * (4 - 2 * γ * h - h ^ 2)) = 2 * (h ^ 2 * σ ^ 2 + Q₀) := by
      rw [W]; exact div_mul_cancel₀ _ (by positivity)
    have hq := mul_self_sqrt hQ
    generalize W h γ σ Q₀ = w at *
    rw [tr, noise]
    generalize √Q₀ = q at *
    rw [transpose_two, transpose_two, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · ring
    · ring
    · ring
    · linear_combination (-1 / 2 : ℝ) * hW + hq

/-- `prop:sghmc`(ii): the mid-drift record `m = y + (h/2) p` has the variance `Q / (2 γ h)` with
`Q = h² σ² + Q₀`. -/
theorem mid_law (h0 : 0 < h) (hγ : 0 < γ) (hQ : 0 ≤ Q₀) (hs : h ^ 2 + 2 * γ * h < 4) :
    (block E (root h γ σ Q₀)).map (fun z => z 0 + (h / 2) • z 1) =
      Reference.gauss E √((h ^ 2 * σ ^ 2 + Q₀) / (2 * γ * h)) := by
  have hd : 0 < 4 - 2 * γ * h - h ^ 2 := by linarith
  have hb := block_comb (E := E) (root h γ σ Q₀) ![1, h / 2]
    (s := √((h ^ 2 * σ ^ 2 + Q₀) / (2 * γ * h))) (by
      rw [root_cov h0 hγ hQ hs, sq_sqrt (by positivity), W]
      simp [Fin.sum_univ_two]
      obtain ⟨d, e⟩ : ∃ d, d = 4 - 2 * γ * h - h ^ 2 := ⟨_, rfl⟩
      rw [← e] at hd ⊢
      field_simp; rw [e]; ring)
  rw [← hb]
  congr 1
  funext z; simp [Fin.sum_univ_two]

/-- `prop:sghmc`(iii): the kick points `y` have the variance
`Q (1 + λ) / (2 (1 - λ²) - h² (1 - λ))` with `λ = 1 - γ h`. -/
theorem kick_law (h0 : 0 < h) (hγ : 0 < γ) (hQ : 0 ≤ Q₀) (hs : h ^ 2 + 2 * γ * h < 4) :
    (block E (root h γ σ Q₀)).map (fun z => z 0) =
      Reference.gauss E √((h ^ 2 * σ ^ 2 + Q₀) * (2 - γ * h) / (γ * h * (4 - 2 * γ * h - h ^ 2))) := by
  have hd : 0 < 4 - 2 * γ * h - h ^ 2 := by linarith
  have h2 : 0 < 2 - γ * h := by nlinarith [sq_nonneg h]
  have hb := block_comb (E := E) (root h γ σ Q₀) ![1, 0]
    (s := √((h ^ 2 * σ ^ 2 + Q₀) * (2 - γ * h) / (γ * h * (4 - 2 * γ * h - h ^ 2)))) (by
      rw [root_cov h0 hγ hQ hs, sq_sqrt (by positivity), W]
      simp [Fin.sum_univ_two]
      field_simp)
  rw [← hb]
  congr 1
  funext z; simp [Fin.sum_univ_two]

/-- The entries of `tab:baselines`: variants (V1), (V2) and (V3) with the noise friction
`γₙ = σ² h / 2` and its estimate `g = σ̂² h / 2`. -/
theorem variants (h0 : 0 < h) (hγ : 0 < γ) (g : ℝ) :
    (h ^ 2 * σ ^ 2 + 0) / (2 * γ * h) = σ ^ 2 * h / 2 / γ ∧
    (h ^ 2 * σ ^ 2 + 2 * (γ - g) * h) / (2 * γ * h) = 1 + (σ ^ 2 * h / 2 - g) / γ ∧
    (h ^ 2 * σ ^ 2 + 2 * γ * h) / (2 * γ * h) = 1 + σ ^ 2 * h / 2 / γ := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- `prop:sghmc`(iii): for (V1) with the exact noise level, `γ = σ² h / 2` and `Q₀ = 0`, the
variance at the kick points is `1 + h² / (4 - h² - 2 γ h)`. -/
theorem kick_exact (h0 : 0 < h) (hγ : 0 < γ) (hs : h ^ 2 + 2 * γ * h < 4) (he : γ = σ ^ 2 * h / 2) :
    (h ^ 2 * σ ^ 2 + 0) * (2 - γ * h) / (γ * h * (4 - 2 * γ * h - h ^ 2)) =
      1 + h ^ 2 / (4 - h ^ 2 - 2 * γ * h) := by
  have hd : 0 < 4 - 2 * γ * h - h ^ 2 := by linarith
  have hd' : 0 < 4 - h ^ 2 - 2 * γ * h := by linarith
  have e : h ^ 2 * σ ^ 2 = 2 * γ * h := by rw [he]; ring
  rw [e, div_eq_iff (by positivity)]
  field_simp; ring

end RTS.Sghmc
