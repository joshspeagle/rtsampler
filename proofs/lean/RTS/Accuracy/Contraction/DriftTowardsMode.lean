import RTS.Accuracy.Contraction.ChainAsRandomMap
import RTS.Directional.NoiseLimit.NoiseLimitRule

/-!
# The drift towards the mode (paper: `thm:contraction`)

`Vr` is the squared twisted distance of a state to the state at rest in the mode `x₀`. One step multiplies its mean by `1 - lam` and adds
the constant `CV`, which is proportional to the dimension and to the variance of the noise at the mode.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RateDrift

open RateForm RateTarget RatePair RateEnergy RateKernel ChainStep RandomStep

section refresh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {κ : ι → ℝ} {c θ κ₀ κ₁ : ℝ}

/-- **The refresh** adds a constant to the mean of the twisted distance. -/
theorem MM_ref (P : Par c θ κ₀ κ₁ κ) (h σ : ℝ) (X Y : E) :
    ∫⁻ ζ, ENNReal.ofReal (MM e κ c θ κ₁ (X + (h / 2 * σ) • ζ) (Y + σ • ζ)) ∂stdGaussian E ≤
      ENNReal.ofReal (MM e κ c θ κ₁ X Y + σ ^ 2 * Module.finrank ℝ E * (h ^ 2 / 2 + 5 * (θ ^ 2 / (1 - c * κ₁)))) := by
  have g := fun i => NoiseLimit.gm (e i)
  let A : ι → ℝ := fun i => mu c θ (1 - c * κ₁) (κ i) ⟪e i, X⟫ ⟪e i, Y⟫
  let B : ι → ℝ := fun i => mu c θ (1 - c * κ₁) (κ i) (⟪e i, X⟫ + h / 2 * σ) (⟪e i, Y⟫ + σ) - mu c θ (1 - c * κ₁) (κ i) ⟪e i, X⟫ ⟪e i, Y⟫ -
    mu c θ (1 - c * κ₁) (κ i) (h / 2 * σ) σ
  let C : ι → ℝ := fun i => mu c θ (1 - c * κ₁) (κ i) (h / 2 * σ) σ
  let q : ι → E → ℝ := fun i ζ => A i + B i * ⟪e i, ζ⟫ + C i * ⟪e i, ζ⟫ ^ 2
  have ex : ∀ ζ, MM e κ c θ κ₁ (X + (h / 2 * σ) • ζ) (Y + σ • ζ) = ∑ i, q i ζ := fun ζ => by
    unfold MM
    refine sum_congr rfl fun i _ => ?_
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, mu_line]
  have i1 : ∀ i, Integrable (fun ζ : E => ⟪e i, ζ⟫) (stdGaussian E) := fun i => (g i).1.integrable (by norm_num)
  have i2 : ∀ i, Integrable (fun ζ : E => ⟪e i, ζ⟫ ^ 2) (stdGaussian E) := fun i => (g i).1.integrable_sq
  have j1 : ∀ i, Integrable (fun ζ : E => A i + B i * ⟪e i, ζ⟫) (stdGaussian E) := fun i =>
    (integrable_const _).add ((i1 i).const_mul _)
  have j2 : ∀ i, Integrable (fun ζ : E => C i * ⟪e i, ζ⟫ ^ 2) (stdGaussian E) := fun i => (i2 i).const_mul _
  have iq : ∀ i, Integrable (q i) (stdGaussian E) := fun i => (j1 i).add (j2 i)
  have vq : ∀ i, ∫ ζ, q i ζ ∂stdGaussian E = mu c θ (1 - c * κ₁) (κ i) ⟪e i, X⟫ ⟪e i, Y⟫ + mu c θ (1 - c * κ₁) (κ i) (h / 2 * σ) σ := fun i => by
    have e1 : ∫ ζ, q i ζ ∂stdGaussian E = ∫ ζ, (A i + B i * ⟪e i, ζ⟫) ∂stdGaussian E + ∫ ζ, C i * ⟪e i, ζ⟫ ^ 2 ∂stdGaussian E :=
      integral_add (j1 i) (j2 i)
    have e2 : ∫ ζ, (A i + B i * ⟪e i, ζ⟫) ∂stdGaussian E = ∫ _ζ : E, A i ∂stdGaussian E + ∫ ζ, B i * ⟪e i, ζ⟫ ∂stdGaussian E :=
      integral_add (integrable_const _) ((i1 i).const_mul _)
    rw [e1, e2, integral_const_mul, integral_const_mul, (g i).2.1, (g i).2.2, (e.orthonormal.1 i), integral_const, probReal_univ]
    simp only [A, C]
    simp
  simp only [ex]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun i _ => iq i)
    (.of_forall fun ζ => (MM_nonneg P _ _).trans_eq (ex ζ)), integral_finsetSum _ fun i _ => iq i]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [vq]
  rw [sum_add_distrib]
  refine add_le_add le_rfl ?_
  refine (sum_le_sum fun i _ => mu_ref P.c0 P.gap (P.gk i) (P.k0 i) (P.k1 i) h σ).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Module.finrank_eq_card_basis e.toBasis, nsmul_eq_mul]; ring

end refresh

section drift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι] [Nonempty ι] {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  {e : OrthonormalBasis ι ℝ E} {κ : ι → ℝ} {c σ h κ₀ κ₁ m M χ L ℓ : ℝ} {n : β → E → E} {K : β → E → E →L[ℝ] E} {s : E → E}
  {ν : Measure β} [IsProbabilityMeasure ν]

/-- The squared twisted distance to the state at rest in `x₀`. -/
noncomputable def Vr (e : OrthonormalBasis ι ℝ E) (κ : ι → ℝ) (c h κ₁ : ℝ) (x₀ : E) (z : E × E) : ℝ :=
  MM e κ c (h * (1 + c) / 2) κ₁ (mid h z - x₀) z.2

/-- The constant of the drift: `V₀` is the variance of the noise at the mode and `D` the dimension. -/
noncomputable def CV (c σ h κ₁ V₀ D : ℝ) : ℝ :=
  72 * ((h * (1 + c) / 2) ^ 2 / (1 - c * κ₁)) * (h ^ 2 * V₀) + σ ^ 2 * D * (h ^ 2 / 2 + 5 * ((h * (1 + c) / 2) ^ 2 / (1 - c * κ₁)))

theorem weights (ν : Measure β) [IsProbabilityMeasure ν] : ∑ b, ν.real {b} = 1 := by
  have := sum_measureReal_singleton (μ := ν) Finset.univ
  rwa [coe_univ, probReal_univ] at this

/-- **The drift.** -/
theorem drift (P : Par c (h * (1 + c) / 2) κ₀ κ₁ κ) (N : Dmp (fun b => ν.real {b}) e κ n K χ L ℓ) (T : Tgt s m M)
    (H : Cond c (h * (1 + c) / 2) h κ₁ m M χ ℓ) (cn : ∀ b, Continuous (n b)) (cK : ∀ b, Continuous (K b)) {x₀ : E} (h0 : s x₀ = 0)
    {V₀ : ℝ} (hV : ∑ b, ν.real {b} * ‖n b x₀‖ ^ 2 ≤ V₀) (z : E × E) :
    ∫⁻ w, ENNReal.ofReal (Vr e κ c h κ₁ x₀ w) ∂rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) z ≤
      ENNReal.ofReal ((1 - lam c (h * (1 + c) / 2) h κ₀ m) * Vr e κ c h κ₁ x₀ z + CV c σ h κ₁ V₀ (Module.finrank ℝ E)) := by
  have cV : Continuous (Vr e κ c h κ₁ x₀) := by unfold Vr MM mu mid; fun_prop
  obtain ⟨R, hR⟩ : ∃ R, R = σ ^ 2 * Module.finrank ℝ E * (h ^ 2 / 2 + 5 * ((h * (1 + c) / 2) ^ 2 / (1 - c * κ₁))) := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by have := P.gap; rw [hR]; positivity
  rw [lint_F T.cont cn cK cV.measurable.ennreal_ofReal]
  have one : ∀ b, ν {b} * ∫⁻ ζ, ENNReal.ofReal (Vr e κ c h κ₁ x₀ (Fs s n K h c σ (z, (b, ζ)))) ∂stdGaussian E ≤
      ENNReal.ofReal (ν.real {b} * (MM e κ c (h * (1 + c) / 2) κ₁ (mid h z - x₀ + (h * (1 + c) / 2) • vk s n K h b (mid h z) z.2)
        (c • vk s n K h b (mid h z) z.2) + R)) := fun b => by
    rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
    gcongr
    refine le_trans (le_of_eq (lintegral_congr fun ζ => ?_)) ((MM_ref (e := e) P h σ _ _).trans (le_of_eq (by rw [hR])))
    rw [Vr, Fs_mid, Fs_vel]
    congr 2; abel
  refine (sum_le_sum fun b _ => one b).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => mul_nonneg measureReal_nonneg (add_nonneg (MM_nonneg P _ _) R0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have sp : ∀ X : β → ℝ, ∑ b, ν.real {b} * (X b + R) = ∑ b, ν.real {b} * X b + R := fun X => by
    rw [← one_mul R, ← weights ν, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun b _ => by rw [← sum_mul, weights]; ring
  rw [sp]
  have := rest_ms P N T H h0 hV (mid h z) z.2
  rw [CV, ← hR, Vr]
  linarith

end drift

end RTS.RateDrift
