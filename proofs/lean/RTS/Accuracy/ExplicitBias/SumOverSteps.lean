import RTS.Accuracy.ExplicitBias.StationaryBiasExplicit

/-!
# The sum over the steps for any bound on the error of one step (paper: `lem:eb-sum`)

`NearBias.bias` contains the bound of `NearStep.one_step` on the error of one step. In `sum_steps` this bound is any number `ε₁` that holds for
all test functions, as in the paper, and `μ` is a law of the position. `bias_again` derives `NearBias.bias` from `sum_steps` and
`NearStep.one_step`. So the hypotheses of `sum_steps` hold in every case in which `NearBias.bias` is used.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.RvCSum

open RateTarget RatePair RateEnergy RateKernel RateTransport RateEss RandomStep NearAvg NearStep NearBias
open ChainStep (mid)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {ν : Measure β} [IsProbabilityMeasure ν]
variable {n : β → E → E} {K : β → E → E →L[ℝ] E} {pr : Measure E}
variable {U : E → ℝ} {s : E → E} {Ds : E → E →L[ℝ] E} {m M M₃ h c σ k ϑ Lx Lv ε₁ : ℝ} {x₀ : E}

/-- **Errors of single steps.** The cost `G` contracts by the factor `q` for coupled steps. It is at least the distance of the positions and at
most the local distance in the definition of the test functions `Tf`. The position after `j` steps converges to the law `μ` for every start.
If the error of one step is at most `ε₁` for every test function, then the means of `f` under `μ` and under the target differ by at most
`ε₁ / (1 - q)`. -/
theorem sum_steps (Q : Pot U s Ds m M M₃ x₀) (hp : pr = volume.tilted fun x => -U x) (cn : ∀ b, Continuous (n b)) (cK : ∀ b, Continuous (K b))
    (x0 : 0 ≤ Lx) (v0 : 0 ≤ Lv) {G : (E × E) × (E × E) → ℝ} (mG : Measurable G) {q : ℝ} (q0 : 0 < q) (q1 : q < 1)
    (con : ∀ p, ∫⁻ r, ENNReal.ofReal (G r) ∂rk (ν.prod (stdGaussian E)) (twin (Fs s n K h c σ)) p ≤ ENNReal.ofReal q * ENNReal.ofReal (G p))
    (lo : ∀ p, ‖p.1.1 - p.2.1‖ ≤ G p)
    (hi : ∀ p, G p ≤ (Lx * ‖mid h p.1 - mid h p.2‖ + Lv * ‖p.1.2 - p.2.2‖) * exp (ϑ / 2 * En U k h p.2))
    {μ : Measure E} [IsProbabilityMeasure μ] (i1 : Integrable (fun x => ‖x‖) μ)
    (lim : ∀ z, ∃ ρ C : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ C ∧ ∀ j : ℕ,
      ∃ R ∈ Cpl μ (((rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ^ j : Kernel (E × E) (E × E)) z).map Prod.fst),
        ∫⁻ p, ENNReal.ofReal ‖p.1 - p.2‖ ∂R ≤ ENNReal.ofReal (ρ ^ j * C))
    (one : ∀ g : E × E → ℝ, (∃ B, Tf U k h ϑ Lx Lv B g) →
      |∫ z, (∫ y, g y ∂rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) z) ∂pr.prod (stdGaussian E) - ∫ z, g z ∂pr.prod (stdGaussian E)| ≤ ε₁)
    {f : E → ℝ} (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) : |∫ x, f x ∂μ - ∫ x, f x ∂pr| ≤ ε₁ / (1 - q) := by
  haveI := NearMom.prob Q.T Q.zero Q.gr hp
  have mF := Fs_meas (h := h) (c := c) (σ := σ) Q.T.cont cn cK
  haveI : IsMarkovKernel (rk (ν.prod (stdGaussian E)) (Fs s n K h c σ)) := rk_markov mF
  have G0 : ∀ p, 0 ≤ G p := fun p => (norm_nonneg _).trans (lo p)
  have ε0 : 0 ≤ ε₁ := (abs_nonneg _).trans (one (fun _ => 0) ⟨0, ⟨fun _ => by simp, x0, v0, fun z w => by
    rw [sub_self, abs_zero]; positivity⟩⟩)
  have cL : ∀ {f : E → ℝ}, (∀ x y, |f x - f y| ≤ ‖x - y‖) → Continuous f := fun hf => cont_loc fun w => ⟨1, fun z => by rw [one_mul]; exact hf z w⟩
  -- bounded observables
  have bd : ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) → ∀ B, (∀ x, |f x| ≤ B) → |∫ x, f x ∂μ - ∫ x, f x ∂pr| ≤ ε₁ / (1 - q) := fun f hf B hB => by
    have cf : Continuous f := cL hf
    have mf : Measurable fun z : E × E => f z.1 := (cf.comp continuous_fst).measurable
    have lp : ∀ p : (E × E) × (E × E), |f p.1.1 - f p.2.1| ≤ G p := fun p => (hf _ _).trans (lo p)
    have T : ∀ j, Tf U k h ϑ Lx Lv ((q ^ j)⁻¹ * B) fun z => (q ^ j)⁻¹ * up (rk (ν.prod (stdGaussian E)) (Fs s n K h c σ)) (fun z : E × E => f z.1) j z := fun j =>
      { bd := fun z => by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos q0 j))]
          exact mul_le_mul_of_nonneg_left (NearTele.up_bdd (fun z : E × E => hB z.1) j z) (inv_pos.mpr (pow_pos q0 j)).le
        x0 := x0
        v0 := v0
        lip := fun z w => by
          rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos q0 j))]
          have a := mul_le_mul_of_nonneg_left (up_lip1 mF mG G0 q0.le con mf (fun z => hB z.1) lp j z w) (inv_pos.mpr (pow_pos q0 j)).le
          rw [inv_mul_cancel_left₀ (pow_pos q0 j).ne'] at a
          exact a.trans (hi (z, w)) }
    have e1 : ∫ z : E × E, f z.1 ∂μ.prod (stdGaussian E) = ∫ x, f x ∂μ := (NearMom.fst_int (NearTele.int_bdd cf.measurable hB)).2
    have e2 : ∫ z : E × E, f z.1 ∂pr.prod (stdGaussian E) = ∫ x, f x ∂pr := (NearMom.fst_int (NearTele.int_bdd cf.measurable hB)).2
    have l : ∀ z, Tendsto (fun j => up (rk (ν.prod (stdGaussian E)) (Fs s n K h c σ)) (fun z : E × E => f z.1) j z) atTop
        (𝓝 (∫ z : E × E, f z.1 ∂μ.prod (stdGaussian E))) := fun z => by
      obtain ⟨ρ, C, ρ0, ρ1, C0, b⟩ := lim z
      have a : ∀ j, |up (rk (ν.prod (stdGaussian E)) (Fs s n K h c σ)) (fun z : E × E => f z.1) j z - ∫ x, f x ∂μ| ≤ ρ ^ j * C := fun j => by
        obtain ⟨R, hR, r⟩ := b j
        have t := cpl1 hR cf.measurable hB (g := fun p => ‖p.1 - p.2‖) (fun p => hf _ _) (mul_nonneg (pow_nonneg ρ0 j) C0) r
        rw [integral_map measurable_fst.aemeasurable cf.aestronglyMeasurable] at t
        rw [abs_sub_comm]; exact t
      have t : Tendsto (fun j : ℕ => ρ ^ j * C) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ρ0 ρ1).mul_const C
      rw [e1, tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun j => by rw [Real.norm_eq_abs]; exact a j) t
    have t := NearTele.tele (a := pr.prod (stdGaussian E)) (f := fun z : E × E => f z.1) mf (fun z => hB z.1) l q0.le q1 ε0 fun j => by
      have o := one _ ⟨_, T j⟩
      simp only [integral_const_mul] at o
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos q0 j)), inv_mul_le_iff₀ (pow_pos q0 j)] at o
      rw [mul_comm ε₁]; exact o
    rwa [e1, e2] at t
  -- observables without a bound
  have ib : Integrable (fun x : E => ‖x‖) pr := NearMom.int_poly Q.T Q.zero Q.gr hp (f := fun x => ‖x‖) (by fun_prop) (B := 1 + ‖x₀‖) (k := 1) fun x => by
    rw [abs_of_nonneg (norm_nonneg _), pow_one]
    have a : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
      calc _ = ‖x₀ + (x - x₀)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    nlinarith [norm_nonneg x₀, norm_nonneg (x - x₀), mul_nonneg (norm_nonneg x₀) (norm_nonneg (x - x₀))]
  exact NearTele.unbdd i1 ib bd hf

variable {η L ℓ ε₂ : ℝ}

/-- `NearBias.bias` for `0 < q` from `sum_steps` and the bound of `NearStep.one_step`. -/
theorem bias_again (Q : Pot U s Ds m M M₃ x₀) (hp : pr = volume.tilted fun x => -U x) (N : Btc (fun b => ν.real {b}) n K h η L ℓ)
    (h0 : 0 ≤ h) (hM : M * h ^ 2 ≤ 1 / 2) (hη : h * η ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1) (hσ : σ ^ 2 = 1 - c ^ 2) (k0 : 0 ≤ k) (k1 : k ≤ 5 / 8)
    (θ0 : 0 ≤ ϑ) (θ1 : 32 * ϑ ≤ 1) (D1 : (1 : ℝ) ≤ Module.finrank ℝ E) (ε0 : 0 ≤ ε₂) (hε : ∀ b x, ϑ * ‖h • n b x‖ ^ 2 ≤ ε₂)
    (x0 : 0 ≤ Lx) (v0 : 0 ≤ Lv) {G : (E × E) × (E × E) → ℝ} (mG : Measurable G) {q : ℝ} (q0 : 0 < q) (q1 : q < 1)
    (con : ∀ p, ∫⁻ r, ENNReal.ofReal (G r) ∂rk (ν.prod (stdGaussian E)) (twin (Fs s n K h c σ)) p ≤ ENNReal.ofReal q * ENNReal.ofReal (G p))
    (hi : ∀ p, G p ≤ (Lx * ‖mid h p.1 - mid h p.2‖ + Lv * ‖p.1.2 - p.2.2‖) * exp (ϑ / 2 * En U k h p.2))
    (lo : ∀ p, ‖p.1.1 - p.2.1‖ ≤ G p) {μs : Measure (E × E)} [IsProbabilityMeasure μs]
    (lim : ∀ z, ∃ ρ C : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ C ∧ ∀ j : ℕ, ∃ R ∈ Cpl μs ((rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ^ j :
      Kernel (E × E) (E × E)) z), ∫⁻ p, ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂R ≤ ENNReal.ofReal (ρ ^ j * C))
    (i1 : Integrable (fun z => ‖z.1‖) μs) {f : E → ℝ} (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) :
    |∫ z, f z.1 ∂μs - ∫ x, f x ∂pr| ≤
      exp (12 * ϑ * Module.finrank ℝ E + 2 * ε₂) * del M M₃ h η L ℓ (Module.finrank ℝ E) Lx Lv / (1 - q) := by
  haveI : IsProbabilityMeasure (μs.map Prod.fst) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have cf : Continuous f := cont_loc fun w => ⟨1, fun z => by rw [one_mul]; exact hf z w⟩
  have r := sum_steps (ν := ν) (μ := μs.map Prod.fst) Q hp N.cn N.cK x0 v0 mG q0 q1 con lo hi
    ((integrable_map_measure continuous_norm.aestronglyMeasurable measurable_fst.aemeasurable).mpr i1) (fun z => by
      obtain ⟨ρ, C, ρ0, ρ1, C0, b⟩ := lim z
      refine ⟨ρ, C, ρ0, ρ1, C0, fun j => ?_⟩
      obtain ⟨R, hR, r⟩ := b j
      have mm : Measurable (Prod.map Prod.fst Prod.fst : (E × E) × (E × E) → E × E) := measurable_fst.prodMap measurable_fst
      refine ⟨R.map (Prod.map Prod.fst Prod.fst), ⟨?_, ?_⟩, ?_⟩
      · rw [Measure.map_map measurable_fst mm, ← hR.1, Measure.map_map measurable_fst measurable_fst]; rfl
      · rw [Measure.map_map measurable_snd mm, ← hR.2, Measure.map_map measurable_fst measurable_snd]; rfl
      · rw [lintegral_map (by fun_prop) mm]; exact r)
    (fun g hg => by obtain ⟨B, T⟩ := hg; exact one_step Q hp N T h0 hM hη c0 c1 hσ k0 k1 θ0 θ1 D1 ε0 hε) hf
  rwa [integral_map measurable_fst.aemeasurable cf.aestronglyMeasurable] at r

end RTS.RvCSum
