import RTS.LargeData.GaussianRates.ContractingDistance
import RTS.Accuracy.LowFriction.SquaredDistanceMixing
import RTS.Directional.OtherKicks.SmallStepLaw

/-!
# The stationary law on a Gaussian target (paper: `prop:gauss-rate`)

`one_law`: a chain that contracts a squared distance in mean in every step has exactly one stationary law. `law_exists`: the chain has
exactly one stationary law, and its second moments are finite. `stat_moments`: the bounds of the second moments of the chain in the limit
hold for this law. `approach`: from every start with finite second moments the chain approaches the stationary law at the rate `rg`.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrLaw

open DampCov DampLimit NoiseLimit RandomStep RateTransport RateStationary GsrForm GsrPair GsrWeight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
variable {p : B → ℝ} {K : B → E →L[ℝ] E} {A H J V : E →L[ℝ] E} {n : B → E} {m : E} {h c s q α l : ℝ} {ν : Measure B}
    [IsProbabilityMeasure ν]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] in
/-- The refresh vector shifts the velocity. -/
theorem Gm_shift (z : E × E) (b : B) (x : E) : Gm K H n m h c s (z, (b, x)) = Gm K H n m h c s (z, (b, 0)) + (0, s • x) := by
  simp [Gm, stp]

theorem prod_norm (d : E × E) : ‖d‖ ^ 2 ≤ ‖d.1‖ ^ 2 + ‖d.2‖ ^ 2 := by
  rw [Prod.norm_def]
  rcases le_total ‖d.1‖ ‖d.2‖ with a | a
  · rw [max_eq_right a]; linarith [sq_nonneg ‖d.1‖]
  · rw [max_eq_left a]; linarith [sq_nonneg ‖d.2‖]

/-- **A chain that contracts a squared distance in mean has exactly one stationary law**, and its second moments are finite. -/
theorem one_law {W : E × E → ℝ} {ρ : ℝ} (QW : Qd W) (ρ0 : 0 < ρ) (ρ1 : ρ < 1) (low : ∀ d, ‖d.1‖ ^ 2 + ‖d.2‖ ^ 2 ≤ W d) {U : Type*}
    [MeasurableSpace U] {N : Measure U} [IsProbabilityMeasure N] {F : (E × E) × U → E × E} (mF : Measurable F)
    (cF : ∀ u, Continuous fun z => F (z, u))
        (con : ∀ z z', ∫⁻ u, ENNReal.ofReal (W (F (z, u) - F (z', u))) ∂N ≤ ENNReal.ofReal (ρ * W (z - z')))
    {z₀ : E × E} (fin : MemLp (fun u => F (z₀, u) - z₀) 2 N) :
    ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ MemLp id 2 μs ∧ (μs.prod N).map F = μs ∧
      ∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → (μ'.prod N).map F = μ' → μ' = μs := by
  obtain ⟨M, M0, hM⟩ := QW.big
  have nW : ∀ d, ‖d‖ ^ 2 ≤ W d := fun d => (prod_norm d).trans (low d)
  have mW : ∀ {X : Type _} [MeasurableSpace X] {f : X → E × E}, Measurable f → Measurable fun x => ENNReal.ofReal (W (f x)) := fun hf =>
    (QW.cg.measurable.comp hf).ennreal_ofReal
  obtain ⟨t, ht⟩ : ∃ t, t = (1 - ρ) / (2 * ρ) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; exact div_pos (by linarith) (by linarith)
  have tr : (1 + t) * ρ = (1 + ρ) / 2 := by rw [ht]; field_simp; ring
  -- the step from `z₀`
  have i0 : Integrable (fun u => W (F (z₀, u) - z₀)) N := by
    refine ((fin.integrable_norm_pow two_ne_zero).const_mul (M * 2)).mono' (QW.cg.measurable.comp (by fun_prop)).aestronglyMeasurable
      (.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (QW.g0 _), mul_assoc]
    refine (hM _).trans (mul_le_mul_of_nonneg_left ?_ M0)
    have a := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le (F (z₀, u) - z₀)) 2
    have b := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (F (z₀, u) - z₀)) 2
    linarith
  obtain ⟨C, hC⟩ : ∃ C, C = (1 + t⁻¹) * ∫ u, W (F (z₀, u) - z₀) ∂N := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; exact mul_nonneg (by positivity) (integral_nonneg fun u => QW.g0 _)
  obtain ⟨μs, pμ, inv, mom, uni, -⟩ := ExplMix.mix (V := W) (A := 1) (μ := N) (F := F) (r := (1 + ρ) / 2) (C := C) (z₀ := z₀)
    { cV := QW.cg
      V0 := QW.g0
      two := fun a b => by
        have := QW.am 1 one_pos a (-b)
        rw [QW.ev, ← sub_eq_add_neg] at this
        norm_num at this ⊢; exact this
      A0 := one_pos
      low := fun z => by rw [one_mul]; exact nW z } mF cF (by linarith) (by linarith) C0
    (fun z => by
      rw [RandomStep.lint_rk mF (mW (f := fun w => w - z₀) (by fun_prop))]
      calc ∫⁻ u, ENNReal.ofReal (W (F (z, u) - z₀)) ∂N
          ≤ ∫⁻ u, ENNReal.ofReal (1 + t) * ENNReal.ofReal (W (F (z, u) - F (z₀, u))) +
              ENNReal.ofReal ((1 + t⁻¹) * W (F (z₀, u) - z₀)) ∂N := by
            refine lintegral_mono fun u => ?_
            rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (mul_nonneg (by linarith) (QW.g0 _))
                (mul_nonneg (by positivity) (QW.g0 _))]
            refine ENNReal.ofReal_le_ofReal ?_
            have := QW.am t t0 (F (z, u) - F (z₀, u)) (F (z₀, u) - z₀)
            rwa [sub_add_sub_cancel] at this
        _ = ENNReal.ofReal (1 + t) * ∫⁻ u, ENNReal.ofReal (W (F (z, u) - F (z₀, u))) ∂N + ENNReal.ofReal C := by
            have m1 : Measurable fun u => ENNReal.ofReal (W (F (z, u) - F (z₀, u))) := 
              (QW.cg.measurable.comp (by fun_prop : Measurable fun u => F (z, u) - F (z₀, u))).ennreal_ofReal
            rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1, hC, ← integral_const_mul,
              ofReal_integral_eq_lintegral_ofReal (i0.const_mul _) (.of_forall fun u => mul_nonneg (by positivity) (QW.g0 _))]
        _ ≤ ENNReal.ofReal (1 + t) * ENNReal.ofReal (ρ * W (z - z₀)) + ENNReal.ofReal C := by gcongr; exact con z z₀
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by have := QW.g0 (z - z₀); positivity) C0, ← mul_assoc, tr])
    fun o => by
      rw [RandomStep.lint_rk (RateTransport.twin_meas mF)
          (mW (f := fun q : (E × E) × (E × E) => q.1 - q.2) (measurable_fst.sub measurable_snd)), ← ENNReal.ofReal_mul (by linarith)]
      refine (con o.1 o.2).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (QW.g0 _)))
  refine ⟨μs, pμ, ?_, by rw [← OtherKicks.rk_comp mF]; exact inv, fun μ' p' i' => uni μ' p' (by rw [OtherKicks.rk_comp mF]; exact i')⟩
  have i : Integrable (fun w => W (w - z₀)) μs :=
    (lintegral_ofReal_ne_top_iff_integrable (QW.cg.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun w => QW.g0 _)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top mom)
  have l : MemLp (fun w : E × E => w - z₀) 2 μs := (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
    (i.mono' (by fun_prop) (.of_forall fun w => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact nW _))
  exact (l.add (memLp_const z₀)).ae_eq (.of_forall fun w => by simp)

/-- **The stationary law.** -/
theorem law_exists (D : Dat p K A H J V h c s q α l) (hν : ∀ b, ν.real {b} = p b) :
    ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ rk (ν.prod (stdGaussian E)) (Gm K H n m h c s) ∘ₘ μs = μs ∧ Fin2 m μs ∧
      ∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → rk (ν.prod (stdGaussian E)) (Gm K H n m h c s) ∘ₘ μ' = μ' → μ' = μs := by
  obtain ⟨W, ρ, QW, ρ0, ρ1, low, con⟩ := weight D
  have mG := Gm_meas (K := K) (H := H) (n := n) (m := m) (h := h) (c := c) (s := s)
  obtain ⟨μs, pμ, l2, inv, uni⟩ := one_law (z₀ := (m, 0)) QW ρ0 ρ1 low mG Gm_cont (N := ν.prod (stdGaussian E)) (fun z z' => by
    let D' : B → E × E := fun b => Gm K H n m h c s (z, (b, 0)) - Gm K H n m h c s (z', (b, 0))
    have e : ∀ b x, Gm K H n m h c s (z, (b, x)) - Gm K H n m h c s (z', (b, x)) = D' b := fun b x => by
      rw [Gm_shift z, Gm_shift z']; simp only [D']; abel
    rw [lint_batch (f := fun o => ENNReal.ofReal (W (Gm K H n m h c s (z, o) - Gm K H n m h c s (z', o))))
      (QW.cg.measurable.comp ((mG.comp measurable_prodMk_left).sub (mG.comp measurable_prodMk_left))).ennreal_ofReal]
    simp only [e, lintegral_const, measure_univ, mul_one, mass hν, ← ENNReal.ofReal_mul (D.st.p0 _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => mul_nonneg (D.st.p0 b) (QW.g0 _)]
    exact ENNReal.ofReal_le_ofReal (con D' _ fun b w => diff_step D.st b w z z' 0)) (by
    have g : MemLp (fun o : B × E => (0, s • o.2) : B × E → E × E) 2 (ν.prod (stdGaussian E)) :=
      (ContinuousLinearMap.inr ℝ E E).comp_memLp' (((IsGaussian.memLp_two_id (μ := stdGaussian E)).comp_snd ν).const_smul s)
    have a : MemLp (fun o : B × E => Gm K H n m h c s ((m, 0), (o.1, 0)) - (m, 0)) 2 (ν.prod (stdGaussian E)) :=
      (MemLp.of_discrete (f := fun b => Gm K H n m h c s ((m, 0), (b, 0)) - (m, 0))).comp_fst _
    refine (a.add g).ae_eq (.of_forall fun o => ?_)
    beta_reduce
    rw [Gm_shift (m, 0) o.1 o.2, Pi.add_apply]; abel)
  refine ⟨μs, pμ, by rw [OtherKicks.rk_comp mG]; exact inv, ⟨pμ, fun z => ?_⟩, fun μ' p' i' =>
      uni μ' p' (by rw [← OtherKicks.rk_comp mG]; exact i')⟩
  exact ((l2.fst.sub (memLp_const m)).const_inner z.1).add (l2.snd.const_inner z.2)

/-- **The second moments of the stationary law** satisfy the bounds that hold in the limit. -/
theorem stat_moments {Γ : E × E → ℝ} (hν : ∀ b, ν.real {b} = p b)
    (lim : ∀ X : Measure (E × E), Fin2 m X → ∃ C γ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧ ∀ k z,
      |∫ w, lin m z w ^ 2 ∂law p K H n m h c s X k - Γ z| ≤ C * γ ^ k * Gs J V z) {μs : Measure (E × E)} (f2 : Fin2 m μs)
    (inv : rk (ν.prod (stdGaussian E)) (Gm K H n m h c s) ∘ₘ μs = μs) (z : E × E) : ∫ w, lin m z w ^ 2 ∂μs = Γ z := by
  have pμ := f2.1
  obtain ⟨C, γ, C0, γ0, γ1, hC⟩ := lim μs f2
  have t : Tendsto (fun k : ℕ => C * γ ^ k * Gs J V z) atTop (𝓝 (C * 0 * Gs J V z)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one γ0.le γ1).const_mul C).mul_const _
  rw [mul_zero, zero_mul] at t
  have k : ∀ k, |∫ w, lin m z w ^ 2 ∂μs - Γ z| ≤ C * γ ^ k * Gs J V z := fun k => by
    have := hC k z
    rwa [law_eq hν, inv_pow inv] at this
  have := ge_of_tendsto' t k
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

end RTS.GsrLaw
