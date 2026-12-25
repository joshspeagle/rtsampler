import RTS.LargeData.LongRuns.GuardedChainEveryNumber
import RTS.LargeData.Window.JoinCouplings
import RTS.LargeData.ReferencePath.PairCorrectedPosition
import RTS.Directional.Harris.HarrisExplicitRate

/-!
# The stationary law of the chain with a safeguard (paper: `prop:long-runs`)

From every state the refresh vector takes the next midpoint out of the ball with a positive probability, and then the chain returns to the point `q₀`. So the point `(q₀, 0)` is an atom of
the chain, and with the bound for the moments of the velocity there is exactly one stationary law.

* `exit_pos`: a standard normal vector is long with a positive probability;
* `atom`: a guarded chain with a drift inequality and an exit probability that is bounded below on the level sets of `V` has exactly one stationary law;
* `stat`: the chain of the comparison with the safeguard.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigLongStat

open BigDefs BigLongRun BigLongGuard GrowRuns RandomStep BigWinGlue BiasHarris
open ChainStep (mid)
open CostSequential (draws)

section atom

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ] {S : Set Z} {z₀ : Z} {F : Z → W → Z} {V : Z → ℝ} {a b : ℝ}

/-- **The guarded chain has exactly one stationary law.** The drift inequality holds on `S`, and `V z₀ = 0`. On every level set of `V` the probability of a step out of `S` is at least a
positive number. Then the chain returns to `z₀` with at least this probability, and the theorem of Harris applies. -/
theorem atom (mS : MeasurableSet S) (mF : Measurable fun q : Z × W => F q.1 q.2) (mV : Measurable V) (V0 : ∀ z, 0 ≤ V z) (Vz : V z₀ = 0) (a0 : 0 < a) (a1 : a ≤ 1)
    (b0 : 0 ≤ b) (dr : ∀ z ∈ S, ∫⁻ w, ENNReal.ofReal (V (F z w)) ∂ρ ≤ ENNReal.ofReal ((1 - a) * V z + b))
    (exit : ∀ R : ℝ, ∃ p : ℝ, 0 < p ∧ ∀ z ∈ S, V z ≤ R → ENNReal.ofReal p ≤ ρ {w | F z w ∉ S}) :
    ∃ μ₁ : Measure Z, IsProbabilityMeasure μ₁ ∧ (μ₁.prod (draws ρ)).map (fun o => run (gd S z₀ F) o.1 o.2 1) = μ₁ ∧
      ∀ μ : Measure Z, IsProbabilityMeasure μ → (μ.prod (draws ρ)).map (fun o => run (gd S z₀ F) o.1 o.2 1) = μ → μ = μ₁ := by
  have ne : Nonempty Z := ⟨z₀⟩
  have mg := gd_meas (z₀ := z₀) mS mF
  obtain ⟨T, hT⟩ : ∃ T, T = rk ρ fun q : Z × W => gd S z₀ F q.1 q.2 := ⟨_, rfl⟩
  have pT : IsMarkovKernel T := by rw [hT]; exact rk_markov mg
  have one : ∀ μ : Measure Z, IsProbabilityMeasure μ → (μ.prod (draws ρ)).map (fun o => run (gd S z₀ F) o.1 o.2 1) = T ∘ₘ μ := fun μ _ => by
    rw [law_run mg μ 1, pow_one, hT]
  have κ0 : 0 ≤ 1 - a := by linarith
  have mz : ∀ z, Measurable fun w => gd S z₀ F z w := fun z => mg.comp measurable_prodMk_left
  have Tz : ∀ z, T z = ρ.map fun w => gd S z₀ F z w := fun z => by rw [hT]; exact rk_apply mg z
  -- the drift inequality for all states
  have D : Drift T (fun z => 1 + V z) (1 - a) (a + b) := by
    refine ⟨measurable_const.add mV, fun z => by linarith [V0 z], κ0, by linarith, by linarith, fun z => ?_⟩
    have mV1 : Measurable fun y => ENNReal.ofReal (1 + V y) := (measurable_const.add mV).ennreal_ofReal
    rw [Tz, lintegral_map mV1 (mz z)]
    have vz := V0 z
    by_cases hz : z ∈ S
    · have pt : ∀ w, ENNReal.ofReal (1 + V (gd S z₀ F z w)) ≤ ENNReal.ofReal (V (F z w)) + ENNReal.ofReal 1 := fun w => by
        have vw := V0 (F z w)
        rw [← ENNReal.ofReal_add vw zero_le_one]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hw : F z w ∈ S
        · rw [gd_pos hz hw]; linarith
        · rw [gd_neg fun k => hw k.2, Vz]; linarith
      refine (lintegral_mono pt).trans ?_
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      refine (add_le_add_left (dr z hz) _).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) zero_le_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · have : ∀ w, V (gd S z₀ F z w) = 0 := fun w => by rw [gd_neg fun k => hz k.1, Vz]
      simp only [this]
      rw [lintegral_const, measure_univ, mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_nonneg κ0 vz
      linarith
  -- the atom
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * ((a + b) / (1 - (1 - a))) / (1 - (1 - a)) + 1 := ⟨_, rfl⟩
  obtain ⟨p, p0, hp⟩ := exit R
  have p'0 : 0 < min p 1 := lt_min p0 one_pos
  obtain ⟨C', ρ', -, -, -, main⟩ := ergodic (X := Z) (lam := 1 - a) (K := a + b) (R := R) κ0 (by linarith) (by linarith) p'0 (n₀ := 1) le_rfl hR.ge
  have low : ∀ z, 1 + V z ≤ R → ENNReal.ofReal (min p 1) • dirac z₀ ≤ (T ^ 1) z := fun z hz => by
    rw [pow_one]
    refine Measure.le_iff.mpr fun A mA => ?_
    rw [Measure.smul_apply, smul_eq_mul, dirac_apply' _ mA]
    by_cases h0 : z₀ ∈ A
    swap
    · rw [Set.indicator_of_notMem h0, mul_zero]; exact zero_le
    rw [Set.indicator_of_mem h0, Pi.one_apply, mul_one, Tz, Measure.map_apply (mz z) mA]
    by_cases hs : z ∈ S
    · refine (ENNReal.ofReal_le_ofReal (min_le_left p 1)).trans ((hp z hs (by linarith)).trans (measure_mono fun w hw => ?_))
      change gd S z₀ F z w ∈ A
      rw [gd_neg fun k => hw k.2]; exact h0
    · have : (fun w => gd S z₀ F z w) ⁻¹' A = Set.univ := by
        ext w
        simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        rw [gd_neg fun k => hs k.1]; exact h0
      rw [this, measure_univ]
      exact (ENNReal.ofReal_le_ofReal (min_le_right p 1)).trans_eq ENNReal.ofReal_one
  obtain ⟨μ₁, p₁, inv, uni, -, -⟩ := main T (fun z => 1 + V z) D ⟨ENNReal.ofReal (min p 1) • dirac z₀, by simp, low⟩
  exact ⟨μ₁, p₁, (one μ₁ p₁).trans inv, fun μ pμ h => uni μ pμ ((one μ pμ).symm.trans h)⟩

end atom

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- A standard normal vector is longer than `L` with a positive probability. -/
theorem exit_pos (L : ℝ) : 0 < stdGaussian E {ζ | L < ‖ζ‖} := by
  obtain ⟨w, hw⟩ := exists_norm_eq E zero_le_one
  have law := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ w)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, hw] at law
  have v : ((1 : ℝ) ^ 2).toNNReal ≠ 0 := by norm_num
  have pos : gaussianReal 0 ((1 : ℝ) ^ 2).toNNReal (Set.Ioi L) ≠ 0 := fun h => by
    have := gaussianReal_absolutelyContinuous' 0 v h
    simp at this
  rw [← law, Measure.map_apply (by fun_prop) measurableSet_Ioi] at pos
  refine (pos_iff_ne_zero.mpr pos).trans_le (measure_mono fun ζ hζ => ?_)
  have k : L < ⟪w, ζ⟫ := hζ
  have := real_inner_le_norm w ζ
  rw [hw, one_mul] at this
  exact k.trans_le this

variable {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] {p : B → ℝ} {H : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E}
  {m q₀ : E} {h c σ e C α : ℝ}

/-- **The chain with the safeguard has exactly one stationary law**, for every radius `r'` of the safeguard, if the refresh is not switched off. -/
theorem stat (D : Cmp p H s n K m q₀ h c σ e C α) (σ1 : 0 < σ) (ν : Measure B) [IsProbabilityMeasure ν] (hν : ∀ b, ν.real {b} = p b) {r' : ℝ} (r'0 : 0 < r')
    {F : E × E → B × E → E × E} (mF : Measurable fun q : (E × E) × (B × E) => F q.1 q.2) (hF : ∀ z ∈ ball h q₀ r', ∀ w, F z w = F1 s n K h c σ z w) :
    ∃ μ₁ : Measure (E × E), IsProbabilityMeasure μ₁ ∧ (μ₁.prod (draws (ν.prod (stdGaussian E)))).map (fun o => run (gd (ball h q₀ r') (q₀, 0) F) o.1 o.2 1) = μ₁ ∧
      ∀ μ : Measure (E × E), IsProbabilityMeasure μ → (μ.prod (draws (ν.prod (stdGaussian E)))).map (fun o => run (gd (ball h q₀ r') (q₀, 0) F) o.1 o.2 1) = μ →
        μ = μ₁ := by
  obtain ⟨L, L0, vl⟩ := BigLongPow.vel (E := E) 2 (C := C) D.α0
  have a0 := D.α0
  have a1 := D.α1
  have h0 := D.h0
  have c0 := D.c0
  have c1 := D.c1
  have C1 := D.C1
  refine atom (V := fun z : E × E => ‖z.2‖ ^ 4) (a := α / 4) (b := L) (ball_meas h q₀ r') mF (continuous_snd.norm.pow 4).measurable (fun z => by positivity) (by simp)
    (by positivity) (by linarith) L0 (fun z hz => by simp only [hF z hz]; exact vl D ν hν z) fun R => ?_
  -- the probability of an exit
  obtain ⟨k, hk⟩ : ∃ k, k = h / 2 * σ := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = (2 * r' + h * (1 + |R| + 2 * C)) / k := ⟨_, rfl⟩
  have pos := exit_pos (E := E) M
  refine ⟨(stdGaussian E).real {ζ | M < ‖ζ‖}, ENNReal.toReal_pos pos.ne' (measure_ne_top _ _), fun z hz hR => ?_⟩
  rw [ofReal_measureReal]
  have e1 : stdGaussian E {ζ | M < ‖ζ‖} = (ν.prod (stdGaussian E)) (Set.univ ×ˢ {ζ | M < ‖ζ‖}) := by rw [Measure.prod_prod, measure_univ, one_mul]
  rw [e1]
  refine measure_mono fun w hw => ?_
  obtain ⟨b, ζ⟩ := w
  have hζ : M < ‖ζ‖ := hw.2
  intro hin
  rw [hF z hz] at hin
  have hin' : ‖mid h (F1 s n K h c σ z (b, ζ)) - q₀‖ ≤ r' := hin
  have hz' : ‖mid h z - q₀‖ ≤ r' := hz
  have v1 : ‖z.2‖ ≤ 1 + |R| := by
    by_contra x
    rw [not_le] at x
    have y1 : 1 ≤ ‖z.2‖ := by linarith [abs_nonneg R]
    have y2 : ‖z.2‖ ≤ ‖z.2‖ ^ 4 := le_self_pow₀ y1 (by norm_num)
    have y3 : ‖z.2‖ ^ 4 ≤ R := hR
    linarith [le_abs_self R]
  have v2 := BigPairPos.vk_le D b (mid h z) z.2
  have eq : k • ζ = (mid h (F1 s n K h c σ z (b, ζ)) - q₀) - (mid h z - q₀) - (h * (1 + c) / 2) • RatePair.vk s n K h b (mid h z) z.2 := by
    rw [F1, RateEnergy.Fs_mid, hk]; abel
  have k1 : k * ‖ζ‖ ≤ r' + r' + h * (1 + |R| + 2 * C) := by
    calc k * ‖ζ‖ = ‖k • ζ‖ := by rw [norm_smul, norm_of_nonneg k0.le]
      _ ≤ ‖mid h (F1 s n K h c σ z (b, ζ)) - q₀‖ + ‖mid h z - q₀‖ + ‖(h * (1 + c) / 2) • RatePair.vk s n K h b (mid h z) z.2‖ := by
          rw [eq]; exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ _ := by
          rw [norm_smul, norm_of_nonneg (by positivity)]
          have : h * (1 + c) / 2 * ‖RatePair.vk s n K h b (mid h z) z.2‖ ≤ h * (1 + |R| + 2 * C) := by
            refine mul_le_mul (by nlinarith) (by linarith) (norm_nonneg _) h0.le
          linarith
  rw [hM, div_lt_iff₀ k0] at hζ
  linarith

end RTS.BigLongStat
