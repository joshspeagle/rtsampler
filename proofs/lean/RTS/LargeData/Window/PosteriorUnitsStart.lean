import RTS.LargeData.ReferencePath.LargeDataDefs

/-!
# The start of a run in the units of the posterior (paper: `thm:large-data`)

The start of a run may have any law `μ` with a bounded fourth moment of the scaled position `√N (y - m)` at the middle of the first step and of the velocity. The energy that enters
`prop:gauss-rate` then has a bound that does not depend on `N`.

* `fin2_of`: a law with a finite mean of `|x - m|² + |v|²` has finite second moments.
* `start_energy`: the bound of the energy.
* `start_fin2`: the second moments of the start are finite.
* `far_le`: from the means of the squared coordinates to the probability of a large distance.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigWinStart

open NoiseLimit (Fin2 lin)
open ChainStep (mid)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure (E × E)} {m : E}

/-- A law with a finite mean of `|x - m|² + |v|²` has finite second moments. -/
theorem fin2_of [IsProbabilityMeasure μ] (h : ∫⁻ o, ENNReal.ofReal (‖o.1 - m‖ ^ 2 + ‖o.2‖ ^ 2) ∂μ < ∞) : Fin2 m μ := by
  refine ⟨inferInstance, fun z => ?_⟩
  have m1 : Measurable fun o : E × E => ‖o.1 - m‖ := by fun_prop
  have m2 : Measurable fun o : E × E => ‖o.2‖ := by fun_prop
  have l1 : MemLp (fun o : E × E => ‖o.1 - m‖) 2 μ := by
    rw [memLp_two_iff_integrable_sq m1.aestronglyMeasurable]
    refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (.of_forall fun _ => sq_nonneg _)).mp (ne_of_lt (lt_of_le_of_lt ?_ h))
    exact lintegral_mono fun o => ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ‖o.2‖])
  have l2 : MemLp (fun o : E × E => ‖o.2‖) 2 μ := by
    rw [memLp_two_iff_integrable_sq m2.aestronglyMeasurable]
    refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (.of_forall fun _ => sq_nonneg _)).mp (ne_of_lt (lt_of_le_of_lt ?_ h))
    exact lintegral_mono fun o => ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ‖o.1 - m‖])
  have a1 : MemLp (fun o : E × E => ⟪z.1, o.1 - m⟫) 2 μ := l1.of_le_mul (c := ‖z.1‖) (by fun_prop) (.of_forall fun o => by
    rw [norm_norm]; exact abs_real_inner_le_norm _ _)
  have a2 : MemLp (fun o : E × E => ⟪z.2, o.2⟫) 2 μ := l2.of_le_mul (c := ‖z.2‖) (by fun_prop) (.of_forall fun o => by
    rw [norm_norm]; exact abs_real_inner_le_norm _ _)
  exact a1.add a2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The energy in terms of the scaled position at the middle of the first step. -/
theorem energy_le {H : E →L[ℝ] E} {N h κ β₁ : ℝ} (N1 : 1 ≤ N) (h0 : 0 ≤ h) (hβ : N * h ≤ β₁) (κ0 : 0 ≤ κ) (top : ∀ x, ⟪H x, x⟫ ≤ κ * ‖x‖ ^ 2) (z : E × E) :
    ⟪(N • H) (z.1 - m), z.1 - m⟫ + 5 / 3 * ‖z.2‖ ^ 2 ≤ (2 * κ + κ * β₁ ^ 2 / 2 + 5 / 3) * (2 + ((√N * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4)) := by
  have N0 : 0 < N := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = √N * ‖mid h z - m‖ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ‖z.2‖ := ⟨_, rfl⟩
  have X2 : X ^ 2 = N * ‖mid h z - m‖ ^ 2 := by rw [hX, mul_pow, sq_sqrt N0.le]
  have d : ‖z.1 - m‖ ^ 2 ≤ 2 * ‖mid h z - m‖ ^ 2 + h ^ 2 / 2 * v ^ 2 := by
    have e : z.1 - m = (mid h z - m) - (h / 2) • z.2 := by unfold mid; abel
    have a : ‖z.1 - m‖ ≤ ‖mid h z - m‖ + h / 2 * v := by
      rw [e, hv]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖z.1 - m‖ ^ 2 ≤ (‖mid h z - m‖ + h / 2 * v) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (‖mid h z - m‖ - h / 2 * v)]
  have k : N * h ^ 2 ≤ β₁ ^ 2 := by
    have a0 : 0 ≤ N * h := by positivity
    calc N * h ^ 2 ≤ N * (N * h ^ 2) := by nlinarith [mul_nonneg N0.le (sq_nonneg h)]
      _ = (N * h) ^ 2 := by ring
      _ ≤ β₁ ^ 2 := by gcongr
  have e : ⟪(N • H) (z.1 - m), z.1 - m⟫ ≤ 2 * κ * X ^ 2 + κ * β₁ ^ 2 / 2 * v ^ 2 := by
    change ⟪N • H (z.1 - m), z.1 - m⟫ ≤ _
    rw [real_inner_smul_left, X2]
    calc N * ⟪H (z.1 - m), z.1 - m⟫ ≤ N * (κ * (2 * ‖mid h z - m‖ ^ 2 + h ^ 2 / 2 * v ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ((top _).trans ?_) N0.le
          gcongr
      _ = 2 * κ * (N * ‖mid h z - m‖ ^ 2) + κ * (N * h ^ 2) / 2 * v ^ 2 := by ring
      _ ≤ _ := by gcongr
  rw [← hv, ← hX]
  have q1 : X ^ 2 ≤ 2 + (X ^ 4 + v ^ 4) := by nlinarith [sq_nonneg (X ^ 2 - 1), sq_nonneg (v ^ 2)]
  have q2 : v ^ 2 ≤ 2 + (X ^ 4 + v ^ 4) := by nlinarith [sq_nonneg (v ^ 2 - 1), sq_nonneg (X ^ 2)]
  have r1 : 2 * κ * X ^ 2 ≤ 2 * κ * (2 + (X ^ 4 + v ^ 4)) := by gcongr
  have r2 : κ * β₁ ^ 2 / 2 * v ^ 2 ≤ κ * β₁ ^ 2 / 2 * (2 + (X ^ 4 + v ^ 4)) := by gcongr
  linarith

/-- **The energy of the start** has a bound that does not depend on the number of data. -/
theorem start_energy [IsProbabilityMeasure μ] {H : E →L[ℝ] E} {N h κ β₁ C₀ : ℝ} (N1 : 1 ≤ N) (h0 : 0 ≤ h) (hβ : N * h ≤ β₁) (κ0 : 0 ≤ κ)
    (top : ∀ x, ⟪H x, x⟫ ≤ κ * ‖x‖ ^ 2)
    (mom : ∫⁻ z, ENNReal.ofReal ((√N * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀) :
    ∫⁻ o, ENNReal.ofReal (⟪(N • H) (o.1 - m), o.1 - m⟫ + 5 / 3 * ‖o.2‖ ^ 2) ∂μ ≤
      ENNReal.ofReal ((2 * κ + κ * β₁ ^ 2 / 2 + 5 / 3) * (2 + max C₀ 0)) := by
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * κ + κ * β₁ ^ 2 / 2 + 5 / 3 := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; positivity
  have my : Measurable fun z : E × E => (√N * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4 := by unfold mid; fun_prop
  calc _ ≤ ∫⁻ z, ENNReal.ofReal D * (ENNReal.ofReal 2 + ENNReal.ofReal ((√N * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4)) ∂μ := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_mul D0, hD]
        exact ENNReal.ofReal_le_ofReal (energy_le N1 h0 hβ κ0 top z)
    _ = ENNReal.ofReal D * (ENNReal.ofReal 2 + ∫⁻ z, ENNReal.ofReal ((√N * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal D * (ENNReal.ofReal 2 + ENNReal.ofReal (max C₀ 0)) := by
        gcongr; exact mom.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    _ = _ := by rw [← ENNReal.ofReal_add (by norm_num) (le_max_right _ _), ← ENNReal.ofReal_mul D0, hD]

/-- A bound of the energy gives finite second moments. -/
theorem start_fin2 [IsProbabilityMeasure μ] {H : E →L[ℝ] E} {l K : ℝ} (l0 : 0 < l) (low : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫)
    (en : ∫⁻ o, ENNReal.ofReal (⟪H (o.1 - m), o.1 - m⟫ + 5 / 3 * ‖o.2‖ ^ 2) ∂μ ≤ ENNReal.ofReal K) : Fin2 m μ := by
  refine fin2_of (lt_of_le_of_lt (b := ENNReal.ofReal (l⁻¹ + 1) * ENNReal.ofReal K) ?_ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  have i0 : 0 < l⁻¹ := by positivity
  calc _ ≤ ∫⁻ o, ENNReal.ofReal (l⁻¹ + 1) * ENNReal.ofReal (⟪H (o.1 - m), o.1 - m⟫ + 5 / 3 * ‖o.2‖ ^ 2) ∂μ := by
        refine lintegral_mono fun o => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have a := low (o.1 - m)
        have b : ‖o.1 - m‖ ^ 2 ≤ l⁻¹ * ⟪H (o.1 - m), o.1 - m⟫ := by rw [inv_mul_eq_div, le_div_iff₀ l0]; linarith
        have p : 0 ≤ ⟪H (o.1 - m), o.1 - m⟫ := le_trans (by positivity) a
        nlinarith [sq_nonneg ‖o.2‖, mul_nonneg i0.le (sq_nonneg ‖o.2‖)]
    _ = ENNReal.ofReal (l⁻¹ + 1) * ∫⁻ o, ENNReal.ofReal (⟪H (o.1 - m), o.1 - m⟫ + 5 / 3 * ‖o.2‖ ^ 2) ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by gcongr

/-- **From the coordinates to the distance.** If the mean of every squared coordinate `⟪u, x - x'⟫²` is at most `K |u|²`, a distance of `ε` or more has at most the
probability `dim E * K / ε²`. -/
theorem far_le {Q : Measure ((E × E) × (E × E))} [IsProbabilityMeasure Q] {K ε N : ℝ} (N0 : 0 < N) (K0 : 0 ≤ K) (ε0 : 0 < ε)
    (h : ∀ u : E, ∫⁻ o, ENNReal.ofReal (⟪u, o.1.1 - o.2.1⟫ ^ 2) ∂Q ≤ ENNReal.ofReal (K * ‖u‖ ^ 2)) :
    Q.real {o | ε ≤ √N * ‖o.1.1 - o.2.1‖} ≤ N * (Module.finrank ℝ E * K) / ε ^ 2 := by
  obtain ⟨b, hb⟩ : ∃ b, b = stdOrthonormalBasis ℝ E := ⟨_, rfl⟩
  have s : ∫⁻ o, ENNReal.ofReal (‖o.1.1 - o.2.1‖ ^ 2) ∂Q ≤ ENNReal.ofReal (Module.finrank ℝ E * K) := by
    have e : ∀ o : (E × E) × (E × E), ENNReal.ofReal (‖o.1.1 - o.2.1‖ ^ 2) = ∑ i, ENNReal.ofReal (⟪b i, o.1.1 - o.2.1⟫ ^ 2) := fun o => by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, b.sum_sq_inner_right]
    simp only [e]
    rw [lintegral_finsetSum _ fun i _ => by fun_prop]
    refine (sum_le_sum fun i _ => h (b i)).trans (le_of_eq ?_)
    have n : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
    simp only [n, one_pow, mul_one]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have ε2 : 0 < ε ^ 2 / N := by positivity
  have sub : {o : (E × E) × (E × E) | ε ≤ √N * ‖o.1.1 - o.2.1‖} ⊆ {o | ENNReal.ofReal (ε ^ 2 / N) ≤ ENNReal.ofReal (‖o.1.1 - o.2.1‖ ^ 2)} := fun o ho => by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ N0]
    calc ε ^ 2 ≤ (√N * ‖o.1.1 - o.2.1‖) ^ 2 := by
          have : ε ≤ √N * ‖o.1.1 - o.2.1‖ := ho
          gcongr
      _ = ‖o.1.1 - o.2.1‖ ^ 2 * N := by rw [mul_pow, sq_sqrt N0.le]; ring
  have mk := mul_meas_ge_le_lintegral (μ := Q) (f := fun o : (E × E) × (E × E) => ENNReal.ofReal (‖o.1.1 - o.2.1‖ ^ 2)) (by fun_prop) (ENNReal.ofReal (ε ^ 2 / N))
  have a : ENNReal.ofReal (ε ^ 2 / N) * Q {o | ε ≤ √N * ‖o.1.1 - o.2.1‖} ≤ ENNReal.ofReal (Module.finrank ℝ E * K) :=
    (mul_le_mul_right (measure_mono sub) _).trans (mk.trans s)
  have r := ENNReal.toReal_mono ENNReal.ofReal_ne_top a
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ε2.le, ENNReal.toReal_ofReal (by positivity)] at r
  have r' : ε ^ 2 / N * Q.real {o | ε ≤ √N * ‖o.1.1 - o.2.1‖} ≤ Module.finrank ℝ E * K := r
  rw [le_div_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, div_le_iff₀ N0] at r'
  linarith

end RTS.BigWinStart
