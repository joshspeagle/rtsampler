import RTS.LargeData.ReferencePath.TwoRunMeans

/-!
# A chain that is guarded against excursions (paper: `prop:long-runs`)

The guarded chain takes the same steps as the chain, as long as it stays in a set `S`. If a step leaves `S`, the guarded chain returns to a fixed point `z₀` instead. A drift
inequality on the set `S` gives bounds for the guarded chain that hold for every number of steps.

* `gd`: the guarded step;
* `run_gd`: the runs of both chains agree until the first exit;
* `moments`: the mean of the function `V` of the drift inequality along the guarded chain, if `V z₀ = 0`. The influence of the start decays;
* `moments'`: the same if `V z₀` is bounded and `V` is large outside `S`;
* `exits`: the probability that the two runs differ after `k` steps.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped ENNReal

namespace RTS.BigLongGuard

open GrowRuns
open CostSequential (draws next)

variable {Z W : Type*}

open Classical in
/-- **The guarded step.** It is the step of the chain if both the state and the next state are in `S`, and it leads to `z₀` otherwise. -/
noncomputable def gd (S : Set Z) (z₀ : Z) (F : Z → W → Z) (z : Z) (w : W) : Z := if z ∈ S ∧ F z w ∈ S then F z w else z₀

variable {S : Set Z} {z₀ : Z} {F : Z → W → Z}

theorem gd_pos {z : Z} {w : W} (h1 : z ∈ S) (h2 : F z w ∈ S) : gd S z₀ F z w = F z w := if_pos ⟨h1, h2⟩

theorem gd_neg {z : Z} {w : W} (h : ¬(z ∈ S ∧ F z w ∈ S)) : gd S z₀ F z w = z₀ := if_neg h

theorem gd_mem (h0 : z₀ ∈ S) (F : Z → W → Z) (z : Z) (w : W) : gd S z₀ F z w ∈ S := by
  by_cases h : z ∈ S ∧ F z w ∈ S
  · rw [gd_pos h.1 h.2]; exact h.2
  · rw [gd_neg h]; exact h0

theorem run_mem (h0 : z₀ ∈ S) (F : Z → W → Z) {z : Z} (hz : z ∈ S) (u : ℕ → W) (k : ℕ) : run (gd S z₀ F) z u k ∈ S := by
  cases k with
  | zero => exact hz
  | succ k => exact gd_mem h0 _ _ _

/-- **The runs agree until the first exit.** -/
theorem run_gd (h0 : z₀ ∈ S) {z : Z} (hz : z ∈ S) (u : ℕ → W) (k : ℕ) (stay : ∀ j < k, F (run (gd S z₀ F) z u j) (u j) ∈ S) :
    run F z u k = run (gd S z₀ F) z u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have i := ih fun j hj => stay j (by omega)
    have g : gd S z₀ F (run (gd S z₀ F) z u k) (u k) = F (run (gd S z₀ F) z u k) (u k) := gd_pos (run_mem h0 F hz u k) (stay k (Nat.lt_succ_self k))
    calc run F z u (k + 1) = F (run F z u k) (u k) := rfl
      _ = F (run (gd S z₀ F) z u k) (u k) := by rw [i]
      _ = _ := g.symm

variable [MeasurableSpace Z] [MeasurableSpace W]

theorem gd_meas (mS : MeasurableSet S) (mF : Measurable fun q : Z × W => F q.1 q.2) : Measurable fun q : Z × W => gd S z₀ F q.1 q.2 := by
  classical
  exact Measurable.ite ((measurable_fst mS).inter (mF mS)) mF measurable_const

variable {ρ : Measure W} [IsProbabilityMeasure ρ] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {i : Ω → Z} {V : Z → ℝ} {a b G₀ : ℝ}

/-- **The mean of `V` along the guarded chain.** The drift inequality is needed on the set `S` only, because `V` is zero at the point `z₀`. The bound holds for every number of
steps, and the start has the factor `(1 - a) ^ k`. -/
theorem moments (mS : MeasurableSet S) (mF : Measurable fun q : Z × W => F q.1 q.2) (mV : Measurable V) (V0 : ∀ z, 0 ≤ V z) (Vz : V z₀ = 0)
    (a0 : 0 < a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (g0 : 0 ≤ G₀) (dr : ∀ z ∈ S, ∫⁻ w, ENNReal.ofReal (V (F z w)) ∂ρ ≤ ENNReal.ofReal ((1 - a) * V z + b))
    (mi : Measurable i) (start : ∫⁻ ω, ENNReal.ofReal (V (i ω)) ∂μ ≤ ENNReal.ofReal G₀) (k : ℕ) :
    ∫⁻ o, ENNReal.ofReal (V (run (gd S z₀ F) (i o.1) o.2 k)) ∂μ.prod (draws ρ) ≤ ENNReal.ofReal ((1 - a) ^ k * G₀ + b / a) := by
  have κ0 : 0 ≤ 1 - a := by linarith
  have dr' : ∀ z, ∫⁻ w, ENNReal.ofReal (V (gd S z₀ F z w)) ∂ρ ≤ ENNReal.ofReal ((1 - a) * V z + b * 1) := fun z => by
    by_cases hz : z ∈ S
    · rw [mul_one]
      refine (lintegral_mono fun w => ENNReal.ofReal_le_ofReal ?_).trans (dr z hz)
      by_cases hw : F z w ∈ S
      · rw [gd_pos hz hw]
      · rw [gd_neg fun k => hw k.2, Vz]; exact V0 _
    · have : ∀ w, ENNReal.ofReal (V (gd S z₀ F z w)) = 0 := fun w => by rw [gd_neg fun k => hz k.1, Vz, ENNReal.ofReal_zero]
      simp only [this, lintegral_zero, zero_le]
  refine (BigIter.mean (gd_meas mS mF) mi mV (R := fun _ => 1) measurable_const V0 (fun _ => zero_le_one) κ0 b0 g0 zero_le_one dr' start k
    (fun j _ => by simp)).trans (ENNReal.ofReal_le_ofReal ?_)
  have s : ∑ j ∈ range k, (1 - a) ^ j ≤ 1 / a := by
    have g := geom_sum_mul (1 - a) k
    rw [le_div_iff₀ a0]
    have := pow_nonneg κ0 k
    linarith
  calc _ ≤ (1 - a) ^ k * G₀ + b * 1 * (1 / a) := by gcongr
    _ = _ := by ring

/-- **The mean of `V` along the guarded chain**, for a point `z₀` with `V z₀ ≤ g`. Outside `S` the function `V` is at least `1 / δ - 1`, and `g δ` is small. -/
theorem moments' (mS : MeasurableSet S) (mF : Measurable fun q : Z × W => F q.1 q.2) (mV : Measurable V) (V0 : ∀ z, 0 ≤ V z) {g δ : ℝ} (Vz : V z₀ ≤ g) (δ0 : 0 ≤ δ)
    (small : g * δ ≤ a / 4) (far : ∀ z, z ∉ S → 1 ≤ δ * (V z + 1)) (a0 : 0 < a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (g0 : 0 ≤ G₀)
    (dr : ∀ z ∈ S, ∫⁻ w, ENNReal.ofReal (V (F z w)) ∂ρ ≤ ENNReal.ofReal ((1 - a) * V z + b))
    (mi : Measurable i) (start : ∫⁻ ω, ENNReal.ofReal (V (i ω)) ∂μ ≤ ENNReal.ofReal G₀) (k : ℕ) :
    ∫⁻ o, ENNReal.ofReal (V (run (gd S z₀ F) (i o.1) o.2 k)) ∂μ.prod (draws ρ) ≤ ENNReal.ofReal ((1 - a / 2) ^ k * G₀ + (4 * b / a + 1)) := by
  have κ0 : 0 ≤ 1 - a / 2 := by linarith
  have gg : 0 ≤ g := (V0 z₀).trans Vz
  have gδ : 0 ≤ g * δ := mul_nonneg gg δ0
  have out : ∀ z, z ∉ S → V z₀ ≤ g * δ * (V z + 1) := fun z hz => by
    have := mul_le_mul_of_nonneg_left (far z hz) gg
    linarith
  have dr' : ∀ z, ∫⁻ w, ENNReal.ofReal (V (gd S z₀ F z w)) ∂ρ ≤ ENNReal.ofReal ((1 - a / 2) * V z + (2 * b + a / 2) * 1) := fun z => by
    have vz := V0 z
    by_cases hz : z ∈ S
    · have pt : ∀ w, ENNReal.ofReal (V (gd S z₀ F z w)) ≤ ENNReal.ofReal (1 + g * δ) * ENNReal.ofReal (V (F z w)) + ENNReal.ofReal (g * δ) := fun w => by
        have vw := V0 (F z w)
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) gδ]
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_nonneg gδ vw
        by_cases hw : F z w ∈ S
        · rw [gd_pos hz hw]; linarith
        · rw [gd_neg fun k => hw k.2]; linarith [out _ hw]
      have mw : Measurable fun w => ENNReal.ofReal (V (F z w)) := (mV.comp (mF.comp measurable_prodMk_left)).ennreal_ofReal
      have u0 : 0 ≤ (1 - a) * V z + b := add_nonneg (mul_nonneg (by linarith) vz) b0
      calc _ ≤ ∫⁻ w, (ENNReal.ofReal (1 + g * δ) * ENNReal.ofReal (V (F z w)) + ENNReal.ofReal (g * δ)) ∂ρ := lintegral_mono pt
        _ = ENNReal.ofReal (1 + g * δ) * ∫⁻ w, ENNReal.ofReal (V (F z w)) ∂ρ + ENNReal.ofReal (g * δ) := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ mw, lintegral_const, measure_univ, mul_one]
        _ ≤ ENNReal.ofReal (1 + g * δ) * ENNReal.ofReal ((1 - a) * V z + b) + ENNReal.ofReal (g * δ) := by gcongr; exact dr z hz
        _ ≤ _ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) gδ]
            refine ENNReal.ofReal_le_ofReal ?_
            have k1 : g * δ * ((1 - a) * V z + b) ≤ a / 4 * (V z + b) := by
              refine mul_le_mul small ?_ u0 (by positivity)
              nlinarith
            have k2 : a / 4 * b ≤ 1 * b := by gcongr; linarith
            have k3 := mul_nonneg a0.le vz
            linarith
    · have : ∀ w, V (gd S z₀ F z w) = V z₀ := fun w => by rw [gd_neg fun k => hz k.1]
      simp only [this]
      rw [lintegral_const, measure_univ, mul_one]
      refine ENNReal.ofReal_le_ofReal ((out z hz).trans ?_)
      have k1 : g * δ * (V z + 1) ≤ a / 4 * (V z + 1) := by gcongr
      have k2 : a / 4 * V z ≤ (1 - a / 2) * V z := by gcongr; linarith
      linarith
  refine (BigIter.mean (gd_meas mS mF) mi mV (R := fun _ => 1) measurable_const V0 (fun _ => zero_le_one) κ0 (by positivity) g0 zero_le_one dr' start k
    (fun j _ => by simp)).trans (ENNReal.ofReal_le_ofReal ?_)
  have s : ∑ j ∈ range k, (1 - a / 2) ^ j ≤ 1 / (a / 2) := by
    have g := geom_sum_mul (1 - a / 2) k
    rw [le_div_iff₀ (by positivity)]
    have := pow_nonneg κ0 k
    linarith
  calc _ ≤ (1 - a / 2) ^ k * G₀ + (2 * b + a / 2) * 1 * (1 / (a / 2)) := by gcongr
    _ = _ := by field_simp; ring

/-- **The probability that the runs differ after `k` steps** is at most `k` times a number that is small if `V` is large outside `S`. The number `M` bounds the means of `V` along
the guarded chain. -/
theorem exits (h0 : z₀ ∈ S) (mS : MeasurableSet S) (mF : Measurable fun q : Z × W => F q.1 q.2) (mV : Measurable V) (V0 : ∀ z, 0 ≤ V z)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (dr : ∀ z ∈ S, ∫⁻ w, ENNReal.ofReal (V (F z w)) ∂ρ ≤ ENNReal.ofReal ((1 - a) * V z + b))
    (mi : Measurable i) (iS : ∀ᵐ ω ∂μ, i ω ∈ S) {M : ℝ} (M0 : 0 ≤ M) (hM : ∀ j, ∫⁻ o, ENNReal.ofReal (V (run (gd S z₀ F) (i o.1) o.2 j)) ∂μ.prod (draws ρ) ≤ ENNReal.ofReal M)
    {δ : ℝ} (δ0 : 0 ≤ δ) (far : ∀ z, z ∉ S → 1 ≤ δ * (V z + 1)) (k : ℕ) :
    μ.prod (draws ρ) {o | run F (i o.1) o.2 k ≠ run (gd S z₀ F) (i o.1) o.2 k} ≤ ENNReal.ofReal (k * (δ * (M + b + 1))) := by
  have mg := gd_meas (z₀ := z₀) mS mF
  have mr : ∀ j, Measurable fun o : Ω × (ℕ → W) => run (gd S z₀ F) (i o.1) o.2 j := fun j => BigIter.run_meas2 mg mi j
  have mf : Measurable fun q : Z × W => ENNReal.ofReal (δ * (V (F q.1 q.2) + 1)) := (((mV.comp mF).add_const 1).const_mul δ).ennreal_ofReal
  have mj : ∀ j, Measurable fun o : Ω × (ℕ → W) => (run (gd S z₀ F) (i o.1) o.2 j, o.2 j) := fun j =>
    (mr j).prodMk ((measurable_pi_apply j).comp measurable_snd)
  have mVr : ∀ j, Measurable fun o : Ω × (ℕ → W) => ENNReal.ofReal (V (run (gd S z₀ F) (i o.1) o.2 j)) := fun j => (mV.comp (mr j)).ennreal_ofReal
  -- one exit
  have one : ∀ j, μ.prod (draws ρ) {o | F (run (gd S z₀ F) (i o.1) o.2 j) (o.2 j) ∉ S} ≤ ENNReal.ofReal (δ * (M + b + 1)) := fun j => by
    have mE : MeasurableSet {o : Ω × (ℕ → W) | F (run (gd S z₀ F) (i o.1) o.2 j) (o.2 j) ∉ S} := (mF.comp (mj j)) mS.compl
    calc μ.prod (draws ρ) {o | F (run (gd S z₀ F) (i o.1) o.2 j) (o.2 j) ∉ S}
        = ∫⁻ o, Set.indicator {o : Ω × (ℕ → W) | F (run (gd S z₀ F) (i o.1) o.2 j) (o.2 j) ∉ S} 1 o ∂μ.prod (draws ρ) := (lintegral_indicator_one mE).symm
      _ ≤ ∫⁻ o, ENNReal.ofReal (δ * (V (F (run (gd S z₀ F) (i o.1) o.2 j) (o.2 j)) + 1)) ∂μ.prod (draws ρ) := lintegral_mono fun o => by
          by_cases ho : o ∈ {o : Ω × (ℕ → W) | F (run (gd S z₀ F) (i o.1) o.2 j) (o.2 j) ∉ S}
          · rw [Set.indicator_of_mem ho, Pi.one_apply, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (far _ ho)
          · rw [Set.indicator_of_notMem ho]; exact zero_le
      _ = ∫⁻ ω, ∫⁻ u, ENNReal.ofReal (δ * (V (F (run (gd S z₀ F) (i ω) u j) (u j)) + 1)) ∂draws ρ ∂μ := lintegral_prod _ (mf.comp (mj j)).aemeasurable
      _ = ∫⁻ ω, ∫⁻ u, ∫⁻ w, ENNReal.ofReal (δ * (V (F (run (gd S z₀ F) (i ω) u j) w) + 1)) ∂ρ ∂draws ρ ∂μ :=
          lintegral_congr fun ω => next (run_meas mg (i ω) j) mf
      _ ≤ ∫⁻ ω, ∫⁻ u, (ENNReal.ofReal δ * ENNReal.ofReal (V (run (gd S z₀ F) (i ω) u j)) + ENNReal.ofReal (δ * (b + 1))) ∂draws ρ ∂μ :=
          lintegral_mono_ae (iS.mono fun ω iω => lintegral_mono fun u => by
            obtain ⟨z, hz⟩ : ∃ z, z = run (gd S z₀ F) (i ω) u j := ⟨_, rfl⟩
            have zS : z ∈ S := by rw [hz]; exact run_mem h0 F iω u j
            have mw : Measurable fun w => ENNReal.ofReal (V (F z w)) := (mV.comp (mF.comp measurable_prodMk_left)).ennreal_ofReal
            simp only [← hz]
            have k1 : ∀ w, ENNReal.ofReal (δ * (V (F z w) + 1)) = ENNReal.ofReal δ * (ENNReal.ofReal (V (F z w)) + 1) := fun w => by
              rw [ENNReal.ofReal_mul δ0, ENNReal.ofReal_add (V0 _) zero_le_one, ENNReal.ofReal_one]
            simp only [k1]
            rw [lintegral_const_mul _ (mw.add_const 1), lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
            calc _ ≤ ENNReal.ofReal δ * (ENNReal.ofReal ((1 - a) * V z + b) + 1) := by gcongr; exact dr z zS
              _ ≤ ENNReal.ofReal δ * (ENNReal.ofReal (V z) + ENNReal.ofReal (b + 1)) := by
                  refine mul_le_mul_right ?_ _
                  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (by linarith) (V0 z)) b0) zero_le_one, ← ENNReal.ofReal_add (V0 z) (by positivity)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  nlinarith [V0 z]
              _ = _ := by rw [mul_add, ENNReal.ofReal_mul δ0])
      _ = ∫⁻ o, (ENNReal.ofReal δ * ENNReal.ofReal (V (run (gd S z₀ F) (i o.1) o.2 j)) + ENNReal.ofReal (δ * (b + 1))) ∂μ.prod (draws ρ) :=
          (lintegral_prod _ (((mVr j).const_mul _).add_const _).aemeasurable).symm
      _ = ENNReal.ofReal δ * ∫⁻ o, ENNReal.ofReal (V (run (gd S z₀ F) (i o.1) o.2 j)) ∂μ.prod (draws ρ) + ENNReal.ofReal (δ * (b + 1)) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (mVr j), lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal δ * ENNReal.ofReal M + ENNReal.ofReal (δ * (b + 1)) := by gcongr; exact hM j
      _ = _ := by
          rw [← ENNReal.ofReal_mul δ0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  -- the union
  calc μ.prod (draws ρ) {o | run F (i o.1) o.2 k ≠ run (gd S z₀ F) (i o.1) o.2 k}
      ≤ μ.prod (draws ρ) (⋃ j ∈ range k, {o | F (run (gd S z₀ F) (i o.1) o.2 j) (o.2 j) ∉ S}) := by
        have iS' : ∀ᵐ o ∂μ.prod (draws ρ), i o.1 ∈ S := Measure.quasiMeasurePreserving_fst.ae iS
        refine measure_mono_ae (iS'.mono fun o io ho => ?_)
        by_contra no
        have no' : ∀ j < k, F (run (gd S z₀ F) (i o.1) o.2 j) (o.2 j) ∈ S := fun j hj => by
          by_contra x
          exact no (Set.mem_biUnion (mem_coe.mpr (mem_range.mpr hj)) x)
        exact ho (run_gd h0 io o.2 k no')
    _ ≤ ∑ j ∈ range k, μ.prod (draws ρ) {o | F (run (gd S z₀ F) (i o.1) o.2 j) (o.2 j) ∉ S} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ range k, ENNReal.ofReal (δ * (M + b + 1)) := sum_le_sum fun j _ => one j
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]

end RTS.BigLongGuard
