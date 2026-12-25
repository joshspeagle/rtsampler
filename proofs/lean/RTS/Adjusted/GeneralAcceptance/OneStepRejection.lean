import RTS.Adjusted.GeneralAcceptance.MidpointScoreLaw
import RTS.Adjusted.GeneralAcceptance.StepFromMidpoint
import RTS.Adjusted.GeneralAcceptance.RejectionAtMidpoint

/-!
# The rejection rate of one step in the stationary law (paper: `thm:acceptance`, step 5 of the proof)

`one_step` puts the parts together:
* `AccMid.one` writes the rejection rate of one step of arc `h` as an integral over the midpoints and the directions,
* `AccMid.mid` is the law of the midpoint,
* `AccPoint.total_sharp_lint` is the estimate at a good midpoint.

At a bad midpoint the asymmetry `|e^{-a(w)} - e^{-a(-w)}|` is at most the sum of its two terms (`asy_le`), so the bad midpoints contribute at
most their probability. The means over the midpoints are in `AccMainMid`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.AccMainOne

open Sampler GelScore AccDefs AccMainMid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {U : E → ℝ} {s : E → E} {M N : ℝ}

/-- The mass of the directions at the midpoint `y`. -/
noncomputable def mass (U : E → ℝ) (s : E → E) (r : ℝ) (y : E) : ℝ≥0∞ := ∫⁻ w, ENNReal.ofReal (exp (-av U s r y w)) ∂unif E

/-- The asymmetry of the density on the sphere of directions at the midpoint `y`. -/
noncomputable def asy (U : E → ℝ) (s : E → E) (r : ℝ) (y : E) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal |exp (-av U s r y w) - exp (-av U s r y (-w))| ∂unif E

theorem asy_le (T : Tar U s M) (r : ℝ) (y : E) : asy U s r y ≤ 2 * mass U s r y := by
  have m : Measurable fun w : Dir E => ENNReal.ofReal (exp (-av U s r y w)) := (AccMid.measurable_av_dir T r y).neg.exp.ennreal_ofReal
  have sym : ∫⁻ w : Dir E, ENNReal.ofReal (exp (-av U s r y (-w))) ∂unif E = mass U s r y := unif_neg.lintegral_comp m
  calc asy U s r y ≤ ∫⁻ w, (ENNReal.ofReal (exp (-av U s r y w)) + ENNReal.ofReal (exp (-av U s r y (-w)))) ∂unif E :=
        lintegral_mono fun w => by
          rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_le]; constructor <;> linarith [exp_pos (-av U s r y w), exp_pos (-av U s r y (-w))]
    _ = 2 * mass U s r y := by rw [lintegral_add_left m, sym, two_mul]; rfl

theorem measurable_good (T : Tar U s M) (r : ℝ) : MeasurableSet {y | ¬Good M s r y} := by
  have cs := T.cont
  change MeasurableSet ({y | dl s r y ≤ 1 / 2} ∩ {y | (5 * gz M s r y) ^ 2 ≤ cod E})ᶜ
  refine MeasurableSet.compl (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_le (by unfold dl; fun_prop) measurable_const
  · exact measurableSet_le (by unfold gz; fun_prop) measurable_const

theorem measurable_size (T : Tar U s M) (N r : ℝ) : Measurable (size M N s r) := by
  have cs := T.cont
  unfold size; fun_prop

/-- **The rejection rate of one step** in the stationary law. -/
theorem one_step (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 ≤ h) (small : 80 * (M * h ^ 2) ≤ √(Module.finrank ℝ E)) :
    1 - pacc U s h 1 ≤ (5 * √M ^ 3 + N) / 2 * h ^ 3 / Module.finrank ℝ E := by
  obtain ⟨d1, hd⟩ := dims hD
  have d0 : (0 : ℝ) < cod E := by linarith
  have M0 := T.M0
  have N0 := T.N0
  have r0 : 0 ≤ h / 2 := by positivity
  obtain ⟨B, hB⟩ : ∃ B, B = {y | ¬Good M s (h / 2) y} := ⟨_, rfl⟩
  have mB : MeasurableSet B := by rw [hB]; exact measurable_good T.toTar _
  obtain ⟨G, hG⟩ : ∃ G : E → ℝ≥0∞, G = fun y => ENNReal.ofReal (size M N s (h / 2) y) + 2 * B.indicator 1 y := ⟨_, rfl⟩
  have mS : Measurable fun y => ENNReal.ofReal (size M N s (h / 2) y) := (measurable_size T.toTar N (h / 2)).ennreal_ofReal
  have mG : Measurable G := by rw [hG]; exact mS.add ((measurable_one.indicator mB).const_mul _)
  -- the asymmetry at every midpoint
  have bd : ∀ y, asy U s (h / 2) y ≤ G y * mass U s (h / 2) y := fun y => by
    rw [hG]
    by_cases g : Good M s (h / 2) y
    · refine (AccPoint.total_sharp_lint T hD r0 g.1 g.2).trans ?_
      exact mul_le_mul_left (le_self_add (a := ENNReal.ofReal (size M N s (h / 2) y))) _
    · have : B.indicator (1 : E → ℝ≥0∞) y = 1 := by rw [hB]; exact Set.indicator_of_mem g _
      refine (asy_le T.toTar _ y).trans ?_
      simp only [this, mul_one]
      gcongr; exact le_add_self
  have half : ENNReal.ofReal (2 * ∫ x, exp (-U x))⁻¹ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (∫ x, exp (-U x))⁻¹ := by
    rw [← ENNReal.ofReal_mul (by norm_num), mul_inv, one_div]
  have small' : 320 * (M * (h / 2) ^ 2) ≤ √(Module.finrank ℝ E) := le_trans (le_of_eq (by ring)) small
  have m1 := mean_size T hD r0 small'
  have m2 := prob_bad T.toTar hD r0 small'
  have mv : Measurable fun z : Phase E => z.1 + (h / 2) • (z.2 : E) := by fun_prop
  have bad : ∫⁻ z, B.indicator (1 : E → ℝ≥0∞) (z.1 + (h / 2) • (z.2 : E)) ∂stat U ≤ ENNReal.ofReal (0.42 * √M ^ 3 * (h / 2) ^ 3 / cod E) := by
    refine le_trans (le_of_eq ?_) m2
    rw [← lintegral_indicator_one (by rw [hB] at mB; exact mv mB)]
    refine lintegral_congr fun z => ?_
    rw [hB]; rfl
  -- the sum over the midpoints
  have main : ENNReal.ofReal (1 - pacc U s h 1) ≤ ENNReal.ofReal
      (1 / 2 * ((h / 2) ^ 3 / cod E * (153 / 40 * N + 19 * √M ^ 3) + 2 * (0.42 * √M ^ 3 * (h / 2) ^ 3 / cod E))) := by
    calc ENNReal.ofReal (1 - pacc U s h 1) ≤ ENNReal.ofReal (2 * ∫ x, exp (-U x))⁻¹ * ∫⁻ y, G y * mass U s (h / 2) y := by
          rw [AccMid.one T.toTar hD h]; gcongr; exact bd _
      _ = ENNReal.ofReal (1 / 2) * ∫⁻ z, G (z.1 + (h / 2) • (z.2 : E)) ∂stat U := by
          rw [half, mul_assoc]; congr 1; exact AccMid.mid T.toTar hD (h / 2) mG
      _ = ENNReal.ofReal (1 / 2) * (∫⁻ z, ENNReal.ofReal (size M N s (h / 2) (z.1 + (h / 2) • (z.2 : E))) ∂stat U +
            2 * ∫⁻ z, B.indicator (1 : E → ℝ≥0∞) (z.1 + (h / 2) • (z.2 : E)) ∂stat U) := by
          congr 1
          simp only [hG]
          rw [lintegral_add_left (f := fun z : Phase E => ENNReal.ofReal (size M N s (h / 2) (z.1 + (h / 2) • (z.2 : E)))) (mS.comp mv),
            lintegral_const_mul 2 (f := fun z : Phase E => B.indicator (1 : E → ℝ≥0∞) (z.1 + (h / 2) • (z.2 : E)))
              ((measurable_one.indicator mB).comp mv)]
      _ ≤ ENNReal.ofReal (1 / 2) * (ENNReal.ofReal ((h / 2) ^ 3 / cod E * (153 / 40 * N + 19 * √M ^ 3)) +
            2 * ENNReal.ofReal (0.42 * √M ^ 3 * (h / 2) ^ 3 / cod E)) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by norm_num)]
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp main).trans ?_
  have e : 1 / (cod E : ℝ) ≤ 2 / Module.finrank ℝ E := by
    rw [div_le_div_iff₀ d0 (by linarith)]; linarith
  have m3 : 0 ≤ √M ^ 3 := by positivity
  calc _ = h ^ 3 * ((19.84 * √M ^ 3 + 153 / 40 * N) / 16) * (1 / cod E) := by ring
    _ ≤ h ^ 3 * ((19.84 * √M ^ 3 + 153 / 40 * N) / 16) * (2 / Module.finrank ℝ E) := by gcongr
    _ = (2.48 * √M ^ 3 + 153 / 320 * N) * h ^ 3 / Module.finrank ℝ E := by ring
    _ ≤ (5 * √M ^ 3 + N) / 2 * h ^ 3 / Module.finrank ℝ E := by gcongr; linarith

end RTS.AccMainOne
