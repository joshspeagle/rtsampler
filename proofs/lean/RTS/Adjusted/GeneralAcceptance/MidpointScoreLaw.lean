import RTS.Adjusted.GeneralAcceptance.MidpointSumInequalities

/-!
# The score at the midpoint of a step in the stationary law (paper: `thm:acceptance`, step 5 of the proof)

A step of arc `2 r` from `(x, u)` has the midpoint `y = x + r u`. In the stationary law, with `d = D - 1` and `320 M r² ≤ √D`,
* `mean_size`: the bound `size` of the estimate at a fixed midpoint (`AccPoint.total_sharp`) has a mean of at most `(r³/d) (153/40 N + 19 M^{3/2})`,
* `prob_bad`: the conditions of this estimate (`Good`) fail with a probability of at most `0.42 M^{3/2} r³/d`.

Both use only the exponential moments of the squared score, `GelScore.exp_norm` and `GelScore.exp_sq`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.AccMainMid

open Sampler GelScore AccDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {U : E → ℝ} {s : E → E} {M N : ℝ}

/-- The conditions of the estimate at a fixed midpoint: half of the kick has a rapidity of at most `1/2`, and `5 gz ≤ √d`, which bounds the gradient of
the function `av` on the sphere of directions. -/
def Good (M : ℝ) (s : E → E) (r : ℝ) (y : E) : Prop := dl s r y ≤ 1 / 2 ∧ (5 * gz M s r y) ^ 2 ≤ cod E

/-- The bound for the asymmetry at a good midpoint, `(r³/d) (153/40 N + 23/4 M σ + 5/3 σ³)` with `σ = |s y| / √d`. -/
noncomputable def size (M N : ℝ) (s : E → E) (r : ℝ) (y : E) : ℝ :=
  r ^ 3 / cod E * (153 / 40 * N + 23 / 4 * M * (‖s y‖ / √(cod E)) + 5 / 3 * (‖s y‖ / √(cod E)) ^ 3)

omit [MeasurableSpace E] [BorelSpace E] in
theorem dims (hD : 2 ≤ Module.finrank ℝ E) : (1 : ℝ) ≤ cod E ∧ (Module.finrank ℝ E : ℝ) = cod E + 1 := by
  constructor
  · have : 1 ≤ cod E := by unfold cod; omega
    exact_mod_cast this
  · have : Module.finrank ℝ E = cod E + 1 := by unfold cod; omega
    exact_mod_cast this

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem score_mid (lip : ∀ x y, ‖s x - s y‖ ≤ M * ‖x - y‖) {r : ℝ} (r0 : 0 ≤ r) (x : E) (u : Dir E) :
    ‖s (x + r • (u : E))‖ ≤ ‖s x‖ + M * r := by
  have h := lip (x + r • (u : E)) x
  rw [add_sub_cancel_left, norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_of_nonneg r0] at h
  have := norm_sub_norm_le (s (x + r • (u : E))) (s x)
  linarith

/-- A function of the position has the same mean under the stationary law and under the target. -/
theorem lint_fst (hD : 2 ≤ Module.finrank ℝ E) {f : E → ℝ≥0∞} (hf : Measurable f) : ∫⁻ z, f z.1 ∂stat U = ∫⁻ x, f x ∂law U := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [stat, lintegral_prod (fun z : E × Dir E => f z.1) (hf.comp measurable_fst).aemeasurable]
  simp

/-- `E exp(|s|²/(2 M D)) - 1 ≤ 1`. -/
theorem exp_one (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) :
    ∫⁻ x, ENNReal.ofReal (exp (‖s x‖ ^ 2 / Module.finrank ℝ E / (2 * M)) - 1) ∂law U ≤ 1 := by
  haveI := T.prob
  have cs := T.cont
  have M0 := T.M0
  have h := exp_norm T hD
  have e : ∀ x, ENNReal.ofReal (exp (‖s x‖ ^ 2 / Module.finrank ℝ E / (2 * M))) =
      ENNReal.ofReal (exp (‖s x‖ ^ 2 / Module.finrank ℝ E / (2 * M)) - 1) + 1 := fun x => by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr (one_le_exp (by positivity))) zero_le_one, sub_add_cancel]
  simp only [e] at h
  rw [lintegral_add_right _ measurable_const, lintegral_one, measure_univ] at h
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp (by rwa [one_add_one_eq_two])

/-- **The mean of the bound at the midpoint.** -/
theorem mean_size (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) {r : ℝ} (r0 : 0 ≤ r)
    (small : 320 * (M * r ^ 2) ≤ √(Module.finrank ℝ E)) :
    ∫⁻ z, ENNReal.ofReal (size M N s r (z.1 + r • (z.2 : E))) ∂stat U ≤ ENNReal.ofReal (r ^ 3 / cod E * (153 / 40 * N + 19 * √M ^ 3)) := by
  obtain ⟨d1, hd⟩ := dims hD
  have d0 : (0 : ℝ) < cod E := by linarith
  have M0 := T.M0
  have N0 := T.N0
  have cs := T.cont
  haveI := T.toTar.prob
  have p : ∀ z : Phase E, ENNReal.ofReal (size M N s r (z.1 + r • (z.2 : E))) ≤ ENNReal.ofReal (r ^ 3 / cod E * (153 / 40 * N + 5.8 * √M ^ 3)) +
      ENNReal.ofReal (r ^ 3 / cod E * (13.2 * √M ^ 3)) * ENNReal.ofReal (exp (‖s z.1‖ ^ 2 / Module.finrank ℝ E / (2 * M)) - 1) := fun z => by
    have e0 : 0 ≤ exp (‖s z.1‖ ^ 2 / Module.finrank ℝ E / (2 * M)) - 1 := sub_nonneg.mpr (one_le_exp (by positivity))
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := AccMainReal.size_le d1 M0 r0 (by rwa [← hd]) (norm_nonneg (s z.1)) (norm_nonneg _) (score_mid T.lip r0 z.1 z.2)
    rw [← hd] at h
    calc size M N s r (z.1 + r • (z.2 : E)) = r ^ 3 / cod E * (153 / 40 * N + (23 / 4 * M * (‖s (z.1 + r • (z.2 : E))‖ / √(cod E)) +
          5 / 3 * (‖s (z.1 + r • (z.2 : E))‖ / √(cod E)) ^ 3)) := by rw [size]; ring
      _ ≤ r ^ 3 / cod E * (153 / 40 * N + √M ^ 3 * (5.8 + 13.2 * (exp (‖s z.1‖ ^ 2 / Module.finrank ℝ E / (2 * M)) - 1))) := by gcongr
      _ = _ := by ring
  refine (lintegral_mono p).trans ?_
  rw [lint_fst hD (f := fun x => ENNReal.ofReal (r ^ 3 / cod E * (153 / 40 * N + 5.8 * √M ^ 3)) + ENNReal.ofReal (r ^ 3 / cod E * (13.2 * √M ^ 3)) *
      ENNReal.ofReal (exp (‖s x‖ ^ 2 / Module.finrank ℝ E / (2 * M)) - 1)) (by fun_prop),
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ (by fun_prop)]
  refine (add_le_add le_rfl (mul_le_mul_right (exp_one T.toTar hD) _)).trans (le_of_eq ?_)
  rw [mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- **The probability of a bad midpoint.** -/
theorem prob_bad (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) {r : ℝ} (r0 : 0 ≤ r) (small : 320 * (M * r ^ 2) ≤ √(Module.finrank ℝ E)) :
    stat U {z | ¬Good M s r (z.1 + r • (z.2 : E))} ≤ ENNReal.ofReal (0.42 * √M ^ 3 * r ^ 3 / cod E) := by
  obtain ⟨d1, hd⟩ := dims hD
  have d0 : (0 : ℝ) < cod E := by linarith
  have M0 := T.M0
  have cs := T.cont
  haveI := T.prob
  rcases r0.eq_or_lt with h0 | r1
  · have : {z : Phase E | ¬Good M s r (z.1 + r • (z.2 : E))} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun z h => h ?_
      simp only [Good, dl, gz, ← h0]
      constructor <;> norm_num
    rw [this, measure_empty]; exact zero_le
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = cod E * √(cod E) / (5 * (M * r ^ 2)) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : E → ℝ≥0∞, f = fun x => ENNReal.ofReal (exp (-(9 / 40 * X))) * ENNReal.ofReal (exp (1 / (4 * M) * ‖s x‖ ^ 2)) := ⟨_, rfl⟩
  have mf : Measurable f := by rw [hf]; fun_prop
  have sub : {z : Phase E | ¬Good M s r (z.1 + r • (z.2 : E))} ⊆ {z | 1 ≤ f z.1} := fun z hz => by
    have h := AccMainReal.far d1 M0 r0 (by rwa [← hd]) (norm_nonneg (s z.1)) (norm_nonneg _) (score_mid T.lip r0 z.1 z.2) hz
    simp only [Set.mem_setOf_eq, hf]
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (one_le_exp ?_)
    have e : 9 / 40 * X ≤ 1 / (4 * M) * ‖s z.1‖ ^ 2 := by
      rw [hX, mul_div_assoc', div_le_iff₀ (by positivity)]
      calc 9 / 40 * (↑(cod E) * √(cod E)) = 1 / 4 * (9 / 10 * (cod E * √(cod E))) := by ring
        _ ≤ 1 / 4 * (5 * r ^ 2 * ‖s z.1‖ ^ 2) := by gcongr
        _ = _ := by field_simp
    linarith
  refine (measure_mono sub).trans ?_
  have mk := mul_meas_ge_le_lintegral (μ := stat U) (mf.comp measurable_fst) 1
  rw [one_mul] at mk
  refine mk.trans ?_
  rw [show (∫⁻ z, (f ∘ Prod.fst) z ∂stat U) = ∫⁻ z, f z.1 ∂stat U from rfl, lint_fst hD mf, hf, lintegral_const_mul _ (by fun_prop)]
  have k : 2 * (1 / (4 * M)) * M = 1 / 2 := by field_simp; norm_num
  have h := exp_sq T (lam := 1 / (4 * M)) (by positivity) (by rw [k]; norm_num)
  rw [k, hd] at h
  have two : ((1 : ℝ) - 1 / 2) ^ (-(((cod E : ℝ) + 1) / 2)) = exp ((cod E + 1) / 2 * log 2) := by
    rw [rpow_def_of_pos (by norm_num)]
    congr 1
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, log_inv]; ring
  rw [two] at h
  refine (mul_le_mul_right h _).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (AccMainReal.tail_num d1 M0 r1 (by rwa [← hd])))
  rw [hX]; congr 1; ring

end RTS.AccMainMid
