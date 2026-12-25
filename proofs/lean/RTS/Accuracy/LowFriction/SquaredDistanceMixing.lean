import RTS.Accuracy.Contraction.ContractionAutocorrelation

/-!
# Mixing in a squared distance (paper: `prop:low-friction`)

`V` is a continuous function that behaves like a squared norm. If one step of the chain contracts `V` in mean for two coupled copies and
has a drift towards `z₀`, then there is one stationary law (`mix`), and the autocorrelations of a Lipschitz observable have an explicit
sum (`ess`).
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped ENNReal

namespace RTS.ExplMix

open RandomStep RateTransport RateStationary RateMixing RateEss

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Z × Ω → Z}
variable [NormedAddCommGroup Z] [BorelSpace Z] [SecondCountableTopology Z] [ProperSpace Z] {V : Z → ℝ} {A : ℝ}

/-- What is used of a squared distance. -/
structure Sq (V : Z → ℝ) (A : ℝ) : Prop where
  cV : Continuous V
  V0 : ∀ z, 0 ≤ V z
  two : ∀ a b, V (a - b) ≤ 2 * V a + 2 * V b
  A0 : 0 < A
  low : ∀ z, ‖z‖ ^ 2 ≤ A * V z

omit [SecondCountableTopology Z] [ProperSpace Z] in
theorem cost_at (S : Sq V A) {a : Measure Z} [IsProbabilityMeasure a] {B : ℝ} (B0 : 0 ≤ B) {z₀ : Z}
    (mom : ∫⁻ w, ENNReal.ofReal (V (w - z₀)) ∂a ≤ ENNReal.ofReal B) (z : Z) :
    ∫⁻ w, ENNReal.ofReal (V (w - z)) ∂a ≤ ENNReal.ofReal (2 * B + 2 * V (z - z₀)) := by
  have vz := S.V0 (z - z₀)
  have two : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have k1 : ∀ w, ENNReal.ofReal (V (w - z)) ≤ 2 * ENNReal.ofReal (V (w - z₀)) + ENNReal.ofReal (2 * V (z - z₀)) := fun w => by
    have a := S.V0 (w - z₀)
    rw [two, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := S.two (w - z₀) (z - z₀)
    rwa [sub_sub_sub_cancel_right] at this
  have m : Measurable fun w => ENNReal.ofReal (V (w - z₀)) := (S.cV.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  refine (lintegral_mono k1).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ m,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (q := B) zero_le_two, ← two]
  gcongr

/-- **One stationary law and the convergence to it.** -/
theorem mix (S : Sq V A) (mF : Measurable F) (cF : ∀ ω, Continuous fun z => F (z, ω)) {r C : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (C0 : 0 ≤ C)
    {z₀ : Z} (dr : ∀ z, ∫⁻ w, ENNReal.ofReal (V (w - z₀)) ∂rk μ F z ≤ ENNReal.ofReal (r * V (z - z₀) + C))
    (G2 : ∀ p, ∫⁻ q, ENNReal.ofReal (V (q.1 - q.2)) ∂rk μ (twin F) p ≤ ENNReal.ofReal r * ENNReal.ofReal (V (p.1 - p.2))) :
    ∃ μs : Measure Z, IsProbabilityMeasure μs ∧ rk μ F ∘ₘ μs = μs ∧
      ∫⁻ w, ENNReal.ofReal (V (w - z₀)) ∂μs ≤ ENNReal.ofReal (C / (1 - r)) ∧
      (∀ μ' : Measure Z, IsProbabilityMeasure μ' → rk μ F ∘ₘ μ' = μ' → μ' = μs) ∧
      ∀ z k, ∃ Q ∈ Cpl μs ((rk μ F ^ k) z), ∫⁻ p, ENNReal.ofReal (V (p.1 - p.2)) ∂Q ≤
        ENNReal.ofReal (r ^ k * (2 * (C / (1 - r)) + 2 * V (z - z₀))) := by
  have A0 := S.A0
  have cG : Continuous fun p : Z × Z => V (p.1 - p.2) := S.cV.comp (continuous_fst.sub continuous_snd)
  have mG : Measurable fun p : Z × Z => ENNReal.ofReal (V (p.1 - p.2)) := cG.measurable.ennreal_ofReal
  have cW : Continuous fun z => V (z - z₀) := S.cV.comp (continuous_id.sub continuous_const)
  obtain ⟨μs, pμ, inv, mom, uni, -⟩ := stationary mF cF (V := fun z => V (z - z₀)) cW (fun z => S.V0 _) (fun R => ⟨‖z₀‖ + (1 + A * R), fun z hz => by
      have a := S.low (z - z₀)
      have b : ‖z - z₀‖ ≤ 1 + A * R := by nlinarith [mul_le_mul_of_nonneg_left hz A0.le, sq_nonneg (‖z - z₀‖ - 1), norm_nonneg (z - z₀)]
      calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)⟩)
    r0 r1 C0 dr mG (fun ε ε0 => ⟨ENNReal.ofReal (A / (4 * ε)), ENNReal.ofReal_ne_top, fun p => by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add ε0.le (mul_nonneg (by positivity) (S.V0 _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have a := S.low (p.1 - p.2)
      have : ‖p.1 - p.2‖ ≤ ε + ‖p.1 - p.2‖ ^ 2 / (4 * ε) := by
        have : ε + ‖p.1 - p.2‖ ^ 2 / (4 * ε) - ‖p.1 - p.2‖ = (2 * ε - ‖p.1 - p.2‖) ^ 2 / (4 * ε) := by field_simp; ring
        have : 0 ≤ (2 * ε - ‖p.1 - p.2‖) ^ 2 / (4 * ε) := by positivity
        linarith
      refine this.trans (add_le_add le_rfl ?_)
      rw [div_mul_eq_mul_div]
      gcongr⟩)
    (ρ := ENNReal.ofReal r) (by rw [ENNReal.ofReal_lt_one]; exact r1) G2 (A := fun z => ENNReal.ofReal (2 + 2 * V (z - z₀)))
    (fun z => ENNReal.ofReal_ne_top) (fun w z => by
      have a := S.V0 (w - z₀)
      have b := S.V0 (z - z₀)
      rw [← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := S.two (w - z₀) (z - z₀)
      rw [sub_sub_sub_cancel_right] at this
      refine this.trans ?_
      nlinarith [mul_nonneg a b])
  refine ⟨μs, pμ, inv, mom, uni, fun z k => ?_⟩
  obtain ⟨Q, hQ, b⟩ := conv_from mF mG G2 inv z k
  refine ⟨Q, hQ, b.trans ?_⟩
  have d0 : 0 < 1 - r := by linarith
  have b1 := cost_at S (div_nonneg C0 d0.le) mom z
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow r0]
  gcongr

/-- **The autocorrelations** of an observable that is Lipschitz in the distance. -/
theorem ess (S : Sq V A) (mF : Measurable F) {r B : ℝ} (r0 : 0 < r) (r1 : r < 1) (B0 : 0 ≤ B) {z₀ : Z}
    (G2 : ∀ p, ∫⁻ q, ENNReal.ofReal (V (q.1 - q.2)) ∂rk μ (twin F) p ≤ ENNReal.ofReal r * ENNReal.ofReal (V (p.1 - p.2)))
    {μs : Measure Z} [IsProbabilityMeasure μs] (inv : rk μ F ∘ₘ μs = μs) (mom : ∫⁻ w, ENNReal.ofReal (V (w - z₀)) ∂μs ≤ ENNReal.ofReal B)
    {f : Z → ℝ} (mf : Measurable f) {l : ℝ} (l0 : 0 ≤ l) (hf : ∀ p : Z × Z, (f p.1 - f p.2) ^ 2 ≤ l * V (p.1 - p.2))
    {v : ℝ} (hv : v = ∫ z, (f z - ∫ w, f w ∂μs) ^ 2 ∂μs) (v0 : 0 < v) (k : ℕ) :
    1 + 2 * ∑ j ∈ range k, |acov (rk μ F) μs f (j + 1)| / v ≤ 3 + 4 / (1 - r) + 2 / (1 - r) * max 0 (log (2 * l * B / v)) := by
  have cG : Continuous fun p : Z × Z => V (p.1 - p.2) := S.cV.comp (continuous_fst.sub continuous_snd)
  have two : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have hJ : ∫⁻ p, ENNReal.ofReal (V (p.1 - p.2)) ∂(μs.prod μs) ≤ ENNReal.ofReal (4 * B) := by
    have m1 : Measurable fun p : Z × Z => ENNReal.ofReal (V (p.1 - p.2)) := cG.measurable.ennreal_ofReal
    have mV : Measurable fun w => ENNReal.ofReal (V (w - z₀)) := (S.cV.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
    rw [lintegral_prod_symm _ m1.aemeasurable]
    refine (lintegral_mono fun z => cost_at S B0 mom z).trans ?_
    have k1 : ∀ z, ENNReal.ofReal (2 * B + 2 * V (z - z₀)) = ENNReal.ofReal (2 * B) + 2 * ENNReal.ofReal (V (z - z₀)) := fun z => by
      have := S.V0 (z - z₀)
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (q := V (z - z₀)) zero_le_two, ← two]
    simp only [k1]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ mV]
    calc _ ≤ ENNReal.ofReal (2 * B) + 2 * ENNReal.ofReal B := by gcongr
      _ = _ := by rw [two, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have f2 : MemLp f 2 μs := by
    by_contra bad
    have : v = 0 := by
      rw [hv]
      refine integral_undef fun i => bad ?_
      have := ((memLp_two_iff_integrable_sq (mf.sub_const _).aestronglyMeasurable).mpr i).add (memLp_const (∫ w, f w ∂μs))
      refine this.ae_eq (.of_forall fun z => ?_)
      simp
    linarith
  have key := iat (A := fun k => acov (rk μ F) μs f k) (S := 2 * l * B / v) (lm := 1 - r) v0 (by linarith) (by linarith) (fun j => by
    have := acov_sq mF inv cG.measurable (fun p => S.V0 _) (ρ := r) r0.le G2 mf f2 hf l0 (by positivity) hJ j
    rw [← hv] at this
    refine this.trans (le_of_eq ?_)
    rw [sub_sub_cancel]
    congr 2
    field_simp; ring) k
  exact key

end RTS.ExplMix
