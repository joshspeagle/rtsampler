import RTS.LargeData.ReferencePath.LargeDataDefs
import RTS.HighDim.ExactGradients.UnadjustedHmc

/-!
# Means along two runs, and the mean over one step (paper: `thm:large-data`)

Two chains start at the same point and use the same random numbers. If one step changes the mean of a function `G` of the two states by a factor close to one and
by a small amount, the mean of `G` along the pair of runs is bounded by a recursion.

* `run_meas2`, `run_pair`: the state after `k` steps is measurable in the start and in the random numbers, and two runs are one run of the pair;
* `mean`: the recursion for one chain;
* `iter`: two runs, one step multiplies the mean of `G` by at most `1 + a`;
* `iter_sub`: two runs, one step multiplies the mean of `G` by at most `1 - a`;
* `one`: the mean of a function of the batch and of the refresh vector that is at most a polynomial in the refresh vector.

`BigMom*` uses this module for the moments of the reference chain, and `BigPath` for the distance of the two chains.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigIter

open GrowRuns
open CostSequential (draws next)

section chain

variable {S Z Z' W : Type*} [MeasurableSpace S] [MeasurableSpace Z] [MeasurableSpace Z'] [MeasurableSpace W]

/-- The state after `k` steps is a measurable function of the start and of the random numbers. -/
theorem run_meas2 {F : Z → W → Z} (mF : Measurable fun q : Z × W => F q.1 q.2) {i : S → Z} (mi : Measurable i) (k : ℕ) :
    Measurable fun o : S × (ℕ → W) => run F (i o.1) o.2 k := by
  induction k with
  | zero => exact mi.comp measurable_fst
  | succ k ih => exact mF.comp (ih.prodMk ((measurable_pi_apply k).comp measurable_snd))

omit [MeasurableSpace Z] [MeasurableSpace Z'] [MeasurableSpace W] in
/-- Two runs with the same random numbers are one run of the pair. -/
theorem run_pair (F : Z → W → Z) (F' : Z' → W → Z') (z : Z × Z') (u : ℕ → W) (k : ℕ) :
    run (fun (q : Z × Z') w => (F q.1 w, F' q.2 w)) z u k = (run F z.1 u k, run F' z.2 u k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [run, ih]

variable {ρ : Measure W} [IsProbabilityMeasure ρ]

/-- **The mean of a function along a run.** The start is `i s`, where `s` has the law `μ`. If the mean of `G` after one step is at most `κ G + b R`, and the means of `R`
along the run are at most `M`, then the mean of `G` after `k` steps is at most `κ ^ k G₀ + b M (1 + κ + … + κ ^ (k - 1))`. -/
theorem mean {F : Z → W → Z} (mF : Measurable fun q : Z × W => F q.1 q.2) {i : S → Z} (mi : Measurable i) {μ : Measure S} [SFinite μ]
    {G R : Z → ℝ} (mG : Measurable G) (mR : Measurable R) (G0 : ∀ z, 0 ≤ G z) (R0 : ∀ z, 0 ≤ R z) {κ b G₀ M : ℝ} (κ0 : 0 ≤ κ) (b0 : 0 ≤ b)
    (g0 : 0 ≤ G₀) (M0 : 0 ≤ M) (dr : ∀ z, ∫⁻ w, ENNReal.ofReal (G (F z w)) ∂ρ ≤ ENNReal.ofReal (κ * G z + b * R z))
    (h0 : ∫⁻ s, ENNReal.ofReal (G (i s)) ∂μ ≤ ENNReal.ofReal G₀) (k : ℕ)
    (hR : ∀ j < k, ∫⁻ o, ENNReal.ofReal (R (run F (i o.1) o.2 j)) ∂μ.prod (draws ρ) ≤ ENNReal.ofReal M) :
    ∫⁻ o, ENNReal.ofReal (G (run F (i o.1) o.2 k)) ∂μ.prod (draws ρ) ≤ ENNReal.ofReal (κ ^ k * G₀ + b * M * ∑ j ∈ range k, κ ^ j) := by
  have mk : ∀ {f : Z → ℝ}, Measurable f → ∀ k, Measurable fun o : S × (ℕ → W) => ENNReal.ofReal (f (run F (i o.1) o.2 k)) := fun mf k =>
    (mf.comp (run_meas2 mF mi k)).ennreal_ofReal
  induction k with
  | zero =>
    rw [lintegral_prod _ (mk mG 0).aemeasurable]
    simp only [run, lintegral_const, measure_univ, mul_one, pow_zero, one_mul, range_zero, sum_empty, mul_zero, add_zero]
    exact h0
  | succ k ih =>
    have h1 := ih fun j hj => hR j (by omega)
    have h2 := hR k (Nat.lt_succ_self k)
    have m : Measurable fun q : Z × W => ENNReal.ofReal (G (F q.1 q.2)) := (mG.comp mF).ennreal_ofReal
    have s0 : 0 ≤ ∑ j ∈ range k, κ ^ j := sum_nonneg fun j _ => pow_nonneg κ0 j
    calc ∫⁻ o, ENNReal.ofReal (G (run F (i o.1) o.2 (k + 1))) ∂μ.prod (draws ρ)
        = ∫⁻ s, ∫⁻ u, ENNReal.ofReal (G (F (run F (i s) u k) (u k))) ∂draws ρ ∂μ := lintegral_prod _ (mk mG (k + 1)).aemeasurable
      _ = ∫⁻ s, ∫⁻ u, ∫⁻ w, ENNReal.ofReal (G (F (run F (i s) u k) w)) ∂ρ ∂draws ρ ∂μ := lintegral_congr fun s => next (run_meas mF (i s) k) m
      _ ≤ ∫⁻ s, ∫⁻ u, (ENNReal.ofReal κ * ENNReal.ofReal (G (run F (i s) u k)) + ENNReal.ofReal b * ENNReal.ofReal (R (run F (i s) u k)))
            ∂draws ρ ∂μ := lintegral_mono fun s => lintegral_mono fun u => (dr _).trans (by
          rw [← ENNReal.ofReal_mul κ0, ← ENNReal.ofReal_mul b0, ← ENNReal.ofReal_add (mul_nonneg κ0 (G0 _)) (mul_nonneg b0 (R0 _))])
      _ = ∫⁻ o, (ENNReal.ofReal κ * ENNReal.ofReal (G (run F (i o.1) o.2 k)) + ENNReal.ofReal b * ENNReal.ofReal (R (run F (i o.1) o.2 k)))
            ∂μ.prod (draws ρ) := (lintegral_prod _ (((mk mG k).const_mul _).add ((mk mR k).const_mul _)).aemeasurable).symm
      _ = ENNReal.ofReal κ * ∫⁻ o, ENNReal.ofReal (G (run F (i o.1) o.2 k)) ∂μ.prod (draws ρ) +
            ENNReal.ofReal b * ∫⁻ o, ENNReal.ofReal (R (run F (i o.1) o.2 k)) ∂μ.prod (draws ρ) := by
          rw [lintegral_add_left ((mk mG k).const_mul _), lintegral_const_mul _ (mk mG k), lintegral_const_mul _ (mk mR k)]
      _ ≤ ENNReal.ofReal κ * ENNReal.ofReal (κ ^ k * G₀ + b * M * ∑ j ∈ range k, κ ^ j) + ENNReal.ofReal b * ENNReal.ofReal M := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul κ0, ← ENNReal.ofReal_mul b0, ← ENNReal.ofReal_add (by positivity) (by positivity), sum_range_succ']
          congr 1
          have : ∑ j ∈ range k, κ ^ (j + 1) = κ * ∑ j ∈ range k, κ ^ j := by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
          rw [this]; ring

variable {F F' : Z → W → Z} (mF : Measurable fun q : Z × W => F q.1 q.2) (mF' : Measurable fun q : Z × W => F' q.1 q.2) {μ : Measure Z} [SFinite μ]
  {G R : Z × Z → ℝ} (mG : Measurable G) (mR : Measurable R) (G0 : ∀ q, 0 ≤ G q) (R0 : ∀ q, 0 ≤ R q) {a b G₀ M : ℝ}

include mF mF' mG mR G0 R0 in
/-- The recursion for two runs with the same start and the same random numbers. -/
theorem pair {κ : ℝ} (κ0 : 0 ≤ κ) (b0 : 0 ≤ b) (g0 : 0 ≤ G₀) (M0 : 0 ≤ M)
    (dr : ∀ z z', ∫⁻ w, ENNReal.ofReal (G (F z w, F' z' w)) ∂ρ ≤ ENNReal.ofReal (κ * G (z, z') + b * R (z, z')))
    (h0 : ∫⁻ z, ENNReal.ofReal (G (z, z)) ∂μ ≤ ENNReal.ofReal G₀) (k : ℕ)
    (hR : ∀ j < k, ∫⁻ o, ENNReal.ofReal (R (run F o.1 o.2 j, run F' o.1 o.2 j)) ∂μ.prod (draws ρ) ≤ ENNReal.ofReal M) :
    ∫⁻ o, ENNReal.ofReal (G (run F o.1 o.2 k, run F' o.1 o.2 k)) ∂μ.prod (draws ρ) ≤ ENNReal.ofReal (κ ^ k * G₀ + b * M * ∑ j ∈ range k, κ ^ j) := by
  have m : Measurable fun q : (Z × Z) × W => ((F q.1.1 q.2, F' q.1.2 q.2) : Z × Z) :=
    (mF.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk (mF'.comp (measurable_fst.snd.prodMk measurable_snd))
  have := mean (ρ := ρ) (F := fun (q : Z × Z) w => (F q.1 w, F' q.2 w)) m (i := fun z : Z => (z, z)) (measurable_id.prodMk measurable_id) (μ := μ) mG mR G0 R0
    κ0 b0 g0 M0 (fun q => dr q.1 q.2) h0 k
  simp only [run_pair] at this
  exact this hR

include mF mF' mG mR G0 R0 in
/-- **Two runs, with a growth by the factor `1 + a` in one step.** The runs start at the same point with the law `μ` and use the same random numbers. `G₀` bounds the mean
of `G` at the start and `M` the means of `R` along the runs. -/
theorem iter (a0 : 0 ≤ a) (b0 : 0 ≤ b) (g0 : 0 ≤ G₀) (M0 : 0 ≤ M)
    (dr : ∀ z z', ∫⁻ w, ENNReal.ofReal (G (F z w, F' z' w)) ∂ρ ≤ ENNReal.ofReal ((1 + a) * G (z, z') + b * R (z, z')))
    (h0 : ∫⁻ z, ENNReal.ofReal (G (z, z)) ∂μ ≤ ENNReal.ofReal G₀) (k : ℕ)
    (hR : ∀ j < k, ∫⁻ o, ENNReal.ofReal (R (run F o.1 o.2 j, run F' o.1 o.2 j)) ∂μ.prod (draws ρ) ≤ ENNReal.ofReal M) :
    ∫⁻ o, ENNReal.ofReal (G (run F o.1 o.2 k, run F' o.1 o.2 k)) ∂μ.prod (draws ρ) ≤ ENNReal.ofReal (exp (a * k) * (G₀ + k * b * M)) := by
  refine (pair mF mF' mG mR G0 R0 (by linarith) b0 g0 M0 dr h0 k hR).trans (ENNReal.ofReal_le_ofReal ?_)
  have e : ∀ j ≤ k, (1 + a) ^ j ≤ exp (a * k) := fun j hj => by
    calc (1 + a) ^ j ≤ (1 + a) ^ k := pow_le_pow_right₀ (by linarith) hj
      _ ≤ exp a ^ k := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp a]) k
      _ = _ := by rw [← exp_nat_mul]; congr 1; ring
  have s : ∑ j ∈ range k, (1 + a) ^ j ≤ k * exp (a * k) := by
    calc _ ≤ ∑ _j ∈ range k, exp (a * k) := sum_le_sum fun j hj => e j (mem_range.mp hj).le
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  calc _ ≤ exp (a * k) * G₀ + b * M * (k * exp (a * k)) := by have := e k le_rfl; gcongr
    _ = _ := by ring

include mF mF' mG mR G0 R0 in
/-- **Two runs, with a decay by the factor `1 - a` in one step.** The bound does not depend on the number of steps. -/
theorem iter_sub (a0 : 0 < a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (g0 : 0 ≤ G₀) (M0 : 0 ≤ M)
    (dr : ∀ z z', ∫⁻ w, ENNReal.ofReal (G (F z w, F' z' w)) ∂ρ ≤ ENNReal.ofReal ((1 - a) * G (z, z') + b * R (z, z')))
    (h0 : ∫⁻ z, ENNReal.ofReal (G (z, z)) ∂μ ≤ ENNReal.ofReal G₀) (k : ℕ)
    (hR : ∀ j < k, ∫⁻ o, ENNReal.ofReal (R (run F o.1 o.2 j, run F' o.1 o.2 j)) ∂μ.prod (draws ρ) ≤ ENNReal.ofReal M) :
    ∫⁻ o, ENNReal.ofReal (G (run F o.1 o.2 k, run F' o.1 o.2 k)) ∂μ.prod (draws ρ) ≤ ENNReal.ofReal (G₀ + b * M / a) := by
  have κ0 : 0 ≤ 1 - a := by linarith
  refine (pair mF mF' mG mR G0 R0 κ0 b0 g0 M0 dr h0 k hR).trans (ENNReal.ofReal_le_ofReal ?_)
  have e : (1 - a) ^ k ≤ 1 := pow_le_one₀ κ0 (by linarith)
  have s : ∑ j ∈ range k, (1 - a) ^ j ≤ 1 / a := by
    have g := geom_sum_mul (1 - a) k
    rw [le_div_iff₀ a0]
    have := pow_nonneg κ0 k
    linarith
  calc _ ≤ 1 * G₀ + b * M * (1 / a) := by gcongr
    _ = _ := by ring

end chain

section step

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] {p : B → ℝ} {ν : Measure B} [IsProbabilityMeasure ν]

/-- **The mean over the batch and the refresh vector** `ζ` of a function that is at most a polynomial in `ζ`. The term linear in `ζ` has mean zero. The dimension is
`D`, and `E ‖ζ‖ ^ 2 = D`, `E ‖ζ‖ ^ 4 = D (D + 2)`. -/
theorem one (hν : ∀ b, ν.real {b} = p b) {f : B × E → ℝ} (f0 : ∀ o, 0 ≤ f o) {u : B → ℝ} {w : B → E} {t r : ℝ}
    (hf : ∀ b ζ, f (b, ζ) ≤ u b + ⟪w b, ζ⟫ + t * ‖ζ‖ ^ 2 + r * ‖ζ‖ ^ 4) :
    ∫⁻ o, ENNReal.ofReal (f o) ∂ν.prod (stdGaussian E) ≤
      ENNReal.ofReal (∑ b, p b * u b + t * Module.finrank ℝ E + r * (Module.finrank ℝ E * (Module.finrank ℝ E + 2))) := by
  obtain ⟨c, hc⟩ : ∃ c, c = t * Module.finrank ℝ E + r * ((Module.finrank ℝ E : ℝ) * (Module.finrank ℝ E + 2)) := ⟨_, rfl⟩
  have p0 : ∀ b, 0 ≤ p b := fun b => by rw [← hν]; exact measureReal_nonneg
  have p1 : ∑ b, p b = 1 := by simp only [← hν]; rw [sum_measureReal_singleton]; simp
  have i0 : ∀ b, Integrable (fun ζ : E => ⟪w b, ζ⟫) (stdGaussian E) := fun b =>
    (RadiusHmc.inner_int (w b) 1).congr (.of_forall fun ζ => pow_one _)
  have i1 : ∀ b, Integrable (fun ζ : E => u b + ⟪w b, ζ⟫) (stdGaussian E) := fun b => (integrable_const _).add (i0 b)
  have i2 : Integrable (fun ζ : E => t * ‖ζ‖ ^ 2) (stdGaussian E) := (RadiusHmc.norm_int 2).const_mul t
  have i4 : Integrable (fun ζ : E => r * ‖ζ‖ ^ 4) (stdGaussian E) := (RadiusHmc.norm_int 4).const_mul r
  have i3 : ∀ b, Integrable (fun ζ : E => u b + ⟪w b, ζ⟫ + t * ‖ζ‖ ^ 2) (stdGaussian E) := fun b => (i1 b).add i2
  have ig : ∀ b, Integrable (fun ζ : E => u b + ⟪w b, ζ⟫ + t * ‖ζ‖ ^ 2 + r * ‖ζ‖ ^ 4) (stdGaussian E) := fun b => (i3 b).add i4
  have g0 : ∀ b (ζ : E), 0 ≤ u b + ⟪w b, ζ⟫ + t * ‖ζ‖ ^ 2 + r * ‖ζ‖ ^ 4 := fun b ζ => (f0 (b, ζ)).trans (hf b ζ)
  have val : ∀ b, ∫ ζ, (u b + ⟪w b, ζ⟫ + t * ‖ζ‖ ^ 2 + r * ‖ζ‖ ^ 4) ∂stdGaussian E = u b + c := fun b => by
    rw [integral_add (i3 b) i4, integral_add (i1 b) i2, integral_add (integrable_const _) (i0 b),
      integral_const_mul, integral_const_mul, SphereMoments.norm_moments.1, SphereMoments.norm_moments.2, (RadiusHmc.inner_moments (w b)).1, hc]
    simp; ring
  have v0 : ∀ b, 0 ≤ u b + c := fun b => by rw [← val b]; exact integral_nonneg (g0 b)
  have mb : ∀ b, ν {b} = ENNReal.ofReal (p b) := fun b => by rw [← hν, ofReal_measureReal]
  have mg : Measurable fun o : B × E => ENNReal.ofReal (u o.1 + ⟪w o.1, o.2⟫ + t * ‖o.2‖ ^ 2 + r * ‖o.2‖ ^ 4) :=
    measurable_from_prod_countable_right fun b => by fun_prop
  calc ∫⁻ o, ENNReal.ofReal (f o) ∂ν.prod (stdGaussian E)
      ≤ ∫⁻ o, ENNReal.ofReal (u o.1 + ⟪w o.1, o.2⟫ + t * ‖o.2‖ ^ 2 + r * ‖o.2‖ ^ 4) ∂ν.prod (stdGaussian E) :=
        lintegral_mono fun o => ENNReal.ofReal_le_ofReal (hf o.1 o.2)
    _ = ∑ b, ENNReal.ofReal (u b + c) * ENNReal.ofReal (p b) := by
        rw [lintegral_prod _ mg.aemeasurable, lintegral_fintype]
        refine sum_congr rfl fun b _ => ?_
        rw [mb, ← ofReal_integral_eq_lintegral_ofReal (ig b) (.of_forall (g0 b)), val]
    _ = ENNReal.ofReal (∑ b, (u b + c) * p b) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun b _ => mul_nonneg (v0 b) (p0 b)]
        exact sum_congr rfl fun b _ => (ENNReal.ofReal_mul (v0 b)).symm
    _ = _ := by
        congr 1
        simp only [add_mul, sum_add_distrib]
        rw [← mul_sum, p1, mul_one, hc, add_assoc]
        congr 1
        exact sum_congr rfl fun b _ => mul_comm _ _

end step

end RTS.BigIter
