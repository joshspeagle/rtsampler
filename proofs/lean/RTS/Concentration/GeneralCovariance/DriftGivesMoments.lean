import RTS.Concentration.Coordinates.AnisotropicConcentration
import RTS.Concentration.UniformStep.UniformJointLimit

/-!
# A geometric drift gives moments and a stationary law (`ass:C`, constants that do not depend on the step)

A chain with `E W(s') ≤ q W(s) + b`, `q < 1`, has `∫ W ≤ b/(1 - q)` under every stationary law (`stat_geo`), and a stationary
law exists if in addition the step is almost surely continuous and `W` has bounded sublevel sets (`exists_geo`). `path` is the
drift along a sequence of functions. `lp_of_even` passes from even moments of order `D^{-(k+1)}` to all moments. -/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RTS.StepUDrift

open CoordPath DstarJoint StepDrift

section chain

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {Φ : S × Ω → S} {N : Measure Ω} [IsProbabilityMeasure N]
  {q b : ℝ}

theorem ofReal_split (q0 : 0 ≤ q) (b0 : 0 ≤ b) {w : ℝ} (w0 : 0 ≤ w) :
    ENNReal.ofReal (q * w + b) = ENNReal.ofReal b + ENNReal.ofReal q * ENNReal.ofReal w := by
  rw [← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_add b0 (mul_nonneg q0 w0), add_comm]

/-- The drift along a sequence of functions: after `j` steps the `j`-th function has mean at most `q^j W₀ + b/(1 - q)`. -/
theorem path (mΦ : Measurable Φ) {W : ℕ → S → ℝ} (W0 : ∀ j s, 0 ≤ W j s) (q0 : 0 ≤ q) (q1 : q < 1) (b0 : 0 ≤ b)
    (dr : ∀ j s, Op Φ N (fun s => ENNReal.ofReal (W (j + 1) s)) s ≤ ENNReal.ofReal (q * W j s + b)) (j : ℕ) (s : S) :
    (Op Φ N)^[j] (fun s => ENNReal.ofReal (W j s)) s ≤ ENNReal.ofReal (q ^ j * W 0 s + b / (1 - q)) := by
  have p : 0 < 1 - q := by linarith
  have B0 : 0 ≤ b / (1 - q) := by positivity
  induction j with
  | zero =>
    refine ENNReal.ofReal_le_ofReal ?_
    rw [pow_zero, one_mul]; linarith
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    refine (CoordExist.Op_iter_mono (g := fun s => ENNReal.ofReal b + ENNReal.ofReal q * ENNReal.ofReal (W j s))
      (fun s => (dr j s).trans_eq (ofReal_split q0 b0 (W0 j s))) j s).trans ?_
    rw [CoordExist.Op_iter_affine mΦ ENNReal.ofReal_ne_top]
    refine (add_le_add_right (mul_le_mul_right ih _) _).trans ?_
    have h1 : 0 ≤ q ^ j * W 0 s + b / (1 - q) := add_nonneg (mul_nonneg (pow_nonneg q0 j) (W0 0 s)) B0
    rw [← ofReal_split q0 b0 h1]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp; ring

variable {W : S → ℝ}

/-- The iterates of one function. -/
theorem iter_geo (mΦ : Measurable Φ) (W0 : ∀ s, 0 ≤ W s) (q0 : 0 ≤ q) (q1 : q < 1) (b0 : 0 ≤ b)
    (dr : ∀ s, Op Φ N (fun s => ENNReal.ofReal (W s)) s ≤ ENNReal.ofReal (q * W s + b)) (m : ℕ) (s : S) :
    (Op Φ N)^[m] (fun s => ENNReal.ofReal (W s)) s ≤ ENNReal.ofReal (q ^ m * W s + b / (1 - q)) :=
  path (W := fun _ => W) mΦ (fun _ => W0) q0 q1 b0 (fun _ => dr) m s

/-- The mean of `W` under a stationary law. -/
theorem stat_geo (mΦ : Measurable Φ) {μ : Measure S} [IsProbabilityMeasure μ] (hμ : Stat Φ N μ) (mW : Measurable W)
    (W0 : ∀ s, 0 ≤ W s) (q0 : 0 ≤ q) (q1 : q < 1) (b0 : 0 ≤ b)
    (dr : ∀ s, Op Φ N (fun s => ENNReal.ofReal (W s)) s ≤ ENNReal.ofReal (q * W s + b)) :
    ∫⁻ s, ENNReal.ofReal (W s) ∂μ ≤ ENNReal.ofReal (b / (1 - q)) := by
  have p : 0 < 1 - q := by linarith
  have mG : Measurable fun s => ENNReal.ofReal (W s) := mW.ennreal_ofReal
  have := drift_stationary (μ := μ) mG (fun _ => ENNReal.ofReal_ne_top) (q := ENNReal.ofReal q) (b := ENNReal.ofReal b)
    (by simpa using q1) ENNReal.ofReal_ne_top (by
      intro n
      have mn : Measurable fun s => min (ENNReal.ofReal (W s)) (n : ℝ≥0∞) := mG.min measurable_const
      rw [hμ.lint mΦ mn]
      refine lintegral_mono fun s => le_min ?_ ?_
      · refine (Op_mono (g := fun s => ENNReal.ofReal (W s)) (fun s => min_le_left _ _) s).trans ((dr s).trans_eq ?_)
        rw [ofReal_split q0 b0 (W0 s), add_comm]
      · refine (Op_mono (g := fun _ => (n : ℝ≥0∞)) (fun s => min_le_right _ _) s).trans_eq ?_
        rw [Op_const])
  refine this.trans_eq ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ q0, ← ENNReal.ofReal_div_of_pos p]

/-- Existence of a stationary law. -/
theorem exists_geo [MetricSpace S] [BorelSpace S] [SecondCountableTopology S] (mΦ : Measurable Φ)
    (ct : ∀ s, ∀ᵐ ω ∂N, ContinuousAt (fun s => Φ (s, ω)) s) (mW : Measurable W) (W0 : ∀ s, 0 ≤ W s) (q0 : 0 ≤ q) (q1 : q < 1)
    (b0 : 0 ≤ b) (dr : ∀ s, Op Φ N (fun s => ENNReal.ofReal (W s)) s ≤ ENNReal.ofReal (q * W s + b))
    (cpt : ∀ n : ℕ, ∃ K : Set S, IsCompact K ∧ ∀ s, W s < n → s ∈ K) (s₀ : S) :
    ∃ μ : Measure S, IsProbabilityMeasure μ ∧ Stat Φ N μ := by
  have it := iter_geo mΦ W0 q0 q1 b0 dr
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) q1
  have m0 : m ≠ 0 := by rintro rfl; norm_num at hm
  have p : 0 < 1 - q := by linarith
  have B0 : 0 ≤ b / (1 - q) := by positivity
  refine CoordExist.exists_stat mΦ ct (G := fun s => ENNReal.ofReal (W s)) mW.ennreal_ofReal (fun n => ?_) m0
    (b := ENNReal.ofReal (b / (1 - q))) ENNReal.ofReal_ne_top (fun s => ?_) s₀
    (fun j _ => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (it j s₀))
  · obtain ⟨K, hK, H⟩ := cpt n
    refine ⟨K, hK, fun s hs => H s ?_⟩
    rwa [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (W0 s)] at hs
  · refine (it m s).trans ?_
    have e : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
    rw [e, ← ofReal_split (by norm_num) B0 (W0 s)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_right hm.le (W0 s)
    linarith

end chain

/-- A radius whose square is near `R` in the mean square sense is bounded. -/
theorem norm_bd {x R y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : (x ^ 2 - R) ^ 2 ≤ y) : x ≤ |R| + y + 1 := by
  by_contra c
  have c := not_le.mp c
  have r := le_abs_self R
  have r0 := abs_nonneg R
  have h1 : 1 ≤ x := by linarith
  have h2 : x ≤ x ^ 2 := by nlinarith
  have h3 : y + 1 ≤ x ^ 2 - R := by linarith
  nlinarith

/-- **From even moments to all moments.** `z` is the pair of scalars, `R` the radius of the noisy circular orbit. -/
theorem lp_of_even {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] {z : S → ℝ × ℝ} (mz : Measurable z)
    {R C₀ h d Ck p : ℝ} {k : ℕ} (h0 : 0 < h) (d0 : 0 < d) (C00 : 0 ≤ C₀) (Ck0 : 0 ≤ Ck) (hp : 0 < p)
    (hk2 : p ≤ 2 * ((k : ℝ) + 1)) (hR : |R - 1| ≤ C₀ * h)
    (M : ∫⁻ s, ENNReal.ofReal ((((z s).1 - R) ^ 2 + (z s).2 ^ 2) ^ (k + 1)) ∂μ ≤ ENNReal.ofReal (Ck / (d ^ 2) ^ (k + 1))) :
    ∫⁻ s, ENNReal.ofReal (rad R (z s) ^ p) ∂μ ≤ ENNReal.ofReal (2 ^ p * (1 + Ck + C₀ ^ p) * (1 / d) ^ p) ∧
      ∫⁻ s, ENNReal.ofReal (rad 1 (z s) ^ p) ∂μ ≤ ENNReal.ofReal (2 ^ p * (1 + Ck + C₀ ^ p) * (h + 1 / d) ^ p) := by
  have two : (1 : ℝ) ≤ 2 ^ p := one_le_rpow (by norm_num) hp.le
  have ed : 0 ≤ (1 / d) ^ p := by positivity
  have key : ∫⁻ s, ENNReal.ofReal (rad R (z s) ^ p) ∂μ ≤ ENNReal.ofReal ((1 + Ck) * (1 / d) ^ p) := by
    have pt : ∀ s, rad R (z s) ^ p ≤ (1 / d) ^ p + (1 / d) ^ p * (d ^ 2) ^ (k + 1) *
        (((z s).1 - R) ^ 2 + (z s).2 ^ 2) ^ (k + 1) := fun s => by
      have r0 := rad_nonneg R (z s)
      have a := rpow_le_one_add (t := rad R (z s) * d) (by positivity) hp.le hk2
      have b : rad R (z s) ^ p = (1 / d) ^ p * (rad R (z s) * d) ^ p := by
        rw [← mul_rpow (by positivity) (by positivity)]; congr 1; field_simp
      have c : ((rad R (z s) * d) ^ 2) ^ (k + 1) =
          (d ^ 2) ^ (k + 1) * (((z s).1 - R) ^ 2 + (z s).2 ^ 2) ^ (k + 1) := by
        rw [mul_pow, rad_sq, mul_pow, mul_comm]
      rw [b]
      calc _ ≤ (1 / d) ^ p * (1 + ((rad R (z s) * d) ^ 2) ^ (k + 1)) := mul_le_mul_of_nonneg_left a ed
        _ = _ := by rw [c]; ring
    have m1 : Measurable fun s => ENNReal.ofReal ((((z s).1 - R) ^ 2 + (z s).2 ^ 2) ^ (k + 1)) := by fun_prop
    calc _ ≤ ∫⁻ s, (ENNReal.ofReal ((1 / d) ^ p) + ENNReal.ofReal ((1 / d) ^ p * (d ^ 2) ^ (k + 1)) *
          ENNReal.ofReal ((((z s).1 - R) ^ 2 + (z s).2 ^ 2) ^ (k + 1))) ∂μ := by
            refine lintegral_mono fun s => ?_
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add ed (by positivity)]
            exact ENNReal.ofReal_le_ofReal (pt s)
      _ = ENNReal.ofReal ((1 / d) ^ p) + ENNReal.ofReal ((1 / d) ^ p * (d ^ 2) ^ (k + 1)) *
          ∫⁻ s, ENNReal.ofReal ((((z s).1 - R) ^ 2 + (z s).2 ^ 2) ^ (k + 1)) ∂μ := by
            rw [lintegral_add_left measurable_const, lintegral_const_mul _ m1]; simp
      _ ≤ ENNReal.ofReal ((1 / d) ^ p) + ENNReal.ofReal ((1 / d) ^ p * (d ^ 2) ^ (k + 1)) *
          ENNReal.ofReal (Ck / (d ^ 2) ^ (k + 1)) := by
            gcongr
      _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add ed (by positivity)]
            congr 1; field_simp
  have c1 : 1 + Ck ≤ 2 ^ p * (1 + Ck + C₀ ^ p) := by
    have a : 0 ≤ C₀ ^ p := rpow_nonneg C00 p
    have b : 1 * (1 + Ck + C₀ ^ p) ≤ 2 ^ p * (1 + Ck + C₀ ^ p) := mul_le_mul_of_nonneg_right two (by positivity)
    linarith
  refine ⟨key.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right c1 ed)), ?_⟩
  have C0h : 0 ≤ C₀ * h := by positivity
  have pt : ∀ s, rad 1 (z s) ^ p ≤ 2 ^ p * (C₀ * h) ^ p + 2 ^ p * rad R (z s) ^ p := fun s => by
    have a := (rad_le R 1 (z s)).trans (add_le_add_right hR _)
    have b := (rpow_le_rpow (rad_nonneg _ _) a hp.le).trans (add_rpow_le (rad_nonneg _ _) C0h hp.le)
    linarith
  have m2 : Measurable fun s => ENNReal.ofReal (rad R (z s) ^ p) :=
    (((continuous_rad _).measurable.comp mz).pow_const p).ennreal_ofReal
  have e1 : 0 ≤ 2 ^ p * (C₀ * h) ^ p := by positivity
  calc _ ≤ ∫⁻ s, (ENNReal.ofReal (2 ^ p * (C₀ * h) ^ p) + ENNReal.ofReal (2 ^ p) *
      ENNReal.ofReal (rad R (z s) ^ p)) ∂μ := by
        refine lintegral_mono fun s => ?_
        rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add e1 (mul_nonneg (by positivity) (rpow_nonneg (rad_nonneg _ _) _))]
        exact ENNReal.ofReal_le_ofReal (pt s)
    _ = ENNReal.ofReal (2 ^ p * (C₀ * h) ^ p) + ENNReal.ofReal (2 ^ p) * ∫⁻ s, ENNReal.ofReal (rad R (z s) ^ p) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const_mul _ m2]; simp
    _ ≤ ENNReal.ofReal (2 ^ p * (C₀ * h) ^ p) + ENNReal.ofReal (2 ^ p) * ENNReal.ofReal ((1 + Ck) * (1 / d) ^ p) := by gcongr
    _ = ENNReal.ofReal (2 ^ p * (C₀ * h) ^ p + 2 ^ p * ((1 + Ck) * (1 / d) ^ p)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add e1 (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have x1 : h ^ p ≤ (h + 1 / d) ^ p := rpow_le_rpow h0.le (by linarith [(by positivity : 0 ≤ 1 / d)]) hp.le
        have x2 : (1 / d) ^ p ≤ (h + 1 / d) ^ p := rpow_le_rpow (by positivity) (by linarith) hp.le
        rw [mul_rpow C00 h0.le]
        have y1 : C₀ ^ p * h ^ p ≤ C₀ ^ p * (h + 1 / d) ^ p := mul_le_mul_of_nonneg_left x1 (rpow_nonneg C00 p)
        have y2 : (1 + Ck) * (1 / d) ^ p ≤ (1 + Ck) * (h + 1 / d) ^ p := mul_le_mul_of_nonneg_left x2 (by positivity)
        have y3 := mul_le_mul_of_nonneg_left (add_le_add y1 y2) (by positivity : (0 : ℝ) ≤ 2 ^ p)
        linarith

/-- Integration of a pointwise bound `f ≤ G W`. -/
theorem lint_le {S : Type*} [MeasurableSpace S] {μ : Measure S} {f W : S → ℝ} {G x : ℝ} (G0 : 0 ≤ G)
    (h : ∀ s, f s ≤ G * W s) (H : ∫⁻ s, ENNReal.ofReal (W s) ∂μ ≤ ENNReal.ofReal x) :
    ∫⁻ s, ENNReal.ofReal (f s) ∂μ ≤ ENNReal.ofReal (G * x) := by
  calc _ ≤ ∫⁻ s, ENNReal.ofReal G * ENNReal.ofReal (W s) ∂μ := lintegral_mono fun s => by
          rw [← ENNReal.ofReal_mul G0]; exact ENNReal.ofReal_le_ofReal (h s)
    _ = ENNReal.ofReal G * ∫⁻ s, ENNReal.ofReal (W s) ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal G * ENNReal.ofReal x := by gcongr
    _ = _ := (ENNReal.ofReal_mul G0).symm

end RTS.StepUDrift
