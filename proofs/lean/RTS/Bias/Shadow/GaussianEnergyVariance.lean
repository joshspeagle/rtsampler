import RTS.Bias.Shadow.GaussianStepsRate
import RTS.Basics.Metropolis.PairedMapsExactness

/-!
# Variance and mean of the energy error on the Gaussian (paper: `thm:energy`(i))

`W` is the energy error of `K` DKD steps of size `h = S/K` with the exact kick on `N(0, I_D)`, and `r_m(S)` is the
autocorrelation of `m = |x|² - (x·u)²` along the exact flow. Then
`Var W = h⁴ (1 - r_m(S)) / (36 (D-1)) + O(h⁶)` and `E W = Var W / 2 + O(h⁸)` (`energy_error`).

The energy error is `W = -(c h²/12)(m_K - m₀) + ∑ (D-1) Γ_r` (`split`), where the sum is at most `S h⁴ (|x₀| + S)⁵ / 45`
at every start (`defect_sum_le`), and `m_K = m(φ_S z₀) + O(h²)` with an error that has all Gaussian moments
(`ShadowRate.rate`). No set of good starts is needed. The mean uses the reversal of the trajectory (`half_odd`).
-/

open MeasureTheory Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShadowEnergy

/-! ### Elementary bounds -/

theorem exp_taylor (x : ℝ) (n : ℕ) : |exp x - ∑ m ∈ Finset.range n, x ^ m / m.factorial| ≤ |x| ^ n * exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) n
  have e : Complex.exp (x : ℂ) - ∑ m ∈ Finset.range n, (x : ℂ) ^ m / m.factorial =
      ((exp x - ∑ m ∈ Finset.range n, x ^ m / m.factorial : ℝ) : ℂ) := by push_cast; rfl
  rwa [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h

theorem exp_one (w : ℝ) : |1 - exp (-w)| ≤ |w| * exp |w| := by
  have h := exp_taylor (-w) 1
  rw [abs_neg, abs_sub_comm] at h
  simpa using h

theorem exp_three (w : ℝ) : |1 - exp (-w) - w + w ^ 2 / 2| ≤ |w| ^ 3 * exp |w| := by
  have h := exp_taylor (-w) 3
  rw [abs_neg, abs_sub_comm] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  simp [Finset.sum_range_succ, Nat.factorial]; ring

/-! ### The moments of an energy error -/

section moments
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Ω} {W : Ω → ℝ}

/-- `E g(W) = ½ E[g(W)(1 - e^{-W})]` for every odd `g`. -/
theorem half_odd (h : FlipSymmetric P F W) {g : ℝ → ℝ} (mg : Measurable g) (og : ∀ w, g (-w) = -g w)
    (hW : Integrable (fun z => g (W z)) P) :
    ∫ z, g (W z) ∂P = (∫ z, g (W z) * (1 - exp (-W z)) ∂P) / 2 := by
  have he : Measurable fun z => exp (-W z) := measurable_exp.comp h.measW.neg
  have mgW : Measurable fun z => g (W z) := mg.comp h.measW
  have hi : Integrable (fun z => g (W z) * exp (-W z)) P := by
    have h1 : Integrable (fun z => g (W z)) ((P.withDensity fun z => ENNReal.ofReal (exp (-W z))).map F) := by
      rw [RTS.map_withDensity h]; exact hW
    rw [integrable_map_measure mgW.aestronglyMeasurable h.measF.aemeasurable,
      integrable_withDensity_iff_integrable_smul' he.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
    refine h1.neg.congr (.of_forall fun z => ?_)
    simp [h.odd, og, ENNReal.toReal_ofReal (exp_pos _).le, mul_comm]
  have h2 : ∫ z, g (W z) ∂P = -∫ z, g (W z) * exp (-W z) ∂P := by
    conv_lhs => rw [← RTS.map_withDensity h]
    rw [integral_map h.measF.aemeasurable mgW.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul he.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_neg]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp [h.odd, og, ENNReal.toReal_ofReal (exp_pos _).le, mul_comm]
  simp only [mul_sub, mul_one]
  rw [integral_sub hW hi]; linarith

theorem abs_integral_le {f A : Ω → ℝ} {C : ℝ} (iA : Integrable A P) (hb : ∀ z, |f z| ≤ C * A z) :
    |∫ z, f z ∂P| ≤ C * ∫ z, A z ∂P := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (iA.const_mul C) (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)

/-- The abstract form of `thm:energy`(i): if `W₁ = O(h²)`, `W - W₁ = O(h⁴)` and `e^{|W|}` have a common envelope `A ≥ 1`
with five moments, then `Var W = E W₁² + O(h⁶)` and `E W = Var W / 2 + O(h⁸)`. -/
theorem moments_abstract [IsProbabilityMeasure P] (h : FlipSymmetric P F W) {W1 A : Ω → ℝ} (m1 : Measurable W1)
    (mA : Measurable A) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (A1 : ∀ z, 1 ≤ A z) (iA : Integrable (fun z => A z ^ 5) P)
    (b1 : ∀ z, |W1 z| ≤ A z * t ^ 2) (b2 : ∀ z, |W z - W1 z| ≤ A z * t ^ 4) (b3 : ∀ z, exp |W z| ≤ A z) :
    |Var[W; P] - ∫ z, W1 z ^ 2 ∂P| ≤ (3 * (∫ z, A z ^ 5 ∂P) + 4 * (∫ z, A z ^ 5 ∂P) ^ 2) * t ^ 6 ∧
      |∫ z, W z ∂P - Var[W; P] / 2| ≤ (10 * (∫ z, A z ^ 5 ∂P) + 2 * (∫ z, A z ^ 5 ∂P) ^ 2) * t ^ 8 := by
  set M := ∫ z, A z ^ 5 ∂P with hM
  have mW := h.measW
  have A0 : ∀ z, 0 ≤ A z := fun z => zero_le_one.trans (A1 z)
  have t42 : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one t0 t1 (by norm_num)
  have t86 : t ^ 8 ≤ t ^ 6 := pow_le_pow_of_le_one t0 t1 (by norm_num)
  have b : ∀ z, |W z| ≤ 2 * A z * t ^ 2 := fun z => by
    have : W z = W1 z + (W z - W1 z) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left t42 (A0 z)
    linarith [b1 z, b2 z]
  have pw : ∀ z, ∀ k ≤ 5, A z ^ k ≤ A z ^ 5 := fun z k hk => pow_le_pow_right₀ (A1 z) hk
  have M0 : 0 ≤ M := integral_nonneg fun z => pow_nonneg (A0 z) 5
  -- integrability from the envelope
  have int : ∀ {f : Ω → ℝ}, Measurable f → ∀ C : ℝ, (∀ z, |f z| ≤ C * A z ^ 5) → Integrable f P := fun mf C hb =>
    (iA.const_mul C).mono' mf.aestronglyMeasurable (.of_forall hb)
  have w1 : ∀ z, |W z| ≤ 2 * t ^ 2 * A z ^ 5 := fun z => by
    have := mul_le_mul_of_nonneg_left (pw z 1 (by norm_num)) (by positivity : 0 ≤ 2 * t ^ 2)
    rw [pow_one] at this
    linarith [b z]
  have w2 : ∀ z, |W z ^ 2| ≤ 4 * t ^ 4 * A z ^ 5 := fun z => by
    rw [abs_pow]
    calc |W z| ^ 2 ≤ (2 * A z * t ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (b z) 2
      _ = 4 * t ^ 4 * A z ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pw z 2 (by norm_num)) (by positivity)
  have w3 : ∀ z, |W z ^ 3| ≤ 8 * t ^ 6 * A z ^ 5 := fun z => by
    rw [abs_pow]
    calc |W z| ^ 3 ≤ (2 * A z * t ^ 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (b z) 3
      _ = 8 * t ^ 6 * A z ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pw z 3 (by norm_num)) (by positivity)
  have w4 : ∀ z, |W z| ^ 4 * exp |W z| ≤ 16 * t ^ 8 * A z ^ 5 := fun z => by
    calc |W z| ^ 4 * exp |W z| ≤ (2 * A z * t ^ 2) ^ 4 * A z :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (b z) 4) (b3 z) (exp_pos _).le (by have := A0 z; positivity)
      _ = 16 * t ^ 8 * A z ^ 5 := by ring
  have i1 : Integrable W P := int mW _ w1
  have i2 : Integrable (fun z => W z ^ 2) P := int (mW.pow_const 2) _ w2
  have i3 : Integrable (fun z => W z ^ 3) P := int (mW.pow_const 3) _ w3
  have mem : MemLp W 2 P := (memLp_two_iff_integrable_sq mW.aestronglyMeasurable).mpr i2
  -- the third moment
  have c3 : |∫ z, W z ^ 3 ∂P| ≤ 8 * M * t ^ 8 := by
    rw [half_odd h (g := fun w => w ^ 3) (by fun_prop) (fun w => by ring) i3, abs_div, abs_two, div_le_iff₀ two_pos]
    refine (abs_integral_le (C := 16 * t ^ 8) iA fun z => ?_).trans_eq (by rw [← hM]; ring)
    refine le_trans ?_ (w4 z)
    rw [abs_mul, abs_pow]
    calc |W z| ^ 3 * |1 - exp (-W z)| ≤ |W z| ^ 3 * (|W z| * exp |W z|) := by gcongr; exact exp_one _
      _ = _ := by ring
  -- the mean, first bound
  have c1 : |∫ z, W z ∂P| ≤ 2 * M * t ^ 4 := by
    rw [half_odd h (g := fun w => w) measurable_id (fun w => rfl) i1, abs_div, abs_two, div_le_iff₀ two_pos]
    refine (abs_integral_le (C := 4 * t ^ 4) iA fun z => ?_).trans_eq (by rw [← hM]; ring)
    rw [abs_mul]
    calc |W z| * |1 - exp (-W z)| ≤ |W z| * (|W z| * exp |W z|) := by gcongr; exact exp_one _
      _ = |W z| ^ 2 * exp |W z| := by ring
      _ ≤ (2 * A z * t ^ 2) ^ 2 * A z :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (b z) 2) (b3 z) (exp_pos _).le (by have := A0 z; positivity)
      _ = 4 * t ^ 4 * A z ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pw z 3 (by norm_num)) (by positivity)
  -- the mean through the second moment
  have c2 : |∫ z, W z ∂P - (∫ z, W z ^ 2 ∂P) / 2| ≤ 10 * M * t ^ 8 := by
    set r : Ω → ℝ := fun z => W z * (1 - exp (-W z)) - W z ^ 2 + W z ^ 3 / 2 with hr
    have rb : ∀ z, |r z| ≤ 16 * t ^ 8 * A z ^ 5 := fun z => by
      refine le_trans ?_ (w4 z)
      have e : r z = W z * (1 - exp (-W z) - W z + W z ^ 2 / 2) := by rw [hr]; ring
      rw [e, abs_mul]
      calc |W z| * |1 - exp (-W z) - W z + W z ^ 2 / 2| ≤ |W z| * (|W z| ^ 3 * exp |W z|) := by gcongr; exact exp_three _
        _ = _ := by ring
    have mr : Measurable r := by rw [hr]; fun_prop
    have ir : Integrable r P := int mr _ rb
    have i4 : Integrable (fun z => r z + W z ^ 2) P := ir.add i2
    have e1 : ∫ z, W z * (1 - exp (-W z)) ∂P = ∫ z, r z ∂P + ∫ z, W z ^ 2 ∂P - (∫ z, W z ^ 3 ∂P) / 2 := by
      rw [← integral_add ir i2, ← integral_div, ← integral_sub i4 (i3.div_const 2)]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [hr]; ring
    have e2 := half_odd h (g := fun w => w) measurable_id (fun w => rfl) i1
    have e3 : ∫ z, W z ∂P - (∫ z, W z ^ 2 ∂P) / 2 = (∫ z, r z ∂P) / 2 - (∫ z, W z ^ 3 ∂P) / 4 := by
      rw [e2, e1]; ring
    have r1 : |∫ z, r z ∂P| ≤ 16 * t ^ 8 * M := abs_integral_le iA rb
    rw [e3]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_two, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  -- the second moment
  have d2 : |∫ z, W z ^ 2 ∂P - ∫ z, W1 z ^ 2 ∂P| ≤ 3 * M * t ^ 6 := by
    have j1 : Integrable (fun z => W1 z ^ 2) P := int (m1.pow_const 2) (t ^ 4) fun z => by
      rw [abs_pow]
      calc |W1 z| ^ 2 ≤ (A z * t ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (b1 z) 2
        _ = t ^ 4 * A z ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pw z 2 (by norm_num)) (by positivity)
    rw [← integral_sub i2 j1]
    refine (abs_integral_le (C := 3 * t ^ 6) iA fun z => ?_).trans_eq (by rw [← hM]; ring)
    have e : W z ^ 2 - W1 z ^ 2 = (W z - W1 z) * (W z + W1 z) := by ring
    rw [e, abs_mul]
    calc |W z - W1 z| * |W z + W1 z| ≤ A z * t ^ 4 * (3 * A z * t ^ 2) := by
          refine mul_le_mul (b2 z) ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by have := A0 z; positivity)
          linarith [b z, b1 z]
      _ = 3 * t ^ 6 * A z ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pw z 2 (by norm_num)) (by positivity)
  have v : Var[W; P] = ∫ z, W z ^ 2 ∂P - (∫ z, W z ∂P) ^ 2 := by
    rw [variance_eq_sub mem]; rfl
  have sq : (∫ z, W z ∂P) ^ 2 ≤ 4 * M ^ 2 * t ^ 8 := by
    rw [← sq_abs]
    calc _ ≤ (2 * M * t ^ 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) c1 2
      _ = _ := by ring
  have sq0 := sq_nonneg (∫ z, W z ∂P)
  constructor
  · rw [v]
    have e : ∫ z, W z ^ 2 ∂P - (∫ z, W z ∂P) ^ 2 - ∫ z, W1 z ^ 2 ∂P =
        (∫ z, W z ^ 2 ∂P - ∫ z, W1 z ^ 2 ∂P) - (∫ z, W z ∂P) ^ 2 := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg sq0]
    have := mul_le_mul_of_nonneg_left t86 (by positivity : 0 ≤ 4 * M ^ 2)
    linarith
  · rw [v]
    have e : ∫ z, W z ∂P - (∫ z, W z ^ 2 ∂P - (∫ z, W z ∂P) ^ 2) / 2 =
        (∫ z, W z ∂P - (∫ z, W z ^ 2 ∂P) / 2) + (∫ z, W z ∂P) ^ 2 / 2 := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ (∫ z, W z ∂P) ^ 2 / 2)]
    linarith

end moments

/-! ### The reversal of a trajectory -/

section word
open RTS.Sampler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A palindromic trajectory followed by the flip is undone by itself, and its energy error changes sign. -/
theorem flipSym {B : Type*} [MeasurableSpace B] {g : B → E → E} (hg : Measurable fun p : E × B => g p.2 p.1) {L : E → ℝ}
    (hL : Measurable L) {l : List (Sub × B)} (hl : l.reverse = l) :
    FlipSymmetric (rho L) (fun z => Sampler.flip (Sampler.run g l z)) (energy L g l) where
  measF := measurable_flip.comp (measurable_run' hg l).1
  measW := by
    obtain ⟨a, b⟩ := measurable_run' hg l
    unfold energy; fun_prop
  invol z := by
    have := run_reverse g l z
    rw [hl] at this
    rw [this, Sampler.flip_flip]
  odd z := by
    have h1 := run_reverse g l z
    have h2 := tot_reverse g l z
    rw [hl] at h1 h2
    simp only [energy, h1, h2]
    simp only [Sampler.flip]; ring
  cov f hf := by
    have h1 := lintegral_energy hg hL l (hf.comp measurable_flip)
    simp only [Function.comp_def] at h1
    rw [h1]
    exact (flip_rho (L := L)).lintegral_comp hf

end word

/-! ### The Gaussian trajectory -/

section gauss
open RTS.Sampler RTS.FlowSteps RTS.FlowMap RTS.GaussianStart RTS.ShadowDensity RTS.ShadowThm RTS.ShadowGauss
open RTS.ShadowMain RTS.RadialChain RTS.FlowVarW RTS.KdkGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The energy error of `K` DKD steps of size `h` on the Gaussian. -/
noncomputable def WK (h : ℝ) (K : ℕ) (z : Phase E) : ℝ :=
  energy L0 (fun _ : Unit => G E) (moves (DKD h) fun _ : Fin K => ()) z

theorem fld_G : fld (scr (L0 : E → ℝ)) = G E := by funext x; rw [fld, scr_L0, G]

theorem G_pull : G E = pull (cod E : ℝ)⁻¹ := by funext x; rw [G, pull]; module

variable [MeasurableSpace E] [BorelSpace E]

/-- The energy error is `-(c h²/12)(m_K - m₀)` plus the defects of the steps. -/
theorem split (h : ℝ) (K : ℕ) (z : Phase E) : WK h K z =
    -((cod E : ℝ)⁻¹ * h ^ 2 / 12) * (mm ((st (G E) (DKD h))^[K] z) - mm z) +
      ∑ k ∈ Finset.range K, dg h ((st (G E) (DKD h))^[k] z) := by
  set Φ := st (G E) (DKD h) with hΦ
  rw [WK, energy_sum]
  have e : ∀ y : Phase E, L0 (Φ y).1 - L0 y.1 + cod E * lt (G E) (DKD h) y =
      dg h y - (cod E : ℝ)⁻¹ * h ^ 2 / 12 * (mm (Φ y) - mm y) := fun y => by
    rw [dg, defect_dens, fld_G]
    simp only [phiD_L0]; ring
  have tel : ∑ k ∈ Finset.range K, (mm (Φ (Φ^[k] z)) - mm (Φ^[k] z)) = mm (Φ^[K] z) - mm z := by
    have := Finset.sum_range_sub (fun k => mm (Φ^[k] z)) K
    simpa only [Function.iterate_succ_apply', Function.iterate_zero, id] using this
  rw [Finset.sum_congr rfl fun k _ => e (Φ^[k] z), Finset.sum_sub_distrib, ← Finset.mul_sum, tel]; ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- The midpoints of the trajectory stay within `|x₀| + K h`. -/
theorem mid_le {h : ℝ} (h0 : 0 ≤ h) {K k : ℕ} (hk : k < K) (z : Phase E) :
    ‖mid h ((st (G E) (DKD h))^[k] z)‖ ≤ ‖z.1‖ + K * h := by
  have h1 := iter_disp (F := G E) (DKD 1) h0 z k
  rw [← DKD_scale, show darc (DKD 1) = 1 by norm_num [darc, DKD], mul_one] at h1
  have h2 := norm_add_le ((st (G E) (DKD h))^[k] z).1 ((h / 2) • (((st (G E) (DKD h))^[k] z).2 : E))
  rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h2
  have h3 : ((k : ℝ) + 1) * h ≤ K * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) h0
  exact h2.trans (by linarith)

omit [MeasurableSpace E] [BorelSpace E] in
theorem c_bounds (hD : 2 ≤ Module.finrank ℝ E) : 0 ≤ (cod E : ℝ)⁻¹ ∧ (cod E : ℝ)⁻¹ ≤ 1 := by
  have : (1 : ℝ) ≤ cod E := by unfold cod; exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ E - 1)
  exact ⟨by positivity, inv_le_one_of_one_le₀ this⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- The sum of the defects is at most `S h⁴ (|x₀| + S)⁵ / 45` at every start, `S = K h`. -/
theorem defect_sum_le (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 ≤ h) (K : ℕ) (z : Phase E) :
    |∑ k ∈ Finset.range K, dg h ((st (G E) (DKD h))^[k] z)| ≤ K * h * h ^ 4 * (‖z.1‖ + K * h) ^ 5 / 45 := by
  obtain ⟨c0, c1⟩ := c_bounds hD
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _k ∈ Finset.range K, h ^ 5 * (‖z.1‖ + K * h) ^ 5 / 45 := by
        refine Finset.sum_le_sum fun k hk => (dg_le h (cod_ne hD) _).trans ?_
        rw [abs_of_nonneg h0]
        have m := mid_le h0 (Finset.mem_range.mp hk) z
        have c4 : (cod E : ℝ)⁻¹ ^ 4 / 45 ≤ 1 / 45 := by
          have := pow_le_one₀ (n := 4) c0 c1; linarith
        calc _ ≤ 1 / 45 * h ^ 5 * (‖z.1‖ + K * h) ^ 5 := by gcongr
          _ = _ := by ring
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem iter_dist {h : ℝ} (h0 : 0 ≤ h) (z : Phase E) (k : ℕ) : ‖((st (G E) (DKD h))^[k] z).1 - z.1‖ ≤ k * h := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := st_disp (F := G E) (DKD 1) h0 ((st (G E) (DKD h))^[k] z)
    rw [← DKD_scale, show darc (DKD 1) = 1 by norm_num [darc, DKD], mul_one] at this
    rw [Function.iterate_succ_apply']
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((st (G E) (DKD h))^[k] z).1 _).trans ?_
    push_cast; linarith

omit [MeasurableSpace E] [BorelSpace E] in
theorem sq_diff {x y : E} {a : ℝ} (h : ‖y - x‖ ≤ a) : |(‖y‖ ^ 2 - ‖x‖ ^ 2) / 2| ≤ a * ‖x‖ + a ^ 2 / 2 := by
  have h1 := norm_sub_norm_le y x
  have h2 := norm_sub_norm_le x y
  rw [norm_sub_rev] at h2
  have a0 := (norm_nonneg _).trans h
  have h3 : |‖y‖ - ‖x‖| ≤ a := abs_le.mpr ⟨by linarith, by linarith⟩
  have h4 : |‖y‖ + ‖x‖| ≤ 2 * ‖x‖ + a := by
    rw [abs_of_nonneg (by positivity)]; linarith
  have e : (‖y‖ ^ 2 - ‖x‖ ^ 2) / 2 = (‖y‖ - ‖x‖) * (‖y‖ + ‖x‖) / 2 := by ring
  rw [e, abs_div, abs_mul, abs_two, div_le_iff₀ two_pos]
  calc _ ≤ a * (2 * ‖x‖ + a) := mul_le_mul h3 h4 (abs_nonneg _) a0
    _ = _ := by ring

/-- `|W| ≤ 2 S |x₀| + (3/2) S²` at every start, `S = K h`. -/
theorem abs_WK_le (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 ≤ h) (K : ℕ)
    (z : Phase E) : |WK h K z| ≤ 2 * (K * h) * ‖z.1‖ + 3 / 2 * (K * h) ^ 2 := by
  have cn := cod_ne hD
  have cp : (0 : ℝ) ≤ cod E := Nat.cast_nonneg _
  obtain ⟨a, b⟩ := run_moves (F := G E) (DKD h) K z
  have e : WK h K z = (‖((st (G E) (DKD h))^[K] z).1‖ ^ 2 - ‖z.1‖ ^ 2) / 2 +
      ∑ k ∈ Finset.range K, cod E * lt (G E) (DKD h) ((st (G E) (DKD h))^[k] z) := by
    rw [WK, energy, a, b, Finset.mul_sum, L0, L0]; ring
  have t1 := sq_diff (iter_dist h0 z K)
  have t2 : |∑ k ∈ Finset.range K, cod E * lt (G E) (DKD h) ((st (G E) (DKD h))^[k] z)| ≤
      K * (h * (‖z.1‖ + K * h)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _k ∈ Finset.range K, h * (‖z.1‖ + K * h) := Finset.sum_le_sum fun k hk => by
          have m := mid_le h0 (Finset.mem_range.mp hk) z
          set w := (st (G E) (DKD h))^[k] z
          rw [← fld_G, (step_eq h w).2, abs_mul, abs_of_nonneg cp]
          have h1 := AvgKick.abs_log_ZK (h • fld (scr L0) (mid h w)) w.2
          rw [fld_G, G, norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, Nat.abs_cast,
            abs_of_nonneg h0] at h1
          rw [fld_G, G]
          calc _ ≤ (cod E : ℝ) * (h * ((cod E : ℝ)⁻¹ * ‖mid h w‖)) := mul_le_mul_of_nonneg_left h1 cp
            _ = h * ‖mid h w‖ := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left m h0
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans_eq ?_)
  ring

theorem flipSym_WK {h : ℝ} (K : ℕ) : FlipSymmetric (rho (L0 : E → ℝ))
    (fun z => Sampler.flip (Sampler.run (fun _ : Unit => G E) (moves (DKD h) fun _ : Fin K => ()) z)) (WK h K) := by
  have mg : Measurable fun p : E × Unit => (fun _ : Unit => G E) p.2 p.1 :=
    ((lip_G (E := E)).continuous.measurable).comp measurable_fst
  exact flipSym mg measurable_L0 (moves_rev (T := DKD h) rfl fun _ : Fin K => ()).symm

/-- All exponential moments of `|x₀|` are finite. -/
theorem integrable_exp_norm [Nontrivial E] (b : ℝ) : Integrable (fun z : Phase E => exp (b * ‖z.1‖)) (rho L0) := by
  rw [rho_L0]
  obtain ⟨C, C0, hC⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  have i1 : Integrable (fun x : E => exp (b * ‖x‖)) (stdGaussian E) := by
    refine (hC.const_mul (exp (b ^ 2 / (4 * C)))).mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add, exp_le_exp]
    have := mul_nonneg C0.le (sq_nonneg (‖x‖ - b / (2 * C)))
    have e : C * (‖x‖ - b / (2 * C)) ^ 2 = C * ‖x‖ ^ 2 - b * ‖x‖ + b ^ 2 / (4 * C) := by field_simp; ring
    linarith
  exact i1.comp_fst _

/-- The leading part of the energy error, `-(c h²/12)[m(φ_S z₀) - m(z₀)]`. -/
noncomputable def W1 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h S : ℝ) (z : Phase E) : ℝ := -((cod E : ℝ)⁻¹ * h ^ 2 / 12) * (mm (flow (G E) S z) - mm z)

omit [MeasurableSpace E] [BorelSpace E] in
theorem sq_exp {r : ℝ} (hr : 0 ≤ r) : r ^ 2 ≤ 2 * exp r ∧ r ^ 5 ≤ 120 * exp r := by
  have h2 := Real.pow_div_factorial_le_exp r hr 2
  have h5 := Real.pow_div_factorial_le_exp r hr 5
  rw [div_le_iff₀ (by positivity)] at h2 h5
  norm_num [Nat.factorial] at h2 h5
  exact ⟨by linarith, by linarith⟩

/-- A common envelope `C e^{a |x₀|}` for `W₁/h²`, `(W - W₁)/h⁴` and `e^{|W|}`. -/
theorem envelope (hD : 2 ≤ Module.finrank ℝ E) {S : ℝ} (S0 : 0 ≤ S) : ∃ C a : ℝ, 1 ≤ C ∧ 0 ≤ a ∧
    ∀ K : ℕ, 0 < K → S ≤ K → ∀ z : Phase E, |W1 E (S / K) S z| ≤ C * exp (a * ‖z.1‖) * (S / K) ^ 2 ∧
      |WK (S / K) K z - W1 E (S / K) S z| ≤ C * exp (a * ‖z.1‖) * (S / K) ^ 4 ∧
      exp |WK (S / K) K z| ≤ C * exp (a * ‖z.1‖) := by
  obtain ⟨c0, c1⟩ := c_bounds hD
  obtain ⟨C, a, C0, a0, hC⟩ := ShadowRate.rate (E := E) c0 c1 S0
  set C1 := 1 + C + exp S + 3 * S * exp S + exp (3 / 2 * S ^ 2) with hC1
  set a1 := a + 1 + 2 * S with ha1
  have p1 : 0 ≤ 3 * S * exp S := by positivity
  have p2 := exp_pos S
  have p3 := exp_pos (3 / 2 * S ^ 2)
  refine ⟨C1, a1, by rw [hC1]; linarith, by positivity, fun K hK hSK z => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  set h := S / K with hh
  have h0 : 0 ≤ h := by positivity
  have Kh : K * h = S := by rw [hh]; field_simp
  set r := ‖z.1‖ with hr
  have r0 : 0 ≤ r := norm_nonneg _
  have e1 : exp r ≤ exp (a1 * r) := exp_le_exp.mpr (by rw [ha1]; nlinarith [mul_nonneg a0 r0, mul_nonneg S0 r0])
  have e2 : exp (a * r) ≤ exp (a1 * r) := exp_le_exp.mpr (by rw [ha1]; nlinarith [mul_nonneg S0 r0])
  have e3 : exp (2 * S * r) ≤ exp (a1 * r) := exp_le_exp.mpr (by rw [ha1]; nlinarith [mul_nonneg a0 r0])
  have E0 := exp_pos (a1 * r)
  have ers : exp (r + S) = exp S * exp r := by rw [← exp_add]; congr 1; ring
  obtain ⟨s2, s5⟩ := sq_exp (by positivity : 0 ≤ r + S)
  have hG : G E = pull (cod E : ℝ)⁻¹ := G_pull
  refine ⟨?_, ?_, ?_⟩
  · -- `W₁`
    have m1 := mm_nn (flow (G E) S z)
    have m2 := mm_nn z
    have n1 := norm_flow_le (lip_G (E := E)) S z
    rw [abs_of_nonneg S0] at n1
    have b1 : ‖(flow (G E) S z).1‖ ^ 2 ≤ (r + S) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) n1 2
    have b2 : ‖z.1‖ ^ 2 ≤ (r + S) ^ 2 := pow_le_pow_left₀ r0 (by linarith) 2
    have b3 : |mm (flow (G E) S z) - mm z| ≤ (r + S) ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [W1, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    calc _ ≤ 1 * h ^ 2 / 12 * (2 * (exp S * exp r)) := by
          rw [ers] at s2
          exact mul_le_mul (by gcongr) (b3.trans s2) (abs_nonneg _) (by positivity)
      _ ≤ exp S * exp (a1 * r) * h ^ 2 := by
          have := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ exp S * h ^ 2)
          have q : 0 ≤ exp S * exp r * h ^ 2 := by positivity
          linarith
      _ ≤ _ := by
          have : exp S ≤ C1 := by rw [hC1]; linarith
          gcongr
  · -- `W - W₁`
    have g1 := hC K hK hSK z
    rw [← hG, ← hh] at g1
    have g2 := defect_sum_le hD h0 K z
    rw [Kh] at g2
    have e : WK h K z - W1 E h S z = -((cod E : ℝ)⁻¹ * h ^ 2 / 12) *
        (mm ((st (G E) (DKD h))^[K] z) - mm (flow (G E) S z)) +
        ∑ k ∈ Finset.range K, dg h ((st (G E) (DKD h))^[k] z) := by rw [split, W1]; ring
    rw [e]
    have t1 : |-((cod E : ℝ)⁻¹ * h ^ 2 / 12) * (mm ((st (G E) (DKD h))^[K] z) - mm (flow (G E) S z))| ≤
        C * exp (a1 * r) * h ^ 4 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      calc _ ≤ 1 * h ^ 2 / 12 * (C * exp (a * r) * h ^ 2) :=
            mul_le_mul (by gcongr) g1 (abs_nonneg _) (by positivity)
        _ ≤ 1 * h ^ 2 / 1 * (C * exp (a1 * r) * h ^ 2) := by gcongr; norm_num
        _ = _ := by ring
    have t2 : S * h ^ 4 * (r + S) ^ 5 / 45 ≤ 3 * S * exp S * exp (a1 * r) * h ^ 4 := by
      rw [ers] at s5
      have q : 0 ≤ S * h ^ 4 := by positivity
      have q1 := mul_le_mul_of_nonneg_left s5 q
      have q2 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ S * h ^ 4 * exp S)
      have q3 : 0 ≤ S * h ^ 4 * exp S * exp r := by positivity
      rw [div_le_iff₀ (by norm_num)]
      linarith
    refine (abs_add_le _ _).trans ((add_le_add t1 (g2.trans t2)).trans ?_)
    have : (C + 3 * S * exp S) * (exp (a1 * r) * h ^ 4) ≤ C1 * (exp (a1 * r) * h ^ 4) :=
      mul_le_mul_of_nonneg_right (by rw [hC1]; linarith) (by positivity)
    linarith
  · -- `e^{|W|}`
    have b := abs_WK_le hD h0 K z
    rw [Kh] at b
    calc exp |WK h K z| ≤ exp (2 * S * r + 3 / 2 * S ^ 2) := exp_le_exp.mpr b
      _ = exp (3 / 2 * S ^ 2) * exp (2 * S * r) := by rw [← exp_add]; congr 1; ring
      _ ≤ C1 * exp (a1 * r) := mul_le_mul (by rw [hC1]; linarith) e3 (exp_pos _).le (by rw [hC1]; positivity)

/-- `thm:energy`(i): for `N(0, I_D)` with `D ≥ 2` and `K` DKD steps of size `h = S/K ≤ 1` with the exact kick, the energy
error `W` of a trajectory from `z₀ ∼ ρ₀` satisfies `Var W = h⁴ (1 - r_m(S)) / (36 (D-1)) + O(h⁶)` and
`E W = Var W / 2 + O(h⁸)`, with constants that depend on `D` and `S` only. -/
theorem energy_error (hD : 2 ≤ Module.finrank ℝ E) {S : ℝ} (S0 : 0 ≤ S) : ∃ C, 0 ≤ C ∧ ∀ K : ℕ, 0 < K → S ≤ K →
    |Var[WK (S / K) K; rho (L0 : E → ℝ)] - (S / K) ^ 4 / (36 * ((Module.finrank ℝ E : ℝ) - 1)) * (1 - rm E S)| ≤
        C * (S / K) ^ 6 ∧
      |∫ z, WK (S / K) K z ∂rho (L0 : E → ℝ) - Var[WK (S / K) K; rho (L0 : E → ℝ)] / 2| ≤ C * (S / K) ^ 8 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : IsProbabilityMeasure (rho (L0 : E → ℝ)) := by rw [rho_L0]; infer_instance
  obtain ⟨C, a, C1, a0, hC⟩ := envelope hD S0
  have C0 : 0 ≤ C := by linarith
  set A : Phase E → ℝ := fun z => C * exp (a * ‖z.1‖) with hA
  have iA : Integrable (fun z => A z ^ 5) (rho L0) := by
    refine ((integrable_exp_norm (E := E) (5 * a)).const_mul (C ^ 5)).congr (.of_forall fun z => ?_)
    simp only [hA]
    rw [mul_pow, ← exp_nat_mul]; congr 2; push_cast; ring
  set M := ∫ z, A z ^ 5 ∂rho (L0 : E → ℝ) with hM
  have M0 : 0 ≤ M := integral_nonneg fun z => by positivity
  refine ⟨10 * M + 4 * M ^ 2, by positivity, fun K hK hSK => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  set h := S / K with hh
  have h0 : 0 ≤ h := by positivity
  have h1 : h ≤ 1 := by rw [hh, div_le_one K0]; exact hSK
  have mA : Measurable A := by fun_prop
  have mW1 : Measurable (W1 E h S) := by
    have := (flow_G hD S).measurable
    exact ((measurable_mm.comp this).sub measurable_mm).const_mul _
  obtain ⟨r1, r2⟩ := moments_abstract (flipSym_WK (E := E) (h := h) K) mW1 mA h0 h1 (fun z => by
      have := one_le_exp (by positivity : 0 ≤ a * ‖z.1‖)
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ C * exp (a * ‖z.1‖) := mul_le_mul C1 this zero_le_one C0) iA
    (fun z => (hC K hK hSK z).1) (fun z => (hC K hK hSK z).2.1) (fun z => (hC K hK hSK z).2.2)
  have e : ∫ z, W1 E h S z ^ 2 ∂rho (L0 : E → ℝ) =
      h ^ 4 / (36 * ((Module.finrank ℝ E : ℝ) - 1)) * (1 - rm E S) := by
    have d : (cod E : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
      unfold cod; rw [Nat.cast_sub (by omega)]; simp
    have d0 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by rw [← d]; exact cod_ne hD
    have s := (reversal hD S).2.2.2
    have e1 : ∀ z, W1 E h S z ^ 2 = ((cod E : ℝ)⁻¹ * h ^ 2 / 12) ^ 2 * (mm (flow (G E) S z) - mm z) ^ 2 := fun z => by
      rw [W1]; ring
    simp only [e1]
    rw [integral_const_mul, s, d]; field_simp; ring
  rw [e] at r1
  constructor
  · refine r1.trans ?_
    gcongr ?_ * _; linarith
  · refine r2.trans ?_
    gcongr ?_ * _
    nlinarith [sq_nonneg M]

end gauss

end RTS.ShadowEnergy
