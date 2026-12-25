import RTS.Langevin.GeneralTargets.ReferencePathError
/-!
# The mean error of the reference chain for a Brownian path (paper: `thm:langevin-general`)

`GelErr.path_err` bounds the error along one path by the quantities `Jn`. Their means over a Brownian path and a start with a density of at most
`κ` with respect to `π ⊗ N(0, I)` are at most `κ C h² D` (`J_mean`). The reasons are the independence of the increments (`path_mean`) and
the invariance of `π ⊗ N(0, I)` under the reference chain (`chain_mean`).
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.GelMean
open GelScore GelRef GelRun GelMain GelOde GelBm GelPath GelErr NearFlow
open CostSequential (draws)
open GrowRuns (run)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {s : E → E} {U : E → ℝ} {M γ h : ℝ}

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- The mean of the squared score in every dimension `D ≥ 1`. -/
theorem sec (T : Tar U s M) (hD : 1 ≤ Module.finrank ℝ E) : ∫⁻ x, ENNReal.ofReal (‖s x‖ ^ 2) ∂law U ≤ ENNReal.ofReal (6 * M * dd) := by
  have M0 := T.M0
  have cs := T.cont
  haveI := T.prob
  have D1 : (1 : ℝ) ≤ dd := by exact_mod_cast hD
  obtain ⟨A, hA⟩ : ∃ A, A = dd / 2 * log 2 := ⟨_, rfl⟩
  have l2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have A1 : A + 1 ≤ 3 / 2 * dd := by
    have : log 2 ≤ 1 := by linarith [log_two_lt_d9]
    rw [hA]; nlinarith
  have e := exp_sq T (lam := 1 / (4 * M)) (by positivity) (by field_simp; norm_num)
  have e2 : (1 - 2 * (1 / (4 * M)) * M) ^ (-(dd / 2)) = exp A := by
    have : 1 - 2 * (1 / (4 * M)) * M = 2⁻¹ := by field_simp; norm_num
    rw [this, inv_rpow (by norm_num), rpow_neg (by norm_num), inv_inv, rpow_def_of_pos (by norm_num), hA, mul_comm]
  rw [e2] at e
  have p : ∀ x, ENNReal.ofReal (‖s x‖ ^ 2) ≤
      ENNReal.ofReal (4 * M * A) + ENNReal.ofReal (4 * M * exp (-A)) * ENNReal.ofReal (exp (1 / (4 * M) * ‖s x‖ ^ 2)) := fun x => by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have k := add_one_le_exp (1 / (4 * M) * ‖s x‖ ^ 2 - A)
    have k2 : exp (-A) * exp (1 / (4 * M) * ‖s x‖ ^ 2) = exp (1 / (4 * M) * ‖s x‖ ^ 2 - A) := by rw [← exp_add]; congr 1; ring
    have k3 : ‖s x‖ ^ 2 = 4 * M * (1 / (4 * M) * ‖s x‖ ^ 2) := by field_simp
    calc ‖s x‖ ^ 2 = 4 * M * (1 / (4 * M) * ‖s x‖ ^ 2) := k3
      _ ≤ 4 * M * (A + exp (1 / (4 * M) * ‖s x‖ ^ 2 - A)) := by gcongr; linarith
      _ = _ := by rw [← k2]; ring
  refine (lintegral_mono p).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ (by fun_prop)]
  refine (add_le_add_right (mul_le_mul_right e _) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have k : exp (-A) * exp A = 1 := by rw [← exp_add]; simp
  calc _ = 4 * M * (A + exp (-A) * exp A) := by ring
    _ ≤ 4 * M * (3 / 2 * dd) := by rw [k]; gcongr
    _ = _ := by ring

section path
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → ℝ → E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem meas_int {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {F : Ω → ℝ → V} (cF : ∀ ω, Continuous (F ω)) (mF : ∀ r, Measurable fun ω => F ω r) (h : ℝ) :
    Measurable fun ω => ∫ r in (0 : ℝ)..h, F ω r := by
  have j : Measurable (Function.uncurry fun (r : ℝ) (ω : Ω) => F ω r) := measurable_uncurry_of_continuous_of_measurable cF mF
  have i : ∀ S : Set ℝ, Measurable fun ω => ∫ r in S, F ω r := fun S =>
    (StronglyMeasurable.integral_prod_left' (μ := volume.restrict S) (f := Function.uncurry fun (r : ℝ) (ω : Ω) => F ω r) j.stronglyMeasurable).measurable
  exact (i _).sub (i _)

theorem inc_cont (H : BM W P) (a : ℝ) (ω : Ω) : Continuous fun r => W ω (a + r) - W ω a :=
  ((H.cont ω).comp (continuous_const.add continuous_id)).sub continuous_const

theorem inc_meas (H : BM W P) (a r : ℝ) : Measurable fun ω => W ω (a + r) - W ω a := (H.meas _).sub (H.meas _)

theorem ic_meas (H : BM W P) (h a : ℝ) : Measurable fun ω => ic (W ω) h a := meas_int (inc_cont H a) (inc_meas H a) h

theorem ib_meas (H : BM W P) (h a : ℝ) : Measurable fun ω => ib (W ω) h a :=
  meas_int (fun ω => (inc_cont H a ω).norm) (fun r => (inc_meas H a r).norm) h

theorem Sn_meas (H : BM W P) (h : ℝ) (k : ℕ) : Measurable fun ω => Sn (W ω) h k := Finset.measurable_sum _ fun j _ => ic_meas H h _

theorem Ln_meas (H : BM W P) (h : ℝ) (k : ℕ) : Measurable fun ω => Ln (W ω) h k :=
  Finset.measurable_sum _ fun j _ => inc_meas H (j * h) h

theorem Sn_mean [SFinite P] (H : BM W P) (h0 : 0 < h) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (‖Sn (W ω) h k‖ ^ 2) ∂P ≤ ENNReal.ofReal (h ^ 2 * (h * (k * dd))) := by
  have cF : ∀ ω, Continuous fun r => ∑ j ∈ Finset.range k, (W ω (j * h + r) - W ω (j * h)) := fun ω =>
    continuous_finsetSum _ fun j _ => inc_cont H (j * h) ω
  have mF : ∀ r, Measurable fun ω => ∑ j ∈ Finset.range k, (W ω (j * h + r) - W ω (j * h)) := fun r =>
    Finset.measurable_sum _ fun j _ => inc_meas H (j * h) r
  have b := int_sq (P := P) cF mF (C := h * (k * dd)) h0 fun r r0 rh => by
    rw [H.sum_inc r0 rh]; exact ENNReal.ofReal_le_ofReal (by gcongr)
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_).trans b
  have e : Sn (W ω) h k = ∫ r in (0 : ℝ)..h, ∑ j ∈ Finset.range k, (W ω (j * h + r) - W ω (j * h)) := by
    exact (intervalIntegral.integral_finsetSum fun (j : ℕ) _ => (inc_cont H (j * h) ω).intervalIntegrable 0 h).symm
  rw [e]
  exact pow_le_pow_left₀ (norm_nonneg _) (intervalIntegral.norm_integral_le_integral_norm h0.le) 2

theorem ib_mean [SFinite P] (H : BM W P) (h0 : 0 < h) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (ib (W ω) h (k * h) ^ 2) ∂P ≤ ENNReal.ofReal (h ^ 2 * (h * dd)) :=
  int_sq (P := P) (inc_cont H (k * h)) (inc_meas H (k * h)) h0 fun r r0 rh => by
    rw [H.one_inc r0 rh]; exact ENNReal.ofReal_le_ofReal (by gcongr)

theorem nz_mean (H : BM W P) (h0 : 0 < h) (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (‖nz h (W ω) k‖ ^ 2) ∂P = ENNReal.ofReal dd := by
  have e : ∀ ω, ENNReal.ofReal (‖nz h (W ω) k‖ ^ 2) = ENNReal.ofReal h⁻¹ * ENNReal.ofReal (‖W ω (k * h + h) - W ω (k * h)‖ ^ 2) := fun ω => by
    rw [nz, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, sq_sqrt h0.le, ENNReal.ofReal_mul (by positivity)]
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, H.one_inc h0.le le_rfl, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

/-- The part of `Jn` that contains only the path. -/
noncomputable def Aw (w : ℝ → E) (h : ℝ) (k : ℕ) : ℝ :=
  2 * ‖Sn w h k‖ ^ 2 + 2 * h ^ 2 * ‖Ln w h k‖ ^ 2 + ib w h (k * h) ^ 2 + 3 * h ^ 2 * ‖nz h w k‖ ^ 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Aw_nonneg (w : ℝ → E) (h : ℝ) (k : ℕ) : 0 ≤ Aw w h k := by unfold Aw; positivity

/-- **The mean of the terms that contain only the path.** -/
theorem path_mean [SFinite P] (H : BM W P) (h0 : 0 < h) (h1 : h ≤ 1) {T₀ : ℝ} {k : ℕ} (hk : k * h ≤ T₀) :
    ∫⁻ ω, ENNReal.ofReal (Aw (W ω) h k) ∂P ≤ ENNReal.ofReal (h ^ 2 * dd * (4 * T₀ + 4)) := by
  have m1 : Measurable fun ω => ENNReal.ofReal 2 * ENNReal.ofReal (‖Sn (W ω) h k‖ ^ 2) :=
    ((Sn_meas H h k).norm.pow_const 2).ennreal_ofReal.const_mul _
  have m2 : Measurable fun ω => ENNReal.ofReal 2 * ENNReal.ofReal (‖Sn (W ω) h k‖ ^ 2) + ENNReal.ofReal (2 * h ^ 2) *
      ENNReal.ofReal (‖Ln (W ω) h k‖ ^ 2) := m1.add (((Ln_meas H h k).norm.pow_const 2).ennreal_ofReal.const_mul _)
  have m3 : Measurable fun ω => ENNReal.ofReal 2 * ENNReal.ofReal (‖Sn (W ω) h k‖ ^ 2) + ENNReal.ofReal (2 * h ^ 2) *
      ENNReal.ofReal (‖Ln (W ω) h k‖ ^ 2) + ENNReal.ofReal (ib (W ω) h (k * h) ^ 2) := m2.add ((ib_meas H h (k * h)).pow_const 2).ennreal_ofReal
  have e : ∀ ω, ENNReal.ofReal (Aw (W ω) h k) = ENNReal.ofReal 2 * ENNReal.ofReal (‖Sn (W ω) h k‖ ^ 2) +
      ENNReal.ofReal (2 * h ^ 2) * ENNReal.ofReal (‖Ln (W ω) h k‖ ^ 2) + ENNReal.ofReal (ib (W ω) h (k * h) ^ 2) +
        ENNReal.ofReal (3 * h ^ 2) * ENNReal.ofReal (‖nz h (W ω) k‖ ^ 2) := fun ω => by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]; rfl
  simp only [e]
  rw [lintegral_add_left m3, lintegral_add_left m2, lintegral_add_left m1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    nz_mean H h0 k]
  have sL : ∫⁻ ω, ENNReal.ofReal (‖Ln (W ω) h k‖ ^ 2) ∂P = ENNReal.ofReal (h * (k * dd)) := H.sum_inc h0.le le_rfl k
  rw [sL]
  refine (add_le_add_left (add_le_add (add_le_add_left (mul_le_mul_right (Sn_mean H h0 k) _) _) (ib_mean H h0 k)) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have D0 : (0 : ℝ) ≤ dd := Nat.cast_nonneg _
  have c0 : 0 ≤ h ^ 2 * dd := by positivity
  calc _ = h ^ 2 * dd * (4 * (k * h) + h + 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) c0

/-- **The law of the chain.** The start has a density of at most `κ` with respect to `π ⊗ N(0, I)`, which every step preserves. So the mean of
a function `g ≥ 0` of the state is at most `κ` times its mean under `π ⊗ N(0, I)`. -/
theorem state_mean (T : Tar U s M) (g0 : 0 ≤ γ) (H : BM W P) (h0 : 0 < h) {A : Type*} [MeasurableSpace A] {Q : Measure A} {w₀ : A → E × E}
    (mw : Measurable w₀) {κ : ℝ≥0∞} (hw : Q.map w₀ ≤ κ • (law U).prod (stdGaussian E)) (k : ℕ) {g : E × E → ℝ≥0∞} (mg : Measurable g) :
    ∫⁻ a, ∫⁻ ω, g (run (ref s γ h) (w₀ a) (nz h (W ω)) k) ∂P ∂Q ≤ κ * ∫⁻ z, g z ∂(law U).prod (stdGaussian E) := by
  haveI := T.prob
  have mV := (ref_cont T.fld γ h).measurable
  have m2 : Measurable fun q : (E × E) × (ℕ → E) => g (run (ref s γ h) q.1 q.2 k) := mg.comp (run_joint mV k)
  have m3 : ∀ z : E × E, Measurable fun ω : ℕ → E => g (run (ref s γ h) z ω k) := fun z =>
    m2.comp (measurable_const.prodMk measurable_id : Measurable fun ω : ℕ → E => (z, ω))
  have mG : Measurable fun z : E × E => ∫⁻ ω, g (run (ref s γ h) z ω k) ∂draws (stdGaussian E) := m2.lintegral_prod_right'
  have e1 : ∀ a, ∫⁻ ω, g (run (ref s γ h) (w₀ a) (nz h (W ω)) k) ∂P = ∫⁻ ω, g (run (ref s γ h) (w₀ a) ω k) ∂draws (stdGaussian E) :=
    fun a => (H.nz_law h0).lintegral_comp (m3 (w₀ a))
  simp only [e1]
  rw [← lintegral_map (f := fun z => ∫⁻ ω, g (run (ref s γ h) z ω k) ∂draws (stdGaussian E)) mG mw]
  refine (lintegral_mono' hw le_rfl).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul]
  refine mul_le_mul_right (le_of_eq ?_) κ
  rw [← lintegral_prod (fun q : (E × E) × (ℕ → E) => g (run (ref s γ h) q.1 q.2 k)) m2.aemeasurable]
  exact (run_pres mV (ref_pres (pr := law U) T.fld T.grad rfl g0 h0.le) k).lintegral_comp mg

omit [MeasurableSpace Ω] in
/-- The mean of the squared velocity and the squared score under `π ⊗ N(0, I)`. -/
theorem size_mean (T : Tar U s M) (hD : 1 ≤ Module.finrank ℝ E) :
    ∫⁻ z : E × E, ENNReal.ofReal (‖z.2‖ ^ 2 + ‖s z.1‖ ^ 2) ∂(law U).prod (stdGaussian E) ≤ ENNReal.ofReal ((1 + 6 * M) * dd) := by
  haveI := T.prob
  have cs := T.cont
  have M0 := T.M0
  have mg : Measurable fun z : E × E => ENNReal.ofReal (‖z.2‖ ^ 2 + ‖s z.1‖ ^ 2) := by fun_prop
  rw [lintegral_prod _ mg.aemeasurable]
  have n2 : ∫⁻ v : E, ENNReal.ofReal (‖v‖ ^ 2) ∂stdGaussian E = ENNReal.ofReal dd := by
    rw [← ofReal_integral_eq_lintegral_ofReal GelNoise.hi_norm.1 (.of_forall fun z => by positivity), GelNoise.hi_norm.2]
  have mn : Measurable fun v : E => ENNReal.ofReal (‖v‖ ^ 2) := by fun_prop
  have e2 : ∀ x : E, ∫⁻ v : E, ENNReal.ofReal (‖v‖ ^ 2 + ‖s x‖ ^ 2) ∂stdGaussian E = ENNReal.ofReal dd + ENNReal.ofReal (‖s x‖ ^ 2) := fun x => by
    have : ∀ v : E, ENNReal.ofReal (‖v‖ ^ 2 + ‖s x‖ ^ 2) = ENNReal.ofReal (‖v‖ ^ 2) + ENNReal.ofReal (‖s x‖ ^ 2) := fun v =>
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)
    simp only [this]
    rw [lintegral_add_left mn, n2, lintegral_const, measure_univ, mul_one]
  simp only [e2]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  refine (add_le_add_right (sec T hD) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- **The mean of the terms that contain the chain.** -/
theorem chain_mean (T : Tar U s M) (hD : 1 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (H : BM W P) (h0 : 0 < h)
    {A : Type*} [MeasurableSpace A] {Q : Measure A} {w₀ : A → E × E} (mw : Measurable w₀) {κ : ℝ≥0∞}
    (hw : Q.map w₀ ≤ κ • (law U).prod (stdGaussian E)) (k : ℕ) :
    ∫⁻ a, ∫⁻ ω, ENNReal.ofReal (‖(run (ref s γ h) (w₀ a) (nz h (W ω)) k).2‖ ^ 2 + ‖s (run (ref s γ h) (w₀ a) (nz h (W ω)) k).1‖ ^ 2) ∂P ∂Q ≤
      κ * ENNReal.ofReal ((1 + 6 * M) * dd) := by
  have cs := T.cont
  exact (state_mean T g0 H h0 mw hw k (g := fun z : E × E => ENNReal.ofReal (‖z.2‖ ^ 2 + ‖s z.1‖ ^ 2)) (by fun_prop)).trans
    (mul_le_mul_right (size_mean T hD) κ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Jn_le (w : ℝ → E) (z₀ : E × E) (k : ℕ) : Jn s γ h w z₀ k ≤ Aw w h k + 3 * h ^ 2 *
    (‖(run (ref s γ h) z₀ (nz h w) k).2‖ ^ 2 + ‖s (run (ref s γ h) z₀ (nz h w) k).1‖ ^ 2) := by
  rw [Jn, Aw]
  obtain ⟨a, ha⟩ : ∃ a, a = ‖Sn w h k‖ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = h * ‖Ln w h k‖ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = ‖(run (ref s γ h) z₀ (nz h w) k).2‖ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ‖s (run (ref s γ h) z₀ (nz h w) k).1‖ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ‖nz h w k‖ := ⟨_, rfl⟩
  have e : 2 * h ^ 2 * ‖Ln w h k‖ ^ 2 = 2 * b ^ 2 := by rw [hb]; ring
  rw [e, ← ha, ← hb, ← hp, ← hq, ← hr]
  have i1 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have i2 : (p + q + r) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + r ^ 2) := by nlinarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (q - r)]
  have i3 := mul_le_mul_of_nonneg_left i2 (sq_nonneg h)
  rw [mul_pow]; nlinarith

/-- The constant in the mean of `Jn`. -/
noncomputable def cJ (M T₀ : ℝ) : ℝ := 4 * T₀ + 7 + 18 * M

theorem Jn_meas (T : Tar U s M) (H : BM W P) (h0 : 0 < h) {A : Type*} [MeasurableSpace A] {w₀ : A → E × E} (mw : Measurable w₀) (k : ℕ) :
    Measurable fun p : A × Ω => ENNReal.ofReal (Jn s γ h (W p.2) (w₀ p.1) k) := by
  have cs := T.cont
  have mr : Measurable fun p : A × Ω => run (ref s γ h) (w₀ p.1) (nz h (W p.2)) k :=
    (run_joint (ref_cont T.fld γ h).measurable k).comp ((mw.comp measurable_fst).prodMk ((H.nz_law h0).measurable.comp measurable_snd))
  have mS := (Sn_meas H h k).comp (measurable_snd : Measurable (Prod.snd : A × Ω → Ω))
  have mL := (Ln_meas H h k).comp (measurable_snd : Measurable (Prod.snd : A × Ω → Ω))
  have mI := (ib_meas H h (k * h)).comp (measurable_snd : Measurable (Prod.snd : A × Ω → Ω))
  have mN := ((measurable_pi_apply k).comp (H.nz_law h0).measurable).comp (measurable_snd : Measurable (Prod.snd : A × Ω → Ω))
  have ms : Measurable s := cs.measurable
  refine Measurable.ennreal_ofReal ?_
  exact (((mS.norm.add (mL.norm.const_mul h)).pow_const 2).add
    ((((mr.snd.norm.add (ms.comp mr.fst).norm).add mN.norm).const_mul h).pow_const 2)).add (mI.pow_const 2)

/-- **The mean of the error terms** is at most `κ C h² D`. -/
theorem J_mean [IsProbabilityMeasure P] (T : Tar U s M) (hD : 1 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (H : BM W P) (h0 : 0 < h) (h1 : h ≤ 1)
    {T₀ : ℝ} {k : ℕ} (hk : k * h ≤ T₀) {A : Type*} [MeasurableSpace A] {Q : Measure A} {w₀ : A → E × E} (mw : Measurable w₀) {κ : ℝ≥0∞}
    (hw : Q.map w₀ ≤ κ • (law U).prod (stdGaussian E)) :
    ∫⁻ a, ∫⁻ ω, ENNReal.ofReal (Jn s γ h (W ω) (w₀ a) k) ∂P ∂Q ≤ κ * ENNReal.ofReal (h ^ 2 * dd * cJ M T₀) := by
  haveI := T.prob
  have M0 := T.M0
  have T0 : 0 ≤ T₀ := le_trans (by positivity) hk
  have D0 : (0 : ℝ) ≤ dd := Nat.cast_nonneg _
  have mass : Q Set.univ ≤ κ := by
    have := hw Set.univ
    rwa [Measure.map_apply mw .univ, Set.preimage_univ, Measure.smul_apply,
      (measure_univ : ((law U).prod (stdGaussian E)) Set.univ = 1), smul_eq_mul, mul_one] at this
  have mA : Measurable fun ω => ENNReal.ofReal (Aw (W ω) h k) :=
    (((((Sn_meas H h k).norm.pow_const 2).const_mul 2).add (((Ln_meas H h k).norm.pow_const 2).const_mul (2 * h ^ 2))).add
      ((ib_meas H h (k * h)).pow_const 2)).add ((((measurable_pi_apply k).comp (H.nz_law h0).measurable).norm.pow_const 2).const_mul (3 * h ^ 2))
        |>.ennreal_ofReal
  have p : ∀ a, ∫⁻ ω, ENNReal.ofReal (Jn s γ h (W ω) (w₀ a) k) ∂P ≤ ENNReal.ofReal (h ^ 2 * dd * (4 * T₀ + 4)) + ENNReal.ofReal (3 * h ^ 2) *
      ∫⁻ ω, ENNReal.ofReal (‖(run (ref s γ h) (w₀ a) (nz h (W ω)) k).2‖ ^ 2 + ‖s (run (ref s γ h) (w₀ a) (nz h (W ω)) k).1‖ ^ 2) ∂P := fun a => by
    have q : ∀ ω, ENNReal.ofReal (Jn s γ h (W ω) (w₀ a) k) ≤ ENNReal.ofReal (Aw (W ω) h k) + ENNReal.ofReal (3 * h ^ 2) *
        ENNReal.ofReal (‖(run (ref s γ h) (w₀ a) (nz h (W ω)) k).2‖ ^ 2 + ‖s (run (ref s γ h) (w₀ a) (nz h (W ω)) k).1‖ ^ 2) := fun ω => by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (Aw_nonneg _ _ _) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (Jn_le _ _ _)
    refine (lintegral_mono q).trans ?_
    rw [lintegral_add_left mA, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact add_le_add_left (path_mean H h0 h1 hk) _
  refine (lintegral_mono p).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add (mul_le_mul_right mass _) (mul_le_mul_right (chain_mean T hD g0 H h0 mw hw k) _)).trans (le_of_eq ?_)
  rw [mul_comm _ κ, mul_left_comm, ← mul_add, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), cJ]
  congr 2; ring

end path

end RTS.GelMean
