import RTS.Langevin.GeneralTargets.ReferenceMeanError
/-!
# The ray tracer follows the kinetic Langevin equation (paper: `thm:langevin-general`)

The Langevin equation `dX = V dt`, `dV = s(X) dt - γ V dt + √(2γ) dW` is driven by a Brownian motion `W`, and the ray tracer uses the scaled
increments of `W` as its noise vectors.

* `chain_sde`: the reference chain of `GelMain.main` differs from the solution by `h² D` in the mean square, in every dimension `D ≥ 1`.
* `langevin`: so the ray tracer differs from the solution by `C κ (1/D + h²)` per coordinate.
* `exists_langevin`: such a Brownian motion and such a solution exist for every target with a Lipschitz score.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.GelLang
open Sampler GelScore GelRef GelRay GelRun GelMain GelOde GelBm GelPath GelErr GelMean NearFlow
open CostSequential (draws)
open GrowRuns (run)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {s : E → E} {U : E → ℝ} {M γ h : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → E}

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- The constant of `chain_sde`. -/
noncomputable def cS (M γ T₀ : ℝ) : ℝ := 6 * Ga γ * cJ M T₀ * (1 + exp (2 * (dk M γ * T₀)) * (dk M γ * T₀) ^ 2)

theorem cS_nonneg {M γ T₀ : ℝ} (M0 : 0 ≤ M) (T0 : 0 ≤ T₀) : 0 ≤ cS M γ T₀ := by unfold cS Ga cJ; positivity

/-- **The reference chain and the Langevin equation.** The chain uses the scaled increments of the Brownian motion and has the same start as the
solution. The start has a density of at most `κ` with respect to `π ⊗ N(0, I)`. The mean of the squared distance at every time `n h ≤ T` is at
most `κ C h² D`, where `C` depends only on `M`, `γ` and `T`. -/
theorem chain_sde (T : Tar U s M) (hD : 1 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (H : BM W P) (h0 : 0 < h) (h1 : h ≤ 1) {T₀ : ℝ} {n : ℕ}
    (hn : n * h ≤ T₀) {A : Type*} [MeasurableSpace A] {Q : Measure A} {w₀ : A → E × E} (mw : Measurable w₀) {κ : ℝ≥0∞}
    (hw : Q.map w₀ ≤ κ • (law U).prod (stdGaussian E)) {y : A → Ω → ℝ → E × E}
    (hy : ∀ a ω, Sol s γ √(2 * γ) (W ω) (fun t => (y a ω t).1) (fun t => (y a ω t).2) ∧ y a ω 0 = w₀ a) :
    ∫⁻ a, ∫⁻ ω, ENNReal.ofReal (‖y a ω (n * h) - run (ref s γ h) (w₀ a) (nz h (W ω)) n‖ ^ 2) ∂P ∂Q ≤
      κ * ENNReal.ofReal (cS M γ T₀ * (h ^ 2 * dd)) := by
  have M0 := T.M0
  have T0 : 0 ≤ T₀ := le_trans (by positivity) hn
  have D0 : (0 : ℝ) ≤ dd := Nat.cast_nonneg _
  have d0 := dk_nonneg M0.le g0
  have G0 : 0 ≤ Ga γ := by unfold Ga; positivity
  have cj0 : 0 ≤ cJ M T₀ := by unfold cJ; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = exp (2 * (dk M γ * (n * h))) * dk M γ ^ 2 * (n * h ^ 2) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨J, hJ⟩ : ∃ J : ℕ → A → Ω → ℝ≥0∞, J = fun k a ω => ENNReal.ofReal (Jn s γ h (W ω) (w₀ a) k) := ⟨_, rfl⟩
  have mJ : ∀ k, Measurable fun p : A × Ω => J k p.1 p.2 := fun k => by rw [hJ]; exact Jn_meas T H h0 mw k
  have mJ1 : ∀ k a, Measurable (J k a) := fun k a => (mJ k).comp measurable_prodMk_left
  have mJ2 : ∀ k, Measurable fun a => ∫⁻ ω, J k a ω ∂P := fun k => (mJ k).lintegral_prod_right'
  obtain ⟨B, hB⟩ : ∃ B, B = ENNReal.ofReal (h ^ 2 * dd * cJ M T₀) := ⟨_, rfl⟩
  have mean : ∀ k ≤ n, ∫⁻ a, ∫⁻ ω, J k a ω ∂P ∂Q ≤ κ * B := fun k hk => by
    have hk' : (k : ℝ) * h ≤ T₀ := (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) h0.le).trans hn
    rw [hJ, hB]; exact J_mean T hD g0 H h0 h1 hk' mw hw
  have pt : ∀ a ω, ENNReal.ofReal (‖y a ω (n * h) - run (ref s γ h) (w₀ a) (nz h (W ω)) n‖ ^ 2) ≤
      ENNReal.ofReal (6 * Ga γ) * (J n a ω + ENNReal.ofReal c * ∑ k ∈ Finset.range n, J k a ω) := fun a ω => by
    have e := path_err T.fld g0 h0 h1 (hy a ω).1 (H.cont ω) n
    have e0 : ((y a ω 0).1, (y a ω 0).2) = w₀ a := (hy a ω).2
    simp only [e0] at e
    rw [← hc] at e
    refine (ENNReal.ofReal_le_ofReal e).trans (le_of_eq ?_)
    rw [hJ, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Jn_nonneg _ _ _) (mul_nonneg c0 (Finset.sum_nonneg fun k _ => Jn_nonneg _ _ _)),
      ENNReal.ofReal_mul c0, ENNReal.ofReal_sum_of_nonneg fun k _ => Jn_nonneg _ _ _]
  refine (lintegral_mono fun a => lintegral_mono (pt a)).trans ?_
  have i1 : ∀ a, ∫⁻ ω, ENNReal.ofReal (6 * Ga γ) * (J n a ω + ENNReal.ofReal c * ∑ k ∈ Finset.range n, J k a ω) ∂P =
      ENNReal.ofReal (6 * Ga γ) * (∫⁻ ω, J n a ω ∂P + ENNReal.ofReal c * ∑ k ∈ Finset.range n, ∫⁻ ω, J k a ω ∂P) := fun a => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (mJ1 n a), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ fun k _ => mJ1 k a]
  simp only [i1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (mJ2 n), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ fun k _ => mJ2 k]
  have su : ∑ k ∈ Finset.range n, ∫⁻ a, ∫⁻ ω, J k a ω ∂P ∂Q ≤ ENNReal.ofReal n * (κ * B) := by
    refine (Finset.sum_le_sum fun k hk => mean k (Finset.mem_range.mp hk).le).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_natCast]
  refine (mul_le_mul_right (add_le_add (mean n le_rfl) (mul_le_mul_right su _)) _).trans ?_
  have nc : c * n ≤ exp (2 * (dk M γ * T₀)) * (dk M γ * T₀) ^ 2 := by
    calc c * n = exp (2 * (dk M γ * (n * h))) * (dk M γ * (n * h)) ^ 2 := by rw [hc]; ring
      _ ≤ _ := by gcongr
  have e : ENNReal.ofReal (6 * Ga γ) * (κ * B + ENNReal.ofReal c * (ENNReal.ofReal n * (κ * B))) =
      κ * ENNReal.ofReal (6 * Ga γ * ((1 + c * n) * (h ^ 2 * dd * cJ M T₀))) := by
    rw [hB, ENNReal.ofReal_mul (p := 6 * Ga γ) (by positivity), ENNReal.ofReal_mul (p := 1 + c * n) (by positivity),
      ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_mul c0]
    ring
  rw [e]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) κ
  calc 6 * Ga γ * ((1 + c * n) * (h ^ 2 * dd * cJ M T₀)) ≤
        6 * Ga γ * ((1 + exp (2 * (dk M γ * T₀)) * (dk M γ * T₀) ^ 2) * (h ^ 2 * dd * cJ M T₀)) := by gcongr
    _ = _ := by rw [cS]; ring

/-- The constant of `langevin`. -/
noncomputable def cL (M γ T₀ : ℝ) : ℝ := 2 * cst M γ T₀ + 4 * cS M γ T₀

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gap_tri (D0 : 0 < dd) (z : Phase E) (r y : E × E) : gap z y ≤ 2 * gap z r + 4 / dd * ‖y - r‖ ^ 2 := by
  have t : ∀ a b c : E, ‖a - b‖ ^ 2 ≤ 2 * ‖a - c‖ ^ 2 + 2 * ‖b - c‖ ^ 2 := fun a b c => by
    have h1 : ‖a - b‖ ≤ ‖a - c‖ + ‖b - c‖ := by
      have := norm_sub_le (a - c) (b - c); rwa [sub_sub_sub_cancel_right] at this
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖a - c‖ - ‖b - c‖)]
  have a1 := t z.1 y.1 r.1
  have a2 := t (√dd • (z.2 : E)) y.2 r.2
  have n1 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le (y - r)) 2
  have n2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (y - r)) 2
  simp only [Prod.fst_sub, Prod.snd_sub] at n1 n2
  rw [gap, gap]
  have e : 2 * ((‖z.1 - r.1‖ ^ 2 + ‖√dd • (z.2 : E) - r.2‖ ^ 2) / dd) + 4 / dd * ‖y - r‖ ^ 2 =
      (2 * ‖z.1 - r.1‖ ^ 2 + 2 * ‖√dd • (z.2 : E) - r.2‖ ^ 2 + 4 * ‖y - r‖ ^ 2) / dd := by ring
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) D0.le

omit [IsProbabilityMeasure P] in
/-- Integration of a triangle inequality when one of the terms depends on `ω` only through a measure preserving map. -/
theorem two_int {A X : Type*} [MeasurableSpace A] [MeasurableSpace X] {ρ : Measure A} {δ : Measure X} [SFinite δ] {N : Ω → X}
    (hN : MeasurePreserving N P δ) {G : A → X → ℝ≥0∞} (mG : Measurable fun p : A × X => G p.1 p.2) {F K : A → Ω → ℝ≥0∞} {c₁ c₂ : ℝ≥0∞}
    (i1 : c₁ ≠ ∞) (i2 : c₂ ≠ ∞) (h : ∀ a ω, F a ω ≤ c₁ * G a (N ω) + c₂ * K a ω) :
    ∫⁻ a, ∫⁻ ω, F a ω ∂P ∂ρ ≤ c₁ * ∫⁻ a, ∫⁻ x, G a x ∂δ ∂ρ + c₂ * ∫⁻ a, ∫⁻ ω, K a ω ∂P ∂ρ := by
  have m1 : ∀ a, Measurable (G a) := fun a => mG.comp measurable_prodMk_left
  have m2 : Measurable fun a => ∫⁻ x, G a x ∂δ := mG.lintegral_prod_right'
  have m3 : ∀ a, Measurable fun ω => c₁ * G a (N ω) := fun a => ((m1 a).comp hN.measurable).const_mul _
  have m4 : Measurable fun a => c₁ * ∫⁻ x, G a x ∂δ := m2.const_mul _
  have j : ∀ a, ∫⁻ ω, F a ω ∂P ≤ c₁ * ∫⁻ x, G a x ∂δ + c₂ * ∫⁻ ω, K a ω ∂P := fun a => by
    refine (lintegral_mono (h a)).trans (le_of_eq ?_)
    rw [lintegral_add_left (m3 a), lintegral_const_mul' _ _ i1, lintegral_const_mul' _ _ i2,
      hN.lintegral_comp (m1 a)]
  refine (lintegral_mono j).trans (le_of_eq ?_)
  rw [lintegral_add_left m4, lintegral_const_mul' _ _ i1, lintegral_const_mul' _ _ i2]

/-- The start of the reference chain has a density of at most `κ` with respect to `π ⊗ N(0, I)`. -/
theorem start_dens (T : Tar U s M) (hD : 1 ≤ Module.finrank ℝ E) {κ : ℝ≥0∞} {μ : Measure (Phase E)} (hμ : μ ≤ κ • (law U).prod (unif E)) :
    (μ.prod (stdGaussian E)).map GelMain.start ≤ κ • (law U).prod (stdGaussian E) := by
  haveI := T.prob
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have a : μ.prod (stdGaussian E) ≤ κ • ((law U).prod (unif E)).prod (stdGaussian E) := by
    refine (Measure.prod_mono hμ le_rfl).trans (le_of_eq ?_)
    rw [Measure.prod_smul_left]
  refine (Measure.map_mono a start_meas).trans (le_of_eq ?_)
  rw [Measure.map_smul (hf := start_meas.aemeasurable), (start_law (law U)).map_eq]

theorem gap_joint (T : Tar U s M) (γ h : ℝ) (n : ℕ) : Measurable fun p : (Phase E × E) × (ℕ → E) =>
    ENNReal.ofReal (gap (run (ray s h √(2 * γ / h)) p.1.1 p.2 n) (run (ref s γ h) (GelMain.start p.1) p.2 n)) := by
  have a := (run_joint (ray_meas T.cont h √(2 * γ / h)) n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd :
    Measurable fun p : (Phase E × E) × (ℕ → E) => (p.1.1, p.2))
  have b := (run_joint (ref_cont T.fld γ h).measurable n).comp ((start_meas.comp measurable_fst).prodMk measurable_snd :
    Measurable fun p : (Phase E × E) × (ℕ → E) => (GelMain.start p.1, p.2))
  exact (gap_meas.comp (a.prodMk b)).ennreal_ofReal

theorem cst_nonneg {M γ T₀ : ℝ} (M0 : 0 ≤ M) (T0 : 0 ≤ T₀) : 0 ≤ cst M γ T₀ := by
  have : 0 ≤ GelStep.c1 (lam M γ) := by unfold GelStep.c1; positivity
  unfold cst cq; positivity

/-- The sum of the two bounds. -/
theorem lang_num {D C₁ C₂ : ℝ} (D0 : 0 < D) (c1 : 0 ≤ C₁) (c2 : 0 ≤ C₂) (κ : ℝ≥0∞) (h : ℝ) :
    ENNReal.ofReal 2 * (κ * ENNReal.ofReal (C₁ * (1 / D + h ^ 2))) + ENNReal.ofReal (4 / D) * (κ * ENNReal.ofReal (C₂ * (h ^ 2 * D))) ≤
      κ * ENNReal.ofReal ((2 * C₁ + 4 * C₂) * (1 / D + h ^ 2)) := by
  rw [mul_left_comm, mul_left_comm (ENNReal.ofReal (4 / D)), ← mul_add, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) κ
  have e : 4 / D * (C₂ * (h ^ 2 * D)) = 4 * C₂ * h ^ 2 := by field_simp
  have p : 0 ≤ 4 * C₂ * (1 / D) := by positivity
  rw [e]; linarith

/-- **The ray tracer follows the kinetic Langevin equation on every target with a Lipschitz score.** The target `π ∝ e^{-U}` has the score
`s = -∇U` with the Lipschitz constant `M`. The solution `y = (X, V)` of `dX = V dt`, `dV = s(X) dt - γ V dt + √(2γ) dW` starts at `(x₀, |ζ₀| u₀)`.
The ray tracer starts at `(x₀, u₀)`, makes DKD steps of arc `h √D` with the noisy score `s + σ ζ`, `σ² h = 2γ`, and takes the scaled
increments of `W` as its noise vectors. If the law of `(x₀, u₀)` has a density of at most `κ` with respect to `π ⊗ Unif`, then the mean of
`(|x_n - X_{nh}|² + |√D u_n - V_{nh}|²) / D` is at most `κ C (1/D + h²)` for all `n h ≤ T`, and `C` depends only on `M`, `γ` and `T`. -/
theorem langevin (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (H : BM W P) (h0 : 0 < h) (h1 : h ≤ 1) {T₀ : ℝ} {n : ℕ}
    (hn : n * h ≤ T₀) {κ : ℝ≥0∞} {μ : Measure (Phase E)} [SFinite μ] (hμ : μ ≤ κ • (law U).prod (unif E)) {y : Phase E × E → Ω → ℝ → E × E}
    (hy : ∀ q ω, Sol s γ √(2 * γ) (W ω) (fun t => (y q ω t).1) (fun t => (y q ω t).2) ∧ y q ω 0 = GelMain.start q) :
    ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (gap (run (ray s h √(2 * γ / h)) q.1 (nz h (W ω)) n) (y q ω (n * h))) ∂P ∂μ.prod (stdGaussian E) ≤
      κ * ENNReal.ofReal (cL M γ T₀ * (1 / dd + h ^ 2)) := by
  have M0 := T.M0
  have T0 : 0 ≤ T₀ := le_trans (by positivity) hn
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨F, hF⟩ : ∃ F : Phase E × E → Ω → ℝ≥0∞, F = fun q ω =>
    ENNReal.ofReal (gap (run (ray s h √(2 * γ / h)) q.1 (nz h (W ω)) n) (y q ω (n * h))) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Phase E × E → (ℕ → E) → ℝ≥0∞, G = fun q ω =>
    ENNReal.ofReal (gap (run (ray s h √(2 * γ / h)) q.1 ω n) (run (ref s γ h) (GelMain.start q) ω n)) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Phase E × E → Ω → ℝ≥0∞, K = fun q ω =>
    ENNReal.ofReal (‖y q ω (n * h) - run (ref s γ h) (GelMain.start q) (nz h (W ω)) n‖ ^ 2) := ⟨_, rfl⟩
  have a1 : ∫⁻ q, ∫⁻ ω, G q ω ∂draws (stdGaussian E) ∂μ.prod (stdGaussian E) ≤ κ * ENNReal.ofReal (cst M γ T₀ * (1 / dd + h ^ 2)) := by
    rw [hG]; exact main T hD g0 h0 h1 hn hμ
  have a2 : ∫⁻ q, ∫⁻ ω, K q ω ∂P ∂μ.prod (stdGaussian E) ≤ κ * ENNReal.ofReal (cS M γ T₀ * (h ^ 2 * dd)) := by
    rw [hK]; exact chain_sde T (by omega) g0 H h0 h1 hn start_meas (start_dens T (by omega) hμ) hy
  have mG : Measurable fun p : (Phase E × E) × (ℕ → E) => G p.1 p.2 := by rw [hG]; exact gap_joint T γ h n
  have pt : ∀ q ω, F q ω ≤ ENNReal.ofReal 2 * G q (nz h (W ω)) + ENNReal.ofReal (4 / dd) * K q ω := fun q ω => by
    rw [hF, hG, hK]
    simp only
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (gap_nonneg _ _)) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (gap_tri D0 _ _ _)
  have r := two_int (ρ := μ.prod (stdGaussian E)) (H.nz_law h0) mG ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top pt
  have f := r.trans ((add_le_add (mul_le_mul_right a1 _) (mul_le_mul_right a2 _)).trans
    (lang_num D0 (cst_nonneg (γ := γ) M0.le T0) (cS_nonneg (γ := γ) M0.le T0) κ h))
  rw [hF] at f
  exact f

omit [MeasurableSpace Ω] in
/-- **The objects of `langevin` exist.** For every target with a Lipschitz score there are a Brownian motion on some probability space and a
solution of the Langevin equation for all times from every start. The solution is a measurable function of the start and of the path. -/
theorem exists_langevin (T : Tar U s M) (γ : ℝ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : Ω → ℝ → E)
    (y : Phase E × E → Ω → ℝ → E × E), IsProbabilityMeasure P ∧ BM W P ∧
      (∀ q ω, Sol s γ √(2 * γ) (W ω) (fun t => (y q ω t).1) (fun t => (y q ω t).2) ∧ y q ω 0 = GelMain.start q) ∧
        ∀ t, Measurable fun p : (Phase E × E) × Ω => y p.1 p.2 t := by
  obtain ⟨Ω, i, P, W, hP, H⟩ := exists_bm (E := E)
  obtain ⟨y, h1, h2⟩ := exists_sol (γ := γ) (c := √(2 * γ)) T.M0.le T.lip (A := (Phase E × E) × Ω) (z := fun p => GelMain.start p.1)
    (w := fun p => W p.2) (start_meas.comp measurable_fst) (fun p => H.cont p.2) (fun p => H.zero p.2) fun t => (H.meas t).comp measurable_snd
  exact ⟨Ω, i, P, W, fun q ω => y (q, ω), hP, H, fun q ω => h1 (q, ω), h2⟩

end RTS.GelLang
