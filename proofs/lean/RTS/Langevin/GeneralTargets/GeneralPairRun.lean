import RTS.Langevin.GeneralTargets.RayTracerFollowsReference
/-!
# Many steps, for a general pair of chains (paper: `thm:langevin-general`)

`GelMain.main` in a general form. `F` is one step of a chain on `E × S^{D-1}` and `G` one step of a chain on `E × E`, and both use the same random
input with the law `η`. The chain `F` moves by at most `h √D` in one step (`spd`), the chain `G` keeps the law `π ⊗ N(0, I)` (`pres`), and one step of
both satisfies the inequality `stp`, which has the form of `GelRay.step_gap` with a general constant `b`. Then the mean squared distance is at most
`csb b M T κ (1/D + h²)` for all steps with `n h ≤ T`. `GelPrRay` applies it to the ray tracer with partial refreshes.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.GelPrRun
open Sampler GelScore GelNoise GelRay GelRef GelStep GelOne NearFlow GrowRuns
open GelRun (run_joint run_pres gron growth gap_meas cost_meas two_ofReal cost_mean)
open GelMain (cq start start_meas start_law start_gap)
open CostSequential (draws past next)
open ConstFrictionMoments (HI)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : E → E} {U : E → ℝ} {M h b : ℝ} {Ξ : Type*} {F : Phase E → Ξ → Phase E} {G : E × E → Ξ → E × E}

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- The chain moves by at most `h √D` in one step. -/
theorem path_run (spd : ∀ z ζ, ‖(F z ζ).1 - z.1‖ ≤ h * √dd) (z : Phase E) (ω : ℕ → Ξ) (n : ℕ) : ‖(run F z ω n).1 - z.1‖ ≤ n * (h * √dd) := by
  induction n with
  | zero => change ‖z.1 - z.1‖ ≤ _; simp
  | succ n ih =>
    have e : (run F z ω (n + 1)).1 - z.1 = ((F (run F z ω n) (ω n)).1 - (run F z ω n).1) + ((run F z ω n).1 - z.1) := by
      change (F (run F z ω n) (ω n)).1 - z.1 = _; abel
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (spd _ _) ih).trans (le_of_eq ?_))
    push_cast; ring

/-- The score along the chain. -/
theorem score_run (H : Fld s M) (D0 : 0 < dd) (spd : ∀ z ζ, ‖(F z ζ).1 - z.1‖ ≤ h * √dd) (h0 : 0 ≤ h) (h1 : h ≤ 1) {T : ℝ} {n : ℕ}
    (hn : n * h ≤ T) (z : Phase E) (ω : ℕ → Ξ) :
    (‖s (mid h (run F z ω n))‖ ^ 2 / dd) ^ 4 ≤ 128 * ((‖s z.1‖ ^ 2 / dd) ^ 4 + (M * (T + 1)) ^ 8) := by
  have M0 := H.M0
  have q0 : 0 < √dd := sqrt_pos.mpr D0
  have q2 : √dd ^ 2 = dd := sq_sqrt D0.le
  have T0 : 0 ≤ T := le_trans (by positivity) hn
  obtain ⟨y, hy⟩ : ∃ y, y = run F z ω n := ⟨_, rfl⟩
  have p := path_run spd z ω n
  rw [← hy] at p ⊢
  have p2 : ‖mid h y - z.1‖ ≤ (T + 1) * √dd := by
    have e : mid h y - z.1 = (y.1 - z.1) + (h * √dd / 2) • (y.2 : E) := by rw [mid]; abel
    have n1 : ‖(h * √dd / 2) • (y.2 : E)‖ = h * √dd / 2 := by
      rw [norm_smul, norm_dir, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_one]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [n1]
    nlinarith
  have a0 : 0 ≤ ‖s z.1‖ / √dd := by positivity
  have k : ‖s (mid h y)‖ / √dd ≤ ‖s z.1‖ / √dd + M * (T + 1) := by
    rw [div_le_iff₀ q0]
    have := norm_le_norm_add_norm_sub' (s (mid h y)) (s z.1)
    have := (H.lip (mid h y) z.1).trans (mul_le_mul_of_nonneg_left p2 M0)
    have e : (‖s z.1‖ / √dd + M * (T + 1)) * √dd = ‖s z.1‖ + M * ((T + 1) * √dd) := by field_simp
    linarith
  have f : ∀ x : E, (‖x‖ ^ 2 / dd) ^ 4 = (‖x‖ / √dd) ^ 8 := fun x => by
    have : ‖x‖ ^ 2 / dd = (‖x‖ / √dd) ^ 2 := by rw [div_pow, q2]
    rw [this, ← pow_mul]
  rw [f, f]
  refine (pow_le_pow_left₀ (by positivity) k 8).trans ((add_pow_le a0 (by positivity) 8).trans (le_of_eq ?_))
  norm_num

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ] {η : Measure Ξ} [IsProbabilityMeasure η]

/-- One step of the recursion, for fixed starts. -/
theorem rec_gap (H : Fld s M) (hD : 2 ≤ Module.finrank ℝ E) (mF : Measurable fun q : Phase E × Ξ => F q.1 q.2) (mG : Measurable fun q : (E × E) × Ξ => G q.1 q.2)
    (spd : ∀ z ζ, ‖(F z ζ).1 - z.1‖ ≤ h * √dd) (stp : ∀ z w, ∫⁻ ζ, ENNReal.ofReal (gap (F z ζ) (G w ζ)) ∂η ≤
      ENNReal.ofReal ((1 + b * h) * gap z w + b * h * (refCost s M h w + (1 / dd + h ^ 2) * (‖s (mid h z)‖ ^ 2 / dd) ^ 4))) (b0 : 0 ≤ b)
    (h0 : 0 < h) (h1 : h ≤ 1) {T : ℝ} {n : ℕ} (hn : n * h ≤ T)
    (z : Phase E) (w : E × E) :
    ∫⁻ ω, ENNReal.ofReal (gap (run F z ω (n + 1)) (run G w ω (n + 1))) ∂draws η ≤
      (1 + ENNReal.ofReal (b * h)) *
          ∫⁻ ω, ENNReal.ofReal (gap (run F z ω n) (run G w ω n)) ∂draws η +
        ENNReal.ofReal (b * h) * (∫⁻ ω, ENNReal.ofReal (refCost s M h (run G w ω n)) ∂draws η +
          ENNReal.ofReal ((1 / dd + h ^ 2) * (128 * ((‖s z.1‖ ^ 2 / dd) ^ 4 + (M * (T + 1)) ^ 8)))) := by
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have cs := H.C1.continuous
  have M0 := H.M0
  have mR := mF
  have mV := mG
  obtain ⟨c, hc⟩ : ∃ c, c = b * h := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have one : ENNReal.ofReal (1 + c) = 1 + ENNReal.ofReal c := by rw [ENNReal.ofReal_add zero_le_one c0, ENNReal.ofReal_one]
  have mf : Measurable fun q : (Phase E × (E × E)) × Ξ => ENNReal.ofReal (gap (F q.1.1 q.2) (G q.1.2 q.2)) := by
    have a := mR.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd : Measurable fun q : (Phase E × (E × E)) × Ξ => (q.1.1, q.2))
    have b := mV.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd : Measurable fun q : (Phase E × (E × E)) × Ξ => (q.1.2, q.2))
    exact (gap_meas.comp (a.prodMk b)).ennreal_ofReal
  have N := next (ν := η) ((run_meas mR z n).prodMk (run_meas mV w n)) mf
  refine (le_of_eq N).trans ?_
  have p : ∀ ω, ∫⁻ ζ, ENNReal.ofReal (gap (F (run F z ω n) ζ) (G (run G w ω n) ζ))
      ∂η ≤ (1 + ENNReal.ofReal c) * ENNReal.ofReal (gap (run F z ω n) (run G w ω n)) +
        ENNReal.ofReal c * (ENNReal.ofReal (refCost s M h (run G w ω n)) +
          ENNReal.ofReal ((1 / dd + h ^ 2) * (128 * ((‖s z.1‖ ^ 2 / dd) ^ 4 + (M * (T + 1)) ^ 8)))) := fun ω => by
    have a := stp (run F z ω n) (run G w ω n)
    have b := score_run H D0 spd h0.le h1 hn z ω
    have g := gap_nonneg (run F z ω n) (run G w ω n)
    have k := cost_nonneg (s := s) (M := M) (h := h) (run G w ω n)
    rw [← hc] at a
    refine a.trans ?_
    rw [← one, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add k (by positivity), ← ENNReal.ofReal_mul c0,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
  refine (lintegral_mono p).trans (le_of_eq ?_)
  have j : Measurable fun ω : ℕ → Ξ => ((z, ω), (w, ω)) := by fun_prop
  have mg : Measurable fun ω : ℕ → Ξ => ENNReal.ofReal (gap (run F z ω n) (run G w ω n)) :=
    (gap_meas.comp (((run_joint mR n).comp (measurable_const.prodMk measurable_id)).prodMk
      ((run_joint mV n).comp (measurable_const.prodMk measurable_id)))).ennreal_ofReal
  have mk : Measurable fun ω : ℕ → Ξ => ENNReal.ofReal (refCost s M h (run G w ω n)) :=
    ((cost_meas cs).comp ((run_joint mV n).comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
  rw [← hc, lintegral_add_left (mg.const_mul _), lintegral_const_mul _ mg, lintegral_const_mul _ (mk.add_const _), lintegral_add_left mk,
    lintegral_const, measure_univ, mul_one]

/-- **Both chains for general starts.** The starts `z₀` and `w₀` are functions on a common space. The position of `z₀` has a density of at
most `κ` with respect to `π`, and `w₀` has a density of at most `κ` with respect to `π ⊗ N(0, I)`. -/
theorem both (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (mF : Measurable fun q : Phase E × Ξ => F q.1 q.2) (mG : Measurable fun q : (E × E) × Ξ => G q.1 q.2)
    (pres : MeasurePreserving (fun q : (E × E) × Ξ => G q.1 q.2) (((law U).prod (stdGaussian E)).prod η) ((law U).prod (stdGaussian E)))
    (spd : ∀ z ζ, ‖(F z ζ).1 - z.1‖ ≤ h * √dd) (stp : ∀ z w, ∫⁻ ζ, ENNReal.ofReal (gap (F z ζ) (G w ζ)) ∂η ≤
      ENNReal.ofReal ((1 + b * h) * gap z w + b * h * (refCost s M h w + (1 / dd + h ^ 2) * (‖s (mid h z)‖ ^ 2 / dd) ^ 4))) (b0 : 0 ≤ b)
    (h0 : 0 < h) (h1 : h ≤ 1) {T₀ : ℝ} {n : ℕ} (hn : n * h ≤ T₀)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {z₀ : Ω → Phase E} {w₀ : Ω → E × E} (mz : Measurable z₀) (mw : Measurable w₀)
    {κ : ℝ≥0∞} (hz : P.map (fun p => (z₀ p).1) ≤ κ • law U) (hw : P.map w₀ ≤ κ • (law U).prod (stdGaussian E)) :
    ∫⁻ p, ∫⁻ ω, ENNReal.ofReal (gap (run F (z₀ p) ω n) (run G (w₀ p) ω n)) ∂draws η ∂P ≤
      ENNReal.ofReal (exp (b * T₀)) * (∫⁻ p, ENNReal.ofReal (gap (z₀ p) (w₀ p)) ∂P +
        ENNReal.ofReal (b * T₀) * (κ * ENNReal.ofReal (cq M T₀ * (1 / dd + h ^ 2)))) := by
  have H := T.fld
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have cs := T.cont
  have M0 := T.M0
  haveI := T.prob
  have T0 : 0 ≤ T₀ := le_trans (by positivity) hn
  have mR := mF
  have mV := mG
  obtain ⟨c, hc⟩ : ∃ c, c = b := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; exact b0
  obtain ⟨e, he⟩ : ∃ e, e = 1 / dd + h ^ 2 := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by rw [he]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = κ * ENNReal.ofReal (cq M T₀ * e) := ⟨_, rfl⟩
  -- the error terms
  have B1 : ∀ k, ∫⁻ p, ∫⁻ ω, ENNReal.ofReal (refCost s M h (run G (w₀ p) ω k)) ∂draws η ∂P ≤
      κ * ENNReal.ofReal ((2 + 24 * M) * e) := fun k => by
    have mc := (cost_meas (M := M) (h := h) cs).ennreal_ofReal
    have m2 := mc.comp (run_joint mV k)
    have mG : Measurable fun w => ∫⁻ ω, ENNReal.ofReal (refCost s M h (run G w ω k)) ∂draws η := m2.lintegral_prod_right'
    rw [← lintegral_map (f := fun w => ∫⁻ ω, ENNReal.ofReal (refCost s M h (run G w ω k)) ∂draws η) mG mw]
    refine (lintegral_mono' hw le_rfl).trans ?_
    rw [lintegral_smul_measure, smul_eq_mul]
    refine mul_le_mul_right ?_ κ
    rw [← lintegral_prod (fun q : (E × E) × (ℕ → Ξ) => ENNReal.ofReal (refCost s M h (run G q.1 q.2 k))) m2.aemeasurable,
      (run_pres mV pres k).lintegral_comp mc, he]
    exact cost_mean T hD
  have B2 : ∫⁻ p, ENNReal.ofReal (e * (128 * ((‖s (z₀ p).1‖ ^ 2 / dd) ^ 4 + (M * (T₀ + 1)) ^ 8))) ∂P ≤
      κ * ENNReal.ofReal (128 * (768 * M ^ 4 + (M * (T₀ + 1)) ^ 8) * e) := by
    have mG : Measurable fun x : E => ENNReal.ofReal (e * (128 * ((‖s x‖ ^ 2 / dd) ^ 4 + (M * (T₀ + 1)) ^ 8))) := by fun_prop
    have mz1 : Measurable fun p => (z₀ p).1 := measurable_fst.comp mz
    rw [← lintegral_map (f := fun x : E => ENNReal.ofReal (e * (128 * ((‖s x‖ ^ 2 / dd) ^ 4 + (M * (T₀ + 1)) ^ 8)))) mG mz1]
    refine (lintegral_mono' hz le_rfl).trans ?_
    rw [lintegral_smul_measure, smul_eq_mul]
    refine mul_le_mul_right ?_ κ
    have m4 := mom T hD 4
    have m4' : ∫⁻ x, ENNReal.ofReal ((‖s x‖ ^ 2 / dd) ^ 4) ∂law U ≤ ENNReal.ofReal (768 * M ^ 4) :=
      m4.trans (le_of_eq (by congr 1; norm_num [Nat.factorial]; ring))
    have ma : Measurable fun x : E => ENNReal.ofReal ((‖s x‖ ^ 2 / dd) ^ 4) := by fun_prop
    have ex : ∀ x : E, ENNReal.ofReal (e * (128 * ((‖s x‖ ^ 2 / dd) ^ 4 + (M * (T₀ + 1)) ^ 8))) =
        ENNReal.ofReal (128 * e) * (ENNReal.ofReal ((‖s x‖ ^ 2 / dd) ^ 4) + ENNReal.ofReal ((M * (T₀ + 1)) ^ 8)) := fun x => by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    simp only [ex]
    rw [lintegral_const_mul _ (ma.add_const _), lintegral_add_left ma, lintegral_const, measure_univ, mul_one]
    refine (mul_le_mul_right (add_le_add_left m4' _) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  -- the recursion
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ≥0∞, a = fun k => ∫⁻ p, ∫⁻ ω, ENNReal.ofReal
    (gap (run F (z₀ p) ω k) (run G (w₀ p) ω k)) ∂draws η ∂P := ⟨_, rfl⟩
  have step : ∀ k < n, a (k + 1) ≤ (1 + ENNReal.ofReal (c * h)) * a k + ENNReal.ofReal (c * h) * K := by
    intro k hk
    have hk' : (k : ℝ) * h ≤ T₀ := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hk.le
      exact (mul_le_mul_of_nonneg_right this h0.le).trans hn
    have m1 : Measurable fun p => ∫⁻ ω, ENNReal.ofReal (gap (run F (z₀ p) ω k) (run G (w₀ p) ω k))
        ∂draws η := by
      have j1 : Measurable fun q : Ω × (ℕ → Ξ) => run F (z₀ q.1) q.2 k :=
        (run_joint mR k).comp ((mz.comp measurable_fst).prodMk measurable_snd)
      have j2 : Measurable fun q : Ω × (ℕ → Ξ) => run G (w₀ q.1) q.2 k :=
        (run_joint mV k).comp ((mw.comp measurable_fst).prodMk measurable_snd)
      exact (gap_meas.comp (j1.prodMk j2)).ennreal_ofReal.lintegral_prod_right'
    have m2 : Measurable fun p => ∫⁻ ω, ENNReal.ofReal (refCost s M h (run G (w₀ p) ω k)) ∂draws η :=
      ((cost_meas cs).ennreal_ofReal.comp ((run_joint mV k).comp ((mw.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
    have m3 : Measurable fun p => ENNReal.ofReal (e * (128 * ((‖s (z₀ p).1‖ ^ 2 / dd) ^ 4 + (M * (T₀ + 1)) ^ 8))) := by
      have : Measurable fun x : E => ENNReal.ofReal (e * (128 * ((‖s x‖ ^ 2 / dd) ^ 4 + (M * (T₀ + 1)) ^ 8))) := by fun_prop
      exact this.comp (measurable_fst.comp mz)
    have r := lintegral_mono (μ := P) fun p => rec_gap H hD mF mG spd stp b0 h0 h1 hk' (z₀ p) (w₀ p)
    rw [← hc, ← he] at r
    have m4 : Measurable fun p => ∫⁻ ω, ENNReal.ofReal (refCost s M h (run G (w₀ p) ω k)) ∂draws η +
        ENNReal.ofReal (e * (128 * ((‖s (z₀ p).1‖ ^ 2 / dd) ^ 4 + (M * (T₀ + 1)) ^ 8))) := m2.add m3
    rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1, lintegral_const_mul _ m4, lintegral_add_left m2] at r
    simp only [ha]
    refine r.trans (add_le_add_right (mul_le_mul_right ((add_le_add (B1 k) B2).trans (le_of_eq ?_)) _) _)
    rw [hK, ← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity), cq]
    congr 2; ring
  have G := gron step n le_rfl
  have q1 : (1 + ENNReal.ofReal (c * h)) ^ n ≤ ENNReal.ofReal (exp (c * T₀)) :=
    (growth (by positivity) n).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by
      calc (n : ℝ) * (c * h) = c * (n * h) := by ring
        _ ≤ _ := by gcongr)))
  have q2 : (n : ℝ≥0∞) * (ENNReal.ofReal (c * h) * K) ≤ ENNReal.ofReal (c * T₀) * K := by
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ K
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (n : ℝ) * (c * h) = c * (n * h) := by ring
      _ ≤ _ := by gcongr
  have a0 : a 0 = ∫⁻ p, ENNReal.ofReal (gap (z₀ p) (w₀ p)) ∂P := by
    simp only [ha, GrowRuns.run, lintegral_const, measure_univ, mul_one]
  rw [← hc, ← he, ← hK, ← a0]
  calc _ = a n := by rw [ha]
    _ ≤ _ := G.trans (mul_le_mul' q1 (add_le_add_right q2 _))

/-- The constant for a chain with the constant `b` in one step. -/
noncomputable def csb (b M T : ℝ) : ℝ := exp (b * T) * (2 + b * T * cq M T)

/-- **The distance of the two chains.** The chain `F` starts at `(x, u)` with a density of at most `κ` with respect to `π ⊗ Unif`, and the chain
`G` starts at `(x, |ζ₀| u)`. -/
theorem main (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (mF : Measurable fun q : Phase E × Ξ => F q.1 q.2) (mG : Measurable fun q : (E × E) × Ξ => G q.1 q.2)
    (pres : MeasurePreserving (fun q : (E × E) × Ξ => G q.1 q.2) (((law U).prod (stdGaussian E)).prod η) ((law U).prod (stdGaussian E)))
    (spd : ∀ z ζ, ‖(F z ζ).1 - z.1‖ ≤ h * √dd) (stp : ∀ z w, ∫⁻ ζ, ENNReal.ofReal (gap (F z ζ) (G w ζ)) ∂η ≤
      ENNReal.ofReal ((1 + b * h) * gap z w + b * h * (refCost s M h w + (1 / dd + h ^ 2) * (‖s (mid h z)‖ ^ 2 / dd) ^ 4))) (b0 : 0 ≤ b)
    (h0 : 0 < h) (h1 : h ≤ 1) {T₀ : ℝ} {n : ℕ} (hn : n * h ≤ T₀)
    {κ : ℝ≥0∞} {μ : Measure (Phase E)} [SFinite μ] (hμ : μ ≤ κ • (law U).prod (unif E)) :
    ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (gap (run F q.1 ω n) (run G (start q) ω n)) ∂draws η
      ∂μ.prod (stdGaussian E) ≤ κ * ENNReal.ofReal (csb b M T₀ * (1 / dd + h ^ 2)) := by
  haveI := T.prob
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have M0 := T.M0
  have T0 : 0 ≤ T₀ := le_trans (by positivity) hn
  obtain ⟨c, hc⟩ : ∃ c, c = b := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; exact b0
  have q0 : 0 ≤ cq M T₀ := by unfold cq; positivity
  have hz : (μ.prod (stdGaussian E)).map (fun p : Phase E × E => p.1.1) ≤ κ • law U := by
    have a : (μ.prod (stdGaussian E)).map (fun p : Phase E × E => p.1.1) = μ.map Prod.fst := by
      have := (measurePreserving_fst (μ := μ) (ν := stdGaussian E)).map_eq
      conv_rhs => rw [← this, map_map measurable_fst measurable_fst]
      rfl
    rw [a]
    refine (map_mono hμ measurable_fst).trans (le_of_eq ?_)
    rw [Measure.map_smul (hf := measurable_fst.aemeasurable), (measurePreserving_fst (μ := law U) (ν := unif E)).map_eq]
  have hw : (μ.prod (stdGaussian E)).map start ≤ κ • (law U).prod (stdGaussian E) := by
    refine (map_mono (Measure.prod_mono hμ le_rfl) start_meas).trans (le_of_eq ?_)
    rw [Measure.prod_smul_left, Measure.map_smul (hf := start_meas.aemeasurable), (start_law (law U)).map_eq]
  have B := both T hD mF mG pres spd stp b0 h0 h1 hn (P := μ.prod (stdGaussian E)) (z₀ := Prod.fst) (w₀ := start) measurable_fst start_meas hz hw
  have A : ∫⁻ p, ENNReal.ofReal (gap p.1 (start p)) ∂μ.prod (stdGaussian E) ≤ κ * ENNReal.ofReal (2 / dd) := by
    rw [lintegral_prod (fun p : Phase E × E => ENNReal.ofReal (gap p.1 (start p)))
      ((gap_meas.comp (measurable_fst.prodMk start_meas)).ennreal_ofReal).aemeasurable]
    refine (lintegral_mono fun z => start_gap hD z).trans ?_
    rw [lintegral_const, mul_comm]
    refine mul_le_mul_left ?_ _
    refine (hμ Set.univ).trans (le_of_eq ?_)
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  refine B.trans ((mul_le_mul_right (add_le_add_left A _) _).trans ?_)
  rw [← hc]
  have e : ENNReal.ofReal (exp (c * T₀)) * (κ * ENNReal.ofReal (2 / dd) + ENNReal.ofReal (c * T₀) * (κ * ENNReal.ofReal (cq M T₀ * (1 / dd + h ^ 2)))) =
      κ * ENNReal.ofReal (exp (c * T₀) * (2 / dd + c * T₀ * (cq M T₀ * (1 / dd + h ^ 2)))) := by
    rw [ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ c * T₀)]; ring
  rw [e]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) κ
  have k : 2 / dd ≤ 2 * (1 / dd + h ^ 2) := by
    have : 2 / dd = 2 * (1 / dd) := by ring
    nlinarith [sq_nonneg h]
  calc _ ≤ exp (c * T₀) * (2 * (1 / dd + h ^ 2) + c * T₀ * (cq M T₀ * (1 / dd + h ^ 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add_left k _) (exp_pos _).le
    _ = _ := by rw [csb]; ring

end RTS.GelPrRun
