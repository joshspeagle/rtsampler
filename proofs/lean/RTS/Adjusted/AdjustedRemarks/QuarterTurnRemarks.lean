import RTS.Concentration.UTurn.UTurnFlowLimits
import RTS.HighDim.EnergyVariance.RadialAutocorrelation

/-!
# The Gaussian shell at the quarter turn, the half turn and the radial period (paper: running text of section 4)

All statements are about the exact ray-tracing flow on `N(0, I_D)` from `ρ₀`, at the arc `√D ϑ`.

* `chord_sign`: outside an event of probability `C/√D`, the chord `x_t - x_0` has a positive product with the velocities at
  both ends when `0 < ϑ < π`, and a negative product with both when `π < ϑ < 2π`. The U-turn rule therefore does not stop at
  the quarter turn.
* `turns`: `x_t ≈ √D u_0`, `√D u_t ≈ -x_0` at the quarter turn and `x_t ≈ -x_0` at the half turn, up to a bounded mean
  square distance.
* `coord_corr`: the correlation of `x_{1,t}` and `x_{1,0}` is `cos ϑ + O(D^{-1/2})`.
* `radius_corr`: the correlation of `|x_t|²` and `|x_0|²` tends to `cos (√2 ϑ)`. It is negative at the quarter turn, and at
  the radial period `ϑ = √2 π` the change of `|x|²` in units of its standard deviation tends to zero (`radial_period`).
-/

open MeasureTheory Measure Real Set ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.TextAdjGauss

open Sampler FlowMap FlowVarW GaussianStart LargeFlow LargeUturn LargeSquare LargeShift MartsLimit Existence LargeCorr

/-- The displacement along the velocity at either end of the path is `sin ϑ` up to `ϑ K(Θ) (1 + D e₀)/√D`. -/
theorem chord {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {N : ℝ} {X V : ℝ → F} (h : Scaled N X V) (hN : 2 ≤ N)
    {ϑ : ℝ} (hϑ : 0 ≤ ϑ) {r : ℝ} (hr : r = 0 ∨ r = ϑ) :
    |⟪X ϑ - X 0, V r⟫ / N - sin ϑ| ≤ ϑ * (LargeUturn.KK ϑ * (1 + N * en N (X 0) (V 0)) / √N) := by
  have mr : r ∈ Icc 0 ϑ := by rcases hr with rfl | rfl; exacts [left_mem_Icc.mpr hϑ, right_mem_Icc.mpr hϑ]
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun s => ⟪X s, V r⟫ / N + sin (r - s) := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : ℝ → ℝ, g' = fun s => ⟪V s, V r⟫ / N - cos (r - s) := ⟨_, rfl⟩
  have hd : ∀ s, HasDerivAt g (g' s) s := fun s => by
    have h1 : HasDerivAt (fun s => ⟪X s, V r⟫) (⟪V s, V r⟫) s := by
      have := (h.dX s).inner ℝ (hasDerivAt_const s (V r))
      rwa [inner_zero_right, zero_add] at this
    have h2 : HasDerivAt (fun s => sin (r - s)) (cos (r - s) * -1) s := ((hasDerivAt_id' s).const_sub r).sin
    rw [hg, hg']
    exact ((h1.div_const N).fun_add h2).congr_deriv (by ring)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 ϑ)
      (C := LargeUturn.KK ϑ * (1 + N * en N (X 0) (V 0)) / √N)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => by
      rw [norm_eq_abs, hg']
      exact two_time h hN hϑ hx mr)
    (convex_Icc 0 ϑ) (left_mem_Icc.mpr hϑ) (right_mem_Icc.mpr hϑ)
  rw [norm_eq_abs, norm_eq_abs, sub_zero, abs_of_nonneg hϑ, hg] at this
  have e : ⟪X ϑ - X 0, V r⟫ / N - sin ϑ = (⟪X ϑ, V r⟫ / N + sin (r - ϑ)) - (⟪X 0, V r⟫ / N + sin (r - 0)) := by
    rw [inner_sub_left, sub_zero]
    rcases hr with rfl | rfl
    · rw [zero_sub, sin_neg, sin_zero]; ring
    · rw [sub_self, sin_zero]; ring
  rw [e, mul_comm ϑ]
  exact this

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The chord from `x_0` to `x_t` against the velocities at its two ends, `t = √D ϑ`. -/
noncomputable def ch0 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (ϑ : ℝ) (z : Phase E) :
    ℝ :=
  ⟪(flow (G E) (√(dm E) * ϑ) z).1 - z.1, (z.2 : E)⟫
noncomputable def ch1 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (ϑ : ℝ) (z : Phase E) :
    ℝ :=
  ⟪(flow (G E) (√(dm E) * ϑ) z).1 - z.1, ((flow (G E) (√(dm E) * ϑ) z).2 : E)⟫

/-- **The sign of the chord functional.** For `ϑ ≥ 0` with `sin ϑ ≠ 0`, both products have the sign of `sin ϑ` outside an
event of probability at most `3 ϑ K(ϑ)/(|sin ϑ| √D)`. -/
theorem chord_sign (hD : 2 ≤ Module.finrank ℝ E) {ϑ : ℝ} (hϑ : 0 ≤ ϑ) (hs : sin ϑ ≠ 0) :
    (rho (L0 : E → ℝ)).real {z | ¬ (0 < sin ϑ * ch0 E ϑ z ∧ 0 < sin ϑ * ch1 E ϑ z)} ≤ 3 * ϑ *
        LargeUturn.KK ϑ / (|sin ϑ| * √(dm E)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have N2 := two_le_dm hD
  have n0 : 0 < dm E := by linarith
  have s0 : 0 < √(dm E) := sqrt_pos.mpr n0
  have ss : √(dm E) * √(dm E) = dm E := mul_self_sqrt n0.le
  have a0 : 0 < |sin ϑ| := abs_pos.mpr hs
  have K0 := KK_pos hϑ
  obtain ⟨is, ms⟩ := mean_st (E := E)
  obtain ⟨c, hc⟩ : ∃ c, c = ϑ * LargeUturn.KK ϑ / √(dm E) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have key : ∀ z : Phase E, ∀ w : ℝ, |w / √(dm E) - sin ϑ| ≤ c * (1 + st z) → ¬ 0 < sin ϑ * w → |sin ϑ| ≤ c * (1 + st z) :=
    fun z w h1 h2 => by
      refine le_trans ?_ h1
      have h3 : sin ϑ * (w / √(dm E)) ≤ 0 := by
        rw [← mul_div_assoc]; exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp h2) s0.le
      obtain ⟨y, hy⟩ : ∃ y, y = w / √(dm E) := ⟨_, rfl⟩
      rw [← hy] at h3 ⊢
      rw [← sq_le_sq₀ a0.le (abs_nonneg _), sq_abs, sq_abs]
      nlinarith [sq_nonneg y]
  have sub : {z | ¬ (0 < sin ϑ * ch0 E ϑ z ∧ 0 < sin ϑ * ch1 E ϑ z)} ⊆ {z : Phase E | |sin ϑ| ≤ c * (1 + st z)} := fun z hz => by
    rw [mem_setOf_eq, not_and_or] at hz
    have S := scaled hD z
    rcases hz with h | h
    · refine key z _ ?_ h
      have t := chord S N2 hϑ (Or.inl rfl)
      rw [st_eq, (start_eq z).1, (start_eq z).2, real_inner_smul_right] at t
      have e : √(dm E) * ⟪pos z ϑ - z.1, (z.2 : E)⟫ / dm E = ch0 E ϑ z / √(dm E) := by
        rw [ch0, pos, div_eq_div_iff n0.ne' s0.ne', mul_right_comm, ss]; ring
      rw [e] at t
      exact t.trans_eq (by rw [hc]; ring)
    · refine key z _ ?_ h
      have t := chord S N2 hϑ (Or.inr rfl)
      rw [st_eq, (start_eq z).1, vel, real_inner_smul_right] at t
      have e : √(dm E) * ⟪pos z ϑ - z.1, ((flow (G E) (√(dm E) * ϑ) z).2 : E)⟫ / dm E = ch1 E ϑ z / √(dm E) := by
        rw [ch1, pos, div_eq_div_iff n0.ne' s0.ne', mul_right_comm, ss]; ring
      rw [e] at t
      exact t.trans_eq (by rw [hc]; ring)
  have ib : Integrable (fun z : Phase E => c * (1 + st z)) (rho L0) := ((integrable_const 1).add is).const_mul _
  have eb : ∫ z, c * (1 + st z) ∂rho (L0 : E → ℝ) = 3 * c := by
    have s1 := integral_add (integrable_const (μ := rho (L0 : E → ℝ)) (1 : ℝ)) is
    rw [integral_const_mul, s1, integral_const, probReal_univ, ms]
    simp; ring
  have mk := mul_meas_ge_le_integral_of_nonneg (.of_forall fun z : Phase E => mul_nonneg c0 (by linarith [st_nonneg z])) ib |sin
      ϑ|
  rw [eb] at mk
  have m2 := measureReal_mono (μ := rho (L0 : E → ℝ)) sub
  have : (rho (L0 : E → ℝ)).real {z : Phase E | |sin ϑ| ≤ c * (1 + st z)} ≤ 3 * c / |sin ϑ| := by
    rw [le_div_iff₀ a0]; linarith
  refine (m2.trans this).trans_eq ?_
  rw [hc]; field_simp

theorem compl_real {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F]
    [Nontrivial F] {A B : Set (Phase F)} (mA : MeasurableSet A) (h : Aᶜ ⊆ B) :
    1 - (rho (L0 : F → ℝ)).real B ≤ (rho (L0 : F → ℝ)).real A := by
  have := measureReal_mono (μ := rho (L0 : F → ℝ)) h
  rw [probReal_compl_eq_one_sub mA] at this
  linarith

theorem measurable_ch (ϑ : ℝ) : Measurable (ch0 E ϑ) ∧ Measurable (ch1 E ϑ) := by
  obtain ⟨m1, m2⟩ := measurable_parts (E := E) (√(dm E) * ϑ)
  exact ⟨(m1.sub measurable_fst).inner measurable_snd.subtype_val, (m1.sub measurable_fst).inner m2⟩

/-- Before the half turn both products are positive, and between the half turn and the full turn both are negative, with
probability tending to one. -/
theorem uturn_rule {ϑ : ℝ} (hϑ : 0 < ϑ) :
    (ϑ < π → Tendsto (fun n => (rho (L0 : Sp n → ℝ)).real {z | 0 < ch0 (Sp n) ϑ z ∧ 0 < ch1 (Sp n) ϑ z}) atTop (𝓝 1)) ∧
    (π < ϑ → ϑ < 2 * π → Tendsto (fun n => (rho (L0 : Sp n → ℝ)).real {z | ch0 (Sp n) ϑ z < 0 ∧ ch1 (Sp n) ϑ z < 0}) atTop
        (𝓝 1)) := by
  have lim : Tendsto (fun n => 1 - 3 * ϑ * LargeUturn.KK ϑ / (|sin ϑ| * √(dm (Sp n)))) atTop (𝓝 1) := by
    have := (rate_zero (3 * ϑ * LargeUturn.KK ϑ / |sin ϑ|)).const_sub 1
    rw [sub_zero] at this
    exact this.congr fun n => by rw [div_div]
  have big : ∀ᶠ n : ℕ in atTop, 2 ≤ Module.finrank ℝ (Sp n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp; omega
  refine ⟨fun h => ?_, fun h1 h2 => ?_⟩
  · have s0 := sin_pos_of_pos_of_lt_pi hϑ h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds ?_
      (.of_forall fun n => measureReal_le_one)
    filter_upwards [big] with n hn
    obtain ⟨m0, m1⟩ := measurable_ch (E := Sp n) ϑ
    have mA : MeasurableSet {z : Phase (Sp n) | 0 < ch0 (Sp n) ϑ z ∧ 0 < ch1 (Sp n) ϑ z} := by
      rw [setOf_and]; exact (measurableSet_lt measurable_const m0).inter (measurableSet_lt measurable_const m1)
    have c := chord_sign hn hϑ.le s0.ne'
    have d := compl_real (B := {z | ¬ (0 < sin ϑ * ch0 (Sp n) ϑ z ∧ 0 < sin ϑ * ch1 (Sp n) ϑ z)}) mA fun z hz hc => hz
      ⟨(mul_pos_iff_of_pos_left s0).mp hc.1, (mul_pos_iff_of_pos_left s0).mp hc.2⟩
    exact le_trans (sub_le_sub_left c 1) d
  · have s0 : sin ϑ < 0 := by
      have := sin_pos_of_pos_of_lt_pi (sub_pos.mpr h1) (by linarith)
      rw [sin_sub_pi] at this; linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds ?_
      (.of_forall fun n => measureReal_le_one)
    filter_upwards [big] with n hn
    obtain ⟨m0, m1⟩ := measurable_ch (E := Sp n) ϑ
    have mA : MeasurableSet {z : Phase (Sp n) | ch0 (Sp n) ϑ z < 0 ∧ ch1 (Sp n) ϑ z < 0} := by
      rw [setOf_and]; exact (measurableSet_lt m0 measurable_const).inter (measurableSet_lt m1 measurable_const)
    have c := chord_sign hn hϑ.le s0.ne
    have d := compl_real (B := {z | ¬ (0 < sin ϑ * ch0 (Sp n) ϑ z ∧ 0 < sin ϑ * ch1 (Sp n) ϑ z)}) mA fun z hz hc => hz
      ⟨neg_of_mul_pos_right hc.1 s0.le, neg_of_mul_pos_right hc.2 s0.le⟩
    exact le_trans (sub_le_sub_left c 1) d

/-- At the quarter turn `x_t` is close to `√D u_0` and `√D u_t` to `-x_0`. At the half turn `x_t` is close to `-x_0`. The
mean square distances are bounded in the dimension, and `|x_0|²` has the mean `D`. -/
theorem turns (hD : 2 ≤ Module.finrank ℝ E) :
    ∫⁻ z, ENNReal.ofReal (‖(flow (G E) (√(dm E) * (π / 2)) z).1 - √(dm E) • (z.2 : E)‖ ^ 2 +
      ‖√(dm E) • ((flow (G E) (√(dm E) * (π / 2)) z).2 : E) + z.1‖ ^ 2) ∂rho (L0 : E → ℝ) ≤ ENNReal.ofReal (3 * CC (π / 2)) ∧
    ∫⁻ z, ENNReal.ofReal (‖(flow (G E) (√(dm E) * π) z).1 + z.1‖ ^ 2) ∂rho (L0 : E → ℝ) ≤ ENNReal.ofReal (3 * CC π) := by
  have p := pi_pos
  constructor
  · have := pair_rate hD (Θ := π / 2) (by positivity) (right_mem_Icc.mpr (by positivity))
    simpa only [cos_pi_div_two, sin_pi_div_two, zero_smul, one_smul, zero_add, zero_sub, sub_neg_eq_add] using this
  · refine le_trans (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_) (pair_rate hD (Θ := π) p.le (right_mem_Icc.mpr p.le))
    simp only [cos_pi, sin_pi, zero_smul, add_zero, neg_smul, one_smul, sub_neg_eq_add]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-! ### One coordinate -/

/-- **One coordinate**: `E[x_{1,t} x_{1,0}] = cos ϑ + O(D^{-1/2})` along any unit vector. Both coordinates have mean zero
and variance one, so this is their correlation. -/
theorem coord_corr (hD : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1) {ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    |∫ z, ⟪e, (flow (G E) (√(dm E) * ϑ) z).1⟫ * ⟪e, z.1⟫ ∂rho (L0 : E → ℝ) - cos ϑ| ≤ √(3 * CC ϑ / dm E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have N2 := two_le_dm hD
  have n0 : 0 < dm E := by linarith
  have C0 := CC_pos hϑ
  have hm : ϑ ∈ Icc 0 ϑ := right_mem_Icc.mpr hϑ
  obtain ⟨is, ms⟩ := mean_st (E := E)
  obtain ⟨m1, -⟩ := measurable_parts (E := E) (√(dm E) * ϑ)
  obtain ⟨d, hd⟩ : ∃ d : Phase E → E, d = fun z => (flow (G E) (√(dm E) * ϑ) z).1 -
      (cos ϑ • z.1 + sin ϑ • √(dm E) • (z.2 : E)) := ⟨_, rfl⟩
  have mz1 : Measurable fun z : Phase E => z.1 := measurable_fst
  have mz2 : Measurable fun z : Phase E => (z.2 : E) := measurable_snd.subtype_val
  have md : Measurable d := by rw [hd]; exact m1.sub ((mz1.const_smul _).add ((mz2.const_smul _).const_smul _))
  have id : Integrable (fun z => ‖d z‖ ^ 2) (rho (L0 : E → ℝ)) ∧ ∫ z, ‖d z‖ ^ 2 ∂rho (L0 : E → ℝ) ≤ 3 * CC ϑ := by
    have b : ∀ z, ‖d z‖ ^ 2 ≤ CC ϑ * (1 + st z) := fun z => by
      have := (scaled hD z).near N2 hϑ hm
      rw [st_eq, dev, (start_eq z).1, (start_eq z).2] at this
      rw [hd]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans this
    have ib : Integrable (fun z : Phase E => CC ϑ * (1 + st z)) (rho L0) := ((integrable_const 1).add is).const_mul _
    have i := ib.mono' (md.norm.pow_const 2).aestronglyMeasurable (.of_forall fun z => by
      rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact b z)
    refine ⟨i, (integral_mono i ib b).trans_eq ?_⟩
    have s1 := integral_add (integrable_const (μ := rho (L0 : E → ℝ)) (1 : ℝ)) is
    rw [integral_const_mul, s1, integral_const, probReal_univ, ms]
    simp; ring
  have eq : ∀ (g : E ≃ₗᵢ[ℝ] E) z, d (rotS g z) = g (d z) := fun g z => by
    simp only [hd, flow_rot]; simp [rotS, rotD]
  have cs := coord_sq md eq id.1 he
  have ie : Integrable (fun z => ⟪e, d z⟫ ^ 2) (rho (L0 : E → ℝ)) :=
    id.1.mono' ((measurable_const.inner md).pow_const 2).aestronglyMeasurable (.of_forall fun z => by
      rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have := abs_real_inner_le_norm e (d z)
      rw [he, one_mul] at this
      exact pow_le_pow_left₀ (abs_nonneg _) this 2)
  have ia := int_coord (E := E) he 2
  have a2 := mean_two (E := E) he
  -- the cross term of position and direction
  have i1 : Integrable (fun x : E => ⟪e, x⟫) (stdGaussian E) :=
    (ChiMoments.integrable_norm (E := E) 1).mono' (by fun_prop) (.of_forall fun x => by
      have := abs_real_inner_le_norm e x
      rwa [he, one_mul, ← norm_eq_abs, ← pow_one ‖x‖] at this)
  have i2 : Integrable (fun u : Dir E => ⟪e, (u : E)⟫) (unif E) := SphereMoments.integrable_dir (by fun_prop)
  have ic : Integrable (fun z : Phase E => ⟪e, (z.2 : E)⟫ * ⟪e, z.1⟫) (rho L0) := by
    rw [rho_L0]; exact (i1.mul_prod i2).congr (.of_forall fun z => by simp [mul_comm])
  have ec : ∫ z : Phase E, ⟪e, (z.2 : E)⟫ * ⟪e, z.1⟫ ∂rho (L0 : E → ℝ) = 0 := by
    have h1 : ∫ x : E, ⟪e, x⟫ ∂stdGaussian E = 0 := by
      have := mean_coord (E := E) he 1
      rw [rho_L0, integral_fun_fst (f := fun x : E => ⟪e, x⟫ ^ 1), probReal_univ, one_smul] at this
      simpa using this
    rw [rho_L0]
    have := integral_prod_mul (μ := stdGaussian E) (ν := unif E) (fun x : E => ⟪e, x⟫) fun u : Dir E => ⟪e, (u : E)⟫
    rw [h1, zero_mul] at this
    rw [← this]; exact integral_congr_ae (.of_forall fun z => mul_comm _ _)
  obtain ⟨r, hr⟩ : ∃ r, r = √(3 * CC ϑ / dm E) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have r2 : r ^ 2 = 3 * CC ϑ / dm E := by rw [hr]; exact sq_sqrt (by positivity)
  have ed : ∫ z, ⟪e, d z⟫ ^ 2 ∂rho (L0 : E → ℝ) ≤ r ^ 2 := by
    rw [r2, le_div_iff₀ n0, mul_comm, cs]; exact id.2
  have iR : Integrable (fun z : Phase E => (1 / r * ⟪e, d z⟫ ^ 2 + r * ⟪e, z.1⟫ ^ 2) / 2) (rho L0) :=
    ((ie.const_mul _).add (ia.const_mul _)).div_const 2
  have pw : ∀ z : Phase E, ‖⟪e, d z⟫ * ⟪e, z.1⟫‖ ≤ (1 / r * ⟪e, d z⟫ ^ 2 + r * ⟪e, z.1⟫ ^ 2) / 2 := fun z => by
    rw [norm_eq_abs, abs_mul, le_div_iff₀ two_pos, ← sq_abs ⟪e, d z⟫, ← sq_abs ⟪e, z.1⟫]
    have h : 1 / r * |⟪e, d z⟫| ^ 2 + r * |⟪e, z.1⟫| ^ 2 - |⟪e, d z⟫| * |⟪e, z.1⟫| * 2 =
        r * (|⟪e, d z⟫| / r - |⟪e, z.1⟫|) ^ 2 := by field_simp; ring
    nlinarith [mul_nonneg r0.le (sq_nonneg (|⟪e, d z⟫| / r - |⟪e, z.1⟫|))]
  have iδ : Integrable (fun z : Phase E => ⟪e, d z⟫ * ⟪e, z.1⟫) (rho L0) :=
    iR.mono' ((measurable_const.inner md).mul (measurable_const.inner mz1)).aestronglyMeasurable (.of_forall pw)
  have split : ∀ z : Phase E, ⟪e, (flow (G E) (√(dm E) * ϑ) z).1⟫ * ⟪e, z.1⟫ =
      cos ϑ * ⟪e, z.1⟫ ^ 2 + (sin ϑ * √(dm E)) * (⟪e, (z.2 : E)⟫ * ⟪e, z.1⟫) + ⟪e, d z⟫ * ⟪e, z.1⟫ := fun z => by
    simp only [hd, inner_sub_right, inner_add_right, real_inner_smul_right]; ring
  have s1 := integral_add ((ia.const_mul (cos ϑ)).add (ic.const_mul (sin ϑ * √(dm E)))) iδ
  have s2 := integral_add (ia.const_mul (cos ϑ)) (ic.const_mul (sin ϑ * √(dm E)))
  simp only [Pi.add_apply] at s1 s2
  simp only [split]
  rw [s1, s2, integral_const_mul, integral_const_mul, a2, ec, mul_one, mul_zero, add_zero, add_sub_cancel_left, ← hr,
      ← norm_eq_abs]
  refine (norm_integral_le_of_norm_le iR (.of_forall pw)).trans ?_
  have s3 := integral_add (ie.const_mul (1 / r)) (ia.const_mul r)
  rw [integral_div, s3, integral_const_mul, integral_const_mul, a2]
  have : 1 / r * ∫ z, ⟪e, d z⟫ ^ 2 ∂rho (L0 : E → ℝ) ≤ r := by
    rw [one_div, inv_mul_le_iff₀ r0]; exact ed.trans_eq (sq r)
  linarith

/-! ### The radius -/

/-- The correlation of `|x_t|²` and `|x_0|²` under `ρ₀` at the arc `t = √D ϑ`. -/
noncomputable def corrRad (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ϑ : ℝ) : ℝ :=
  cov[fun z => ‖(flow (G E) (√(dm E) * ϑ) z).1‖ ^ 2, fun z => ‖z.1‖ ^ 2; rho (L0 : E → ℝ)] /
    Var[fun z : Phase E => ‖z.1‖ ^ 2; rho L0]

theorem var_radius [Nontrivial E] : MemLp (fun z : Phase E => ‖z.1‖ ^ 2) 2 (rho L0) ∧
    Var[fun z : Phase E => ‖z.1‖ ^ 2; rho (L0 : E → ℝ)] = 2 * dm E := by
  obtain ⟨m2, m4⟩ := SphereMoments.norm_moments (E := E)
  have i4 := ChiMoments.integrable_norm (E := E) 4
  have L : MemLp (fun x : E => ‖x‖ ^ 2) 2 (stdGaussian E) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    exact i4.congr (.of_forall fun x => by ring)
  have L' : MemLp (fun z : Phase E => ‖z.1‖ ^ 2) 2 (rho L0) := by
    rw [rho_L0]; exact L.comp_fst _
  refine ⟨L', ?_⟩
  rw [variance_eq_sub L', rho_L0]
  have e1 := integral_fun_fst (μ := stdGaussian E) (ν := unif E) (f := fun x : E => ‖x‖ ^ 2)
  have e2 := integral_fun_fst (μ := stdGaussian E) (ν := unif E) (f := fun x : E => ‖x‖ ^ 4)
  rw [probReal_univ, one_smul] at e1 e2
  have e3 : ∫ z : Phase E, ((fun z : Phase E => ‖z.1‖ ^ 2) ^ 2) z ∂(stdGaussian E).prod (unif E) =
      ∫ z : Phase E, ‖z.1‖ ^ 4 ∂(stdGaussian E).prod (unif E) :=
    integral_congr_ae (.of_forall fun z => by simp only [Pi.pow_apply]; ring)
  rw [e3, e1, e2, m2, m4, dm]; ring

theorem mean_q4 (hD : 2 ≤ Module.finrank ℝ E) :
    Integrable (fun z : Phase E => qq z ^ 4) (rho L0) ∧ ∫ z, qq z ^ 4 ∂rho (L0 : E → ℝ) = 3 := by
  constructor
  · have := mono_int hD 0 0 4 0
    simpa [zero_eq] using this
  · have h3 := mB_succ hD 3
    have h1 := mB_succ hD 1
    have h0 := (moments_zero hD).2.1
    norm_num at h1 h3
    rw [h0] at h1
    rw [h1] at h3
    exact h3.trans (by norm_num)

/-- The mean square change of `|x|²` is `4 D (1 - Corr)`, and it differs from the one of `m` by at most `32 √D`. -/
theorem change (hD : 2 ≤ Module.finrank ℝ E) (ϑ : ℝ) :
    ∫ z, (‖(flow (G E) (√(dm E) * ϑ) z).1‖ ^ 2 - ‖z.1‖ ^ 2) ^ 2 ∂rho (L0 : E → ℝ) = 4 * dm E * (1 - corrRad E ϑ) ∧
    |∫ z, (‖(flow (G E) (√(dm E) * ϑ) z).1‖ ^ 2 - ‖z.1‖ ^ 2) ^ 2 ∂rho (L0 : E → ℝ) -
      4 * (dm E - 1) * (1 - rm E (√(dm E) * ϑ))| ≤ 32 * √(dm E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have N2 := two_le_dm hD
  have n0 : 0 < dm E := by linarith
  obtain ⟨S, hS⟩ : ∃ S, S = √(dm E) * ϑ := ⟨_, rfl⟩
  rw [← hS]
  have mp := flow_G (E := E) hD S
  obtain ⟨L2, v2⟩ := var_radius (E := E)
  have mf : Measurable fun z : Phase E => ‖z.1‖ ^ 2 := by fun_prop
  constructor
  · have := FlowReversal.second_moment (r := corrRad E ϑ) mp mf L2 (by
      rw [corrRad, ← hS, div_mul_cancel₀]; rw [v2]; positivity)
    rw [this, v2]; ring
  obtain ⟨r, hr⟩ : ∃ r, r = √(dm E) := ⟨_, rfl⟩
  have r1 : 1 ≤ r := by rw [hr, one_le_sqrt]; linarith
  have r0 : 0 < r := by linarith
  have r2 : r ^ 2 = dm E := by rw [hr]; exact sq_sqrt n0.le
  obtain ⟨iA, -, -, eA⟩ := reversal hD S
  have iA := iA 2
  have fin : (Module.finrank ℝ E : ℝ) = dm E := rfl
  rw [fin] at eA
  -- the change of the square of the radial velocity
  obtain ⟨iq, eq4⟩ := mean_q4 hD
  have iq' : Integrable (fun z => qq (flow (G E) S z) ^ 4) (rho (L0 : E → ℝ)) := mp.integrable_comp_of_integrable iq
  have eq4' : ∫ z, qq (flow (G E) S z) ^ 4 ∂rho (L0 : E → ℝ) = 3 := by
    rw [← eq4]; exact int_pres mp (measurable_qq.pow_const 4)
  have mq : Measurable fun z : Phase E => qq (flow (G E) S z) ^ 2 - qq z ^ 2 :=
    ((measurable_qq.comp mp.measurable).pow_const 2).sub (measurable_qq.pow_const 2)
  have pB : ∀ z : Phase E, (qq (flow (G E) S z) ^ 2 - qq z ^ 2) ^ 2 ≤ 2 * qq (flow (G E) S z) ^ 4 + 2 * qq z ^ 4 := fun z => by
    nlinarith [sq_nonneg (qq (flow (G E) S z) ^ 2 + qq z ^ 2)]
  have jB : Integrable (fun z => 2 * qq (flow (G E) S z) ^ 4 + 2 * qq z ^ 4) (rho (L0 : E → ℝ)) :=
      (iq'.const_mul 2).add (iq.const_mul 2)
  have iB : Integrable (fun z => (qq (flow (G E) S z) ^ 2 - qq z ^ 2) ^ 2) (rho (L0 : E → ℝ)) :=
    jB.mono' (mq.pow_const 2).aestronglyMeasurable (.of_forall fun z => by
      rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pB z)
  have eB : ∫ z, (qq (flow (G E) S z) ^ 2 - qq z ^ 2) ^ 2 ∂rho (L0 : E → ℝ) ≤ 12 := by
    refine (integral_mono iB jB pB).trans_eq ?_
    rw [integral_add (iq'.const_mul 2) (iq.const_mul 2), integral_const_mul, integral_const_mul, eq4, eq4']; norm_num
  -- the change of `m`
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n + 1 := ⟨Module.finrank ℝ E - 1, by omega⟩
  obtain ⟨e1, e2⟩ := moments_mm (E := E) hn
  have L1 := memLp_mm (E := E) 2 two_ne_zero
  have iM : Integrable (fun z : Phase E => (mm z - n) ^ 2) (rho L0) := (L1.sub (memLp_const _)).integrable_sq
  have eM : ∫ z, (mm z - n) ^ 2 ∂rho (L0 : E → ℝ) = 2 * n := by
    rw [← e2, variance_eq_integral measurable_mm.aemeasurable, e1]
  have iM' : Integrable (fun z => (mm (flow (G E) S z) - n) ^ 2) (rho (L0 : E → ℝ)) := mp.integrable_comp_of_integrable iM
  have eM' : ∫ z, (mm (flow (G E) S z) - n) ^ 2 ∂rho (L0 : E → ℝ) = 2 * n := by
    rw [← eM]; exact int_pres mp ((measurable_mm.sub_const _).pow_const 2)
  have nD : (n : ℝ) ≤ dm E := by rw [dm, hn]; push_cast; linarith
  have lA : ∫ z, (mm (flow (G E) S z) - mm z) ^ 2 ∂rho (L0 : E → ℝ) ≤ 8 * r ^ 2 := by
    refine (integral_mono iA ((iM'.const_mul 2).add (iM.const_mul 2)) fun z => ?_).trans ?_
    · simp only [Pi.add_apply]
      nlinarith [sq_nonneg (mm (flow (G E) S z) - n + (mm z - n))]
    · have := integral_add (iM'.const_mul 2) (iM.const_mul 2)
      simp only [Pi.add_apply] at this ⊢
      rw [this, integral_const_mul, integral_const_mul, eM, eM', r2]; linarith
  -- the comparison
  have sp : ∀ z : Phase E, (‖(flow (G E) S z).1‖ ^ 2 - ‖z.1‖ ^ 2) ^ 2 - (mm (flow (G E) S z) - mm z) ^ 2 =
      2 * (mm (flow (G E) S z) - mm z) * (qq (flow (G E) S z) ^ 2 - qq z ^ 2) + (qq (flow (G E) S z) ^ 2 - qq z ^ 2) ^ 2 :=
          fun z => by
    simp only [mm]; ring
  have iF : Integrable (fun z => (‖(flow (G E) S z).1‖ ^ 2 - ‖z.1‖ ^ 2) ^ 2) (rho (L0 : E → ℝ)) :=
    ((L2.comp_measurePreserving mp).sub L2).integrable_sq
  have iR : Integrable (fun z => 1 / r * (mm (flow (G E) S z) - mm z) ^ 2 + (r + 1) * (qq (flow (G E) S z) ^ 2 - qq z ^ 2) ^ 2)
      (rho (L0 : E → ℝ)) := (iA.const_mul _).add (iB.const_mul _)
  have pw : ∀ z : Phase E, ‖(‖(flow (G E) S z).1‖ ^ 2 - ‖z.1‖ ^ 2) ^ 2 - (mm (flow (G E) S z) - mm z) ^ 2‖ ≤
      1 / r * (mm (flow (G E) S z) - mm z) ^ 2 + (r + 1) * (qq (flow (G E) S z) ^ 2 - qq z ^ 2) ^ 2 := fun z => by
    rw [sp]
    obtain ⟨x, hx⟩ : ∃ x, x = mm (flow (G E) S z) - mm z := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = qq (flow (G E) S z) ^ 2 - qq z ^ 2 := ⟨_, rfl⟩
    rw [← hx, ← hy, norm_eq_abs, abs_le]
    have h1 : 1 / r * x ^ 2 + r * y ^ 2 - 2 * x * y = r * (x / r - y) ^ 2 := by field_simp; ring
    have h2 : 1 / r * x ^ 2 + r * y ^ 2 + 2 * x * y = r * (x / r + y) ^ 2 := by field_simp; ring
    have p1 : 0 ≤ r * (x / r - y) ^ 2 := by positivity
    have p2 : 0 ≤ r * (x / r + y) ^ 2 := by positivity
    constructor <;> nlinarith [sq_nonneg y]
  rw [← eA, ← integral_sub iF iA, ← norm_eq_abs]
  refine (norm_integral_le_of_norm_le iR (.of_forall pw)).trans ?_
  rw [integral_add (iA.const_mul _) (iB.const_mul _), integral_const_mul, integral_const_mul]
  have h1 : 1 / r * ∫ z, (mm (flow (G E) S z) - mm z) ^ 2 ∂rho (L0 : E → ℝ) ≤ 8 * r := by
    rw [one_div, inv_mul_le_iff₀ r0]; exact lA.trans_eq (by ring)
  have h2 : (r + 1) * ∫ z, (qq (flow (G E) S z) ^ 2 - qq z ^ 2) ^ 2 ∂rho (L0 : E → ℝ) ≤ (r + 1) * 12 := by gcongr
  rw [← hr]; linarith

/-- `1 - Corr(|x_t|², |x_0|²) = (1 - 1/D) (1 - r_m) + O(D^{-1/2})`. -/
theorem radius_rate (hD : 2 ≤ Module.finrank ℝ E) (ϑ : ℝ) :
    |(1 - corrRad E ϑ) - (dm E - 1) / dm E * (1 - rm E (√(dm E) * ϑ))| ≤ 8 / √(dm E) := by
  have N2 := two_le_dm hD
  have n0 : 0 < dm E := by linarith
  have s0 : 0 < √(dm E) := sqrt_pos.mpr n0
  obtain ⟨a, b⟩ := change hD ϑ
  rw [a] at b
  have e : (1 - corrRad E ϑ) - (dm E - 1) / dm E * (1 - rm E (√(dm E) * ϑ)) =
      (4 * dm E * (1 - corrRad E ϑ) - 4 * (dm E - 1) * (1 - rm E (√(dm E) * ϑ))) / (4 * dm E) := by field_simp
  rw [e, abs_div, abs_of_pos (by positivity : 0 < 4 * dm E), div_le_div_iff₀ (by positivity) s0]
  exact (mul_le_mul_of_nonneg_right b s0.le).trans_eq (by linear_combination 32 * mul_self_sqrt n0.le)

theorem radius_corr {ϑ : ℝ} (hϑ : 0 ≤ ϑ) : Tendsto (fun n => corrRad (Sp n) ϑ) atTop (𝓝 (cos (√2 * ϑ))) := by
  have big : ∀ᶠ n : ℕ in atTop, 2 ≤ Module.finrank ℝ (Sp n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp; omega
  have a : Tendsto (fun n : ℕ => (dm (Sp n) - 1) / dm (Sp n)) atTop (𝓝 1) := by
    have d : Tendsto (fun n : ℕ => dm (Sp n)) atTop atTop := by
      simp only [dm_Sp]; exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have := (tendsto_inv_atTop_zero.comp d).const_sub 1
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    have : dm (Sp n) ≠ 0 := by rw [dm_Sp]; positivity
    simp only [Function.comp]; field_simp
  have b := a.mul ((LargeVarW.rm_limit hϑ).const_sub 1)
  have c : Tendsto (fun n => (1 - corrRad (Sp n) ϑ) - (dm (Sp n) - 1) / dm (Sp n) * (1 - rm (Sp n) (√(dm (Sp n)) * ϑ))) atTop
      (𝓝 0) :=
    squeeze_zero_norm' (by filter_upwards [big] with n hn using radius_rate hn ϑ) (rate_zero 8)
  have := (c.add b).const_sub 1
  rw [zero_add, one_mul, sub_sub_cancel] at this
  exact this.congr fun n => by ring

/-- The change of `|x|²` along the flow in units of its standard deviation `√(2D)`: its mean square tends to `2 (1 - cos (√2
ϑ))`. -/
theorem radius_change {ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    Tendsto (fun n => (∫ z, (‖(flow (G (Sp n)) (√(dm (Sp n)) * ϑ) z).1‖ ^ 2 - ‖z.1‖ ^ 2) ^ 2 ∂rho (L0 : Sp n → ℝ)) /
        (2 * dm (Sp n)))
      atTop (𝓝 (2 * (1 - cos (√2 * ϑ)))) := by
  have big : ∀ᶠ n : ℕ in atTop, 2 ≤ Module.finrank ℝ (Sp n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp; omega
  refine (((radius_corr hϑ).const_sub 1).const_mul 2).congr' ?_
  filter_upwards [big] with n hn
  have : dm (Sp n) ≠ 0 := by rw [dm_Sp]; positivity
  rw [(change hn ϑ).1]; field_simp; ring

/-- **The radial mode**: at the radial period `ϑ = √2 π` the change of `|x|²` in units of its standard deviation tends to
zero. At the quarter turn `|x_t|²` and `|x_0|²` have a negative correlation in the limit. -/
theorem radial_period :
    Tendsto (fun n => (∫ z, (‖(flow (G (Sp n)) (√(dm (Sp n)) * (√2 * π)) z).1‖ ^ 2 - ‖z.1‖ ^ 2) ^ 2 ∂rho (L0 : Sp n → ℝ)) /
      (2 * dm (Sp n))) atTop (𝓝 0) ∧
    Tendsto (fun n => corrRad (Sp n) (π / 2)) atTop (𝓝 (cos (π / √2))) ∧ cos (π / √2) < 0 := by
  have p := pi_pos
  have s : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have s1 : 1 < √2 := by rw [lt_sqrt] <;> norm_num
  have s2 : √2 < 2 := by rw [sqrt_lt'] <;> norm_num
  have e : √2 * (π / 2) = π / √2 := by field_simp; linear_combination s
  refine ⟨?_, ?_, ?_⟩
  · have := radius_change (ϑ := √2 * π) (by positivity)
    rwa [← mul_assoc, s, cos_two_pi, sub_self, mul_zero] at this
  · have := radius_corr (ϑ := π / 2) (by positivity)
    rwa [e] at this
  · refine cos_neg_of_pi_div_two_lt_of_lt ?_ ?_
    · rw [div_lt_div_iff₀ two_pos (by positivity)]; nlinarith
    · rw [div_lt_iff₀ (by positivity)]; nlinarith

end RTS.TextAdjGauss
