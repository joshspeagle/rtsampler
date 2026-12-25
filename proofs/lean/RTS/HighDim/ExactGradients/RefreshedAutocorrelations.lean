import RTS.HighDim.ExactGradients.RefreshedRadiusFluctuations
import RTS.HighDim.ExactGradients.MarginalsTotalVariation
import RTS.Concentration.LimitMap.CleanFixedOrbit

/-!
# Autocorrelations of the refreshed chain in high dimension (paper: `thm:limit-chain`, `thm:unadjusted`)

`μ_i` are rotation-invariant stationary laws of the refreshed DKD chain with exact gradients on `N(0, I)` in dimension `D_i → ∞`.

* `coord_corr`: the autocorrelations of `⟪f, x⟫` and of its square at lag `n` tend to `(cos Θ)^n` and `(cos Θ)^{2n}`.
* `range`: the hypotheses hold for `h ≤ h₀` and `ϑ₀ ≤ K h ≤ ϑ₁ < π/√2`.
* `autocorrelations` collects the three observables of `thm:unadjusted` on this range, and `small_step` takes `h → 0`.
* `var_small`: the limit variance of `√D (|x|²/D - R_c)` tends to `2`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusLag

open Sampler RadialChain RadiusStep RadiusCos RadiusChain RadiusExact RadiusPolar RadiusMean RadiusTraj RadiusLimit RadiusGauss
  CoordProb
  CoordPath CoordWeak ProductStart RadiusProcess RadiusPair RadiusJac RadiusFluct
open RadiusCoord (Ch Ch_meas Ch_stat start_law start_small' state_tight map_snd)

section single

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Moments of a coordinate of a rotation-invariant law. -/
theorem coord_moment [Nontrivial V] {μ : Measure V} [IsProbabilityMeasure μ] (rot : Rot μ) {f : V} (hf : ‖f‖ = 1) (p : ℕ) :
    ∫⁻ x, ENNReal.ofReal (|⟪f, x⟫| ^ p) ∂μ ≤
      ENNReal.ofReal √(mN p) * ∫⁻ x, ENNReal.ofReal ((‖x‖ * (1 / √(Module.finrank ℝ V))) ^ p) ∂μ := by
  have d0 : 0 < √(Module.finrank ℝ V : ℝ) := sqrt_pos.mpr (by linarith [dim_pos V])
  have m : Measurable fun x : V => ENNReal.ofReal (|⟪f, x⟫| ^ p) := by fun_prop
  conv_lhs => rw [← rot_spin rot]
  rw [lint_spin m, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun x => ?_
  have e : ∀ u : Dir V, ENNReal.ofReal (|⟪f, ‖x‖ • (u : V)⟫| ^ p) =
      ENNReal.ofReal (‖x‖ ^ p) * ENNReal.ofReal (|⟪(u : V), f⟫| ^ p) := fun u => by
    rw [real_inner_smul_right, real_inner_comm, abs_mul, abs_of_nonneg (norm_nonneg x), mul_pow,
        ENNReal.ofReal_mul (by positivity)]
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (cos_abs f p d0 (sq_sqrt (by positivity))) _).trans (le_of_eq ?_)
  rw [hf, one_mul, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow]; ring

end single

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, Nontrivial (E i)] {μ : ∀ i, Measure (E i)}
  [∀ i, IsProbabilityMeasure (μ i)] {R h δ : ℝ}

/-- Moments of the scaled radius. -/
theorem rad_moment (c : Rate μ R) (q : ℕ) : ∃ C, 0 ≤ C ∧ ∀ᶠ i in atTop,
    ∫⁻ x, ENNReal.ofReal ((‖x‖ * (1 / √(Module.finrank ℝ (E i)))) ^ (2 * q)) ∂μ i ≤ ENNReal.ofReal C := by
  obtain ⟨C, C0, hC⟩ := c.mom q
  refine ⟨2 ^ (q - 1) * (|R| ^ q + C), by positivity, hC.mono fun i hi => ?_⟩
  have D1 := dim_pos (E i)
  have w1 : 1 ≤ √(Module.finrank ℝ (E i) : ℝ) := one_le_sqrt.mpr D1
  have w0 : 0 < √(Module.finrank ℝ (E i) : ℝ) := by linarith
  have ws : √(Module.finrank ℝ (E i) : ℝ) ^ 2 = Module.finrank ℝ (E i) := sq_sqrt (by linarith)
  have ptw : ∀ x : E i, (‖x‖ * (1 / √(Module.finrank ℝ (E i)))) ^ (2 * q) ≤ 2 ^ (q - 1) * (|R| ^ q + |fl (E i) R x| ^ q) :=
      fun x => by
    have e1 : (‖x‖ * (1 / √(Module.finrank ℝ (E i)))) ^ 2 = R + fl (E i) R x / √(Module.finrank ℝ (E i)) := by
      rw [fl, mul_div_right_comm, div_self w0.ne', one_mul, mul_pow, div_pow, ws]; ring
    have e2 : (‖x‖ * (1 / √(Module.finrank ℝ (E i)))) ^ 2 ≤ |R| + |fl (E i) R x| := by
      rw [e1]
      refine add_le_add (le_abs_self _) ((div_le_div_of_nonneg_right (le_abs_self _) w0.le).trans ?_)
      exact div_le_self (abs_nonneg _) w1
    rw [pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) e2 q).trans (add_pow_le (abs_nonneg _) (abs_nonneg _) q)
  calc ∫⁻ x, ENNReal.ofReal ((‖x‖ * (1 / √(Module.finrank ℝ (E i)))) ^ (2 * q)) ∂μ i
      ≤ ∫⁻ x, ENNReal.ofReal (2 ^ (q - 1)) * (ENNReal.ofReal (|R| ^ q) + ENNReal.ofReal (|fl (E i) R x| ^ q)) ∂μ i :=
        lintegral_mono fun x => by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (ptw x)
    _ = ENNReal.ofReal (2 ^ (q - 1)) * (ENNReal.ofReal (|R| ^ q) + ∫⁻ x, ENNReal.ofReal (|fl (E i) R x| ^ q) ∂μ i) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const]; simp
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) C0]
        gcongr

/-- Moments of a coordinate. -/
theorem coord_mom (c : Rate μ R) (rot : ∀ i, Rot (μ i)) {f : ∀ i, E i} (hf : ∀ i, ‖f i‖ = 1) (q : ℕ) : ∃ C, 0 ≤ C ∧
    ∀ᶠ i in atTop,
    ∫⁻ x, ENNReal.ofReal (|⟪f i, x⟫| ^ (2 * q)) ∂μ i ≤ ENNReal.ofReal C := by
  obtain ⟨C, C0, hC⟩ := rad_moment c q
  refine ⟨√(mN (2 * q)) * C, by positivity, hC.mono fun i hi => (coord_moment (rot i) (hf i) (2 * q)).trans ?_⟩
  rw [ENNReal.ofReal_mul (sqrt_nonneg _)]
  gcongr

theorem one_orth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {f : V} (hf : ‖f‖ = 1) :
    Orthonormal ℝ fun _ : Fin 1 => f := ⟨fun _ => hf, fun a b hab => (hab (Subsingleton.elim a b)).elim⟩

/-- One trajectory for one coordinate. -/
theorem coord_step (c : Conc μ (δ / sinh δ)) (rot : ∀ i, Rot (μ i)) (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2)
    (K : ℕ) (e : ∀ i, Dir (E i)) {f : ∀ i, E i} (hf : ∀ i, ‖f i‖ = 1) :
    Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z => ⟪f i, Ch (e i) (√(Module.finrank ℝ (E i)) * h) K z⟫ -
      (cos (K * LimitOrbit.angle δ) * ⟪f i, z.1⟫ + √(δ / sinh δ) * sin (K * LimitOrbit.angle δ) * ⟪f i, z.2⟫) := by
  have R0 : 0 < δ / sinh δ := div_pos d0 (sinh_pos_iff.mpr d0)
  have fix := fix_Rc h0 d0 hd
  have o := RadiusCoord.one_step c rot h0 R0.le fix K e (f := fun i _ => f i) fun i => one_orth (hf i)
  rw [cf_fixed h0 d0 hd fix K] at o
  exact o.of_le (.of_forall fun i z => PiLp.norm_apply_le (co (fun _ : Fin 1 => f i)
      (Ch (e i) (√(Module.finrank ℝ (E i)) * h) K z) -
    RadiusCoord.AR 1 (cos (K * LimitOrbit.angle δ)) (√(δ / sinh δ) * sin (K * LimitOrbit.angle δ))
      (co (fun _ : Fin 1 => f i) z.1, co (fun _ : Fin 1 => f i) z.2)) 0)

theorem coord_one (c : Conc μ (δ / sinh δ)) (rot : ∀ i, Rot (μ i)) (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2)
    (K : ℕ) (e : ∀ i, Dir (E i)) {f : ∀ i, E i} (hf : ∀ i, ‖f i‖ = 1) :
    One (fun i => Ch (e i) (√(Module.finrank ℝ (E i)) * h) K) (fun i => stdGaussian (E i)) μ (fun i x => ⟪f i, x⟫)
      (mulL (cos (K * LimitOrbit.angle δ))) (gl ((√(δ / sinh δ) * sin (K * LimitOrbit.angle δ)) ^ 2)) := by
  refine one_of_small (θ := fun i p => √(δ / sinh δ) * sin (K * LimitOrbit.angle δ) * ⟪f i, p.2⟫)
    (χ := fun _ u => charFun (gl ((√(δ / sinh δ) * sin (K * LimitOrbit.angle δ)) ^ 2)) u)
    (fun i => Ch_meas _ _ _) (fun i => by fun_prop) (fun i => by fun_prop) ?_ (fun i x u => ?_) fun u => tendsto_const_nhds
  · simp only [mulL_apply]
    exact coord_step c rot h0 d0 hd K e hf
  · have m : Measurable fun ζ : E i => ⟪f i, ζ⟫ := by fun_prop
    have k := integral_map (μ := stdGaussian (E i))
      (f := fun y : ℝ => ch u (√(δ / sinh δ) * sin (K * LimitOrbit.angle δ) * y)) m.aemeasurable
      (((ch_cont u).comp (by fun_prop)).measurable.aestronglyMeasurable)
    rw [NoiseMoments.law_inner (hf i), cf_scaled] at k
    exact k.symm

/-- The law of one coordinate in the limit. -/
theorem coord_start (c : Conc μ R) (rot : ∀ i, Rot (μ i)) (e : ∀ i, Dir (E i)) {f : ∀ i, E i}
    (hf : ∀ i, ‖f i‖ = 1) (u : ℝ) : Tendsto (fun i => ∫ x, ch u ⟪f i, x⟫ ∂μ i) atTop (𝓝 (charFun (gl (√R ^ 2)) u)) := by
  have s := start_small' c e (f := fun i _ => f i) fun i => one_orth (hf i)
  have s' : Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z =>
      ⟪f i, ‖z.1‖ • (dir (e i) z.2 : E i)⟫ - √R * ⟪f i, z.2⟫ :=
    s.of_le (.of_forall fun i z => PiLp.norm_apply_le (co (fun _ : Fin 1 => f i) (‖z.1‖ • (dir (e i) z.2 : E i)) -
      √R • co (fun _ : Fin 1 => f i) z.2) 0)
  have mT : ∀ i, Measurable fun z : E i × E i => ‖z.1‖ • (dir (e i) z.2 : E i) := fun i =>
    spin_meas.comp (measurable_fst.prodMk ((dir_meas (e i)).comp measurable_snd))
  have mf : ∀ i, Measurable fun x : E i => ⟪f i, x⟫ := fun i => by fun_prop
  have lim := ch_lim (P := fun i => (μ i).prod (stdGaussian (E i))) (fun i => (mf i).comp (mT i))
    (fun i => ((mf i).comp measurable_snd).const_mul √R) s' u (c := charFun (gl (√R ^ 2)) u) ?_
  · refine lim.congr fun i => ?_
    conv_rhs => rw [← start_law (e i) (rot i)]
    exact (integral_map (f := fun x => ch u ⟪f i, x⟫) (mT i).aemeasurable
        ((ch_cont u).measurable.comp (mf i)).aestronglyMeasurable).symm
  · refine tendsto_const_nhds.congr fun i => ?_
    have m : Measurable fun z : E i × E i => ⟪f i, z.2⟫ := (mf i).comp measurable_snd
    have l : ((μ i).prod (stdGaussian (E i))).map (fun z => ⟪f i, z.2⟫) = gaussianReal 0 1 := by
      rw [← NoiseMoments.law_inner (hf i)]
      conv_rhs => rw [← map_snd μ i, Measure.map_map (mf i) measurable_snd]
      rfl
    have k := integral_map (μ := (μ i).prod (stdGaussian (E i))) (f := fun y : ℝ => ch u (√R * y)) m.aemeasurable
      (((ch_cont u).comp (by fun_prop)).measurable.aestronglyMeasurable)
    rw [l, cf_scaled] at k
    exact k

/-- **The autocorrelations of one coordinate and of its square** tend to `(cos Θ)^n` and `(cos Θ)^{2n}`. -/
theorem coord_corr (c : Rate μ (δ / sinh δ)) (rot : ∀ i, Rot (μ i)) (h0 : 0 < h) (d0 : 0 < δ)
    (hd : 2 * δ * tanh (δ / 2) = h ^ 2) {K : ℕ}
    (inv : ∀ i, (ends (ray (E i) (√(Module.finrank ℝ (E i)) * h) K)).Invariant (μ i)) (e : ∀ i, Dir (E i)) {f : ∀ i, E i}
    (hf : ∀ i, ‖f i‖ = 1) (n : ℕ) :
    Tendsto (fun i => Langevin.corr ((μ i).prod (seqL (stdGaussian (E i)))) (fun p => ⟪f i, p.1⟫)
      fun p => ⟪f i, run (Ch (e i) (√(Module.finrank ℝ (E i)) * h) K) p.1 p.2 n⟫) atTop (𝓝 (cos (K * LimitOrbit.angle δ) ^ n)) ∧
    Tendsto (fun i => Langevin.corr ((μ i).prod (seqL (stdGaussian (E i)))) (fun p => ⟪f i, p.1⟫ ^ 2)
      fun p => ⟪f i, run (Ch (e i) (√(Module.finrank ℝ (E i)) * h) K) p.1 p.2 n⟫ ^ 2) atTop
        (𝓝 ((cos (K * LimitOrbit.angle δ) ^ n) ^ 2)) := by
  have R0 : 0 < δ / sinh δ := div_pos d0 (sinh_pos_iff.mpr d0)
  obtain ⟨C, C0, hC⟩ := coord_mom c rot hf 4
  refine lag_corr (a := fun i x => ⟪f i, x⟫) (V := √(δ / sinh δ) ^ 2) (B := C) (fun i => Ch_meas _ _ _)
      (fun i => Ch_stat (e i) (inv i))
    (fun i => by fun_prop) (coord_one c.conc rot h0 d0 hd K e hf) (coord_start c.conc rot e hf) (by positivity) (sq_nonneg _)
        ?_ ?_ n
  · linear_combination √(δ / sinh δ) ^ 2 * sin_sq_add_cos_sq (K * LimitOrbit.angle δ)
  · refine hC.mono fun i hi => le_of_eq_of_le (lintegral_congr fun x => ?_) hi
    rw [Even.pow_abs (by decide)]

/-! ### The range of the theorem -/

/-- **The hypotheses hold** for `h ≤ h₀` and `ϑ₀ ≤ K h ≤ ϑ₁ < π/√2`. -/
theorem range {ϑ₀ ϑ₁ : ℝ} (hϑ : 0 < ϑ₀) (h01 : ϑ₀ ≤ ϑ₁) (hϑ₁ : ϑ₁ * √2 < π) : ∃ h₀, 0 < h₀ ∧ h₀ < 2 ∧
    ∀ (h : ℝ) (K : ℕ), 0 < h → h ≤ h₀ → ϑ₀ ≤ K * h → K * h ≤ ϑ₁ → ∀ δ, 0 < δ → 2 * δ * tanh (δ / 2) = h ^ 2 →
      |cos (K * ra δ)| < 1 ∧ ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
        [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (μ : ∀ i, Measure (E i))
        [∀ i, IsProbabilityMeasure (μ i)], Tendsto (fun i => Module.finrank ℝ (E i)) atTop atTop →
        (∀ i, (ends (ray (E i) (√(Module.finrank ℝ (E i)) * h) K)).Invariant (μ i)) → Rate μ (δ / sinh δ) := by
  obtain ⟨h₀, h00, h08, H⟩ := RadiusHyp.concentration hϑ h01 hϑ₁
  obtain ⟨h₁, h10, A⟩ := angle_range (hϑ.trans_le h01) hϑ₁
  refine ⟨min h₀ h₁, lt_min h00 h10, (min_le_left _ _).trans_lt (by linarith), fun h K h0 hh k0 k1 δ d0 hd => ⟨?_, ?_⟩⟩
  · have K0 : 0 < K := Nat.pos_of_ne_zero fun hK => by rw [hK] at k0; simp at k0; linarith
    obtain ⟨a, b⟩ := A h δ K h0 (hh.trans (min_le_right _ _)) d0 hd K0 k1
    rw [← sq_lt_one_iff_abs_lt_one]
    have s : 0 < sin (K * ra δ) := sin_pos_of_pos_of_lt_pi a b
    nlinarith [sin_sq_add_cos_sq (K * ra δ), pow_pos s 2]
  · intro E _ _ _ _ _ μ _ dim inv
    refine ⟨tendsto_natCast_atTop_atTop.comp dim, fun p => ?_⟩
    obtain ⟨C, C0, D₀, h480, hD⟩ := H p
    refine ⟨C, C0, (dim.eventually_ge_atTop D₀).mono fun i hi => ?_⟩
    have b := hD (E i) hi h K h0 (hh.trans (min_le_left _ _)) k0 k1 (μ i) (inv i) δ d0 hd
    have D0 : (0 : ℝ) < Module.finrank ℝ (E i) := by exact_mod_cast (by omega : 0 < Module.finrank ℝ (E i))
    have w0 : 0 < √(Module.finrank ℝ (E i) : ℝ) := sqrt_pos.mpr D0
    calc ∫⁻ x, ENNReal.ofReal (|fl (E i) (δ / sinh δ) x| ^ p) ∂μ i
        = ENNReal.ofReal (√(Module.finrank ℝ (E i)) ^ p) *
          ∫⁻ x, ENNReal.ofReal (|‖x‖ ^ 2 / Module.finrank ℝ (E i) - δ / sinh δ| ^ p) ∂μ i := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun x => ?_
          rw [fl, abs_mul, abs_of_pos w0, mul_pow, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (√(Module.finrank ℝ (E i)) ^ p) * ENNReal.ofReal (C * (1 / √(Module.finrank ℝ (E i))) ^ p) := by gcongr
      _ = ENNReal.ofReal C := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [mul_left_comm, ← mul_pow, mul_one_div, div_self w0.ne', one_pow, mul_one]

/-- **The autocorrelations of the three observables of `thm:unadjusted`** as `D → ∞`, at every lag `n`. -/
theorem autocorrelations {ϑ₀ ϑ₁ : ℝ} (hϑ : 0 < ϑ₀) (h01 : ϑ₀ ≤ ϑ₁) (hϑ₁ : ϑ₁ * √2 < π) : ∃ h₀, 0 < h₀ ∧
    ∀ (h : ℝ) (K : ℕ), 0 < h → h ≤ h₀ → ϑ₀ ≤ K * h → K * h ≤ ϑ₁ → ∀ δ, 0 < δ → 2 * δ * tanh (δ / 2) = h ^ 2 →
      ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
        [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, Nontrivial (E i)]
        (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)], Tendsto (fun i => Module.finrank ℝ (E i)) atTop atTop →
        (∀ i, Rot (μ i)) → (∀ i, (ends (ray (E i) (√(Module.finrank ℝ (E i)) * h) K)).Invariant (μ i)) →
        ∀ (e : ∀ i, Dir (E i)) (f : ∀ i, E i), (∀ i, ‖f i‖ = 1) → ∀ n : ℕ,
          Tendsto (fun i => Langevin.corr ((μ i).prod (seqL (stdGaussian (E i)))) (fun p => ⟪f i, p.1⟫)
            fun p => ⟪f i, run (Ch (e i) (√(Module.finrank ℝ (E i)) * h) K) p.1 p.2 n⟫) atTop
                (𝓝 (cos (K * LimitOrbit.angle δ) ^ n)) ∧
          Tendsto (fun i => Langevin.corr ((μ i).prod (seqL (stdGaussian (E i)))) (fun p => ⟪f i, p.1⟫ ^ 2)
            fun p => ⟪f i, run (Ch (e i) (√(Module.finrank ℝ (E i)) * h) K) p.1 p.2 n⟫ ^ 2) atTop
              (𝓝 ((cos (K * LimitOrbit.angle δ) ^ 2) ^ n)) ∧
          Tendsto (fun i => Langevin.corr ((μ i).prod (seqL (stdGaussian (E i)))) (fun p => ‖p.1‖ ^ 2)
            fun p => ‖run (Ch (e i) (√(Module.finrank ℝ (E i)) * h) K) p.1 p.2 n‖ ^ 2) atTop (𝓝 (cos (K * ra δ) ^ n)) := by
  obtain ⟨h₀, h00, h2, H⟩ := range hϑ h01 hϑ₁
  refine ⟨h₀, h00, ?_⟩
  intro h K h0 hh k0 k1 δ d0 hd E _ _ _ _ _ _ μ _ dim rot inv e f hf n
  obtain ⟨hK, G⟩ := H h K h0 hh k0 k1 δ d0 hd
  have c := G E μ dim inv
  obtain ⟨a, b⟩ := coord_corr c rot h0 d0 hd inv e hf n
  refine ⟨a, ?_, corr_lim c h0 (hh.trans_lt h2) d0 hd e inv hK n⟩
  rwa [← pow_mul, mul_comm n 2, pow_mul] at b

/-- **Small steps**: the three correlations tend to `cos ϑ`, `cos² ϑ` and `cos (√2 ϑ)`. -/
theorem small_step {ι : Type*} {l : Filter ι} {h δ : ι → ℝ} {K : ι → ℕ} {ϑ : ℝ} (h0 : ∀ i, 0 < h i) (d0 : ∀ i, 0 < δ i)
    (hd : ∀ i, 2 * δ i * tanh (δ i / 2) = h i ^ 2) (hh : Tendsto h l (𝓝 0)) (hK : Tendsto (fun i => K i * h i) l (𝓝 ϑ)) :
    Tendsto (fun i => cos (K i * LimitOrbit.angle (δ i))) l (𝓝 (cos ϑ)) ∧
      Tendsto (fun i => cos (K i * LimitOrbit.angle (δ i)) ^ 2) l (𝓝 (cos ϑ ^ 2)) ∧
      Tendsto (fun i => cos (K i * ra (δ i))) l (𝓝 (cos (√2 * ϑ))) := by
  have a := (continuous_cos.tendsto _).comp (LimitOrbit.angle_limit h0 d0 hd hh hK)
  exact ⟨a, a.pow 2, (continuous_cos.tendsto _).comp (ra_limit h0 d0 hd hh hK)⟩

/-- **Small steps**: the variance of the fluctuation `√D (|x|²/D - R_c)` in the limit `D → ∞` tends to `2`. -/
theorem var_small {ι : Type*} {l : Filter ι} {h δ : ι → ℝ} (h0 : ∀ i, 0 < h i) (d0 : ∀ i, 0 < δ i)
    (hd : ∀ i, 2 * δ i * tanh (δ i / 2) = h i ^ 2) (hh : Tendsto h l (𝓝 0)) :
    Tendsto (fun i => RadiusFluct.Vr (h i) (δ i)) l (𝓝 2) := by
  have dl := delta_lim d0 hd hh
  have sl : Tendsto (fun i => sinh (δ i) / δ i) l (𝓝 1) := by
    have hw : Tendsto δ l (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨dl, .of_forall fun i => (d0 i).ne'⟩
    have := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sinh 0)).comp hw
    rw [cosh_zero] at this
    exact this.congr fun i => by simp [slope_def_field]
  have rl := sl.inv₀ one_ne_zero
  have := (sb_limit h0 d0 hd hh dl).mul rl
  rw [inv_one, mul_one] at this
  refine this.congr fun i => ?_
  rw [RadiusFluct.Vr, mul_pow, sq_sqrt (div_pos (d0 i) (sinh_pos_iff.mpr (d0 i))).le, inv_div]

end RTS.RadiusLag
