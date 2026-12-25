import RTS.HighDim.ExactGradients.ObservableAutocorrelations
import RTS.HighDim.ExactGradients.LimitMapDerivative
import RTS.HighDim.ExactGradients.RefreshedCoordinates
import RTS.HighDim.ExactGradients.CleanRadiusStatement

/-!
# Fluctuations of the radius of the refreshed chain (paper: `thm:limit-chain`(iv), `thm:unadjusted`)

`fl R x = √D (|x|²/D - R)` is the fluctuation of the squared radius. Let `μ_i` be stationary laws of the refreshed DKD chain
with exact gradients on `N(0, I)` in dimension `D_i → ∞` whose fluctuations have bounded moments (`Rate`, supplied by
`RadiusHyp.concentration`). With `cos α = 1 + κ(δ)` and `β̂² = -h² (2 + κ)/κ`:

* `one_step`: `fl(x') = cos (K α) fl(x) + β̂ sin (K α) √R_c w + o(1)` in probability, where `w ∼ N(0, 1)` given `x`.
* `process`: the process of the fluctuations converges in all finite-dimensional laws to the stationary autoregression with
  correlation `cos (K α)` and variance `β̂² R_c`.
* `corr_lim`: the autocorrelation of `|x|²` at lag `n` tends to `cos (K α)^n`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusFluct

open Sampler RadialChain RadiusStep RadiusChain RadiusExact RadiusPolar RadiusMean RadiusTraj RadiusLimit RadiusGauss CoordProb
  CoordPath
  CoordWeak ProductStart RadiusProcess RadiusPair RadiusJac
open RadiusCoord (Ch Ch_meas Ch_stat dir_prod scale_small map_fst map_snd snd_norm snd_ne)

/-- **First order expansion in probability.** -/
theorem frechet_small {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {L : X →L[ℝ] Y}
        {x₀ : X}
    (hf : HasFDerivAt f L x₀) {d : ι → ℝ} (hd : Tendsto d l atTop) {ξ : ∀ i, Ω i → X} (ht : Tight l P fun i ω => d i • ξ i ω) :
    Small l P fun i ω => d i • (f (x₀ + ξ i ω) - f x₀ - L (ξ i ω)) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨M, M0, hM⟩ := ht η hη
  have c0 : 0 < ε / (2 * M) := by positivity
  have o := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf).def c0
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.eventually_nhds_iff.mp o
  filter_upwards [hM, hd.eventually_gt_atTop (M / ρ), hd.eventually_gt_atTop 0] with i h1 h2 h3
  refine (mono_set (P i) fun ω hω => ?_).trans h1
  by_contra hc
  rw [not_le, norm_smul, Real.norm_of_nonneg h3.le] at hc
  have a1 : ‖ξ i ω‖ < ρ := by
    have : d i * ‖ξ i ω‖ < d i * ρ := hc.trans ((div_lt_iff₀ ρ0).mp h2)
    exact lt_of_mul_lt_mul_left this h3.le
  have a2 := hρ (y := ξ i ω) (by rwa [dist_zero_right])
  rw [norm_smul, Real.norm_of_nonneg h3.le] at hω
  have a3 : d i * ‖f (x₀ + ξ i ω) - f x₀ - L (ξ i ω)‖ ≤ ε / (2 * M) * (d i * ‖ξ i ω‖) := by
    calc d i * ‖f (x₀ + ξ i ω) - f x₀ - L (ξ i ω)‖ ≤ d i * (ε / (2 * M) * ‖ξ i ω‖) := mul_le_mul_of_nonneg_left a2 h3.le
      _ = _ := by ring
  have a4 : ε / (2 * M) * (d i * ‖ξ i ω‖) ≤ ε / (2 * M) * M := mul_le_mul_of_nonneg_left hc.le c0.le
  have a5 : ε / (2 * M) * M = ε / 2 := by field_simp
  linarith

/-- The fluctuation of the squared radius. -/
noncomputable def fl (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (R : ℝ) (x : V) : ℝ :=
  √(Module.finrank ℝ V) * (‖x‖ ^ 2 / Module.finrank ℝ V - R)

/-- The noise of one trajectory: the component of `ζ` along `x`. -/
noncomputable def w {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : Dir V) (z : V × V) : ℝ :=
    ⟪(dir e z.1 : V), z.2⟫

section single

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem fl_meas (R : ℝ) : Measurable (fl V R) := by unfold fl; fun_prop

theorem w_meas (e : Dir V) : Measurable (w e) := by
  have m : Measurable fun z : V × V => (dir e z.1 : V) := measurable_subtype_coe.comp ((dir_meas e).comp measurable_fst)
  unfold w
  fun_prop

/-- Given `x` the noise is standard normal. -/
theorem w_law (e : Dir V) (x : V) : (stdGaussian V).map (fun ζ => w e (x, ζ)) = gaussianReal 0 1 :=
  NoiseMoments.law_inner (norm_dir (dir e x))

end single

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, Nontrivial (E i)] {μ : ∀ i, Measure (E i)}
  [∀ i, IsProbabilityMeasure (μ i)] {R h δ : ℝ}

/-- The dimensions tend to infinity and the fluctuations of the squared radii have bounded moments. -/
structure Rate (μ : ∀ i, Measure (E i)) (R : ℝ) : Prop where
  dim : Tendsto (fun i => (Module.finrank ℝ (E i) : ℝ)) atTop atTop
  mom : ∀ p : ℕ, ∃ C, 0 ≤ C ∧ ∀ᶠ i in atTop, ∫⁻ x, ENNReal.ofReal (|fl (E i) R x| ^ p) ∂μ i ≤ ENNReal.ofReal C

theorem root_lim (dim : Tendsto (fun i => (Module.finrank ℝ (E i) : ℝ)) atTop atTop) :
    Tendsto (fun i => √(Module.finrank ℝ (E i) : ℝ)) atTop atTop := tendsto_sqrt_atTop.comp dim

omit [∀ i, IsProbabilityMeasure (μ i)] [∀ i, Nontrivial (E i)] in
theorem fl_tight [∀ i, IsProbabilityMeasure (μ i)] (c : Rate μ R) : Tight atTop μ fun i x => fl (E i) R x := by
  obtain ⟨C, C0, hC⟩ := c.mom 2
  exact tight_of_lintegral (B := ENNReal.ofReal C) ENNReal.ofReal_ne_top (fun i => (fl_meas R).norm.aemeasurable)
    (hC.mono fun i hi => by simpa only [Real.norm_eq_abs] using hi)

theorem Rate.conc (c : Rate μ R) : Conc μ R := by
  refine ⟨c.dim, ?_⟩
  have s : Small atTop μ fun i _ => (√(Module.finrank ℝ (E i) : ℝ))⁻¹ := small_det (tendsto_inv_atTop_zero.comp (root_lim c.dim))
  refine (s.mul_tight (fl_tight c)).of_le (.of_forall fun i x => le_of_eq ?_)
  have : √(Module.finrank ℝ (E i) : ℝ) ≠ 0 := (sqrt_pos.mpr (by linarith [dim_pos (E i)])).ne'
  congr 1
  rw [fl]; field_simp

theorem w_tight (e : ∀ i, Dir (E i)) : Tight atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z => w (e i) z := by
  refine tight_of_lintegral (B := ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂gaussianReal 0 1) ?_
      (fun i => (w_meas (e i)).norm.aemeasurable)
    (.of_forall fun i => ?_)
  · have I : Integrable (fun y : ℝ => ‖y‖ ^ 2) (gaussianReal 0 1) := by
      simpa using HMCLimit.integrable_pow 2
    rw [← ofReal_integral_eq_lintegral_ofReal I (.of_forall fun y => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  · rw [lintegral_prod (fun z => ENNReal.ofReal (‖w (e i) z‖ ^ 2)) ((w_meas (e i)).norm.pow_const 2).ennreal_ofReal.aemeasurable]
    refine le_of_eq ?_
    have q : ∀ x : E i, ∫⁻ ζ, ENNReal.ofReal (‖w (e i) (x, ζ)‖ ^ 2) ∂stdGaussian (E i) =
        ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂gaussianReal 0 1 := fun x => by
      rw [← w_law (e i) x]
      exact (lintegral_map (f := fun y : ℝ => ENNReal.ofReal (‖y‖ ^ 2))
          (by fun_prop) ((w_meas (e i)).comp measurable_prodMk_left)).symm
    simp only [q, lintegral_const, measure_univ, mul_one]

theorem fst_fl (c : Rate μ R) : Tight atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z => fl (E i) R z.1 :=
  Tight.comp (P := fun i => (μ i).prod (stdGaussian (E i))) (T := fun i => (Prod.fst : E i × E i → E i)) (fl_tight c)
    (fun i => measurable_fst) (.of_forall (map_fst μ))

/-- `√D (h° - h) → 0`. -/
theorem step_lim {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) (h0 : 0 < h) : Tendsto (fun i => √(d i) * (hs (d i) h - h)) atTop
    (𝓝 0) := by
  have lim : Tendsto (fun i => h * (√(d i))⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hd)).const_mul h
    rwa [mul_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · filter_upwards [hd.eventually_ge_atTop 2] with i hi
    have v0 : 0 < √(d i - 1) := sqrt_pos.mpr (by linarith)
    have : h ≤ hs (d i) h := by
      rw [hs, le_div_iff₀ v0, mul_comm]
      exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt (by linarith)) h0.le
    exact mul_nonneg (sqrt_nonneg _) (by linarith)
  · filter_upwards [hd.eventually_ge_atTop 2] with i hi
    have w0 : 0 < √(d i) := sqrt_pos.mpr (by linarith)
    have v0 : 0 < √(d i - 1) := sqrt_pos.mpr (by linarith)
    have ws : √(d i) ^ 2 = d i := sq_sqrt (by linarith)
    have vs : √(d i - 1) ^ 2 = d i - 1 := sq_sqrt (by linarith)
    rw [hs]
    generalize √(d i) = a at *
    generalize √(d i - 1) = b at *
    have e1 : a ^ 2 = b ^ 2 + 1 := by rw [ws, vs]; ring
    have ba : b ≤ a := le_of_sq_le_sq (by linarith) w0.le
    have b1 : 1 ≤ b ^ 2 := by rw [vs]; linarith
    have e2 : a * (a * h / b - h) = h * (a * (a - b) / b) := by field_simp
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    rw [div_le_iff₀ v0, inv_mul_eq_div, le_div_iff₀ w0]
    -- `a² (a - b) ≤ b`
    have e3 : (a - b) * (a + b) = 1 := by linear_combination e1
    have e4 : a * (a - b) * a * (a + b) = a ^ 2 := by linear_combination a ^ 2 * e3
    have e5 : a ^ 2 ≤ b * (a + b) := by nlinarith
    have e6 : a * (a - b) * a * (a + b) ≤ b * (a + b) := by rw [e4]; exact e5
    exact le_of_mul_le_mul_right e6 (by positivity)

theorem rad_shift {D : ℝ} (hD : 2 ≤ D) (N R : ℝ) : √D * (N / (D - 1) - R) = √D * (N / D - R) + N / (D - 1) * (√D)⁻¹ := by
  have w0 : 0 < √D := sqrt_pos.mpr (by linarith)
  have ws : √D ^ 2 = D := sq_sqrt (by linarith)
  have v0 : D - 1 ≠ 0 := by linarith
  have e1 : (√D)⁻¹ = √D / D := by rw [eq_div_iff (by linarith), inv_mul_eq_div, div_sqrt]
  rw [e1]
  have : D ≠ 0 := by linarith
  field_simp; ring

/-- The component of the refreshed direction along `x`. -/
theorem inner_dir {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : Dir V) (x : V) {ζ : V} (hζ : ζ ≠ 0) :
    ⟪x, (dir e ζ : V)⟫ = ‖x‖ * ‖ζ‖⁻¹ * w e (x, ζ) := by
  rw [dir_of e hζ, real_inner_smul_right, w]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [dir_of e hx, real_inner_smul_left]
    have : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    field_simp

/-- `√D ((h°, R°, Q°) - (h, R, 0))` is `(0, fl(x), √R w)` up to a small error. -/
theorem start_exp (c : Rate μ R) (h0 : 0 < h) (e : ∀ i, Dir (E i)) :
    Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z =>
      √(Module.finrank ℝ (E i)) • ((hs (Module.finrank ℝ (E i)) h, sc (Module.finrank ℝ (E i) - 1) (z.1, dir (e i) z.2))
          - (h, (R, (0 : ℝ)))) -
        ((0 : ℝ), (fl (E i) R z.1, √R * w (e i) z)) := by
  have r1 := RadiusCoord.fst_rad c.conc
  have r2 : Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z => ‖z.2‖ ^ 2 / Module.finrank ℝ (E i) - 1 :=
      snd_norm c.dim
  have r3 : Tight atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z => rad (Module.finrank ℝ (E i) - 1) z.1 := by
    have := (rad_small c.conc).comp (P := fun i => (μ i).prod (stdGaussian (E i))) (T := fun i z => (z.1, dir (e i) z.2))
      (fun i => measurable_fst.prodMk ((dir_meas (e i)).comp measurable_snd)) (.of_forall fun i => dir_prod (e i) (μ i))
    exact small_tight this
  have inv : Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i _ => (√(Module.finrank ℝ (E i) : ℝ))⁻¹ :=
    small_det (tendsto_inv_atTop_zero.comp (root_lim c.dim))
  have b2 := r3.mul_small inv
  have b1 : Small atTop (fun i => (μ i).prod (stdGaussian (E i)))
      fun i _ => √(Module.finrank ℝ (E i) : ℝ) * (hs (Module.finrank ℝ (E i)) h - h) := small_det (step_lim c.dim h0)
  have q : Small atTop (fun i => (μ i).prod (stdGaussian (E i)))
      fun i _ => √(Module.finrank ℝ (E i) : ℝ) / √((Module.finrank ℝ (E i) : ℝ) - 1) - 1 := by
    refine small_det ?_
    have := ((continuous_sqrt.tendsto 1).comp (ratio_lim c.dim)).sub_const 1
    rw [sqrt_one, sub_self] at this
    refine this.congr' ((c.dim.eventually_ge_atTop 2).mono fun i hi => ?_)
    simp only [Function.comp_apply]
    rw [sqrt_div (by linarith)]
  have s : Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z => ‖z.1‖ * ‖z.2‖⁻¹ - √R :=
    scale_small (P := fun i => (μ i).prod (stdGaussian (E i))) (c := fun i z => ‖z.1‖) (a := R) (fun i z => norm_nonneg _) r1 r2
  have b3 := (small_mul_limits q s).mul_tight (w_tight (μ := μ) e)
  refine small_congr (small_prod b1 (small_prod b2 b3)) ((c.dim.eventually_ge_atTop 2).mono fun i hi => ?_)
  filter_upwards [snd_ne (μ := μ) i] with z hz
  have s0 : 0 < √((Module.finrank ℝ (E i) : ℝ) - 1) := sqrt_pos.mpr (by linarith)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul, sub_zero]
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, sc]
    rw [rad_shift hi, fl, rad]; ring
  · simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul, sc, sub_zero]
    rw [inner_dir (e i) z.1 hz]
    simp only [one_mul]
    field_simp

/-- A continuous linear image of a small family. -/
theorem clm_small {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y)
        {ξ : ∀ i, Ω i → X}
    (h : Small l P ξ) : Small l P fun i ω => L (ξ i ω) :=
  ((small_norm.mpr h).const_mul ‖L‖).of_le (.of_forall fun i ω => by
    rw [norm_mul, norm_norm, norm_norm]; exact L.le_opNorm _)

/-- **One trajectory**: the fluctuation of the squared radius makes a step of an autoregression. -/
theorem one_step (c : Rate μ (δ / sinh δ)) (h0 : 0 < h) (h2 : h < 2) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) (K : ℕ)
    (e : ∀ i, Dir (E i)) :
    Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z =>
      fl (E i) (δ / sinh δ) (Ch (e i) (√(Module.finrank ℝ (E i)) * h) K z) -
        (cos (K * ra δ) * fl (E i) (δ / sinh δ) z.1 + sb h δ * sin (K * ra δ) * (√(δ / sinh δ) * w (e i) z)) := by
  have R0 : 0 < δ / sinh δ := div_pos d0 (sinh_pos_iff.mpr d0)
  obtain ⟨R, hR⟩ : ∃ R, R = δ / sinh δ := ⟨_, rfl⟩
  have fix : FF h 0 (R, 0) = (R, 0) := by rw [hR]; exact fix_Rc h0 d0 hd
  obtain ⟨v, hv⟩ := iter_deriv h0 d0 hd K
  rw [← hR] at c R0 hv ⊢
  have a := start_exp c h0 e
  have t0 : Tight atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z =>
      ((0 : ℝ), (fl (E i) R z.1, √R * w (e i) z)) := by
    refine ((tight_norm.mpr (fst_fl c)).add (tight_norm.mpr ((w_tight (μ := μ) e).const_mul √R))).of_le
        (.of_forall fun i z => ?_)
    rw [Prod.norm_mk, Prod.norm_mk, norm_zero, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    refine max_le (by positivity) (max_le ?_ ?_) <;> linarith [norm_nonneg (fl (E i) R z.1), norm_nonneg (√R * w (e i) z)]
  have t1 := (a.tight.add t0)
  simp only [sub_add_cancel] at t1
  have f1 := frechet_small hv (root_lim c.dim) t1
  have f2 := clm_small (lift v (Jc h δ ^ K)) a
  -- the error of the scaled scalars after the trajectory
  have f3 := f1.add f2
  have o := (orbit_small c.conc h0 R0.le fix K).comp (P := fun i => (μ i).prod (stdGaussian (E i)))
    (T := fun i z => (z.1, dir (e i) z.2)) (fun i => measurable_fst.prodMk ((dir_meas (e i)).comp measurable_snd))
    (.of_forall fun i => dir_prod (e i) (μ i))
  have o1 : Tight atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z =>
      (sc (Module.finrank ℝ (E i) - 1) (ray (E i) (√(Module.finrank ℝ (E i)) * h) K (z.1, dir (e i) z.2))).1 := by
    refine small_tight (x := R) (o.of_le (.of_forall fun i z => ?_))
    exact norm_fst_le (sc (Module.finrank ℝ (E i) - 1) (ray (E i) (√(Module.finrank ℝ (E i)) * h) K (z.1, dir (e i) z.2))
        - (R, (0 : ℝ)))
  have inv : Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i _ => (√(Module.finrank ℝ (E i) : ℝ))⁻¹ :=
    small_det (tendsto_inv_atTop_zero.comp (root_lim c.dim))
  have f4 : Small atTop (fun i => (μ i).prod (stdGaussian (E i))) _ := f3.of_le (.of_forall fun i z => norm_fst_le _)
  refine (f4.sub (o1.mul_small inv)).of_le ((c.dim.eventually_ge_atTop 2).mono fun i hi z => le_of_eq ?_)
  have s0 : (0 : ℝ) < Module.finrank ℝ (E i) - 1 := by linarith
  have r := sc_ray (E := E i) rfl s0 (hs_pos hi h0) K (z.1, dir (e i) z.2)
  rw [hs_mul hi h] at r
  congr 1
  obtain ⟨y, hy⟩ : ∃ y : ℝ × ℝ, y = (fl (E i) R z.1, √R * w (e i) z) := ⟨_, rfl⟩
  have pw : ((Jc h δ ^ K) y).1 = cos (K * ra δ) * fl (E i) R z.1 + sb h δ * sin (K * ra δ) * (√R * w (e i) z) := by
    rw [hy, pow_apply h0 d0 hd h2]
  rw [← pw, ← hy]
  simp only [Function.iterate_fixed fix, add_sub_cancel]
  have lin : ∀ (b : ℝ) (ξ : ℝ × (ℝ × ℝ)), lift v (Jc h δ ^ K) (b • ξ - ((0 : ℝ), y)) =
      b • lift v (Jc h δ ^ K) ξ - (Jc h δ ^ K) y :=
    fun b ξ => by rw [map_sub, map_smul, lift_apply v _ ((0 : ℝ), y), zero_smul, zero_add]
  rw [← r, lin]
  simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
  have fx : fl (E i) R (Ch (e i) (√(Module.finrank ℝ (E i)) * h) K z) =
      √(Module.finrank ℝ (E i)) * ((sc (Module.finrank ℝ (E i) - 1)
          (ray (E i) (√(Module.finrank ℝ (E i)) * h) K (z.1, dir (e i) z.2))).1 - R) -
        (sc (Module.finrank ℝ (E i) - 1) (ray (E i) (√(Module.finrank ℝ (E i)) * h) K (z.1, dir (e i) z.2))).1
            * (√(Module.finrank ℝ (E i)))⁻¹ := by
    simp only [sc, Ch]
    rw [rad_shift hi, fl]; ring
  rw [fx]; ring

/-! ### The limit of the process -/

theorem cf_scaled (b u : ℝ) : ∫ y, ch u (b * y) ∂gaussianReal 0 1 = charFun (gl (b ^ 2)) u := by
  have e : ∀ y : ℝ, ch u (b * y) = ch (b * u) y := fun y => by rw [ch_real, ch_real]; congr 3; ring
  have g1 : gaussianReal 0 1 = gl 1 := by rw [gl, Real.toNNReal_one]
  simp only [e]
  rw [← cf_eq, g1, gl_cf zero_le_one, gl_cf (sq_nonneg b)]
  congr 2; ring

/-- The limit of the variance of `fl`. -/
noncomputable def Vr (h δ : ℝ) : ℝ := (sb h δ * √(δ / sinh δ)) ^ 2

/-- The noise of the limit process. -/
noncomputable def br (h δ : ℝ) (K : ℕ) : ℝ := (sb h δ * sin (K * ra δ) * √(δ / sinh δ)) ^ 2

theorem Vr_eq (h δ : ℝ) (K : ℕ) : cos (K * ra δ) ^ 2 * Vr h δ + br h δ K = Vr h δ := by
  unfold Vr br
  linear_combination (sb h δ * √(δ / sinh δ)) ^ 2 * sin_sq_add_cos_sq (K * ra δ)

theorem Vr_pos (h0 : 0 < h) (h2 : h < 2) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) : 0 < Vr h δ := by
  have := sb_pos h0 d0 hd h2
  have : 0 < √(δ / sinh δ) := sqrt_pos.mpr (div_pos d0 (sinh_pos_iff.mpr d0))
  unfold Vr; positivity

theorem one (c : Rate μ (δ / sinh δ)) (h0 : 0 < h) (h2 : h < 2) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) (K : ℕ)
    (e : ∀ i, Dir (E i)) :
    One (fun i => Ch (e i) (√(Module.finrank ℝ (E i)) * h) K) (fun i => stdGaussian (E i)) μ (fun i => fl (E i) (δ / sinh δ))
      (mulL (cos (K * ra δ))) (gl (br h δ K)) := by
  refine one_of_small (θ := fun i p => sb h δ * sin (K * ra δ) * (√(δ / sinh δ) * w (e i) p))
      (χ := fun _ u => charFun (gl (br h δ K)) u)
    (fun i => Ch_meas _ _ _) (fun i => fl_meas _) (fun i => ((w_meas (e i)).const_mul _).const_mul _) ?_ (fun i x u => ?_)
    fun u => tendsto_const_nhds
  · simp only [mulL_apply]
    exact one_step c h0 h2 d0 hd K e
  · have m : Measurable fun ζ : E i => w (e i) (x, ζ) := (w_meas (e i)).comp measurable_prodMk_left
    have k := integral_map (μ := stdGaussian (E i)) (f := fun y : ℝ => ch u (sb h δ * sin (K * ra δ) * √(δ / sinh δ) * y))
        m.aemeasurable
      (((ch_cont u).comp (by fun_prop)).measurable.aestronglyMeasurable)
    rw [w_law, cf_scaled] at k
    rw [br, k]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    simp only [mul_assoc]

/-- The law of `fl` in the limit. -/
theorem start_lim (c : Rate μ (δ / sinh δ)) (h0 : 0 < h) (h2 : h < 2) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) {K : ℕ}
    (e : ∀ i, Dir (E i)) (inv : ∀ i, (ends (ray (E i) (√(Module.finrank ℝ (E i)) * h) K)).Invariant (μ i))
    (hK : |cos (K * ra δ)| < 1) (u : ℝ) :
    Tendsto (fun i => ∫ x, ch u (fl (E i) (δ / sinh δ) x) ∂μ i) atTop (𝓝 (charFun (gl (Vr h δ)) u)) :=
  start (fun i => Ch_meas _ _ _) (fun i => Ch_stat (e i) (inv i)) (fun i => fl_meas _) (one c h0 h2 d0 hd K e)
    (gl_stat (Vr_pos h0 h2 d0 hd).le (sq_nonneg _) (Vr_eq h δ K)) (mulL_stable hK) (fl_tight c) u

/-- **The process of the fluctuations** converges to the stationary autoregression with correlation `cos (K α)` and variance
`Vr = β̂² R_c`. -/
theorem process (c : Rate μ (δ / sinh δ)) (h0 : 0 < h) (h2 : h < 2) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) {K : ℕ}
    (e : ∀ i, Dir (E i)) (inv : ∀ i, (ends (ray (E i) (√(Module.finrank ℝ (E i)) * h) K)).Invariant (μ i))
    (hK : |cos (K * ra δ)| < 1) (n : ℕ) :
    Tendsto (fun i => fdd (Ch_meas (e i) (√(Module.finrank ℝ (E i)) * h) K) (fl_meas (δ / sinh δ)) (stdGaussian (E i)) (μ i) n)
        atTop
      (𝓝 (fdd (G_meas (mulL (cos (K * ra δ)))) measurable_id (gl (br h δ K)) (gl (Vr h δ)) n)) :=
  RadiusProcess.process (fun i => Ch_meas _ _ _) (fun i => Ch_stat (e i) (inv i)) (fun i => fl_meas _) (one c h0 h2 d0 hd K e)
    (start_lim c h0 h2 d0 hd e inv hK) n

/-- Correlations do not change under affine maps. -/
theorem corr_affine {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q] {X Y : Ξ → ℝ} (hX : Integrable X Q)
    (hY : Integrable Y Q) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Langevin.corr Q (fun ω => a * X ω + b) (fun ω => a * Y ω + b) = Langevin.corr Q X Y := by
  have hX' : Integrable (fun ω => a * X ω) Q := hX.const_mul a
  have hY' : Integrable (fun ω => a * Y ω) Q := hY.const_mul a
  rw [Langevin.corr, Langevin.corr, covariance_add_const_left hX', covariance_add_const_right hY', covariance_const_mul_left,
    covariance_const_mul_right, variance_add_const hX'.aestronglyMeasurable, variance_add_const hY'.aestronglyMeasurable,
    variance_const_mul, variance_const_mul, show a ^ 2 * Var[X; Q] * (a ^ 2 * Var[Y; Q]) =
        (a * a) ^ 2 * (Var[X; Q] * Var[Y; Q]) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), ← mul_assoc, mul_div_mul_left _ _ (by positivity)]

/-- **The autocorrelations of `|x|²`** at the ends of the trajectories tend to `cos (K α)^n`. -/
theorem corr_lim (c : Rate μ (δ / sinh δ)) (h0 : 0 < h) (h2 : h < 2) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) {K : ℕ}
    (e : ∀ i, Dir (E i)) (inv : ∀ i, (ends (ray (E i) (√(Module.finrank ℝ (E i)) * h) K)).Invariant (μ i))
    (hK : |cos (K * ra δ)| < 1) (n : ℕ) :
    Tendsto (fun i => Langevin.corr ((μ i).prod (seqL (stdGaussian (E i)))) (fun p => ‖p.1‖ ^ 2)
      fun p => ‖run (Ch (e i) (√(Module.finrank ℝ (E i)) * h) K) p.1 p.2 n‖ ^ 2) atTop (𝓝 (cos (K * ra δ) ^ n)) := by
  obtain ⟨C8, C80, h8⟩ := c.mom 8
  obtain ⟨C1, C10, h1⟩ := c.mom 1
  have m8 : ∀ᶠ i in atTop, ∫⁻ x, ENNReal.ofReal (fl (E i) (δ / sinh δ) x ^ 8) ∂μ i ≤ ENNReal.ofReal C8 := h8.mono fun i hi => by
    refine le_of_eq_of_le (lintegral_congr fun x => ?_) hi
    rw [Even.pow_abs (by decide)]
  have lim := (lag_corr (fun i => Ch_meas _ _ _) (fun i => Ch_stat (e i) (inv i)) (fun i => fl_meas _) (one c h0 h2 d0 hd K e)
    (start_lim c h0 h2 d0 hd e inv hK) (Vr_pos h0 h2 d0 hd) (sq_nonneg _) (Vr_eq h δ K) m8 n).1
  refine lim.congr' (h1.mono fun i hi => ?_)
  have D0 : (0 : ℝ) < Module.finrank ℝ (E i) := by linarith [dim_pos (E i)]
  have w0 : 0 < √(Module.finrank ℝ (E i) : ℝ) := sqrt_pos.mpr D0
  have ws : √(Module.finrank ℝ (E i) : ℝ) ^ 2 = Module.finrank ℝ (E i) := sq_sqrt D0.le
  have I : Integrable (fl (E i) (δ / sinh δ)) (μ i) := by
    refine ⟨(fl_meas _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) (hi.trans_lt ENNReal.ofReal_lt_top)
    rw [pow_one, Real.norm_eq_abs]
  have mr := measurable_run (Ch_meas (e i) (√(Module.finrank ℝ (E i)) * h) K) n
  have I1 : Integrable (fun p : E i × (ℕ → E i) => fl (E i) (δ / sinh δ) p.1) ((μ i).prod (seqL (stdGaussian (E i)))) :=
    I.comp_fst _
  have I2 : Integrable (fun p : E i × (ℕ → E i) => fl (E i) (δ / sinh δ)
      (run (Ch (e i) (√(Module.finrank ℝ (E i)) * h) K) p.1 p.2 n))
      ((μ i).prod (seqL (stdGaussian (E i)))) := by
    have k := run_marg (Ch_meas (e i) (√(Module.finrank ℝ (E i)) * h) K) (Ch_stat (e i) (inv i)) n
    rw [← k] at I
    exact I.comp_measurable mr
  have sq_eq : ∀ x : E i, ‖x‖ ^ 2 = √(Module.finrank ℝ (E i)) * fl (E i) (δ / sinh δ) x + Module.finrank ℝ (E i)
      * (δ / sinh δ) := fun x => by
    rw [fl, ← mul_assoc, ← sq, ws]; field_simp; ring
  simp only [sq_eq]
  exact (corr_affine I1 I2 w0 _).symm

end RTS.RadiusFluct
