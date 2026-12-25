import RTS.Dynamics.Flow.BouguerInvariant
import RTS.Basics.Analysis.PartialDerivatives
import RTS.Basics.Gaussian.ReferenceSamplerLaws
import RTS.Dynamics.PolarGaussian.GaussianPolarStart

/-!
# The radial frequency (paper: `prop:radial-freq`)
-/

open Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.RadialFreq

variable {c : ℝ}

/-- `prop:radial-freq`: the partial derivatives of the reduced field `(2q, 1 - c (R - q²))` at the
circular orbit `(1/c, 0)`. -/
theorem linearization (hc : c ≠ 0) :
    D2 (fun z => 2 * z.2) 0 2 (1 / c, 0) ∧ D2 (fun z => 1 - c * (z.1 - z.2 ^ 2)) (-c) 0 (1 / c, 0) := by
  constructor
  · exact ((D2.const 2).mul D2.snd).cg (by simp) (by simp)
  · have h2 : D2 (fun z => z.2 ^ 2) 0 0 (1 / c, 0) :=
      (D2.comp (f := fun w => w.2) (φ := fun x => x ^ 2) (hasDerivAt_pow 2 _) D2.snd).cg (by simp) (by simp)
    exact ((D2.const 1).sub ((D2.const c).mul (D2.fst.sub h2))).cg (by simp) (by simp)

/-- The field vanishes at the circular orbit. -/
theorem equilibrium (hc : c ≠ 0) : 2 * (0:ℝ) = 0 ∧ 1 - c * (1 / c - 0 ^ 2) = 0 := by
  constructor
  · norm_num
  · field_simp; norm_num

/-- `prop:radial-freq`: the matrix of the linearization squares to `-2c`, so its solutions oscillate
at the frequency `√(2c)`. With `c = 1/(D-1)` this is `√(2/(D-1))`. -/
theorem frequency (c : ℝ) : (!![0, 2; -c, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = (-(2 * c)) • 1 := by
  rw [sq, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- Every solution of the linearized equations has the frequency `√(2c)`. -/
theorem solution (hc : 0 < c) {y p : ℝ → ℝ} (hy : ∀ t, HasDerivAt y (2 * p t) t)
    (hp : ∀ t, HasDerivAt p (-c * y t) t) (t : ℝ) :
    y t = y 0 * cos (√(2 * c) * t) + 2 * p 0 / √(2 * c) * sin (√(2 * c) * t) := by
  set w := √(2 * c)
  have w2 : w ^ 2 = 2 * c := sq_sqrt (by linarith)
  have w0 : w ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
  -- two conserved combinations
  have lin : ∀ t, HasDerivAt (fun t => w * t) w t := fun t => by
    simpa using (hasDerivAt_id' t).const_mul w
  have dc : ∀ t, HasDerivAt (fun t => cos (w * t)) (-(w * sin (w * t))) t := fun t =>
    ((hasDerivAt_cos _).comp t (lin t)).congr_deriv (by ring)
  have ds : ∀ t, HasDerivAt (fun t => sin (w * t)) (w * cos (w * t)) t := fun t =>
    ((hasDerivAt_sin _).comp t (lin t)).congr_deriv (by ring)
  have a : ∀ t, HasDerivAt (fun t => y t * cos (w * t) - 2 * p t / w * sin (w * t)) 0 t := fun t => by
    refine (((hy t).mul (dc t)).sub ((((hp t).const_mul 2).div_const w).mul (ds t))).congr_deriv ?_
    field_simp; linear_combination (-(y t) * sin (w * t)) * w2
  have b : ∀ t, HasDerivAt (fun t => y t * sin (w * t) + 2 * p t / w * cos (w * t)) 0 t := fun t => by
    refine (((hy t).mul (ds t)).add ((((hp t).const_mul 2).div_const w).mul (dc t))).congr_deriv ?_
    field_simp; linear_combination (y t * cos (w * t)) * w2
  have a' := is_const_of_deriv_eq_zero (fun t => (a t).differentiableAt) (fun t => (a t).deriv) t 0
  have b' := is_const_of_deriv_eq_zero (fun t => (b t).differentiableAt) (fun t => (b t).deriv) t 0
  simp only [mul_zero, cos_zero, sin_zero, mul_one, sub_zero, add_zero, zero_add] at a' b'
  have hsc := sin_sq_add_cos_sq (w * t)
  linear_combination cos (w * t) * a' + sin (w * t) * b' - y t * hsc

section circle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `prop:radial-freq`: the circular orbit of radius `1/√c` is a ray of the standard normal
(`g r = r / 2`) and turns at the rate `√c`. With `c = 1/(D-1)` this is `1/√(D-1)`. -/
theorem circular_orbit (hc : 0 < c) {e f : E} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫ = 0) :
    RadialRay c (fun r => r / 2) (fun _ => 1 / 2)
      (fun t => (1 / √c) • (cos (√c * t) • e + sin (√c * t) • f))
      (fun t => -(sin (√c * t)) • e + cos (√c * t) • f) := by
  set w := √c
  have w0 : w ≠ 0 := (sqrt_pos.mpr hc).ne'
  have w2 : w ^ 2 = c := sq_sqrt hc.le
  have ee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have ff : ⟪f, f⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hf]; norm_num
  have fe : ⟪f, e⟫ = 0 := by rw [real_inner_comm, hef]
  have lin : ∀ t, HasDerivAt (fun t => w * t) w t := fun t => by
    simpa using (hasDerivAt_id' t).const_mul w
  have dc : ∀ t, HasDerivAt (fun t => cos (w * t)) (-(w * sin (w * t))) t := fun t =>
    ((hasDerivAt_cos _).comp t (lin t)).congr_deriv (by ring)
  have ds : ∀ t, HasDerivAt (fun t => sin (w * t)) (w * cos (w * t)) t := fun t =>
    ((hasDerivAt_sin _).comp t (lin t)).congr_deriv (by ring)
  refine ⟨fun r => by simpa using (hasDerivAt_id' r).div_const 2, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · refine ((((dc t).smul_const e).add ((ds t).smul_const f)).const_smul (1 / w)).congr_deriv ?_
    match_scalars <;> field_simp
  · have hq : ⟪(1 / w) • (cos (w * t) • e + sin (w * t) • f), -(sin (w * t)) • e + cos (w * t) • f⟫ = 0 := by
      simp only [inner_smul_left, inner_add_left, inner_add_right, inner_smul_right, ee, ff, hef, fe,
        RCLike.conj_to_real]
      ring
    refine ((((ds t).neg.smul_const e)).add ((dc t).smul_const f)).congr_deriv ?_
    rw [hq, ← w2]
    match_scalars <;> field_simp <;> ring
  · have : ‖-(sin (w * t)) • e + cos (w * t) • f‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, ee, ff, hef, fe,
        RCLike.conj_to_real]
      linear_combination sin_sq_add_cos_sq (w * t)
    nlinarith [norm_nonneg (-(sin (w * t)) • e + cos (w * t) • f)]

end circle

section hmc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- `prop:radial-freq`, HMC: for independent `x` and `p` with symmetric laws and a finite fourth
moment, the squared radii of `x` and `cos ϑ x + sin ϑ p` have the covariance `cos² ϑ Var |x|²`. -/
theorem hmc_cov (ν : Measure E) [IsProbabilityMeasure ν] (hs : ν.map (fun x => -x) = ν)
    (h4 : Integrable (fun x => ‖x‖ ^ 4) ν) (ϑ k : ℝ) :
    ∫ z : E × E, (‖z.1‖ ^ 2 - ∫ x, ‖x‖ ^ 2 ∂ν) * (‖cos ϑ • z.1 + sin ϑ • z.2‖ ^ 2 - k) ∂(ν.prod ν) =
      cos ϑ ^ 2 * ∫ x, (‖x‖ ^ 2 - ∫ x, ‖x‖ ^ 2 ∂ν) ^ 2 ∂ν := by
  set m := ∫ x, ‖x‖ ^ 2 ∂ν
  have low : ∀ k ≤ 4, Integrable (fun x => ‖x‖ ^ k) ν := fun k hk => by
    refine ((integrable_const (1:ℝ)).add h4).mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    rcases le_total ‖x‖ 1 with h | h
    · have := pow_le_one₀ (n := k) (norm_nonneg x) h; have := pow_nonneg (norm_nonneg x) 4; linarith
    · have := pow_le_pow_right₀ h hk; linarith
  have i2 := low 2 (by norm_num)
  have i1 : Integrable (fun x => ‖x‖) ν := by simpa using low 1 (by norm_num)
  have i3 := low 3 (by norm_num)
  have ic : Integrable (fun x => ‖x‖ ^ 2 - m) ν := i2.sub (integrable_const m)
  have ip : Integrable (fun x => (‖x‖ ^ 2 - m) * ‖x‖ ^ 2) ν :=
    (h4.sub (i2.const_mul m)).congr (.of_forall fun x => by simp only [Pi.sub_apply]; ring)
  have ix : Integrable (fun x => (‖x‖ ^ 2 - m) * ‖x‖) ν :=
    (i3.sub (i1.const_mul m)).congr (.of_forall fun x => by simp only [Pi.sub_apply]; ring)
  have ig : Integrable (fun z : E × E => (‖z.1‖ ^ 2 - m) * ⟪z.1, z.2⟫) (ν.prod ν) := by
    refine (ix.norm.mul_prod i1).mono' (by fun_prop) (.of_forall fun z => ?_)
    rw [norm_mul, norm_mul, norm_norm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (norm_nonneg _)
  have zero : ∫ z : E × E, (‖z.1‖ ^ 2 - m) * ⟪z.1, z.2⟫ ∂(ν.prod ν) = 0 := by
    have mp : MeasurePreserving (fun z : E × E => (z.1, -z.2)) (ν.prod ν) (ν.prod ν) :=
      (MeasurePreserving.id ν).prod ⟨measurable_neg, hs⟩
    have h := mp.integral_comp (MeasurableEmbedding.id.prodMap (MeasurableEquiv.neg E).measurableEmbedding)
      (fun z : E × E => (‖z.1‖ ^ 2 - m) * ⟪z.1, z.2⟫)
    simp only [inner_neg_right, mul_neg, integral_neg] at h
    linarith
  have mc : ∫ x, (‖x‖ ^ 2 - m) ∂ν = 0 := by
    rw [integral_sub i2 (integrable_const m)]; simp [m]
  have e : ∀ z : E × E, (‖z.1‖ ^ 2 - m) * (‖cos ϑ • z.1 + sin ϑ • z.2‖ ^ 2 - k) =
      cos ϑ ^ 2 * (((‖z.1‖ ^ 2 - m) * ‖z.1‖ ^ 2) * 1) +
        2 * cos ϑ * sin ϑ * ((‖z.1‖ ^ 2 - m) * ⟪z.1, z.2⟫) +
        (‖z.1‖ ^ 2 - m) * (sin ϑ ^ 2 * ‖z.2‖ ^ 2 - k) := fun z => by
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow,
      norm_eq_abs, norm_eq_abs, sq_abs, sq_abs, RCLike.conj_to_real]
    ring
  have j1 : Integrable (fun z : E × E => cos ϑ ^ 2 * (((‖z.1‖ ^ 2 - m) * ‖z.1‖ ^ 2) * 1)) (ν.prod ν) :=
    (ip.mul_prod (integrable_const (1:ℝ))).const_mul _
  have j3 : Integrable (fun z : E × E => (‖z.1‖ ^ 2 - m) * (sin ϑ ^ 2 * ‖z.2‖ ^ 2 - k)) (ν.prod ν) :=
    ic.mul_prod ((i2.const_mul _).sub (integrable_const k))
  have j2 := ig.const_mul (2 * cos ϑ * sin ϑ)
  have s1 := integral_add (j1.add j2) j3
  have s2 := integral_add j1 j2
  simp only [Pi.add_apply] at s1
  simp only [e]
  rw [s1, s2, integral_const_mul, integral_const_mul, zero, integral_prod_mul (fun x : E => (‖x‖ ^ 2 - m) * ‖x‖ ^ 2) (fun _ : E => (1:ℝ)),
    integral_prod_mul (fun x : E => ‖x‖ ^ 2 - m) (fun x : E => sin ϑ ^ 2 * ‖x‖ ^ 2 - k), mc]
  have v : ∫ x, (‖x‖ ^ 2 - m) * ‖x‖ ^ 2 ∂ν = ∫ x, (‖x‖ ^ 2 - m) ^ 2 ∂ν := by
    have : ∀ x : E, (‖x‖ ^ 2 - m) ^ 2 = (‖x‖ ^ 2 - m) * ‖x‖ ^ 2 - m * (‖x‖ ^ 2 - m) := fun x => by ring
    simp only [this]
    rw [integral_sub ip (ic.const_mul m), integral_const_mul, mc]; ring
  rw [v]; simp

theorem absCont [FiniteDimensional ℝ E] : stdGaussian E ≪ (volume : Measure E) := by
  rw [← GaussianStart.withDensity_L0]; exact withDensity_absolutelyContinuous _ _

/-- `prop:radial-freq`, HMC with unit mass on `N(0, I)`: position and momentum are standard normal,
`x_ϑ = cos ϑ x₀ + sin ϑ p₀`, and the correlation of the squared radii is `cos² ϑ`. -/
theorem hmc_corr [FiniteDimensional ℝ E] [Nontrivial E] (ϑ : ℝ) :
    (∫ z : E × E, (‖z.1‖ ^ 2 - ∫ x, ‖x‖ ^ 2 ∂stdGaussian E) *
        (‖cos ϑ • z.1 + sin ϑ • z.2‖ ^ 2 - ∫ x, ‖x‖ ^ 2 ∂stdGaussian E)
          ∂((stdGaussian E).prod (stdGaussian E))) /
      √((∫ x, (‖x‖ ^ 2 - ∫ x, ‖x‖ ^ 2 ∂stdGaussian E) ^ 2 ∂stdGaussian E) *
        ∫ z : E × E, (‖cos ϑ • z.1 + sin ϑ • z.2‖ ^ 2 - ∫ x, ‖x‖ ^ 2 ∂stdGaussian E) ^ 2
          ∂((stdGaussian E).prod (stdGaussian E))) = cos ϑ ^ 2 := by
  set ν := stdGaussian E
  set m := ∫ x, ‖x‖ ^ 2 ∂ν
  have h4 : Integrable (fun x : E => ‖x‖ ^ 4) ν :=
    (IsGaussian.memLp_id ν 4 (by norm_num)).integrable_norm_pow (by norm_num)
  have hs : ν.map (fun x => -x) = ν := by
    have h1 : ν.map (fun x : E => (-1:ℝ) • x) = Reference.gauss E 1 := Reference.gauss_congr (by norm_num)
    have h2 : Reference.gauss E 1 = ν := by simp [Reference.gauss, ν]
    simpa [h2] using h1
  -- `x_ϑ` has the law of `x`
  have hl : (ν.prod ν).map (fun z : E × E => cos ϑ • z.1 + sin ϑ • z.2) = ν := by
    have h1 := Reference.gauss_add (E := E) (a := cos ϑ) (b := sin ϑ) (c := 1)
      (by rw [one_pow]; exact (cos_sq_add_sin_sq ϑ).symm)
    rw [h1]; simp [Reference.gauss, ν]
  have tr : ∀ f : E → ℝ, Measurable f →
      ∫ z : E × E, f (cos ϑ • z.1 + sin ϑ • z.2) ∂(ν.prod ν) = ∫ x, f x ∂ν := fun f hf => by
    have h := integral_map (μ := ν.prod ν) (φ := fun z : E × E => cos ϑ • z.1 + sin ϑ • z.2) (f := f)
      (by fun_prop) hf.aestronglyMeasurable
    rw [hl] at h; exact h.symm
  have hc := hmc_cov ν hs h4 ϑ m
  have hv := tr (fun x => (‖x‖ ^ 2 - m) ^ 2) (by fun_prop)
  set V := ∫ x, (‖x‖ ^ 2 - m) ^ 2 ∂ν
  have V0 : 0 < V := by
    have h2 : Integrable (fun x : E => (‖x‖ ^ 2 - m) ^ 2) ν := by
      have i2 : Integrable (fun x : E => ‖x‖ ^ 2) ν :=
        (IsGaussian.memLp_id ν 2 (by norm_num)).integrable_norm_pow (by norm_num)
      refine ((h4.sub (i2.const_mul (2 * m))).add (integrable_const (m ^ 2))).congr (.of_forall fun x => ?_)
      simp only [Pi.add_apply, Pi.sub_apply]; ring
    refine lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg _) fun h0 => ?_
    have h3 := (integral_eq_zero_iff_of_nonneg (fun x : E => sq_nonneg (‖x‖ ^ 2 - m)) h2).mp h0.symm
    have h5 : ∀ᵐ x ∂ν, x ∈ Metric.sphere (0:E) (√m) := h3.mono fun x hx => by
      have : ‖x‖ ^ 2 = m := by simpa [sub_eq_zero] using hx
      rw [mem_sphere_zero_iff_norm, ← this, sqrt_sq (norm_nonneg x)]
    have h6 : ν (Metric.sphere (0:E) (√m)) = 0 :=
      absCont (Measure.addHaar_sphere volume (0:E) (√m))
    have h7 : ν (Metric.sphere (0:E) (√m)) = 1 := (prob_compl_eq_zero_iff Metric.isClosed_sphere.measurableSet).mp h5
    rw [h6] at h7; exact zero_ne_one h7
  rw [hc, hv, sqrt_mul_self V0.le, mul_div_assoc, div_self V0.ne', mul_one]

end hmc

end RTS.RadialFreq
