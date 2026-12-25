import RTS.Bias.GaussianRemainder.NoisyStepAgainstFlow
import RTS.Bias.GaussianRemainder.CleanBiasRemainder
import RTS.Bias.NoisyChain.NoisyStepThirdOrder

/-!
# The mean weight of one noisy step on the Gaussian (paper: `thm:gauss`)

`one_glob`: with `G_θ(z) = (c/12) (|x|² - (x·u)²) - (θ/2) |x|²` and `θ = c σ²/12 - χ`, the mean weight of one DKD step of size `t` with the noise level `σ`
and the score factor `1 + χ t²` is `1 + t² (G_θ(φ_t z) - G_θ(z)) + O(t⁵ + (σ² + |χ|) t⁴)`, with a constant that grows at most exponentially in the start.

The contribution of the noise is known on bounded sets (`noise_sq`, from `AvgSource.inv_word`). On the Gaussian the scaling identity `scale` carries it to every
start (`noise_glob`). The clean step is explicit (`clean_one`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.CausticOne

/-! ### The noise on bounded sets, with the factor `σ²` -/

section loc
open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasTame AvgKick AvgGauss BiasPath BiasOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

/-- `BiasOne.noise_local` with the factor `σ²` in the remainder. -/
theorem noise_sq {L : E → ℝ} {m b M Γ γ : ℝ} (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (R Sg : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (z : Phase E) (t τ σ : ℝ), ‖z.1‖ ≤ R → 0 ≤ t → t ≤ 1 → |τ| ≤ 1 → |σ| ≤ Sg →
      |mE L t τ σ z - mE L t 0 0 z - (nn⁻¹ * σ ^ 2 * t ^ 3 / 12 - t * τ) * ⟪scr L z.1, (z.2 : E)⟫| ≤ C * (σ ^ 2 * t ^ 4 + |τ| * t ^ 2) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hL : ContDiff ℝ 5 L := h.smooth.of_le (by norm_num)
  obtain ⟨D, H⟩ := AvgSource.inv_word hL hD (AvgStep.dkd 1) (AvgWord.inv_base hL)
  obtain ⟨C, C0, hC⟩ := H.near R Sg
  obtain ⟨C', C0', hC'⟩ := AvgSource.fam_eta H.fam R
  obtain ⟨P, P0, hP⟩ := exp_L_bdd h R
  have hk : ksum (AvgSource.sub (AvgStep.dkd 1)) = 1 := by simp [AvgSource.sub, AvgStep.dkd, DKD, ksum]
  refine ⟨P * (C * (1 + Sg ^ 2) + C'), by positivity, fun z t τ σ hz t0 t1 hτ hσ => ?_⟩
  have Sg0 : 0 ≤ Sg := (abs_nonneg σ).trans hσ
  have hz' : ‖(Sampler.flip z).1‖ ≤ R := hz
  have k1 := hC (Sampler.flip z) t τ |σ| hz' t0 t1 hτ (abs_nonneg _) hσ
  have k2 := hC (Sampler.flip z) t 0 0 hz' t0 t1 (by simp) le_rfl Sg0
  have k4 := hC' (Sampler.flip z).1 (Sampler.flip z).2 t τ hz' (by rwa [abs_of_nonneg t0]) hτ
  simp only [AvgSource.sw_dkd] at k1 k2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero] at k2
  have k3 := sub_eq_zero.mp (abs_nonpos_iff.mp k2)
  have k3' : AvgStep.dens nn⁻¹ 0 (scr L) (AvgStep.dkd t) (fun z : Phase E => exp (-L z.1)) (Sampler.flip z) = exp (-L z.1) * mE L t 0 0 z := by
    rw [← mE_link, add_zero, mul_one]
  rw [mul_one, k3'] at k3
  rw [mE_link, mE_abs, sub_zero, AvgSource.kap_dkd, sq_abs, zero_add] at k1
  rw [← k3, hk, zero_add, mul_one] at k4
  have es : AvgWord.src L (Sampler.flip z).1 (Sampler.flip z).2 = -(⟪scr L z.1, (z.2 : E)⟫ * exp (-L z.1)) := by
    change ⟪scr L z.1, ((-z.2 : Dir E) : E)⟫ * exp (-L z.1) = _
    rw [show ((-z.2 : Dir E) : E) = -(z.2 : E) from rfl, inner_neg_right]; ring
  rw [es] at k1 k4
  obtain ⟨d, hd⟩ : ∃ d, d = D (((Sampler.flip z).1, ((Sampler.flip z).2 : E)), (t, τ)) := ⟨_, rfl⟩
  rw [← hd] at k1 k4
  obtain ⟨i, hi⟩ : ∃ i, i = ⟪scr L z.1, (z.2 : E)⟫ := ⟨_, rfl⟩
  rw [← hi] at k1 k4 ⊢
  have ee : exp (L z.1) * exp (-L z.1) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have e : mE L t τ σ z - mE L t 0 0 z - (nn⁻¹ * σ ^ 2 * t ^ 3 / 12 - t * τ) * i =
      exp (L z.1) * ((exp (-L z.1) * mE L t τ σ z - d + nn⁻¹ * σ ^ 2 * t ^ 3 * (1 / 12) * -(i * exp (-L z.1))) +
        (d - exp (-L z.1) * mE L t 0 0 z - t * (τ * -(i * exp (-L z.1))))) := by
    linear_combination (-(mE L t τ σ z - mE L t 0 0 z - (nn⁻¹ * σ ^ 2 * t ^ 3 / 12 - t * τ) * i)) * ee
  rw [e, abs_mul, abs_of_pos (exp_pos _)]
  have t2 : |t| ^ 2 = t ^ 2 := sq_abs t
  rw [t2] at k4
  have q : |(exp (-L z.1) * mE L t τ σ z - d + nn⁻¹ * σ ^ 2 * t ^ 3 * (1 / 12) * -(i * exp (-L z.1))) +
      (d - exp (-L z.1) * mE L t 0 0 z - t * (τ * -(i * exp (-L z.1))))| ≤ (C * (1 + Sg ^ 2) + C') * (σ ^ 2 * t ^ 4 + |τ| * t ^ 2) := by
    refine (abs_add_le _ _).trans ((add_le_add k1 k4).trans ?_)
    have s2 : σ ^ 2 ≤ Sg ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hσ 2
    have a0 := abs_nonneg τ
    have t3 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one t0 t1 (by norm_num)
    have p1 : C * σ ^ 2 * t ^ 3 * (t + |τ|) ≤ C * (1 + Sg ^ 2) * (σ ^ 2 * t ^ 4 + |τ| * t ^ 2) := by
      have p0 : 0 ≤ C * (|τ| * t ^ 2 + Sg ^ 2 * (σ ^ 2 * t ^ 4)) := by positivity
      calc C * σ ^ 2 * t ^ 3 * (t + |τ|) = C * (σ ^ 2 * t ^ 4 + σ ^ 2 * (|τ| * t ^ 3)) := by ring
        _ ≤ C * (σ ^ 2 * t ^ 4 + Sg ^ 2 * (|τ| * t ^ 2)) := by gcongr
        _ ≤ _ := by linarith
    have p2 : 0 ≤ C' * (σ ^ 2 * t ^ 4) := by positivity
    calc _ ≤ C * (1 + Sg ^ 2) * (σ ^ 2 * t ^ 4 + |τ| * t ^ 2) + C' * |τ| * t ^ 2 := add_le_add p1 le_rfl
      _ ≤ C * (1 + Sg ^ 2) * (σ ^ 2 * t ^ 4 + |τ| * t ^ 2) + (C' * |τ| * t ^ 2 + C' * (σ ^ 2 * t ^ 4)) := by linarith
      _ = _ := by ring
  calc _ ≤ P * ((C * (1 + Sg ^ 2) + C') * (σ ^ 2 * t ^ 4 + |τ| * t ^ 2)) := mul_le_mul (hP z.1 hz) q (abs_nonneg _) P0
    _ = _ := by ring

end loc

open Sampler FlowMap FlowSteps RadialChain GaussianStart ShadowThm ShadowGauss ShadowEnergy BiasTame BiasOne BiasRun BiasPath BiasExp BiasSource BiasGauss
  CausticOde CausticMean CausticSol CausticKick CausticStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "cc" => (cod E : ℝ)⁻¹

/-! ### Scaling -/

/-- **Scaling on the Gaussian.** A step of size `t` with the noise level `σ` has the same mean weight as a step of size `m t` with the noise level `σ/m` and the
midpoint divided by `m`. -/
theorem scale {m : ℝ} (m0 : m ≠ 0) (t τ σ : ℝ) (x : E) (u : Dir E) : mE L0 t τ σ (x, u) =
    mE L0 (m * t) τ (σ / m) (m⁻¹ • (x + (t / 2) • (u : E)) - (m * t / 2) • (u : E), u) := by
  have mm : m * m⁻¹ = 1 := mul_inv_cancel₀ m0
  rw [mE, mE]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  simp only [scr_L0, e1_L0, sub_add_cancel]
  obtain ⟨y, hy⟩ : ∃ y, y = x + (t / 2) • (u : E) := ⟨_, rfl⟩
  rw [← hy]
  obtain ⟨k, hk⟩ : ∃ k, k = cc * (1 + τ) := ⟨_, rfl⟩
  rw [← hk]
  have h1 : (m * t) • (k • (-(m⁻¹ • y) + (σ / m) • ζ)) = t • (k • (-y + σ • ζ)) := by
    have e1 : m * t * k * m⁻¹ = t * k := by linear_combination (t * k) * mm
    have e2 : m * t * k * (σ / m) = t * k * σ := by rw [div_eq_mul_inv]; linear_combination (t * k * σ) * mm
    calc _ = -((m * t * k * m⁻¹) • y) + (m * t * k * (σ / m)) • ζ := by module
      _ = _ := by rw [e1, e2]; module
  rw [h1, real_inner_smul_left, real_inner_smul_left]
  generalize ⟪y, (KK (t • (k • (-y + σ • ζ))) u : E)⟫ = A
  generalize ⟪y, (u : E)⟫ = B
  have h2 : m * t / 2 * (m⁻¹ * A + m⁻¹ * B) = t / 2 * (A + B) := by linear_combination (t / 2 * (A + B)) * mm
  rw [h2]

/-! ### The noise at every start -/

/-- The bound without the leading term. -/
theorem crude (hD : 2 ≤ Module.finrank ℝ E) {Sg : ℝ} (Sg0 : 0 ≤ Sg) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t τ σ : ℝ, 0 ≤ t → t ≤ 1 → |τ| ≤ 1 → |σ| ≤ Sg →
    ∀ z : Phase E, |mE L0 t τ σ z - mE L0 t 0 0 z| ≤ (σ ^ 2 * t ^ 2 + |τ| * t) * (A * exp (B * ‖z.1‖)) := by
  obtain ⟨A₁, B₁, A10, B10, H1⟩ := noise1 (E := E) hD Sg0
  obtain ⟨C₁, C0, H2⟩ := gbounds (E := E) hD Sg0
  obtain ⟨c0, c1⟩ := c_bounds hD
  have e : EB fun r => A₁ * exp (B₁ * r + 0) + (r + 1 + 2 * (cod E : ℝ)) * (r + 1) * exp (3 * r + 3) * exp (C₁ * r + C₁) :=
    ((EB.const _).mul (EB.exp B10 _)).add (((((EB.id.add (EB.const 1)).add (EB.const _)).mul (EB.id.add (EB.const 1))).mul (EB.exp (by norm_num) _)).mul
      (EB.exp C0 _))
  obtain ⟨A, B, A0, B0, hE⟩ := e
  refine ⟨A, B, A0, B0, fun t τ σ t0 t1 hτ hσ z => ?_⟩
  have x0 := norm_nonneg z.1
  have ny := mid_norm t0 t1 z
  have p : Par (E := E) (fun _ => σ) (1 + τ) t Sg 0 := par_const t0 t1 hσ (by rwa [add_sub_cancel_left])
  have p1 : Par (E := E) (fun _ => σ) 1 t Sg 0 := par_const t0 t1 hσ (by simp)
  have k1 := H1 σ (1 + τ) t p z
  rw [Q_one, add_sub_cancel_left] at k1
  have e0 : mE L0 t 0 0 z = exp (-wp L0 (fun _ => σ) 1 t 0 z) := by
    have : ∀ ζ : E, exp (-e1 L0 t z ((cc * (1 + 0)) • (scr L0 (z.1 + (t / 2) • (z.2 : E)) + (0 : ℝ) • ζ))) = exp (-wp L0 (fun _ => σ) 1 t 0 z) := fun ζ => by
      rw [wp]; congr 3; simp [gn]
    rw [mE]
    simp only [this, integral_const, probReal_univ, one_smul]
  have k2 : |exp (-wp L0 (fun _ => σ) (1 + τ) t 0 z) - exp (-wp L0 (fun _ => σ) 1 t 0 z)| ≤
      |τ| * t * ((‖z.1‖ + 1 + 2 * (cod E : ℝ)) * (‖z.1‖ + 1) * exp (3 * ‖z.1‖ + 3) * exp (C₁ * ‖z.1‖ + C₁)) := by
    have b1 := (H2 σ (1 + τ) t p z 0).2.2
    have b2 := (H2 σ 1 t p1 z 0).2.2
    rw [norm_zero, mul_zero, add_zero] at b1 b2
    refine (exp_d1 b1 b2).trans ?_
    obtain ⟨y, hy⟩ : ∃ y, y = z.1 + (t / 2) • (z.2 : E) := ⟨_, rfl⟩
    rw [← hy] at ny
    have h1 : t • gn (scr (L0 : E → ℝ)) (fun _ => σ) (1 + τ) 0 y = t • gn (scr (L0 : E → ℝ)) (fun _ => σ) 1 0 y + (-(t * τ * cc)) • y := by
      simp only [gn, scr_L0]; module
    have k := e1_one t0 t1 z rfl h1
    have nw : ‖t • gn (scr (L0 : E → ℝ)) (fun _ => σ) 1 0 y‖ ≤ ‖z.1‖ + 1 := by
      simp only [gn, scr_L0]
      rw [smul_zero, add_zero, norm_smul, norm_smul, norm_neg, one_mul, Real.norm_of_nonneg t0, Real.norm_of_nonneg c0]
      calc t * (cc * ‖y‖) ≤ 1 * (1 * (‖z.1‖ + 1)) := by gcongr
        _ = _ := by ring
    have nv : ‖(-(t * τ * cc)) • y‖ ≤ |τ| * t * (‖z.1‖ + 1) := by
      rw [norm_smul, norm_neg, norm_mul, norm_mul, Real.norm_of_nonneg t0, Real.norm_of_nonneg c0, Real.norm_eq_abs]
      calc t * |τ| * cc * ‖y‖ ≤ t * |τ| * 1 * (‖z.1‖ + 1) := by gcongr
        _ = _ := by ring
    have ek : |-wp L0 (fun _ => σ) (1 + τ) t 0 z - -wp L0 (fun _ => σ) 1 t 0 z| =
        |e1 L0 t z (gn (scr (L0 : E → ℝ)) (fun _ => σ) (1 + τ) 0 y) - e1 L0 t z (gn (scr (L0 : E → ℝ)) (fun _ => σ) 1 0 y)| := by
      rw [neg_sub_neg, abs_sub_comm, hy]; rfl
    rw [ek]
    have e3 : exp (3 * ‖t • gn (scr (L0 : E → ℝ)) (fun _ => σ) 1 0 y‖) ≤ exp (3 * ‖z.1‖ + 3) := exp_le_exp.mpr (by linarith)
    calc _ ≤ (‖z.1‖ + 1 + 2 * (cod E : ℝ)) * ‖(-(t * τ * cc)) • y‖ * exp (3 * ‖t • gn (scr (L0 : E → ℝ)) (fun _ => σ) 1 0 y‖) * exp (C₁ * ‖z.1‖ + C₁) :=
          mul_le_mul_of_nonneg_right k (exp_pos _).le
      _ ≤ (‖z.1‖ + 1 + 2 * (cod E : ℝ)) * (|τ| * t * (‖z.1‖ + 1)) * exp (3 * ‖z.1‖ + 3) * exp (C₁ * ‖z.1‖ + C₁) := by gcongr
      _ = _ := by ring
  rw [e0]
  have q := (le_abs_self _).trans (hE _ x0)
  beta_reduce at q
  rw [add_zero] at q
  have d : mE L0 t τ σ z - exp (-wp L0 (fun _ => σ) 1 t 0 z) = (mE L0 t τ σ z - exp (-wp L0 (fun _ => σ) (1 + τ) t 0 z)) +
      (exp (-wp L0 (fun _ => σ) (1 + τ) t 0 z) - exp (-wp L0 (fun _ => σ) 1 t 0 z)) := by ring
  rw [d]
  refine (abs_add_le _ _).trans ((add_le_add k1 k2).trans ?_)
  have g1 : 0 ≤ |τ| * t * (A₁ * exp (B₁ * ‖z.1‖)) := by positivity
  have g2 : 0 ≤ σ ^ 2 * t ^ 2 * ((‖z.1‖ + 1 + 2 * (cod E : ℝ)) * (‖z.1‖ + 1) * exp (3 * ‖z.1‖ + 3) * exp (C₁ * ‖z.1‖ + C₁)) := by positivity
  calc _ ≤ (σ ^ 2 * t ^ 2 + |τ| * t) * (A₁ * exp (B₁ * ‖z.1‖) + (‖z.1‖ + 1 + 2 * (cod E : ℝ)) * (‖z.1‖ + 1) * exp (3 * ‖z.1‖ + 3) * exp (C₁ * ‖z.1‖ + C₁)) := by
        linarith
    _ ≤ _ := by gcongr

/-- **The noise and the score factor at every start.** They change the mean weight of one step by `(c σ² t³/12 - t τ) u·s`, up to
`O(σ² t⁴ + |τ| t²)`, with a constant that grows at most exponentially in the start. -/
theorem noise_glob (hD : 2 ≤ Module.finrank ℝ E) {Sg : ℝ} (Sg0 : 0 ≤ Sg) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t τ σ : ℝ, 0 ≤ t → t ≤ 1 → |τ| ≤ 1 → |σ| ≤ Sg →
    ∀ z : Phase E, |mE L0 t τ σ z - mE L0 t 0 0 z - (cc * σ ^ 2 * t ^ 3 / 12 - t * τ) * -⟪z.1, (z.2 : E)⟫| ≤
      (σ ^ 2 * t ^ 4 + |τ| * t ^ 2) * (A * exp (B * ‖z.1‖)) := by
  obtain ⟨C, C0, H1⟩ := noise_sq (E := E) tame_L0 hD 2 Sg
  obtain ⟨A₁, B₁, A10, B10, H2⟩ := crude (E := E) hD Sg0
  obtain ⟨c0, c1⟩ := c_bounds hD
  have e : EB fun r => (r + 2) ^ 2 * (C + 1 + A₁ * exp (B₁ * r + 0) + r) :=
    ((EB.id.add (EB.const 2)).pow 2).mul (((EB.const (C + 1)).add ((EB.const _).mul (EB.exp B10 _))).add EB.id)
  obtain ⟨A, B, A0, B0, hE⟩ := e
  refine ⟨A, B, A0, B0, fun t τ σ t0 t1 hτ hσ z => ?_⟩
  obtain ⟨x, u⟩ := z
  have x0 := norm_nonneg x
  have ny : ‖x + (t / 2) • (u : E)‖ ≤ ‖x‖ + 1 := mid_norm t0 t1 (x, u)
  obtain ⟨y, hy⟩ : ∃ y, y = x + (t / 2) • (u : E) := ⟨_, rfl⟩
  rw [← hy] at ny
  have uu : ⟪(u : E), (u : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir, one_pow]
  have ex : ⟪x, (u : E)⟫ = ⟪y, (u : E)⟫ - t / 2 := by rw [hy, inner_add_left, real_inner_smul_left, uu]; ring
  obtain ⟨m, hm⟩ : ∃ m, m = 1 + ‖y‖ := ⟨_, rfl⟩
  have m1 : 1 ≤ m := by rw [hm]; linarith [norm_nonneg y]
  have m2 : m ≤ ‖x‖ + 2 := by rw [hm]; linarith
  have m0 : 0 < m := by linarith
  have τ0 := abs_nonneg τ
  have g0 : 0 ≤ A₁ * exp (B₁ * ‖x‖) := by positivity
  have κb : |cc * σ ^ 2 * t ^ 3 / 12 - t * τ| ≤ σ ^ 2 * t ^ 3 + |τ| * t := by
    refine (abs_sub _ _).trans (add_le_add ?_ (by rw [abs_mul, abs_of_nonneg t0, mul_comm]))
    rw [abs_of_nonneg (by positivity)]
    have : cc * (σ ^ 2 * t ^ 3) ≤ 1 * (σ ^ 2 * t ^ 3) := mul_le_mul_of_nonneg_right c1 (by positivity)
    have : 0 ≤ σ ^ 2 * t ^ 3 := by positivity
    linarith
  have main : |mE L0 t τ σ (x, u) - mE L0 t 0 0 (x, u) - (cc * σ ^ 2 * t ^ 3 / 12 - t * τ) * -⟪x, (u : E)⟫| ≤
      (σ ^ 2 * t ^ 4 + |τ| * t ^ 2) * (m ^ 2 * (C + 1 + A₁ * exp (B₁ * ‖x‖) + ‖x‖)) := by
    rcases le_or_gt (m * t) 1 with hs | hs
    · have nz : ‖m⁻¹ • y - (m * t / 2) • (u : E)‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr m0.le), Real.norm_of_nonneg (by positivity)]
        have : m⁻¹ * ‖y‖ ≤ 1 := by rw [inv_mul_le_iff₀ m0, hm]; linarith
        linarith
      have hσ' : |σ / m| ≤ Sg := by rw [abs_div, abs_of_pos m0]; exact (div_le_self (abs_nonneg _) m1).trans hσ
      have k := H1 (m⁻¹ • y - (m * t / 2) • (u : E), u) (m * t) τ (σ / m) nz (by positivity) hs hτ hσ'
      have s1 := scale m0.ne' t τ σ x u
      have s2 := scale m0.ne' t 0 0 x u
      rw [zero_div] at s2
      rw [← hy] at s1 s2
      rw [← s1, ← s2] at k
      simp only [scr_L0] at k
      rw [inner_neg_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, uu] at k
      rw [ex]
      generalize mE L0 t τ σ (x, u) - mE L0 t 0 0 (x, u) = Δ at k ⊢
      generalize ⟪y, (u : E)⟫ = i at k ⊢
      generalize cc = c at c0 c1 κb k ⊢
      have m0' := m0.ne'
      have e1 : Δ - (c * (σ / m) ^ 2 * (m * t) ^ 3 / 12 - m * t * τ) * -(m⁻¹ * i - m * t / 2 * 1) = Δ - (c * σ ^ 2 * t ^ 3 / 12 - t * τ) * -(i - m ^ 2 * t / 2) := by
        field_simp
      have e2 : (σ / m) ^ 2 * (m * t) ^ 4 + |τ| * (m * t) ^ 2 = m ^ 2 * (σ ^ 2 * t ^ 4 + |τ| * t ^ 2) := by field_simp
      rw [e1, e2] at k
      have e3 : Δ - (c * σ ^ 2 * t ^ 3 / 12 - t * τ) * -(i - t / 2) =
          (Δ - (c * σ ^ 2 * t ^ 3 / 12 - t * τ) * -(i - m ^ 2 * t / 2)) + (c * σ ^ 2 * t ^ 3 / 12 - t * τ) * ((m ^ 2 - 1) * (t / 2)) := by ring
      have m3 : 1 ≤ m ^ 2 := one_le_pow₀ m1
      have k2 : |(c * σ ^ 2 * t ^ 3 / 12 - t * τ) * ((m ^ 2 - 1) * (t / 2))| ≤ m ^ 2 * (σ ^ 2 * t ^ 4 + |τ| * t ^ 2) := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ (m ^ 2 - 1) * (t / 2) from mul_nonneg (by linarith) (by linarith))]
        have h1 : (m ^ 2 - 1) * (t / 2) ≤ m ^ 2 * t := by nlinarith
        calc _ ≤ (σ ^ 2 * t ^ 3 + |τ| * t) * (m ^ 2 * t) := mul_le_mul κb h1 (mul_nonneg (by linarith) (by linarith)) (by positivity)
          _ = _ := by ring
      rw [e3]
      refine (abs_add_le _ _).trans ((add_le_add k k2).trans ?_)
      have g3 : 0 ≤ (σ ^ 2 * t ^ 4 + |τ| * t ^ 2) * (m ^ 2 * (A₁ * exp (B₁ * ‖x‖) + ‖x‖)) := by positivity
      linarith
    · have k := H2 t τ σ t0 t1 hτ hσ (x, u)
      simp only at k
      have cs : |-⟪x, (u : E)⟫| ≤ ‖x‖ := by
        rw [abs_neg]; exact (abs_real_inner_le_norm _ _).trans (by rw [norm_dir, mul_one])
      have q : σ ^ 2 * t ^ 2 + |τ| * t ≤ (σ ^ 2 * t ^ 4 + |τ| * t ^ 2) * m ^ 2 := by
        have h1 : 1 ≤ (m * t) ^ 2 := one_le_pow₀ hs.le
        have h2 : 1 ≤ m * (m * t) := by nlinarith
        have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ σ ^ 2 * t ^ 2 by positivity)
        have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ |τ| * t by positivity)
        calc _ = σ ^ 2 * t ^ 2 * 1 + |τ| * t * 1 := by ring
          _ ≤ σ ^ 2 * t ^ 2 * (m * t) ^ 2 + |τ| * t * (m * (m * t)) := add_le_add h3 h4
          _ = _ := by ring
      have t3 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one t0 t1 (by norm_num)
      have k2 : |(cc * σ ^ 2 * t ^ 3 / 12 - t * τ) * -⟪x, (u : E)⟫| ≤ (σ ^ 2 * t ^ 2 + |τ| * t) * ‖x‖ := by
        rw [abs_mul]
        refine mul_le_mul (κb.trans ?_) cs (abs_nonneg _) (by positivity)
        have := mul_le_mul_of_nonneg_left t3 (sq_nonneg σ)
        linarith
      refine (abs_sub _ _).trans ((add_le_add k k2).trans ?_)
      calc _ = (σ ^ 2 * t ^ 2 + |τ| * t) * (A₁ * exp (B₁ * ‖x‖) + ‖x‖) := by ring
        _ ≤ (σ ^ 2 * t ^ 4 + |τ| * t ^ 2) * m ^ 2 * (C + 1 + A₁ * exp (B₁ * ‖x‖) + ‖x‖) := mul_le_mul q (by linarith) (by positivity) (by positivity)
        _ = _ := by ring
  refine main.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have q := (le_abs_self _).trans (hE _ x0)
  beta_reduce at q
  rw [add_zero] at q
  refine le_trans ?_ q
  gcongr

/-! ### The clean step -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- The change of `(|x|², x·u)` along the exact flow in the time `t ≤ 1`. -/
theorem flow_move {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) {t ϱ : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (hϱ : 1 ≤ ϱ) {z : Phase E} (hz : ‖z.1‖ + t ≤ ϱ) :
    ‖red (flow (pull c) t z) - red z‖ ≤ 10 * ϱ ^ 4 * t ∧
      |‖(flow (pull c) t z).1‖ ^ 2 - ‖z.1‖ ^ 2 - 2 * t * ⟪z.1, (z.2 : E)⟫| ≤ 5 * ϱ ^ 4 * t ^ 2 := by
  obtain ⟨h1, h2⟩ := ShadowRate.flow_taylor c0 c1 t0 hϱ hz
  have x0 := norm_nonneg z.1
  have q0 : |⟪z.1, (z.2 : E)⟫| ≤ ‖z.1‖ := (abs_real_inner_le_norm _ _).trans (by rw [norm_dir, mul_one])
  have eR : (red z).1 = ‖z.1‖ ^ 2 := rfl
  have eq : (red z).2 = ⟪z.1, (z.2 : E)⟫ := rfl
  have eR' : (red (flow (pull c) t z)).1 = ‖(flow (pull c) t z).1‖ ^ 2 := rfl
  have b1 : 0 ≤ ‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2 := by rw [← sq_abs ⟪z.1, (z.2 : E)⟫]; linarith [pow_le_pow_left₀ (abs_nonneg _) q0 2]
  have b2 : ‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2 ≤ ϱ ^ 2 := by
    have := pow_le_pow_left₀ x0 (show ‖z.1‖ ≤ ϱ by linarith) 2
    linarith [sq_nonneg ⟪z.1, (z.2 : E)⟫]
  have q1 : |⟪z.1, (z.2 : E)⟫| ≤ ϱ := q0.trans (by linarith)
  have hn : ‖red (flow (pull c) t z) - red z‖ = max |(red (flow (pull c) t z)).1 - (red z).1| |(red (flow (pull c) t z)).2 - (red z).2| := rfl
  rw [hn, ← eR', ← eR, ← eq]
  rw [← eR, ← eq] at b1 b2
  rw [← eq] at q1
  rw [ShadowRate.TR] at h1
  rw [ShadowRate.Tq] at h2
  generalize (red (flow (pull c) t z)).1 = R' at *
  generalize (red (flow (pull c) t z)).2 = q' at *
  generalize (red z).1 = R at *
  generalize (red z).2 = q at *
  have r2 : ϱ ^ 2 ≤ ϱ ^ 4 := pow_le_pow_right₀ hϱ (by norm_num)
  have r3 : ϱ ^ 3 ≤ ϱ ^ 4 := pow_le_pow_right₀ hϱ (by norm_num)
  have r1 : ϱ ≤ ϱ ^ 4 := le_self_pow₀ hϱ (by norm_num)
  have r21 : 1 ≤ ϱ ^ 2 := one_le_pow₀ hϱ
  have r40 : 0 ≤ ϱ ^ 4 := by positivity
  have t2 : t ^ 2 ≤ t := by nlinarith
  have t3 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one t0 t1 (by norm_num)
  have d0 : 0 ≤ c * (R - q ^ 2) := mul_nonneg c0 b1
  have d1 : c * (R - q ^ 2) ≤ ϱ ^ 2 := (mul_le_of_le_one_left b1 c1).trans b2
  have d2 : |1 - c * (R - q ^ 2)| ≤ ϱ ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have d3 : |c ^ 2 * q * (R - q ^ 2)| ≤ ϱ ^ 3 := by
    rw [show c ^ 2 * q * (R - q ^ 2) = q * (c * (c * (R - q ^ 2))) by ring, abs_mul, abs_of_nonneg (mul_nonneg c0 d0)]
    calc _ ≤ ϱ * (1 * ϱ ^ 2) := mul_le_mul q1 (mul_le_mul c1 d1 d0 zero_le_one) (mul_nonneg c0 d0) (by linarith)
      _ = _ := by ring
  have tp : 0 ≤ t ^ 2 := by positivity
  have lin : |R' - R - 2 * t * q| ≤ 5 * ϱ ^ 4 * t ^ 2 := by
    have e : R' - R - 2 * t * q = (R' - (R + 2 * t * q + t ^ 2 * (1 - c * (R - q ^ 2)))) + t ^ 2 * (1 - c * (R - q ^ 2)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg tp]
    have s1 := mul_le_mul_of_nonneg_left (d2.trans r2) tp
    have s2 := mul_le_mul_of_nonneg_left t3 (show 0 ≤ 4 * ϱ ^ 4 by positivity)
    linarith
  refine ⟨max_le ?_ ?_, lin⟩
  · have e : R' - R = (R' - R - 2 * t * q) + 2 * t * q := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * t by linarith)]
    have s1 := mul_le_mul_of_nonneg_left (q1.trans r1) (show 0 ≤ 2 * t by linarith)
    have s2 := mul_le_mul_of_nonneg_left t2 (show 0 ≤ 5 * ϱ ^ 4 by positivity)
    have s3 : 0 ≤ ϱ ^ 4 * t := by positivity
    linarith
  · have e : q' - q = (q' - (q + t * (1 - c * (R - q ^ 2)) - t ^ 2 * c ^ 2 * q * (R - q ^ 2))) + t * (1 - c * (R - q ^ 2)) + -(t ^ 2 * (c ^ 2 * q * (R - q ^ 2))) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_neg, abs_mul, abs_mul (t ^ 2), abs_of_nonneg t0, abs_of_nonneg tp]
    have s1 := mul_le_mul_of_nonneg_left (d2.trans r2) t0
    have s2 := mul_le_mul_of_nonneg_left (d3.trans r3) tp
    have s3 := mul_le_mul_of_nonneg_left t2 r40
    have s4 := mul_le_mul_of_nonneg_left (t3.trans t2) (show 0 ≤ 8 * ϱ ^ 4 by positivity)
    linarith

/-- **The clean step at every start.** -/
theorem clean_one (hD : 2 ≤ Module.finrank ℝ E) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (z : Phase E) :
    |mE L0 t 0 0 z - 1 - t ^ 2 * (cc / 12 * (mR (red (fl L0 t z)) - mR (red z)))| ≤ t ^ 5 * (69 * (‖z.1‖ + 1) ^ 10 * exp (2 * ‖z.1‖ + 2)) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨c0, c1⟩ := c_bounds hD
  have x0 := norm_nonneg z.1
  have e0 : mE L0 t 0 0 z = exp (-WK t 1 z) := by
    have p : Par (E := E) (fun _ => (0 : ℝ)) 1 t 0 0 := par_const t0 t1 (by simp) (by simp)
    have k := EW_clean (L := (L0 : E → ℝ)) (sg := fun _ => 0) (fun _ => rfl) t 1 z
    rw [CausticRate.werr_eq] at k
    simp only [Nat.cast_one, div_one] at k
    have k2 := EW_last tame_L0 hD p le_rfl gr_one 0 z
    rw [EW_zero, Q_one, sub_self] at k2
    exact k2.symm.trans k
  have sp := split t 1 z
  have ds := defect_sum_le hD t0 1 z
  rw [Function.iterate_one, G_pull] at sp
  rw [G_pull] at ds
  have wa := abs_WK_le hD t0 1 z
  rw [e0]
  rw [Nat.cast_one, one_mul] at ds wa
  generalize ∑ k ∈ Finset.range 1, dg t ((st (pull cc) (DKD t))^[k] z) = d at sp ds
  generalize WK t 1 z = W at sp wa ⊢
  obtain ⟨ϱ, hϱ⟩ : ∃ ϱ, ϱ = ‖z.1‖ + 1 := ⟨_, rfl⟩
  have ϱ1 : 1 ≤ ϱ := by rw [hϱ]; linarith
  have hz : ‖z.1‖ + t ≤ ϱ := by rw [hϱ]; linarith
  have l1 := ShadowRate.local_err c0 c1 t0 t1 ϱ1 hz
  rw [dist_eq_norm] at l1
  have l2 := (flow_move c0 c1 t0 t1 ϱ1 hz).1
  have n1 : |(red (st (pull cc) (DKD t) z)).2| ≤ ϱ := (ShadowRate.abs_q_le _).trans ((dk_norm t0 z _).trans hz)
  have n2 : |(red (flow (pull cc) t z)).2| ≤ ϱ := (ShadowRate.abs_q_le _).trans (by
    have := norm_flow_le (pull_lip cc) t z; rw [abs_of_nonneg t0] at this; linarith)
  have n0 : |(red z).2| ≤ ϱ := (ShadowRate.abs_q_le _).trans (by linarith)
  have r1 := (mR_1 n1 n2).trans (mul_le_mul_of_nonneg_left l1 (by linarith))
  have r2 := (mR_1 n2 n0).trans (mul_le_mul_of_nonneg_left l2 (by linarith))
  have em1 : mm (st (pull cc) (DKD t) z) = mR (red (st (pull cc) (DKD t) z)) := rfl
  have em0 : mm z = mR (red z) := rfl
  rw [em1, em0] at sp
  rw [fl_pull]
  generalize mR (red (st (pull cc) (DKD t) z)) = M1 at r1 sp
  generalize mR (red (flow (pull cc) t z)) = M2 at r1 r2 ⊢
  generalize mR (red z) = M0 at r2 sp ⊢
  generalize cc = c at c0 c1 sp ⊢
  have t50 : 0 ≤ t ^ 5 := by positivity
  have t30 : 0 ≤ t ^ 3 := by positivity
  have t2p : 0 ≤ t ^ 2 := by positivity
  have t53 : t ^ 5 ≤ t ^ 3 := pow_le_pow_of_le_one t0 t1 (by norm_num)
  have ϱ5 : 0 ≤ ϱ ^ 5 := by positivity
  have p45 : (1 + 2 * ϱ) * ϱ ^ 4 ≤ 3 * ϱ ^ 5 := by
    have : 0 ≤ ϱ ^ 4 := by positivity
    calc (1 + 2 * ϱ) * ϱ ^ 4 ≤ (ϱ + 2 * ϱ) * ϱ ^ 4 := by gcongr
      _ = _ := by ring
  have r1' : |M1 - M2| ≤ 45 * ϱ ^ 5 * t ^ 3 := r1.trans (by
    have := mul_le_mul_of_nonneg_right p45 (show 0 ≤ 15 * t ^ 3 by positivity)
    linarith)
  have r2' : |M2 - M0| ≤ 30 * ϱ ^ 5 * t := r2.trans (by
    have := mul_le_mul_of_nonneg_right p45 (show 0 ≤ 10 * t by positivity)
    linarith)
  have dd : |d| ≤ ϱ ^ 5 * t ^ 5 := by
    refine ds.trans ?_
    have h5 : (‖z.1‖ + t) ^ 5 ≤ ϱ ^ 5 := pow_le_pow_left₀ (by linarith) hz 5
    have : t * t ^ 4 * (‖z.1‖ + t) ^ 5 ≤ t * t ^ 4 * ϱ ^ 5 := mul_le_mul_of_nonneg_left h5 (by positivity)
    have : 0 ≤ t ^ 5 * ϱ ^ 5 := by positivity
    rw [show ϱ ^ 5 * t ^ 5 = t * t ^ 4 * ϱ ^ 5 by ring]
    have : 0 ≤ t * t ^ 4 * ϱ ^ 5 := by positivity
    linarith
  have ct : 0 ≤ c * t ^ 2 / 12 ∧ c * t ^ 2 / 12 ≤ t ^ 2 / 12 := ⟨by positivity, by
    have := mul_le_mul_of_nonneg_right c1 t2p; linarith⟩
  have w1 : |W + t ^ 2 * (c / 12 * (M2 - M0))| ≤ 5 * ϱ ^ 5 * t ^ 5 := by
    have e : W + t ^ 2 * (c / 12 * (M2 - M0)) = -(c * t ^ 2 / 12 * (M1 - M2)) + d := by rw [sp]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg ct.1]
    have s : c * t ^ 2 / 12 * |M1 - M2| ≤ t ^ 2 / 12 * (45 * ϱ ^ 5 * t ^ 3) := mul_le_mul ct.2 r1' (abs_nonneg _) (by positivity)
    have : 0 ≤ ϱ ^ 5 * t ^ 5 := by positivity
    linarith
  have w2 : |W| ≤ 8 * ϱ ^ 5 * t ^ 3 := by
    have e : W = (W + t ^ 2 * (c / 12 * (M2 - M0))) - c * t ^ 2 / 12 * (M2 - M0) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg ct.1]
    have s : c * t ^ 2 / 12 * |M2 - M0| ≤ t ^ 2 / 12 * (30 * ϱ ^ 5 * t) := mul_le_mul ct.2 r2' (abs_nonneg _) (by positivity)
    have s2 := mul_le_mul_of_nonneg_left t53 (show 0 ≤ 5 * ϱ ^ 5 by positivity)
    have : 0 ≤ ϱ ^ 5 * t ^ 3 := by positivity
    linarith
  have w3 : |W| ≤ 2 * ‖z.1‖ + 2 := wa.trans (by nlinarith)
  have w4 : W ^ 2 * exp |W| ≤ 64 * ϱ ^ 10 * t ^ 5 * exp (2 * ‖z.1‖ + 2) := by
    have h1 : W ^ 2 ≤ (8 * ϱ ^ 5 * t ^ 3) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) w2 2
    have h2 : (8 * ϱ ^ 5 * t ^ 3) ^ 2 ≤ 64 * ϱ ^ 10 * t ^ 5 := by
      have : t ^ 6 ≤ t ^ 5 := pow_le_pow_of_le_one t0 t1 (by norm_num)
      calc _ = 64 * ϱ ^ 10 * t ^ 6 := by ring
        _ ≤ _ := by gcongr
    exact mul_le_mul (h1.trans h2) (exp_le_exp.mpr w3) (exp_pos _).le (by positivity)
  have k := CausticRate.exp2 W
  have e : exp (-W) - 1 - t ^ 2 * (c / 12 * (M2 - M0)) = (exp (-W) - 1 + W) - (W + t ^ 2 * (c / 12 * (M2 - M0))) := by ring
  rw [e, ← hϱ]
  refine (abs_sub _ _).trans ((add_le_add (k.trans w4) w1).trans ?_)
  have s1 : ϱ ^ 5 ≤ ϱ ^ 10 := pow_le_pow_right₀ ϱ1 (by norm_num)
  have s2 : 1 ≤ exp (2 * ‖z.1‖ + 2) := one_le_exp (by positivity)
  have s3 : ϱ ^ 5 * 1 ≤ ϱ ^ 10 * exp (2 * ‖z.1‖ + 2) := mul_le_mul s1 s2 zero_le_one (by positivity)
  have s4 := mul_le_mul_of_nonneg_left s3 (show 0 ≤ 5 * t ^ 5 by positivity)
  linarith

/-! ### The expansion of one step -/

/-- The function whose change along the exact flow gives the mean weight of a step. -/
noncomputable def Gf (θ : ℝ) (z : Phase E) : ℝ := cc / 12 * mR (red z) + -(θ / 2) * ‖z.1‖ ^ 2

/-- **The mean weight of one noisy step at every start**: `1 + t² (G_θ(φ_t z) - G_θ(z)) + O(t⁵ + (σ² + |χ|) t⁴)` with `θ = c σ²/12 - χ`. -/
theorem one_glob (hD : 2 ≤ Module.finrank ℝ E) {Sg : ℝ} (Sg0 : 0 ≤ Sg) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t χ σ : ℝ, 0 ≤ t → t ≤ 1 → |χ * t ^ 2| ≤ 1 → |σ| ≤ Sg →
    ∀ z : Phase E, |mE L0 t (χ * t ^ 2) σ z - 1 - t ^ 2 * (Gf (cc * σ ^ 2 / 12 - χ) (fl L0 t z) - Gf (cc * σ ^ 2 / 12 - χ) z)| ≤
      (t ^ 5 + (σ ^ 2 + |χ|) * t ^ 4) * (A * exp (B * ‖z.1‖)) := by
  obtain ⟨A₁, B₁, A10, B10, H1⟩ := noise_glob (E := E) hD Sg0
  obtain ⟨c0, c1⟩ := c_bounds hD
  have e : EB fun r => A₁ * exp (B₁ * r + 0) + 69 * (r + 1) ^ 10 * exp (2 * r + 2) + 3 * (r + 1) ^ 4 :=
    (((EB.const _).mul (EB.exp B10 _)).add (((EB.const 69).mul ((EB.id.add (EB.const 1)).pow 10)).mul (EB.exp (by norm_num) _))).add
      ((EB.const 3).mul ((EB.id.add (EB.const 1)).pow 4))
  obtain ⟨A, B, A0, B0, hE⟩ := e
  refine ⟨A, B, A0, B0, fun t χ σ t0 t1 hχ hσ z => ?_⟩
  have x0 := norm_nonneg z.1
  have k1 := H1 t (χ * t ^ 2) σ t0 t1 hχ hσ z
  have k2 := clean_one hD t0 t1 z
  have k3 := (flow_move c0 c1 t0 t1 (ϱ := ‖z.1‖ + 1) (by linarith) (z := z) (by linarith)).2
  rw [← fl_pull] at k3
  have q := (le_abs_self _).trans (hE _ x0)
  beta_reduce at q
  rw [add_zero] at q
  have t2p : 0 ≤ t ^ 2 := by positivity
  rw [abs_mul, abs_of_nonneg t2p] at k1
  simp only [Gf]
  generalize mE L0 t (χ * t ^ 2) σ z = m1 at k1 ⊢
  generalize mE L0 t 0 0 z = m0 at k1 k2
  generalize mR (red (fl L0 t z)) = M2 at k2 ⊢
  generalize mR (red z) = M0 at k2 ⊢
  generalize ‖(fl L0 t z).1‖ ^ 2 = R2 at k3 ⊢
  generalize ⟪z.1, (z.2 : E)⟫ = i at k1 k3
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = cc * σ ^ 2 / 12 - χ := ⟨_, rfl⟩
  have θb : |θ| ≤ σ ^ 2 + |χ| := by
    rw [hθ]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_right c1 (sq_nonneg σ)
    linarith [sq_nonneg σ]
  have e : m1 - 1 - t ^ 2 * (cc / 12 * M2 + -((cc * σ ^ 2 / 12 - χ) / 2) * R2 - (cc / 12 * M0 + -((cc * σ ^ 2 / 12 - χ) / 2) * ‖z.1‖ ^ 2)) =
      (m1 - m0 - (cc * σ ^ 2 * t ^ 3 / 12 - t * (χ * t ^ 2)) * -i) + (m0 - 1 - t ^ 2 * (cc / 12 * (M2 - M0))) +
        θ * (t ^ 2 / 2 * (R2 - ‖z.1‖ ^ 2 - 2 * t * i)) := by rw [hθ]; ring
  have k4 : |θ * (t ^ 2 / 2 * (R2 - ‖z.1‖ ^ 2 - 2 * t * i))| ≤ (σ ^ 2 + |χ|) * t ^ 4 * (3 * (‖z.1‖ + 1) ^ 4) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ t ^ 2 / 2 by positivity)]
    calc _ ≤ (σ ^ 2 + |χ|) * (t ^ 2 / 2 * (5 * (‖z.1‖ + 1) ^ 4 * t ^ 2)) :=
          mul_le_mul θb (mul_le_mul_of_nonneg_left k3 (by positivity)) (by positivity) (by positivity)
      _ = (σ ^ 2 + |χ|) * t ^ 4 * (5 / 2 * (‖z.1‖ + 1) ^ 4) := by ring
      _ ≤ _ := by gcongr; norm_num
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add k1 k2)) k4).trans ?_)
  have g1 : 0 ≤ t ^ 5 * (A₁ * exp (B₁ * ‖z.1‖) + 3 * (‖z.1‖ + 1) ^ 4) := by positivity
  have g2 : 0 ≤ (σ ^ 2 + |χ|) * t ^ 4 * (69 * (‖z.1‖ + 1) ^ 10 * exp (2 * ‖z.1‖ + 2)) := by positivity
  calc _ ≤ (t ^ 5 + (σ ^ 2 + |χ|) * t ^ 4) * (A₁ * exp (B₁ * ‖z.1‖) + 69 * (‖z.1‖ + 1) ^ 10 * exp (2 * ‖z.1‖ + 2) + 3 * (‖z.1‖ + 1) ^ 4) := by linarith
    _ ≤ _ := by gcongr

/-! ### Members of the class `Sm` -/

section members
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem inner_dir_abs (x : E) (u : Dir E) : |⟪x, (u : E)⟫| ≤ ‖x‖ := (abs_real_inner_le_norm _ _).trans (by rw [norm_dir, mul_one])

theorem red_d1 {b : ℝ} {z z₁ : Phase E} (h : ‖z.1‖ ≤ b) (h1 : ‖z₁.1‖ ≤ b) : ‖red z₁ - red z‖ ≤ (1 + 2 * b) * ‖emb z₁ - emb z‖ := by
  have b0 : 0 ≤ b := (norm_nonneg _).trans h
  have d1 : ‖z₁.1 - z.1‖ ≤ ‖emb z₁ - emb z‖ := norm_fst_le (emb z₁ - emb z)
  have d2 : ‖(z₁.2 : E) - z.2‖ ≤ ‖emb z₁ - emb z‖ := norm_snd_le (emb z₁ - emb z)
  have n0 := norm_nonneg (emb z₁ - emb z)
  refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
  · simp only [Prod.fst_sub, red, Real.norm_eq_abs]
    rw [show ‖z₁.1‖ ^ 2 - ‖z.1‖ ^ 2 = (‖z₁.1‖ - ‖z.1‖) * (‖z₁.1‖ + ‖z.1‖) by ring, abs_mul, abs_of_nonneg (show 0 ≤ ‖z₁.1‖ + ‖z.1‖ by positivity)]
    calc _ ≤ ‖emb z₁ - emb z‖ * (b + b) := mul_le_mul ((abs_norm_sub_norm_le _ _).trans d1) (add_le_add h1 h) (by positivity) n0
      _ ≤ _ := by nlinarith
  · simp only [Prod.snd_sub, red, Real.norm_eq_abs]
    rw [show ⟪z₁.1, (z₁.2 : E)⟫ - ⟪z.1, (z.2 : E)⟫ = ⟪z₁.1 - z.1, (z₁.2 : E)⟫ + ⟪z.1, (z₁.2 : E) - z.2⟫ by rw [inner_sub_left, inner_sub_right]; ring]
    calc _ ≤ ‖emb z₁ - emb z‖ + b * ‖emb z₁ - emb z‖ := (abs_add_le _ _).trans (add_le_add ((inner_dir_abs _ _).trans d1)
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul h d2 (norm_nonneg _) b0)))
      _ ≤ _ := by nlinarith [mul_nonneg b0 n0]

theorem red_d2 {b : ℝ} {z : Phase E} (z₁ z₂ : Phase E) (h : ‖z.1‖ ≤ b) : ‖red z₁ + red z₂ - (2 : ℝ) • red z‖ ≤
    (1 + 2 * b) * ‖emb z₁ + emb z₂ - (2 : ℝ) • emb z‖ + (‖emb z₁ - emb z‖ ^ 2 + ‖emb z₂ - emb z‖ ^ 2) := by
  have b0 : 0 ≤ b := (norm_nonneg _).trans h
  have d1 : ‖z₁.1 - z.1‖ ≤ ‖emb z₁ - emb z‖ := norm_fst_le (emb z₁ - emb z)
  have d2 : ‖(z₁.2 : E) - z.2‖ ≤ ‖emb z₁ - emb z‖ := norm_snd_le (emb z₁ - emb z)
  have d1' : ‖z₂.1 - z.1‖ ≤ ‖emb z₂ - emb z‖ := norm_fst_le (emb z₂ - emb z)
  have d2' : ‖(z₂.2 : E) - z.2‖ ≤ ‖emb z₂ - emb z‖ := norm_snd_le (emb z₂ - emb z)
  have d3 : ‖z₁.1 + z₂.1 - (2 : ℝ) • z.1‖ ≤ ‖emb z₁ + emb z₂ - (2 : ℝ) • emb z‖ := norm_fst_le (emb z₁ + emb z₂ - (2 : ℝ) • emb z)
  have d4 : ‖(z₁.2 : E) + z₂.2 - (2 : ℝ) • (z.2 : E)‖ ≤ ‖emb z₁ + emb z₂ - (2 : ℝ) • emb z‖ := norm_snd_le (emb z₁ + emb z₂ - (2 : ℝ) • emb z)
  have n0 := norm_nonneg (emb z₁ + emb z₂ - (2 : ℝ) • emb z)
  have n1 := norm_nonneg (emb z₁ - emb z)
  have n2 := norm_nonneg (emb z₂ - emb z)
  refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, red, Real.norm_eq_abs, smul_eq_mul]
    have e : ‖z₁.1‖ ^ 2 + ‖z₂.1‖ ^ 2 - 2 * ‖z.1‖ ^ 2 = ‖z₁.1 - z.1‖ ^ 2 + ‖z₂.1 - z.1‖ ^ 2 + 2 * ⟪z.1, z₁.1 + z₂.1 - (2 : ℝ) • z.1⟫ := by
      rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm z.1 z₁.1, real_inner_comm z.1 z₂.1]; ring
    rw [e]
    have s1 := pow_le_pow_left₀ (norm_nonneg _) d1 2
    have s2 := pow_le_pow_left₀ (norm_nonneg _) d1' 2
    have s3 : |⟪z.1, z₁.1 + z₂.1 - (2 : ℝ) • z.1⟫| ≤ b * ‖emb z₁ + emb z₂ - (2 : ℝ) • emb z‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul h d3 (norm_nonneg _) b0)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two, abs_of_nonneg (by positivity)]
    linarith
  · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, red, Real.norm_eq_abs, smul_eq_mul]
    have e : ⟪z₁.1, (z₁.2 : E)⟫ + ⟪z₂.1, (z₂.2 : E)⟫ - 2 * ⟪z.1, (z.2 : E)⟫ = ⟪z₁.1 - z.1, (z₁.2 : E) - z.2⟫ + ⟪z₂.1 - z.1, (z₂.2 : E) - z.2⟫ +
        (⟪z.1, (z₁.2 : E) + z₂.2 - (2 : ℝ) • (z.2 : E)⟫ + ⟪z₁.1 + z₂.1 - (2 : ℝ) • z.1, (z.2 : E)⟫) := by
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]; ring
    rw [e]
    have s1 : |⟪z₁.1 - z.1, (z₁.2 : E) - z.2⟫| ≤ ‖emb z₁ - emb z‖ ^ 2 := by
      rw [sq]; exact (abs_real_inner_le_norm _ _).trans (mul_le_mul d1 d2 (norm_nonneg _) n1)
    have s2 : |⟪z₂.1 - z.1, (z₂.2 : E) - z.2⟫| ≤ ‖emb z₂ - emb z‖ ^ 2 := by
      rw [sq]; exact (abs_real_inner_le_norm _ _).trans (mul_le_mul d1' d2' (norm_nonneg _) n2)
    have s3 : |⟪z.1, (z₁.2 : E) + z₂.2 - (2 : ℝ) • (z.2 : E)⟫| ≤ b * ‖emb z₁ + emb z₂ - (2 : ℝ) • emb z‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul h d4 (norm_nonneg _) b0)
    have s4 : |⟪z₁.1 + z₂.1 - (2 : ℝ) • z.1, (z.2 : E)⟫| ≤ ‖emb z₁ + emb z₂ - (2 : ℝ) • emb z‖ := (inner_dir_abs _ _).trans d3
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add s1 s2)) ((abs_add_le _ _).trans (add_le_add s3 s4))).trans ?_)
    nlinarith [mul_nonneg b0 n0]

/-- A function with bounds in terms of a function of exponential growth belongs to the class. -/
theorem Sm.of_bound {F : Phase E → ℝ} {g : ℝ → ℝ} (hg : EB g) (h0 : ∀ z, |F z| ≤ g ‖z.1‖)
    (h1 : ∀ b, ∀ z z' : Phase E, ‖z.1‖ ≤ b → ‖z'.1‖ ≤ b → |F z - F z'| ≤ g b * ‖red z - red z'‖)
    (h2 : ∀ b, ∀ z z₁ z₂ : Phase E, ‖z.1‖ ≤ b → ‖z₁.1‖ ≤ b → ‖z₂.1‖ ≤ b →
      |F z₁ + F z₂ - 2 * F z| ≤ g b * (‖emb z₁ - emb z‖ ^ 2 + ‖emb z₂ - emb z‖ ^ 2 + ‖emb z₁ + emb z₂ - (2 : ℝ) • emb z‖)) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ Sm C B F := by
  obtain ⟨C, B, C0, B0, h⟩ := hg
  refine ⟨C, B, C0, B0, fun z => (h0 z).trans ((le_abs_self _).trans (h _ (norm_nonneg _))), fun b z z' hz hz' => ?_, fun b z z₁ z₂ hz hz1 hz2 => ?_⟩
  · exact (h1 b z z' hz hz').trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (h _ ((norm_nonneg _).trans hz))) (norm_nonneg _))
  · exact (h2 b z z₁ z₂ hz hz1 hz2).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (h _ ((norm_nonneg _).trans hz))) (by positivity))

/-- Functions of `(|x|², x·u)` with quadratic growth. -/
theorem Sm.of_red {g : ℝ × ℝ → ℝ} (g0 : ∀ z : Phase E, |g (red z)| ≤ ‖z.1‖ ^ 2)
    (g1 : ∀ (b : ℝ) (p p' : ℝ × ℝ), |p.2| ≤ b → |p'.2| ≤ b → |g p - g p'| ≤ (1 + 2 * b) * ‖p - p'‖)
    (g2 : ∀ (b : ℝ) (p p₁ p₂ : ℝ × ℝ), |p.2| ≤ b → |g p₁ + g p₂ - 2 * g p| ≤ (1 + 2 * b) * ‖p₁ + p₂ - (2 : ℝ) • p‖ + (‖p₁ - p‖ ^ 2 + ‖p₂ - p‖ ^ 2)) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ Sm C B fun z : Phase E => g (red z) := by
  have e : EB fun b => b ^ 2 + 2 * (1 + 2 * b) ^ 2 := (EB.id.pow 2).add ((EB.const 2).mul (((EB.const 1).add ((EB.const 2).mul EB.id)).pow 2))
  have qb : ∀ {b : ℝ} (z : Phase E), ‖z.1‖ ≤ b → |(red z).2| ≤ b := fun z hz => (ShadowRate.abs_q_le z).trans hz
  refine Sm.of_bound e (fun z => (g0 z).trans (by have := sq_nonneg (1 + 2 * ‖z.1‖); linarith)) (fun b z z' hz hz' => ?_) fun b z z₁ z₂ hz hz1 hz2 => ?_
  · have b0 : 0 ≤ b := (norm_nonneg _).trans hz
    refine (g1 b _ _ (qb z hz) (qb z' hz')).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    nlinarith
  · have b0 : 0 ≤ b := (norm_nonneg _).trans hz
    refine (g2 b _ _ _ (qb z hz)).trans ?_
    have r1 := red_d1 hz hz1
    have r2 := red_d1 hz hz2
    have r3 := red_d2 z₁ z₂ hz
    have s1 := pow_le_pow_left₀ (norm_nonneg _) r1 2
    have s2 := pow_le_pow_left₀ (norm_nonneg _) r2 2
    have n0 := norm_nonneg (emb z₁ + emb z₂ - (2 : ℝ) • emb z)
    have n1 := sq_nonneg ‖emb z₁ - emb z‖
    have n2 := sq_nonneg ‖emb z₂ - emb z‖
    rw [mul_pow] at s1 s2
    generalize ‖emb z₁ - emb z‖ ^ 2 = u1 at *
    generalize ‖emb z₂ - emb z‖ ^ 2 = u2 at *
    generalize ‖emb z₁ + emb z₂ - (2 : ℝ) • emb z‖ = u3 at *
    obtain ⟨P, hP⟩ : ∃ P, P = 1 + 2 * b := ⟨_, rfl⟩
    rw [← hP] at s1 s2 r3 ⊢
    have P1 : 1 ≤ P := by rw [hP]; linarith
    have PP : P ≤ P ^ 2 := le_self_pow₀ P1 (by norm_num)
    have s3 := mul_le_mul_of_nonneg_left r3 (show 0 ≤ P by linarith)
    have t1 := mul_le_mul_of_nonneg_right PP (show 0 ≤ u1 + u2 by linarith)
    have t2 : 0 ≤ b ^ 2 * (u1 + u2 + u3) := by positivity
    have t3 : 0 ≤ P ^ 2 * u3 := by positivity
    calc _ ≤ P * (P * u3 + (u1 + u2)) + (P ^ 2 * u1 + P ^ 2 * u2) := add_le_add s3 (add_le_add s1 s2)
      _ = P ^ 2 * u3 + P * (u1 + u2) + P ^ 2 * (u1 + u2) := by ring
      _ ≤ _ := by linarith

/-- The functions `G_θ` belong to the class, uniformly for bounded `θ`. -/
theorem Gf_sm (Θ : ℝ) : ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ θ, |θ| ≤ Θ → Sm C B (Gf θ : Phase E → ℝ) := by
  have qb : ∀ z : Phase E, (⟪z.1, (z.2 : E)⟫ : ℝ) ^ 2 ≤ ‖z.1‖ ^ 2 := fun z => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (inner_dir_abs _ _) 2
  obtain ⟨C₁, B₁, C10, B10, h1⟩ := Sm.of_red (E := E) (g := mR) (fun z => by
      have := qb z
      simp only [mR, red]
      rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg (⟪z.1, (z.2 : E)⟫ : ℝ)])
    (fun b p p' h h' => mR_1 h h') fun b p p₁ p₂ h => mR_2 h
  obtain ⟨C₂, B₂, C20, B20, h2⟩ := Sm.of_red (E := E) (g := Prod.fst) (fun z => by simp only [red]; rw [abs_of_nonneg (sq_nonneg _)])
    (fun b p p' h h' => by
      have : |p.1 - p'.1| ≤ ‖p - p'‖ := norm_fst_le (p - p')
      have b0 : 0 ≤ b := (abs_nonneg _).trans h
      nlinarith [norm_nonneg (p - p')])
    fun b p p₁ p₂ h => by
      have : |p₁.1 + p₂.1 - 2 * p.1| ≤ ‖p₁ + p₂ - (2 : ℝ) • p‖ := norm_fst_le (p₁ + p₂ - (2 : ℝ) • p)
      have b0 : 0 ≤ b := (abs_nonneg _).trans h
      nlinarith [norm_nonneg (p₁ + p₂ - (2 : ℝ) • p), sq_nonneg ‖p₁ - p‖, sq_nonneg ‖p₂ - p‖]
  refine ⟨|cc / 12| * C₁ + |Θ| * C₂, B₁ + B₂, by positivity, by positivity, fun θ hθ => ?_⟩
  have k := (h1.smul (cc / 12)).add (by positivity) B10 (by positivity) B20 (h2.smul (-(θ / 2)))
  refine Sm.mono k (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ C20)) le_rfl
  rw [abs_neg, abs_div, abs_two]
  have := hθ.trans (le_abs_self Θ)
  linarith [abs_nonneg θ]

/-- A function of the position that is Lipschitz in `|x|²` with second differences `O(|v|²)` belongs to the class. -/
theorem Sm.of_pos {a : E → ℝ} {A lam C B : ℝ} (A0 : 0 ≤ A) (l0 : 0 ≤ lam) (C0 : 0 ≤ C) (B0 : 0 ≤ B) (ba : ∀ x, |a x| ≤ A * exp (lam * ‖x‖))
    (h1 : ∀ b, ∀ x y : E, ‖x‖ ≤ b → ‖y‖ ≤ b → |a x - a y| ≤ C * exp (B * b) * |‖x‖ ^ 2 - ‖y‖ ^ 2|)
    (h2 : ∀ b, ∀ x v : E, ‖x + v‖ ≤ b → ‖x - v‖ ≤ b → |a (x + v) + a (x - v) - 2 * a x| ≤ C * exp (B * b) * ‖v‖ ^ 2) :
    ∃ C' B' : ℝ, 0 ≤ C' ∧ 0 ≤ B' ∧ Sm C' B' fun z : Phase E => a z.1 := by
  have e : EB fun b => A * exp (lam * b + 0) + C * exp (B * b + 0) * (1 + 2 * b) :=
    ((EB.const _).mul (EB.exp l0 _)).add (((EB.const _).mul (EB.exp B0 _)).mul ((EB.const 1).add ((EB.const 2).mul EB.id)))
  refine Sm.of_bound e (fun z => ?_) (fun b z z' hz hz' => ?_) fun b z z₁ z₂ hz hz1 hz2 => ?_
  · have x0 := norm_nonneg z.1
    have : 0 ≤ C * exp (B * ‖z.1‖ + 0) * (1 + 2 * ‖z.1‖) := by positivity
    have := ba z.1
    rw [add_zero, add_zero]
    rw [add_zero] at *
    linarith
  · have b0 : 0 ≤ b := (norm_nonneg _).trans hz
    refine (h1 b _ _ hz hz').trans (mul_le_mul ?_ (norm_fst_le (red z - red z')) (abs_nonneg _) (by positivity))
    rw [add_zero, add_zero]
    have : 0 ≤ A * exp (lam * b) := by positivity
    have : 0 ≤ C * exp (B * b) * (2 * b) := by positivity
    linarith
  · have b0 : 0 ≤ b := (norm_nonneg _).trans hz
    have d1 : ‖z₁.1 - z.1‖ ≤ ‖emb z₁ - emb z‖ := norm_fst_le (emb z₁ - emb z)
    have d1' : ‖z₂.1 - z.1‖ ≤ ‖emb z₂ - emb z‖ := norm_fst_le (emb z₂ - emb z)
    have d3 : ‖z₁.1 + z₂.1 - (2 : ℝ) • z.1‖ ≤ ‖emb z₁ + emb z₂ - (2 : ℝ) • emb z‖ := norm_fst_le (emb z₁ + emb z₂ - (2 : ℝ) • emb z)
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = (1 / 2 : ℝ) • (z₁.1 + z₂.1) := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = (1 / 2 : ℝ) • (z₁.1 - z₂.1) := ⟨_, rfl⟩
    have e1 : x₀ + v = z₁.1 := by rw [hx₀, hv]; module
    have e2 : x₀ - v = z₂.1 := by rw [hx₀, hv]; module
    have nx : ‖x₀‖ ≤ b := by
      rw [hx₀, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [norm_add_le z₁.1 z₂.1]
    have nv : ‖v‖ ^ 2 ≤ ‖emb z₁ - emb z‖ ^ 2 + ‖emb z₂ - emb z‖ ^ 2 := by
      have k : ‖v‖ ≤ 1 / 2 * (‖emb z₁ - emb z‖ + ‖emb z₂ - emb z‖) := by
        rw [hv, norm_smul, Real.norm_of_nonneg (by norm_num), show z₁.1 - z₂.1 = (z₁.1 - z.1) - (z₂.1 - z.1) by abel]
        have := norm_sub_le (z₁.1 - z.1) (z₂.1 - z.1)
        linarith
      have := pow_le_pow_left₀ (norm_nonneg _) k 2
      nlinarith [sq_nonneg (‖emb z₁ - emb z‖ - ‖emb z₂ - emb z‖), sq_nonneg (‖emb z₁ - emb z‖ + ‖emb z₂ - emb z‖)]
    have k1 := h2 b x₀ v (by rwa [e1]) (by rwa [e2])
    rw [e1, e2] at k1
    have k2 := h1 b x₀ z.1 nx hz
    have k3 : |‖x₀‖ ^ 2 - ‖z.1‖ ^ 2| ≤ b * ‖emb z₁ + emb z₂ - (2 : ℝ) • emb z‖ := by
      rw [show ‖x₀‖ ^ 2 - ‖z.1‖ ^ 2 = (‖x₀‖ - ‖z.1‖) * (‖x₀‖ + ‖z.1‖) by ring, abs_mul, abs_of_nonneg (show 0 ≤ ‖x₀‖ + ‖z.1‖ by positivity)]
      have k : |‖x₀‖ - ‖z.1‖| ≤ 1 / 2 * ‖emb z₁ + emb z₂ - (2 : ℝ) • emb z‖ := by
        refine (abs_norm_sub_norm_le _ _).trans ?_
        rw [show x₀ - z.1 = (1 / 2 : ℝ) • (z₁.1 + z₂.1 - (2 : ℝ) • z.1) by rw [hx₀]; module, norm_smul, Real.norm_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left d3 (by norm_num)
      calc _ ≤ 1 / 2 * ‖emb z₁ + emb z₂ - (2 : ℝ) • emb z‖ * (b + b) := mul_le_mul k (add_le_add nx hz) (by positivity) (by positivity)
        _ = _ := by ring
    have n3 := norm_nonneg (emb z₁ + emb z₂ - (2 : ℝ) • emb z)
    generalize ‖emb z₁ + emb z₂ - (2 : ℝ) • emb z‖ = s3 at *
    generalize ‖emb z₁ - emb z‖ ^ 2 = s1 at *
    generalize ‖emb z₂ - emb z‖ ^ 2 = s2 at *
    have n12 : 0 ≤ s1 + s2 := (sq_nonneg _).trans nv
    rw [add_zero, add_zero]
    obtain ⟨T, hT⟩ : ∃ T, T = C * exp (B * b) := ⟨_, rfl⟩
    rw [← hT] at k1 k2 ⊢
    have T0 : 0 ≤ T := by rw [hT]; positivity
    have k4 := mul_le_mul_of_nonneg_left nv T0
    have k5 := mul_le_mul_of_nonneg_left k3 T0
    have ed : a z₁.1 + a z₂.1 - 2 * a z.1 = (a z₁.1 + a z₂.1 - 2 * a x₀) + 2 * (a x₀ - a z.1) := by ring
    rw [ed]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    have g1 : 0 ≤ A * exp (lam * b) * (s1 + s2 + s3) := by positivity
    have g2 : 0 ≤ T * s3 := by positivity
    have g3 : 0 ≤ T * (2 * b) * (s1 + s2) := by positivity
    linarith

end members

end RTS.CausticOne
