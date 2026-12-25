import RTS.Bias.ShortTrajectories.ShortCleanBias

/-!
# The clean bias for short trajectories on the standard Gaussian (paper: `thm:clean-general`(iii))

Along the flow `R = |x|²` and `q = x · u` satisfy `R' = 2q` and `q' = 1 - c (R - q²)`. This gives the second derivatives along the flow of the powers of `R` and of the
correction `φ = α + β c (R - q²)`, and `gen_mean` gives the moments of `R`.

* `lim_gauss`: `a₀ = -(β c/(2 (D + 2))) (|x|⁴ - D (D + 2))` solves the limit equation for every splitting.
* `gauss_general`: the leading bias of `|x|²` tends to `-2 β c D`, which is `-D/(6 (D - 1))` for DKD and `D/(12 (D - 1))` for KDK.
* `smooth_L0`: the Gaussian satisfies all the hypotheses.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal ContDiff Laplacian

namespace RTS.GapGauss

open Sampler FlowMap BiasTame BiasSource BiasKernel BiasMain BiasPot BiasErgodic BiasGauss GapGrow GapSmall GapExp GapFirst GapSecond GapBias GapClean ShadowWord
open GaussianStart ShadowGauss
open FlowOmega (lieN)
open ShadowDensity (fld)
open ShadowThm (scr Hess)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian potential has derivatives of every order that grow at most exponentially. -/
theorem smooth_L0 (n : ℕ) : Gx n (L0 : E → ℝ) := by
  have := ((Gx.sq (E := E) n).smul_const (1 / 2)).add (Gx.const n (Module.finrank ℝ E / 2 * log (2 * π)))
  refine (iff_of_eq (congrArg (Gx n) (funext fun x => ?_))).mp this
  rw [L0, smul_eq_mul]; ring

/-! ### The two coordinates of the flow -/

/-- The value of the second derivative along the flow from the derivatives of the function along one trajectory. -/
theorem second_along {F : E → E} (hl : LocallyLipschitz F) (hF : ContDiff ℝ (1 : ℕ) F) {g : E × E → ℝ} (hg : ContDiff ℝ (2 : ℕ) g) (z : Phase E) {g1 : ℝ → ℝ} {g2 : ℝ}
    (h1 : ∀ t, HasDerivAt (fun t => g (emb (flow F t z))) (g1 t) t) (h2 : HasDerivAt g1 g2 0) : lieN F g 2 (emb z) = g2 := by
  have e1 : (fun t => lieN F g 1 (emb (flow F t z))) = g1 := funext fun t =>
    (TextCleanMisc.lie_deriv (n := 1) hl hF hg (k := 0) (by norm_num) z t).unique (h1 t)
  have d := TextCleanMisc.lie_deriv (n := 1) hl hF hg (k := 1) (by norm_num) z 0
  rw [e1] at d
  have := d.unique h2
  rwa [flow_zero hl] at this

variable [Nontrivial E]

local notation "nn" => (cod E : ℝ)
local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- `R' = 2q` and `q' = 1 - c (R - q²)`. -/
theorem rq (z : Phase E) (t : ℝ) :
    HasDerivAt (fun t => ‖(fl (L0 : E → ℝ) t z).1‖ ^ 2) (2 * ⟪(fl L0 t z).1, ((fl L0 t z).2 : E)⟫) t ∧
    HasDerivAt (fun t => ⟪(fl (L0 : E → ℝ) t z).1, ((fl L0 t z).2 : E)⟫)
      (1 - nn⁻¹ * (‖(fl L0 t z).1‖ ^ 2 - ⟪(fl L0 t z).1, ((fl L0 t z).2 : E)⟫ ^ 2)) t := by
  have h : Tame (L0 : E → ℝ) 1 0 1 0 0 := tame_L0
  obtain ⟨d1, d2⟩ := isRay_flow (fld_lip h) z t
  constructor
  · have := d1.norm_sq
    exact this
  · refine (d1.inner ℝ d2).congr_deriv ?_
    have e : fld (scr (L0 : E → ℝ)) (flow (fld (scr L0)) t z).1 = nn⁻¹ • -(flow (fld (scr L0)) t z).1 := by rw [fld, scr_L0]
    rw [e]
    simp only [tang, inner_sub_right, inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq, norm_dir]
    rw [real_inner_comm ((flow (fld (scr L0)) t z).1) ((flow (fld (scr L0)) t z).2 : E)]
    simp only [fl]; ring

omit [Nontrivial E] in
theorem fld_one : ContDiff ℝ (1 : ℕ) (fld (scr (L0 : E → ℝ))) := ((field_of (score_of (smooth_L0 (E := E) 2))).1)

section coordinates

variable {R q : ℝ → ℝ} {c : ℝ}

/-- The derivatives of a function of `R` for `R' = 2q`, `q' = 1 - c (R - q²)`. -/
theorem der_rad (hR : ∀ t, HasDerivAt R (2 * q t) t) (hq : ∀ t, HasDerivAt q (1 - c * (R t - q t ^ 2)) t) {p p1 p2 : ℝ → ℝ} (h1 : ∀ r, HasDerivAt p (p1 r) r)
    (h2 : ∀ r, HasDerivAt p1 (p2 r) r) (t : ℝ) : HasDerivAt (fun t => p (R t)) (p1 (R t) * (2 * q t)) t ∧
      HasDerivAt (fun t => p1 (R t) * (2 * q t)) (4 * p2 (R t) * q t ^ 2 + 2 * p1 (R t) * (1 - c * (R t - q t ^ 2))) t := by
  refine ⟨(h1 (R t)).comp t (hR t), ?_⟩
  have d1 : HasDerivAt (fun t => p1 (R t)) (p2 (R t) * (2 * q t)) t := (h2 (R t)).comp t (hR t)
  have d2 : HasDerivAt (fun t => 2 * q t) (2 * (1 - c * (R t - q t ^ 2))) t := (hq t).const_mul 2
  exact (d1.fun_mul d2).congr_deriv (by ring)

/-- The derivatives of `α + β c (R - q²)`. -/
theorem der_phi (hR : ∀ t, HasDerivAt R (2 * q t) t) (hq : ∀ t, HasDerivAt q (1 - c * (R t - q t ^ 2)) t) (α β t : ℝ) :
    HasDerivAt (fun t => α + β * (c * (R t - q t ^ 2))) (2 * β * c ^ 2 * (q t * (R t - q t ^ 2))) t ∧
      HasDerivAt (fun t => 2 * β * c ^ 2 * (q t * (R t - q t ^ 2))) (2 * β * c ^ 2 * ((R t - q t ^ 2) * (1 - c * (R t - q t ^ 2) + 2 * c * q t ^ 2))) t := by
  have d0 : HasDerivAt (fun t => q t ^ 2) (2 * q t * (1 - c * (R t - q t ^ 2))) t := ((hq t).fun_pow 2).congr_deriv (by push_cast; ring)
  have d1 : HasDerivAt (fun t => R t - q t ^ 2) (2 * c * (q t * (R t - q t ^ 2))) t := ((hR t).fun_sub d0).congr_deriv (by ring)
  exact ⟨(((d1.const_mul c).const_mul β).const_add α).congr_deriv (by ring), (((hq t).fun_mul d1).const_mul (2 * β * c ^ 2)).congr_deriv (by ring)⟩

end coordinates

/-- The second derivative along the flow of a function of `R`. -/
theorem X_rad (z : Phase E) {p : ℝ → ℝ} {p1 p2 : ℝ → ℝ} (hp : ContDiff ℝ (2 : ℕ) p) (h1 : ∀ r, HasDerivAt p (p1 r) r) (h2 : ∀ r, HasDerivAt p1 (p2 r) r) :
    Xk L0 (fun y : E × E => p (‖y.1‖ ^ 2)) 2 z =
      4 * p2 (‖z.1‖ ^ 2) * ⟪z.1, (z.2 : E)⟫ ^ 2 + 2 * p1 (‖z.1‖ ^ 2) * (1 - nn⁻¹ * (‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2)) := by
  have h : Tame (L0 : E → ℝ) 1 0 1 0 0 := tame_L0
  have d := der_rad (fun t => (rq z t).1) (fun t => (rq z t).2) h1 h2
  have e := second_along (fld_lip h) fld_one (g := fun y : E × E => p (‖y.1‖ ^ 2)) (hp.comp ((contDiff_norm_sq ℝ).comp contDiff_fst)) z (fun t => (d t).1) (d 0).2
  simp only [fl_zero h] at e
  exact e

theorem phi_val (l : List Sub) (y : Phase E) : phE (L0 : E → ℝ) l (emb y) = alpha l + beta l * (nn⁻¹ * (‖y.1‖ ^ 2 - ⟪y.1, (y.2 : E)⟫ ^ 2)) := by
  have e1 : ⟪(y.2 : E), (y.2 : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir]; norm_num
  simp only [phE, emb, Hess_L0, scr_L0, ContinuousLinearMap.id_apply, inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq y.1, e1]; ring

/-- The second derivative along the flow of the correction. -/
theorem X_phi (l : List Sub) (z : Phase E) :
    Xk L0 (phE (L0 : E → ℝ) l) 2 z = 2 * beta l * nn⁻¹ ^ 2 * ((‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2) *
      (1 - nn⁻¹ * (‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2) + 2 * nn⁻¹ * ⟪z.1, (z.2 : E)⟫ ^ 2)) := by
  have h : Tame (L0 : E → ℝ) 1 0 1 0 0 := tame_L0
  have d := der_phi (fun t => (rq z t).1) (fun t => (rq z t).2) (alpha l) (beta l)
  have e := second_along (fld_lip h) fld_one (phE_growth (l := l) (n := 2) (smooth_L0 4)).1 z (fun t => by
    have := (d t).1
    rwa [← funext fun t => phi_val l (fl (L0 : E → ℝ) t z)] at this) (d 0).2
  simp only [fl_zero h] at e
  exact e

/-! ### Means over the direction -/

omit [MeasurableSpace E] [BorelSpace E] in
theorem dims (hD : 2 ≤ Module.finrank ℝ E) : (2:ℝ) ≤ dd ∧ nn = dd - 1 ∧ nn ≠ 0 := by
  have D2 : (2:ℝ) ≤ dd := by exact_mod_cast hD
  have c : nn = dd - 1 := by rw [cod, Nat.cast_sub (by omega)]; simp
  exact ⟨D2, c, by rw [c]; linarith⟩

theorem mean_q (x : E) : ∫ u : Dir E, ⟪x, (u : E)⟫ ^ 2 ∂unif E = ‖x‖ ^ 2 / dd ∧ ∫ u : Dir E, ⟪x, (u : E)⟫ ^ 4 ∂unif E = 3 * ‖x‖ ^ 4 / (dd * (dd + 2)) := by
  constructor
  · rw [← SphereMoments.second x]; simp only [real_inner_comm]
  · rw [← SphereMoments.fourth x]; simp only [real_inner_comm]

theorem int_q (x : E) (k : ℕ) (c : ℝ) : Integrable (fun u : Dir E => c * ⟪x, (u : E)⟫ ^ k) (unif E) := SphereMoments.integrable_dir (by fun_prop)

theorem mean_poly (x : E) (A B C : ℝ) : ∫ u : Dir E, (A + B * ⟪x, (u : E)⟫ ^ 2 + C * ⟪x, (u : E)⟫ ^ 4) ∂unif E =
    A + B * (‖x‖ ^ 2 / dd) + C * (3 * ‖x‖ ^ 4) / (dd * (dd + 2)) := by
  have i1 : Integrable (fun u : Dir E => A + B * ⟪x, (u : E)⟫ ^ 2) (unif E) := (integrable_const A).add (int_q x 2 B)
  have s1 : ∫ u : Dir E, (A + B * ⟪x, (u : E)⟫ ^ 2 + C * ⟪x, (u : E)⟫ ^ 4) ∂unif E =
      ∫ u : Dir E, (A + B * ⟪x, (u : E)⟫ ^ 2) ∂unif E + ∫ u : Dir E, C * ⟪x, (u : E)⟫ ^ 4 ∂unif E := integral_add i1 (int_q x 4 C)
  have s2 : ∫ u : Dir E, (A + B * ⟪x, (u : E)⟫ ^ 2) ∂unif E = ∫ _u : Dir E, A ∂unif E + ∫ u : Dir E, B * ⟪x, (u : E)⟫ ^ 2 ∂unif E :=
    integral_add (integrable_const A) (int_q x 2 B)
  rw [s1, s2, integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, (mean_q x).1, (mean_q x).2]; ring

/-- The generator on functions of `|x|²`. -/
theorem gen_rad (hD : 2 ≤ Module.finrank ℝ E) {p p1 p2 : ℝ → ℝ} (hp : ContDiff ℝ (3 : ℕ) p) (h1 : ∀ r, HasDerivAt p (p1 r) r) (h2 : ∀ r, HasDerivAt p1 (p2 r) r) (x : E) :
    gen L0 (fun y : E => p (‖y‖ ^ 2)) x = 4 * p2 (‖x‖ ^ 2) * ‖x‖ ^ 2 + 2 * p1 (‖x‖ ^ 2) * (dd - ‖x‖ ^ 2) := by
  obtain ⟨D2, c, c0⟩ := dims hD
  have d0 : dd ≠ 0 := by linarith
  have d1 : dd - 1 ≠ 0 := by linarith
  have cp : ContDiff ℝ 3 fun y : E => p (‖y‖ ^ 2) := by
    have := hp.comp (contDiff_norm_sq ℝ (E := E))
    exact_mod_cast this
  rw [gen_eq hD cp]
  have e : ∀ u : Dir E, Xk L0 (fun y : E × E => p (‖y.1‖ ^ 2)) 2 (x, u) =
      2 * p1 (‖x‖ ^ 2) * (1 - nn⁻¹ * ‖x‖ ^ 2) + (4 * p2 (‖x‖ ^ 2) + 2 * p1 (‖x‖ ^ 2) * nn⁻¹) * ⟪x, (u : E)⟫ ^ 2 := fun u => by
    rw [X_rad (x, u) (hp.of_le (by norm_num)) h1 h2]; ring
  simp only [e]
  have m := mean_poly x (2 * p1 (‖x‖ ^ 2) * (1 - nn⁻¹ * ‖x‖ ^ 2)) (4 * p2 (‖x‖ ^ 2) + 2 * p1 (‖x‖ ^ 2) * nn⁻¹) 0
  simp only [zero_mul, add_zero, zero_div] at m
  rw [m, c]
  field_simp; ring

/-- `E_u X²φ = (2 β c/D) (R - R²/(D + 2))`. -/
theorem mean_phi (hD : 2 ≤ Module.finrank ℝ E) (l : List Sub) (x : E) :
    ∫ u : Dir E, Xk L0 (phE (L0 : E → ℝ) l) 2 (x, u) ∂unif E = 2 * beta l * nn⁻¹ / dd * (‖x‖ ^ 2 - (‖x‖ ^ 2) ^ 2 / (dd + 2)) := by
  obtain ⟨D2, c, c0⟩ := dims hD
  have d0 : dd ≠ 0 := by linarith
  have d1 : dd - 1 ≠ 0 := by linarith
  have d2 : dd + 2 ≠ 0 := by linarith
  have e : ∀ u : Dir E, Xk L0 (phE (L0 : E → ℝ) l) 2 (x, u) = 2 * beta l * nn⁻¹ ^ 2 * (‖x‖ ^ 2 * (1 - nn⁻¹ * ‖x‖ ^ 2)) +
      2 * beta l * nn⁻¹ ^ 2 * (4 * nn⁻¹ * ‖x‖ ^ 2 - 1) * ⟪x, (u : E)⟫ ^ 2 + -(2 * beta l * nn⁻¹ ^ 2 * (3 * nn⁻¹)) * ⟪x, (u : E)⟫ ^ 4 := fun u => by
    rw [X_phi]; ring
  simp only [e]
  rw [mean_poly, c]
  field_simp; ring

/-! ### Moments -/

theorem pw (k : ℕ) (r : ℝ) : HasDerivAt (fun r : ℝ => r ^ (k + 1)) ((k + 1) * r ^ k) r := by simpa using hasDerivAt_pow (k + 1) r

theorem gen_pow (hD : 2 ≤ Module.finrank ℝ E) (x : E) :
    gen L0 (fun y : E => ‖y‖ ^ 2) x = 2 * dd - 2 * ‖x‖ ^ 2 ∧
    gen L0 (fun y : E => (‖y‖ ^ 2) ^ 2) x = 4 * (dd + 2) * ‖x‖ ^ 2 - 4 * (‖x‖ ^ 2) ^ 2 ∧
    gen L0 (fun y : E => (‖y‖ ^ 2) ^ 3) x = 6 * (dd + 4) * (‖x‖ ^ 2) ^ 2 - 6 * (‖x‖ ^ 2) ^ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gen_rad hD (p := fun r => r) (p1 := fun _ => 1) (p2 := fun _ => 0) contDiff_id (fun r => hasDerivAt_id r) (fun r => hasDerivAt_const r 1)]; ring
  · rw [gen_rad hD (p := fun r => r ^ 2) (p1 := fun r => 2 * r) (p2 := fun _ => 2) (contDiff_id.pow 2) (fun r => by simpa using hasDerivAt_pow 2 r)
      (fun r => by simpa using (hasDerivAt_id r).const_mul (2:ℝ))]; ring
  · rw [gen_rad hD (p := fun r => r ^ 3) (p1 := fun r => 3 * r ^ 2) (p2 := fun r => 6 * r) (contDiff_id.pow 3) (fun r => by simpa using hasDerivAt_pow 3 r)
      (fun r => ((hasDerivAt_pow 2 r).const_mul (3:ℝ)).congr_deriv (by push_cast; ring))]; ring

theorem g4 : Gx 4 (fun y : E => (‖y‖ ^ 2) ^ 2) := by simpa only [pow_two] using (Gx.sq (E := E) 4).mul (Gx.sq 4)

theorem g6 : Gx 4 (fun y : E => (‖y‖ ^ 2) ^ 3) := by
  have := ((Gx.sq (E := E) 4).mul (Gx.sq 4)).mul (Gx.sq 4)
  refine (iff_of_eq (congrArg (Gx 4) (funext fun x => ?_))).mp this
  ring

/-- The moments of `|x|²` under the Gaussian, from `E Λψ = 0`. -/
theorem moments (hD : 2 ≤ Module.finrank ℝ E) : ∫ x : E, ‖x‖ ^ 2 ∂pos L0 = dd ∧ ∫ x : E, (‖x‖ ^ 2) ^ 2 ∂pos L0 = dd * (dd + 2) ∧
    ∫ x : E, (‖x‖ ^ 2) ^ 3 ∂pos L0 = dd * (dd + 2) * (dd + 4) := by
  have h : Tame (L0 : E → ℝ) 1 0 1 0 0 := tame_L0
  haveI := h.prob
  have i : ∀ {f : E → ℝ}, Gx 4 f → Integrable f (pos L0) := fun hf => ((eg_of hf).mem h).integrable (by norm_num)
  have i1 := i (Gx.sq (E := E) 4)
  have i2 := i (g4 (E := E))
  have i3 := i (g6 (E := E))
  have m1 := gen_mean h hD (Gx.sq (E := E) 4)
  have m2 := gen_mean h hD (g4 (E := E))
  have m3 := gen_mean h hD (g6 (E := E))
  simp only [(gen_pow hD _).1] at m1
  simp only [(gen_pow hD _).2.1] at m2
  simp only [(gen_pow hD _).2.2] at m3
  rw [integral_sub (integrable_const _) (i1.const_mul 2), integral_const, probReal_univ, one_smul, integral_const_mul] at m1
  rw [integral_sub (i1.const_mul _) (i2.const_mul 4), integral_const_mul, integral_const_mul] at m2
  rw [integral_sub (i2.const_mul _) (i3.const_mul 6), integral_const_mul, integral_const_mul] at m3
  have e1 : ∫ x : E, ‖x‖ ^ 2 ∂pos L0 = dd := by linarith
  rw [e1] at m2
  have e2 : ∫ x : E, (‖x‖ ^ 2) ^ 2 ∂pos L0 = dd * (dd + 2) := by linarith
  rw [e2] at m3
  exact ⟨e1, e2, by linarith⟩

/-- The limit of the solutions of the Poisson equation on the Gaussian. -/
noncomputable def a0 (l : List Sub) (x : E) : ℝ := -(beta l * nn⁻¹ / (2 * (dd + 2))) * ((‖x‖ ^ 2) ^ 2 - dd * (dd + 2))

theorem a0_eq (l : List Sub) : (a0 l : E → ℝ) = fun x => (fun r : ℝ => -(beta l * nn⁻¹ / (2 * (dd + 2))) * (r ^ 2 - dd * (dd + 2))) (‖x‖ ^ 2) := rfl

/-- **`thm:clean-general`(iii), the limit equation.** `a₀ = -(β c/(2 (D + 2))) (|x|⁴ - D (D + 2))` solves `Λ a₀ = -D E_u X²φ` and has mean zero. -/
theorem lim_gauss (hD : 2 ≤ Module.finrank ℝ E) (l : List Sub) : Lim (L0 : E → ℝ) l (a0 l) := by
  have h : Tame (L0 : E → ℝ) 1 0 1 0 0 := tame_L0
  haveI := h.prob
  obtain ⟨D2, c, c0⟩ := dims hD
  have dn : dd ≠ 0 := by linarith
  have d1 : dd - 1 ≠ 0 := by linarith
  have d2 : dd + 2 ≠ 0 := by linarith
  obtain ⟨m1, m2, -⟩ := moments hD
  have i2 : Integrable (fun x : E => (‖x‖ ^ 2) ^ 2) (pos L0) := ((eg_of (g4 (E := E))).mem h).integrable (by norm_num)
  refine ⟨?_, fun x => ?_, ?_⟩
  · have := ((g4 (E := E)).add (Gx.const 4 (-(dd * (dd + 2))))).smul_const (-(beta l * nn⁻¹ / (2 * (dd + 2))))
    refine (iff_of_eq (congrArg (Gx 4) (funext fun x => ?_))).mp this
    rw [a0, smul_eq_mul]; ring
  · rw [mean_phi hD l x, a0_eq l, gen_rad hD (p1 := fun r => -(beta l * nn⁻¹ / (2 * (dd + 2))) * (2 * r)) (p2 := fun _ => -(beta l * nn⁻¹ / (2 * (dd + 2))) * 2)
      (by fun_prop) (fun r => (((hasDerivAt_pow 2 r).sub_const _).const_mul _).congr_deriv (by push_cast; ring))
      (fun r => (((hasDerivAt_id r).const_mul (2:ℝ)).const_mul _).congr_deriv (by ring)), c]
    field_simp; ring
  · simp only [a0]
    rw [integral_const_mul, integral_sub i2 (integrable_const _), m2, integral_const, probReal_univ, one_smul, sub_self, mul_zero]

/-- The pairing with `|x|²`. -/
theorem pair_sq (hD : 2 ≤ Module.finrank ℝ E) (l : List Sub) : ∫ x : E, a0 l x * ‖x‖ ^ 2 ∂pos L0 = -(2 * beta l * nn⁻¹ * dd) := by
  have h : Tame (L0 : E → ℝ) 1 0 1 0 0 := tame_L0
  obtain ⟨D2, c, c0⟩ := dims hD
  have d2 : dd + 2 ≠ 0 := by linarith
  obtain ⟨m1, -, m3⟩ := moments hD
  have i1 : Integrable (fun x : E => ‖x‖ ^ 2) (pos L0) := by
    haveI := h.prob
    exact ((eg_of (Gx.sq (E := E) 4)).mem h).integrable (by norm_num)
  have i3 : Integrable (fun x : E => (‖x‖ ^ 2) ^ 3) (pos L0) := by
    haveI := h.prob
    exact ((eg_of (g6 (E := E))).mem h).integrable (by norm_num)
  have e : ∀ x : E, a0 l x * ‖x‖ ^ 2 = -(beta l * nn⁻¹ / (2 * (dd + 2))) * ((‖x‖ ^ 2) ^ 3 - dd * (dd + 2) * ‖x‖ ^ 2) := fun x => by rw [a0]; ring
  simp only [e]
  rw [integral_const_mul, integral_sub i3 (i1.const_mul _), integral_const_mul, m1, m3]
  field_simp; ring

/-- `ψ = -(|x|² - D)/2` solves `Λψ = |x|² - D`. -/
theorem gen_sq (hD : 2 ≤ Module.finrank ℝ E) (x : E) :
    gen L0 (fun y : E => -(1 / 2) * (‖y‖ ^ 2 - dd)) x = ‖x‖ ^ 2 - ∫ y : E, ‖y‖ ^ 2 ∂pos L0 := by
  rw [(moments hD).1, gen_rad hD (p := fun r => -(1 / 2) * (r - dd)) (p1 := fun _ => -(1 / 2)) (p2 := fun _ => 0) (by fun_prop)
    (fun r => (((hasDerivAt_id r).sub_const _).const_mul _).congr_deriv (by ring)) (fun r => hasDerivAt_const r _)]
  ring

theorem g_sq (n : ℕ) : Gx n fun y : E => -(1 / 2 : ℝ) * (‖y‖ ^ 2 - dd) := by
  have := ((Gx.sq (E := E) n).add (Gx.const n (-dd))).smul_const (-(1 / 2))
  refine (iff_of_eq (congrArg (Gx n) (funext fun x => ?_))).mp this
  rw [smul_eq_mul]; ring

/-- **`thm:clean-general`(iii).** On the standard Gaussian the leading bias of `|x|²` for the discrete chain tends to `-2 β c D` at the rate `S²`. -/
theorem gauss_general (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : Scheme (L0 : E → ℝ) l) :
    ∃ S₀ : ℝ, 0 < S₀ ∧ ∃ (δ : ℝ → ℝ) (C : ℝ), ∀ S, 0 < S → S ≤ S₀ → HasBias (L0 : E → ℝ) l S (fun x => ‖x‖ ^ 2) (δ S) ∧
      |δ S - -(2 * beta l * nn⁻¹ * dd)| ≤ C * S ^ 2 := by
  have h : Tame (L0 : E → ℝ) 1 0 1 0 0 := tame_L0
  obtain ⟨S₀, a, S00, -, H, -, A⟩ := clean_general h hD (smooth_L0 6) hl
  obtain ⟨-, B, -, -⟩ := A _ (lim_gauss hD l)
  have es : Eg fun x : E => ‖x‖ ^ 2 := eg_of (Gx.sq 0)
  obtain ⟨C, hC⟩ := B _ es
  refine ⟨S₀, S00, fun S => ∫ x : E, a S x * ‖x‖ ^ 2 ∂pos L0, C, fun S S0 S1 => ⟨(H S S0 S1).2.2 _ es, ?_⟩⟩
  have := hC S S0 S1
  rwa [pair_sq hD l] at this

/-- **`thm:clean-general`(iii) for the two leapfrog schemes.** The limits are `-D/(6 (D - 1))` and `D/(12 (D - 1))`. -/
theorem gauss_leapfrog (hD : 2 ≤ Module.finrank ℝ E) :
    (∃ S₀ : ℝ, 0 < S₀ ∧ ∃ (δ : ℝ → ℝ) (C : ℝ), ∀ S, 0 < S → S ≤ S₀ → HasBias (L0 : E → ℝ) (DKD 1) S (fun x => ‖x‖ ^ 2) (δ S) ∧
      |δ S - -(dd / (6 * (dd - 1)))| ≤ C * S ^ 2) ∧
    ∃ S₀ : ℝ, 0 < S₀ ∧ ∃ (δ : ℝ → ℝ) (C : ℝ), ∀ S, 0 < S → S ≤ S₀ → HasBias (L0 : E → ℝ) (KDK 1) S (fun x => ‖x‖ ^ 2) (δ S) ∧
      |δ S - dd / (12 * (dd - 1))| ≤ C * S ^ 2 := by
  have h : Tame (L0 : E → ℝ) 1 0 1 0 0 := tame_L0
  obtain ⟨D2, c, c0⟩ := dims hD
  have d1 : dd - 1 ≠ 0 := by linarith
  have e1 : -(2 * beta (DKD 1) * nn⁻¹ * dd) = -(dd / (6 * (dd - 1))) := by rw [const_DKD.2, c]; field_simp; ring
  have e2 : -(2 * beta (KDK 1) * nn⁻¹ * dd) = dd / (12 * (dd - 1)) := by rw [const_KDK.2, c]; field_simp; ring
  exact ⟨by rw [← e1]; exact gauss_general hD (scheme_DKD h hD), by rw [← e2]; exact gauss_general hD (scheme_KDK h hD)⟩

end RTS.GapGauss
