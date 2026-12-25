import RTS.Adjusted.GeneralAcceptance.GaussianPoincare
import RTS.Adjusted.GeneralAcceptance.SphereExtension
import RTS.HighDim.MeanField.ProductStationaryLaw

/-!
# Calculus on the unit sphere (paper: `thm:acceptance`)

Three facts about the uniform law `unif E` on the unit sphere of a Euclidean space of dimension `D`. They are stated for functions on `E`
that are `C¹` at the points of the sphere. Only the values on the sphere and the derivatives along the sphere enter.

* `div`: the divergence theorem, `(D - 1) ∫ ⟪u, V u⟫ = ∫ ∑ᵢ ⟪bᵢ, DV(u)[P bᵢ]⟫` with the projection `P x = x - ⟪u, x⟫ u` on the tangent space.
  `div_basis` is the same for any orthonormal basis, and `parts` is the integration by parts for one direction.
* `poincare`: the Poincaré inequality, `(D - 1) ∫ f² ≤ ∫ G²` if `f` has mean zero and `G` bounds its gradient along the sphere.
  The constant `D - 1` is sharp: linear functions give equality (`linear`). `poincare_var` is the form without the condition on the mean, and
  `poincare_odd` the form for odd functions.
* `revHolder`: the reverse Hölder inequality, `∫ e^{-2a} ≤ 2 (∫ e^{-a})²` if the gradient of `a` along the sphere is at most `ℓ` with
  `2 ℓ² ≤ D - 1`. The general form is `revHolder_gen`, with the factor `(1 - ℓ² / (D - 1))⁻¹` in place of `2`.

Proof of the Poincaré inequality. Let `X` be a standard normal vector. Its norm and its direction are independent, and the direction is
uniform (`polar_law`). Apply the Gaussian Poincaré inequality (`gauss_poincare`) to `g(x) = k(|x|) f(x/|x|)`. Then `E g = 0`,
`E g² = E k(|X|)² ∫ f²`, and `|∇g|² ≤ k'(ρ)² f² + (k(ρ)/ρ)² G²`. For `k(ρ) → ρ` this becomes `D ∫ f² ≤ ∫ f² + ∫ G²`.

The modules: `AccSphereGauss` has the Gaussian inequality, `AccSphereExt` the extension `k(|x|) f(x/|x|)`, and this module the theorems.
-/

open Real MeasureTheory Measure ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

namespace RTS.AccSphere

open Sampler AccDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Functions on the sphere -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A function on `E` that is continuous at the points of the sphere is continuous on the sphere. -/
theorem cont_dir {F : Type*} [TopologicalSpace F] {f : E → F} (hf : ∀ u : Dir E, ContinuousAt f u) : Continuous fun u : Dir E => f u :=
  continuous_iff_continuousAt.mpr fun u => ContinuousAt.comp (g := f) (hf u) continuous_subtype_val.continuousAt

/-- Continuous functions on the sphere are integrable. -/
theorem int_dir [Nontrivial E] {F : Type*} [NormedAddCommGroup F] {f : Dir E → F} (cf : Continuous f) : Integrable f (unif E) :=
  cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The uniform law is invariant under `u ↦ -u`. -/
theorem int_neg (f : Dir E → ℝ) : ∫ u, f (-u) ∂unif E = ∫ u, f u ∂unif E :=
  unif_neg.integral_comp (Homeomorph.neg (Dir E)).measurableEmbedding f

/-- The mean of an odd function is zero. -/
theorem int_odd {f : Dir E → ℝ} (h : ∀ u, f (-u) = -f u) : ∫ u, f u ∂unif E = 0 := by
  have := int_neg f
  simp only [h, integral_neg] at this
  linarith

/-! ### The divergence theorem -/

/-- **Integration by parts on the sphere** in one direction: `∫ Df(u)[a - ⟪u, a⟫ u] = (D - 1) ∫ ⟪u, a⟫ f(u)`. -/
theorem parts (a : E) {f : E → ℝ} (hf : ∀ u : Dir E, ContDiffAt ℝ 1 f u) :
    ∫ u : Dir E, fderiv ℝ f u (a - ⟪(u : E), a⟫ • (u : E)) ∂unif E = (cod E : ℝ) * ∫ u : Dir E, ⟪(u : E), a⟫ * f u ∂unif E := by
  obtain ⟨W, hW⟩ : ∃ W, W = ext (cut 0) f := ⟨_, rfl⟩
  have cW : ContDiff ℝ 1 W := by
    rw [hW]; exact ext_contDiff (cut_contDiff 0) (cut_zero 0) fun u hu => hf ⟨u, by simpa using hu⟩
  have v : ∀ u : Dir E, W u = f u := fun u => by rw [hW]; exact ext_unit (cut_one 0) f (norm_dir u)
  have d : ∀ u : Dir E, tang a W u = fderiv ℝ f u (a - ⟪(u : E), a⟫ • (u : E)) := fun u => by
    rw [tang, hW]
    exact ext_fderiv_unit (cut_one 0) ((cut_contDiff 0).differentiable (by norm_num) 1) (norm_dir u) ((hf u).differentiableAt (by norm_num))
      (AccFro.tan_orth (norm_dir u) a)
  have c1 : Continuous fun u : Dir E => tang a W u :=
    (contDiff_tang (n := 0) a (by simpa using cW)).continuous.comp continuous_subtype_val
  have c2 : Continuous fun u : Dir E => (cod E : ℝ) * ⟪(u : E), a⟫ * W u := by have := cW.continuous; fun_prop
  have i : ∀ {h : Dir E → ℝ}, Continuous h → Integrable h (volume : Measure E).toSphere := fun ch =>
    ch.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_tang (volume : Measure E) a cW
  have e : ∫ u : Dir E, tang a W u ∂(volume : Measure E).toSphere = (cod E : ℝ) * ∫ u : Dir E, ⟪(u : E), a⟫ * f u ∂(volume : Measure E).toSphere := by
    rw [← integral_const_mul, ← sub_eq_zero, ← h, ← integral_sub (i c1)]
    · exact integral_congr_ae (.of_forall fun u => by simp only [v, cod]; ring)
    · exact (i c2).congr (.of_forall fun u => by simp only [v]; ring)
  simp only [d] at e
  rw [unif, integral_smul_measure, integral_smul_measure, e, smul_eq_mul, smul_eq_mul]; ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- The divergence along the sphere is continuous. -/
theorem cont_div {V : E → E} (hV : ∀ u : Dir E, ContDiffAt ℝ 1 V u) (a b : E) :
    Continuous fun u : Dir E => ⟪a, fderiv ℝ V u (b - ⟪(u : E), b⟫ • (u : E))⟫ := by
  have c : Continuous fun u : Dir E => fderiv ℝ V u := cont_dir fun u => ((hV u).fderiv_right (m := 0) (by norm_num)).continuousAt
  fun_prop

/-- **The divergence theorem on the sphere**, in any orthonormal basis. -/
theorem div_basis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {V : E → E} (hV : ∀ u : Dir E, ContDiffAt ℝ 1 V u) :
    (cod E : ℝ) * ∫ u : Dir E, ⟪(u : E), V u⟫ ∂unif E = ∫ u : Dir E, ∑ i, ⟪b i, fderiv ℝ V u (b i - ⟪(u : E), b i⟫ • (u : E))⟫ ∂unif E := by
  rcases subsingleton_or_nontrivial E with h | h
  · have : IsEmpty (Dir E) := ⟨fun u => by have := norm_dir u; rw [Subsingleton.elim (u : E) 0, norm_zero] at this; exact zero_ne_one this⟩
    simp [integral_of_isEmpty]
  have cV : Continuous fun u : Dir E => V u := cont_dir fun u => (hV u).continuousAt
  rw [integral_finsetSum _ fun i _ => int_dir (cont_div hV _ _)]
  have one : ∀ i, ∫ u : Dir E, ⟪b i, fderiv ℝ V u (b i - ⟪(u : E), b i⟫ • (u : E))⟫ ∂unif E =
      (cod E : ℝ) * ∫ u : Dir E, ⟪(u : E), b i⟫ * ⟪b i, V u⟫ ∂unif E := fun i => by
    rw [← parts (b i) (f := fun x => ⟪b i, V x⟫) fun u => contDiffAt_const.inner ℝ (hV u)]
    refine integral_congr_ae (.of_forall fun u => ?_)
    have h := ((innerSL ℝ (b i)).hasFDerivAt.comp (u : E) ((hV u).differentiableAt (by norm_num)).hasFDerivAt).fderiv
    have e : fderiv ℝ (fun x => ⟪b i, V x⟫) u = (innerSL ℝ (b i)).comp (fderiv ℝ V u) := h
    simp [e]
  simp only [one]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ => int_dir ((continuous_subtype_val.inner continuous_const).mul (continuous_const.inner cV))]
  congr 1
  exact integral_congr_ae (.of_forall fun u => (b.sum_inner_mul_inner (u : E) (V u)).symm)

/-- **The divergence theorem on the sphere**: `(D - 1) ∫ ⟪u, V u⟫ = ∫ div V`, with the divergence `∑ᵢ ⟪bᵢ, DV(u)[bᵢ - ⟪u, bᵢ⟫ u]⟫` along the
sphere. The field `V` need not be tangent to the sphere. -/
theorem div {V : E → E} (hV : ∀ u : Dir E, ContDiffAt ℝ 1 V u) : (cod E : ℝ) * ∫ u : Dir E, ⟪(u : E), V u⟫ ∂unif E =
    ∫ u : Dir E, ∑ i, ⟪stdOrthonormalBasis ℝ E i, fderiv ℝ V u (stdOrthonormalBasis ℝ E i - ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ • (u : E))⟫ ∂unif E :=
  div_basis _ hV

/-! ### Polar coordinates of a normal vector -/

/-- **Polar coordinates.** A uniform direction times an independent copy of the norm of a standard normal vector is a standard normal vector. -/
theorem polar_law [Nontrivial E] :
    MeasurePreserving (fun p : Dir E × E => ‖p.2‖ • (p.1 : E)) ((unif E).prod (stdGaussian E)) (stdGaussian E) := by
  obtain ⟨e⟩ := SphereMoments.dir_nonempty (E := E)
  have md := ProductStart.dir_meas e
  have I := (indepFun_iff_map_prod_eq_prod_map_map md.aemeasurable measurable_norm.aemeasurable).mp (MeanStart.indep_dir e)
  rw [ProductStart.dir_law e] at I
  have mf : Measurable fun p : Dir E × ℝ => p.2 • (p.1 : E) := by fun_prop
  have h1 : MeasurePreserving (Prod.map id fun x : E => ‖x‖) ((unif E).prod (stdGaussian E)) ((unif E).prod ((stdGaussian E).map fun x => ‖x‖)) :=
    (MeasurePreserving.id _).prod ⟨measurable_norm, rfl⟩
  have h2 : MeasurePreserving (fun p : Dir E × ℝ => p.2 • (p.1 : E)) ((unif E).prod ((stdGaussian E).map fun x => ‖x‖)) (stdGaussian E) := by
    refine ⟨mf, ?_⟩
    rw [← I, map_map mf (md.prodMk measurable_norm)]
    have : ((fun p : Dir E × ℝ => p.2 • (p.1 : E)) ∘ fun x : E => (ProductStart.dir e x, ‖x‖)) = id :=
      funext fun x => SphereMoments.norm_smul_dir e x
    rw [this, Measure.map_id]
  exact h2.comp h1

/-- The mean of a continuous function of a standard normal vector in polar coordinates: a uniform direction and an independent norm. -/
theorem polar_int [Nontrivial E] {F : E → ℝ} (cF : Continuous F) :
    ∫ x, F x ∂stdGaussian E = ∫ p : Dir E × E, F (‖p.2‖ • (p.1 : E)) ∂(unif E).prod (stdGaussian E) := by
  have h := integral_map (μ := (unif E).prod (stdGaussian E)) polar_law.measurable.aemeasurable (f := F) cF.aestronglyMeasurable
  rwa [polar_law.map_eq] at h

/-! ### The Poincaré inequality -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A linear function with `|L z| ≤ a |⟪u, z⟫| + b |z - ⟪u, z⟫ u|` has a squared norm of at most `a² + b²`. -/
theorem norm_sq_le {u : E} (hu : ‖u‖ = 1) {L : E →L[ℝ] ℝ} {a b : ℝ} (h : ∀ z, |L z| ≤ a * |⟪u, z⟫| + b * ‖z - ⟪u, z⟫ • u‖) :
    ‖L‖ ^ 2 ≤ a ^ 2 + b ^ 2 := by
  have n0 : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have k : ‖L‖ ≤ √(a ^ 2 + b ^ 2) := L.opNorm_le_bound (sqrt_nonneg _) fun z => by
    have p : ‖z - ⟪u, z⟫ • u‖ ^ 2 = ‖z‖ ^ 2 - |⟪u, z⟫| ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]; ring
    refine (h z).trans (le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, sq_sqrt n0]
    nlinarith [sq_nonneg (a * ‖z - ⟪u, z⟫ • u‖ - b * |⟪u, z⟫|)]
  calc ‖L‖ ^ 2 ≤ √(a ^ 2 + b ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) k 2
    _ = _ := sq_sqrt n0

/-- The inequality for the radial function `cut n` instead of the radius. -/
theorem poincare_cut [Nontrivial E] {f : E → ℝ} (hf : ∀ u : Dir E, ContDiffAt ℝ 1 f u) (h0 : ∫ u : Dir E, f u ∂unif E = 0)
    {G : Dir E → ℝ} (iG : Integrable (fun u => G u ^ 2) (unif E)) (hG : ∀ u : Dir E, ∀ w : E, ⟪(u : E), w⟫ = 0 → |fderiv ℝ f u w| ≤ G u * ‖w‖)
    {c : ℝ} {n : ℕ} (hc : ∀ {ρ : ℝ}, 0 < ρ → |deriv (cut n) ρ| ≤ c) :
    (∫ x : E, cut n ‖x‖ ^ 2 ∂stdGaussian E) * ∫ u : Dir E, f u ^ 2 ∂unif E ≤ c ^ 2 * ∫ u : Dir E, f u ^ 2 ∂unif E + ∫ u, G u ^ 2 ∂unif E := by
  obtain ⟨g, hg⟩ : ∃ g, g = ext (cut n) f := ⟨_, rfl⟩
  have cg : ContDiff ℝ 1 g := by
    rw [hg]; exact ext_contDiff (cut_contDiff n) (cut_zero n) fun u hu => hf ⟨u, by simpa using hu⟩
  have sg : HasCompactSupport g := by rw [hg]; exact ext_support (cut_support n) f
  have z0 : cut n 0 = 0 := (cut_zero n).self_of_nhds
  have ev : ∀ p : Dir E × E, g (‖p.2‖ • (p.1 : E)) = f p.1 * cut n ‖p.2‖ := fun p => by
    rw [hg, ext_polar z0 f (norm_dir p.1) (norm_nonneg _), smul_eq_mul, mul_comm]
  have P := gauss_poincare cg sg
  rw [HypoBoch.center (cg.continuous.memLp_of_hasCompactSupport sg)] at P
  have m1 : ∫ x, g x ∂stdGaussian E = 0 := by
    rw [polar_int cg.continuous]
    simp only [ev]
    rw [integral_prod_mul (fun u : Dir E => f u) fun x : E => cut n ‖x‖, h0, zero_mul]
  have m2 : ∫ x, g x ^ 2 ∂stdGaussian E = (∫ x : E, cut n ‖x‖ ^ 2 ∂stdGaussian E) * ∫ u : Dir E, f u ^ 2 ∂unif E := by
    rw [polar_int (F := fun x => g x ^ 2) (cg.continuous.pow 2)]
    simp only [ev, mul_pow]
    rw [integral_prod_mul (fun u : Dir E => f u ^ 2) fun x : E => cut n ‖x‖ ^ 2, mul_comm]
  have cf : Continuous fun u : Dir E => f u := cont_dir fun u => (hf u).continuousAt
  have i0 : Integrable (fun u : Dir E => c ^ 2 * f u ^ 2) (unif E) := int_dir (continuous_const.mul (cf.pow 2))
  have i1 : Integrable (fun u : Dir E => c ^ 2 * f u ^ 2 + G u ^ 2) (unif E) := i0.add iG
  have bd : ∀ p : Dir E × E, ‖fderiv ℝ g (‖p.2‖ • (p.1 : E))‖ ^ 2 ≤ c ^ 2 * f p.1 ^ 2 + G p.1 ^ 2 := fun ⟨u, y⟩ => by
    have hu := norm_dir u
    by_cases hy : y = 0
    · have z : fderiv ℝ g 0 = 0 := by
        have : g =ᶠ[𝓝 0] fun _ => 0 := by rw [hg]; exact ext_zero (cut_zero n) f
        rw [this.fderiv_eq]; simp
      have e : ‖fderiv ℝ g (‖y‖ • (u : E))‖ = 0 := by rw [hy, norm_zero, zero_smul, z, norm_zero]
      change ‖fderiv ℝ g (‖y‖ • (u : E))‖ ^ 2 ≤ c ^ 2 * f u ^ 2 + G u ^ 2
      rw [e, zero_pow two_ne_zero]; positivity
    · have r0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have nx : ‖‖y‖ • (u : E)‖ = ‖y‖ := by rw [norm_smul, hu, mul_one, norm_norm]
      have ux : ‖‖y‖ • (u : E)‖⁻¹ • ‖y‖ • (u : E) = u := by rw [nx, smul_smul, inv_mul_cancel₀ r0.ne', one_smul]
      have x0 : ‖y‖ • (u : E) ≠ 0 := norm_ne_zero_iff.mp (by rw [nx]; exact r0.ne')
      have D := ext_fderiv (k := cut n) (f := f) x0 ((cut_contDiff n).differentiable (by norm_num) _)
        (by rw [ux]; exact (hf u).differentiableAt (by norm_num))
      rw [ux, nx] at D
      have q : |cut n ‖y‖ / ‖y‖| ≤ 1 := by
        obtain ⟨a, b⟩ := cut_le n r0.le
        rw [abs_of_nonneg (div_nonneg a r0.le), div_le_one r0]; exact b
      have t : ∀ z : E, |fderiv ℝ f u (z - ⟪(u : E), z⟫ • (u : E))| ≤ |G u| * ‖z - ⟪(u : E), z⟫ • (u : E)‖ := fun z =>
        (hG u _ (AccFro.tan_orth hu z)).trans (by gcongr; exact le_abs_self _)
      have k := norm_sq_le hu (L := fderiv ℝ g (‖y‖ • (u : E))) (a := c * |f u|) (b := |G u|) fun z => by
        rw [hg, D]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [smul_eq_mul, abs_mul, abs_mul]
          calc _ ≤ c * |⟪(u : E), z⟫| * |f u| := by gcongr; exact hc r0
            _ = _ := by ring
        · rw [smul_eq_mul, abs_mul]
          calc _ ≤ 1 * (|G u| * ‖z - ⟪(u : E), z⟫ • (u : E)‖) := by gcongr; exact t z
            _ = _ := one_mul _
      rwa [mul_pow, sq_abs, sq_abs] at k
  have m3 : ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂stdGaussian E ≤ c ^ 2 * ∫ u : Dir E, f u ^ 2 ∂unif E + ∫ u, G u ^ 2 ∂unif E := by
    rw [polar_int (F := fun x => ‖fderiv ℝ g x‖ ^ 2) ((cg.continuous_fderiv (by norm_num)).norm.pow 2)]
    refine (integral_mono_of_nonneg (.of_forall fun p => by positivity) (i1.comp_fst (stdGaussian E)) (.of_forall bd)).trans_eq ?_
    rw [integral_fun_fst (fun u : Dir E => c ^ 2 * f u ^ 2 + G u ^ 2), probReal_univ, one_smul, integral_add i0 iG,
      integral_const_mul]
  rw [m1, m2] at P
  linarith

/-- **The Poincaré inequality on the sphere** with the sharp constant `D - 1`. The function `f` has mean zero, and `G u` bounds its derivatives
along the sphere at `u`. -/
theorem poincare (hD : 2 ≤ Module.finrank ℝ E) {f : E → ℝ} (hf : ∀ u : Dir E, ContDiffAt ℝ 1 f u) (h0 : ∫ u : Dir E, f u ∂unif E = 0)
    {G : Dir E → ℝ} (iG : Integrable (fun u => G u ^ 2) (unif E)) (hG : ∀ u : Dir E, ∀ w : E, ⟪(u : E), w⟫ = 0 → |fderiv ℝ f u w| ≤ G u * ‖w‖) :
    (cod E : ℝ) * ∫ u : Dir E, f u ^ 2 ∂unif E ≤ ∫ u, G u ^ 2 ∂unif E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨S, S0, hS⟩ := cut_deriv
  have key : ∀ n : ℕ, (∫ x : E, cut n ‖x‖ ^ 2 ∂stdGaussian E) * ∫ u : Dir E, f u ^ 2 ∂unif E ≤
      (1 + S * (1 / ((n : ℝ) + 1))) ^ 2 * ∫ u : Dir E, f u ^ 2 ∂unif E + ∫ u, G u ^ 2 ∂unif E := fun n =>
    poincare_cut hf h0 iG hG fun h => (hS n h).trans_eq (by rw [mul_one_div])
  have l1 : Tendsto (fun n : ℕ => ∫ x : E, cut n ‖x‖ ^ 2 ∂stdGaussian E) atTop (𝓝 (∫ x : E, ‖x‖ ^ 2 ∂stdGaussian E)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖x‖ ^ 2) (fun n => ?_) (ChiMoments.integrable_norm 2) (fun n => .of_forall fun x => ?_)
      (.of_forall fun x => ?_)
    · exact (((cut_contDiff n).continuous.comp continuous_norm).pow 2).aestronglyMeasurable
    · obtain ⟨a, b⟩ := cut_le n (norm_nonneg x)
      rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg a]
      exact pow_le_pow_left₀ a b 2
    · exact tendsto_const_nhds.congr' ((cut_eq ‖x‖).mono fun n hn => by simp only [hn])
  have l2 : Tendsto (fun n : ℕ => (1 + S * (1 / ((n : ℝ) + 1))) ^ 2) atTop (𝓝 1) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul S).const_add 1 |>.pow 2
  have h := le_of_tendsto_of_tendsto' (l1.mul_const _) ((l2.mul_const _).add_const _) key
  rw [SphereMoments.norm_moments.1] at h
  have e : (cod E : ℝ) = Module.finrank ℝ E - 1 := by rw [cod, Nat.cast_sub (by omega), Nat.cast_one]
  rw [e]; linarith

/-- The Poincaré inequality for the variance. -/
theorem poincare_var (hD : 2 ≤ Module.finrank ℝ E) {f : E → ℝ} (hf : ∀ u : Dir E, ContDiffAt ℝ 1 f u) {G : Dir E → ℝ}
    (iG : Integrable (fun u => G u ^ 2) (unif E)) (hG : ∀ u : Dir E, ∀ w : E, ⟪(u : E), w⟫ = 0 → |fderiv ℝ f u w| ≤ G u * ‖w‖) :
    (cod E : ℝ) * (∫ u : Dir E, f u ^ 2 ∂unif E - (∫ u : Dir E, f u ∂unif E) ^ 2) ≤ ∫ u, G u ^ 2 ∂unif E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ u : Dir E, f u ∂unif E := ⟨_, rfl⟩
  have cf : Continuous fun u : Dir E => f u := cont_dir fun u => (hf u).continuousAt
  have i1 : Integrable (fun u : Dir E => f u) (unif E) := int_dir cf
  have i2 : Integrable (fun u : Dir E => f u ^ 2) (unif E) := int_dir (cf.pow 2)
  have h := poincare hD (f := fun x => f x - m) (fun u => (hf u).sub contDiffAt_const)
    (by rw [integral_sub i1 (integrable_const _), integral_const, probReal_univ, one_smul, hm, sub_self]) iG
    fun u w hw => by rw [fderiv_sub_const]; exact hG u w hw
  have e : ∫ u : Dir E, (f u - m) ^ 2 ∂unif E = ∫ u : Dir E, f u ^ 2 ∂unif E - m ^ 2 := by
    have : ∀ u : Dir E, (f u - m) ^ 2 = f u ^ 2 - (2 * m * f u - m ^ 2) := fun u => by ring
    have i3 : Integrable (fun u : Dir E => 2 * m * f u) (unif E) := i1.const_mul _
    have i4 : Integrable (fun u : Dir E => 2 * m * f u - m ^ 2) (unif E) := i3.sub (integrable_const _)
    simp only [this]
    rw [integral_sub i2 i4, integral_sub i3 (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul, ← hm]
    ring
  rwa [e, hm] at h

/-- The Poincaré inequality for odd functions. -/
theorem poincare_odd (hD : 2 ≤ Module.finrank ℝ E) {f : E → ℝ} (hf : ∀ u : Dir E, ContDiffAt ℝ 1 f u) (odd : ∀ u : Dir E, f (-u) = -f u)
    {G : Dir E → ℝ} (iG : Integrable (fun u => G u ^ 2) (unif E)) (hG : ∀ u : Dir E, ∀ w : E, ⟪(u : E), w⟫ = 0 → |fderiv ℝ f u w| ≤ G u * ‖w‖) :
    (cod E : ℝ) * ∫ u : Dir E, f u ^ 2 ∂unif E ≤ ∫ u, G u ^ 2 ∂unif E :=
  poincare hD hf (int_odd (f := fun u : Dir E => f u) odd) iG hG

/-- **The constant is sharp.** For a linear function `⟪a, u⟫` the Poincaré inequality is an equality, and the length of the gradient along the
sphere is `|a - ⟪u, a⟫ u|`. This is the divergence theorem for the field `V x = ⟪a, x⟫ a`. -/
theorem linear [Nontrivial E] (a : E) : (cod E : ℝ) * ∫ u : Dir E, ⟪a, (u : E)⟫ ^ 2 ∂unif E = ∫ u : Dir E, ‖a - ⟪(u : E), a⟫ • (u : E)‖ ^ 2 ∂unif E := by
  have h := div (V := fun x : E => ⟪a, x⟫ • a) fun u => ((contDiff_const.inner ℝ contDiff_id).smul contDiff_const).contDiffAt
  have d : ∀ u z : E, fderiv ℝ (fun x : E => ⟪a, x⟫ • a) u z = ⟪a, z⟫ • a := fun u z => by
    have := ((innerSL ℝ a).hasFDerivAt (x := u)).smul_const a
    have e : fderiv ℝ (fun x : E => ⟪a, x⟫ • a) u = (innerSL ℝ a).smulRight a := this.fderiv
    simp [e]
  simp only [d] at h
  refine Eq.trans ?_ (h.trans (integral_congr_ae (.of_forall fun u => ?_)))
  · congr 1
    exact integral_congr_ae (.of_forall fun u => by simp only [real_inner_smul_right, real_inner_comm a (u : E)]; ring)
  · have s1 := (stdOrthonormalBasis ℝ E).sum_inner_mul_inner a a
    have s2 := (stdOrthonormalBasis ℝ E).sum_inner_mul_inner a (u : E)
    have n : ‖a - ⟪(u : E), a⟫ • (u : E)‖ ^ 2 = ⟪a, a⟫ - ⟪a, (u : E)⟫ * ⟪(u : E), a⟫ := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_dir u, mul_one, Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq,
        real_inner_comm a (u : E)]; ring
    simp only
    rw [n, ← s1, ← s2, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_comm a (stdOrthonormalBasis ℝ E i),
      real_inner_comm (u : E) (stdOrthonormalBasis ℝ E i), real_inner_comm a (u : E)]
    ring

/-! ### The reverse Hölder inequality -/

/-- **The reverse Hölder inequality**, general form. If the derivatives of `a` along the sphere are at most `ℓ`, then
`(1 - ℓ² / (D - 1)) ∫ e^{-2a} ≤ (∫ e^{-a})²`. -/
theorem revHolder_gen (hD : 2 ≤ Module.finrank ℝ E) {a : E → ℝ} (ha : ∀ u : Dir E, ContDiffAt ℝ 1 a u) {ℓ : ℝ}
    (hl : ∀ u : Dir E, ∀ w : E, ⟪(u : E), w⟫ = 0 → |fderiv ℝ a u w| ≤ ℓ * ‖w‖) :
    ((cod E : ℝ) - ℓ ^ 2) * ∫ u : Dir E, exp (-(2 * a u)) ∂unif E ≤ cod E * (∫ u : Dir E, exp (-a u) ∂unif E) ^ 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have ca : Continuous fun u : Dir E => a u := cont_dir fun u => (ha u).continuousAt
  have h := poincare_var hD (f := fun x => exp (-a x)) (fun u => (ha u).neg.exp) (G := fun u => ℓ * exp (-a u))
    (int_dir ((continuous_const.mul (continuous_exp.comp ca.neg)).pow 2)) fun u w hw => by
      have e : fderiv ℝ (fun x => exp (-a x)) u = exp (-a u) • -fderiv ℝ a u :=
        ((ha u).differentiableAt (by norm_num)).hasFDerivAt.fun_neg.exp.fderiv
      rw [e, smul_apply, _root_.neg_apply, smul_eq_mul, abs_mul, abs_neg, abs_of_pos (exp_pos _)]
      calc _ ≤ exp (-a u) * (ℓ * ‖w‖) := by gcongr; exact hl u w hw
        _ = _ := by ring
  have sq : ∀ u : Dir E, exp (-a u) ^ 2 = exp (-(2 * a u)) := fun u => by rw [← exp_nat_mul]; congr 1; push_cast; ring
  simp only [mul_pow, sq] at h
  rw [integral_const_mul] at h
  linarith

/-- **The reverse Hölder inequality.** If the derivatives of `a` along the sphere are at most `ℓ` with `2 ℓ² ≤ D - 1`, then the second moment
of `e^{-a}` is at most twice the square of its mean. -/
theorem revHolder (hD : 2 ≤ Module.finrank ℝ E) {a : E → ℝ} (ha : ∀ u : Dir E, ContDiffAt ℝ 1 a u) {ℓ : ℝ}
    (hl : ∀ u : Dir E, ∀ w : E, ⟪(u : E), w⟫ = 0 → |fderiv ℝ a u w| ≤ ℓ * ‖w‖) (small : 2 * ℓ ^ 2 ≤ cod E) :
    ∫ u : Dir E, exp (-(2 * a u)) ∂unif E ≤ 2 * (∫ u : Dir E, exp (-a u) ∂unif E) ^ 2 := by
  have h := revHolder_gen hD ha hl
  have I0 : 0 ≤ ∫ u : Dir E, exp (-(2 * a u)) ∂unif E := integral_nonneg fun u => (exp_pos _).le
  have c1 : (0 : ℝ) < cod E := by rw [cod]; exact_mod_cast (by omega : 0 < Module.finrank ℝ E - 1)
  refine le_of_mul_le_mul_left ?_ (half_pos c1)
  calc _ ≤ ((cod E : ℝ) - ℓ ^ 2) * ∫ u : Dir E, exp (-(2 * a u)) ∂unif E := by gcongr; linarith
    _ ≤ _ := h
    _ = _ := by ring

end RTS.AccSphere
