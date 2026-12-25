import RTS.Collapse.IsotropicNoise.DensityLawUnique

/-!
# An annihilated density is constant (paper: `prop:collapse`(iii))

`density_const`: for isotropic noise `cov (K x) = a(x) I` with `a > 0`, a function `g ∈ C²` that is integrable with
respect to `ρ = e^{-β L} dx ⊗ Unif` and satisfies `∫ 𝓛 f · g dρ = 0` for all smooth `f` with compact support is
constant on `E × S`. `law_unique`: the only probability law with a `C²` density that the generator annihilates is
`ρ / ρ(1)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.AnisoOnly

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoUnique
  AnisoDirectional AnisoDensity AnisoLaw

theorem small {A B r₀ : ℝ} (h0 : 0 < r₀) (h : ∀ r, 0 < r → r ≤ r₀ → A ≤ r * B) : A ≤ 0 := by
  have t : Tendsto (fun r : ℝ => r * B) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => r * B) (𝓝 0) (𝓝 (0 * B)) := (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto t ?_
  filter_upwards [Ioc_mem_nhdsGT h0] with r hr using h r hr.1 hr.2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth bump that is `1` on the unit ball and `0` outside the ball of radius `2`. -/
theorem exists_bump : ∃ θ : E → ℝ, ContDiff ℝ 1 θ ∧ (∀ x, 0 ≤ θ x) ∧ (∀ x, θ x ≤ 1) ∧ (∀ x, ‖x‖ ≤ 1 → θ x = 1) ∧
    (∀ x, 2 ≤ ‖x‖ → θ x = 0) ∧ ∃ C, ∀ x, ‖fderiv ℝ θ x‖ ≤ C := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have h1 : ContDiff ℝ 1 (b : E → ℝ) := b.contDiff
  refine ⟨b, h1, fun x => b.nonneg, fun x => b.le_one, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · exact b.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hx)
  · exact b.zero_of_le_dist (by rw [dist_zero_right]; exact hx)
  · exact (h1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (b.hasCompactSupport.fderiv ℝ)

/-- The cutoff in phase space. -/
def cut (θ : E → ℝ) (r : ℝ) (z : E × E) : ℝ := θ (r • z.1) * θ z.2

theorem contDiff_cut {θ : E → ℝ} (h : ContDiff ℝ 1 θ) (r : ℝ) : ContDiff ℝ 1 (cut θ r) :=
  (h.comp (contDiff_fst.const_smul r)).mul (h.comp contDiff_snd)

theorem compact_cut {θ : E → ℝ} (h : ∀ x, 2 ≤ ‖x‖ → θ x = 0) {r : ℝ} (hr : 0 < r) : HasCompactSupport (cut θ r) := by
  refine HasCompactSupport.intro ((isCompact_closedBall (0 : E) (2 / r)).prod (isCompact_closedBall (0 : E) 2))
    fun z hz => ?_
  rw [Set.mem_prod, mem_closedBall_zero_iff, mem_closedBall_zero_iff, not_and_or, not_le, not_le] at hz
  rcases hz with hz | hz
  · rw [cut, h, zero_mul]
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    rw [div_lt_iff₀ hr] at hz; linarith
  · rw [cut, h _ hz.le, mul_zero]

theorem fderiv_cut {θ : E → ℝ} (h : ContDiff ℝ 1 θ) (r : ℝ) (z v : E × E) :
    fderiv ℝ (cut θ r) z v = θ (r • z.1) * fderiv ℝ θ z.2 v.2 + θ z.2 * (r * fderiv ℝ θ (r • z.1) v.1) := by
  have d := h.differentiable one_ne_zero
  have h1 : HasFDerivAt (fun z : E × E => θ (r • z.1))
      ((fderiv ℝ θ (r • z.1)).comp (r • ContinuousLinearMap.fst ℝ E E)) z :=
    (d (r • z.1)).hasFDerivAt.comp z (hasFDerivAt_fst.const_smul r)
  have h2 : HasFDerivAt (fun z : E × E => θ z.2) ((fderiv ℝ θ z.2).comp (ContinuousLinearMap.snd ℝ E E)) z :=
    (d z.2).hasFDerivAt.comp z hasFDerivAt_snd
  have h3 : fderiv ℝ (cut θ r) z = _ := (h1.mul h2).fderiv
  rw [h3]
  change θ (r • z.1) * fderiv ℝ θ z.2 v.2 + θ z.2 * fderiv ℝ θ (r • z.1) (r • v.1) = _
  rw [map_smul, smul_eq_mul]

theorem flat_cut {θ : E → ℝ} (h : ContDiff ℝ 1 θ) (h1 : ∀ x, θ x ≤ 1) (h2 : ∀ x, ‖x‖ ≤ 1 → θ x = 1) (r : ℝ)
    (z : Phase E) (v : E) : fderiv ℝ (cut θ r) (up z) (0, v) = 0 := by
  have m : IsLocalMax θ (z.2 : E) := Filter.Eventually.of_forall fun y => by
    rw [h2 _ (norm_dir z.2).le]; exact h1 y
  rw [fderiv_cut h]
  change θ (r • z.1) * fderiv ℝ θ (z.2 : E) v + θ (z.2 : E) * (r * fderiv ℝ θ (r • z.1) 0) = 0
  rw [m.fderiv_eq_zero, map_zero, _root_.zero_apply]; ring

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem F2_le {w : E → ℝ} {g : E × E → ℝ} {θ : E → ℝ} (h : ContDiff ℝ 1 θ) (h0 : ∀ x, 0 ≤ θ x) (h1 : ∀ x, θ x ≤ 1)
    (h2 : ∀ x, ‖x‖ ≤ 1 → θ x = 1) {C : ℝ} (hC : ∀ x, ‖fderiv ℝ θ x‖ ≤ C) {r : ℝ} (hr : 0 < r) (z : Phase E) :
    F2 w g (cut θ r) z ≤ r * C * (exp (-w z.1) * |g (up z)|) := by
  have a1 : |fderiv ℝ (cut θ r) (up z) ((z.2 : E), 0)| ≤ r * C := by
    rw [fderiv_cut h]
    change |θ (r • z.1) * fderiv ℝ θ (z.2 : E) 0 + θ (z.2 : E) * (r * fderiv ℝ θ (r • z.1) (z.2 : E))| ≤ _
    rw [map_zero, mul_zero, zero_add, h2 _ (norm_dir z.2).le, one_mul, abs_mul, abs_of_pos hr]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    have := (fderiv ℝ θ (r • z.1)).le_opNorm (z.2 : E)
    rw [norm_dir, mul_one] at this
    exact this.trans (hC _)
  have a2 : psi (g (up z)) * fderiv ℝ (cut θ r) (up z) ((z.2 : E), 0) ≤ |g (up z)| * (r * C) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_psi_le _) a1 (abs_nonneg _) (abs_nonneg _)
  rw [F2]
  calc _ ≤ exp (-w z.1) * (|g (up z)| * (r * C)) := mul_le_mul_of_nonneg_left a2 (exp_pos _).le
    _ = _ := by ring

theorem grad2_nonneg (g : E → ℝ) (u : E) : 0 ≤ grad2 g u := sum_nonneg fun _ _ => sq_nonneg _

/-- The dissipation term integrates to zero against every test function. -/
theorem diss_zero {c γ : ℝ} (hγ : 0 < γ) {L : E → ℝ} (hL : ContDiff ℝ 1 L) {s : E → E}
    (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) {a : E → ℝ} (ca : Continuous a) (pa : ∀ x, 0 < a x) {β : ℝ}
    (hβ : β = c * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) {g : E × E → ℝ} (hg : ContDiff ℝ 2 g)
    (ig : Integrable (fun z : Phase E => exp (-(β * L z.1)) * |g (up z)|) ((volume : Measure E).prod (unif E)))
    (eq : ∀ z : Phase E, AnisoDensity.trans c s g (up z) = γ * a z.1 * lap (fun v => g (z.1, v)) (z.2 : E))
    {φ : E × E → ℝ} (cφ : Continuous φ) (kφ : HasCompactSupport φ) :
    ∫ z, φ (up z) * (γ * a z.1 * (psi2 (g (up z)) * grad2 (fun v => g (z.1, v)) (z.2 : E)))
      ∂rho (fun x => β * L x) = 0 := by
  have cL : Continuous fun x => β * L x := continuous_const.mul hL.continuous
  have g1 : ContDiff ℝ 1 g := hg.of_le one_le_two
  obtain ⟨θ, t1, t2, t3, t4, t5, C, t6⟩ := exists_bump (E := E)
  obtain ⟨M, hM⟩ := cφ.bounded_above_of_compact_support kφ
  obtain ⟨R, hR⟩ := kφ.isCompact.isBounded.subset_closedBall (0 : E × E)
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have R0 : 0 < max R 1 := lt_max_of_lt_right one_pos
  rw [integral_rho cL.measurable, ← abs_nonpos_iff]
  refine small (r₀ := (max R 1)⁻¹) (B := M * (C * ∫ z : Phase E, exp (-(β * L z.1)) * |g (up z)|
    ∂((volume : Measure E).prod (unif E)))) (inv_pos.mpr R0) fun r hr hr' => ?_
  have k1 := contDiff_cut t1 r
  have k2 := compact_cut t5 hr
  have k3 := flat_cut t1 t3 t4 r
  have i3 := int_F3 cL γ ca g1 k1 k2
  have i2 := int_F2 cL g1 k1 k2
  have pos : ∀ z : Phase E, 0 ≤ γ * a z.1 * (psi2 (g (up z)) * grad2 (fun v => g (z.1, v)) (z.2 : E)) := fun z =>
    mul_nonneg (mul_pos hγ (pa _)).le (mul_nonneg (psi2_pos _).le (grad2_nonneg _ _))
  have b1 : ∀ z : Phase E, ‖exp (-(β * L z.1)) * (φ (up z) *
      (γ * a z.1 * (psi2 (g (up z)) * grad2 (fun v => g (z.1, v)) (z.2 : E))))‖ ≤
      M * F3 (fun x => β * L x) γ a g (cut θ r) z := fun z => by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg (pos z), F3]
    by_cases hz : up z ∈ tsupport φ
    · have a1 := hR hz
      rw [mem_closedBall_zero_iff] at a1
      have a2 : ‖z.1‖ ≤ max R 1 := (norm_fst_le (up z)).trans (a1.trans (le_max_left _ _))
      have a3 : ‖r • z.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        calc r * ‖z.1‖ ≤ (max R 1)⁻¹ * max R 1 := mul_le_mul hr' a2 (norm_nonneg _) (inv_pos.mpr R0).le
          _ = 1 := inv_mul_cancel₀ R0.ne'
      have a4 : cut θ r (up z) = 1 := by
        change θ (r • z.1) * θ (z.2 : E) = 1
        rw [t4 _ a3, t4 _ (norm_dir z.2).le, one_mul]
      rw [a4, one_mul]
      calc _ ≤ exp (-(β * L z.1)) * (M * (γ * a z.1 * (psi2 (g (up z)) * grad2 (fun v => g (z.1, v)) (z.2 : E)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM _) (pos z)) (exp_pos _).le
        _ = _ := by ring
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero, zero_mul, mul_zero]
      exact mul_nonneg M0 (mul_nonneg (exp_pos _).le (mul_nonneg (mul_nonneg (t2 _) (t2 _)) (pos z)))
  have b2 := norm_integral_le_of_norm_le (i3.const_mul M) (.of_forall b1)
  rw [integral_const_mul, dissipation hL gr ca hβ hg eq k1 k2 k3] at b2
  have b3 : ∫ z, F2 (fun x => β * L x) g (cut θ r) z ∂((volume : Measure E).prod (unif E)) ≤
      ∫ z : Phase E, r * C * (exp (-(β * L z.1)) * |g (up z)|) ∂((volume : Measure E).prod (unif E)) :=
    integral_mono i2 (ig.const_mul _) fun z => F2_le t1 t2 t3 t4 t6 hr z
  rw [integral_const_mul] at b3
  calc _ ≤ M * (r * C * ∫ z : Phase E, exp (-(β * L z.1)) * |g (up z)| ∂((volume : Measure E).prod (unif E))) :=
        b2.trans (mul_le_mul_of_nonneg_left b3 M0)
    _ = _ := by ring

/-- `prop:collapse`(iii), uniqueness in general form: for isotropic noise of positive strength an annihilated
integrable function of class `C²` is constant on phase space. -/
theorem density_const {lam c τ : ℝ} (hc : c * τ ≠ 0) (hD : 2 ≤ Module.finrank ℝ E) {L : E → ℝ} (hL : ContDiff ℝ 1 L)
    {s : E → E} (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) {K : E → E →L[ℝ] E} (hK : Continuous K) {a : E → ℝ}
    (iso : ∀ x, cov (K x) = a x • ContinuousLinearMap.id ℝ E) (pa : ∀ x, 0 < a x) {β : ℝ}
    (hβ : β = c * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) {g : E × E → ℝ} (hg : ContDiff ℝ 2 g)
    (ig : Integrable (fun z : Phase E => exp (-(β * L z.1)) * |g (up z)|) ((volume : Measure E).prod (unif E)))
    (h : ∀ f : E × E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ z, gen lam c τ s K f (up z) * g (up z) ∂rho (fun x => β * L x) = 0) :
    ∀ z z' : Phase E, g (up z) = g (up z') := by
  have hγ : 0 < (c * τ) ^ 2 / 2 := by positivity
  have ca := continuous_strength hK iso
  have g1 : ContDiff ℝ 1 g := hg.of_le one_le_two
  have dg := g1.differentiable one_ne_zero
  have eq := pointwise hL gr hK iso hβ hg h
  have gx : ∀ x, ContDiff ℝ 2 fun v => g (x, v) := fun x => hg.comp (contDiff_const.prodMk contDiff_id)
  -- the tangent gradient vanishes
  have cH : Continuous fun z : E × E => (c * τ) ^ 2 / 2 * a z.1 *
      (psi2 (g z) * grad2 (fun v => g (z.1, v)) z.2) :=
    (continuous_const.mul (ca.comp continuous_fst)).mul
      ((continuous_psi2.comp hg.continuous).mul (continuous_grad2 g1))
  have G0 : ∀ z : Phase E, grad2 (fun v => g (z.1, v)) (z.2 : E) = 0 := fun z => by
    have h1 := zero_of_test (L := fun x => β * L x) (continuous_const.mul hL.continuous) cH
      (fun φ hφ kφ => diss_zero hγ hL gr ca pa hβ hg ig eq hφ.continuous kφ) z
    have h2 : (c * τ) ^ 2 / 2 * a z.1 * (psi2 (g (up z)) * grad2 (fun v => g (z.1, v)) (z.2 : E)) = 0 := h1
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (mul_pos hγ (pa _)).ne')).resolve_left (psi2_pos _).ne'
  have T0 : ∀ x (u : Dir E) i, tang (stdOrthonormalBasis ℝ E i) (fun v => g (x, v)) (u : E) = 0 := fun x u i => by
    have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp (G0 (x, u)) i (mem_univ i)
    exact pow_eq_zero_iff two_ne_zero |>.mp h1
  have T1 : ∀ x (u : Dir E) b, tang b (fun v => g (x, v)) (u : E) = 0 := fun x u b => by
    rw [← (stdOrthonormalBasis ℝ E).sum_repr b, tang_sum]
    exact sum_eq_zero fun i _ => by rw [tang_smul, T0, mul_zero]
  -- hence `g` does not depend on the direction
  have S0 : ∀ x (u v : Dir E), g (x, (u : E)) = g (x, (v : E)) := fun x u v =>
    sphere_const hD ((gx x).differentiable two_ne_zero) (fun u hu a => T1 x ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩ a) u v
  -- the position derivative along the direction vanishes
  have D0 : ∀ x (u : Dir E), fderiv ℝ g (x, (u : E)) ((u : E), 0) = 0 := fun x u => by
    have h1 : AnisoDensity.trans c s g (up (x, u)) = _ := eq (x, u)
    have h2 : lap (fun v => g (x, v)) (u : E) = 0 := by
      refine sum_eq_zero fun i _ => tang_zero (norm_dir u) ?_ (fun v hv => T0 x ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩ i) _
      have h3 : ContDiff ℝ 1 (tang (stdOrthonormalBasis ℝ E i) fun v => g (x, v)) :=
        contDiff_tang (n := 1) _ (by rw [one_add_one_eq_two]; exact gx x)
      exact h3.differentiable one_ne_zero _
    have h4 : fderiv ℝ g (x, (u : E)) (0, proj (u : E) (s x)) = 0 := by
      have := T1 x u (s x)
      rwa [tang, slice_fderiv g1] at this
    rw [h2, mul_zero] at h1
    change fderiv ℝ g (x, (u : E)) ((u : E), 0) + c * fderiv ℝ g (x, (u : E)) (0, proj (u : E) (s x)) = 0 at h1
    rwa [h4, mul_zero, add_zero] at h1
  intro z z'
  have P0 : ∀ x, fderiv ℝ (fun x => g (x, (z'.2 : E))) x = 0 := fun x => by
    have h1 : ∀ v : E, fderiv ℝ (fun x => g (x, v)) x = (fderiv ℝ g (x, v)).comp (ContinuousLinearMap.inl ℝ E E) :=
      fun v => ((dg (x, v)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x v)).fderiv
    ext w
    rcases eq_or_ne w 0 with rfl | hw
    · rw [map_zero, map_zero]
    obtain ⟨n1, n2⟩ := polar hw
    obtain ⟨u, hu⟩ : ∃ u : Dir E, (u : E) = ‖w‖⁻¹ • w := ⟨⟨_, mem_sphere_zero_iff_norm.mpr n1⟩, rfl⟩
    have h2 : (fun x => g (x, (z'.2 : E))) = fun x => g (x, (u : E)) := funext fun x => S0 x _ _
    rw [h2, h1, ← n2, ← hu, map_smul]
    change ‖w‖ • fderiv ℝ g (x, (u : E)) ((u : E), 0) = 0
    rw [D0, smul_zero]
  have c0 := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := fun x => g (x, (z'.2 : E)))
    (fun x => (dg (x, (z'.2 : E))).comp x (differentiableAt_id.prodMk (differentiableAt_const _))) P0 z.1 z'.1
  exact (S0 z.1 z.2 z'.2).trans c0

omit [Nontrivial E] in
theorem integrable_rho {L : E → ℝ} (hL : Measurable L) (F : Phase E → ℝ) :
    Integrable F (rho L) ↔
      Integrable (fun z : Phase E => exp (-L z.1) * F z) ((volume : Measure E).prod (unif E)) := by
  have h : Measurable fun x => ENNReal.ofReal (exp (-L x)) := by fun_prop
  have h' : Measurable fun z : Phase E => ENNReal.ofReal (exp (-L z.1)) := h.comp measurable_fst
  rw [rho, prod_withDensity_left h, integrable_withDensity_iff_integrable_smul' h'
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (.of_forall fun z => ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

/-- `prop:collapse`(iii): a probability law with a `C²` density that the generator with isotropic noise annihilates is
the law `ρ / ρ(1)` with `ρ = e^{-β L} dx ⊗ Unif`. In particular `ρ` is finite. -/
theorem law_unique {lam c τ : ℝ} (hc : c * τ ≠ 0) (hD : 2 ≤ Module.finrank ℝ E) {L : E → ℝ} (hL : ContDiff ℝ 1 L)
    {s : E → E} (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) {K : E → E →L[ℝ] E} (hK : Continuous K) {a : E → ℝ}
    (iso : ∀ x, cov (K x) = a x • ContinuousLinearMap.id ℝ E) (pa : ∀ x, 0 < a x) {β : ℝ}
    (hβ : β = c * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) {g : E × E → ℝ} (hg : ContDiff ℝ 2 g)
    (g0 : ∀ z : Phase E, 0 ≤ g (up z)) {μ : Measure (Phase E)} [IsProbabilityMeasure μ]
    (hμ : μ = (rho fun x => β * L x).withDensity fun z => ENNReal.ofReal (g (up z)))
    (h : ∀ f : E × E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∫ z, gen lam c τ s K f (up z) ∂μ = 0) :
    μ = prob fun x => β * L x := by
  have cL : Continuous fun x => β * L x := continuous_const.mul hL.continuous
  have cgu : Continuous fun z : Phase E => g (up z) := hg.continuous.comp continuous_up
  have mg : Measurable fun z : Phase E => ENNReal.ofReal (g (up z)) := ENNReal.measurable_ofReal.comp cgu.measurable
  have i0 : Integrable (fun z : Phase E => g (up z)) (rho fun x => β * L x) := by
    refine ⟨cgu.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall g0)]
    have : ∫⁻ z, ENNReal.ofReal (g (up z)) ∂(rho fun x => β * L x) = μ Set.univ := by
      rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [this, measure_univ]; exact ENNReal.one_lt_top
  have ig : Integrable (fun z : Phase E => exp (-(β * L z.1)) * |g (up z)|) ((volume : Measure E).prod (unif E)) := by
    refine ((integrable_rho cL.measurable _).mp i0).congr (.of_forall fun z => ?_)
    beta_reduce
    rw [abs_of_nonneg (g0 z)]
  have h' : ∀ f : E × E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ z, gen lam c τ s K f (up z) * g (up z) ∂rho (fun x => β * L x) = 0 := fun f hf kf => by
    rw [← h f hf kf, hμ, integral_withDensity_eq_integral_toReal_smul mg (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    beta_reduce
    rw [ENNReal.toReal_ofReal (g0 z), smul_eq_mul, mul_comm]
  have k := density_const hc hD hL gr hK iso pa hβ hg ig h'
  obtain ⟨z₀⟩ : Nonempty (Phase E) := nonempty_of_isProbabilityMeasure μ
  have e : μ = ENNReal.ofReal (g (up z₀)) • rho fun x => β * L x := by
    rw [hμ, ← withDensity_const]
    congr 1; funext z; rw [k z z₀]
  have e1 : ENNReal.ofReal (g (up z₀)) * (rho fun x => β * L x) Set.univ = 1 := by
    rw [← measure_univ (μ := μ), e, Measure.smul_apply, smul_eq_mul]
  rw [e, prob, ENNReal.eq_inv_of_mul_eq_one_left e1]

end RTS.AnisoOnly
