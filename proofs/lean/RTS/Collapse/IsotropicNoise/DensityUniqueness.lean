import RTS.Collapse.IsotropicNoise.IsotropicUniqueLaw
import RTS.Collapse.LimitProcess.DirectionalThermostatLimit

/-!
# Uniqueness among laws with a density (paper: `prop:collapse`(iii))

Integration by parts against a second function `g ∈ C²` for isotropic noise, the dissipation identity, and the
conclusion that an annihilated law with a `C²` density is the law `e^{-β L} dx ⊗ Unif`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.AnisoDensity

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoUnique
  AnisoDirectional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The transport part `u·∇_x g + c P_u s·∇_u g`. -/
noncomputable def trans (c : ℝ) (s : E → E) (g : E × E → ℝ) (z : E × E) : ℝ :=
  fderiv ℝ g z (z.2, 0) + c * fderiv ℝ g z (0, proj z.2 (s z.1))

theorem continuous_trans (c : ℝ) {s : E → E} (hs : Continuous s) {g : E × E → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (trans c s g) := by
  have k1 : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have cp : Continuous fun z : E × E => proj z.2 (s z.1) := by unfold proj; fun_prop
  exact (k1.clm_apply (by fun_prop)).add (continuous_const.mul (k1.clm_apply (continuous_const.prodMk cp)))

theorem trans_mul (c : ℝ) (s : E → E) {f g : E × E → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (z : E × E) :
    trans c s (fun z => f z * g z) z = f z * trans c s g z + g z * trans c s f z := by
  have h : fderiv ℝ (fun z => f z * g z) z = _ :=
    (((hf.differentiable one_ne_zero) z).hasFDerivAt.mul ((hg.differentiable one_ne_zero) z).hasFDerivAt).fderiv
  rw [trans, trans, trans, h]
  change f z * fderiv ℝ g z (z.2, 0) + g z * fderiv ℝ f z (z.2, 0) +
    c * (f z * fderiv ℝ g z (0, proj z.2 (s z.1)) + g z * fderiv ℝ f z (0, proj z.2 (s z.1))) = _
  ring

theorem tang_mul (a : E) {φ G : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hG : ContDiff ℝ 1 G) (u : E) :
    tang a (fun v => φ v * G v) u = φ u * tang a G u + G u * tang a φ u := by
  have h : fderiv ℝ (fun v => φ v * G v) u = _ :=
    (((hφ.differentiable one_ne_zero) u).hasFDerivAt.mul ((hG.differentiable one_ne_zero) u).hasFDerivAt).fderiv
  rw [tang, h]; rfl

theorem tang_comp (a : E) {ψ : ℝ → ℝ} {ψ' : ℝ} {G : E → ℝ} (hG : ContDiff ℝ 1 G) (u : E)
    (hψ : HasDerivAt ψ ψ' (G u)) : tang a (fun v => ψ (G v)) u = ψ' * tang a G u := by
  have h : fderiv ℝ (fun v => ψ (G v)) u = _ :=
    (hψ.comp_hasFDerivAt u ((hG.differentiable one_ne_zero) u).hasFDerivAt).fderiv
  rw [tang, h]; rfl

variable [FiniteDimensional ℝ E]

/-- The squared length of the tangent gradient. -/
noncomputable def grad2 (g : E → ℝ) (u : E) : ℝ := ∑ i, tang (stdOrthonormalBasis ℝ E i) g u ^ 2

theorem sum_inner_tang (g : E → ℝ) {u : E} (hu : ‖u‖ = 1) :
    ∑ i, ⟪u, stdOrthonormalBasis ℝ E i⟫ * tang (stdOrthonormalBasis ℝ E i) g u = 0 := by
  have h2 : proj u u = 0 := by rw [proj, real_inner_self_eq_norm_sq, hu]; simp
  have h := congrArg (fderiv ℝ g u) (sum_proj_basis u)
  rw [_root_.map_sum, h2, map_zero] at h
  simp only [map_smul, smul_eq_mul] at h
  exact h

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem lap_ibp {φ g : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hg : ContDiff ℝ 2 g) :
    ∫ u : Dir E, φ u * lap g u ∂unif E =
      -∫ u : Dir E, ∑ i, tang (stdOrthonormalBasis ℝ E i) φ u * tang (stdOrthonormalBasis ℝ E i) g u ∂unif E := by
  let b := stdOrthonormalBasis ℝ E
  have t1 : ∀ i, ContDiff ℝ 1 (tang (b i) g) := fun i =>
    contDiff_tang (n := 1) _ (by rw [one_add_one_eq_two]; exact hg)
  have c0 := hφ.continuous
  have c1 : ∀ i, Continuous (tang (b i) g) := fun i => (t1 i).continuous
  have c2 : ∀ i, Continuous (tang (b i) φ) := fun i => (contDiff_tang (n := 0) _ (by simpa using hφ)).continuous
  have c3 : ∀ i, Continuous (tang (b i) (tang (b i) g)) := fun i =>
    (contDiff_tang (n := 0) _ (by simpa using t1 i)).continuous
  have h : ∀ i, ∫ u : Dir E, φ u * tang (b i) (tang (b i) g) u ∂unif E =
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ∫ u : Dir E, φ u * (⟪(u : E), b i⟫ * tang (b i) g u) ∂unif E -
        ∫ u : Dir E, tang (b i) φ u * tang (b i) g u ∂unif E := fun i => by
    have h1 := ibp (b i) (hφ.mul (t1 i))
    have e : ∀ u : Dir E, tang (b i) (fun v => φ v * tang (b i) g v) u =
        φ u * tang (b i) (tang (b i) g) u + tang (b i) φ u * tang (b i) g u := fun u => by
      rw [tang_mul _ hφ (t1 i)]; ring
    simp only [e] at h1
    have j1 : Integrable (fun u : Dir E => φ u * tang (b i) (tang (b i) g) u) (unif E) := int_unif (c0.mul (c3 i))
    have j2 : Integrable (fun u : Dir E => tang (b i) φ u * tang (b i) g u) (unif E) := int_unif ((c2 i).mul (c1 i))
    rw [integral_add j1 j2] at h1
    have e2 : ∀ u : Dir E, ⟪(u : E), b i⟫ * (φ u * tang (b i) g u) = φ u * (⟪(u : E), b i⟫ * tang (b i) g u) :=
      fun u => by ring
    simp only [e2] at h1
    linarith
  have i1 : ∀ i, Integrable (fun u : Dir E => φ u * tang (b i) (tang (b i) g) u) (unif E) := fun i =>
    int_unif (c0.mul (c3 i))
  have i2 : ∀ i, Integrable (fun u : Dir E => φ u * (⟪(u : E), b i⟫ * tang (b i) g u)) (unif E) := fun i =>
    int_unif (g := fun u => φ u * (⟪u, b i⟫ * tang (b i) g u)) (by have := c1 i; fun_prop)
  have i3 : ∀ i, Integrable (fun u : Dir E => tang (b i) φ u * tang (b i) g u) (unif E) := fun i =>
    int_unif ((c2 i).mul (c1 i))
  have z : ∑ i, ∫ u : Dir E, φ u * (⟪(u : E), b i⟫ * tang (b i) g u) ∂unif E = 0 := by
    rw [← integral_finsetSum _ fun i _ => i2 i]
    refine integral_eq_zero_of_ae (.of_forall fun u => ?_)
    beta_reduce
    rw [← mul_sum, sum_inner_tang g (norm_dir u), mul_zero]; rfl
  have e : ∀ u : Dir E, φ u * lap g u = ∑ i, φ u * tang (b i) (tang (b i) g) u := fun u => by rw [lap, mul_sum]
  simp only [e]
  rw [integral_finsetSum _ fun i _ => i1 i]
  simp only [h]
  rw [sum_sub_distrib, ← mul_sum, z, mul_zero, zero_sub, integral_finsetSum _ fun i _ => i3 i]

theorem lap_symm {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ∫ u : Dir E, f u * lap g u ∂unif E = ∫ u : Dir E, g u * lap f u ∂unif E := by
  rw [lap_ibp (hf.of_le one_le_two) hg, lap_ibp (hg.of_le one_le_two) hf]
  simp only [mul_comm]

/-- The adjoint of the generator for isotropic noise: `𝓛* g = 𝓛 g - 2 T g`, where `T` is the transport part. -/
theorem gen_adjoint (lam c τ : ℝ) {L : E → ℝ} (hL : ContDiff ℝ 1 L) {s : E → E}
    (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) {K : E → E →L[ℝ] E} (hK : Continuous K) {a : E → ℝ}
    (iso : ∀ x, cov (K x) = a x • ContinuousLinearMap.id ℝ E) {β : ℝ}
    (hβ : β = c * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) {f g : E × E → ℝ} (hf : ContDiff ℝ 2 f)
    (cf : HasCompactSupport f) (hg : ContDiff ℝ 2 g) :
    ∫ z, f (up z) * (gen lam c τ s K g (up z) - 2 * trans c s g (up z)) ∂rho (fun x => β * L x) =
      ∫ z, gen lam c τ s K f (up z) * g (up z) ∂rho (fun x => β * L x) := by
  have hs := continuous_score hL gr
  have cL := hL.continuous
  have mL : Measurable fun x => β * L x := (continuous_const.mul cL).measurable
  have f1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have g1 : ContDiff ℝ 1 g := hg.of_le one_le_two
  have cu : Continuous (up : Phase E → E × E) := continuous_up
  have cw : Continuous fun z : Phase E => exp (-(β * L z.1)) := by fun_prop
  have cGf := (continuous_gen lam c τ hs hK hf).comp cu
  have cGg := (continuous_gen lam c τ hs hK hg).comp cu
  have cTg := (continuous_trans c hs g1).comp cu
  have cfu : Continuous fun z : Phase E => f (up z) := hf.continuous.comp cu
  have cgu : Continuous fun z : Phase E => g (up z) := hg.continuous.comp cu
  obtain ⟨t1, t2⟩ := integral_transport c hL gr (f1.mul g1) (cf.mul_right (f' := g)) hβ
  have i1 : Integrable (fun z : Phase E => exp (-(β * L z.1)) *
      (f (up z) * (gen lam c τ s K g (up z) - 2 * trans c s g (up z)))) ((volume : Measure E).prod (unif E)) :=
    integrable_cpt (cw.mul (cfu.mul (cGg.sub (continuous_const.mul cTg)))) cf fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, mul_zero]
  have i2 : Integrable (fun z : Phase E => exp (-(β * L z.1)) * (gen lam c τ s K f (up z) * g (up z)))
      ((volume : Measure E).prod (unif E)) :=
    integrable_cpt (cw.mul (cGf.mul cgu)) cf fun z hz => by
      rw [gen_zero lam c τ s K hz, zero_mul, mul_zero]
  rw [integral_rho mL, integral_rho mL, ← sub_eq_zero, ← integral_sub i1 i2]
  have e : ∀ z : Phase E, exp (-(β * L z.1)) * (f (up z) * (gen lam c τ s K g (up z) - 2 * trans c s g (up z))) -
      exp (-(β * L z.1)) * (gen lam c τ s K f (up z) * g (up z)) =
      -(exp (-(β * L z.1)) * trans c s (fun z => f z * g z) (up z)) + exp (-(β * L z.1)) *
        ((c * τ) ^ 2 / 2 * a z.1 * (f (up z) * lap (fun v => g (z.1, v)) (z.2 : E) -
          g (up z) * lap (fun v => f (z.1, v)) (z.2 : E))) := fun z => by
    rw [trans_mul c s f1 g1, iso_gen lam c τ s (iso z.1) hf, iso_gen lam c τ s (iso z.1) hg]
    simp only [trans, up]; ring
  have t1' : Integrable (fun z : Phase E => exp (-(β * L z.1)) * trans c s (fun z => f z * g z) (up z))
      ((volume : Measure E).prod (unif E)) := t1
  have t2' : ∫ z : Phase E, exp (-(β * L z.1)) * trans c s (fun z => f z * g z) (up z)
      ∂((volume : Measure E).prod (unif E)) = 0 := t2
  have i3 : Integrable (fun z : Phase E => exp (-(β * L z.1)) *
        ((c * τ) ^ 2 / 2 * a z.1 * (f (up z) * lap (fun v => g (z.1, v)) (z.2 : E) -
          g (up z) * lap (fun v => f (z.1, v)) (z.2 : E)))) ((volume : Measure E).prod (unif E)) := by
    refine ((i1.sub i2).add t1').congr (.of_forall fun z => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, e]; ring
  have t3 : Integrable (fun z : Phase E => -(exp (-(β * L z.1)) * trans c s (fun z => f z * g z) (up z)))
      ((volume : Measure E).prod (unif E)) := t1'.neg
  simp only [e]
  rw [integral_add t3 i3, integral_neg, t2', neg_zero, zero_add, integral_prod _ i3]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  dsimp only [Pi.zero_apply]
  have cfx : ContDiff ℝ 2 fun v => f (x, v) := hf.comp (contDiff_const.prodMk contDiff_id)
  have cgx : ContDiff ℝ 2 fun v => g (x, v) := hg.comp (contDiff_const.prodMk contDiff_id)
  have t : ∀ {G : E → ℝ}, ContDiff ℝ 2 G → Continuous (lap G) := fun {G} hG =>
    continuous_finsetSum _ fun i _ => (contDiff_tang (n := 0) _
      (by simpa using contDiff_tang (n := 1) _ (by rw [one_add_one_eq_two]; exact hG))).continuous
  have j1 : Integrable (fun u : Dir E => f (x, (u : E)) * lap (fun v => g (x, v)) (u : E)) (unif E) :=
    int_unif (cfx.continuous.mul (t cgx))
  have j2 : Integrable (fun u : Dir E => g (x, (u : E)) * lap (fun v => f (x, v)) (u : E)) (unif E) :=
    int_unif (cgx.continuous.mul (t cfx))
  have := lap_symm cfx cgx
  simp only [up]
  rw [integral_const_mul, integral_const_mul, integral_sub j1 j2, this, sub_self, mul_zero, mul_zero]

/-- A continuous function on phase space whose integral against every smooth function with compact support vanishes
is zero. -/
theorem zero_of_test {L : E → ℝ} (cL : Continuous L) {H : E × E → ℝ} (cH : Continuous H)
    (h : ∀ φ : E × E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ z, φ (up z) * H (up z) ∂rho L = 0)
    (z₀ : Phase E) : H (up z₀) = 0 := by
  by_contra hne
  obtain ⟨H₀, hH₀⟩ : ∃ H₀, H₀ = H (up z₀) := ⟨_, rfl⟩
  rw [← hH₀] at hne
  have U : {w : E × E | 0 < H₀ * H w} ∈ 𝓝 (up z₀) := by
    refine (isOpen_lt continuous_const (continuous_const.mul cH)).mem_nhds ?_
    change 0 < H₀ * H (up z₀)
    rw [← hH₀]; exact mul_self_pos.mpr hne
  obtain ⟨φ, p1, p2, p3, p4, p5⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) U
  have h1 := h φ p3 p2
  rw [integral_rho cL.measurable] at h1
  have a1 : Continuous fun z : Phase E => H (up z) := cH.comp continuous_up
  have a2 : Continuous fun z : Phase E => φ (up z) := p3.continuous.comp continuous_up
  have a3 : Continuous fun z : Phase E => exp (-L z.1) := by fun_prop
  have cF : Continuous fun z : Phase E => exp (-L z.1) * (H₀ * H (up z) * φ (up z)) :=
    a3.mul ((continuous_const.mul a1).mul a2)
  have pos := cF.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := (volume : Measure E).prod (unif E))
    (x := z₀) (HasCompactSupport.intro (closed_up.isCompact_preimage p2.isCompact) fun z hz => by
      have : up z ∉ tsupport φ := hz
      beta_reduce
      rw [image_eq_zero_of_notMem_tsupport this, mul_zero, mul_zero])
    (fun z => by
      change 0 ≤ exp (-L z.1) * (H₀ * H (up z) * φ (up z))
      by_cases hz : up z ∈ tsupport φ
      · have a1 : 0 < H₀ * H (up z) := p1 hz
        have a2 : 0 ≤ φ (up z) := (p4 (Set.mem_range_self (up z))).1
        positivity
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero])
    (by
      change exp (-L z₀.1) * (H₀ * H (up z₀) * φ (up z₀)) ≠ 0
      rw [p5, ← hH₀, mul_one]
      exact mul_ne_zero (exp_pos _).ne' (mul_self_ne_zero.mpr hne))
  have e : ∫ z : Phase E, exp (-L z.1) * (H₀ * H (up z) * φ (up z)) ∂(volume : Measure E).prod (unif E) =
      H₀ * ∫ z : Phase E, exp (-L z.1) * (φ (up z) * H (up z)) ∂(volume : Measure E).prod (unif E) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z => by ring)
  rw [e, h1, mul_zero] at pos
  exact lt_irrefl _ pos

/-- The pointwise equation for an annihilated density: `T g = γ' a Δ_S g`. -/
theorem pointwise {lam c τ : ℝ} {L : E → ℝ} (hL : ContDiff ℝ 1 L) {s : E → E}
    (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) {K : E → E →L[ℝ] E} (hK : Continuous K) {a : E → ℝ}
    (iso : ∀ x, cov (K x) = a x • ContinuousLinearMap.id ℝ E) {β : ℝ}
    (hβ : β = c * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) {g : E × E → ℝ} (hg : ContDiff ℝ 2 g)
    (h : ∀ f : E × E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ z, gen lam c τ s K f (up z) * g (up z) ∂rho (fun x => β * L x) = 0) (z : Phase E) :
    trans c s g (up z) = (c * τ) ^ 2 / 2 * a z.1 * lap (fun v => g (z.1, v)) (z.2 : E) := by
  have hs := continuous_score hL gr
  have g1 : ContDiff ℝ 1 g := hg.of_le one_le_two
  have h1 := zero_of_test (L := fun x => β * L x) (continuous_const.mul hL.continuous)
    ((continuous_gen lam c τ hs hK hg).sub (continuous_const.mul (continuous_trans c hs g1)))
    (fun φ hφ cφ => (gen_adjoint lam c τ hL gr hK iso hβ (hφ.of_le two_le_infty) cφ hg).trans (h φ hφ cφ)) z
  have h2 := iso_gen lam c τ s (iso z.1) hg
  have h3 : trans c s g (up z) = fderiv ℝ g (up z) ((z.2 : E), 0) +
      c * fderiv ℝ g (up z) (0, proj (z.2 : E) (s z.1)) := rfl
  rw [← h3] at h2
  change gen lam c τ s K g (up z) - 2 * trans c s g (up z) = 0 at h1
  linarith

end RTS.AnisoDensity
