import RTS.Collapse.LimitProcess.LimitInvariantLaws

/-!
# The directional thermostat has one invariant law with a `C²` density (`prop:directional`)

`prop:directional`(ii) says that `ρ = e^{-β L} dx ⊗ Unif` is invariant for the limit of the directional thermostat, for every noise
covariance `C(x) = K(x) K(x)ᵀ`. Here `C(x) ≠ 0` at every position `x`, of any rank. Then `ρ / ρ(1)` is the only annihilated probability law
with a density of class `C²`.

The proof is the one of `prop:collapse`(iii), with one new step. The noise dissipates `∫ ψ(g) dρ`, so the density `g(x, ·)` has no derivative
along `P_u a` for the columns `a` of `K(x)`. Every direction lies on a half great circle from `a / |a|` to `-a / |a|`, and `P_u a` is tangent
to it. So one column `a ≠ 0` makes `g(x, ·)` constant (`one_dir`).
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

set_option linter.unusedSectionVars false

namespace RTS.RevUUnique

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoUnique
  AnisoDirectional AnisoDensity AnisoLaw AnisoOnly

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **One direction is enough.** A function on the sphere without derivative along `P_u a`, for one vector `a ≠ 0`, is constant. -/
theorem one_dir (hD : 2 ≤ Module.finrank ℝ E) {G : E → ℝ} (hG : Differentiable ℝ G) {a : E} (ha : a ≠ 0)
    (h : ∀ u, ‖u‖ = 1 → tang a G u = 0) (u : Dir E) : G u = G (‖a‖⁻¹ • a) := by
  obtain ⟨m1, m2⟩ := polar ha
  obtain ⟨m, hm⟩ : ∃ m : Dir E, (m : E) = ‖a‖⁻¹ • a := ⟨⟨_, mem_sphere_zero_iff_norm.mpr m1⟩, rfl⟩
  rw [← hm] at m2 ⊢
  have t0 : ∀ u, ‖u‖ = 1 → tang (m : E) G u = 0 := fun u hu => by
    have h1 := h u hu
    rw [← m2, tang_smul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (norm_ne_zero_iff.mpr ha)
  obtain ⟨n, n1, n2, n3⟩ := NoisyStep.exists_normal hD (u : E) m
  have hmm : ⟪(m : E), (m : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir]; norm_num
  have hn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, n1]; norm_num
  have n2' : ⟪n, (m : E)⟫ = 0 := by rw [real_inner_comm]; exact n2
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → E, γ = fun t => cos t • (m : E) + sin t • n := ⟨_, rfl⟩
  have d : ∀ t, HasDerivAt γ (-sin t • (m : E) + cos t • n) t := fun t => by
    rw [hγ]; exact ((hasDerivAt_cos t).smul_const _).add ((hasDerivAt_sin t).smul_const _)
  have nγ : ∀ t, ‖γ t‖ = 1 := fun t => by
    have : ‖γ t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hγ]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hmm, hn, n2, n2']
      nlinarith [sin_sq_add_cos_sq t]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  have iγ : ∀ t, ⟪γ t, (m : E)⟫ = cos t := fun t => by
    rw [hγ]; simp only [inner_add_left, real_inner_smul_left, hmm, n2']; ring
  have dG : ∀ t, sin t ≠ 0 → HasDerivAt (G ∘ γ) 0 t := fun t ht => by
    have h1 := (hG (γ t)).hasFDerivAt.comp_hasDerivAt t (d t)
    have h2 := t0 (γ t) (nγ t)
    have h3 : (m : E) - ⟪γ t, (m : E)⟫ • γ t = (-sin t) • (-sin t • (m : E) + cos t • n) := by
      have e : (m : E) = (sin t ^ 2 + cos t ^ 2) • (m : E) := by rw [sin_sq_add_cos_sq, one_smul]
      rw [iγ, hγ]
      nth_rewrite 1 [e]
      module
    rw [tang, h3, map_smul, smul_eq_mul] at h2
    rwa [(mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr ht)] at h1
  have b := abs_real_inner_le_norm (u : E) (m : E)
  rw [norm_dir, norm_dir, one_mul, abs_le] at b
  have e0 : γ 0 = m := by rw [hγ]; simp
  have e1 : γ (arccos ⟪(u : E), (m : E)⟫) = u := by
    rw [hγ]
    beta_reduce
    rw [cos_arccos b.1 b.2, sin_arccos]
    rw [norm_dir, one_pow] at n3
    exact n3.symm
  rcases (arccos_nonneg ⟪(u : E), (m : E)⟫).eq_or_lt with h0 | h0
  · rw [← e1, ← h0, e0]
  · have cγ : Continuous (G ∘ γ) := hG.continuous.comp (continuous_iff_continuousAt.mpr fun t => (d t).continuousAt)
    obtain ⟨t, -, e⟩ := exists_hasDerivAt_eq_slope (G ∘ γ) (fun _ => 0) h0 cγ.continuousOn fun t ht =>
      dG t (sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_le (arccos_le_pi _))).ne'
    have h5 : (G ∘ γ) (arccos ⟪(u : E), (m : E)⟫) - (G ∘ γ) 0 = 0 := by
      rcases div_eq_zero_iff.mp e.symm with h6 | h6
      · exact h6
      · linarith
    simp only [Function.comp_apply, e0, e1] at h5
    linarith

/-! ### The noise operator and its dissipation -/

/-- The noise part of the generator of the directional thermostat. -/
noncomputable def nz (γ : ℝ) (K : E → E →L[ℝ] E) (g : E × E → ℝ) (z : E × E) : ℝ :=
  noiseDir γ (cov (K z.1)) (fun v => g (z.1, v)) z.2

/-- The sum of the squares of the derivatives along the columns of `K`. -/
noncomputable def dg (K : E → E →L[ℝ] E) (g : E × E → ℝ) (z : E × E) : ℝ :=
  ∑ j, tang (K z.1 (stdOrthonormalBasis ℝ E j)) (fun v => g (z.1, v)) z.2 ^ 2

/-- The generator of the limit of the directional thermostat. -/
noncomputable abbrev gd (c τ : ℝ) (s : E → E) (K : E → E →L[ℝ] E) (f : E × E → ℝ) (z : E × E) : ℝ :=
  genG (1 / 2) c τ (dscore s K c τ) (fun p => K p.1) f z

theorem split (c τ : ℝ) (s : E → E) (K : E → E →L[ℝ] E) {f : E × E → ℝ} (hf : ContDiff ℝ 2 f) (z : Phase E) :
    gd c τ s K f (up z) = AnisoDensity.trans c s f (up z) + nz ((c * τ) ^ 2 / 2) K f (up z) := dir_generator c τ s K hf z

theorem dg_nonneg (K : E → E →L[ℝ] E) (g : E × E → ℝ) (z : E × E) : 0 ≤ dg K g z := sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_dg {K : E → E →L[ℝ] E} (hK : Continuous K) {g : E × E → ℝ} (hg : ContDiff ℝ 1 g) : Continuous (dg K g) := by
  have k1 : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have e : dg K g = fun z => ∑ j, fderiv ℝ g z (0, proj z.2 (K z.1 (stdOrthonormalBasis ℝ E j))) ^ 2 := by
    funext z
    refine sum_congr rfl fun i _ => ?_
    rw [← slice_fderiv hg z.1 z.2]; rfl
  rw [e]
  refine continuous_finsetSum _ fun i _ => ?_
  have k : Continuous fun z : E × E => K z.1 (stdOrthonormalBasis ℝ E i) := (hK.comp continuous_fst).clm_apply continuous_const
  have cp : Continuous fun z : E × E => proj z.2 (K z.1 (stdOrthonormalBasis ℝ E i)) := by unfold proj; fun_prop
  exact (k1.clm_apply (continuous_const.prodMk cp)).pow 2

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem int_dir {G : Dir E → ℝ} (hG : Continuous G) : Integrable G (unif E) :=
  hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The noise operator is symmetric under the uniform law. -/
theorem nd_symm (γ : ℝ) (K : E →L[ℝ] E) {φ ψ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) :
    ∫ u : Dir E, φ u * noiseDir γ (cov K) ψ u ∂unif E = ∫ u : Dir E, ψ u * noiseDir γ (cov K) φ u ∂unif E := by
  have h := dirGen_symm (volume : Measure E) (fun j => K (stdOrthonormalBasis ℝ E j)) hφ hψ
  have e : ∀ {F G : E → ℝ}, ContDiff ℝ 2 G → ∫ u : Dir E, F u * noiseDir γ (cov K) G u ∂unif E =
      2 * γ * ∫ u : Dir E, F u * dirGen (fun j => K (stdOrthonormalBasis ℝ E j)) G u ∂unif E := fun {F G} hG => by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    beta_reduce
    rw [← dirGen_cov K hG γ]; ring
  rw [e hψ, e hφ]
  congr 1
  simp only [unif, integral_smul_measure]
  rw [h]

/-- Integration by parts in the direction, for one position. -/
theorem slice (γ : ℝ) (K : E → E →L[ℝ] E) {g χ : E × E → ℝ} (hg : ContDiff ℝ 2 g) (hχ : ContDiff ℝ 1 χ) (x : E)
    (flat : ∀ (u : Dir E) v, fderiv ℝ χ (x, (u : E)) (0, v) = 0) :
    ∫ u : Dir E, χ (x, (u : E)) * psi1 (g (x, (u : E))) * nz γ K g (x, (u : E)) ∂unif E =
      -(γ * ∫ u : Dir E, χ (x, (u : E)) * (psi2 (g (x, (u : E))) * dg K g (x, (u : E))) ∂unif E) := by
  have gx : ContDiff ℝ 2 fun v => g (x, v) := hg.comp (contDiff_const.prodMk contDiff_id)
  have gx1 : ContDiff ℝ 1 fun v => g (x, v) := gx.of_le one_le_two
  have χx : ContDiff ℝ 1 fun v => χ (x, v) := hχ.comp (contDiff_const.prodMk contDiff_id)
  have ψx : ContDiff ℝ 1 fun v => psi1 (g (x, v)) := contDiff_psi1.comp gx1
  have k := dirGen_dirichlet (volume : Measure E) (fun j => K x (stdOrthonormalBasis ℝ E j)) (χx.mul ψx) gx
  have e2 : ∀ j (u : Dir E), tang (K x (stdOrthonormalBasis ℝ E j)) (fun v => χ (x, v) * psi1 (g (x, v))) (u : E) *
      tang (K x (stdOrthonormalBasis ℝ E j)) (fun v => g (x, v)) (u : E) =
      χ (x, (u : E)) * (psi2 (g (x, (u : E))) * tang (K x (stdOrthonormalBasis ℝ E j)) (fun v => g (x, v)) (u : E) ^ 2) := fun j u => by
    have h3 : tang (K x (stdOrthonormalBasis ℝ E j)) (fun v => χ (x, v)) (u : E) = 0 := by
      rw [tang, slice_fderiv hχ]; exact flat u _
    rw [tang_mul _ χx ψx, tang_comp _ gx1 (u : E) (hasDerivAt_psi1 (g (x, (u : E)))), h3]; ring
  have cT : ∀ j, Continuous (tang (K x (stdOrthonormalBasis ℝ E j)) fun v => g (x, v)) := fun j =>
    (contDiff_tang (n := 0) _ (by simpa using gx1)).continuous
  have i1 : ∀ j, Integrable (fun u : Dir E => χ (x, (u : E)) * (psi2 (g (x, (u : E))) *
      tang (K x (stdOrthonormalBasis ℝ E j)) (fun v => g (x, v)) (u : E) ^ 2)) (unif E) := fun j =>
    int_dir ((χx.continuous.comp continuous_subtypeVal).mul (((continuous_psi2.comp gx1.continuous).comp
      continuous_subtypeVal).mul (((cT j).comp continuous_subtypeVal).pow 2)))
  have e1 : ∀ u : Dir E, χ (x, (u : E)) * psi1 (g (x, (u : E))) * nz γ K g (x, (u : E)) = 2 * γ *
      (χ (x, (u : E)) * psi1 (g (x, (u : E))) * dirGen (fun j => K x (stdOrthonormalBasis ℝ E j)) (fun v => g (x, v)) (u : E)) :=
    fun u => by
      change _ * noiseDir γ (cov (K x)) (fun v => g (x, v)) (u : E) = _
      rw [← dirGen_cov (K x) gx γ (u : E)]; ring
  have e3 : ∫ u : Dir E, χ (x, (u : E)) * psi1 (g (x, (u : E))) *
      dirGen (fun j => K x (stdOrthonormalBasis ℝ E j)) (fun v => g (x, v)) (u : E) ∂unif E =
      -(∑ j, ∫ u : Dir E, tang (K x (stdOrthonormalBasis ℝ E j)) (fun v => χ (x, v) * psi1 (g (x, v))) (u : E) *
        tang (K x (stdOrthonormalBasis ℝ E j)) (fun v => g (x, v)) (u : E) ∂unif E) / 2 := by
    simp only [unif, integral_smul_measure]
    rw [k, ← smul_sum]
    simp only [smul_eq_mul]; ring
  have e4 : ∫ u : Dir E, χ (x, (u : E)) * (psi2 (g (x, (u : E))) * dg K g (x, (u : E))) ∂unif E =
      ∑ j, ∫ u : Dir E, tang (K x (stdOrthonormalBasis ℝ E j)) (fun v => χ (x, v) * psi1 (g (x, v))) (u : E) *
        tang (K x (stdOrthonormalBasis ℝ E j)) (fun v => g (x, v)) (u : E) ∂unif E := by
    simp only [e2]
    rw [← integral_finsetSum _ fun j _ => i1 j]
    refine integral_congr_ae (.of_forall fun u => ?_)
    beta_reduce
    simp only [dg, mul_sum]
  simp only [e1]
  rw [integral_const_mul, e3, e4]; ring

/-- The dissipation term. -/
noncomputable def F4 (w : E → ℝ) (γ : ℝ) (K : E → E →L[ℝ] E) (g χ : E × E → ℝ) (z : Phase E) : ℝ :=
  exp (-w z.1) * (χ (up z) * (γ * (psi2 (g (up z)) * dg K g (up z))))

theorem int_F4 {w : E → ℝ} (cw : Continuous w) (γ : ℝ) {K : E → E →L[ℝ] E} (hK : Continuous K) {g χ : E × E → ℝ}
    (g1 : ContDiff ℝ 1 g) (hχ : ContDiff ℝ 1 χ) (cχ : HasCompactSupport χ) :
    Integrable (F4 w γ K g χ) ((volume : Measure E).prod (unif E)) := by
  have cu : Continuous (up : Phase E → E × E) := continuous_up
  have ce : Continuous fun z : Phase E => exp (-w z.1) := by fun_prop
  have c1 : Continuous fun z : Phase E => χ (up z) := hχ.continuous.comp cu
  have c2 : Continuous fun z : Phase E => psi2 (g (up z)) := continuous_psi2.comp (g1.continuous.comp cu)
  have c3 : Continuous fun z : Phase E => dg K g (up z) := (continuous_dg hK g1).comp cu
  exact integrable_cpt (ce.mul (c1.mul (continuous_const.mul (c2.mul c3)))) cχ fun z hz => by
    rw [F4, image_eq_zero_of_notMem_tsupport hz, zero_mul, mul_zero]

/-- The dissipation identity. The cutoff `χ` does not depend on the direction near the sphere. -/
theorem diss {c γ : ℝ} {L : E → ℝ} (hL : ContDiff ℝ 1 L) {s : E → E} (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫)
    {K : E → E →L[ℝ] E} (hK : Continuous K) {β : ℝ} (hβ : β = c * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) {g : E × E → ℝ}
    (hg : ContDiff ℝ 2 g) (eq : ∀ z : Phase E, AnisoDensity.trans c s g (up z) = nz γ K g (up z)) {χ : E × E → ℝ}
    (hχ : ContDiff ℝ 1 χ) (cχ : HasCompactSupport χ) (flat : ∀ (z : Phase E) v, fderiv ℝ χ (up z) (0, v) = 0) :
    ∫ z, F4 (fun x => β * L x) γ K g χ z ∂((volume : Measure E).prod (unif E)) =
      ∫ z, F2 (fun x => β * L x) g χ z ∂((volume : Measure E).prod (unif E)) := by
  have g1 : ContDiff ℝ 1 g := hg.of_le one_le_two
  have hs := continuous_score hL gr
  have h1 := F1_add_F2 hL gr hβ g1 hχ cχ flat
  have cL : Continuous fun x => β * L x := continuous_const.mul hL.continuous
  have h2 : ∫ z, F1 (fun x => β * L x) c s g χ z ∂((volume : Measure E).prod (unif E)) =
      -∫ z, F4 (fun x => β * L x) γ K g χ z ∂((volume : Measure E).prod (unif E)) := by
    rw [integral_prod _ (int_F1 cL c hs g1 hχ cχ), integral_prod _ (int_F4 cL γ hK g1 hχ cχ), ← integral_neg]
    refine integral_congr_ae (.of_forall fun x => ?_)
    beta_reduce
    have e3 : ∀ u : Dir E, F1 (fun x => β * L x) c s g χ (x, u) =
        exp (-(β * L x)) * (χ (x, (u : E)) * psi1 (g (x, (u : E))) * nz γ K g (x, (u : E))) :=
      fun u => by rw [F1, eq]; simp only [up]; ring
    have e4 : ∀ u : Dir E, F4 (fun x => β * L x) γ K g χ (x, u) = exp (-(β * L x)) * γ *
          (χ (x, (u : E)) * (psi2 (g (x, (u : E))) * dg K g (x, (u : E)))) := fun u => by
      rw [F4]; simp only [up]; ring
    simp only [e3, e4]
    rw [integral_const_mul, integral_const_mul, slice γ K hg hχ x fun u => flat (x, u)]; ring
  rw [h2] at h1
  linarith

/-- The dissipation term integrates to zero against every test function. -/
theorem diss_zero {c γ : ℝ} (hγ : 0 < γ) {L : E → ℝ} (hL : ContDiff ℝ 1 L) {s : E → E}
    (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) {K : E → E →L[ℝ] E} (hK : Continuous K) {β : ℝ}
    (hβ : β = c * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) {g : E × E → ℝ} (hg : ContDiff ℝ 2 g)
    (ig : Integrable (fun z : Phase E => exp (-(β * L z.1)) * |g (up z)|) ((volume : Measure E).prod (unif E)))
    (eq : ∀ z : Phase E, AnisoDensity.trans c s g (up z) = nz γ K g (up z)) {φ : E × E → ℝ} (cφ : Continuous φ)
    (kφ : HasCompactSupport φ) :
    ∫ z, φ (up z) * (γ * (psi2 (g (up z)) * dg K g (up z))) ∂rho (fun x => β * L x) = 0 := by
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
  have i3 := int_F4 cL γ hK g1 k1 k2
  have i2 := int_F2 cL g1 k1 k2
  have pos : ∀ z : Phase E, 0 ≤ γ * (psi2 (g (up z)) * dg K g (up z)) := fun z =>
    mul_nonneg hγ.le (mul_nonneg (psi2_pos _).le (dg_nonneg _ _ _))
  have b1 : ∀ z : Phase E, ‖exp (-(β * L z.1)) * (φ (up z) * (γ * (psi2 (g (up z)) * dg K g (up z))))‖ ≤
      M * F4 (fun x => β * L x) γ K g (cut θ r) z := fun z => by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg (pos z), F4]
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
      calc _ ≤ exp (-(β * L z.1)) * (M * (γ * (psi2 (g (up z)) * dg K g (up z)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM _) (pos z)) (exp_pos _).le
        _ = _ := by ring
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero, zero_mul, mul_zero]
      exact mul_nonneg M0 (mul_nonneg (exp_pos _).le (mul_nonneg (mul_nonneg (t2 _) (t2 _)) (pos z)))
  have b2 := norm_integral_le_of_norm_le (i3.const_mul M) (.of_forall b1)
  rw [integral_const_mul, diss hL gr hK hβ hg eq k1 k2 k3] at b2
  have b3 : ∫ z, F2 (fun x => β * L x) g (cut θ r) z ∂((volume : Measure E).prod (unif E)) ≤
      ∫ z : Phase E, r * C * (exp (-(β * L z.1)) * |g (up z)|) ∂((volume : Measure E).prod (unif E)) :=
    integral_mono i2 (ig.const_mul _) fun z => F2_le t1 t2 t3 t4 t6 hr z
  rw [integral_const_mul] at b3
  calc _ ≤ M * (r * C * ∫ z : Phase E, exp (-(β * L z.1)) * |g (up z)| ∂((volume : Measure E).prod (unif E))) :=
        b2.trans (mul_le_mul_of_nonneg_left b3 M0)
    _ = _ := by ring

/-! ### The adjoint equation -/

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem continuous_gd (c τ : ℝ) {s : E → E} (hs : Continuous s) {K : E → E →L[ℝ] E} (hK : Continuous K) {F : E × E → ℝ}
    (hF : ContDiff ℝ 2 F) : Continuous fun z : Phase E => gd c τ s K F (up z) :=
  (continuous_genG (1 / 2) c τ (continuous_dscore hs hK c τ) (hK.comp continuous_fst) hF).comp continuous_up

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem continuous_tr (c : ℝ) {s : E → E} (hs : Continuous s) {F : E × E → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous fun z : Phase E => AnisoDensity.trans c s F (up z) := (continuous_trans c hs hF).comp continuous_up

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem continuous_nz (c τ : ℝ) {s : E → E} (hs : Continuous s) {K : E → E →L[ℝ] E} (hK : Continuous K) {F : E × E → ℝ}
    (hF : ContDiff ℝ 2 F) : Continuous fun z : Phase E => nz ((c * τ) ^ 2 / 2) K F (up z) := by
  have e : (fun z : Phase E => nz ((c * τ) ^ 2 / 2) K F (up z)) =
      fun z => gd c τ s K F (up z) - AnisoDensity.trans c s F (up z) := funext fun z => by rw [split c τ s K hF]; ring
  rw [e]; exact (continuous_gd c τ hs hK hF).sub (continuous_tr c hs (hF.of_le one_le_two))

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem continuous_nd (γ : ℝ) (C : E →L[ℝ] E) {G : E → ℝ} (hG : ContDiff ℝ 2 G) : Continuous (noiseDir γ C G) := by
  have c1 : ∀ a, ContDiff ℝ 1 (tang a G) := fun a => contDiff_tang (n := 1) a (by rw [one_add_one_eq_two]; exact hG)
  have c2 : ∀ a b, Continuous fun u : E => tang a (tang b G) u := fun a b =>
    (contDiff_tang (n := 0) a (by simpa using c1 b)).continuous
  have c3 : ∀ a : E, Continuous fun u : E => ⟪u, a⟫ := fun a => by fun_prop
  have c4 : ∀ a, Continuous fun u : E => tang a G u := fun a => (c1 a).continuous
  have h1 : ∀ i j, Continuous fun u : E => ⟪stdOrthonormalBasis ℝ E i, C (stdOrthonormalBasis ℝ E j)⟫ *
      (tang (stdOrthonormalBasis ℝ E i) (tang (stdOrthonormalBasis ℝ E j) G) u -
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ⟪u, stdOrthonormalBasis ℝ E i⟫ * tang (stdOrthonormalBasis ℝ E j) G u) := fun i j =>
    continuous_const.mul ((c2 _ _).sub ((continuous_const.mul (c3 _)).mul (c4 _)))
  have h2 : Continuous fun u : E => ∑ i, ∑ j, ⟪stdOrthonormalBasis ℝ E i, C (stdOrthonormalBasis ℝ E j)⟫ *
      (tang (stdOrthonormalBasis ℝ E i) (tang (stdOrthonormalBasis ℝ E j) G) u -
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ⟪u, stdOrthonormalBasis ℝ E i⟫ * tang (stdOrthonormalBasis ℝ E j) G u) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => h1 i j
  exact (continuous_const (y := γ)).mul h2

/-- One position: the noise operator is symmetric, so the antisymmetric term integrates to zero. -/
theorem nd_zero (γ : ℝ) (K : E →L[ℝ] E) {φ ψ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) :
    ∫ u : Dir E, (φ u * noiseDir γ (cov K) ψ u - ψ u * noiseDir γ (cov K) φ u) ∂unif E = 0 := by
  have i : ∀ {F G : E → ℝ}, ContDiff ℝ 2 F → ContDiff ℝ 2 G →
      Integrable (fun u : Dir E => F u * noiseDir γ (cov K) G u) (unif E) := fun {F G} hF hG =>
    int_dir ((hF.continuous.comp continuous_subtypeVal).mul ((continuous_nd γ (cov K) hG).comp continuous_subtypeVal))
  rw [integral_sub (i hφ hψ) (i hψ hφ), nd_symm γ K hφ hψ, sub_self]

/-- The antisymmetric noise term. -/
noncomputable def F5 (w : E → ℝ) (γ : ℝ) (K : E → E →L[ℝ] E) (f g : E × E → ℝ) (z : Phase E) : ℝ :=
  exp (-w z.1) * (f (up z) * nz γ K g (up z) - g (up z) * nz γ K f (up z))

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem F5_slice (w : E → ℝ) (γ : ℝ) (K : E → E →L[ℝ] E) (f g : E × E → ℝ) (x : E) (u : Dir E) :
    F5 w γ K f g (x, u) = exp (-w x) * (f (x, (u : E)) * noiseDir γ (cov (K x)) (fun v => g (x, v)) (u : E) -
      g (x, (u : E)) * noiseDir γ (cov (K x)) (fun v => f (x, v)) (u : E)) := rfl

/-- The noise is symmetric, so this term integrates to zero. -/
theorem int_F5 {w : E → ℝ} (γ : ℝ) {K : E → E →L[ℝ] E} {f g : E × E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (i3 : Integrable (F5 w γ K f g) ((volume : Measure E).prod (unif E))) :
    ∫ z, F5 w γ K f g z ∂((volume : Measure E).prod (unif E)) = 0 := by
  have h0 : ∀ x : E, ∫ u : Dir E, F5 w γ K f g (x, u) ∂unif E = 0 := fun x => by
    have cfx : ContDiff ℝ 2 fun v => f (x, v) := hf.comp (contDiff_const.prodMk contDiff_id)
    have cgx : ContDiff ℝ 2 fun v => g (x, v) := hg.comp (contDiff_const.prodMk contDiff_id)
    have h5 := nd_zero γ (K x) cfx cgx
    simp only [F5_slice]
    rw [integral_const_mul]
    exact mul_eq_zero_of_right _ h5
  rw [integral_prod _ i3]
  simp only [h0, integral_zero]

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem adj_point (c τ : ℝ) (w : E → ℝ) (s : E → E) (K : E → E →L[ℝ] E) {f g : E × E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (z : Phase E) :
    exp (-w z.1) * (f (up z) * (gd c τ s K g (up z) - 2 * AnisoDensity.trans c s g (up z))) =
      exp (-w z.1) * (gd c τ s K f (up z) * g (up z)) -
        exp (-w z.1) * AnisoDensity.trans c s (fun z => f z * g z) (up z) + F5 w ((c * τ) ^ 2 / 2) K f g z := by
  rw [trans_mul c s (hf.of_le one_le_two) (hg.of_le one_le_two), split c τ s K hf, split c τ s K hg, F5]; ring

/-- The adjoint of the generator: `𝓛* g = 𝓛 g - 2 T g`, where `T` is the transport part. -/
theorem adj (c τ : ℝ) {L : E → ℝ} (hL : ContDiff ℝ 1 L) {s : E → E} (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫)
    {K : E → E →L[ℝ] E} (hK : Continuous K) {β : ℝ} (hβ : β = c * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) {f g : E × E → ℝ}
    (hf : ContDiff ℝ 2 f) (cf : HasCompactSupport f) (hg : ContDiff ℝ 2 g) :
    ∫ z, f (up z) * (gd c τ s K g (up z) - 2 * AnisoDensity.trans c s g (up z)) ∂rho (fun x => β * L x) =
      ∫ z, gd c τ s K f (up z) * g (up z) ∂rho (fun x => β * L x) := by
  have hs := continuous_score hL gr
  have cL : Continuous fun x => β * L x := continuous_const.mul hL.continuous
  have f1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have g1 : ContDiff ℝ 1 g := hg.of_le one_le_two
  have cw : Continuous fun z : Phase E => exp (-(β * L z.1)) := by fun_prop
  have cfu : Continuous fun z : Phase E => f (up z) := hf.continuous.comp continuous_up
  have cgu : Continuous fun z : Phase E => g (up z) := hg.continuous.comp continuous_up
  have t := integral_transport c hL gr (f1.mul g1) (cf.mul_right (f' := g)) hβ
  have t1 : Integrable (fun z : Phase E => exp (-(β * L z.1)) * AnisoDensity.trans c s (fun z => f z * g z) (up z))
      ((volume : Measure E).prod (unif E)) := t.1
  have t2 : ∫ z : Phase E, exp (-(β * L z.1)) * AnisoDensity.trans c s (fun z => f z * g z) (up z)
      ∂((volume : Measure E).prod (unif E)) = 0 := t.2
  have i2 : Integrable (fun z : Phase E => exp (-(β * L z.1)) * (gd c τ s K f (up z) * g (up z)))
      ((volume : Measure E).prod (unif E)) :=
    integrable_cpt (cw.mul ((continuous_gd c τ hs hK hf).mul cgu)) cf fun z hz => by
      have h0 : gd c τ s K f (up z) = 0 := genG_zero (1 / 2) c τ (dscore s K c τ) (fun p => K p.1) hz
      rw [h0, zero_mul, mul_zero]
  have i3 : Integrable (F5 (fun x => β * L x) ((c * τ) ^ 2 / 2) K f g) ((volume : Measure E).prod (unif E)) := by
    refine integrable_cpt (cw.mul ((cfu.mul (continuous_nz c τ hs hK hg)).sub (cgu.mul (continuous_nz c τ hs hK hf)))) cf
      fun z hz => ?_
    have h0 : gd c τ s K f (up z) = 0 := genG_zero (1 / 2) c τ (dscore s K c τ) (fun p => K p.1) hz
    have h1 : AnisoDensity.trans c s f (up z) = 0 := by
      rw [AnisoDensity.trans, fderiv_of_notMem_tsupport ℝ hz, _root_.zero_apply, _root_.zero_apply, mul_zero, add_zero]
    have h2 : nz ((c * τ) ^ 2 / 2) K f (up z) = 0 := by
      have h3 := split c τ s K hf z
      rw [h0, h1, zero_add] at h3; exact h3.symm
    rw [F5, h2, image_eq_zero_of_notMem_tsupport hz, zero_mul, mul_zero, sub_zero, mul_zero]
  rw [integral_rho cL.measurable, integral_rho cL.measurable]
  have e := integral_congr_ae (μ := (volume : Measure E).prod (unif E))
    (.of_forall fun z : Phase E => adj_point c τ (fun x => β * L x) s K hf hg z)
  refine e.trans ?_
  have i4 : Integrable (fun z : Phase E => exp (-(β * L z.1)) * (gd c τ s K f (up z) * g (up z)) -
      exp (-(β * L z.1)) * AnisoDensity.trans c s (fun z => f z * g z) (up z)) ((volume : Measure E).prod (unif E)) := i2.sub t1
  rw [integral_add i4 i3, integral_sub i2 t1, t2, int_F5 _ hf hg i3, sub_zero, add_zero]

/-! ### Uniqueness -/

/-- An annihilated integrable function of class `C²` is constant on phase space, if the noise does not vanish at any position. -/
theorem dir_const {c τ : ℝ} (hc : c * τ ≠ 0) (hD : 2 ≤ Module.finrank ℝ E) {L : E → ℝ} (hL : ContDiff ℝ 1 L) {s : E → E}
    (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) {K : E → E →L[ℝ] E} (hK : Continuous K) (nK : ∀ x, K x ≠ 0) {β : ℝ}
    (hβ : β = c * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) {g : E × E → ℝ} (hg : ContDiff ℝ 2 g)
    (ig : Integrable (fun z : Phase E => exp (-(β * L z.1)) * |g (up z)|) ((volume : Measure E).prod (unif E)))
    (h : ∀ f : E × E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ z, gd c τ s K f (up z) * g (up z) ∂rho (fun x => β * L x) = 0) :
    ∀ z z' : Phase E, g (up z) = g (up z') := by
  have hγ : 0 < (c * τ) ^ 2 / 2 := by positivity
  have hs := continuous_score hL gr
  have g1 : ContDiff ℝ 1 g := hg.of_le one_le_two
  have dg' := g1.differentiable one_ne_zero
  have cL : Continuous fun x => β * L x := continuous_const.mul hL.continuous
  have gx : ∀ x, ContDiff ℝ 2 fun v => g (x, v) := fun x => hg.comp (contDiff_const.prodMk contDiff_id)
  have dx : ∀ x, Differentiable ℝ fun v => g (x, v) := fun x => (gx x).differentiable two_ne_zero
  have eq : ∀ z : Phase E, AnisoDensity.trans c s g (up z) = nz ((c * τ) ^ 2 / 2) K g (up z) := fun z => by
    have h1 := zero_of_test (L := fun x => β * L x) cL
      ((continuous_genG (1 / 2) c τ (continuous_dscore hs hK c τ) (hK.comp continuous_fst) hg).sub
        (continuous_const.mul (continuous_trans c hs g1)))
      (fun φ hφ cφ => (adj c τ hL gr hK hβ (hφ.of_le two_le_infty) cφ hg).trans (h φ hφ cφ)) z
    have h2 := split c τ s K hg z
    change gd c τ s K g (up z) - 2 * AnisoDensity.trans c s g (up z) = 0 at h1
    linarith
  -- the derivatives along the noise vanish
  have cH : Continuous fun z : E × E => (c * τ) ^ 2 / 2 * (psi2 (g z) * dg K g z) :=
    continuous_const.mul ((continuous_psi2.comp hg.continuous).mul (continuous_dg hK g1))
  have G0 : ∀ z : Phase E, dg K g (up z) = 0 := fun z => by
    have h1 : (c * τ) ^ 2 / 2 * (psi2 (g (up z)) * dg K g (up z)) = 0 := zero_of_test (L := fun x => β * L x) cL cH
      (fun φ hφ kφ => diss_zero hγ hL gr hK hβ hg ig eq hφ.continuous kφ) z
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hγ.ne')).resolve_left (psi2_pos _).ne'
  have T0 : ∀ x (u : Dir E) j, tang (K x (stdOrthonormalBasis ℝ E j)) (fun v => g (x, v)) (u : E) = 0 := fun x u j => by
    have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp (G0 (x, u)) j (mem_univ j)
    exact pow_eq_zero_iff two_ne_zero |>.mp h1
  -- hence `g` does not depend on the direction
  have S0 : ∀ x (u v : Dir E), g (x, (u : E)) = g (x, (v : E)) := fun x u v => by
    obtain ⟨j, hj⟩ : ∃ j, K x (stdOrthonormalBasis ℝ E j) ≠ 0 := by
      by_contra hn
      push_neg at hn
      refine nK x (ContinuousLinearMap.ext fun w => ?_)
      rw [← (stdOrthonormalBasis ℝ E).sum_repr w, _root_.map_sum]
      simp only [map_smul, hn, smul_zero, sum_const_zero, _root_.zero_apply]
    have h1 := one_dir hD (dx x) hj fun u hu => T0 x ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩ j
    exact (h1 u).trans (h1 v).symm
  have T1 : ∀ x (u : Dir E) b, tang b (fun v => g (x, v)) (u : E) = 0 := fun x u b => by
    have h1 := tang_zero (F := fun v => g (x, v) - g (x, (u : E))) (norm_dir u) ((dx x _).sub_const _)
      (fun v hv => sub_eq_zero.mpr (S0 x ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩ u)) b
    rwa [tang, fderiv_sub_const] at h1
  -- the position derivative along the direction vanishes
  have D0 : ∀ x (u : Dir E), fderiv ℝ g (x, (u : E)) ((u : E), 0) = 0 := fun x u => by
    have h1 : AnisoDensity.trans c s g (up (x, u)) = _ := eq (x, u)
    have h2 : nz ((c * τ) ^ 2 / 2) K g (x, (u : E)) = 0 := by
      rw [nz, noiseDir]
      refine mul_eq_zero_of_right _ (sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_)
      have h3 : ContDiff ℝ 1 (tang (stdOrthonormalBasis ℝ E j) fun v => g (x, v)) :=
        contDiff_tang (n := 1) _ (by rw [one_add_one_eq_two]; exact gx x)
      have h4 := tang_zero (norm_dir u) (h3.differentiable one_ne_zero _)
        (fun v hv => T1 x ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩ (stdOrthonormalBasis ℝ E j)) (stdOrthonormalBasis ℝ E i)
      dsimp only
      rw [h4, T1]; ring
    have h4 : fderiv ℝ g (x, (u : E)) (0, proj (u : E) (s x)) = 0 := by
      have := T1 x u (s x)
      rwa [tang, slice_fderiv g1] at this
    change fderiv ℝ g (x, (u : E)) ((u : E), 0) + c * fderiv ℝ g (x, (u : E)) (0, proj (u : E) (s x)) =
      nz ((c * τ) ^ 2 / 2) K g (x, (u : E)) at h1
    rwa [h2, h4, mul_zero, add_zero] at h1
  intro z z'
  have P0 : ∀ x, fderiv ℝ (fun x => g (x, (z'.2 : E))) x = 0 := fun x => by
    have h1 : ∀ v : E, fderiv ℝ (fun x => g (x, v)) x = (fderiv ℝ g (x, v)).comp (ContinuousLinearMap.inl ℝ E E) :=
      fun v => ((dg' (x, v)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x v)).fderiv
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
    (fun x => (dg' (x, (z'.2 : E))).comp x (differentiableAt_id.prodMk (differentiableAt_const _))) P0 z.1 z'.1
  exact (S0 z.1 z.2 z'.2).trans c0

/-- **Uniqueness.** A probability law with a `C²` density with respect to `ρ = e^{-β L} dx ⊗ Unif` that the generator of the directional
thermostat annihilates is `ρ / ρ(1)`, if the noise does not vanish at any position. -/
theorem dir_law {c τ : ℝ} (hc : c * τ ≠ 0) (hD : 2 ≤ Module.finrank ℝ E) {L : E → ℝ} (hL : ContDiff ℝ 1 L)
    {s : E → E} (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) {K : E → E →L[ℝ] E} (hK : Continuous K) (nK : ∀ x, K x ≠ 0) {β : ℝ}
    (hβ : β = c * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) {g : E × E → ℝ} (hg : ContDiff ℝ 2 g)
    (g0 : ∀ z : Phase E, 0 ≤ g (up z)) {μ : Measure (Phase E)} [IsProbabilityMeasure μ]
    (hμ : μ = (rho fun x => β * L x).withDensity fun z => ENNReal.ofReal (g (up z)))
    (h : ∀ f : E × E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∫ z, gd c τ s K f (up z) ∂μ = 0) :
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
      ∫ z, gd c τ s K f (up z) * g (up z) ∂rho (fun x => β * L x) = 0 := fun f hf kf => by
    rw [← h f hf kf, hμ, integral_withDensity_eq_integral_toReal_smul mg (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    beta_reduce
    rw [ENNReal.toReal_ofReal (g0 z), smul_eq_mul, mul_comm]
  have k := dir_const hc hD hL gr hK nK hβ hg ig h'
  obtain ⟨z₀⟩ : Nonempty (Phase E) := nonempty_of_isProbabilityMeasure μ
  have e : μ = ENNReal.ofReal (g (up z₀)) • rho fun x => β * L x := by
    rw [hμ, ← withDensity_const]
    congr 1; funext z; rw [k z z₀]
  have e1 : ENNReal.ofReal (g (up z₀)) * (rho fun x => β * L x) Set.univ = 1 := by
    rw [← measure_univ (μ := μ), e, _root_.smul_apply, smul_eq_mul]
  rw [e, prob, ENNReal.eq_inv_of_mul_eq_one_left e1]

/-! ### The limit semigroup -/

section semigroup

open FlowInvariance AnisoScheme AnisoProcess AnisoLimitLaw
open scoped NNReal

variable {L : E → ℝ} {s : E → E} (hs : Score L s) {K : E → E →L[ℝ] E} (hK : LocallyLipschitz K)

theorem dir_prob (c τ : ℝ) [IsFiniteMeasure (rho fun x => c * cod E * L x)] (t : ℝ≥0) :
    (P measurable_KK shear_KK c τ (ll_dscore hs hK c τ) (hK.comp lfst) t).Invariant (prob fun x => c * cod E * L x) := by
  have h4 := keeps_dir c τ hs hK t
  unfold Kernel.Invariant at h4 ⊢
  rw [prob, Measure.bind_smul, h4]
  exact Kernel.aemeasurable _

/-- **The directional thermostat.** Let the noise covariance `C(x) = K(x) K(x)ᵀ` be nonzero at every position, of any rank. Among the
probability laws with a `C²` density, the limit semigroup has exactly one invariant law, `ρ / ρ(1)` with `ρ = e^{-c (D-1) L} dx ⊗ Unif`. -/
theorem dir_unique (hD : 2 ≤ Module.finrank ℝ E) (hL : ContDiff ℝ 2 L) {c τ : ℝ} (hc : c * τ ≠ 0) (nK : ∀ x, K x ≠ 0)
    [fin : IsFiniteMeasure (rho fun x => c * cod E * L x)] (μ : Measure (Phase E)) :
    (IsProbabilityMeasure μ ∧ (∃ p : E × E → ℝ, ContDiff ℝ 2 p ∧ (∀ z : Phase E, 0 ≤ p (up z)) ∧
      μ = ((volume : Measure E).prod (unif E)).withDensity fun z => ENNReal.ofReal (p (up z))) ∧
      ∀ t, (P measurable_KK shear_KK c τ (ll_dscore hs hK c τ) (hK.comp lfst) t).Invariant μ) ↔
      μ = prob fun x => c * cod E * L x := by
  constructor
  · rintro ⟨h1, ⟨p, hp, p0, hμ⟩, h3⟩
    have c0 : Continuous L := hL.continuous
    have hg : ContDiff ℝ 2 fun z : E × E => exp (c * cod E * L z.1) * p z :=
      (contDiff_exp.comp (contDiff_const.mul (hL.comp contDiff_fst))).mul hp
    have m1 : Measurable fun x => ENNReal.ofReal (exp (-(c * cod E * L x))) := by fun_prop
    have m2 : Measurable fun z : Phase E => ENNReal.ofReal (exp (-(c * cod E * L z.1))) := m1.comp measurable_fst
    have m3 : Measurable fun z : Phase E => ENNReal.ofReal (exp (c * cod E * L (up z).1) * p (up z)) :=
      ENNReal.measurable_ofReal.comp (hg.continuous.comp continuous_up).measurable
    have e : μ = (rho fun x => c * cod E * L x).withDensity fun z =>
        ENNReal.ofReal (exp (c * cod E * L (up z).1) * p (up z)) := by
      rw [hμ, rho, prod_withDensity_left m1, ← withDensity_mul _ m2 m3]
      congr 1
      funext z
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (exp_pos _).le, ← mul_assoc, ← exp_add]
      simp [up]
    have a : ∀ f : E × E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∫ z, gd c τ s K f (up z) ∂μ = 0 := fun f hf cf =>
      annihilated measurable_KK shear_KK c τ (ll_dscore hs hK c τ) (hK.comp lfst) μ h3
        (hf.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))) cf
    exact dir_law (β := c * cod E) hc hD (hL.of_le one_le_two) (score_fderiv hs) hK.continuous nK rfl hg
      (fun z => mul_nonneg (exp_pos _).le (p0 z)) e a
  · intro h
    obtain ⟨h1, h2, -⟩ := (AnisoRestrict.law_iff (lam := 1 / 2) (β := c * cod E) hc hD hL (score_fderiv hs)
      (K := fun _ => (1 : ℝ) • ContinuousLinearMap.id ℝ E) continuous_const (a := fun _ => (1 : ℝ) ^ 2)
      (fun _ => AnisoIso.cov_smul_id 1) (fun _ => by positivity) rfl (measure_ne_top _ _) μ).mpr h
    exact ⟨h1, h2, fun t => h ▸ dir_prob hs hK c τ t⟩

/-- The hypotheses can hold: a standard Gaussian target and noise `r P_V` for any subspace `V ≠ 0`. -/
theorem gauss_unique (hD : 2 ≤ Module.finrank ℝ E) {c τ r : ℝ} (hc : 0 < c) (hτ : τ ≠ 0) (hr : r ≠ 0) (V : Submodule ℝ E)
    [Nontrivial V] (μ : Measure (Phase E)) :
    (IsProbabilityMeasure μ ∧ (∃ p : E × E → ℝ, ContDiff ℝ 2 p ∧ (∀ z : Phase E, 0 ≤ p (up z)) ∧
      μ = ((volume : Measure E).prod (unif E)).withDensity fun z => ENNReal.ofReal (p (up z))) ∧
      ∀ t, (P measurable_KK shear_KK c τ (ll_dscore (score_gauss (E := E)) (LocallyLipschitz.const (r • V.starProjection)) c τ)
        ((LocallyLipschitz.const (r • V.starProjection)).comp lfst) t).Invariant μ) ↔
      μ = prob fun x : E => c * cod E * (‖x‖ ^ 2 / 2) := by
  have n1 : 0 < Module.finrank ℝ E - 1 := by omega
  have n2 : (0 : ℝ) < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr n1
  have h1 : 0 < c * cod E := mul_pos hc n2
  haveI : IsFiniteMeasure (rho fun x : E => c * cod E * (‖x‖ ^ 2 / 2)) := ⟨(AnisoRestrict.gauss_fin h1).lt_top⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have nK : r • V.starProjection ≠ 0 := fun h0 => by
    have h2 := congrArg (fun T : E →L[ℝ] E => T (v : E)) h0
    have h3 : V.starProjection (v : E) = v := Submodule.starProjection_eq_self_iff.mpr v.2
    change r • V.starProjection (v : E) = 0 at h2
    rw [h3, smul_eq_zero] at h2
    exact h2.elim hr fun h4 => hv (Subtype.ext h4)
  exact dir_unique score_gauss (LocallyLipschitz.const (r • V.starProjection)) hD ((contDiff_norm_sq ℝ).div_const 2)
    (mul_ne_zero hc.ne' hτ) (fun _ => nK) μ

end semigroup

end RTS.RevUUnique
