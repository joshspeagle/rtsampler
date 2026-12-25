import RTS.Collapse.IsotropicNoise.DensityUniqueness

/-!
# The invariant law with a density is unique (paper: `prop:collapse`(iii))
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.AnisoLaw

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoUnique
  AnisoDirectional AnisoDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem continuous_grad2 {g : E × E → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous fun z : E × E => grad2 (fun v => g (z.1, v)) z.2 := by
  have k1 : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have e : (fun z : E × E => grad2 (fun v => g (z.1, v)) z.2) = fun z =>
      ∑ i, fderiv ℝ g z (0, proj z.2 (stdOrthonormalBasis ℝ E i)) ^ 2 := by
    funext z
    refine sum_congr rfl fun i _ => ?_
    rw [← slice_fderiv hg z.1 z.2]; rfl
  rw [e]
  refine continuous_finsetSum _ fun i _ => ?_
  have cp : Continuous fun z : E × E => proj z.2 (stdOrthonormalBasis ℝ E i) := by unfold proj; fun_prop
  exact (k1.clm_apply (continuous_const.prodMk cp)).pow 2

/-- The noise strength `a(x)` is continuous when `K` is. -/
theorem continuous_strength [Nontrivial E] {K : E → E →L[ℝ] E} (hK : Continuous K) {a : E → ℝ}
    (iso : ∀ x, cov (K x) = a x • ContinuousLinearMap.id ℝ E) : Continuous a := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨n1, -⟩ := polar hv
  have e : a = fun x => ∑ j, ⟪‖v‖⁻¹ • v, K x (stdOrthonormalBasis ℝ E j)⟫ ^ 2 := by
    funext x
    rw [sum_inner_sq, iso x]
    change _ = ⟪‖v‖⁻¹ • v, a x • (‖v‖⁻¹ • v)⟫
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, n1]; ring
  rw [e]
  refine continuous_finsetSum _ fun j _ => ?_
  have : Continuous fun x => K x (stdOrthonormalBasis ℝ E j) := hK.clm_apply continuous_const
  fun_prop

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- The transport part of `χ ψ(g)` when `χ` does not depend on the direction near the sphere. -/
theorem trans_cut (c : ℝ) (s : E → E) {g χ : E × E → ℝ} (g1 : ContDiff ℝ 1 g) (hχ : ContDiff ℝ 1 χ) (z : E × E)
    (flat : ∀ v, fderiv ℝ χ z (0, v) = 0) :
    trans c s (fun z => χ z * psi (g z)) z = χ z * (psi1 (g z) * trans c s g z) + psi (g z) * fderiv ℝ χ z (z.2, 0) := by
  have hψ : ContDiff ℝ 1 fun z => psi (g z) := contDiff_psi.comp g1
  have h1 : fderiv ℝ (fun z => psi (g z)) z = _ :=
    ((hasDerivAt_psi (g z)).comp_hasFDerivAt z ((g1.differentiable one_ne_zero) z).hasFDerivAt).fderiv
  have h2 : trans c s (fun z => psi (g z)) z = psi1 (g z) * trans c s g z := by
    rw [AnisoDensity.trans, h1]
    change psi1 (g z) * fderiv ℝ g z (z.2, 0) + c * (psi1 (g z) * fderiv ℝ g z (0, proj z.2 (s z.1))) = _
    rw [AnisoDensity.trans]; ring
  have h3 : trans c s χ z = fderiv ℝ χ z (z.2, 0) := by rw [AnisoDensity.trans, flat, mul_zero, add_zero]
  rw [trans_mul c s hχ hψ, h2, h3]

/-- Integration by parts in the direction, for one position. -/
theorem slice_cut {g χ : E × E → ℝ} (hg : ContDiff ℝ 2 g) (hχ : ContDiff ℝ 1 χ) (x : E)
    (flat : ∀ (u : Dir E) v, fderiv ℝ χ (x, (u : E)) (0, v) = 0) :
    ∫ u : Dir E, χ (x, (u : E)) * psi1 (g (x, (u : E))) * lap (fun v => g (x, v)) (u : E) ∂unif E =
      -∫ u : Dir E, χ (x, (u : E)) * (psi2 (g (x, (u : E))) * grad2 (fun v => g (x, v)) (u : E)) ∂unif E := by
  have gx : ContDiff ℝ 2 fun v => g (x, v) := hg.comp (contDiff_const.prodMk contDiff_id)
  have gx1 : ContDiff ℝ 1 fun v => g (x, v) := gx.of_le one_le_two
  have χx : ContDiff ℝ 1 fun v => χ (x, v) := hχ.comp (contDiff_const.prodMk contDiff_id)
  have ψx : ContDiff ℝ 1 fun v => psi1 (g (x, v)) := contDiff_psi1.comp gx1
  have k := lap_ibp (χx.mul ψx) gx
  have e2 : ∀ u : Dir E, ∑ i, tang (stdOrthonormalBasis ℝ E i) (fun v => χ (x, v) * psi1 (g (x, v))) (u : E) *
      tang (stdOrthonormalBasis ℝ E i) (fun v => g (x, v)) (u : E) =
      χ (x, (u : E)) * (psi2 (g (x, (u : E))) * grad2 (fun v => g (x, v)) (u : E)) := fun u => by
    rw [grad2, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h3 : tang (stdOrthonormalBasis ℝ E i) (fun v => χ (x, v)) (u : E) = 0 := by
      rw [tang, slice_fderiv hχ]; exact flat u _
    rw [tang_mul _ χx ψx, tang_comp _ gx1 (u : E) (hasDerivAt_psi1 (g (x, (u : E)))), h3]; ring
  rw [← integral_congr_ae (.of_forall e2)]; exact k

/-- The three integrands of the dissipation identity. -/
noncomputable def F1 (w : E → ℝ) (c : ℝ) (s : E → E) (g χ : E × E → ℝ) (z : Phase E) : ℝ :=
  exp (-w z.1) * (χ (up z) * (psi1 (g (up z)) * trans c s g (up z)))

/-- The cutoff term. -/
noncomputable def F2 (w : E → ℝ) (g χ : E × E → ℝ) (z : Phase E) : ℝ :=
  exp (-w z.1) * (psi (g (up z)) * fderiv ℝ χ (up z) ((z.2 : E), 0))

/-- The dissipation term. -/
noncomputable def F3 (w : E → ℝ) (γ : ℝ) (a : E → ℝ) (g χ : E × E → ℝ) (z : Phase E) : ℝ :=
  exp (-w z.1) * (χ (up z) * (γ * a z.1 * (psi2 (g (up z)) * grad2 (fun v => g (z.1, v)) (z.2 : E))))

theorem int_F1 {w : E → ℝ} (cw : Continuous w) (c : ℝ) {s : E → E} (hs : Continuous s) {g χ : E × E → ℝ}
    (g1 : ContDiff ℝ 1 g) (hχ : ContDiff ℝ 1 χ) (cχ : HasCompactSupport χ) :
    Integrable (F1 w c s g χ) ((volume : Measure E).prod (unif E)) := by
  have cu : Continuous (up : Phase E → E × E) := continuous_up
  have ce : Continuous fun z : Phase E => exp (-w z.1) := by fun_prop
  have c1 : Continuous fun z : Phase E => χ (up z) := hχ.continuous.comp cu
  have c2 : Continuous fun z : Phase E => psi1 (g (up z)) := contDiff_psi1.continuous.comp (g1.continuous.comp cu)
  have c3 : Continuous fun z : Phase E => trans c s g (up z) := (continuous_trans c hs g1).comp cu
  exact integrable_cpt (ce.mul (c1.mul (c2.mul c3))) cχ fun z hz => by
    rw [F1, image_eq_zero_of_notMem_tsupport hz, zero_mul, mul_zero]

theorem int_F2 {w : E → ℝ} (cw : Continuous w) {g χ : E × E → ℝ}
    (g1 : ContDiff ℝ 1 g) (hχ : ContDiff ℝ 1 χ) (cχ : HasCompactSupport χ) :
    Integrable (F2 w g χ) ((volume : Measure E).prod (unif E)) := by
  have cu : Continuous (up : Phase E → E × E) := continuous_up
  have ce : Continuous fun z : Phase E => exp (-w z.1) := by fun_prop
  have c1 : Continuous fun z : Phase E => psi (g (up z)) := contDiff_psi.continuous.comp (g1.continuous.comp cu)
  have c2 : Continuous fun z : Phase E => fderiv ℝ χ (up z) ((z.2 : E), 0) :=
    ((hχ.continuous_fderiv one_ne_zero).comp cu).clm_apply (by fun_prop)
  exact integrable_cpt (ce.mul (c1.mul c2)) cχ fun z hz => by
    rw [F2, fderiv_of_notMem_tsupport ℝ hz, _root_.zero_apply, mul_zero, mul_zero]

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem continuous_grad2_up {g : E × E → ℝ} (g1 : ContDiff ℝ 1 g) :
    Continuous fun z : Phase E => grad2 (fun v => g (z.1, v)) (z.2 : E) :=
  Continuous.comp (g := fun z : E × E => grad2 (fun v => g (z.1, v)) z.2) (f := fun z : Phase E => (z.1, (z.2 : E)))
    (continuous_grad2 g1) (by fun_prop)

theorem int_F3 {w : E → ℝ} (cw : Continuous w) (γ : ℝ) {a : E → ℝ} (ca : Continuous a) {g χ : E × E → ℝ}
    (g1 : ContDiff ℝ 1 g) (hχ : ContDiff ℝ 1 χ) (cχ : HasCompactSupport χ) :
    Integrable (F3 w γ a g χ) ((volume : Measure E).prod (unif E)) := by
  have cu : Continuous (up : Phase E → E × E) := continuous_up
  have ce : Continuous fun z : Phase E => exp (-w z.1) := by fun_prop
  have c1 : Continuous fun z : Phase E => χ (up z) := hχ.continuous.comp cu
  have c2 : Continuous fun z : Phase E => psi2 (g (up z)) := continuous_psi2.comp (g1.continuous.comp cu)
  have c4 : Continuous fun z : Phase E => γ * a z.1 := continuous_const.mul (ca.comp continuous_fst)
  have c5 : Continuous (F3 w γ a g χ) := by
    unfold F3
    exact ce.mul (c1.mul (c4.mul (c2.mul (continuous_grad2_up g1))))
  exact integrable_cpt c5 cχ fun z hz => by
    rw [F3, image_eq_zero_of_notMem_tsupport hz, zero_mul, mul_zero]

theorem F1_add_F2 {c : ℝ} {L : E → ℝ} (hL : ContDiff ℝ 1 L) {s : E → E}
    (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) {β : ℝ} (hβ : β = c * ((Module.finrank ℝ E - 1 : ℕ) : ℝ))
    {g χ : E × E → ℝ} (g1 : ContDiff ℝ 1 g) (hχ : ContDiff ℝ 1 χ) (cχ : HasCompactSupport χ)
    (flat : ∀ (z : Phase E) v, fderiv ℝ χ (up z) (0, v) = 0) :
    ∫ z, F1 (fun x => β * L x) c s g χ z ∂((volume : Measure E).prod (unif E)) +
      ∫ z, F2 (fun x => β * L x) g χ z ∂((volume : Measure E).prod (unif E)) = 0 := by
  have hψ : ContDiff ℝ 1 fun z => psi (g z) := contDiff_psi.comp g1
  have cL : Continuous fun x => β * L x := continuous_const.mul hL.continuous
  have t : ∫ z : Phase E, exp (-(β * L z.1)) * trans c s (fun z => χ z * psi (g z)) (up z)
      ∂((volume : Measure E).prod (unif E)) = 0 :=
    (integral_transport c hL gr (hχ.mul hψ) (cχ.mul_right (f' := fun z => psi (g z))) hβ).2
  rw [← integral_add (int_F1 cL c (continuous_score hL gr) g1 hχ cχ) (int_F2 cL g1 hχ cχ), ← t]
  refine integral_congr_ae (.of_forall fun z => ?_)
  beta_reduce
  rw [trans_cut c s g1 hχ (up z) (flat z), F1, F2, mul_add]; rfl

theorem F1_eq_F3 {c γ : ℝ} {w : E → ℝ} (cw : Continuous w) {s : E → E} (hs : Continuous s) {a : E → ℝ}
    (ca : Continuous a) {g χ : E × E → ℝ} (hg : ContDiff ℝ 2 g)
    (eq : ∀ z : Phase E, trans c s g (up z) = γ * a z.1 * lap (fun v => g (z.1, v)) (z.2 : E))
    (hχ : ContDiff ℝ 1 χ) (cχ : HasCompactSupport χ) (flat : ∀ (z : Phase E) v, fderiv ℝ χ (up z) (0, v) = 0) :
    ∫ z, F1 w c s g χ z ∂((volume : Measure E).prod (unif E)) =
      -∫ z, F3 w γ a g χ z ∂((volume : Measure E).prod (unif E)) := by
  have g1 : ContDiff ℝ 1 g := hg.of_le one_le_two
  rw [integral_prod _ (int_F1 cw c hs g1 hχ cχ), integral_prod _ (int_F3 cw γ ca g1 hχ cχ), ← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  have e3 : ∀ u : Dir E, F1 w c s g χ (x, u) =
      exp (-w x) * (γ * a x) * (χ (x, (u : E)) * psi1 (g (x, (u : E))) * lap (fun v => g (x, v)) (u : E)) :=
    fun u => by rw [F1, eq]; simp only [up]; ring
  have e4 : ∀ u : Dir E, F3 w γ a g χ (x, u) = exp (-w x) * (γ * a x) *
        (χ (x, (u : E)) * (psi2 (g (x, (u : E))) * grad2 (fun v => g (x, v)) (u : E))) := fun u => by
    rw [F3]; simp only [up]; ring
  simp only [e3, e4]
  rw [integral_const_mul, integral_const_mul, slice_cut hg hχ x fun u => flat (x, u)]; ring

/-- The dissipation identity. The cutoff `χ` does not depend on the direction near the sphere. -/
theorem dissipation {c γ : ℝ} {L : E → ℝ} (hL : ContDiff ℝ 1 L) {s : E → E}
    (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) {a : E → ℝ} (ca : Continuous a) {β : ℝ}
    (hβ : β = c * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) {g : E × E → ℝ} (hg : ContDiff ℝ 2 g)
    (eq : ∀ z : Phase E, trans c s g (up z) = γ * a z.1 * lap (fun v => g (z.1, v)) (z.2 : E))
    {χ : E × E → ℝ} (hχ : ContDiff ℝ 1 χ) (cχ : HasCompactSupport χ)
    (flat : ∀ (z : Phase E) v, fderiv ℝ χ (up z) (0, v) = 0) :
    ∫ z, F3 (fun x => β * L x) γ a g χ z ∂((volume : Measure E).prod (unif E)) =
      ∫ z, F2 (fun x => β * L x) g χ z ∂((volume : Measure E).prod (unif E)) := by
  have h1 := F1_add_F2 hL gr hβ (hg.of_le one_le_two) hχ cχ flat
  have cL : Continuous fun x => β * L x := continuous_const.mul hL.continuous
  rw [F1_eq_F3 cL (continuous_score hL gr) ca hg eq hχ cχ flat] at h1
  linarith

end RTS.AnisoLaw
