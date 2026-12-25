import RTS.Dynamics.Flow.FrequencyOfTarget

/-!
# The collective frequency and the Laplacian (paper: `thm:omega-L`(i))

The second derivative of `L` along the flow has mean zero and conditional mean `(ΔL - |s|²)/D` given
the position. Hence `E ΔL = E |s|² = D E L̇²`, and the integration by parts of the paper follows from
the invariance of the flow. A target with positive variance of `L` has a positive frequency.
-/

open MeasureTheory Measure ProbabilityTheory Real Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal NNReal Laplacian

namespace RTS.FlowLaplace

open RTS.Sampler RTS.FlowMap RTS.FlowInvariance RTS.FlowFrequency RTS.FlowOmega RTS.SphereMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : E → ℝ}

theorem lieN_one (hL : ContDiff ℝ 3 L) (F : E → E) (p : E × E) :
    lieN F (fun p => L p.1) 1 p = fderiv ℝ L p.1 p.2 := by
  have h : HasFDerivAt (fun p : E × E => L p.1)
      ((fderiv ℝ L p.1).comp (ContinuousLinearMap.fst ℝ E E)) p :=
    (hL.differentiable (by norm_num) p.1).hasFDerivAt.comp p hasFDerivAt_fst
  change fderiv ℝ (fun p : E × E => L p.1) p (field F p) = _
  rw [h.fderiv]; rfl

theorem lieN_two (hL : ContDiff ℝ 3 L) (F : E → E) (p : E × E) :
    lieN F (fun p => L p.1) 2 p =
      fderiv ℝ (fderiv ℝ L) p.1 p.2 p.2 + fderiv ℝ L p.1 (tang (F p.1) p.2) := by
  have d : Differentiable ℝ (fderiv ℝ L) :=
    (hL.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have h1 : HasFDerivAt (fun p : E × E => fderiv ℝ L p.1)
      ((fderiv ℝ (fderiv ℝ L) p.1).comp (ContinuousLinearMap.fst ℝ E E)) p :=
    (d p.1).hasFDerivAt.comp p hasFDerivAt_fst
  have h := h1.clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := E) (p := p))
  change fderiv ℝ (lieN F _ 1) p (field F p) = _
  rw [funext (lieN_one hL F), h.fderiv]
  simp [field, add_comm]

variable [FiniteDimensional ℝ E]

theorem fderiv_grad (L : E → ℝ) (x v : E) : fderiv ℝ L x v = ⟪gradient L x, v⟫ := by
  rw [gradient, toDual_symm_apply]

variable [MeasurableSpace E] [BorelSpace E]

/-- The first derivative of `L` along the flow is `∇L(x) · u`. -/
theorem dot_one (hL : ContDiff ℝ 3 L) (z : Phase E) :
    dot (fld L) L 1 z = ⟪(z.2 : E), gradient L z.1⟫ := by
  rw [dot_eq (contDiff_fld hL) hL (by norm_num), lieN_one hL, fderiv_grad, real_inner_comm]; rfl

/-- The second derivative of `L` along the flow. -/
theorem dot_two (hL : ContDiff ℝ 3 L) (z : Phase E) :
    dot (fld L) L 2 z = fderiv ℝ (fderiv ℝ L) z.1 z.2 z.2 -
      (cod E : ℝ)⁻¹ * (‖gradient L z.1‖ ^ 2 - ⟪(z.2 : E), gradient L z.1⟫ ^ 2) := by
  rw [dot_eq (contDiff_fld hL) hL (by norm_num), lieN_two hL, fderiv_grad]
  simp only [emb, tang, fld, inner_sub_right, inner_smul_right, inner_neg_right,
    real_inner_self_eq_norm_sq, real_inner_comm (z.2 : E) (gradient L z.1)]
  ring

/-- The sphere average of a quadratic form is its trace over `D`. -/
theorem avg_bilin [Nontrivial E] (B : E →L[ℝ] E →L[ℝ] ℝ) :
    ∫ u : Dir E, B u u ∂unif E =
      (∑ i, B (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)) / Module.finrank ℝ E := by
  set b := stdOrthonormalBasis ℝ E
  have e : ∀ u : Dir E, B u u = ∑ i, ∑ j, B (b i) (b j) * (⟪(u : E), b i⟫ * ⟪(u : E), b j⟫) := by
    intro u
    have h1 : ∀ w : E, B (u : E) w = ∑ i, ⟪b i, (u : E)⟫ * B (b i) w := fun w => by
      conv_lhs => rw [← b.sum_repr (u : E)]
      rw [_root_.map_sum, _root_.sum_apply]; simp [b.repr_apply_apply]
    have h2 : ∀ i, B (b i) (u : E) = ∑ j, ⟪b j, (u : E)⟫ * B (b i) (b j) := fun i => by
      conv_lhs => rw [← b.sum_repr (u : E)]
      rw [_root_.map_sum]; simp [b.repr_apply_apply]
    rw [h1]
    simp_rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (u : E) (b i), real_inner_comm (u : E) (b j)]; ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_dir (by fun_prop), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_dir (by fun_prop)]
  simp_rw [integral_const_mul, second_pair]
  rw [Finset.sum_eq_single i (fun j _ h => by rw [b.inner_eq_zero h.symm]; simp) (by simp)]
  rw [real_inner_self_eq_norm_sq, b.norm_eq_one]; ring

theorem laplacian_eq (L : E → ℝ) (x : E) :
    Δ L x = ∑ i, fderiv ℝ (fderiv ℝ L) x (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [iteratedFDeriv_two_apply]

/-- The target `π = e^{-L} dx`. -/
noncomputable def piL (L : E → ℝ) : Measure E :=
  (volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-L x))

theorem rho_eq (L : E → ℝ) : rho L = (piL L).prod (unif E) := rfl

/-- The conditional mean of the second derivative given the position. -/
theorem avg_dot_two (hL : ContDiff ℝ 3 L) (hD : 2 ≤ Module.finrank ℝ E) (x : E) :
    ∫ u : Dir E, dot (fld L) L 2 (x, u) ∂unif E =
      (Δ L x - ‖gradient L x‖ ^ 2) / Module.finrank ℝ E := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  simp_rw [dot_two hL]
  have c : (cod E : ℝ) = Module.finrank ℝ E - 1 := by
    rw [cod, Nat.cast_sub (by omega)]; simp
  have hc : (cod E : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
    rw [c]; linarith
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
    linarith
  have i1 : Integrable (fun u : Dir E => fderiv ℝ (fderiv ℝ L) x u u) (unif E) :=
    integrable_dir (by fun_prop)
  have i2 : Integrable (fun u : Dir E => ⟪(u : E), gradient L x⟫ ^ 2) (unif E) :=
    integrable_dir (by fun_prop)
  have i3 : Integrable (fun u : Dir E => (cod E : ℝ)⁻¹ *
      (‖gradient L x‖ ^ 2 - ⟪(u : E), gradient L x⟫ ^ 2)) (unif E) :=
    integrable_dir (by fun_prop)
  rw [integral_sub i1 i3, avg_bilin, ← laplacian_eq,
    integral_const_mul, integral_sub (integrable_const _) i2, SphereMoments.second]
  simp only [integral_const, probReal_univ, one_smul]
  field_simp
  rw [c]; ring

variable [IsProbabilityMeasure (rho L)]

/-- `E_π ΔL = E_π |s|² = D E L̇²`. The Laplacian is integrable whenever the first two derivatives of
`L` along the flow are square integrable. -/
theorem laplace_form (hL : ContDiff ℝ 3 L) (hD : 2 ≤ Module.finrank ℝ E)
    (hm : ∀ k ≤ 3, MemLp (dot (fld L) L k) 2 (rho L)) :
    Integrable (Δ L) (piL L) ∧ Integrable (fun x => ‖gradient L x‖ ^ 2) (piL L) ∧
      ∫ x, Δ L x ∂piL L = ∫ x, ‖gradient L x‖ ^ 2 ∂piL L ∧
      ∫ x, ‖gradient L x‖ ^ 2 ∂piL L = Module.finrank ℝ E * ∫ z, dot (fld L) L 1 z ^ 2 ∂rho L := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  haveI : SFinite (piL L) := by unfold piL; infer_instance
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
    linarith
  obtain ⟨-, h1, -⟩ := steps hL hm
  have i1 : Integrable (fun z => dot (fld L) L 1 z ^ 2) ((piL L).prod (unif E)) :=
    (hm 1 (by norm_num)).integrable_sq
  have i2 : Integrable (dot (fld L) L 2) ((piL L).prod (unif E)) :=
    (hm 2 (by norm_num)).integrable one_le_two
  have a1 : ∀ x, ∫ u : Dir E, dot (fld L) L 1 (x, u) ^ 2 ∂unif E =
      ‖gradient L x‖ ^ 2 / Module.finrank ℝ E := fun x => by
    simp_rw [dot_one hL]; exact SphereMoments.second _
  have j1 : Integrable (fun x => ‖gradient L x‖ ^ 2 / Module.finrank ℝ E) (piL L) := by
    have := i1.integral_prod_left; simpa only [a1] using this
  have j2 : Integrable (fun x => (Δ L x - ‖gradient L x‖ ^ 2) / Module.finrank ℝ E) (piL L) := by
    have := i2.integral_prod_left; simpa only [avg_dot_two hL hD] using this
  have k1 : Integrable (fun x => ‖gradient L x‖ ^ 2) (piL L) := by
    have := j1.mul_const (Module.finrank ℝ E : ℝ)
    simpa only [div_mul_cancel₀ _ hn] using this
  have k2 : Integrable (Δ L) (piL L) := by
    have := (j2.mul_const (Module.finrank ℝ E : ℝ)).add k1
    refine this.congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply, div_mul_cancel₀ _ hn, sub_add_cancel]
  have z : ∫ z, dot (fld L) L 2 z ∂rho L = 0 :=
    mean_deriv (flow_Flow hL hD) h1.deriv h1.cont (h1.mem.integrable one_le_two)
      (h1.mem'.integrable one_le_two)
  rw [rho_eq, integral_prod _ i2] at z
  simp_rw [avg_dot_two hL hD] at z
  rw [integral_div, integral_sub k2 k1, div_eq_zero_iff] at z
  refine ⟨k2, k1, by rcases z with z | z <;> [linarith; exact absurd z hn], ?_⟩
  rw [rho_eq, integral_prod _ i1]
  simp_rw [a1]
  rw [integral_div]; field_simp

theorem var_pi (hL : ContDiff ℝ 3 L) (hD : 2 ≤ Module.finrank ℝ E) :
    Var[fun z : Phase E => L z.1; rho L] = Var[L; piL L] := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  haveI : SFinite (piL L) := by unfold piL; infer_instance
  have mp : MeasurePreserving (Prod.fst : Phase E → E) (rho L) (piL L) := by
    rw [rho_eq]; exact measurePreserving_fst
  exact mp.variance_fun_comp hL.continuous.measurable.aemeasurable

/-- The frequency is positive as soon as `L` is not constant. -/
theorem om2_pos (hL : ContDiff ℝ 3 L) (hD : 2 ≤ Module.finrank ℝ E)
    (hm : ∀ k ≤ 3, MemLp (dot (fld L) L k) 2 (rho L))
    (hV : 0 < Var[fun z : Phase E => L z.1; rho L]) : 0 < om2 L := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨-, k1, -, e⟩ := laplace_form hL hD hm
  have n1 : 0 ≤ ∫ z, dot (fld L) L 1 z ^ 2 ∂rho L := integral_nonneg fun z => sq_nonneg _
  rcases n1.eq_or_lt with h | h
  · exfalso
    rw [← h, mul_zero, integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) k1] at e
    have ac : (volume : Measure E) ≪ piL L := withDensity_absolutelyContinuous'
      (hL.continuous.neg.rexp.measurable.ennreal_ofReal.aemeasurable)
      (.of_forall fun x => by simpa using exp_pos _)
    have c : Continuous fun x => ‖gradient L x‖ ^ 2 := (contDiff_gradient hL).continuous.norm.pow 2
    have g0 : (fun x => ‖gradient L x‖ ^ 2) = fun _ => 0 :=
      (c.ae_eq_iff_eq volume continuous_const).mp (ac.ae_le e)
    have f0 : ∀ x, fderiv ℝ L x = 0 := fun x => by
      ext v
      rw [fderiv_grad, norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (congrFun g0 x))]; simp
    have hc : ∀ x, L x = L 0 := fun x =>
      is_const_of_fderiv_eq_zero (hL.differentiable (by norm_num)) f0 x 0
    simp_rw [hc] at hV
    rw [variance_eq_integral measurable_const.aemeasurable] at hV
    simp at hV
  · exact div_pos h hV

/-- **`thm:omega-L`.** The potential `L ∈ C³` has normalised density `e^{-L}`, positive variance and
square-integrable derivatives of order at most three along the flow. -/
theorem omega_L (hL : ContDiff ℝ 3 L) (hD : 2 ≤ Module.finrank ℝ E)
    (hm : ∀ k ≤ 3, MemLp (dot (fld L) L k) 2 (rho L)) (hV : 0 < Var[L; piL L]) :
    -- (i) the two forms of the frequency and the expansion
    (0 < om2 L ∧ Integrable (Δ L) (piL L) ∧
      om2 L = (∫ x, Δ L x ∂piL L) / (Module.finrank ℝ E * Var[L; piL L]) ∧
      ∀ S, |corr L S - (1 - om2 L * S ^ 2 / 2 + om4 L * S ^ 4 / 24)| ≤
        S ^ 6 * (∫ z, dot (fld L) L 3 z ^ 2 ∂rho L) / (720 * Var[L; piL L])) ∧
    -- (ii) the spectral measure and its moments
    ((∃! ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν.map (fun ω => -ω) = ν ∧
        ∀ S, ∫ ω, cos (ω * S) ∂ν = corr L S) ∧
      ∀ ν : Measure ℝ, IsProbabilityMeasure ν → (∀ S, ∫ ω, cos (ω * S) ∂ν = corr L S) →
        Integrable (fun ω : ℝ => ω ^ 4) ν ∧ ∫ ω, ω ^ 2 ∂ν = om2 L ∧ ∫ ω, ω ^ 4 ∂ν = om4 L ∧
        Var[fun ω => ω ^ 2; ν] / (∫ ω, ω ^ 2 ∂ν) ^ 2 = om4 L / om2 L ^ 2 - 1) ∧
    -- (iii) comparison with the cosine
    (∀ S, |corr L S - cos (√(om2 L) * S)| ≤ √(om2 L) * |S| * √(om4 L / om2 L ^ 2 - 1)) ∧
    1 - corr L (2 * π / √(om2 L)) ≤ 2 * π ^ 2 * (om4 L / om2 L ^ 2 - 1) := by
  rw [← var_pi hL hD] at hV ⊢
  have hΩ := om2_pos hL hD hm hV
  obtain ⟨k2, -, e1, e2⟩ := laplace_form hL hD hm
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
    linarith
  have sq : √(om2 L) ^ 2 = om2 L := sq_sqrt hΩ.le
  have h3 := omega_iii hL hD hm hV (sqrt_pos.mpr hΩ) sq
  rw [show √(om2 L) ^ 4 = (√(om2 L) ^ 2) ^ 2 by ring, sq] at h3
  refine ⟨⟨hΩ, k2, ?_, omega_i hL hD hm hV⟩, omega_ii hL hD hm hV hΩ, h3⟩
  rw [e1, e2, om2]; field_simp

end RTS.FlowLaplace
