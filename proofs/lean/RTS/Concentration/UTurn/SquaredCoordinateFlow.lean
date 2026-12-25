import RTS.Concentration.UTurn.UTurnCriterion
import RTS.Concentration.FixedStep.RotationInvariantStationary

/-!
# The squared coordinate along the flow (paper: `prop:uturn-shift`)

For the flow on `N(0, I_D)` from `ρ₀` and a unit vector `e` the correlation of `(e·x_0)²` and `(e·x_t)²` at
`t = √D ϑ` is within `C(Θ)/√D` of `cos² ϑ` for `0 ≤ ϑ ≤ Θ`, so it returns to `1` at the half turn. The
flow and `ρ₀` are invariant under rotations. The mean square of one coordinate of the distance to the
rotation of `LargeFlow` is therefore `1/D` times the mean square of its norm.
-/

open MeasureTheory Measure Real Set Metric ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.LargeSquare

open Sampler FlowMap FlowVarW GaussianStart LargeFlow Existence ProductStart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Rotations -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- The flow commutes with rotations. -/
theorem flow_rot (g : E ≃ₗᵢ[ℝ] E) (t : ℝ) (z : Phase E) : flow (G E) t (rotS g z) = rotS g (flow (G E) t z) := by
  have h : IsRay (G E) fun t => rotS g (flow (G E) t z) := fun t => by
    obtain ⟨h1, h2⟩ := isRay_flow (F := G E) lip_G z t
    have L : ∀ x : E, HasFDerivAt (g : E → E) (g.toContinuousLinearEquiv : E →L[ℝ] E) x := fun x =>
      (g.toContinuousLinearEquiv : E →L[ℝ] E).hasFDerivAt
    refine ⟨(L _).comp_hasDerivAt t h1, ((L _).comp_hasDerivAt t h2).congr_deriv ?_⟩
    change g (tang (G E (flow (G E) t z).1) (flow (G E) t z).2) =
      tang (G E (g (flow (G E) t z).1)) (g (flow (G E) t z).2)
    simp only [tang, G, map_sub, map_smul, map_neg, ← smul_neg, inner_smul_right, inner_neg_right,
      g.inner_map_map]
  have := h.eq_flow lip_G t
  simp only [flow_zero lip_G] at this
  exact this.symm

theorem unif_rot [Nontrivial E] (g : E ≃ₗᵢ[ℝ] E) : (unif E).map (rotD g) = unif E := by
  obtain ⟨e⟩ := SphereMoments.dir_nonempty (E := E)
  have mr : Measurable (rotD g) := (g.continuous.comp continuous_subtype_val).measurable.subtype_mk
  have mg : Measurable (g : E → E) := g.continuous.measurable
  rw [← dir_law e, Measure.map_map mr (dir_meas e)]
  conv_rhs => rw [← stdGaussian_map g]
  rw [Measure.map_map (dir_meas e) mg]
  refine Measure.map_congr ?_
  filter_upwards [gauss_point (0 : E)] with x hx
  have : g x ≠ 0 := by simpa using hx
  ext
  change g (dir e x : E) = (dir e (g x) : E)
  rw [dir_of e hx, dir_of e this, g.norm_map, map_smul]

theorem rho_rot [Nontrivial E] (g : E ≃ₗᵢ[ℝ] E) : MeasurePreserving (rotS g) (rho (L0 : E → ℝ)) (rho L0) := by
  have mr : Measurable (rotD g) := (g.continuous.comp continuous_subtype_val).measurable.subtype_mk
  have mg : Measurable (g : E → E) := g.continuous.measurable
  refine ⟨(continuous_rotS g).measurable, ?_⟩
  have : rotS g = Prod.map g (rotD g) := rfl
  rw [rho_L0, this, ← Measure.map_prod_map _ _ mg mr, stdGaussian_map, unif_rot]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem exists_rot {a b : E} (h : ‖a‖ = ‖b‖) : ∃ g : E ≃ₗᵢ[ℝ] E, g a = b :=
  ⟨(ℝ ∙ (a - b))ᗮ.reflection, Submodule.reflection_sub h⟩

theorem int_pres {Φ : Phase E → Phase E} (h : MeasurePreserving Φ (rho (L0 : E → ℝ)) (rho L0)) {f : Phase E → ℝ}
    (hf : Measurable f) : ∫ z, f (Φ z) ∂rho (L0 : E → ℝ) = ∫ z, f z ∂rho (L0 : E → ℝ) := by
  conv_rhs => rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

/-- One coordinate of an equivariant vector carries `1/D` of its mean square. -/
theorem coord_sq [Nontrivial E] {d : Phase E → E} (md : Measurable d)
    (hd : ∀ (g : E ≃ₗᵢ[ℝ] E) z, d (rotS g z) = g (d z))
    (i : Integrable (fun z => ‖d z‖ ^ 2) (rho (L0 : E → ℝ))) {e : E} (he : ‖e‖ = 1) :
    dm E * ∫ z, ⟪e, d z⟫ ^ 2 ∂rho (L0 : E → ℝ) = ∫ z, ‖d z‖ ^ 2 ∂rho (L0 : E → ℝ) := by
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) := ⟨stdOrthonormalBasis ℝ E⟩
  have mb : ∀ a : E, Measurable fun z => ⟪a, d z⟫ ^ 2 := fun a => (measurable_const.inner md).pow_const 2
  have ii : ∀ k, Integrable (fun z => ⟪b k, d z⟫ ^ 2) (rho (L0 : E → ℝ)) := fun k =>
    i.mono' (mb _).aestronglyMeasurable (.of_forall fun z => by
      rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have := abs_real_inner_le_norm (b k) (d z)
      rw [b.norm_eq_one, one_mul] at this
      exact pow_le_pow_left₀ (abs_nonneg _) this 2)
  have same : ∀ k, ∫ z, ⟪b k, d z⟫ ^ 2 ∂rho (L0 : E → ℝ) = ∫ z, ⟪e, d z⟫ ^ 2 ∂rho (L0 : E → ℝ) := fun k => by
    obtain ⟨g, hg⟩ := exists_rot (a := e) (b := b k) (by rw [he, b.norm_eq_one])
    rw [← int_pres (rho_rot g) (mb (b k))]
    refine integral_congr_ae (.of_forall fun z => ?_)
    beta_reduce
    rw [hd, ← hg, g.inner_map_map]
  have : ∀ z, ‖d z‖ ^ 2 = ∑ k, ⟪b k, d z⟫ ^ 2 := fun z => (b.sum_sq_inner_right (d z)).symm
  simp only [this]
  rw [integral_finsetSum _ fun k _ => ii k]
  simp [same, dm]

/-! ### Moments of one coordinate of the start -/

/-- The sixth moment of `N(0, 1)`. -/
noncomputable def C6 : ℝ := ∫ y, y ^ 6 ∂gaussianReal 0 1

section coord

variable [Nontrivial E] {e : E} (he : ‖e‖ = 1)
include he

theorem int_coord (k : ℕ) : Integrable (fun z : Phase E => ⟪e, z.1⟫ ^ k) (rho L0) := by
  rw [rho_L0]
  have h : Integrable (fun x : E => ⟪e, x⟫ ^ k) (stdGaussian E) :=
    (ChiMoments.integrable_norm k).mono' (by fun_prop) (.of_forall fun x => by
      rw [norm_pow, norm_eq_abs]
      have := abs_real_inner_le_norm e x
      rw [he, one_mul] at this
      exact pow_le_pow_left₀ (abs_nonneg _) this k)
  exact h.comp_fst _

theorem mean_coord (k : ℕ) : ∫ z : Phase E, ⟪e, z.1⟫ ^ k ∂rho (L0 : E → ℝ) = ∫ y, y ^ k ∂gaussianReal 0 1 := by
  have h1 := (SphereMoments.unit_law he).integral_comp (f := fun y : ℝ => y ^ k) (by fun_prop)
  rw [rho_L0, integral_fun_fst (f := fun x : E => ⟪e, x⟫ ^ k), probReal_univ, one_smul, ← h1]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [real_inner_comm]

theorem mean_two : ∫ z : Phase E, ⟪e, z.1⟫ ^ 2 ∂rho (L0 : E → ℝ) = 1 := by
  rw [rho_L0, integral_fun_fst (f := fun x : E => ⟪e, x⟫ ^ 2), probReal_univ, one_smul]
  have := SphereMoments.gauss_sq e
  simp only [real_inner_comm] at this ⊢
  rw [this, he, one_pow]

theorem mean_four : ∫ z : Phase E, ⟪e, z.1⟫ ^ 4 ∂rho (L0 : E → ℝ) = 3 := by
  rw [mean_coord he, EnergyLaw.gaussian_fourth]

/-- The mean of the rotated coordinate: `E[(cos ϑ x₁ + sin ϑ v₁)² x₁²] = 1 + 2 cos² ϑ`. -/
theorem mean_rot (ϑ : ℝ) :
    Integrable (fun z : Phase E => (√(dm E) * ⟪e, (z.2 : E)⟫) ^ 2 * ⟪e, z.1⟫ ^ 4) (rho L0) ∧
    ∫ z : Phase E, (√(dm E) * ⟪e, (z.2 : E)⟫) ^ 2 * ⟪e, z.1⟫ ^ 4 ∂rho (L0 : E → ℝ) = 3 ∧
    Integrable (fun z : Phase E => (cos ϑ * ⟪e, z.1⟫ + sin ϑ * (√(dm E) * ⟪e, (z.2 : E)⟫)) ^ 2 * ⟪e, z.1⟫ ^ 2)
      (rho L0) ∧
    ∫ z : Phase E, (cos ϑ * ⟪e, z.1⟫ + sin ϑ * (√(dm E) * ⟪e, (z.2 : E)⟫)) ^ 2 * ⟪e, z.1⟫ ^ 2 ∂rho (L0 : E → ℝ) =
      1 + 2 * cos ϑ ^ 2 := by
  have n0 : 0 < dm E := by unfold dm; exact_mod_cast Module.finrank_pos
  have ss : √(dm E) ^ 2 = dm E := sq_sqrt n0.le
  have ig : ∀ k, Integrable (fun x : E => ⟪e, x⟫ ^ k) (stdGaussian E) := fun k =>
    (ChiMoments.integrable_norm k).mono' (by fun_prop) (.of_forall fun x => by
      rw [norm_pow, norm_eq_abs]
      have := abs_real_inner_le_norm e x
      rw [he, one_mul] at this
      exact pow_le_pow_left₀ (abs_nonneg _) this k)
  have iu : ∀ k, Integrable (fun u : Dir E => (√(dm E) * ⟪e, (u : E)⟫) ^ k) (unif E) := fun k =>
    SphereMoments.integrable_dir (by fun_prop)
  have u1 : ∫ u : Dir E, (√(dm E) * ⟪e, (u : E)⟫) ^ 1 ∂unif E = 0 := by
    have m : Measurable fun u : Dir E => (√(dm E) * ⟪e, (u : E)⟫) ^ 1 := by fun_prop
    have h := integral_map (μ := unif E) (φ := fun u : Dir E => -u) unif_neg.measurable.aemeasurable
      (f := fun u : Dir E => (√(dm E) * ⟪e, (u : E)⟫) ^ 1) m.aestronglyMeasurable
    rw [unif_neg.map_eq] at h
    have h2 : ∫ u : Dir E, (√(dm E) * ⟪e, ((-u : Dir E) : E)⟫) ^ 1 ∂unif E =
        -∫ u : Dir E, (√(dm E) * ⟪e, (u : E)⟫) ^ 1 ∂unif E := by
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun u => ?_)
      simp
    linarith
  have u2 : ∫ u : Dir E, (√(dm E) * ⟪e, (u : E)⟫) ^ 2 ∂unif E = 1 := by
    have h := SphereMoments.second (E := E) e
    rw [he] at h
    have : ∀ u : Dir E, (√(dm E) * ⟪e, (u : E)⟫) ^ 2 = dm E * ⟪(u : E), e⟫ ^ 2 := fun u => by
      rw [mul_pow, ss, real_inner_comm]
    simp only [this]
    rw [integral_const_mul, h, dm]
    have : (Module.finrank ℝ E : ℝ) ≠ 0 := by unfold dm at n0; exact n0.ne'
    field_simp
  have g2 := SphereMoments.gauss_sq e
  have g4 := SphereMoments.gauss_fourth e
  rw [he] at g2 g4
  simp only [real_inner_comm] at g2 g4
  have pr : ∀ j k, Integrable (fun z : Phase E => ⟪e, z.1⟫ ^ j * (√(dm E) * ⟪e, (z.2 : E)⟫) ^ k)
      ((stdGaussian E).prod (unif E)) := fun j k => (ig j).mul_prod (iu k)
  have ev : ∀ j k, ∫ z : Phase E, ⟪e, z.1⟫ ^ j * (√(dm E) * ⟪e, (z.2 : E)⟫) ^ k ∂((stdGaussian E).prod (unif E)) =
      (∫ x : E, ⟪e, x⟫ ^ j ∂stdGaussian E) * ∫ u : Dir E, (√(dm E) * ⟪e, (u : E)⟫) ^ k ∂unif E := fun j k =>
    integral_prod_mul (fun x : E => ⟪e, x⟫ ^ j) fun u : Dir E => (√(dm E) * ⟪e, (u : E)⟫) ^ k
  have e1 : ∀ z : Phase E, (√(dm E) * ⟪e, (z.2 : E)⟫) ^ 2 * ⟪e, z.1⟫ ^ 4 =
      ⟪e, z.1⟫ ^ 4 * (√(dm E) * ⟪e, (z.2 : E)⟫) ^ 2 := fun z => mul_comm _ _
  have e2 : ∀ z : Phase E, (cos ϑ * ⟪e, z.1⟫ + sin ϑ * (√(dm E) * ⟪e, (z.2 : E)⟫)) ^ 2 * ⟪e, z.1⟫ ^ 2 =
      cos ϑ ^ 2 * (⟪e, z.1⟫ ^ 4 * (√(dm E) * ⟪e, (z.2 : E)⟫) ^ 0) +
        2 * (cos ϑ * sin ϑ) * (⟪e, z.1⟫ ^ 3 * (√(dm E) * ⟪e, (z.2 : E)⟫) ^ 1) +
        sin ϑ ^ 2 * (⟪e, z.1⟫ ^ 2 * (√(dm E) * ⟪e, (z.2 : E)⟫) ^ 2) := fun z => by ring
  rw [rho_L0]
  simp only [e1, e2]
  have i1 := (pr 4 0).const_mul (cos ϑ ^ 2)
  have i2 := (pr 3 1).const_mul (2 * (cos ϑ * sin ϑ))
  have i3 := (pr 2 2).const_mul (sin ϑ ^ 2)
  refine ⟨pr 4 2, ?_, (i1.add i2).add i3, ?_⟩
  · rw [ev, g4, u2]; norm_num
  · have s1 := integral_add (i1.add i2) i3
    have s2 := integral_add i1 i2
    simp only [Pi.add_apply] at s1 s2
    rw [s1, s2, integral_const_mul, integral_const_mul, integral_const_mul, ev, ev, ev, g4, g2, u1, u2]
    have := sin_sq_add_cos_sq ϑ
    simp only [pow_zero, integral_const, probReal_univ, one_smul]
    linear_combination this

end coord

/-! ### The correlation -/

/-- `Corr((e·x_0)², (e·x_t)²)` under `ρ₀` at the arc `t = √D ϑ`. -/
noncomputable def corrSq (e : E) (ϑ : ℝ) : ℝ :=
  cov[fun z => ⟪e, (flow (G E) (√(dm E) * ϑ) z).1⟫ ^ 2, fun z => ⟪e, z.1⟫ ^ 2; rho (L0 : E → ℝ)] /
    √(Var[fun z => ⟪e, (flow (G E) (√(dm E) * ϑ) z).1⟫ ^ 2; rho (L0 : E → ℝ)] *
      Var[fun z : Phase E => ⟪e, z.1⟫ ^ 2; rho L0])

set_option maxHeartbeats 1000000 in
/-- `prop:uturn-shift`: the squared coordinate has correlation `cos² ϑ + O(D^{-1/2})`. -/
theorem corr_rate (hD : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1) {Θ : ℝ} (hΘ : 0 ≤ Θ) {ϑ : ℝ}
    (hϑ : ϑ ∈ Icc 0 Θ) : |corrSq e ϑ - cos ϑ ^ 2| ≤ (3 * CC Θ + 8 * C6 + 12) / (4 * √(dm E)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have N2 := two_le_dm hD
  have n0 : 0 < dm E := by linarith
  have s0 : 0 < √(dm E) := sqrt_pos.mpr n0
  have ss : √(dm E) ^ 2 = dm E := sq_sqrt n0.le
  have mp := flow_G (E := E) hD (√(dm E) * ϑ)
  obtain ⟨is, ms⟩ := mean_st (E := E)
  obtain ⟨m1, -⟩ := LargeUturn.measurable_parts (E := E) (√(dm E) * ϑ)
  obtain ⟨a, ha⟩ : ∃ a : Phase E → ℝ, a = fun z => ⟪e, z.1⟫ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Phase E → ℝ, A = fun z => ⟪e, (flow (G E) (√(dm E) * ϑ) z).1⟫ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Phase E → ℝ, v = fun z => √(dm E) * ⟪e, (z.2 : E)⟫ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Phase E → E, d = fun z => (flow (G E) (√(dm E) * ϑ) z).1 -
      (cos ϑ • z.1 + sin ϑ • √(dm E) • (z.2 : E)) := ⟨_, rfl⟩
  have mz1 : Measurable fun z : Phase E => z.1 := measurable_fst
  have mz2 : Measurable fun z : Phase E => (z.2 : E) := measurable_snd.subtype_val
  have ma : Measurable a := by rw [ha]; exact measurable_const.inner mz1
  have mA : Measurable A := by rw [hA]; exact measurable_const.inner m1
  have mv : Measurable v := by rw [hv]; exact measurable_const.mul (measurable_const.inner mz2)
  have md : Measurable d := by
    rw [hd]; exact m1.sub ((mz1.const_smul _).add ((mz2.const_smul _).const_smul _))
  have Aa : ∀ z, A z = a (flow (G E) (√(dm E) * ϑ) z) := fun z => by rw [hA, ha]
  -- moments of `a` and `A`
  have ia : ∀ k, Integrable (fun z => a z ^ k) (rho (L0 : E → ℝ)) := fun k => by rw [ha]; exact int_coord he k
  have iA : ∀ k, Integrable (fun z => A z ^ k) (rho (L0 : E → ℝ)) := fun k => by
    simp only [Aa]; exact mp.integrable_comp_of_integrable (ia k)
  have eA : ∀ k : ℕ, ∫ z, A z ^ k ∂rho (L0 : E → ℝ) = ∫ z, a z ^ k ∂rho (L0 : E → ℝ) := fun k => by
    simp only [Aa]; exact int_pres mp (ma.pow_const k)
  have a2 : ∫ z, a z ^ 2 ∂rho (L0 : E → ℝ) = 1 := by rw [ha]; exact mean_two he
  have a4 : ∫ z, a z ^ 4 ∂rho (L0 : E → ℝ) = 3 := by rw [ha]; exact mean_four he
  have a6 : ∫ z, a z ^ 6 ∂rho (L0 : E → ℝ) = C6 := by rw [ha]; exact mean_coord he 6
  obtain ⟨iv, ev, ir, er⟩ := mean_rot (E := E) he ϑ
  -- the distance to the rotation
  have id : Integrable (fun z => ‖d z‖ ^ 2) (rho (L0 : E → ℝ)) ∧
      ∫ z, ‖d z‖ ^ 2 ∂rho (L0 : E → ℝ) ≤ 3 * CC Θ := by
    have b : ∀ z, ‖d z‖ ^ 2 ≤ CC Θ * (1 + st z) := fun z => by
      have := (scaled hD z).near N2 hΘ hϑ
      rw [st_eq, dev, (start_eq z).1, (start_eq z).2] at this
      rw [hd]
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans this
    have ib : Integrable (fun z : Phase E => CC Θ * (1 + st z)) (rho L0) :=
      ((integrable_const 1).add is).const_mul _
    have i := ib.mono' (md.norm.pow_const 2).aestronglyMeasurable (.of_forall fun z => by
      rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact b z)
    refine ⟨i, (integral_mono i ib b).trans_eq ?_⟩
    have s1 := integral_add (integrable_const (μ := rho (L0 : E → ℝ)) (1 : ℝ)) is
    rw [integral_const_mul, s1, integral_const, probReal_univ, ms]
    simp; ring
  have eq : ∀ (g : E ≃ₗᵢ[ℝ] E) z, d (rotS g z) = g (d z) := fun g z => by
    simp only [hd, flow_rot]
    simp [rotS, rotD]
  have cs := coord_sq md eq id.1 he
  have ie : Integrable (fun z => ⟪e, d z⟫ ^ 2) (rho (L0 : E → ℝ)) :=
    id.1.mono' ((measurable_const.inner md).pow_const 2).aestronglyMeasurable (.of_forall fun z => by
      rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have := abs_real_inner_le_norm e (d z)
      rw [he, one_mul] at this
      exact pow_le_pow_left₀ (abs_nonneg _) this 2)
  have split : ∀ z, A z = (cos ϑ * a z + sin ϑ * v z) + ⟪e, d z⟫ := fun z => by
    simp only [hA, ha, hv, hd, inner_sub_right, inner_add_right, real_inner_smul_right]; ring
  -- the product moment
  have iw : Integrable (fun z => 2 * A z ^ 6 + 6 * a z ^ 6 + 4 * (v z ^ 2 * a z ^ 4)) (rho (L0 : E → ℝ)) :=
    (((iA 6).const_mul 2).add ((ia 6).const_mul 6)).add (by rw [hv, ha]; exact iv.const_mul 4)
  have ew : ∫ z, (2 * A z ^ 6 + 6 * a z ^ 6 + 4 * (v z ^ 2 * a z ^ 4)) ∂rho (L0 : E → ℝ) = 8 * C6 + 12 := by
    have s1 := integral_add (((iA 6).const_mul 2).add ((ia 6).const_mul 6))
      (g := fun z => 4 * (v z ^ 2 * a z ^ 4)) (by rw [hv, ha]; exact iv.const_mul 4)
    have s2 := integral_add ((iA 6).const_mul 2) ((ia 6).const_mul 6)
    simp only [Pi.add_apply] at s1 s2
    rw [s1, s2, integral_const_mul, integral_const_mul, integral_const_mul, eA, a6]
    have : ∫ z, v z ^ 2 * a z ^ 4 ∂rho (L0 : E → ℝ) = 3 := by rw [hv, ha]; exact ev
    rw [this]; ring
  have pw : ∀ z, |A z ^ 2 * a z ^ 2 - (cos ϑ * a z + sin ϑ * v z) ^ 2 * a z ^ 2| ≤
      1 / 2 * (√(dm E) * ⟪e, d z⟫ ^ 2 + 1 / √(dm E) * (2 * A z ^ 6 + 6 * a z ^ 6 + 4 * (v z ^ 2 * a z ^ 4))) :=
    fun z => by
      obtain ⟨r, hr⟩ : ∃ r, r = cos ϑ * a z + sin ϑ * v z := ⟨_, rfl⟩
      obtain ⟨δ, hδ⟩ : ∃ δ, δ = ⟪e, d z⟫ := ⟨_, rfl⟩
      have sp := split z
      rw [← hr, ← hδ] at sp
      rw [← hr, ← hδ]
      have e1 : A z ^ 2 * a z ^ 2 - r ^ 2 * a z ^ 2 = δ * ((A z + r) * a z ^ 2) := by rw [sp]; ring
      have r2 : r ^ 2 ≤ 2 * (a z ^ 2 + v z ^ 2) := by
        have := sin_sq_add_cos_sq ϑ
        have c1 : cos ϑ ^ 2 ≤ 1 := cos_sq_le_one ϑ
        have c2 : sin ϑ ^ 2 ≤ 1 := sin_sq_le_one ϑ
        have h1 : (cos ϑ * a z) ^ 2 ≤ a z ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) c1
        have h2 : (sin ϑ * v z) ^ 2 ≤ v z ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) c2
        rw [hr]; nlinarith [sq_nonneg (cos ϑ * a z - sin ϑ * v z)]
      have w1 : A z ^ 2 * a z ^ 4 ≤ A z ^ 6 + a z ^ 6 := by
        have p1 := sq_nonneg (A z); have p2 := sq_nonneg (a z)
        have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x * y ^ 2 ≤ x ^ 3 + y ^ 3 := fun x y hx hy => by
          rcases le_total x y with h | h
          · have : x * y ^ 2 ≤ y * y ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
            have : 0 ≤ x ^ 3 := by positivity
            nlinarith
          · have : x * y ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h 2) hx
            have : 0 ≤ y ^ 3 := by positivity
            nlinarith
        have := key _ _ p1 p2
        nlinarith
      have w2 : ((A z + r) * a z ^ 2) ^ 2 ≤ 2 * A z ^ 6 + 6 * a z ^ 6 + 4 * (v z ^ 2 * a z ^ 4) := by
        have p4 : 0 ≤ a z ^ 4 := by positivity
        have h1 : (A z + r) ^ 2 ≤ 2 * A z ^ 2 + 4 * (a z ^ 2 + v z ^ 2) := by
          nlinarith [sq_nonneg (A z - r)]
        have h2 := mul_le_mul_of_nonneg_right h1 p4
        nlinarith
      rw [e1, abs_mul]
      obtain ⟨w, hw⟩ : ∃ w, w = |(A z + r) * a z ^ 2| := ⟨_, rfl⟩
      have w3 : w ^ 2 ≤ 2 * A z ^ 6 + 6 * a z ^ 6 + 4 * (v z ^ 2 * a z ^ 4) := by rw [hw, sq_abs]; exact w2
      rw [← hw]
      have h3 : |δ| * w ≤ 1 / 2 * (√(dm E) * |δ| ^ 2 + 1 / √(dm E) * w ^ 2) := by
        have : 0 ≤ 1 / √(dm E) * (√(dm E) * |δ| - w) ^ 2 := by positivity
        have e : 1 / √(dm E) * (√(dm E) * |δ| - w) ^ 2 = √(dm E) * |δ| ^ 2 - 2 * (|δ| * w) + 1 / √(dm E) * w ^ 2 := by
          field_simp; ring
        rw [e] at this; linarith
      rw [sq_abs] at h3
      refine h3.trans ?_
      gcongr
  have ib : Integrable (fun z => 1 / 2 * (√(dm E) * ⟪e, d z⟫ ^ 2 +
      1 / √(dm E) * (2 * A z ^ 6 + 6 * a z ^ 6 + 4 * (v z ^ 2 * a z ^ 4)))) (rho (L0 : E → ℝ)) :=
    ((ie.const_mul _).add (iw.const_mul _)).const_mul _
  have ir' : Integrable (fun z => (cos ϑ * a z + sin ϑ * v z) ^ 2 * a z ^ 2) (rho (L0 : E → ℝ)) := by
    rw [hv, ha]; exact ir
  have er' : ∫ z, (cos ϑ * a z + sin ϑ * v z) ^ 2 * a z ^ 2 ∂rho (L0 : E → ℝ) = 1 + 2 * cos ϑ ^ 2 := by
    rw [hv, ha]; exact er
  have mΔ : Measurable fun z => A z ^ 2 * a z ^ 2 - (cos ϑ * a z + sin ϑ * v z) ^ 2 * a z ^ 2 := by fun_prop
  have iΔ := ib.mono' mΔ.aestronglyMeasurable (.of_forall pw)
  have iAa : Integrable (fun z => A z ^ 2 * a z ^ 2) (rho (L0 : E → ℝ)) := by
    refine (iΔ.add ir').congr (.of_forall fun z => ?_)
    simp
  have main : |∫ z, A z ^ 2 * a z ^ 2 ∂rho (L0 : E → ℝ) - (1 + 2 * cos ϑ ^ 2)| ≤
      1 / 2 * (√(dm E) * (∫ z, ⟪e, d z⟫ ^ 2 ∂rho (L0 : E → ℝ)) + 1 / √(dm E) * (8 * C6 + 12)) := by
    rw [← er', ← integral_sub iAa ir', ← norm_eq_abs]
    refine (norm_integral_le_of_norm_le ib (.of_forall pw)).trans_eq ?_
    have s1 := integral_add (ie.const_mul (√(dm E))) (iw.const_mul (1 / √(dm E)))
    rw [integral_const_mul, s1, integral_const_mul, integral_const_mul, ew]
  have fin : 1 / 2 * (√(dm E) * (∫ z, ⟪e, d z⟫ ^ 2 ∂rho (L0 : E → ℝ)) + 1 / √(dm E) * (8 * C6 + 12)) ≤
      2 * ((3 * CC Θ + 8 * C6 + 12) / (4 * √(dm E))) := by
    have h : √(dm E) * (∫ z, ⟪e, d z⟫ ^ 2 ∂rho (L0 : E → ℝ)) ≤ 1 / √(dm E) * (3 * CC Θ) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ s0]
      calc √(dm E) * (∫ z, ⟪e, d z⟫ ^ 2 ∂rho (L0 : E → ℝ)) * √(dm E) =
          √(dm E) ^ 2 * ∫ z, ⟪e, d z⟫ ^ 2 ∂rho (L0 : E → ℝ) := by ring
        _ = ∫ z, ‖d z‖ ^ 2 ∂rho (L0 : E → ℝ) := by rw [ss, cs]
        _ ≤ _ := id.2
    have : 2 * ((3 * CC Θ + 8 * C6 + 12) / (4 * √(dm E))) =
        1 / 2 * (1 / √(dm E) * (3 * CC Θ) + 1 / √(dm E) * (8 * C6 + 12)) := by field_simp; ring
    rw [this]; linarith
  -- the correlation
  have L4 : ∀ f : Phase E → ℝ, Measurable f → Integrable (fun z => f z ^ 4) (rho (L0 : E → ℝ)) →
      MemLp (fun z => f z ^ 2) 2 (rho (L0 : E → ℝ)) := fun f hf hi => by
    refine (memLp_two_iff_integrable_sq (hf.pow_const 2).aestronglyMeasurable).mpr (hi.congr (.of_forall fun z => ?_))
    beta_reduce; ring
  have Va : ∀ f : Phase E → ℝ, Measurable f → Integrable (fun z => f z ^ 4) (rho (L0 : E → ℝ)) →
      ∫ z, f z ^ 2 ∂rho (L0 : E → ℝ) = 1 → ∫ z, f z ^ 4 ∂rho (L0 : E → ℝ) = 3 →
      Var[fun z => f z ^ 2; rho (L0 : E → ℝ)] = 2 := fun f hf hi h2 h4 => by
    rw [variance_eq_sub (L4 f hf hi), h2]
    have : ∫ z, ((fun z => f z ^ 2) ^ 2) z ∂rho (L0 : E → ℝ) = 3 := by
      rw [← h4]; refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [Pi.pow_apply]; ring
    rw [this]; norm_num
  have V1 := Va A mA (iA 4) ((eA 2).trans a2) ((eA 4).trans a4)
  have V2 := Va a ma (ia 4) a2 a4
  have cv : cov[fun z => A z ^ 2, fun z => a z ^ 2; rho (L0 : E → ℝ)] =
      ∫ z, A z ^ 2 * a z ^ 2 ∂rho (L0 : E → ℝ) - 1 := by
    rw [covariance_eq_sub (L4 A mA (iA 4)) (L4 a ma (ia 4)), eA, a2, mul_one]; rfl
  have ec : corrSq e ϑ = (∫ z, A z ^ 2 * a z ^ 2 ∂rho (L0 : E → ℝ) - 1) / 2 := by
    have : corrSq e ϑ = cov[fun z => A z ^ 2, fun z => a z ^ 2; rho (L0 : E → ℝ)] /
        √(Var[fun z => A z ^ 2; rho (L0 : E → ℝ)] * Var[fun z => a z ^ 2; rho (L0 : E → ℝ)]) := by
      rw [corrSq, hA, ha]
    rw [this, cv, V1, V2, sqrt_mul_self (by norm_num)]
  have := main.trans fin
  rw [ec, abs_le] at *
  constructor <;> linarith [this.1, this.2]

end RTS.LargeSquare
