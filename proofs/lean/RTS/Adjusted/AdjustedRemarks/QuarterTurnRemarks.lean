import RTS.Concentration.UTurn.SquaredCoordinateFlow

/-!
# One coordinate along the flow on the Gaussian (paper: running text of section 4)

The statement is about the exact ray-tracing flow on `N(0, I_D)` from `ρ₀`, at the arc `√D ϑ`.

* `coord_corr`: the correlation of `x_{1,t}` and `x_{1,0}` is `cos ϑ + O(D^{-1/2})`.
-/

open MeasureTheory Measure Real Set ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.TextAdjGauss

open Sampler FlowMap FlowVarW GaussianStart LargeFlow LargeUturn LargeSquare MartsLimit Existence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### One coordinate -/

/-- **One coordinate**: `E[x_{1,t} x_{1,0}] = cos ϑ + O(D^{-1/2})` along any unit vector. Both coordinates have mean zero
and variance one, so this is their correlation. -/
theorem coord_corr (hD : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1) {ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    |∫ z, ⟪e, (flow (G E) (√(dm E) * ϑ) z).1⟫ * ⟪e, z.1⟫ ∂rho (L0 : E → ℝ) - cos ϑ| ≤ √(3 * CC ϑ / dm E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have N2 := two_le_dm hD
  have n0 : 0 < dm E := by linarith
  have C0 := CC_pos hϑ
  have hm : ϑ ∈ Icc 0 ϑ := right_mem_Icc.mpr hϑ
  obtain ⟨is, ms⟩ := mean_st (E := E)
  obtain ⟨m1, -⟩ := measurable_parts (E := E) (√(dm E) * ϑ)
  obtain ⟨d, hd⟩ : ∃ d : Phase E → E, d = fun z => (flow (G E) (√(dm E) * ϑ) z).1 -
      (cos ϑ • z.1 + sin ϑ • √(dm E) • (z.2 : E)) := ⟨_, rfl⟩
  have mz1 : Measurable fun z : Phase E => z.1 := measurable_fst
  have mz2 : Measurable fun z : Phase E => (z.2 : E) := measurable_snd.subtype_val
  have md : Measurable d := by rw [hd]; exact m1.sub ((mz1.const_smul _).add ((mz2.const_smul _).const_smul _))
  have id : Integrable (fun z => ‖d z‖ ^ 2) (rho (L0 : E → ℝ)) ∧ ∫ z, ‖d z‖ ^ 2 ∂rho (L0 : E → ℝ) ≤ 3 * CC ϑ := by
    have b : ∀ z, ‖d z‖ ^ 2 ≤ CC ϑ * (1 + st z) := fun z => by
      have := (scaled hD z).near N2 hϑ hm
      rw [st_eq, dev, (start_eq z).1, (start_eq z).2] at this
      rw [hd]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans this
    have ib : Integrable (fun z : Phase E => CC ϑ * (1 + st z)) (rho L0) := ((integrable_const 1).add is).const_mul _
    have i := ib.mono' (md.norm.pow_const 2).aestronglyMeasurable (.of_forall fun z => by
      rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact b z)
    refine ⟨i, (integral_mono i ib b).trans_eq ?_⟩
    have s1 := integral_add (integrable_const (μ := rho (L0 : E → ℝ)) (1 : ℝ)) is
    rw [integral_const_mul, s1, integral_const, probReal_univ, ms]
    simp; ring
  have eq : ∀ (g : E ≃ₗᵢ[ℝ] E) z, d (rotS g z) = g (d z) := fun g z => by
    simp only [hd, flow_rot]; simp [rotS, rotD]
  have cs := coord_sq md eq id.1 he
  have ie : Integrable (fun z => ⟪e, d z⟫ ^ 2) (rho (L0 : E → ℝ)) :=
    id.1.mono' ((measurable_const.inner md).pow_const 2).aestronglyMeasurable (.of_forall fun z => by
      rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have := abs_real_inner_le_norm e (d z)
      rw [he, one_mul] at this
      exact pow_le_pow_left₀ (abs_nonneg _) this 2)
  have ia := int_coord (E := E) he 2
  have a2 := mean_two (E := E) he
  -- the cross term of position and direction
  have i1 : Integrable (fun x : E => ⟪e, x⟫) (stdGaussian E) :=
    (ChiMoments.integrable_norm (E := E) 1).mono' (by fun_prop) (.of_forall fun x => by
      have := abs_real_inner_le_norm e x
      rwa [he, one_mul, ← norm_eq_abs, ← pow_one ‖x‖] at this)
  have i2 : Integrable (fun u : Dir E => ⟪e, (u : E)⟫) (unif E) := SphereMoments.integrable_dir (by fun_prop)
  have ic : Integrable (fun z : Phase E => ⟪e, (z.2 : E)⟫ * ⟪e, z.1⟫) (rho L0) := by
    rw [rho_L0]; exact (i1.mul_prod i2).congr (.of_forall fun z => by simp [mul_comm])
  have ec : ∫ z : Phase E, ⟪e, (z.2 : E)⟫ * ⟪e, z.1⟫ ∂rho (L0 : E → ℝ) = 0 := by
    have h1 : ∫ x : E, ⟪e, x⟫ ∂stdGaussian E = 0 := by
      have := mean_coord (E := E) he 1
      rw [rho_L0, integral_fun_fst (f := fun x : E => ⟪e, x⟫ ^ 1), probReal_univ, one_smul] at this
      simpa using this
    rw [rho_L0]
    have := integral_prod_mul (μ := stdGaussian E) (ν := unif E) (fun x : E => ⟪e, x⟫) fun u : Dir E => ⟪e, (u : E)⟫
    rw [h1, zero_mul] at this
    rw [← this]; exact integral_congr_ae (.of_forall fun z => mul_comm _ _)
  obtain ⟨r, hr⟩ : ∃ r, r = √(3 * CC ϑ / dm E) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have r2 : r ^ 2 = 3 * CC ϑ / dm E := by rw [hr]; exact sq_sqrt (by positivity)
  have ed : ∫ z, ⟪e, d z⟫ ^ 2 ∂rho (L0 : E → ℝ) ≤ r ^ 2 := by
    rw [r2, le_div_iff₀ n0, mul_comm, cs]; exact id.2
  have iR : Integrable (fun z : Phase E => (1 / r * ⟪e, d z⟫ ^ 2 + r * ⟪e, z.1⟫ ^ 2) / 2) (rho L0) :=
    ((ie.const_mul _).add (ia.const_mul _)).div_const 2
  have pw : ∀ z : Phase E, ‖⟪e, d z⟫ * ⟪e, z.1⟫‖ ≤ (1 / r * ⟪e, d z⟫ ^ 2 + r * ⟪e, z.1⟫ ^ 2) / 2 := fun z => by
    rw [norm_eq_abs, abs_mul, le_div_iff₀ two_pos, ← sq_abs ⟪e, d z⟫, ← sq_abs ⟪e, z.1⟫]
    have h : 1 / r * |⟪e, d z⟫| ^ 2 + r * |⟪e, z.1⟫| ^ 2 - |⟪e, d z⟫| * |⟪e, z.1⟫| * 2 =
        r * (|⟪e, d z⟫| / r - |⟪e, z.1⟫|) ^ 2 := by field_simp; ring
    nlinarith [mul_nonneg r0.le (sq_nonneg (|⟪e, d z⟫| / r - |⟪e, z.1⟫|))]
  have iδ : Integrable (fun z : Phase E => ⟪e, d z⟫ * ⟪e, z.1⟫) (rho L0) :=
    iR.mono' ((measurable_const.inner md).mul (measurable_const.inner mz1)).aestronglyMeasurable (.of_forall pw)
  have split : ∀ z : Phase E, ⟪e, (flow (G E) (√(dm E) * ϑ) z).1⟫ * ⟪e, z.1⟫ =
      cos ϑ * ⟪e, z.1⟫ ^ 2 + (sin ϑ * √(dm E)) * (⟪e, (z.2 : E)⟫ * ⟪e, z.1⟫) + ⟪e, d z⟫ * ⟪e, z.1⟫ := fun z => by
    simp only [hd, inner_sub_right, inner_add_right, real_inner_smul_right]; ring
  have s1 := integral_add ((ia.const_mul (cos ϑ)).add (ic.const_mul (sin ϑ * √(dm E)))) iδ
  have s2 := integral_add (ia.const_mul (cos ϑ)) (ic.const_mul (sin ϑ * √(dm E)))
  simp only [Pi.add_apply] at s1 s2
  simp only [split]
  rw [s1, s2, integral_const_mul, integral_const_mul, a2, ec, mul_one, mul_zero, add_zero, add_sub_cancel_left, ← hr,
      ← norm_eq_abs]
  refine (norm_integral_le_of_norm_le iR (.of_forall pw)).trans ?_
  have s3 := integral_add (ie.const_mul (1 / r)) (ia.const_mul r)
  rw [integral_div, s3, integral_const_mul, integral_const_mul, a2]
  have : 1 / r * ∫ z, ⟪e, d z⟫ ^ 2 ∂rho (L0 : E → ℝ) ≤ r := by
    rw [one_div, inv_mul_le_iff₀ r0]; exact ed.trans_eq (sq r)
  linarith

end RTS.TextAdjGauss
