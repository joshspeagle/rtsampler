import RTS.Directional.PoissonEquation.KineticDecaySum

/-!
# One step against the generator (paper: `lem:poisson`)

`gen s γ ψ z = Dψ(z)(v, s(x) - γ v) + γ Δ_v ψ(z)`. One step of size `1/n` changes `ψ` on average by
`gen ψ / n` up to an error of relative size `1/√n`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.ChainGenerator

open ShiftedNoise KineticChain ChainBounds ChainSmooth Schedules ChainDecay DerivNorm ChainDeriv
  ChainPoisson

section taylor
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_fderiv1 (ψ : F → ℝ) (x : F) : ‖fderiv ℝ ψ x‖ = ‖iteratedFDeriv ℝ 1 ψ x‖ := by
  rw [← norm_iteratedFDeriv_fderiv]; simp

theorem norm_fderiv2 (ψ : F → ℝ) (x : F) : ‖fderiv ℝ (fderiv ℝ ψ) x‖ = ‖iteratedFDeriv ℝ 2 ψ x‖ := by
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv]; simp

theorem second_le (ψ : F → ℝ) (z x y : F) :
    |fderiv ℝ (fderiv ℝ ψ) z x y| ≤ ‖iteratedFDeriv ℝ 2 ψ z‖ * ‖x‖ * ‖y‖ := by
  rw [← norm_fderiv2]; exact ContinuousLinearMap.le_opNorm₂ _ _ _

theorem bil_expand (Q : F →L[ℝ] F →L[ℝ] ℝ) (σ h : ℝ) (x y : F) :
    Q (σ • (x + h • y)) (σ • (x + h • y)) =
      σ * σ * (Q x x + (h * Q x y + h * Q y x + h ^ 2 * Q y y)) := by
  rw [Q.map_smul₂, Q.map_add₂, Q.map_smul₂]
  simp only [map_smul, map_add, smul_eq_mul]
  ring

/-- Second-order Taylor formula along a segment. -/
theorem taylor3 {ψ : F → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z Δ : F) {M : ℝ}
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 ψ (z + t • Δ)‖ ≤ M) :
    |ψ (z + Δ) - ψ z - fderiv ℝ ψ z Δ - 1 / 2 * fderiv ℝ (fderiv ℝ ψ) z Δ Δ| ≤ M * ‖Δ‖ ^ 3 := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have c1 : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.fderiv_right (by simp)
  have c2 : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 ψ) := hψ.iteratedFDeriv_right (by simp)
  have dl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z + t • Δ) Δ t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const Δ).const_add z
  have d0 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ψ (z + t • Δ)) (fderiv ℝ ψ (z + t • Δ) Δ) t := fun t =>
    ((hψ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (dl t)
  have d1' : ∀ t : ℝ, HasDerivAt (fun t : ℝ => fderiv ℝ ψ (z + t • Δ))
      (fderiv ℝ (fderiv ℝ ψ) (z + t • Δ) Δ) t := fun t =>
    ((c1.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (dl t)
  have d1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => fderiv ℝ ψ (z + t • Δ) Δ)
      (fderiv ℝ (fderiv ℝ ψ) (z + t • Δ) Δ Δ) t := fun t => by
    simpa using (d1' t).clm_apply (hasDerivAt_const t Δ)
  have d2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ 2 ψ (z + t • Δ))
      (fderiv ℝ (iteratedFDeriv ℝ 2 ψ) (z + t • Δ) Δ) t := fun t =>
    ((c2.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (dl t)
  have b2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ ψ) (z + t • Δ) Δ Δ - fderiv ℝ (fderiv ℝ ψ) z Δ Δ‖ ≤ M * ‖Δ‖ ^ 3 := by
    intro t ht
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (d2 x).hasDerivWithinAt) (C := M * ‖Δ‖) (fun x hx => by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [norm_fderiv_iteratedFDeriv]; gcongr; exact hM x hx) (Set.left_mem_Icc.mpr zero_le_one) ht
    simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at this
    have h1 := this.trans (mul_le_of_le_one_right (by positivity) ht.2)
    have e : fderiv ℝ (fderiv ℝ ψ) (z + t • Δ) Δ Δ - fderiv ℝ (fderiv ℝ ψ) z Δ Δ =
        (iteratedFDeriv ℝ 2 ψ (z + t • Δ) - iteratedFDeriv ℝ 2 ψ z) fun _ => Δ := by
      change _ = iteratedFDeriv ℝ 2 ψ (z + t • Δ) (fun _ => Δ) - iteratedFDeriv ℝ 2 ψ z fun _ => Δ
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    rw [e]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [prod_const, card_univ, Fintype.card_fin]
    calc _ ≤ M * ‖Δ‖ * ‖Δ‖ ^ 2 := by gcongr
      _ = _ := by ring
  have b1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ ψ (z + t • Δ) Δ - fderiv ℝ ψ z Δ -
      t * fderiv ℝ (fderiv ℝ ψ) z Δ Δ‖ ≤ M * ‖Δ‖ ^ 3 := by
    intro t ht
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => fderiv ℝ ψ (z + t • Δ) Δ - fderiv ℝ ψ z Δ - t * fderiv ℝ (fderiv ℝ ψ) z Δ Δ)
      (fun x _ => (((d1 x).sub_const _).sub ((hasDerivAt_id x).mul_const _)).hasDerivWithinAt)
      (C := M * ‖Δ‖ ^ 3) (fun x hx => by
        rw [one_mul]; exact b2 x hx) (Set.left_mem_Icc.mpr zero_le_one) ht
    simp only [zero_smul, add_zero, sub_self, zero_mul, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg ht.1] at this
    exact this.trans (mul_le_of_le_one_right (by positivity) ht.2)
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => ψ (z + t • Δ) - t * fderiv ℝ ψ z Δ - t ^ 2 / 2 * fderiv ℝ (fderiv ℝ ψ) z Δ Δ)
    (f' := fun t => fderiv ℝ ψ (z + t • Δ) Δ - fderiv ℝ ψ z Δ - t * fderiv ℝ (fderiv ℝ ψ) z Δ Δ)
    (fun x _ => by
      have q : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_id x).pow 2).div_const 2
      have := ((d0 x).sub ((hasDerivAt_id x).mul_const (fderiv ℝ ψ z Δ))).sub
        (q.mul_const (fderiv ℝ (fderiv ℝ ψ) z Δ Δ))
      rw [one_mul] at this
      exact this.hasDerivWithinAt) (C := M * ‖Δ‖ ^ 3) b1 (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one)
  simp only [one_smul, zero_smul, add_zero, sub_zero, norm_one, mul_one, one_mul, one_pow, zero_mul,
    Real.norm_eq_abs] at this
  refine le_trans (le_of_eq ?_) this
  congr 1; ring

end taylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The sum of the second derivatives in the velocity. -/
noncomputable def lapV (ψ : E × E → ℝ) (z : E × E) : ℝ :=
  ∑ i, fderiv ℝ (fderiv ℝ ψ) z (0, stdOrthonormalBasis ℝ E i) (0, stdOrthonormalBasis ℝ E i)

/-- The generator of the kinetic diffusion. -/
noncomputable def gen (s : E → E) (γ : ℝ) (ψ : E × E → ℝ) (z : E × E) : ℝ :=
  fderiv ℝ ψ z (z.2, s z.1 - γ • z.2) + γ * lapV ψ z

variable [MeasurableSpace E] [BorelSpace E]

theorem gauss_second (B : E →L[ℝ] E →L[ℝ] ℝ) : Integrable (fun ζ : E => B ζ ζ) (stdGaussian E) ∧
    ∫ ζ, B ζ ζ ∂stdGaussian E = ∑ i, B (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) := by
  let b := stdOrthonormalBasis ℝ E
  have h2 : MemLp id 2 (stdGaussian E) := IsGaussian.memLp_two_id
  have m : ∀ i, MemLp (fun ζ : E => ⟪b i, ζ⟫) 2 (stdGaussian E) := fun i =>
    (innerSL ℝ (b i)).comp_memLp' h2
  have ij : ∀ i j, Integrable (fun ζ : E => ⟪b i, ζ⟫ * ⟪b j, ζ⟫) (stdGaussian E) := fun i j =>
    (m i).integrable_mul (m j)
  have v : ∀ i j, ∫ ζ : E, ⟪b i, ζ⟫ * ⟪b j, ζ⟫ ∂stdGaussian E = if i = j then 1 else 0 := fun i j => by
    have := covarianceBilin_apply h2 (b i) (b j)
    rw [covarianceBilin_stdGaussian] at this
    simp only [id, integral_id_stdGaussian, sub_zero] at this
    rw [← this]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  have e : (fun ζ : E => B ζ ζ) = fun ζ => ∑ i, ∑ j, (⟪b i, ζ⟫ * ⟪b j, ζ⟫) * B (b i) (b j) := by
    funext ζ
    have hz := b.sum_repr' ζ
    conv_lhs => rw [← hz]
    simp only [_root_.map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, mul_sum,
      sum_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (ij i j).mul_const _, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (ij i j).mul_const _]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (ij i j).mul_const _]
  simp only [integral_mul_const, v]
  simp [b]

variable {s : E → E} {S : ℕ → ℝ} {γ : ℝ} {V : E × E → ℝ} {κ K θ₀ Cv : ℝ} {n₀ : ℕ} {Γ : Set E}

theorem Ex_one (hs : Continuous s) {n : ℕ} {ψ : E × E → ℝ} (hψ : Measurable ψ) (z : E × E) :
    Ex s γ n ψ 1 z = ∫ ζ, ψ (stp s γ (1 / n) z ζ) ∂stdGaussian E := by
  have ms : Measurable fun ζ => ψ (stp s γ (1 / n) z ζ) :=
    hψ.comp ((continuous_stp hs).measurable.comp (measurable_const.prodMk measurable_id))
  have mp := measurePreserving_eval_infinitePi (fun _ : ℕ => stdGaussian E) 0
  have := integral_map (μ := PN E) mp.measurable.aemeasurable
    (f := fun ζ => ψ (stp s γ (1 / n) z ζ)) ms.aestronglyMeasurable
  rw [show (PN E).map (Function.eval 0) = stdGaussian E from mp.map_eq] at this
  exact this.symm

theorem cube_le {η x r : ℝ} (hη : 0 < η) (h0 : 0 ≤ x) (h1 : 0 ≤ r) :
    (x + r) ^ 3 ≤ 6 * exp (1 / (2 * η)) * exp (η * (x ^ 2 + r ^ 2)) := by
  have a1 := Real.pow_div_factorial_le_exp (x + r) (by positivity) 3
  rw [div_le_iff₀ (by positivity)] at a1
  have a2 : x + r ≤ 1 / (2 * η) + η * (x ^ 2 + r ^ 2) := by
    have : 1 / (2 * η) + η * (x ^ 2 + r ^ 2) - (x + r) =
        (η * (x - r) ^ 2 + 1 / η * (η * (x + r) - 1) ^ 2) / 2 := by field_simp; ring
    have : 0 ≤ (η * (x - r) ^ 2 + 1 / η * (η * (x + r) - 1) ^ 2) / 2 := by positivity
    linarith
  have a3 := exp_le_exp.mpr a2
  rw [exp_add (1 / (2 * η))] at a3
  have : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [this] at a1
  calc (x + r) ^ 3 ≤ exp (x + r) * 6 := a1
    _ ≤ exp (1 / (2 * η)) * exp (η * (x ^ 2 + r ^ 2)) * 6 := by gcongr
    _ = _ := by ring

/-- The mean of a quadratic function of the noise. -/
theorem quad_mean {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (D : F →L[ℝ] ℝ)
    (Q : F →L[ℝ] F →L[ℝ] ℝ) (p : F) (J : E →L[ℝ] F) :
    Integrable (fun ζ => D (p + J ζ) + 1 / 2 * Q (p + J ζ) (p + J ζ)) (stdGaussian E) ∧
    ∫ ζ, (D (p + J ζ) + 1 / 2 * Q (p + J ζ) (p + J ζ)) ∂stdGaussian E =
      D p + 1 / 2 * Q p p + 1 / 2 * ∑ i, Q (J (stdOrthonormalBasis ℝ E i)) (J (stdOrthonormalBasis ℝ E i)) := by
  let l : E →L[ℝ] ℝ := D.comp J + (1 / 2 : ℝ) • ((Q p).comp J + (Q.flip p).comp J)
  let B : E →L[ℝ] E →L[ℝ] ℝ := (Q.comp J).flip.comp J |>.flip
  obtain ⟨g1, g2⟩ := gauss_second B
  have h2 : MemLp id 2 (stdGaussian E) := IsGaussian.memLp_two_id
  have il : Integrable (fun ζ => l ζ) (stdGaussian E) := (l.comp_memLp' h2).integrable one_le_two
  have e : (fun ζ => D (p + J ζ) + 1 / 2 * Q (p + J ζ) (p + J ζ)) =
      fun ζ => (D p + 1 / 2 * Q p p) + l ζ + 1 / 2 * B ζ ζ := by
    funext ζ
    have a1 : l ζ = D (J ζ) + 1 / 2 * (Q p (J ζ) + Q (J ζ) p) := rfl
    have a2 : B ζ ζ = Q (J ζ) (J ζ) := rfl
    have a3 : Q (p + J ζ) (p + J ζ) = Q p p + Q p (J ζ) + (Q (J ζ) p + Q (J ζ) (J ζ)) := by
      have h1 : Q (p + J ζ) (p + J ζ) = Q p (p + J ζ) + Q (J ζ) (p + J ζ) :=
        Q.map_add₂ p (J ζ) (p + J ζ)
      rw [h1, map_add, map_add]
    rw [a1, a2, a3, map_add]; ring
  have i1 : Integrable (fun ζ => (D p + 1 / 2 * Q p p) + l ζ) (stdGaussian E) :=
    (integrable_const _).add il
  rw [e]
  refine ⟨i1.add (g1.const_mul _), ?_⟩
  have l0 : ∫ ζ, l ζ ∂stdGaussian E = 0 := integral_strongDual_stdGaussian l
  rw [integral_add i1 (g1.const_mul _), integral_add (integrable_const _) il, l0, integral_const_mul, g2]
  simp only [integral_const, probReal_univ, one_smul, add_zero]
  rfl

theorem exp_sq_int : Integrable (fun ζ : E => exp (1 / 4 * ‖ζ‖ ^ 2)) (stdGaussian E) := by
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun o => (exp_pos _).le)).mpr ?_⟩
  have := NoiseMoments.lintegral_exp_sq (E := E) (t := 1 / 4) (by norm_num)
  rw [this]; exact ENNReal.ofReal_lt_top

end RTS.ChainGenerator
