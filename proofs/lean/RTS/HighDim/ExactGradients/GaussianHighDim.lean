import RTS.Basics.LinearChains.ConvergenceInProbability
import RTS.Dynamics.PolarGaussian.GaussianNormMoments
import RTS.Dynamics.PolarGaussian.GaussianPolarStart

/-!
# Standard normal vectors in growing dimension (paper: `thm:limit-chain`(ii), (iii))

`|g|²/D → 1` in probability (`gauss_norm`), the component of `g` along a unit vector is bounded in probability (`gauss_tight`),
and `k` orthonormal components are independent of the squared length of the rest of the vector (`split`).
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusGauss

open CoordProb NoiseMoments

section seq

variable {ι : Type*} {l : Filter ι} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]

theorem gauss_norm (dim : Tendsto (fun i => (Module.finrank ℝ (E i) : ℝ)) l atTop) :
    Small l (fun i => stdGaussian (E i)) fun i g => ‖g‖ ^ 2 / Module.finrank ℝ (E i) - 1 := by
  refine small_of_lintegral (p := 1) one_ne_zero (fun i => by fun_prop) ?_
  have lim : Tendsto (fun i => ENNReal.ofReal (1 / √(Module.finrank ℝ (E i))) * ENNReal.ofReal (2 * exp 4)) l (𝓝 0) := by
    have h1 : Tendsto (fun i => 1 / √(Module.finrank ℝ (E i) : ℝ)) l (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp dim)
    have h2 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (2 * exp 4)) (ENNReal.tendsto_ofReal h1)
      (Or.inr ENNReal.ofReal_ne_top)
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim (.of_forall fun _ => bot_le) ?_
  filter_upwards [dim.eventually_ge_atTop 16] with i hi
  have hD : 16 ≤ Module.finrank ℝ (E i) := by exact_mod_cast hi
  refine le_trans ?_ (mul_le_mul_right (exp_abs_sq hD) _)
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun g => ?_
  obtain ⟨D, eD⟩ : ∃ D : ℝ, D = Module.finrank ℝ (E i) := ⟨_, rfl⟩
  rw [← eD] at hi ⊢
  have w0 : 0 < √D := sqrt_pos.mpr (by linarith)
  have ws : √D ^ 2 = D := sq_sqrt (by linarith)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ‖g‖ ^ 2 / D - 1 = 1 / √D * ((‖g‖ ^ 2 - D) / √D) := by
    generalize √D = w at w0 ws ⊢
    rw [← ws]; field_simp
  rw [pow_one, e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / √D)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [add_one_le_exp |(‖g‖ ^ 2 - D) / √D|]

theorem gauss_tight {e : ∀ i, E i} (he : ∀ i, ‖e i‖ = 1) : Tight l (fun i => stdGaussian (E i)) fun i g => ⟪e i, g⟫ := by
  refine tight_of_lintegral (B := ENNReal.ofReal 2 * ENNReal.ofReal (2 * exp 4)) (by finiteness) (fun i => by fun_prop)
    (.of_forall fun i => ?_)
  refine le_trans ?_ (mul_le_mul_right (exp_abs_inner (he i)) _)
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun g => ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := quadratic_le_exp_of_nonneg (abs_nonneg ⟪e i, g⟫)
  rw [Real.norm_eq_abs]
  linarith [abs_nonneg ⟪e i, g⟫]

end seq

section split

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}

/-- The components along `f`, as a Euclidean vector. -/
noncomputable def co (f : Fin k → E) (g : E) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun j => ⟪f j, g⟫

/-- The squared length of the rest. -/
noncomputable def rest (f : Fin k → E) (g : E) : ℝ := ‖g‖ ^ 2 - ‖co f g‖ ^ 2

theorem co_sq (f : Fin k → E) (g : E) : ‖co f g‖ ^ 2 = ∑ j, ⟪f j, g⟫ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem co_meas (f : Fin k → E) : Measurable (co f) := by
  unfold co
  exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j => by fun_prop)

omit [FiniteDimensional ℝ E] in
theorem rest_meas (f : Fin k → E) : Measurable (rest f) := by
  have := co_meas f
  unfold rest
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
/-- An orthonormal family is the first part of an orthonormal basis. -/
theorem extend {f : Fin k → E} (hf : Orthonormal ℝ f) :
    ∃ (m : ℕ) (b : OrthonormalBasis (Fin k ⊕ Fin m) ℝ E), ∀ j, b (Sum.inl j) = f j := by
  have hk : k ≤ Module.finrank ℝ E := by simpa using hf.linearIndependent.fintype_card_le_finrank
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  let e := Equiv.ofInjective (Sum.inl : Fin k → Fin k ⊕ Fin m) Sum.inl_injective
  have hv : Orthonormal ℝ ((Set.range (Sum.inl : Fin k → Fin k ⊕ Fin m)).restrict (Sum.elim f fun _ => (0 : E))) := by
    have h := hf.comp (fun x : Set.range (Sum.inl : Fin k → Fin k ⊕ Fin m) => e.symm x) e.symm.injective
    have eq : (Set.range (Sum.inl : Fin k → Fin k ⊕ Fin m)).restrict (Sum.elim f fun _ => (0 : E)) =
        f ∘ fun x : Set.range (Sum.inl : Fin k → Fin k ⊕ Fin m) => e.symm x := by
      funext x
      obtain ⟨j, rfl⟩ := e.surjective x
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rfl
    rw [eq]; exact h
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp [hm])
  exact ⟨m, b, fun j => by simpa using hb (Sum.inl j) ⟨j, rfl⟩⟩

/-- **The components along `f` are standard normal and independent of the length of the rest.** -/
theorem split {f : Fin k → E} (hf : Orthonormal ℝ f) :
    (stdGaussian E).map (fun g => (co f g, rest f g)) =
      (stdGaussian (EuclideanSpace ℝ (Fin k))).prod ((stdGaussian E).map (rest f)) := by
  obtain ⟨m, b, hb⟩ := extend hf
  obtain ⟨P, hP⟩ : ∃ P : Measure (Fin k ⊕ Fin m → ℝ), P = Measure.pi fun _ => gaussianReal 0 1 := ⟨_, rfl⟩
  have pP : IsProbabilityMeasure P := by rw [hP]; infer_instance
  let B : (Fin k ⊕ Fin m → ℝ) → E := fun y => ∑ i, y i • b i
  have mB : Measurable B := by fun_prop
  have e1 : stdGaussian E = P.map B := by rw [hP]; exact stdGaussian_eq_map_pi_orthonormalBasis b
  have ib : ∀ y i, ⟪b i, B y⟫ = y i := fun y i => b.orthonormal.inner_right_fintype y i
  have c1 : ∀ y, co f (B y) = WithLp.toLp 2 fun j => y (Sum.inl j) := fun y => by
    unfold co; congr 1; funext j; rw [← hb j, ib]
  have c2 : ∀ y, ‖B y‖ ^ 2 = ∑ i, y i ^ 2 := fun y => by
    rw [← b.sum_sq_norm_inner_right (B y)]; simp [ib, sq_abs]
  have c3 : ∀ y, rest f (B y) = ∑ l : Fin m, y (Sum.inr l) ^ 2 := fun y => by
    rw [rest, c1, c2, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]; simp
  have mp := measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m => gaussianReal 0 1)
  rw [← hP] at mp
  let sq : (Fin m → ℝ) → ℝ := fun w => ∑ l, w l ^ 2
  have msq : Measurable sq := by fun_prop
  have mL : Measurable (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) := (PiLp.continuous_toLp 2 _).measurable
  have h1 : (stdGaussian E).map (fun g => (co f g, rest f g)) =
      (stdGaussian (EuclideanSpace ℝ (Fin k))).prod ((Measure.pi fun _ : Fin m => gaussianReal 0 1).map sq) := by
    rw [e1, Measure.map_map ((co_meas f).prodMk (rest_meas f)) mB, ← map_pi_eq_stdGaussian, Measure.map_prod_map _ _ mL msq,
      ← mp.map_eq, Measure.map_map (mL.prodMap msq) mp.measurable]
    congr 1
    funext y
    simp only [Function.comp_apply, c1, c3]
    rfl
  have h2 : (stdGaussian E).map (rest f) = (Measure.pi fun _ : Fin m => gaussianReal 0 1).map sq := by
    have pq : IsProbabilityMeasure ((Measure.pi fun _ : Fin m => gaussianReal 0 1).map sq) :=
      (Measure.isProbabilityMeasure_map_iff msq.aemeasurable).mpr inferInstance
    have := congrArg (Measure.map Prod.snd) h1
    rw [Measure.map_map measurable_snd ((co_meas f).prodMk (rest_meas f)), Measure.map_snd_prod, measure_univ, one_smul] at this
    exact this
  rw [h1, h2]

/-- The rule for integrals. -/
theorem lint_split {f : Fin k → E} (hf : Orthonormal ℝ f) {H : EuclideanSpace ℝ (Fin k) × ℝ → ℝ≥0∞} (mH : Measurable H) :
    ∫⁻ g, H (co f g, rest f g) ∂stdGaussian E = ∫⁻ g, ∫⁻ t, H (t, rest f g) ∂stdGaussian (EuclideanSpace ℝ (Fin k))
        ∂stdGaussian E := by
  have mr := rest_meas f
  rw [← lintegral_map mH ((co_meas f).prodMk mr), split hf, lintegral_prod_symm _ mH.aemeasurable,
    lintegral_map mH.lintegral_prod_left' mr]

end split

end RTS.RadiusGauss
