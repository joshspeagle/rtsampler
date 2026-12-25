import RTS.Langevin.GeneralTargets.SymmetricCoordinate
import RTS.Dynamics.ProductTargets.ProductStartLaw
import RTS.Concentration.Coordinates.IndependentCopies
import RTS.Concentration.Coordinates.AnisotropicNoiseMoments
/-!
# Product targets: each coordinate follows one-dimensional Langevin dynamics (paper: `thm:langevin-general`)

The target has the density `∏ e^{-l(x_i)}`, and `s₁ = -l'`. The score acts on each coordinate separately (`lift`), so every coordinate of the
reference chain is the one-dimensional reference chain with the score `s₁` and the coordinate `ζ_i` of the noise (`run_coord`).

* `product`: every coordinate `(x_{n,i}, √D u_{n,i})` of the ray tracer is close to its one-dimensional reference chain in mean square, with
  the bound `C κ (1/D + h²)`.
* `copies`: in equilibrium the `D` one-dimensional chains are independent and have the same law, because their starts and their noise are
  independent and have the same law.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GelCoord
open Sampler GelScore GelRay GelRef GelRun GelMain GelProd NearFlow GrowRuns
open CostSequential (draws)
open Existence (rotD rotS)

variable {k : ℕ} {l s₁ : ℝ → ℝ} {M γ h t : ℝ}

/-- The space with `k` coordinates. -/
abbrev Rn (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- A function of one variable applied to every coordinate. -/
noncomputable def lift (a : ℝ → ℝ) (x : Rn k) : Rn k := WithLp.toLp 2 fun i => a (x i)

/-- The potential of the product target. -/
def sumU (l : ℝ → ℝ) (x : Rn k) : ℝ := ∑ i, l (x i)

theorem one_lip {s₁ : ℝ → ℝ} (T : Tar l s₁ M) (x y : ℝ) : (s₁ x - s₁ y) ^ 2 ≤ M ^ 2 * (x - y) ^ 2 := by
  have h := T.lip x y
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  rw [← sq_abs (s₁ x - s₁ y), ← sq_abs (x - y), ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- **A product target** has a Lipschitz score with the constant of one coordinate. -/
theorem prodTar (T : Tar l s₁ M) : Tar (sumU l : Rn k → ℝ) (lift s₁) M where
  grad x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have d : ∀ i ∈ Finset.univ, HasFDerivAt (fun x : Rn k => l (x i))
        ((InnerProductSpace.toDual ℝ ℝ (-(s₁ (x i)))).comp (EuclideanSpace.proj i : Rn k →L[ℝ] ℝ)) x := fun i _ =>
      HasFDerivAt.comp x (T.grad (x i)).hasFDerivAt (EuclideanSpace.proj i : Rn k →L[ℝ] ℝ).hasFDerivAt
    refine (HasFDerivAt.fun_sum d).congr_fderiv ?_
    ext v
    simp [lift, PiLp.inner_apply, mul_comm]
  C1 := contDiff_euclidean.mpr fun i => T.C1.comp (contDiff_euclidean.mp contDiff_id i)
  M0 := T.M0
  lip x y := by
    have M0 := T.M0
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := one_lip T (x i) (y i)
    simpa [lift, Real.norm_eq_abs, sq_abs] using this
  int := by
    have h : Integrable (fun x : Fin k → ℝ => ∏ i, exp (-l (x i))) (Measure.pi fun _ => volume) :=
      Integrable.fintype_prod (f := fun _ x => exp (-l x)) fun _ => T.int
    have e := (PiLp.volume_preserving_ofLp (Fin k)).integrable_comp_of_integrable h
    refine e.congr (.of_forall fun x => ?_)
    simp only [Function.comp, sumU, ← exp_sum, Finset.sum_neg_distrib]

/-! ### The coordinates of the reference chain -/

theorem fl_coord (T : Tar l s₁ M) (w : Rn k × Rn k) (i : Fin k) (t : ℝ) :
    ((fl (lift s₁) t w).1 i, (fl (lift s₁) t w).2 i) = fl s₁ t (w.1 i, w.2 i) := by
  have H := (prodTar (k := k) T).fld
  have d : ∀ t, HasDerivAt (fun t => ((fl (lift s₁) t w).1 i, (fl (lift s₁) t w).2 i))
      (ham s₁ ((fl (lift s₁) t w).1 i, (fl (lift s₁) t w).2 i)) t := fun t => by
    have d1 := (EuclideanSpace.proj i : Rn k →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (fl_pos H w t)
    have d2 := (EuclideanSpace.proj i : Rn k →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (fl_vel H w t)
    exact d1.prodMk d2
  have := fl_unique T.fld d t
  rw [this, fl_zero H]

/-- **One step of the reference chain in one coordinate.** -/
theorem ref_coord (T : Tar l s₁ M) (w : Rn k × Rn k) (ζ : Rn k) (i : Fin k) :
    ((ref (lift s₁) γ h w ζ).1 i, (ref (lift s₁) γ h w ζ).2 i) = ref s₁ γ h (w.1 i, w.2 i) (ζ i) := by
  rw [ref, ref, fl_coord T, ← fl_coord T w i]
  simp

theorem run_coord (T : Tar l s₁ M) (w : Rn k × Rn k) (ω : ℕ → Rn k) (i : Fin k) (n : ℕ) :
    ((run (ref (lift s₁) γ h) w ω n).1 i, (run (ref (lift s₁) γ h) w ω n).2 i) =
      run (ref s₁ γ h) (w.1 i, w.2 i) (fun m => ω m i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((ref (lift s₁) γ h (run (ref (lift s₁) γ h) w ω n) (ω n)).1 i, (ref (lift s₁) γ h (run (ref (lift s₁) γ h) w ω n) (ω n)).2 i) =
      ref s₁ γ h (run (ref s₁ γ h) (w.1 i, w.2 i) (fun m => ω m i) n) (ω n i)
    rw [ref_coord T, ih]

/-! ### Exchange of coordinates -/

/-- The permutation of the coordinates. -/
noncomputable def perm (σ : Equiv.Perm (Fin k)) : Rn k ≃ₗᵢ[ℝ] Rn k := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ

theorem perm_lift (σ : Equiv.Perm (Fin k)) (a : ℝ → ℝ) (x : Rn k) : lift a (perm σ x) = perm σ (lift a x) := by
  ext i; simp [lift, perm, LinearIsometryEquiv.piLpCongrLeft_apply]

theorem perm_basis (i j : Fin k) : perm (Equiv.swap i j) (EuclideanSpace.basisFun (Fin k) ℝ i) = EuclideanSpace.basisFun (Fin k) ℝ j := by
  simp [perm, LinearIsometryEquiv.piLpCongrLeft_single]

/-- **Each coordinate follows one-dimensional Langevin dynamics.** The target is a product with the density `∏ e^{-l(x_i)}`, and the law `μ`
of the start does not change when the coordinates are permuted. The coordinate `i` of the ray tracer after `n` steps is compared with the
one-dimensional reference chain with the score `s₁ = -l'`, the start `(x_i, |ζ₀| u_i)` and the noise `ζ_i`. -/
theorem product (T : Tar l s₁ M) (hk : 2 ≤ k) (g0 : 0 ≤ γ) (h0 : 0 < h) (h1 : h ≤ 1) {T₀ : ℝ} {n : ℕ} (hn : n * h ≤ T₀) {κ : ℝ≥0∞}
    {μ : Measure (Phase (Rn k))} [SFinite μ] (hμ : μ ≤ κ • (law (sumU l)).prod (unif (Rn k))) (sym : ∀ σ, μ.map (rotS (perm σ)) = μ) (i : Fin k) :
    ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (((run (ray (lift s₁) h √(2 * γ / h)) q.1 ω n).1 i -
          (run (ref s₁ γ h) (q.1.1 i, ‖q.2‖ * (q.1.2 : Rn k) i) (fun m => ω m i) n).1) ^ 2 +
        (√k * ((run (ray (lift s₁) h √(2 * γ / h)) q.1 ω n).2 : Rn k) i -
          (run (ref s₁ γ h) (q.1.1 i, ‖q.2‖ * (q.1.2 : Rn k) i) (fun m => ω m i) n).2) ^ 2) ∂draws (stdGaussian (Rn k))
      ∂μ.prod (stdGaussian (Rn k)) ≤ κ * ENNReal.ofReal (cst M γ T₀ * (1 / k + h ^ 2)) := by
  have D : Module.finrank ℝ (Rn k) = k := finrank_euclideanSpace_fin
  have c := coord (prodTar (k := k) T) (by rw [D]; exact hk) g0 h0 h1 hn hμ (EuclideanSpace.basisFun (Fin k) ℝ)
    (fun i j => ⟨perm (Equiv.swap i j), perm_basis i j, perm_lift _ s₁, sym _⟩) i
  rw [D] at c
  refine (le_of_eq ?_).trans c
  rw [J]
  refine lintegral_congr fun q => lintegral_congr fun ω => ?_
  have r := run_coord (γ := γ) (h := h) T (start q) ω i n
  have e : ((start q).1 i, (start q).2 i) = (q.1.1 i, ‖q.2‖ * (q.1.2 : Rn k) i) := by simp [start]
  rw [e] at r
  rw [← r, coo, D]
  congr 1
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]

/-! ### Independent copies -/

theorem law_inv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} (mU : Measurable U) (g : E ≃ₗᵢ[ℝ] E) (hU : ∀ x, U (g x) = U x) : (law U).map g = law U := by
  have mg : Measurable g := g.continuous.measurable
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf mg, law, lintegral_tilted, lintegral_tilted]
  have m : Measurable fun x => ENNReal.ofReal (exp (-U x) / ∫ x, exp (-U x)) * f x := by fun_prop
  rw [← g.measurePreserving.lintegral_comp m]
  simp only [hU]

theorem law_prod (T : Tar l s₁ M) : (Measure.pi fun _ : Fin k => law l).map (WithLp.toLp 2) = law (sumU l : Rn k → ℝ) := by
  have cl := T.contU
  have p : 0 < ∫ x, exp (-l x) := integral_exp_pos T.int
  have H := PiLp.volume_preserving_toLp (Fin k)
  have cU : Continuous (sumU l : Rn k → ℝ) := by unfold sumU; fun_prop
  have z : ∫ x : Rn k, exp (-sumU l x) = (∫ x, exp (-l x)) ^ k := by
    rw [← H.integral_comp' (f := MeasurableEquiv.toLp 2 (Fin k → ℝ)) (fun x : Rn k => exp (-sumU l x))]
    have := integral_fintype_prod_volume_eq_pow (ι := Fin k) (fun x : ℝ => exp (-l x))
    rw [Fintype.card_fin] at this
    rw [← this]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [sumU, ← exp_sum, Finset.sum_neg_distrib]; rfl
  have e : ∀ x : Fin k → ℝ, ∏ i, exp (-l (x i)) / ∫ x, exp (-l x) =
      exp (-sumU l (WithLp.toLp 2 x : Rn k)) / ∫ x : Rn k, exp (-sumU l x) := fun x => by
    rw [z, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_sum, Finset.sum_neg_distrib]; rfl
  unfold law Measure.tilted
  rw [ProductStart.pi_dens (f := fun x => exp (-l x) / ∫ x, exp (-l x)) (by fun_prop) (fun x => by positivity) (T.int.div_const _)]
  simp only [e]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hft : Measurable fun x : Fin k → ℝ => f (WithLp.toLp 2 x) := hf.comp H.measurable
  have mg : Measurable fun x : Rn k => ENNReal.ofReal (exp (-sumU l x) / ∫ x : Rn k, exp (-sumU l x)) := by fun_prop
  have mh : Measurable fun x : Fin k → ℝ => ENNReal.ofReal (exp (-sumU l (WithLp.toLp 2 x : Rn k)) / ∫ x : Rn k, exp (-sumU l x)) :=
    mg.comp H.measurable
  rw [lintegral_map hf H.measurable, lintegral_withDensity_eq_lintegral_mul _ mg hf, lintegral_withDensity_eq_lintegral_mul _ mh hft]
  exact H.lintegral_comp (mg.mul hf)

/-- **The start in equilibrium does not change when the coordinates are permuted.** So `product` applies to it with `κ = 1`. -/
theorem equi_sym (T : Tar l s₁ M) (hk : 2 ≤ k) (σ : Equiv.Perm (Fin k)) :
    ((law (sumU l)).prod (unif (Rn k))).map (rotS (perm σ)) = (law (sumU l)).prod (unif (Rn k)) := by
  haveI := (prodTar (k := k) T).prob
  haveI : Nontrivial (Rn k) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have cl := T.contU
  have a : MeasurePreserving (perm σ) (law (sumU l)) (law (sumU l)) := by
    refine ⟨(perm σ).continuous.measurable, law_inv (by unfold sumU; fun_prop) _ fun x => ?_⟩
    simp only [sumU, perm, LinearIsometryEquiv.piLpCongrLeft_apply]
    exact Equiv.sum_comp σ.symm fun i => l (x i)
  exact (a.prod (⟨RadiusPolar.rotD_meas _, LargeSquare.unif_rot _⟩ : MeasurePreserving (rotD (perm σ)) (unif (Rn k)) (unif (Rn k)))).map_eq

/-- **The one-dimensional reference chains are independent copies.** In equilibrium the starts `(x_i, |ζ₀| u_i)` of the coordinates and their
noise sequences are independent for different `i`. Each start has the law `π₁ ⊗ N(0, 1)`, and each noise sequence consists of independent
standard normal numbers. -/
theorem copies (T : Tar l s₁ M) (hk : 2 ≤ k) :
    ((((law (sumU l)).prod (unif (Rn k))).prod (stdGaussian (Rn k))).prod (draws (stdGaussian (Rn k)))).map
        (fun q (i : Fin k) => ((q.1.1.1 i, ‖q.1.2‖ * (q.1.1.2 : Rn k) i), fun m => q.2 m i)) =
      Measure.pi fun _ : Fin k => ((law l).prod (stdGaussian ℝ)).prod (draws (stdGaussian ℝ)) := by
  haveI := T.prob
  haveI := (prodTar (k := k) T).prob
  haveI : Nontrivial (Rn k) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have mL : Measurable (WithLp.toLp 2 : (Fin k → ℝ) → Rn k) := (PiLp.volume_preserving_toLp (Fin k)).measurable
  have P1 := (start_law (law (sumU l : Rn k → ℝ))).prod (MeasurePreserving.id (draws (stdGaussian (Rn k))))
  have g1 : MeasurePreserving (WithLp.toLp 2 : (Fin k → ℝ) → Rn k) (Measure.pi fun _ => stdGaussian ℝ) (stdGaussian (Rn k)) :=
    ⟨mL, by rw [CoordNoise.std_real]; exact map_pi_eq_stdGaussian⟩
  have g2 : MeasurePreserving (fun (ω : ℕ → Fin k → ℝ) m => (WithLp.toLp 2 (ω m) : Rn k)) (draws (Measure.pi fun _ => stdGaussian ℝ))
      (draws (stdGaussian (Rn k))) :=
    ⟨measurable_pi_iff.mpr fun m => mL.comp (measurable_pi_apply m), by
      rw [draws, infinitePi_map_pi (fun _ => Measure.pi fun _ : Fin k => stdGaussian ℝ) (f := fun _ => WithLp.toLp 2) fun _ => mL, g1.map_eq]; rfl⟩
  have g3 : MeasurePreserving (WithLp.toLp 2 : (Fin k → ℝ) → Rn k) (Measure.pi fun _ => law l) (law (sumU l)) := ⟨mL, law_prod T⟩
  have g4 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin k) (fun _ => law l) fun _ => stdGaussian ℝ)
  have P2 := ((g3.prod g1).comp g4).prod g2
  have ms : Measurable fun (q : (Rn k × Rn k) × (ℕ → Rn k)) (i : Fin k) => ((q.1.1 i, q.1.2 i), fun m => q.2 m i) := by
    refine measurable_pi_iff.mpr fun i => ?_
    have c : Measurable fun x : Rn k => x i := by fun_prop
    exact ((c.comp (measurable_fst.comp measurable_fst)).prodMk (c.comp (measurable_snd.comp measurable_fst))).prodMk
      (measurable_pi_iff.mpr fun m => c.comp ((measurable_pi_apply m).comp measurable_snd))
  have W := CoordInput.prod_swap (k := k) (F := ℝ × ℝ) (Θ := ℝ) (κ := stdGaussian ℝ) (l := fun _ => (law l).prod (stdGaussian ℝ))
  have e1 : (fun (q : (Phase (Rn k) × Rn k) × (ℕ → Rn k)) (i : Fin k) => ((q.1.1.1 i, ‖q.1.2‖ * (q.1.1.2 : Rn k) i), fun m => q.2 m i)) =
      (fun (q : (Rn k × Rn k) × (ℕ → Rn k)) (i : Fin k) => ((q.1.1 i, q.1.2 i), fun m => q.2 m i)) ∘ Prod.map start id := by
    funext q i; simp [start]
  rw [e1, ← Measure.map_map ms P1.measurable, P1.map_eq, ← P2.map_eq, Measure.map_map ms P2.measurable]
  exact W

end RTS.GelCoord
