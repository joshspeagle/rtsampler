import RTS.Accuracy.ExplicitBias.ExplicitBiasAdditive

/-!
# The order of the bias cannot be improved (paper: `thm:explicit-bias`(iii))

For the potential `m |x|² / 2` and the exact gradient the stationary law of the algorithm is known. The position is normal with the variance
`1 / m - h² / 4` in every direction, and the velocity is standard normal and independent of it (`inv`, `law_eq`). `sharp` bounds the bias of
`f x = |x|` from below by a multiple of `h² √(m D)`, where `D` is the dimension.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.NearSharp

open AlgoTwo BatchVar RateForm RateTarget RatePair RateEnergy RateKernel RateDrift RateTransport RateMixing RateCut RateBatch RateAlgo RandomStep RefreshExpansion
open NearAvg KineticRefresh
open ChainStep (mid)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The step before the refresh for the score `-(m x)` and the exact gradient. -/
noncomputable def Phi (m h : ℝ) (z : E × E) : E × E :=
  (mid h z + (h / 2) • (z.2 + h • (-(m • mid h z))), z.2 + h • (-(m • mid h z)))

theorem Phi_cont (m h : ℝ) : Continuous (Phi m h : E × E → E × E) := by unfold Phi mid; fun_prop

/-- **The step preserves an energy** with the constant `a`, where `1 / a = 1 / m - h² / 4`. -/
theorem Phi_energy {m h a : ℝ} (ha : a * (1 - m * h ^ 2 / 4) = m) (z : E × E) :
    a * ‖(Phi m h z).1‖ ^ 2 / 2 + ‖(Phi m h z).2‖ ^ 2 / 2 = a * ‖z.1‖ ^ 2 / 2 + ‖z.2‖ ^ 2 / 2 := by
  obtain ⟨x, v⟩ := z
  obtain ⟨y, hy⟩ : ∃ y, y = x + (h / 2) • v := ⟨_, rfl⟩
  have hx : x = y - (h / 2) • v := by rw [hy]; abel
  have e1 : (Phi m h (x, v)).2 = v - (h * m) • y := by
    simp only [Phi, mid, ← hy]; module
  have e2 : (Phi m h (x, v)).1 = (1 - m * h ^ 2 / 2) • y + (h / 2) • v := by
    simp only [Phi, mid, ← hy]; module
  have n1 : ‖v - (h * m) • y‖ ^ 2 = ‖v‖ ^ 2 - 2 * (h * m) * ⟪v, y⟫ + (h * m) ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have n2 : ‖(1 - m * h ^ 2 / 2) • y + (h / 2) • v‖ ^ 2 =
      (1 - m * h ^ 2 / 2) ^ 2 * ‖y‖ ^ 2 + 2 * (1 - m * h ^ 2 / 2) * (h / 2) * ⟪v, y⟫ + (h / 2) ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, real_inner_comm]
    simp only [conj_trivial]; ring
  have n3 : ‖x‖ ^ 2 = ‖y‖ ^ 2 - h * ⟪v, y⟫ + (h / 2) ^ 2 * ‖v‖ ^ 2 := by
    rw [hx, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm]; ring
  rw [e1, e2, n1, n2]
  change _ = a * ‖x‖ ^ 2 / 2 + ‖v‖ ^ 2 / 2
  rw [n3]
  linear_combination (-(m * h ^ 2) / 2 * ‖y‖ ^ 2 + h * ⟪v, y⟫) * ha

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem Phi_vol (m h : ℝ) :
    MeasurePreserving (Phi m h : E × E → E × E) ((volume : Measure E).prod volume) ((volume : Measure E).prod volume) := by
  have sh : ∀ g : E → E, Continuous g → MeasurePreserving (fun z : E × E => (z.1, z.2 + g z.1)) ((volume : Measure E).prod volume)
      ((volume : Measure E).prod volume) := fun g cg =>
    (MeasurePreserving.id (volume : Measure E)).skew_product (g := fun x v => v + g x) (by fun_prop)
      (.of_forall fun x => map_add_right_eq_self volume (g x))
  have sw : MeasurePreserving (Prod.swap : E × E → E × E) ((volume : Measure E).prod volume) ((volume : Measure E).prod volume) :=
    Measure.measurePreserving_swap
  have dr := sw.comp ((sh (fun v => (h / 2) • v) (continuous_const_smul (h / 2))).comp sw)
  exact dr.comp ((sh (fun y => h • (-(m • y))) (by fun_prop)).comp dr)

/-- A continuous map that preserves the volume and the energy `U x + |v|² / 2` preserves the law of a position with the potential `U` and an
independent standard normal velocity. -/
theorem pres_of {Φ : E × E → E × E} (cΦ : Continuous Φ)
    (vol : MeasurePreserving Φ ((volume : Measure E).prod volume) ((volume : Measure E).prod volume)) {U : E → ℝ} (cU : Continuous U)
    (en : ∀ z, U (Φ z).1 + ‖(Φ z).2‖ ^ 2 / 2 = U z.1 + ‖z.2‖ ^ 2 / 2) {pr : Measure E} [IsProbabilityMeasure pr]
    (hp : pr = volume.tilted fun x => -U x) : MeasurePreserving Φ (pr.prod (stdGaussian E)) (pr.prod (stdGaussian E)) := by
  obtain ⟨Z₁, h1⟩ : ∃ Z₁ : ℝ, Z₁ = ∫ x : E, exp (-U x) := ⟨_, rfl⟩
  obtain ⟨Z₂, h2⟩ : ∃ Z₂ : ℝ, Z₂ = ∫ x : E, exp (-(‖x‖ ^ 2 / 2)) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : E × E → ℝ≥0∞, W = fun z => ENNReal.ofReal (exp (-(U z.1 + ‖z.2‖ ^ 2 / 2)) / (Z₁ * Z₂)) := ⟨_, rfl⟩
  have mW : Measurable W := by rw [hW]; exact (by fun_prop : Continuous fun z : E × E => exp (-(U z.1 + ‖z.2‖ ^ 2 / 2)) / (Z₁ * Z₂)).measurable.ennreal_ofReal
  have den : ∀ f : E × E → ℝ≥0∞, Measurable f → ∫⁻ z, f z ∂(pr.prod (stdGaussian E)) = ∫⁻ z, W z * f z ∂((volume : Measure E).prod volume) := by
    intro f mf
    rw [lintegral_prod _ mf.aemeasurable, lintegral_prod (fun z => W z * f z) (mW.mul mf).aemeasurable, hp, lintegral_tilted]
    refine lintegral_congr fun x => ?_
    rw [← HypoGrad.gauss_law, lintegral_tilted, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun v => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (exp_pos _).le (integral_nonneg fun x => (exp_pos _).le)), ← h1, ← h2, hW]
    congr 2
    rw [div_mul_div_comm, ← exp_add]; congr 2; ring
  have eW : ∀ z, W (Φ z) = W z := fun z => by rw [hW]; simp only [en]
  refine ⟨cΦ.measurable, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf cΦ.measurable, den (fun z => f (Φ z)) (hf.comp cΦ.measurable), den _ hf,
    ← vol.lintegral_comp (f := fun z => W z * f z) (mW.mul hf)]
  refine lintegral_congr fun z => ?_
  rw [eW]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The quadratic potential satisfies the hypotheses on the target, with `M₃ = 0`. -/
theorem quad {a : ℝ} (a0 : 0 < a) :
    Pot (fun x : E => a * ‖x‖ ^ 2 / 2) (fun x => -(a • x)) (fun _ => -(a • ContinuousLinearMap.id ℝ E)) a a 0 0 where
  T := ⟨a0, le_rfl, fun x y => by
    have e : -(a • y) - -(a • x) - a • (x - y) = 0 := by module
    rw [e, inner_zero_left]⟩
  zero := by simp
  U0 := by simp
  gr := fun x => by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (a / 2)
    have e : (fun x : E => a * ‖x‖ ^ 2 / 2) = fun x => a / 2 * ‖x‖ ^ 2 := by funext y; ring
    rw [e]
    refine h.congr_fderiv ?_
    ext v
    simp only [_root_.smul_apply, InnerProductSpace.toDual_apply_apply, neg_neg, inner_smul_left, conj_trivial, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  hs := fun x => ((hasFDerivAt_id x).const_smul a).neg
  M30 := le_rfl
  h3 := fun x y => by simp

/-- The mean length under the normal law with the variance `1 / a`. -/
theorem mean_norm {a : ℝ} (a0 : 0 < a) {pr : Measure E} (hp : pr = volume.tilted fun x : E => -(a * ‖x‖ ^ 2 / 2)) :
    ∫ x, ‖x‖ ∂pr = (√a)⁻¹ * ∫ x : E, ‖x‖ ∂stdGaussian E := by
  obtain ⟨r, hr⟩ : ∃ r, r = √a := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact sqrt_pos.mpr a0
  have ra : r ^ 2 = a := by rw [hr, sq_sqrt a0.le]
  have g := NearMom.mean (U := fun x : E => ‖x‖ ^ 2 / 2) (pr := stdGaussian E) HypoGrad.gauss_law.symm fun x : E => ‖x‖
  have s1 := Measure.integral_comp_smul (volume : Measure E) (fun x : E => exp (-(‖x‖ ^ 2 / 2))) r
  have s2 := Measure.integral_comp_smul (volume : Measure E) (fun x : E => exp (-(‖x‖ ^ 2 / 2)) * ‖x‖) r
  have e1 : ∀ x : E, exp (-(‖r • x‖ ^ 2 / 2)) = exp (-(a * ‖x‖ ^ 2 / 2)) := fun x => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ra]
  have e2 : ∀ x : E, exp (-(‖r • x‖ ^ 2 / 2)) * ‖r • x‖ = r * (exp (-(a * ‖x‖ ^ 2 / 2)) * ‖x‖) := fun x => by
    rw [e1, norm_smul, Real.norm_of_nonneg r0.le]; ring
  simp only [e2] at s2
  simp only [e1] at s1
  rw [integral_const_mul, smul_eq_mul] at s2
  rw [smul_eq_mul] at s1
  obtain ⟨k, hk⟩ : ∃ k, k = |(r ^ Module.finrank ℝ E)⁻¹| := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; positivity
  rw [← hk] at s1 s2
  rw [NearMom.mean (U := fun x : E => a * ‖x‖ ^ 2 / 2) hp, g, s1, ← hr]
  have t : ∫ x : E, exp (-(a * ‖x‖ ^ 2 / 2)) * ‖x‖ = r⁻¹ * (k * ∫ x : E, exp (-(‖x‖ ^ 2 / 2)) * ‖x‖) := by rw [← s2, inv_mul_cancel_left₀ r0.ne']
  rw [t, mul_inv]
  field_simp

/-- The mean length of a standard normal vector is at least `0.577 √D`. -/
theorem norm_lo [Nontrivial E] : Integrable (fun u : E => ‖u‖) (stdGaussian E) ∧
    665 / 1152 * √(Module.finrank ℝ E) ≤ ∫ u : E, ‖u‖ ∂stdGaussian E := by
  obtain ⟨i2, e2, i4, e4⟩ := NearGauss.lin_moments (E := E) (A := ContinuousLinearMap.id ℝ E) fun _ _ => rfl
  have e : RateCut.hs (ContinuousLinearMap.id ℝ E) = Module.finrank ℝ E := by simp [RateCut.hs]
  simp only [ContinuousLinearMap.id_apply, e] at i2 e2 i4 e4
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  obtain ⟨t, ht⟩ : ∃ t, t = √(Module.finrank ℝ E : ℝ) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; exact sqrt_pos.mpr D0
  have t2 : (Module.finrank ℝ E : ℝ) = t ^ 2 := by rw [ht, sq_sqrt D0.le]
  have i1 : Integrable (fun u : E => ‖u‖) (stdGaussian E) := ((integrable_const 1).add i2).mono' (by fun_prop) (.of_forall fun u => by
    rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]; nlinarith [sq_nonneg (‖u‖ - 1)])
  refine ⟨i1, ?_⟩
  have pt : ∀ u : E, 7 / 8 / t * ‖u‖ ^ 2 - 343 / 3456 / t ^ 3 * ‖u‖ ^ 4 ≤ ‖u‖ := fun u => by
    obtain ⟨r, hr⟩ : ∃ r, r = ‖u‖ / t := ⟨_, rfl⟩
    have hu : ‖u‖ = r * t := by rw [hr]; field_simp
    have r0 : 0 ≤ r := by rw [hr]; positivity
    have e : 7 / 8 / t * (r * t) ^ 2 - 343 / 3456 / t ^ 3 * (r * t) ^ 4 = r * t - t * (r * ((r - 12 / 7) ^ 2 * (343 / 3456 * (r + 24 / 7)))) := by
      field_simp; ring
    rw [hu, e]
    have : 0 ≤ t * (r * ((r - 12 / 7) ^ 2 * (343 / 3456 * (r + 24 / 7)))) := by positivity
    linarith
  have m : ∫ u : E, (7 / 8 / t * ‖u‖ ^ 2 - 343 / 3456 / t ^ 3 * ‖u‖ ^ 4) ∂stdGaussian E ≤ ∫ u : E, ‖u‖ ∂stdGaussian E :=
    integral_mono ((i2.const_mul (7 / 8 / t)).sub (i4.const_mul (343 / 3456 / t ^ 3))) i1 pt
  rw [integral_sub (i2.const_mul _) (i4.const_mul _), integral_const_mul, integral_const_mul, e2] at m
  rw [t2] at m e4
  have k : 343 / 3456 / t ^ 3 * ∫ u : E, ‖u‖ ^ 4 ∂stdGaussian E ≤ 343 / 3456 / t ^ 3 * (3 * (t ^ 2) ^ 2) := mul_le_mul_of_nonneg_left e4 (by positivity)
  have c : 7 / 8 / t * t ^ 2 - 343 / 3456 / t ^ 3 * (3 * (t ^ 2) ^ 2) = 665 / 1152 * t := by field_simp; ring
  rw [← ht]
  linarith

/-- The refresh preserves the normal law. -/
theorem refresh_lint {c σ : ℝ} (hσ : σ ^ 2 = 1 - c ^ 2) {f : E → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ v, ∫⁻ ζ, f (c • v + σ • ζ) ∂stdGaussian E ∂stdGaussian E = ∫⁻ v, f v ∂stdGaussian E := by
  have G := NearGauss.gauss_sum (A := c • ContinuousLinearMap.id ℝ E) (B := σ • ContinuousLinearMap.id ℝ E) (fun x y => by
    simp [real_inner_smul_left, real_inner_smul_right]) (fun x y => by simp [real_inner_smul_left, real_inner_smul_right]) fun x => by
      simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hσ]; ring
  have mp : Measurable fun q : E × E => c • q.1 + σ • q.2 := by fun_prop
  have e : ((stdGaussian E).prod (stdGaussian E)).map (fun q : E × E => c • q.1 + σ • q.2) = stdGaussian E := G
  calc _ = ∫⁻ q : E × E, f (c • q.1 + σ • q.2) ∂(stdGaussian E).prod (stdGaussian E) := (lintegral_prod _ (mf.comp mp).aemeasurable).symm
    _ = ∫⁻ v, f v ∂((stdGaussian E).prod (stdGaussian E)).map fun q : E × E => c • q.1 + σ • q.2 := (lintegral_map mf mp).symm
    _ = _ := by rw [e]

section algorithm

variable {J : Type*} [Fintype J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {m h γ : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
theorem nb_zero (b : (J → ι) × (J → ι)) (x : E) : nb (fun (_ : ι) _ => (0 : E)) b x = 0 := by simp [nb, CutSharp.nv, BatchVar.av]

omit [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
/-- Without errors there is no damping. -/
theorem Kb_id (h : ℝ) (b : (J → ι) × (J → ι)) (x : E) : Kb (fun (_ : ι) _ => (0 : E)) h b x = ContinuousLinearMap.id ℝ E := by
  have z : ∀ β : J → ι, CutSharp.Rb (fun _ : ι => (0 : E)) 1 β = 0 := fun β => by simp [CutSharp.Rb, BatchVar.Zh, BatchVar.av]
  have c : CutSharp.cutm (3 / 2) (0 : E →L[ℝ] E) = 0 := CutSharp.cutm_eq (fun _ _ => by simp) fun x => by
    rw [_root_.zero_apply, inner_zero_left]; positivity
  unfold Kb CutSharp.Kx CutSharp.Ks
  simp only [z, smul_zero, c]
  simp [CutSharp.Xm]

variable [Nontrivial E] [DecidableEq J] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
  {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]

/-- **The stationary law on a Gaussian target with the exact gradient.** -/
theorem inv (hN : 2 ≤ Fintype.card J) (h0 : 0 < h) (γ0 : 0 < γ) {a : ℝ} (a0 : 0 < a) (ha : a * (1 - m * h ^ 2 / 4) = m) {pr : Measure E}
    (hp : pr = volume.tilted fun x : E => -(a * ‖x‖ ^ 2 / 2)) :
    IsProbabilityMeasure pr ∧ Pa ν (fun x => -(m • x)) (fun (_ : ι) _ => (0 : E)) h γ ∘ₘ (pr.prod (stdGaussian E)) = pr.prod (stdGaussian E) := by
  have Q := quad (E := E) a0
  haveI := NearMom.prob Q.T Q.zero Q.gr hp
  refine ⟨this, ?_⟩
  have pres := pres_of (Phi_cont m h) (Phi_vol m h) (U := fun x : E => a * ‖x‖ ^ 2 / 2) (by fun_prop) (Phi_energy ha) hp
  have hS : step (J := J) (fun x : E => -(m • x)) (fun (_ : ι) _ => (0 : E)) h γ =
      fun q : (E × E) × (((J → ι) × (J → ι)) × E) => mv (Phi m h q.1) (ca γ h) (cs γ h) q.2.2 := by
    rw [step_eq hN]
    funext q
    unfold Fs vk
    rw [Kb_id, nb_zero, add_zero]
    rfl
  have mS : Measurable fun q : (E × E) × (((J → ι) × (J → ι)) × E) => mv (Phi m h q.1) (ca γ h) (cs γ h) q.2.2 := by
    unfold mv Phi mid; fun_prop
  refine Measure.ext_of_lintegral _ fun f mf => ?_
  obtain ⟨R, hR⟩ : ∃ R : E × E → ℝ≥0∞, R = fun z => ∫⁻ ζ, f (mv z (ca γ h) (cs γ h) ζ) ∂stdGaussian E := ⟨_, rfl⟩
  have m2 : Measurable fun q : (E × E) × E => f (mv q.1 (ca γ h) (cs γ h) q.2) := mf.comp (by unfold mv; fun_prop)
  have mR : Measurable R := by rw [hR]; exact m2.lintegral_prod_right'
  have i1 : ∀ z : E × E, ∫⁻ o : ((J → ι) × (J → ι)) × E, f (mv (Phi m h z) (ca γ h) (cs γ h) o.2) ∂ν.prod (stdGaussian E) = R (Phi m h z) := fun z => by
    have am : Measurable fun o : ((J → ι) × (J → ι)) × E => f (mv (Phi m h z) (ca γ h) (cs γ h) o.2) := mf.comp (by unfold mv; fun_prop)
    rw [lintegral_prod _ am.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one, hR]
  have i2 : ∀ x : E, ∫⁻ v, R (x, v) ∂stdGaussian E = ∫⁻ v, f (x, v) ∂stdGaussian E := fun x => by
    have := refresh_lint (cs_sq γ0 h0.le) (f := fun v => f (x, v)) (mf.comp measurable_prodMk_left)
    simp only [hR, mv]
    exact this
  have s1 : ∀ z : E × E, ∫⁻ y, f y ∂Pa ν (fun x => -(m • x)) (fun (_ : ι) _ => (0 : E)) h γ z = R (Phi m h z) := fun z => by
    unfold Pa; rw [hS, lint_rk mS mf]; exact i1 z
  rw [lint_comp _ _ mf]
  simp only [s1]
  rw [pres.lintegral_comp mR, lintegral_prod _ mR.aemeasurable, lintegral_prod _ mf.aemeasurable]
  exact lintegral_congr i2

/-- **The stationary law is that of `inv`.** -/
theorem law_eq (m0 : 0 < m) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = CutSharp.pp (BatchVar.pr w) b) (h0 : 0 < h) (γ0 : 0 < γ) (geo : 25 * (h ^ 2 * m) ≤ (1 - exp (-γ * h)) ^ 2)
    {μs : Measure (E × E)} [IsProbabilityMeasure μs] (st : Pa ν (fun x => -(m • x)) (fun (_ : ι) _ => (0 : E)) h γ ∘ₘ μs = μs) :
    μs = ((volume : Measure E).tilted fun x : E => -(m / (1 - m * h ^ 2 / 4) * ‖x‖ ^ 2 / 2)).prod (stdGaussian E) := by
  have e0 := exp_pos (-γ * h)
  have e1 : exp (-γ * h) < 1 := exp_lt_one_iff.mpr (by nlinarith)
  have hm : 25 * (h ^ 2 * m) ≤ 1 := geo.trans (by nlinarith)
  have q0 : 0 < 1 - m * h ^ 2 / 4 := by nlinarith
  obtain ⟨p1, iv⟩ := inv (ν := ν) (ι := ι) (E := E) hN h0 γ0 (div_pos m0 q0) (div_mul_cancel₀ m q0.ne') rfl
  have Q := quad (E := E) m0
  obtain ⟨μ₀, -, -, un, -⟩ := mixing_additive (ν := ν) (ζ := fun _ : ι => (0 : E)) Q.T Q.zero w0 w1 (by simp) hN hν h0 γ0 geo (S2 := 0) (z := 0) (V := 0)
    (fun e => by simp [Cv_form]) (by simp; norm_num) le_rfl (by simp)
  haveI := p1
  exact (un μs inferInstance st).trans (un _ inferInstance iv).symm

/-- **The orders `h²` and `√D` of the bias cannot be improved.** The potential is `m |x|² / 2`, the gradient is exact, and `f x = |x|`. -/
theorem sharp (m0 : 0 < m) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = CutSharp.pp (BatchVar.pr w) b) (h0 : 0 < h) (γ0 : 0 < γ) (geo : 25 * (h ^ 2 * m) ≤ (1 - exp (-γ * h)) ^ 2)
    {μs : Measure (E × E)} [IsProbabilityMeasure μs] (st : Pa ν (fun x => -(m • x)) (fun (_ : ι) _ => (0 : E)) h γ ∘ₘ μs = μs) :
    1 / 14 * (h ^ 2 * √(m * Module.finrank ℝ E)) ≤ |∫ q, ‖q.1‖ ∂μs - ∫ x : E, ‖x‖ ∂volume.tilted fun x => -(m * ‖x‖ ^ 2 / 2)| := by
  have e0 := exp_pos (-γ * h)
  have e1 : exp (-γ * h) < 1 := exp_lt_one_iff.mpr (by nlinarith)
  have hm : 25 * (h ^ 2 * m) ≤ 1 := geo.trans (by nlinarith)
  have q0 : 0 < 1 - m * h ^ 2 / 4 := by nlinarith
  obtain ⟨a, ha⟩ : ∃ a, a = m / (1 - m * h ^ 2 / 4) := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; exact div_pos m0 q0
  have L := law_eq m0 w0 w1 hN hν h0 γ0 geo st
  rw [← ha] at L
  have Q := quad (E := E) a0
  haveI := NearMom.prob Q.T Q.zero Q.gr rfl
  have i1 : Integrable (fun x : E => ‖x‖) (volume.tilted fun x : E => -(a * ‖x‖ ^ 2 / 2)) :=
    NearMom.int_poly Q.T Q.zero Q.gr rfl (by fun_prop) (B := 1) (k := 1) fun x => by rw [abs_of_nonneg (norm_nonneg _), sub_zero, pow_one]; linarith
  rw [L, (NearMom.fst_int i1).2, mean_norm a0 rfl, mean_norm m0 rfl, ← sub_mul]
  obtain ⟨-, lo⟩ := norm_lo (E := E)
  obtain ⟨N, hNn⟩ : ∃ N, N = ∫ u : E, ‖u‖ ∂stdGaussian E := ⟨_, rfl⟩
  rw [← hNn] at lo ⊢
  obtain ⟨r, hr⟩ : ∃ r, r = (√a)⁻¹ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = (√m)⁻¹ := ⟨_, rfl⟩
  have sm : 0 < √m := sqrt_pos.mpr m0
  have r0 : 0 < r := by rw [hr]; exact inv_pos.mpr (sqrt_pos.mpr a0)
  have p0 : 0 < p := by rw [hp]; exact inv_pos.mpr sm
  have pm : p * √m = 1 := by rw [hp]; exact inv_mul_cancel₀ sm.ne'
  have r2 : r ^ 2 = 1 / m - h ^ 2 / 4 := by rw [hr, inv_pow, sq_sqrt a0.le, ha]; field_simp
  have p2 : p ^ 2 = 1 / m := by rw [hp, inv_pow, sq_sqrt m0.le, one_div]
  have rp : r ≤ p := abs_le_of_sq_le_sq' (by rw [r2, p2]; nlinarith [sq_nonneg h]) p0.le |>.2
  have d1 : h ^ 2 / 4 ≤ (p - r) * (2 * p) := by nlinarith [mul_nonneg (sub_nonneg.mpr rp) (sub_nonneg.mpr rp)]
  have d2 : h ^ 2 * √m / 8 ≤ p - r := by
    have := mul_le_mul_of_nonneg_right d1 (by positivity : 0 ≤ √m / 2)
    calc _ = h ^ 2 / 4 * (√m / 2) := by ring
      _ ≤ _ := this
      _ = (p - r) * (p * √m) := by ring
      _ = _ := by rw [pm, mul_one]
  have sD := sqrt_nonneg (Module.finrank ℝ E : ℝ)
  have N0 : 0 ≤ N := (by positivity : (0 : ℝ) ≤ 665 / 1152 * √(Module.finrank ℝ E)).trans lo
  rw [← hr, ← hp, abs_mul, abs_of_nonneg N0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr rp), sqrt_mul m0.le]
  calc _ ≤ h ^ 2 * √m / 8 * (665 / 1152 * √(Module.finrank ℝ E)) := by
        have : 0 ≤ h ^ 2 * √m * √(Module.finrank ℝ E) := by positivity
        nlinarith
    _ ≤ _ := mul_le_mul d2 lo (by positivity) (sub_nonneg.mpr rp)

end algorithm

end RTS.NearSharp
