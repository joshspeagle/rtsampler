import RTS.Directional.Thermometer.ScalarThermostats
import RTS.Directional.GaussianNoise.GaussianIntegrationByParts
import RTS.Concentration.Coordinates.AnisotropicNoiseMoments

/-!
# The stationary law of SGNHT for equal noise shares (example for `ScalarThermostats`)

`stationary`: if every direction has the same noise `γ`, then `N(0, I) ⊗ N(0, I) ⊗ N(γ, 1/(Q D))` is a stationary law of the position, the momentum and the
friction of SGNHT on `N(0, I)`. It has third moments (`moments`), so the conditions of `ScalarThermostats.temperatures` can hold. The proof integrates by
parts in each variable.
-/

open MeasureTheory Measure ProbabilityTheory Filter Topology Real
open scoped RealInnerProductSpace ContDiff

namespace RTS.EqualShares

open QuadraticTests ScalarThermostats

/-- A test function on a line or a plane of the state space is again a test function. -/
theorem slice {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] {g : V → ℝ} (hg : ContDiff ℝ 1 g)
    (cg : HasCompactSupport g) {j : F → V} (cj : ContDiff ℝ 1 j) {L : F →L[ℝ] V} (hj : ∀ x, HasFDerivAt j L x) {r : V → F} (kr : Continuous r)
    (hr : ∀ x, r (j x) = x) : ContDiff ℝ 1 (fun x => g (j x)) ∧ HasCompactSupport (fun x => g (j x)) ∧
      ∀ x e, fderiv ℝ (fun x => g (j x)) x e = fderiv ℝ g (j x) (L e) := by
  refine ⟨hg.comp cj, HasCompactSupport.intro (cg.isCompact.image kr) fun x hx => ?_, fun x e => ?_⟩
  · exact image_eq_zero_of_notMem_tsupport fun h => hx ⟨j x, h, hr x⟩
  · exact DFunLike.congr_fun (((hg.differentiable (by simp) (j x)).hasFDerivAt.comp x (hj x)).fderiv) e

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem parts_slice {f : E → ℝ} (hf : ContDiff ℝ 1 f) (cf : HasCompactSupport f) (e : E) :
    ∫ x, fderiv ℝ f x e ∂stdGaussian E = ∫ x, ⟪x, e⟫ * f x ∂stdGaussian E := by
  refine (GaussIBP.gauss_ibp (hf.differentiable (by simp)) e (hf.continuous.integrable_of_hasCompactSupport cf) ?_ ?_).symm
  · exact (by fun_prop : Continuous fun x : E => ⟪x, e⟫ * f x).integrable_of_hasCompactSupport cf.mul_left
  · exact ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport (cf.fderiv_apply ℝ e)

/-- Integration by parts for a normal variable with the mean `m` and the variance `v`. -/
theorem real_parts {m v : ℝ} (v0 : 0 < v) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (cg : HasCompactSupport g) :
    ∫ t, fderiv ℝ g t 1 ∂gaussianReal m v.toNNReal = ∫ t, (t - m) / v * g t ∂gaussianReal m v.toNNReal := by
  have s0 : 0 < √v := sqrt_pos.2 v0
  have law : gaussianReal m v.toNNReal = (stdGaussian ℝ).map fun t => m + √v * t := by
    change _ = (stdGaussian ℝ).map ((m + ·) ∘ (√v * ·))
    rw [CoordNoise.std_real, ← Measure.map_map (g := (m + ·)) (f := (√v * ·)) (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · ring
    · ext; simp [sq_sqrt v0.le, v0.le]
  have hj : ∀ t, HasFDerivAt (fun t : ℝ => m + √v * t) (√v • ContinuousLinearMap.id ℝ ℝ) t := fun t =>
    ((hasFDerivAt_id t).const_mul √v).const_add m
  obtain ⟨h1, h2, h3⟩ := slice hg cg (j := fun t : ℝ => m + √v * t) (by fun_prop) hj (r := fun t => (t - m) / √v) (by fun_prop)
    (fun t => by field_simp; ring)
  have p := parts_slice h1 h2 1
  have k := (hg.continuous_fderiv (by simp)).clm_apply (continuous_const (y := (1 : ℝ)))
  have kg := hg.continuous
  rw [law, integral_map (by fun_prop) k.aestronglyMeasurable, integral_map (by fun_prop) (by fun_prop : Continuous _).aestronglyMeasurable]
  have e1 : ∀ t : ℝ, fderiv ℝ g (m + √v * t) 1 = (√v)⁻¹ * fderiv ℝ (fun t => g (m + √v * t)) t 1 := fun t => by
    rw [h3, _root_.smul_apply, map_smul, smul_eq_mul, inv_mul_cancel_left₀ s0.ne']; rfl
  simp only [e1]
  rw [integral_const_mul, p, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have i1 : ⟪t, (1 : ℝ)⟫ = t := by simp
  have i2 : √v * t / v = (√v)⁻¹ * t := by field_simp; rw [sq_sqrt v0.le]; ring
  simp only [i1, add_sub_cancel_left, i2, mul_assoc]

/-- Integration by parts in the direction `w` holds for the law `ρ` with the factor `a`, for all test functions. -/
def Parts {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] (ρ : Measure W) (w : W) (a : W → ℝ) : Prop :=
  ∀ g : W → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∫ y, fderiv ℝ g y w ∂ρ = ∫ y, a y * g y ∂ρ

section product

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  {ν : Measure X} {ρ : Measure W} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

theorem int_fderiv {μ : Measure W} [IsProbabilityMeasure μ] {g : W → ℝ} (hg : ContDiff ℝ 1 g) (cg : HasCompactSupport g) (w : W) :
    Integrable (fun z => fderiv ℝ g z w) μ :=
  ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport (cg.fderiv_apply ℝ w)

theorem int_mul {μ : Measure W} [IsProbabilityMeasure μ] {g a : W → ℝ} (hg : Continuous g) (cg : HasCompactSupport g) (ka : Continuous a) :
    Integrable (fun z => a z * g z) μ := (ka.mul hg).integrable_of_hasCompactSupport cg.mul_left

theorem Parts.fst {w : X} {a : X → ℝ} (h : Parts ν w a) (ka : Continuous a) : Parts (ν.prod ρ) (w, 0) fun z => a z.1 := fun g hg cg => by
  refine (integral_prod_symm _ (int_fderiv hg cg _)).trans (.trans ?_ (integral_prod_symm _ (int_mul hg.continuous cg (by fun_prop))).symm)
  refine integral_congr_ae (.of_forall fun y => ?_)
  obtain ⟨h1, h2, h3⟩ := slice hg cg (contDiff_prodMk_left y) (fun x => hasFDerivAt_prodMk_left x y) continuous_fst fun x => rfl
  exact (integral_congr_ae (.of_forall fun x => (h3 x w).symm)).trans (h _ h1 h2)

theorem Parts.snd {w : W} {a : W → ℝ} (h : Parts ρ w a) (ka : Continuous a) : Parts (ν.prod ρ) (0, w) fun z => a z.2 := fun g hg cg => by
  refine (integral_prod _ (int_fderiv hg cg _)).trans (.trans ?_ (integral_prod _ (int_mul hg.continuous cg (by fun_prop))).symm)
  refine integral_congr_ae (.of_forall fun x => ?_)
  obtain ⟨h1, h2, h3⟩ := slice hg cg (contDiff_prodMk_right x) (fun y => hasFDerivAt_prodMk_right x y) continuous_snd fun x => rfl
  exact (integral_congr_ae (.of_forall fun y => (h3 y w).symm)).trans (h _ h1 h2)

/-- The rule with a smooth weight `c`, whose derivative in the direction `w` is `c'`. -/
theorem Parts.weight {w : W} {a : W → ℝ} (h : Parts ρ w a) (ka : Continuous a) {f c c' : W → ℝ} (hf : ContDiff ℝ 1 f) (cf : HasCompactSupport f)
    (hc : ContDiff ℝ 1 c) (kc : Continuous c') (e : ∀ z, fderiv ℝ c z w = c' z) :
    ∫ z, c z * fderiv ℝ f z w ∂ρ = ∫ z, (a z * c z - c' z) * f z ∂ρ := by
  have p := h (fun z => c z * f z) (hc.mul hf) cf.mul_left
  have d : ∀ z, fderiv ℝ (fun z => c z * f z) z w = c z * fderiv ℝ f z w + c' z * f z := fun z => by
    refine (DFunLike.congr_fun ((hc.differentiable (by simp) z).hasFDerivAt.mul (hf.differentiable (by simp) z).hasFDerivAt).fderiv w).trans ?_
    simp [e]; ring
  have i1 : Integrable (fun z => c z * fderiv ℝ f z w) ρ :=
    int_mul ((hf.continuous_fderiv (by simp)).clm_apply continuous_const) (cf.fderiv_apply ℝ w) hc.continuous
  have i2 : Integrable (fun z => c' z * f z) ρ := int_mul hf.continuous cf kc
  have i3 : Integrable (fun z => a z * (c z * f z)) ρ := int_mul (hc.continuous.mul hf.continuous) cf.mul_left ka
  simp only [d] at p
  rw [integral_add i1 i2] at p
  rw [eq_sub_of_add_eq p, ← integral_sub i3 i2]
  exact integral_congr_ae (.of_forall fun z => by ring)

end product

/-! ### The stationary law -/

variable (E) in
/-- The law `N(0, I) ⊗ N(0, I) ⊗ N(γ, 1/(Q D))` of the position, the momentum and the friction. -/
noncomputable def law (Q γ : ℝ) : Measure (E × E × ℝ) :=
  (stdGaussian E).prod ((stdGaussian E).prod (gaussianReal γ (1 / (Q * Module.finrank ℝ E)).toNNReal))

instance (Q γ : ℝ) : IsProbabilityMeasure (law E Q γ) := by unfold law; infer_instance

theorem cube {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [IsGaussian μ] : Integrable (fun x : F => ‖x‖ ^ 3) μ := by
  simpa using (IsGaussian.memLp_id μ (3 : ℕ) (by simp)).integrable_norm_pow (by norm_num)

theorem moments (Q γ : ℝ) : Integrable (fun z => ‖z‖ ^ 3) (law E Q γ) := by
  have i1 := (cube (stdGaussian E)).comp_fst ((stdGaussian E).prod (gaussianReal γ (1 / (Q * Module.finrank ℝ E)).toNNReal))
  have i2 := ((cube (stdGaussian E)).comp_fst (gaussianReal γ (1 / (Q * Module.finrank ℝ E)).toNNReal)).comp_snd (stdGaussian E)
  have i3 := ((cube (gaussianReal γ (1 / (Q * Module.finrank ℝ E)).toNNReal)).comp_snd (stdGaussian E)).comp_snd (stdGaussian E)
  refine ((i1.add i2).add i3).mono' (by fun_prop) (.of_forall fun z => ?_)
  have a1 := norm_nonneg z.1
  have a2 := norm_nonneg z.2.1
  have a3 := norm_nonneg z.2.2
  rw [norm_pow, norm_norm]
  change max ‖z.1‖ (max ‖z.2.1‖ ‖z.2.2‖) ^ 3 ≤ ‖z.1‖ ^ 3 + ‖z.2.1‖ ^ 3 + ‖z.2.2‖ ^ 3
  rcases max_choice ‖z.1‖ (max ‖z.2.1‖ ‖z.2.2‖) with e | e <;> rw [e]
  · linarith [pow_nonneg a2 3, pow_nonneg a3 3]
  · rcases max_choice ‖z.2.1‖ ‖z.2.2‖ with e | e <;> rw [e]
    · linarith [pow_nonneg a1 3, pow_nonneg a3 3]
    · linarith [pow_nonneg a1 3, pow_nonneg a2 3]

theorem integral_five {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {u₁ u₂ u₃ u₄ u₅ : Ω → ℝ} (h₁ : Integrable u₁ P) (h₂ : Integrable u₂ P)
    (h₃ : Integrable u₃ P) (h₄ : Integrable u₄ P) (h₅ : Integrable u₅ P) (γ : ℝ) : Integrable (fun w => u₁ w - u₂ w + (u₃ w + γ * (u₄ w - u₅ w))) P ∧
      ∫ w, (u₁ w - u₂ w + (u₃ w + γ * (u₄ w - u₅ w))) ∂P = ∫ w, u₁ w ∂P - ∫ w, u₂ w ∂P + (∫ w, u₃ w ∂P + γ * (∫ w, u₄ w ∂P - ∫ w, u₅ w ∂P)) := by
  have i : Integrable (fun w => γ * (u₄ w - u₅ w)) P := (h₄.sub h₅).const_mul γ
  refine ⟨(h₁.sub h₂).add (h₃.add i), ?_⟩
  rw [← integral_sub h₄ h₅, ← integral_const_mul, ← integral_sub h₁ h₂, ← integral_add h₃ i]
  exact integral_add (h₁.sub h₂) (h₃.add i)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The drift in the coordinates of the basis. -/
theorem drift_sum {ι : Type*} [Fintype ι] (Q : ℝ) (b : OrthonormalBasis ι ℝ E) (z : E × E × ℝ) :
    drift Q z = ∑ i, (lp (b i) z • ((b i, 0, 0) : E × E × ℝ) + (-lx (b i) z - lf z * lp (b i) z) • push (b i)) +
      ((‖z.2.1‖ ^ 2 / Module.finrank ℝ E - 1) / Q) • ((0, 0, 1) : E × E × ℝ) := by
  have h : ∀ x : E, ∑ i, ⟪b i, x⟫ • b i = x := fun x => by simpa [b.repr_apply_apply] using b.sum_repr x
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [drift, push, Prod.fst_sum, lp_apply, h]
  · simp [drift, push, Prod.fst_sum, Prod.snd_sum, lp_apply, lx_apply, lf_apply, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, h]
  · simp [drift, push, Prod.snd_sum]

/-- **Equal shares have an explicit stationary law.** With the noise `γ` in every direction, `N(0, I) ⊗ N(0, I) ⊗ N(γ, 1/(Q D))` is stationary for SGNHT on
the target `N(0, I)`. -/
theorem stationary {ι : Type*} [Fintype ι] {Q : ℝ} (hQ : 0 < Q) (γ : ℝ) (hD : 0 < Module.finrank ℝ E) (b : OrthonormalBasis ι ℝ E) :
    Stationary (drift Q) (fun i => push (b i)) (fun _ => γ) (law E Q γ) := by
  intro f hf cf
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hD
  have f1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have kf := f1.continuous_fderiv (by simp)
  have P0 : ∀ e : E, Parts (stdGaussian E) e fun x => ⟪x, e⟫ := fun e g hg cg => parts_slice hg cg e
  have Px : ∀ e : E, Parts (law E Q γ) (e, 0) fun z => ⟪z.1, e⟫ := fun e => (P0 e).fst (by fun_prop)
  have Pp : ∀ e : E, Parts (law E Q γ) (push e) fun z => ⟪z.2.1, e⟫ := fun e => ((P0 e).fst (by fun_prop)).snd (by fun_prop)
  have Pf : Parts (law E Q γ) (0, 0, 1) fun z => (z.2.2 - γ) / (1 / (Q * Module.finrank ℝ E)) :=
    ((show Parts (gaussianReal γ (1 / (Q * Module.finrank ℝ E)).toNNReal) 1 fun t => (t - γ) / (1 / (Q * Module.finrank ℝ E)) from
      fun g hg cg => real_parts (by positivity) hg cg).snd (by fun_prop)).snd (by fun_prop)
  have nat : ∀ (c : E × E × ℝ →L[ℝ] ℝ) z w, fderiv ℝ c z w = c w := fun c z w => by rw [c.fderiv]
  have W1 : ∀ i, ∫ z, lp (b i) z * fderiv ℝ f z (b i, 0, 0) ∂law E Q γ = ∫ z, (⟪z.1, b i⟫ * lp (b i) z - 0) * f z ∂law E Q γ := fun i =>
    (Px (b i)).weight (by fun_prop) f1 cf (lp (b i)).contDiff continuous_const fun z => by rw [nat]; simp [lp_apply]
  have W2 : ∀ i, ∫ z, lx (b i) z * fderiv ℝ f z (push (b i)) ∂law E Q γ = ∫ z, (⟪z.2.1, b i⟫ * lx (b i) z - 0) * f z ∂law E Q γ := fun i =>
    (Pp (b i)).weight (by fun_prop) f1 cf (lx (b i)).contDiff continuous_const fun z => by rw [nat]; simp [lx_apply, push]
  have W3 : ∀ i, ∫ z, fderiv ℝ (fun y => fderiv ℝ f y (push (b i))) z (push (b i)) ∂law E Q γ =
      ∫ z, ⟪z.2.1, b i⟫ * fderiv ℝ f z (push (b i)) ∂law E Q γ := fun i =>
    Pp (b i) _ ((hf.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const) (cf.fderiv_apply ℝ _)
  have W4 : ∀ i, ∫ z, (γ - lf z) * lp (b i) z * fderiv ℝ f z (push (b i)) ∂law E Q γ =
      ∫ z, (⟪z.2.1, b i⟫ * ((γ - lf z) * lp (b i) z) - (γ - lf z)) * f z ∂law E Q γ := fun i =>
    (Pp (b i)).weight (by fun_prop) f1 cf ((contDiff_const.sub lf.contDiff).mul (lp (b i)).contDiff) (by fun_prop) fun z => by
      refine (DFunLike.congr_fun ((lf.hasFDerivAt.const_sub γ).mul (lp (b i)).hasFDerivAt).fderiv (push (b i))).trans ?_
      simp [lp_apply, lf_apply, push]
  have W5 : ∫ z : E × E × ℝ, (‖z.2.1‖ ^ 2 / Module.finrank ℝ E - 1) / Q * fderiv ℝ f z (0, 0, 1) ∂law E Q γ =
      ∫ z, ((z.2.2 - γ) / (1 / (Q * Module.finrank ℝ E)) * ((‖z.2.1‖ ^ 2 / Module.finrank ℝ E - 1) / Q) - 0) * f z ∂law E Q γ := by
    have cn : ContDiff ℝ 1 fun z : E × E × ℝ => (‖z.2.1‖ ^ 2 / Module.finrank ℝ E - 1) / Q := by
      have : ContDiff ℝ 1 fun z : E × E × ℝ => ‖z.2.1‖ ^ 2 := (contDiff_fst.comp contDiff_snd).norm_sq ℝ
      fun_prop
    refine Pf.weight (by fun_prop) f1 cf cn continuous_const fun z => ?_
    rw [← (cn.differentiable (by simp) z).lineDeriv_eq_fderiv, lineDeriv]
    simp
  have iA : ∀ (c : E × E × ℝ → ℝ) w, Continuous c → Integrable (fun z => c z * fderiv ℝ f z w) (law E Q γ) := fun c w kc =>
    int_mul (kf.clm_apply continuous_const) (cf.fderiv_apply ℝ w) kc
  have iS : ∀ i, Integrable (fun z => fderiv ℝ (fun y => fderiv ℝ f y (push (b i))) z (push (b i))) (law E Q γ) := fun i =>
    int_fderiv ((hf.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const) (cf.fderiv_apply ℝ _) _
  have i1 := fun i => iA (lp (b i)) (b i, 0, 0) (by fun_prop)
  have i2 := fun i => iA (lx (b i)) (push (b i)) (by fun_prop)
  have i3 := fun i => iA (fun z => (γ - lf z) * lp (b i) z) (push (b i)) (by fun_prop)
  have i4 := fun i => iA (lp (b i)) (push (b i)) (by fun_prop)
  have i5 := iA (fun z => (‖z.2.1‖ ^ 2 / Module.finrank ℝ E - 1) / Q) (0, 0, 1) (by fun_prop)
  -- the generator as a sum of terms that can be integrated by parts
  have e : ∀ z, generator (drift Q) (fun i => push (b i)) (fun _ => γ) f z =
      ∑ i, (lp (b i) z * fderiv ℝ f z (b i, 0, 0) - lx (b i) z * fderiv ℝ f z (push (b i)) +
        ((γ - lf z) * lp (b i) z * fderiv ℝ f z (push (b i)) +
          γ * (fderiv ℝ (fun y => fderiv ℝ f y (push (b i))) z (push (b i)) - lp (b i) z * fderiv ℝ f z (push (b i))))) +
      (‖z.2.1‖ ^ 2 / Module.finrank ℝ E - 1) / Q * fderiv ℝ f z (0, 0, 1) := fun z => by
    rw [generator, drift_sum Q b z, map_add, _root_.map_sum, map_smul, smul_eq_mul, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have t := fun i => integral_five (i1 i) (i2 i) (i3 i) (iS i) (i4 i) γ
  have one : ∀ i, ∫ z, (lp (b i) z * fderiv ℝ f z (b i, 0, 0) - lx (b i) z * fderiv ℝ f z (push (b i)) +
        ((γ - lf z) * lp (b i) z * fderiv ℝ f z (push (b i)) +
          γ * (fderiv ℝ (fun y => fderiv ℝ f y (push (b i))) z (push (b i)) - lp (b i) z * fderiv ℝ f z (push (b i))))) ∂law E Q γ =
      ∫ z, (γ - lf z) * (lp (b i) z ^ 2 - 1) * f z ∂law E Q γ := fun i => by
    have j : ∫ z, fderiv ℝ (fun y => fderiv ℝ f y (push (b i))) z (push (b i)) ∂law E Q γ = ∫ z, lp (b i) z * fderiv ℝ f z (push (b i)) ∂law E Q γ := by
      rw [W3]; exact integral_congr_ae (.of_forall fun z => by simp only [lp_apply, real_inner_comm])
    have j2 : ∫ z, lp (b i) z * fderiv ℝ f z (b i, 0, 0) ∂law E Q γ = ∫ z, lx (b i) z * fderiv ℝ f z (push (b i)) ∂law E Q γ := by
      rw [W1, W2]; exact integral_congr_ae (.of_forall fun z => by simp only [lp_apply, lx_apply, real_inner_comm]; ring)
    rw [(t i).2, j, j2, sub_self, sub_self, mul_zero, add_zero, zero_add, W4]
    exact integral_congr_ae (.of_forall fun z => by simp only [lp_apply, real_inner_comm]; ring)
  have i6 : ∀ i, Integrable (fun z => (γ - lf z) * (lp (b i) z ^ 2 - 1) * f z) (law E Q γ) := fun i => int_mul hf.continuous cf (by fun_prop)
  simp only [e]
  rw [integral_add (integrable_finsetSum _ fun i _ => (t i).1) i5, integral_finsetSum _ fun i _ => (t i).1, W5]
  simp only [one]
  rw [← integral_finsetSum _ fun i _ => i6 i, ← integral_add (integrable_finsetSum _ fun i _ => i6 i) (int_mul hf.continuous cf (by fun_prop))]
  refine (integral_congr_ae (.of_forall fun z => ?_)).trans (integral_zero _ _)
  have h := b.sum_sq_norm_inner_right z.2.1
  simp only [norm_eq_abs, sq_abs] at h
  simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, lp_apply, lf_apply, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ← Module.finrank_eq_card_basis b.toBasis]
  field_simp
  ring

/-- The conditions of `ScalarThermostats.temperatures` hold for this law. -/
example {ι : Type*} [Fintype ι] {Q γr γn : ℝ} (hQ : 0 < Q) (hγ : 0 < γr + γn) (hD : 0 < Module.finrank ℝ E) (b : OrthonormalBasis ι ℝ E) :=
  temperatures (C := fun _ => 1) hQ.ne' hγ hD b (by simp [Module.finrank_eq_card_basis b.toBasis])
    (by simpa only [mul_one] using stationary hQ (γr + γn) hD b) (moments Q (γr + γn))

end RTS.EqualShares
