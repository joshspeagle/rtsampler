import RTS.Accuracy.TwoSided.TwoSidedEveryFriction

/-!
# The velocity gradient of the solution of the Poisson equation with a better constant (paper: `prop:bias-size`)

Let `gen φ = f - c` with `f` a function of the position, `Hess L ≥ η`, and let `lam` be a Poincaré constant of the target `π`. With
`C² = (1 + max (γ² - η) 0 / lam) / γ²`:
* `field_le`: `γ² E_π |∇u|² + E_π |∇²u|² ≤ γ² C² E_π (Λu)²` for every `u` in the class.
* `main`: `E |∇_v φ|² ≤ C² Var_π f`, and `E φ² ≤ (1 + γ² C²) C² Var_π f` if `E φ = 0`. The mean `r(x)` of `φ` over the velocity satisfies
  `|E_π [r Λu]| ≤ (E |∇_v φ|²)^(1/2) (γ² E_π |∇u|² + E_π |∇²u|²)^(1/2)` by `DuoBound.high_bound`, and duality bounds its variance.
* `space_grad` is the same on the whole space, and `space_low` has `C = max (1 / γ) (1 / √m)` for `Hess L ≥ m > 0`.
* `Cd_le`: the constant is at most the constant `HypoGrad.Cg`, where `2` stands in the place of `1` and `2 η` in the place of `η`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.DuoConst

open DerivNorm StepExpansion CurveTaylor RandomStep KineticRefresh StepSplitting BiasTerm BiasFormula ExplGrad GrowExpand
  HypoBoch HypoGrad ExplThird ExplNoise DuoForm DuoBound
open ChainBounds (Force)
open ChainGenerator (gauss_second gen)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : E × E → ℝ} {Γ : Set E}
  {Cv γ : ℝ} {s : E → E} {H : E → E →L[ℝ] E}

section main
variable [MeasurableSpace E] [BorelSpace E] {pr : Measure E}

/-- **The norm of the field `γ ∇u + ∇²u v`** is bounded by the norm of `Λu`. -/
theorem field_le (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (hs : ∀ x, HasFDerivAt s (-(H x)) x) (cs : ContDiff ℝ ∞ s) {η lam : ℝ} (lo : ∀ x w, η * ‖w‖ ^ 2 ≤ ⟪H x w, w⟫) (l0 : 0 < lam)
    (pc : ∀ g : E → ℝ, Test V Γ (fun z : E × E => g z.1) →
      ∫ x, (g x - ∫ y, g y ∂pr) ^ 2 ∂pr ≤ lam⁻¹ * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂pr) {u : E → ℝ}
    (t : Test V Γ fun z : E × E => u z.1) (γ : ℝ) :
    γ ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂pr + ∫ x, hs2 u x ∂pr ≤
      (1 + max (γ ^ 2 - η) 0 / lam) * ∫ x, OverStep.gen s u x ^ 2 ∂pr := by
  have k1 := boch_low Q P scs ps hs cs lo t
  have k2 := grad_le Q P scs ps l0 pc t
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂pr := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∫ x, OverStep.gen s u x ^ 2 ∂pr := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; exact integral_nonneg fun _ => by positivity
  rw [← hA, ← hB] at k1 k2
  rw [← hA, ← hB]
  have m1 : (γ ^ 2 - η) * A ≤ max (γ ^ 2 - η) 0 * (lam⁻¹ * B) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) A0).trans (mul_le_mul_of_nonneg_left k2 (le_max_right _ _))
  calc _ ≤ B + max (γ ^ 2 - η) 0 * (lam⁻¹ * B) := by linarith
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- **The mean over the velocity** is square integrable, and it loses at most `E |∇_v φ|²` of the second moment. -/
theorem vel_mean (Q : Quad V Cv) (P : Prd V Γ s pr) {φ : E × E → ℝ} (h : Test V Γ φ) : ∃ r : E → ℝ, MemLp r 2 pr ∧
    ∫ z, φ z ^ 2 ∂pr.prod (stdGaussian E) ≤ ∫ x, r x ^ 2 ∂pr + ∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E) ∧
    ∀ g : E → ℝ, SC V (fun z : E × E => g z.1) → ∫ z, φ z * g z.1 ∂pr.prod (stdGaussian E) = ∫ x, r x * g x ∂pr := by
  have := P.prob
  have V0 := Q.nonneg
  obtain ⟨r, hr⟩ : ∃ r : E → ℝ, ∀ x, r x = ∫ v, φ (x, v) ∂stdGaussian E := ⟨_, fun _ => rfl⟩
  have iφ2 : Integrable (fun z => φ z ^ 2) (pr.prod (stdGaussian E)) := P.int _ (test_sq V0 h).1
  have mx : ∀ x, MemLp (fun v => φ (x, v)) 2 (stdGaussian E) := fun x =>
    mem1 quadN gauss_prd (F := fun v => φ (x, v)) (SC_slice Q h.1 x)
  have cx : ∀ x, ∫ v, (φ (x, v) - r x) ^ 2 ∂stdGaussian E = ∫ v, φ (x, v) ^ 2 ∂stdGaussian E - r x ^ 2 := fun x => by
    have := center (mx x); rwa [← hr] at this
  have mr : StronglyMeasurable r := by
    have := h.1.1.continuous.stronglyMeasurable.integral_prod_right' (ν := stdGaussian E)
    exact cast (congrArg StronglyMeasurable (funext fun x => (hr x).symm)) this
  have i2 : Integrable (fun x => ∫ v, φ (x, v) ^ 2 ∂stdGaussian E) pr := iφ2.integral_prod_left
  have ir2 : Integrable (fun x => r x ^ 2) pr := by
    refine i2.mono' (mr.pow 2).aestronglyMeasurable (.of_forall fun x => ?_)
    have a : 0 ≤ ∫ v, (φ (x, v) - r x) ^ 2 ∂stdGaussian E := integral_nonneg fun v => sq_nonneg _
    rw [cx] at a
    rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith
  refine ⟨r, (memLp_two_iff_integrable_sq mr.aestronglyMeasurable).mpr ir2, ?_, fun g hg => ?_⟩
  · have igv : Integrable (fun z => ‖gv φ z‖ ^ 2) (pr.prod (stdGaussian E)) := P.int _ (SC_normsq V0 (SC_gv V0 h.1))
    have k : ∫ x, (∫ v, φ (x, v) ^ 2 ∂stdGaussian E - r x ^ 2) ∂pr ≤ ∫ x, ∫ v, ‖gv φ (x, v)‖ ^ 2 ∂stdGaussian E ∂pr :=
      integral_mono (i2.sub ir2) igv.integral_prod_left fun x => by
        have := gauss_poinc Q h.1 x; simp only [← hr, cx] at this; exact this
    rw [integral_sub i2 ir2, ← integral_prod _ iφ2, ← integral_prod _ igv] at k
    linarith
  · rw [integral_prod _ (P.int _ (SC_mul V0 h.1 hg))]; simp only [integral_mul_const, hr]

/-- **The velocity gradient and the norm of a solution** at every friction, with `K = 1 + max (γ² - η) 0 / lam`. -/
theorem main (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (hs : ∀ x, HasFDerivAt s (-(H x)) x) (cs : ContDiff ℝ ∞ s) (sol : Solv V Γ s pr) {η lam : ℝ}
    (lo : ∀ x w, η * ‖w‖ ^ 2 ≤ ⟪H x w, w⟫) (l0 : 0 < lam)
    (pc : ∀ g : E → ℝ, Test V Γ (fun z : E × E => g z.1) →
      ∫ x, (g x - ∫ y, g y ∂pr) ^ 2 ∂pr ≤ lam⁻¹ * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂pr) {φ : E × E → ℝ} (h : Test V Γ φ)
    {f : E → ℝ} {c : ℝ} (e : ∀ z, gen s γ φ z = f z.1 - c) :
    γ ^ 2 * ∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E) ≤
        (1 + max (γ ^ 2 - η) 0 / lam) * ∫ x, (f x - ∫ y, f y ∂pr) ^ 2 ∂pr ∧
      (∫ z, φ z ∂pr.prod (stdGaussian E) = 0 → ∫ z, φ z ^ 2 ∂pr.prod (stdGaussian E) ≤
        (1 + (1 + max (γ ^ 2 - η) 0 / lam)) * ∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) := by
  have := P.prob
  have V0 := Q.nonneg
  obtain ⟨r, mr, r2, rg⟩ := vel_mean Q P h
  obtain ⟨K, hK⟩ : ∃ K, K = 1 + max (γ ^ 2 - η) 0 / lam := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; have := le_max_right (γ ^ 2 - η) 0; positivity
  have A0 : 0 ≤ A := by rw [hA]; exact integral_nonneg fun _ => by positivity
  -- the variance of the mean over the velocity
  have key : √(∫ x, (r x - ∫ y, r y ∂pr) ^ 2 ∂pr) ≤ √(A * K) := by
    refine dual_bound P sol mr (sqrt_nonneg _) fun u t => ?_
    have a := high_bound Q P scs ps h e t
    rw [rg _ (test_L Q scs ps t).1, ← hA] at a
    rw [← sqrt_mul (by positivity)]
    refine abs_le_sqrt (a.trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ A0
    rw [hK]; exact field_le Q P scs ps hs cs lo l0 pc t γ
  obtain ⟨R, hR⟩ : ∃ R, R = ∫ x, (r x - ∫ y, r y ∂pr) ^ 2 ∂pr := ⟨_, rfl⟩
  rw [← hR] at key
  have kR : R ≤ A * K := (sqrt_le_sqrt_iff (by positivity)).mp key
  rw [← hK, ← hA]
  constructor
  · -- the energy identity
    have tf : SC V fun z : E × E => f z.1 := by
      have := (test_gen Q scs ps h γ).1.add (SC.const V0 c)
      refine cast (congrArg (SC V) (funext fun z => ?_)) this
      rw [e]; ring
    have mf := mem1 Q P tf
    have cf : ∫ y, f y ∂pr = c := by
      have m := mean_gen Q P scs h γ
      simp only [e] at m
      rw [mean_fst P fun x => f x - c, integral_sub (int1 P tf) (integrable_const _)] at m
      simp only [integral_const, probReal_univ, one_smul] at m; linarith
    have tc : SC V fun z : E × E => f z.1 - c := cast (congrArg (SC V) (funext e)) (test_gen Q scs ps h γ).1
    have en := energy Q P scs ps h e
    rw [rg (fun x => f x - c) tc, ← hA] at en
    have a1 : ∫ x, r x * (f x - c) ∂pr = ∫ x, (r x - ∫ y, r y ∂pr) * (f x - c) ∂pr := by
      have i5 : Integrable (fun x => r x * (f x - c)) pr := mr.integrable_mul (mem_center mf c)
      have i6 : Integrable (fun x => (∫ y, r y ∂pr) * (f x - c)) pr :=
        ((mem_center mf c).integrable (by norm_num)).const_mul _
      simp only [sub_mul]
      rw [integral_sub i5 i6, integral_const_mul, integral_sub (int1 P tf) (integrable_const _), cf]
      simp
    obtain ⟨-, k⟩ := GapSmall.cs (mem_center mr (∫ y, r y ∂pr)) (mem_center mf c)
    rw [cf]
    obtain ⟨F, hF⟩ : ∃ F, F = ∫ x, (f x - c) ^ 2 ∂pr := ⟨_, rfl⟩
    have F0 : 0 ≤ F := by rw [hF]; exact integral_nonneg fun _ => sq_nonneg _
    have R0 : 0 ≤ R := by rw [hR]; exact integral_nonneg fun _ => sq_nonneg _
    rw [← hR, ← hF, ← a1, en] at k
    rw [← hF]
    have k1 : (γ * A) ^ 2 ≤ R * F := by
      have := pow_le_pow_left₀ (abs_nonneg _) k 2
      rwa [sq_abs, mul_pow, sq_sqrt R0, sq_sqrt F0, neg_sq] at this
    have k2 : R * F ≤ A * K * F := by gcongr
    rcases A0.eq_or_lt with a | a
    · rw [← a, mul_zero]; positivity
    · have : A * (γ ^ 2 * A) ≤ A * (K * F) := by nlinarith
      exact le_of_mul_le_mul_left this a
  · intro z0
    have rz : ∫ y, r y ∂pr = 0 := by
      have := rg (fun _ => 1) (SC.const V0 1); simp only [mul_one] at this; rw [← this, z0]
    have e1 : R = ∫ x, r x ^ 2 ∂pr := by rw [hR, rz]; simp only [sub_zero]
    rw [← e1, ← hA] at r2
    linarith

end main

/-! ### The constant -/

/-- The constant `C_γ` of the paper, `C_γ² = (1 + max (γ² - η) 0 / lam) / γ²`. -/
noncomputable def Cd (η lam γ : ℝ) : ℝ := √(1 + max (γ ^ 2 - η) 0 / lam) / γ

theorem Cd_sq {η lam γ : ℝ} (l0 : 0 < lam) : Cd η lam γ ^ 2 = (1 + max (γ ^ 2 - η) 0 / lam) / γ ^ 2 := by
  have := le_max_right (γ ^ 2 - η) 0
  rw [Cd, div_pow, sq_sqrt (by positivity)]

theorem Cd_pos {η lam γ : ℝ} (l0 : 0 < lam) (γ0 : 0 < γ) : 0 < Cd η lam γ := by
  have := le_max_right (γ ^ 2 - η) 0
  exact div_pos (sqrt_pos.mpr (by positivity)) γ0

/-- For `η = lam = m` the constant is `max (1 / γ) (1 / √m)`. -/
theorem Cd_low {m γ : ℝ} (m0 : 0 < m) (γ0 : 0 < γ) : Cd m m γ = max (1 / γ) (1 / √m) := by
  rcases le_total m (γ ^ 2) with a | a
  · have e : √(1 + max (γ ^ 2 - m) 0 / m) = γ / √m := by
      rw [max_eq_left (by linarith), show 1 + (γ ^ 2 - m) / m = (γ / √m) ^ 2 by rw [div_pow, sq_sqrt m0.le]; field_simp; ring]
      exact sqrt_sq (by positivity)
    have k : 1 / γ ≤ 1 / √m := one_div_le_one_div_of_le (sqrt_pos.mpr m0) (sqrt_le_iff.mpr ⟨γ0.le, a⟩)
    rw [Cd, e, max_eq_right k]; field_simp
  · have k : 1 / √m ≤ 1 / γ := one_div_le_one_div_of_le γ0 (le_sqrt_of_sq_le a)
    rw [Cd, max_eq_right (by linarith : γ ^ 2 - m ≤ 0), max_eq_left k]; simp

/-- The constant is at most `HypoGrad.Cg` when the Poincaré constant is at least the lower bound of the Hessian. -/
theorem Cd_le {η lam γ : ℝ} (l0 : 0 < lam) (hl : η ≤ lam) (γ0 : 0 < γ) : Cd η lam γ ≤ Cg η lam γ := by
  refine div_le_div_of_nonneg_right (sqrt_le_sqrt ?_) γ0.le
  have a : max (γ ^ 2 - η) 0 ≤ max (γ ^ 2 - 2 * η) 0 + lam :=
    max_le (by linarith [le_max_left (γ ^ 2 - 2 * η) 0]) (by linarith [le_max_right (γ ^ 2 - 2 * η) 0])
  calc 1 + max (γ ^ 2 - η) 0 / lam ≤ 1 + (max (γ ^ 2 - 2 * η) 0 + lam) / lam := by gcongr
    _ = _ := by field_simp; ring

/-! ### The whole space -/

section space
variable [MeasurableSpace E] [BorelSpace E] {U : E → ℝ} {S : ℕ → ℝ} {η lam m α ζ : ℝ}

/-- **The velocity gradient and the norm of a solution on the whole space**, at every friction `γ > 0`. The hypotheses on the
target are `Hess L ≥ η` and the Poincaré inequality with the constant `lam` for functions of the class. -/
theorem space_grad (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (lo : ∀ x w, η * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) (l0 : 0 < lam)
    (pc : ∀ g : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => g z.1) →
      ∫ x, (g x - ∫ y, g y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) ≤
        (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂volume.tilted fun x => -U x) / lam)
    (γ0 : 0 < γ) {φ : E × E → ℝ} (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) {f : E → ℝ} {c : ℝ}
    (e : ∀ z, gen s γ φ z = f z.1 - c) :
    ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤
        Cd η lam γ ^ 2 * ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) ∧
      (∫ z, φ z ∂(volume.tilted fun x => -U x).prod (stdGaussian E) = 0 →
        ∫ z, φ z ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤ (1 + γ ^ 2 * Cd η lam γ ^ 2) * Cd η lam γ ^ 2 *
          ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x)) := by
  have P := GrowTheorem.prd_space one_pos hU gr hs α0 inw
  obtain ⟨a, b⟩ := main (H := fun x => -fderiv ℝ s x) quadN P (scs_space hs)
    (fun g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero])
    (fun x => by rw [neg_neg]; exact (hs.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt) hs.smooth
    (solv_space hU gr hs α0 inw) (fun x w => by simpa using lo x w) l0
    (fun g hg => (pc g hg).trans_eq (by rw [div_eq_inv_mul])) h e
  have e1 : γ ^ 2 * Cd η lam γ ^ 2 = 1 + max (γ ^ 2 - η) 0 / lam := by rw [Cd_sq l0]; field_simp
  rw [← e1] at a b
  have a1 : ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤
      Cd η lam γ ^ 2 * ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) := by
    rw [mul_assoc] at a; exact le_of_mul_le_mul_left a (by positivity)
  refine ⟨a1, fun z => (b z).trans ?_⟩
  rw [mul_assoc (1 + γ ^ 2 * Cd η lam γ ^ 2)]
  exact mul_le_mul_of_nonneg_left a1 (by positivity)

/-- **The bounds for `Hess L ≥ m > 0`** at every friction `γ > 0`, with the constant `max (1 / γ) (1 / √m)`. -/
theorem space_low (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (m0 : 0 < m)
    (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) (γ0 : 0 < γ) {φ : E × E → ℝ}
    (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) {f : E → ℝ} {c : ℝ} (e : ∀ z, gen s γ φ z = f z.1 - c) :
    ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤
        max (1 / γ) (1 / √m) ^ 2 * ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) ∧
      (∫ z, φ z ∂(volume.tilted fun x => -U x).prod (stdGaussian E) = 0 →
        ∫ z, φ z ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤
          (1 + γ ^ 2 * max (1 / γ) (1 / √m) ^ 2) * max (1 / γ) (1 / √m) ^ 2 *
            ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x)) := by
  obtain ⟨α, ζ, α0, inw⟩ := low_inward hs gr hU m0 lo
  rw [← Cd_low m0 γ0]
  exact space_grad hU gr hs α0 inw lo m0 (fun g hg => space_poinc hU gr hs m0 lo hg) γ0 h e

end space

end RTS.DuoConst
