import RTS.Bias.Overdamped.OverdampedPoisson
import RTS.Bias.ShortTrajectories.ShortCleanBias

/-!
# Smooth confined targets and the Poisson equation (paper: `prop:langevin-poisson`)

* `Smo L m b`: `L` is smooth, `x · ∇L ≥ m|x|² - b`, the derivatives of every order from two on are bounded, and `e^{-L}` has total mass one.
* `cx_iff`: the class of the test functions, in terms of the norm of the position.
* `Smo.tame`, `Smo.gx`: such a target is regular, and all derivatives of its potential grow at most exponentially.
* `langevin_poisson`: `Λψ = f - E_π f` has a smooth solution whose derivatives grow at most exponentially, for every such `f`.
* `langevin_unique`: two solutions differ by a constant.
-/

open MeasureTheory Measure Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace NNReal ContDiff Laplacian

namespace RTS.OverTarget

open Sampler BiasTame BiasKernel GapGrow GapExp GapClean
open ShadowThm (scr Hess)
open ChainBounds (Force)
open OverDeriv (Cx)
open OverDrift (V V_le norm_le_V Dr drift_exists)

section growth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The class of the test functions: every derivative grows at most exponentially. -/
theorem cx_iff {f : E → ℝ} : Cx f ↔ ∀ n, Gx n f := by
  constructor
  · rintro ⟨cf, H⟩ n
    obtain ⟨A, B, A0, B0, hA⟩ := H n
    refine ⟨cf.of_le (by exact_mod_cast le_top), A * exp B, B, by positivity, B0, fun k hk x => ?_⟩
    refine (DerivNorm.le_dn hk f x).trans ((hA x).trans ?_)
    rw [mul_assoc, ← exp_add]
    have := mul_le_mul_of_nonneg_left (V_le x) B0
    gcongr; linarith
  · intro H
    refine ⟨contDiff_infty.mpr fun n => (H n).1, fun i => ?_⟩
    obtain ⟨-, A, B, A0, B0, hA⟩ := H i
    refine ⟨(i + 1) * A, B, by positivity, B0, fun z => ?_⟩
    refine (DerivNorm.dn_le fun j hj => (hA j hj z).trans (?_ : _ ≤ A * exp (B * V z))).trans (le_of_eq (by ring))
    have := norm_le_V z
    gcongr

/-- Bounds for the single derivatives. -/
theorem gx_of {f : E → ℝ} (cf : ContDiff ℝ ∞ f) (H : ∀ i : ℕ, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ A * exp (B * ‖x‖)) (n : ℕ) : Gx n f := by
  refine ⟨cf.of_le (by exact_mod_cast le_top), ?_⟩
  induction n with
  | zero =>
    obtain ⟨A, B, A0, B0, h⟩ := H 0
    exact ⟨A, B, A0, B0, fun k hk x => by rw [Nat.le_zero.mp hk]; exact h x⟩
  | succ n ih =>
    obtain ⟨A, B, A0, B0, h⟩ := ih
    obtain ⟨A', B', A0', B0', h'⟩ := H (n + 1)
    refine ⟨A + A', B + B', by positivity, by positivity, fun k hk x => ?_⟩
    have e1 : exp (B * ‖x‖) ≤ exp ((B + B') * ‖x‖) := exp_le_exp.mpr (by gcongr; linarith)
    have e2 : exp (B' * ‖x‖) ≤ exp ((B + B') * ‖x‖) := exp_le_exp.mpr (by gcongr; linarith)
    have p := exp_pos ((B + B') * ‖x‖)
    rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
    · calc _ ≤ A * exp (B * ‖x‖) := h k (by omega) x
        _ ≤ A * exp ((B + B') * ‖x‖) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg A0' p.le]
    · obtain rfl : k = n + 1 := by omega
      calc _ ≤ A' * exp (B' * ‖x‖) := h' x
        _ ≤ A' * exp ((B + B') * ‖x‖) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg A0 p.le]

variable [FiniteDimensional ℝ E]

/-- The identification of the dual space with the space, as a linear isometry. -/
noncomputable def dualI (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : (E →L[ℝ] ℝ) →ₗᵢ[ℝ] E :=
  ⟨(dualT E).toLinearMap, fun T => (InnerProductSpace.toDual ℝ E).symm.norm_map T⟩

theorem cont_grad {L : E → ℝ} (cL : ContDiff ℝ ∞ L) : ContDiff ℝ ∞ (gradient L) :=
  (dualI E).contDiff.comp (cL.fderiv_right (m := ∞) (by simp))

theorem norm_grad {L : E → ℝ} (cL : ContDiff ℝ ∞ L) (k : ℕ) (x : E) : ‖iteratedFDeriv ℝ k (gradient L) x‖ = ‖iteratedFDeriv ℝ (k + 1) L x‖ := by
  have c : ContDiff ℝ ∞ (fderiv ℝ L) := cL.fderiv_right (by simp)
  have := (dualI E).norm_iteratedFDeriv_comp_left (n := ∞) (i := k) (f := fderiv ℝ L) (x := x) c.contDiffAt (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_fderiv] at this
  exact this

theorem norm_scr {L : E → ℝ} (cL : ContDiff ℝ ∞ L) (k : ℕ) (x : E) : ‖iteratedFDeriv ℝ k (scr L) x‖ = ‖iteratedFDeriv ℝ (k + 1) L x‖ := by
  rw [← norm_grad cL]
  have : scr L = -gradient L := rfl
  rw [this, iteratedFDeriv_neg_apply, norm_neg]

end growth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Smooth confined targets.** The potential is smooth, its gradient points outwards, the derivatives of every order from two on are bounded, and the total mass is one. -/
structure Smo (L : E → ℝ) (m b : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ L
  m0 : 0 < m
  b0 : 0 ≤ b
  diss : ∀ x, m * ‖x‖ ^ 2 - b ≤ ⟪x, gradient L x⟫
  bound : ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k L x‖ ≤ C
  mass : ∫⁻ x, ENNReal.ofReal (exp (-L x)) = 1

variable {L : E → ℝ} {m b : ℝ}

/-- Such a target is regular. -/
theorem Smo.tame (h : Smo L m b) : ∃ M Γ : ℝ, Tame L m b M Γ 0 := by
  obtain ⟨C₂, h2⟩ := h.bound 2 le_rfl
  obtain ⟨C₃, h3⟩ := h.bound 3 (by norm_num)
  have C20 : 0 ≤ C₂ := (norm_nonneg _).trans (h2 0)
  have C30 : 0 ≤ C₃ := (norm_nonneg _).trans (h3 0)
  have cg := cont_grad h.smooth
  have cH : ContDiff ℝ ∞ (Hess L) := cg.fderiv_right (by simp)
  refine ⟨C₂ + 1, C₃, by exact_mod_cast contDiff_infty.mp h.smooth 6, h.m0, h.b0, by linarith, C30, le_rfl, h.diss, fun x => ?_, fun x y _ => ?_, h.mass⟩
  · have e := norm_grad h.smooth 1 x
    rw [norm_iteratedFDeriv_one] at e
    change ‖fderiv ℝ (gradient L) x‖ ≤ _
    rw [e]; linarith [h2 x]
  · rw [zero_mul, exp_zero, mul_one]
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => cH.differentiable (by simp) z) (fun z _ => ?_) (mem_univ x) (mem_univ y)
    have e := norm_grad h.smooth 2 z
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at e
    change ‖fderiv ℝ (fderiv ℝ (gradient L)) z‖ ≤ _
    rw [e]; exact h3 z

/-- The score is a force with bounded derivatives. -/
theorem Smo.force (h : Smo L m b) : ∃ S, Force (scr L) S := by
  choose! C hC using h.bound
  exact ⟨fun i => C (i + 1), (cont_grad h.smooth).neg, fun i hi x => by rw [norm_scr h.smooth]; exact hC (i + 1) (by omega) x⟩

/-- The drift condition holds for every exponential weight. -/
theorem Smo.drift (h : Smo L m b) (θ₀ : ℝ) (h0 : 0 < θ₀) : ∃ κ K : ℝ, ∃ n₀ : ℕ, Dr (scr L) κ K θ₀ n₀ := by
  obtain ⟨M, Γ, t⟩ := h.tame
  exact drift_exists t.M0.le h.m0 h.b0 (norm_nonneg (scr L 0)) t.growth (fun x => by
    have := h.diss x
    simp only [scr, inner_neg_right]; linarith) h0

/-- All derivatives of the potential grow at most exponentially. -/
theorem Smo.gx (h : Smo L m b) (n : ℕ) : Gx n L := by
  obtain ⟨M, Γ, t⟩ := h.tame
  have M0 := t.M0
  obtain ⟨c, hc⟩ : ∃ c, c = ‖scr L 0‖ := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; exact norm_nonneg _
  have g1 : ∀ x, ‖fderiv ℝ L x‖ ≤ c + M * ‖x‖ := fun x => by
    have e := norm_scr h.smooth 0 x
    rw [norm_iteratedFDeriv_zero, zero_add, norm_iteratedFDeriv_one] at e
    rw [← e, hc]; exact t.growth x
  have ex : ∀ x : E, 1 ≤ exp ‖x‖ ∧ ‖x‖ ≤ exp ‖x‖ := fun x => ⟨one_le_exp (norm_nonneg _), by linarith [add_one_le_exp ‖x‖]⟩
  refine gx_of h.smooth (fun i => ?_) n
  rcases i with _ | _ | i
  · refine ⟨|L 0| + c + M, 2, by positivity, by norm_num, fun x => ?_⟩
    obtain ⟨e1, e2⟩ := ex x
    have r0 := norm_nonneg x
    have d := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := L) (C := c + M * ‖x‖)
      (fun y _ => h.smooth.differentiable (by simp) y) (fun y hy => (g1 y).trans (by
        have := mem_closedBall_zero_iff.mp hy
        gcongr)) (by simp : (0 : E) ∈ _) (by simp : x ∈ _)
    rw [sub_zero] at d
    have t1 := norm_sub_norm_le (L x) (L 0)
    rw [norm_iteratedFDeriv_zero, show 2 * ‖x‖ = ‖x‖ + ‖x‖ by ring, exp_add]
    rw [Real.norm_eq_abs (L 0)] at t1
    have e3 : 1 ≤ exp ‖x‖ * exp ‖x‖ := by nlinarith
    have e4 : ‖x‖ ≤ exp ‖x‖ * exp ‖x‖ := by nlinarith
    have e5 : ‖x‖ * ‖x‖ ≤ exp ‖x‖ * exp ‖x‖ := mul_le_mul e2 e2 r0 (exp_pos _).le
    have a0 := abs_nonneg (L 0)
    nlinarith [mul_le_mul_of_nonneg_left e3 a0, mul_le_mul_of_nonneg_left e4 c0, mul_le_mul_of_nonneg_left e5 M0.le]
  · refine ⟨c + M, 1, by positivity, zero_le_one, fun x => ?_⟩
    obtain ⟨e1, e2⟩ := ex x
    rw [zero_add, norm_iteratedFDeriv_one, one_mul]
    nlinarith [g1 x, mul_le_mul_of_nonneg_left e1 c0, mul_le_mul_of_nonneg_left e2 M0.le]
  · obtain ⟨C, hC⟩ := h.bound (i + 1 + 1) (by omega)
    exact ⟨C, 0, (norm_nonneg _).trans (hC 0), le_rfl, fun x => by rw [zero_mul, exp_zero, mul_one]; exact hC x⟩

/-- The two forms of the generator. -/
theorem gen_same (ψ : E → ℝ) (x : E) : gen L ψ x = OverStep.gen (scr L) ψ x := by
  unfold GapExp.gen OverStep.gen OverStep.lap
  rw [FlowLaplace.laplacian_eq, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, add_comm]

/-- **The Poisson equation of the overdamped Langevin equation.** For a smooth confined target and every smooth `f` whose derivatives grow at most exponentially,
`Λψ = f - E_π f` has a smooth solution whose derivatives grow at most exponentially. -/
theorem langevin_poisson (h : Smo L m b) (hD : 2 ≤ Module.finrank ℝ E) {f : E → ℝ} (hf : ∀ n, Gx n f) :
    ∃ ψ : E → ℝ, (∀ n, Gx n ψ) ∧ ∀ x, gen L ψ x = f x - ∫ y, f y ∂pos L := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨M, Γ, t⟩ := h.tame
  obtain ⟨S, F⟩ := h.force
  haveI := t.prob
  obtain ⟨ψ, a, cψ, e⟩ := OverLimit.poisson F h.drift (cx_iff.mpr hf)
  have gψ := cx_iff.mp cψ
  refine ⟨ψ, gψ, fun x => ?_⟩
  have z := gen_mean t hD (gψ 4)
  have i : Integrable f (pos L) := ((eg_of (hf 0)).mem t).integrable (by norm_num)
  have : ∫ x, gen L ψ x ∂pos L = ∫ x, f x ∂pos L - a := by
    simp only [gen_same, e]
    rw [integral_sub i (integrable_const _)]; simp
  rw [gen_same, e]; linarith

/-! ### Uniqueness -/

/-- The generator of a square. -/
theorem gen_sq {ψ : E → ℝ} (cψ : ContDiff ℝ 2 ψ) (x : E) : gen L (fun x => ψ x * ψ x) x = 2 * ψ x * gen L ψ x + 2 * ‖gradient ψ x‖ ^ 2 := by
  have d1 : Differentiable ℝ ψ := cψ.differentiable (by norm_num)
  have d2 : Differentiable ℝ (fderiv ℝ ψ) := (cψ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e1 : fderiv ℝ (fun x => ψ x * ψ x) = fun x => (2 * ψ x) • fderiv ℝ ψ x := by
    funext y
    rw [fderiv_fun_mul (d1 y) (d1 y), ← add_smul]; congr 1; ring
  have e2 : ∀ v w, fderiv ℝ (fderiv ℝ fun x => ψ x * ψ x) x v w = 2 * ψ x * fderiv ℝ (fderiv ℝ ψ) x v w + 2 * (fderiv ℝ ψ x v * fderiv ℝ ψ x w) := fun v w => by
    rw [e1, fderiv_fun_smul ((d1 x).const_mul 2) (d2 x), fderiv_const_mul (d1 x)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  have pars : ∑ i, fderiv ℝ ψ x (stdOrthonormalBasis ℝ E i) * fderiv ℝ ψ x (stdOrthonormalBasis ℝ E i) = ‖gradient ψ x‖ ^ 2 := by
    have g : ∀ v, fderiv ℝ ψ x v = ⟪gradient ψ x, v⟫ := fun v => by rw [gradient, InnerProductSpace.toDual_symm_apply]
    have := (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_left (gradient ψ x)
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [g, Real.norm_eq_abs, sq_abs, sq]
  rw [gen_same, gen_same]
  unfold OverStep.gen OverStep.lap
  simp only [e2]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, pars, e1]
  simp only [smul_apply, smul_eq_mul]; ring

/-- A property that holds for almost all points of the target holds for almost all points. -/
theorem ae_vol (cL : Continuous L) {p : E → Prop} (h : ∀ᵐ x ∂pos L, p x) : ∀ᵐ x, p x := by
  rw [pos, ae_withDensity_iff (by fun_prop)] at h
  filter_upwards [h] with x hx
  exact hx (by simp [exp_pos])

/-- **Uniqueness.** A function with derivatives up to the order four that grow at most exponentially and with `Λψ = 0` is constant. -/
theorem langevin_zero {M Γ γ : ℝ} (t : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {ψ : E → ℝ} (hψ : Gx 4 ψ) (e : ∀ x, gen L ψ x = 0) : ∀ x y, ψ x = ψ y := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have c2 : ContDiff ℝ 2 ψ := hψ.1.of_le (by norm_num)
  have z := gen_mean t hD (hψ.mul hψ)
  simp only [gen_sq c2, e, mul_zero, zero_add] at z
  have cg : Continuous (gradient ψ) := (InnerProductSpace.toDual ℝ E).symm.continuous.comp (c2.continuous_fderiv (by norm_num))
  have eg : Eg (fun x => 2 * ‖gradient ψ x‖ ^ 2) := by
    obtain ⟨-, A, B, A0, B0, H⟩ := hψ
    refine ⟨by fun_prop, 2 * A ^ 2, 2 * B, by positivity, by positivity, fun x => ?_⟩
    have n : ‖gradient ψ x‖ ≤ A * exp (B * ‖x‖) := by
      have := H 1 (by norm_num) x
      rw [norm_iteratedFDeriv_one] at this
      rwa [gradient, LinearIsometryEquiv.norm_map]
    rw [abs_of_nonneg (by positivity)]
    calc 2 * ‖gradient ψ x‖ ^ 2 ≤ 2 * (A * exp (B * ‖x‖)) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, ← exp_nat_mul, mul_assoc]; congr 3; push_cast; ring
  have i : Integrable (fun x => 2 * ‖gradient ψ x‖ ^ 2) (pos L) := by
    haveI := t.prob
    exact (eg.mem t).integrable (by norm_num)
  have ae := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) i).mp z
  have ev : (fun x => 2 * ‖gradient ψ x‖ ^ 2) = fun _ => (0 : ℝ) :=
    (Continuous.ae_eq_iff_eq volume (by fun_prop) continuous_const).mp (ae_vol t.smooth.continuous ae)
  refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) (c2.differentiable (by norm_num)) fun x => ?_
  have q := congrFun ev x
  have q' : ‖gradient ψ x‖ = 0 := by
    have : ‖gradient ψ x‖ ^ 2 = 0 := by simpa using q
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  rw [gradient, LinearIsometryEquiv.norm_map] at q'
  exact norm_eq_zero.mp q'

/-- **Two solutions of the Poisson equation differ by a constant.** -/
theorem langevin_unique {M Γ γ : ℝ} (t : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {ψ ψ' : E → ℝ} (hψ : Gx 4 ψ) (hψ' : Gx 4 ψ') (e : ∀ x, gen L ψ x = gen L ψ' x) :
    ∃ c : ℝ, ∀ x, ψ' x = ψ x + c := by
  have d : Gx 4 fun x => ψ' x + (-1 : ℝ) • ψ x := hψ'.add (hψ.smul_const (-1))
  have z : ∀ x, gen L (fun x => ψ' x + (-1 : ℝ) • ψ x) x = 0 := fun x => by
    have c1 : ContDiffAt ℝ 2 ψ' x := (hψ'.1.of_le (by norm_num)).contDiffAt
    have c2 : ContDiffAt ℝ 2 ψ x := (hψ.1.of_le (by norm_num)).contDiffAt
    have l1 : Δ (ψ' + (-1 : ℝ) • ψ) x = Δ ψ' x + Δ ((-1 : ℝ) • ψ) x := c1.laplacian_add (c2.const_smul (-1 : ℝ))
    have l2 : Δ ((-1 : ℝ) • ψ) x = (-1 : ℝ) • Δ ψ x := InnerProductSpace.laplacian_smul (-1 : ℝ) c2
    have d1 := c1.differentiableAt (by norm_num)
    have d2 := c2.differentiableAt (by norm_num)
    have g : gradient (fun x => ψ' x + (-1 : ℝ) • ψ x) x = gradient ψ' x + (-1 : ℝ) • gradient ψ x := by
      have q : fderiv ℝ (fun x => ψ' x + (-1 : ℝ) • ψ x) x = fderiv ℝ ψ' x + (-1 : ℝ) • fderiv ℝ ψ x :=
        (d1.hasFDerivAt.add (d2.hasFDerivAt.const_smul (-1 : ℝ))).fderiv
      unfold gradient
      rw [q, map_add]
      simp
    have := e x
    unfold GapExp.gen at this ⊢
    change Δ (ψ' + (-1 : ℝ) • ψ) x + _ = 0
    rw [l1, l2, g, inner_add_right, inner_smul_right]
    simp only [smul_eq_mul]; linarith
  have k := langevin_zero t hD d z
  refine ⟨ψ' 0 - ψ 0, fun x => ?_⟩
  have := k x 0
  simp only [smul_eq_mul] at this
  linarith

end RTS.OverTarget
