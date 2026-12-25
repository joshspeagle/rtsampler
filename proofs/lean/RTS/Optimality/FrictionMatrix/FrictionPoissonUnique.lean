import RTS.Optimality.FrictionMatrix.FrictionMatrixDefs
import RTS.Accuracy.BiasSize.PoissonUniqueGaussian

/-!
# The Poisson equation for a friction matrix, part 6: uniqueness (paper: `thm:friction-matrix`)

`mean0`: `genM s (fr Q) φ` has mean zero under the reference law `π ⊗ N(0, I)` for every `φ` of the class.
`liouville`: if `genM s (fr Q) φ` is constant for a `φ` of the class, then `φ` is constant. The mean of `φ genM φ` gives
`E |Qᵀ ∇_v φ|² = 0`. The friction matrix is positive and the reference law charges every open set, so `φ` does not depend on the velocity.
What remains of the equation is `⟨∇ₓφ(x), v⟩ = 0` for all `v`.
`unique`: two solutions of the Poisson equation differ by a constant.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.FripLiouville

open DerivNorm StepExpansion FricDefs DuoMatrix BiasFormula KineticRefresh ExplGrad StepSplitting
open CutSharp (BD)
open CurveTaylor (dir)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The adjoint as a continuous linear map over the real numbers. -/
noncomputable def adjL : (F →L[ℝ] E) →L[ℝ] (E →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun A => ContinuousLinearMap.adjoint A
      map_add' := fun A B => map_add _ A B
      map_smul' := fun r A => by simp } 1 fun A => by
    rw [one_mul]; exact (LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A).le

theorem adjL_apply (A : F →L[ℝ] E) : adjL A = ContinuousLinearMap.adjoint A := rfl

/-- The derivatives of the friction matrix are bounded. -/
theorem bd_fr {Q : E → F →L[ℝ] E} (hQ : BD Q) : BD (fr Q) := hQ.bil (hQ.clm adjL) (ContinuousLinearMap.compL ℝ E F E)

omit [FiniteDimensional ℝ E] in
/-- A function of the position with bounded derivatives belongs to the class. -/
theorem sc_bd {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} (hf : BD f) :
    SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => f z.1 := by
  have V0 : ∀ z : E × E, 0 ≤ ‖z‖ ^ 2 := fun z => sq_nonneg _
  obtain ⟨C, -, hC⟩ := hf.bound
  choose M hM using hf.2
  exact MinibatchTheorem.SC_pos V0 hf.1 ((Slow.const V0 C).mono fun z => by
    rw [abs_norm]; exact (hC _).trans (le_abs_self C)) fun i _ => hM i

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] {U : E → ℝ} {s : E → E} {Q : E → F →L[ℝ] E} {R : E → E →L[ℝ] F} {S : ℕ → ℝ} {α ζ : ℝ}

theorem prd (D : Data U s Q R S α ζ) : Prd (fun z : E × E => ‖z‖ ^ 2) {0} s (volume.tilted fun x => -U x) :=
  GrowTheorem.prd_space one_pos D.smooth D.grad D.force D.α0 D.inw

theorem scs (D : Data U s Q R S α ζ) : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => s z.1 := HypoBoch.scs_space D.force

/-- **The generator has mean zero** under the reference law. -/
theorem mean0 (D : Data U s Q R S α ζ) {φ g : E × E → ℝ} (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ)
    (sg : SC (fun z : E × E => ‖z‖ ^ 2) g) (e : ∀ z, genM s (fr Q) φ z = g z) :
    ∫ z, g z ∂(volume.tilted fun x => -U x).prod (stdGaussian E) = 0 := by
  have P := prd D
  have V0 := (ExplSize.quadN (E := E)).nonneg
  have k := genM_form ExplSize.quadN P (scs D) (sc_bd (bd_fr D.bQ)) h.1 (SC.const V0 (1 : ℝ)) sg e
  have g0 : ∀ z, gv (fun _ : E × E => (1 : ℝ)) z = 0 := fun z => ext_inner_right ℝ fun w => by rw [gv_inner]; simp
  simp only [one_mul, g0, map_zero, inner_zero_right, integral_zero, sub_zero, gen_zero V0 h.1] at k
  rw [k]; exact P.score φ h

/-- **Uniqueness.** A function of the class whose generator is constant is itself constant. -/
theorem liouville (D : Data U s Q R S α ζ) {φ : E × E → ℝ} (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) {a : ℝ}
    (e : ∀ z, genM s (fr Q) φ z = a) (z : E × E) : φ z = φ 0 := by
  have P := prd D
  have := P.prob
  have V0 := (ExplSize.quadN (E := E)).nonneg
  have sG := sc_bd (bd_fr D.bQ)
  have a0 : a = 0 := by simpa using mean0 D h (SC.const V0 a) e
  rw [a0] at e
  -- the friction part of the energy vanishes
  have k := genM_energy ExplSize.quadN P (scs D) (fun g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) sG h
    (f := fun _ => 0) (c := 0) (fun z => by rw [e, sub_zero]) (SC.const V0 (0 : ℝ))
  simp only [sub_zero, mul_zero, integral_zero, zero_eq_neg] at k
  have q0 : ∀ z, 0 ≤ ⟪gv φ z, fr Q z.1 (gv φ z)⟫ := fun z => by
    rw [real_inner_comm, fr_apply]; exact real_inner_self_nonneg
  have sq : SC (fun z : E × E => ‖z‖ ^ 2) fun z => ⟪gv φ z, fr Q z.1 (gv φ z)⟫ :=
    SC_inner V0 (SC_gv V0 h.1) (SC.app sG (SC_gv V0 h.1))
  have := HypoEq.open_pos P.prob
  have ae := (integral_eq_zero_iff_of_nonneg q0 (P.int _ sq)).mp k
  have all := (sq.1.continuous.ae_eq_iff_eq _ continuous_const).mp ae
  obtain ⟨g₀, g0, hg⟩ := fr_pos D
  have v0 : ∀ z w, fderiv ℝ φ z (0, w) = 0 := fun z w => by
    have k1 : ⟪gv φ z, fr Q z.1 (gv φ z)⟫ = 0 := congrFun all z
    have k2 := hg z.1 (gv φ z)
    rw [real_inner_comm, fr_apply, real_inner_self_eq_norm_sq] at k1
    rw [k1] at k2
    have k3 : ‖gv φ z‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right k2 g0) (sq_nonneg _)
    have k4 : gv φ z = 0 := by simpa using k3
    rw [← gv_inner, k4, inner_zero_left]
  -- the transport part
  have t0 : ∀ z : E × E, fderiv ℝ φ z (z.2, 0) = 0 := fun z => by
    have k1 := e z
    have k2 : ∀ w, dir ((0 : E), w) φ = fun _ => 0 := fun w => funext fun y => v0 y w
    have k3 : fderiv ℝ φ z (z.2, s z.1) = fderiv ℝ φ z (z.2, 0) + fderiv ℝ φ z (0, s z.1) := by rw [← map_add]; simp
    rw [genM, refM, k3, v0, v0] at k1
    simpa [k2, dir] using k1
  have hd : ∀ z, HasFDerivAt φ (fderiv ℝ φ z) z := fun z => (h.1.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have sl : ∀ x v, φ (x, v) = φ (x, 0) := fun x v => by
    have d : ∀ v, HasFDerivAt (fun v => φ (x, v)) ((fderiv ℝ φ (x, v)) ∘L ContinuousLinearMap.inr ℝ E E) v := fun v =>
      (hd (x, v)).comp v (hasFDerivAt_prodMk_right x v)
    exact is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun v => (d v).differentiableAt)
      (fun v => by rw [(d v).fderiv]; ext w; exact v0 (x, v) w) v 0
  have po : ∀ x, φ (x, 0) = φ (0, 0) := fun x => by
    have d : ∀ x w, HasFDerivAt (fun x => φ (x, (0 : E))) ((fderiv ℝ φ (x, w)) ∘L ContinuousLinearMap.inl ℝ E E) x := fun x w => by
      have : (fun x => φ (x, (0 : E))) = fun x => φ (x, w) := funext fun x => (sl x w).symm
      rw [this]; exact (hd (x, w)).comp x (hasFDerivAt_prodMk_left x w)
    exact is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun x => (d x 0).differentiableAt)
      (fun x => by ext w; rw [(d x w).fderiv]; exact t0 (x, w)) x 0
  exact (sl z.1 z.2).trans (po z.1)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [InnerProductSpace ℝ F] [NormedAddCommGroup F] [MeasurableSpace E]
  [BorelSpace E] in
/-- The generator is linear. -/
theorem genM_sub (s : E → E) (G : E → E →L[ℝ] E) {φ ψ : E × E → ℝ} (h : ContDiff ℝ ∞ φ) (k : ContDiff ℝ ∞ ψ) (z : E × E) :
    genM s G (fun y => φ y - ψ y) z = genM s G φ z - genM s G ψ z := by
  have d : ∀ {f g : E × E → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ c, dir c (fun y => f y - g y) = fun y => dir c f y - dir c g y :=
    fun {f g} hf hg c => funext fun y => by
      have a := ((hf.differentiable (by simp)).differentiableAt (x := y)).hasFDerivAt.sub
        ((hg.differentiable (by simp)).differentiableAt (x := y)).hasFDerivAt
      have e : fderiv ℝ (fun y => f y - g y) y = fderiv ℝ f y - fderiv ℝ g y := a.fderiv
      rw [dir, e]; rfl
  have d' : ∀ c, fderiv ℝ (fun y => φ y - ψ y) z c = fderiv ℝ φ z c - fderiv ℝ ψ z c := fun c => congrFun (d h k c) z
  simp only [genM, refM, d h k, d', d (CurveTaylor.contDiff_dir _ h) (CurveTaylor.contDiff_dir _ k), sum_sub_distrib]
  ring

/-- **Two solutions of the Poisson equation differ by a constant.** -/
theorem unique (D : Data U s Q R S α ζ) {φ ψ g : E × E → ℝ} (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ)
    (k : Test (fun z : E × E => ‖z‖ ^ 2) {0} ψ) (eh : ∀ z, genM s (fr Q) φ z = g z) (ek : ∀ z, genM s (fr Q) ψ z = g z) :
    ∃ r, ∀ z, φ z = ψ z + r := by
  have V0 := (ExplSize.quadN (E := E)).nonneg
  have t : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z => φ z - ψ z := (TS V0 ({0} : Set E)).sub_mem h k
  have l := liouville D t (a := 0) fun z => by rw [genM_sub s (fr Q) h.1.1 k.1.1, eh, ek, sub_self]
  exact ⟨φ 0 - ψ 0, fun z => by have := l z; linarith⟩

end RTS.FripLiouville
