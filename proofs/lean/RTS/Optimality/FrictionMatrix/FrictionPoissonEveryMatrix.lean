import RTS.Optimality.FrictionMatrix.FrictionPoissonExamples

/-!
# The Poisson equation for a friction matrix, part 9: every friction matrix (paper: `thm:friction-matrix`)

The chain of `FricDefs` needs a factor `Q` with `Γ = Q Qᵀ`. This module gives one for every symmetric `Γ(x)` whose derivatives are bounded and
which has a uniform lower bound `g₀ > 0`.
* `root`: `p^(-1/2)` has bounded derivatives if `p` has bounded derivatives and `p ≥ g₀ > 0`.
* `chol`: the Cholesky factorization. In an orthonormal basis `b` the column `q = p^(-1/2) Γ b_k` with the pivot `p = ⟪b_k, Γ b_k⟫ ≥ g₀` removes
  the direction `b_k` from `Γ`. The rest `Γ - q qᵀ` keeps the lower bound `g₀` in the other directions.
* `factor`: `Γ = fr Q` with `Q` and a right inverse `R` that have bounded derivatives.
* `every`: `FricDefs.Solv` for every such `Γ`. The hypothesis `three` is the conclusion of `FricMain.derivs`, and `FripMain.friction` is the
  theorem without it.
* `unique`: two solutions differ by a constant.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.FripRoot

open DerivNorm StepExpansion FricDefs FripLiouville FripEx DuoMatrix
open CutSharp (BD)
open ChainBounds (Force)

section root

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The function `p^(-1/2)` for `p` with a positive lower bound. -/
theorem root {p : X → ℝ} (hp : BD p) {g₀ : ℝ} (g0 : 0 < g₀) (lo : ∀ x, g₀ ≤ p x) : BD fun x => (√(p x))⁻¹ := by
  obtain ⟨u, hu⟩ : ∃ u : X → ℝ, u = fun x => (√(p x))⁻¹ := ⟨_, rfl⟩
  have p0 : ∀ x, 0 < p x := fun x => g0.trans_le (lo x)
  have s0 : ∀ x, 0 < √(p x) := fun x => sqrt_pos.mpr (p0 x)
  have cu : ContDiff ℝ ∞ u := by
    rw [hu]
    exact (hp.1.sqrt fun x => (p0 x).ne').inv fun x => (s0 x).ne'
  -- the derivative is `-(1/2) u³ Dp`
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := X →L[ℝ] ℝ)
  let M := ContinuousLinearMap.mul ℝ ℝ
  have d : ∀ x, fderiv ℝ u x = L (M (u x) (M (u x) (u x))) ((-(1 / 2) : ℝ) • fderiv ℝ p x) := fun x => by
    have a1 : HasFDerivAt p (fderiv ℝ p x) x := (hp.1.differentiable (by simp)).differentiableAt.hasFDerivAt
    have a2 : HasFDerivAt (fun x => (√(p x))⁻¹) _ x := (hasDerivAt_inv (s0 x).ne').comp_hasFDerivAt x (a1.sqrt (p0 x).ne')
    rw [hu, a2.fderiv]
    ext w
    have := s0 x
    simp only [L, M, ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.mul_apply', _root_.smul_apply, smul_eq_mul]
    field_simp
  have cN : ContDiff ℝ ∞ fun x => (-(1 / 2) : ℝ) • fderiv ℝ p x := (hp.1.fderiv_right (by simp)).const_smul _
  have bN : ∀ k : ℕ, Bk k fun x => (-(1 / 2) : ℝ) • fderiv ℝ p x := fun k i _ => by
    obtain ⟨C, hC⟩ := hp.2 (i + 1)
    refine ⟨|(-(1 / 2) : ℝ)| * C, fun x => ?_⟩
    have e := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := i) (a := (-(1 / 2) : ℝ)) (f := fderiv ℝ p) (x := x)
      ((hp.1.fderiv_right (m := i) (by exact_mod_cast le_top)).contDiffAt)
    change ‖iteratedFDeriv ℝ i ((-(1 / 2) : ℝ) • fderiv ℝ p) x‖ ≤ _
    rw [e, norm_smul, Real.norm_eq_abs, norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
  have key : ∀ k, Bk k u := by
    intro k
    induction k with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := by omega
      refine ⟨(√g₀)⁻¹, fun x => ?_⟩
      rw [norm_iteratedFDeriv_zero, hu, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (s0 x))]
      exact inv_anti₀ (sqrt_pos.mpr g0) (sqrt_le_sqrt (lo x))
    | succ k ih =>
      intro i hi
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · exact ih i (by omega)
      obtain rfl : i = k + 1 := by omega
      have c2 : ContDiff ℝ ∞ fun x => M (u x) (u x) := (M.contDiff.comp cu).clm_apply cu
      have c3 : ContDiff ℝ ∞ fun x => M (u x) (M (u x) (u x)) := (M.contDiff.comp cu).clm_apply c2
      have b2 : Bk k fun x => M (u x) (u x) := Bk.bil cu cu ih ih M
      have b3 : Bk k fun x => M (u x) (M (u x) (u x)) := Bk.bil cu c2 ih b2 M
      have b4 := Bk.bil c3 cN b3 (bN k) L
      obtain ⟨C, hC⟩ := b4 k le_rfl
      refine ⟨C, fun x => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, funext d]
      exact hC x
  rw [← hu]
  exact ⟨cu, fun k => key k k le_rfl⟩

end root

section chol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Cholesky factorization** of a matrix function that vanishes in the directions outside of `T` and is at least `g₀` in the others. -/
theorem chol (b : OrthonormalBasis ι ℝ E) {g₀ : ℝ} (g0 : 0 < g₀) (T : Finset ι) : ∀ A : E → E →L[ℝ] E, BD A →
    (∀ x a c, ⟪a, A x c⟫ = ⟪c, A x a⟫) → (∀ x, ∀ j ∉ T, A x (b j) = 0) → (∀ x a, g₀ * ∑ j ∈ T, ⟪b j, a⟫ ^ 2 ≤ ⟪a, A x a⟫) →
    ∃ q : ι → E → E, (∀ j, BD (q j)) ∧ ∀ x a, A x a = ∑ j ∈ T, ⟪q j x, a⟫ • q j x := by
  induction T using Finset.induction_on with
  | empty =>
    intro A _ _ z _
    refine ⟨fun _ _ => 0, fun _ => BD.const 0, fun x a => ?_⟩
    rw [sum_empty, ← b.sum_repr a, _root_.map_sum]
    exact sum_eq_zero fun j _ => by rw [map_smul, z x j (notMem_empty j), smul_zero]
  | insert k T hk ih =>
    intro A hA sy z lo
    -- the pivot and the column
    obtain ⟨p, hp⟩ : ∃ p : E → ℝ, p = fun x => ⟪b k, A x (b k)⟫ := ⟨_, rfl⟩
    have on : ∀ j ∈ T, ⟪b j, b k⟫ = 0 := fun j hj => b.orthonormal.2 fun e => hk (e ▸ hj)
    have p1 : ∀ x, g₀ ≤ p x := fun x => by
      have := lo x (b k)
      rw [sum_insert hk, sum_eq_zero fun j hj => by rw [on j hj, zero_pow two_ne_zero], real_inner_self_eq_norm_sq, b.norm_eq_one] at this
      rw [hp]; simpa using this
    have p0 : ∀ x, 0 < p x := fun x => g0.trans_le (p1 x)
    have hc : BD fun x => A x (b k) := hA.clm (ContinuousLinearMap.apply ℝ E (b k))
    have bp : BD p := by rw [hp]; exact hc.clm (innerSL ℝ (b k))
    obtain ⟨v, hv⟩ : ∃ v : E → E, v = fun x => (√(p x))⁻¹ • A x (b k) := ⟨_, rfl⟩
    have bv : BD v := by rw [hv]; exact (root bp g0 p1).bil hc (ContinuousLinearMap.lsmul ℝ ℝ)
    have vin : ∀ x a, ⟪v x, a⟫ = (√(p x))⁻¹ * ⟪b k, A x a⟫ := fun x a => by
      rw [hv]; change ⟪(√(p x))⁻¹ • A x (b k), a⟫ = _
      rw [real_inner_smul_left, real_inner_comm, sy]
    have sq : ∀ x, (√(p x))⁻¹ * (√(p x))⁻¹ = (p x)⁻¹ := fun x => by rw [← mul_inv, mul_self_sqrt (p0 x).le]
    -- the rest
    obtain ⟨A', hA'⟩ : ∃ A' : E → E →L[ℝ] E, A' = fun x => A x - (innerSL ℝ (v x)).smulRight (v x) := ⟨_, rfl⟩
    have ap : ∀ x a, A' x a = A x a - ⟪v x, a⟫ • v x := fun x a => by rw [hA']; rfl
    have bA' : BD A' := by
      rw [hA']
      refine hA.sub ?_
      exact (bv.clm (innerSL ℝ)).bil bv (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E)
    have quad : ∀ x a, ⟪a, A' x a⟫ = ⟪a, A x a⟫ - (p x)⁻¹ * ⟪b k, A x a⟫ ^ 2 := fun x a => by
      rw [ap, inner_sub_right, real_inner_smul_right, real_inner_comm (v x) a, vin, ← sq]; ring
    obtain ⟨q, bq, hq⟩ := ih A' bA' (fun x a c => by
        rw [ap, ap, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, sy, real_inner_comm (v x) a,
          real_inner_comm (v x) c]; ring)
      (fun x j hj => by
        rw [ap, vin]
        rcases eq_or_ne j k with rfl | h
        · have e : ⟪b j, A x (b j)⟫ = p x := by rw [hp]
          rw [e, hv, smul_smul]
          have := (sqrt_pos.mpr (p0 x)).ne'
          have e2 : (√(p x))⁻¹ * p x * (√(p x))⁻¹ = 1 := by
            rw [mul_right_comm, sq, inv_mul_cancel₀ (p0 x).ne']
          rw [e2, one_smul, sub_self]
        · rw [z x j (by simp [h, hj]), inner_zero_right, mul_zero, zero_smul, sub_zero])
      (fun x a => by
        -- the lower bound at the point `a + t b_k` that minimizes the quadratic form
        obtain ⟨t, ht⟩ : ∃ t, t = -((p x)⁻¹ * ⟪b k, A x a⟫) := ⟨_, rfl⟩
        have l := lo x (a + t • b k)
        rw [sum_insert hk] at l
        have e1 : ∑ j ∈ T, ⟪b j, a + t • b k⟫ ^ 2 = ∑ j ∈ T, ⟪b j, a⟫ ^ 2 := sum_congr rfl fun j hj => by
          rw [inner_add_right, real_inner_smul_right, on j hj, mul_zero, add_zero]
        have e2 : ⟪a + t • b k, A x (a + t • b k)⟫ = ⟪a, A x a⟫ + 2 * t * ⟪b k, A x a⟫ + t ^ 2 * p x := by
          rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
            real_inner_smul_right, real_inner_smul_right, sy x a (b k), hp]
          ring
        have e3 : ⟪a, A' x a⟫ = ⟪a + t • b k, A x (a + t • b k)⟫ := by
          rw [quad, e2, ht]
          have := (p0 x).ne'
          field_simp
          ring
        rw [e1] at l
        rw [e3]
        refine le_trans ?_ l
        gcongr
        exact le_add_of_nonneg_left (sq_nonneg _))
    refine ⟨Function.update q k v, fun j => ?_, fun x a => ?_⟩
    · rcases eq_or_ne j k with rfl | h
      · rw [Function.update_self]; exact bv
      · rw [Function.update_of_ne h]; exact bq j
    · rw [sum_insert hk, Function.update_self, sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (fun e => hk (e ▸ hj) : j ≠ k)], ← hq, ap]
      abel

end chol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U : E → ℝ} {s : E → E} {S : ℕ → ℝ} {α ζ g₀ : ℝ} {Γ : E → E →L[ℝ] E}

/-- The noise space of the factor. -/
abbrev Csp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- **Every friction matrix has a factor.** `Γ(x)` is symmetric with bounded derivatives and a uniform lower bound. -/
theorem factor (hΓ : BD Γ) (sy : ∀ x a c, ⟪a, Γ x c⟫ = ⟪c, Γ x a⟫) (g0 : 0 < g₀) (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, Γ x a⟫) :
    ∃ (Q : E → Csp E →L[ℝ] E) (R : E → E →L[ℝ] Csp E), BD Q ∧ BD R ∧ (∀ x a, Q x (R x a) = a) ∧ fr Q = Γ := by
  classical
  obtain ⟨q, bq, hq⟩ := chol (stdOrthonormalBasis ℝ E) g0 univ Γ hΓ sy (fun x j hj => absurd (mem_univ j) hj) fun x a => by
    rw [(stdOrthonormalBasis ℝ E).sum_sq_inner_right]; exact lo x a
  have e : fr (famQ q) = Γ := by ext x a; rw [fam_fr, hq]
  obtain ⟨R, bR, hR⟩ := fam_inv bq g0 (by rw [e]; exact lo)
  exact ⟨famQ q, R, fam_bd bq, bR, hR, e⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- **The Poisson equation for every friction matrix.** The target is `exp (-U)`, with a score `s` whose derivatives are bounded and which
points inward. The friction matrix `Γ(x)` is symmetric, all its derivatives are bounded, and it has a uniform lower bound. Then
`genM s Γ φ = g - ∫ g` has a solution of slow growth for every `g` of slow growth. `three` is the conclusion of the modules `Fric*`. -/
theorem every (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (hΓ : BD Γ) (sy : ∀ x a c, ⟪a, Γ x c⟫ = ⟪c, Γ x a⟫) (g0 : 0 < g₀)
    (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, Γ x a⟫)
    (three : ∀ (Q : E → Csp E →L[ℝ] E) (R : E → E →L[ℝ] Csp E), Data U s Q R S α ζ →
      ∃ (V : E × E → ℝ) (κ K c θ₀ h₀ : ℝ), Energy s Q V κ K c θ₀ h₀ ∧ Merge s Q V ∧ Keep s Q V) :
    Solv s Γ (volume.tilted fun x => -U x) := by
  obtain ⟨Q, R, bQ, bR, hR, e⟩ := factor hΓ sy g0 lo
  have D : Data U s Q R S α ζ := ⟨hU, gr, hs, α0, inw, bQ, bR, hR⟩
  obtain ⟨V, κ, K, c, θ₀, h₀, H, hM, hK⟩ := three Q R D
  rw [← e]; exact FripSolve.solv D H hM hK

/-- **Two solutions differ by a constant**, for every friction matrix. -/
theorem unique (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (hΓ : BD Γ) (sy : ∀ x a c, ⟪a, Γ x c⟫ = ⟪c, Γ x a⟫) (g0 : 0 < g₀)
    (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, Γ x a⟫) {φ ψ g : E × E → ℝ} (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ)
    (k : Test (fun z : E × E => ‖z‖ ^ 2) {0} ψ) (eh : ∀ z, genM s Γ φ z = g z) (ek : ∀ z, genM s Γ ψ z = g z) :
    ∃ r, ∀ z, φ z = ψ z + r := by
  obtain ⟨Q, R, bQ, bR, hR, e⟩ := factor hΓ sy g0 lo
  have D : Data U s Q R S α ζ := ⟨hU, gr, hs, α0, inw, bQ, bR, hR⟩
  rw [← e] at eh ek
  exact FripLiouville.unique D h k eh ek

end RTS.FripRoot
