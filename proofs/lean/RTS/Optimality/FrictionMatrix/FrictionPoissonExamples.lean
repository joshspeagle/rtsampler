import RTS.Optimality.FrictionMatrix.FrictionPoissonSolution
import RTS.Directional.MiniBatchBias.LogisticRegressionBias

/-!
# The Poisson equation for a friction matrix, part 8: which friction matrices are covered (paper: `thm:friction-matrix`)

* `inverse`: a matrix function with bounded derivatives and a uniform lower bound has an inverse with bounded derivatives.
* `famQ q x ζ = ∑ j, ζ j q_j(x)` is a map from a noise space for every finite family `q` of fields, and `fam_fr` computes its friction matrix
  `∑ j, ⟪q_j(x), a⟫ q_j(x)`.
* `data`: the friction matrix `G(x) a = γr a + γn ∑ i, w i ⟪ξ i x, a⟫ ξ i x` has the form `fr Q` with `FricDefs.Data`, if it has a uniform
  lower bound `g₀ > 0` and the fields `ξ i` have bounded derivatives. The numbers `γr`, `γn` and `w i` may be zero. This is the friction
  matrix of the algorithm with noise of size `h^(-1/2)`: `ξ i` are the errors of the data points and `w i` their probabilities.
* `poisson`: `FricDefs.Solv` for such a `G`. The hypothesis `three` has the statements `Energy`, `Merge` and `Keep`. `FricMain.derivs` proves
  them from `Data`, and `FripMain.fields` is the theorem without this hypothesis.
* `poisson_refresh`: for `γr > 0` the lower bound holds by itself.
* `varies`: a friction matrix of this kind that is not constant.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.FripEx

open DerivNorm StepExpansion FricDefs FripLiouville
open CutSharp (BD)
open ChainBounds (Force)

section inverse

variable {X Y Y' Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The derivatives up to the order `k` are bounded. -/
def Bk (k : ℕ) (f : X → Y) : Prop := ∀ i ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C

theorem Bk.bil {k : ℕ} {f : X → Y} {g : X → Y'} (cf : ContDiff ℝ ∞ f) (cg : ContDiff ℝ ∞ g) (hf : Bk k f) (hg : Bk k g)
    (T : Y →L[ℝ] Y' →L[ℝ] Z) : Bk k fun x => T (f x) (g x) := by
  intro i hi
  choose! C hC using hf
  choose! D hD using hg
  refine ⟨‖T‖ * ∑ j ∈ range (i + 1), (i.choose j : ℝ) * C j * D (i - j), fun x => ?_⟩
  refine (T.norm_iteratedFDeriv_le_of_bilinear cf cg x (by exact_mod_cast le_top)).trans ?_
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) (norm_nonneg T)
  have h1 : j ≤ k := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hi
  have h2 : i - j ≤ k := (Nat.sub_le _ _).trans hi
  have c0 := (norm_nonneg _).trans (hC j h1 x)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hC j h1 x) (by positivity)) (hD _ h2 x) (norm_nonneg _) (by positivity)

/-- If the derivative `D` of a bounded function `B` is a product of `B`, `N` and `B`, and all derivatives of `N` are bounded, then so are
those of `B`. -/
theorem inv_step {B : X → Y} {N D : X → Z} (hD : ∀ (k : ℕ) x, ‖iteratedFDeriv ℝ k D x‖ = ‖iteratedFDeriv ℝ (k + 1) B x‖)
    (cN : ContDiff ℝ ∞ N) (bN : ∀ k : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ k N x‖ ≤ C) (cB : ContDiff ℝ ∞ B) {C₀ : ℝ}
    (b0 : ∀ x, ‖B x‖ ≤ C₀) (Φ : Y →L[ℝ] Z →L[ℝ] Z) (Ψ : Z →L[ℝ] Y →L[ℝ] Z) (d : ∀ x, D x = Φ (B x) (Ψ (N x) (B x))) (k : ℕ) :
    Bk k B := by
  have dB : D = fun x => Φ (B x) (Ψ (N x) (B x)) := funext d
  induction k with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨C₀, fun x => by rw [norm_iteratedFDeriv_zero]; exact b0 x⟩
  | succ k ih =>
    intro i hi
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · exact ih i (by omega)
    obtain rfl : i = k + 1 := by omega
    have a2 : Bk k fun x => Ψ (N x) (B x) := Bk.bil cN cB (fun i _ => bN i) ih Ψ
    have c1 : ContDiff ℝ ∞ fun x => Ψ (N x) := Ψ.contDiff.comp cN
    have c2 : ContDiff ℝ ∞ fun x => Ψ (N x) (B x) := c1.clm_apply cB
    have a3 : Bk k fun x => Φ (B x) (Ψ (N x) (B x)) := Bk.bil cB c2 ih a2 Φ
    obtain ⟨C, hC⟩ := a3 k le_rfl
    exact ⟨C, fun x => by rw [← hD, dB]; exact hC x⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The inverse of a matrix function** with bounded derivatives and a uniform lower bound has bounded derivatives. -/
theorem inverse {A : E → E →L[ℝ] E} (hA : BD A) {g₀ : ℝ} (g0 : 0 < g₀) (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, A x a⟫) :
    ∃ B : E → E →L[ℝ] E, BD B ∧ ∀ x a, A x (B x a) = a := by
  have u : ∀ x, IsUnit (A x) := fun x => by
    have inj : Function.Injective (A x) := by
      refine (injective_iff_map_eq_zero (A x)).mpr fun a ha => ?_
      have := lo x a
      rw [ha, inner_zero_right] at this
      have : ‖a‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right this g0
      simpa using le_antisymm this (sq_nonneg _)
    refine ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨inj, ?_⟩
    exact (LinearMap.injective_iff_surjective (f := (A x : E →ₗ[ℝ] E))).mp inj
  choose v hv using u
  obtain ⟨B, hB⟩ : ∃ B : E → E →L[ℝ] E, B = fun x => Ring.inverse (A x) := ⟨_, rfl⟩
  have Bv : ∀ x, B x = ↑(v x)⁻¹ := fun x => by rw [hB]; change Ring.inverse (A x) = _; rw [← hv x, Ring.inverse_unit]
  have r : ∀ x a, A x (B x a) = a := fun x a => by
    have : A x * B x = 1 := by rw [Bv, ← hv x]; exact Units.mul_inv _
    exact congrArg (fun T : E →L[ℝ] E => T a) this
  have b0 : ∀ x, ‖B x‖ ≤ g₀⁻¹ := fun x => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => by
    have l := lo x (B x a)
    rw [r] at l
    have := l.trans (real_inner_le_norm (B x a) a)
    rw [inv_mul_eq_div, le_div_iff₀ g0]
    rcases (norm_nonneg (B x a)).eq_or_lt with h | h
    · rw [← h, zero_mul]; exact norm_nonneg _
    · refine le_of_mul_le_mul_left ?_ h
      linarith
  have cB : ContDiff ℝ ∞ B := contDiff_iff_contDiffAt.mpr fun x => by
    have := contDiffAt_ringInverse ℝ (n := ∞) (v x)
    rw [hv] at this
    rw [hB]; exact this.comp x hA.1.contDiffAt
  -- the derivative of the inverse is `-B (DA) B`
  let P := ContinuousLinearMap.compL ℝ E E E
  let P' := ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] E)
  let Ψ : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) := (P' ∘L P.flip).flip
  let Φ : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) := P' ∘L P
  have d : ∀ x, fderiv ℝ B x = Φ (B x) (Ψ (-fderiv ℝ A x) (B x)) := fun x => by
    have d1 : HasFDerivAt Ring.inverse (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) ↑(v x)⁻¹ ↑(v x)⁻¹) (A x) := by
      have := hasFDerivAt_ringInverse (𝕜 := ℝ) (v x)
      rwa [hv] at this
    have d2 : HasFDerivAt A (fderiv ℝ A x) x := (hA.1.differentiable (by simp)).differentiableAt.hasFDerivAt
    have d3 : fderiv ℝ B x = (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) ↑(v x)⁻¹ ↑(v x)⁻¹) ∘L fderiv ℝ A x := by
      rw [hB]; exact (d1.comp x d2).fderiv
    rw [d3, Bv]
    ext w a
    change -((↑(v x)⁻¹ : E →L[ℝ] E) (fderiv ℝ A x w ((↑(v x)⁻¹ : E →L[ℝ] E) a))) =
      (↑(v x)⁻¹ : E →L[ℝ] E) (-(fderiv ℝ A x w ((↑(v x)⁻¹ : E →L[ℝ] E) a)))
    rw [map_neg]
  have cN : ContDiff ℝ ∞ fun x => -fderiv ℝ A x := (hA.1.fderiv_right (by simp)).neg
  have bN : ∀ k : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ k (fun x => -fderiv ℝ A x) x‖ ≤ C := fun k => by
    obtain ⟨C, hC⟩ := hA.2 (k + 1)
    refine ⟨C, fun x => ?_⟩
    change ‖iteratedFDeriv ℝ k (-fderiv ℝ A) x‖ ≤ C
    rw [iteratedFDeriv_neg_apply, norm_neg, norm_iteratedFDeriv_fderiv]; exact hC x
  exact ⟨B, ⟨cB, fun k => inv_step (fun k x => norm_iteratedFDeriv_fderiv) cN bN cB b0 Φ Ψ d k k le_rfl⟩, r⟩

end inverse

section family

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : Type*} [Fintype J]

/-- The map `ζ ↦ ∑ j, ζ j q_j(x)` of a finite family of fields. -/
noncomputable def famQ (q : J → E → E) (x : E) : EuclideanSpace ℝ J →L[ℝ] E :=
  ∑ j, (EuclideanSpace.proj j : EuclideanSpace ℝ J →L[ℝ] ℝ).smulRight (q j x)

theorem famQ_apply (q : J → E → E) (x : E) (ζ : EuclideanSpace ℝ J) : famQ q x ζ = ∑ j, ζ j • q j x := by
  simp [famQ, _root_.sum_apply]

theorem fam_bd {q : J → E → E} (hq : ∀ j, BD (q j)) : BD (famQ q) :=
  BD.sum fun j _ => (hq j).clm (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ J) E (EuclideanSpace.proj j))

variable [FiniteDimensional ℝ E]

/-- The friction matrix of a family. -/
theorem fam_fr (q : J → E → E) (x a : E) : fr (famQ q) x a = ∑ j, ⟪q j x, a⟫ • q j x := by
  classical
  rw [fr, ContinuousLinearMap.comp_apply, famQ_apply]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  have e : ⟪EuclideanSpace.single j (1 : ℝ), ContinuousLinearMap.adjoint (famQ q x) a⟫ = ContinuousLinearMap.adjoint (famQ q x) a j := by
    simp [EuclideanSpace.inner_single_left]
  rw [← e, ContinuousLinearMap.adjoint_inner_right, famQ_apply]
  congr 1
  simp [Pi.single_apply, ite_smul]

/-- A family with a uniformly positive friction matrix has a right inverse with bounded derivatives. -/
theorem fam_inv {q : J → E → E} (hq : ∀ j, BD (q j)) {g₀ : ℝ} (g0 : 0 < g₀) (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, fr (famQ q) x a⟫) :
    ∃ R : E → E →L[ℝ] EuclideanSpace ℝ J, BD R ∧ ∀ x a, famQ q x (R x a) = a := by
  obtain ⟨B, bB, hB⟩ := inverse (bd_fr (fam_bd hq)) g0 lo
  exact ⟨fun x => adjL (famQ q x) ∘L B x, ((fam_bd hq).clm adjL).bil bB (ContinuousLinearMap.compL ℝ E E (EuclideanSpace ℝ J)),
    fun x a => hB x a⟩

end family

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
  {U : E → ℝ} {s : E → E} {S : ℕ → ℝ} {α ζ γr γn g₀ : ℝ} {ξ : ι → E → E} {w : ι → ℝ} {G : E → E →L[ℝ] E}

/-- The noise space: one coordinate for each direction and one for each field. -/
abbrev Nsp (E ι : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] := EuclideanSpace ℝ (Fin (Module.finrank ℝ E) ⊕ ι)

/-- **The friction matrices of the algorithm are covered.** `G(x) a = γr a + γn ∑ i, w i ⟪ξ i x, a⟫ ξ i x` with fields `ξ i` whose derivatives
are bounded and with a uniform lower bound `g₀ > 0`. -/
theorem data (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (hξ : ∀ i, BD (ξ i)) (w0 : ∀ i, 0 ≤ w i) (g1 : 0 ≤ γr) (g2 : 0 ≤ γn)
    (hG : ∀ x a, G x a = γr • a + γn • ∑ i, w i • ⟪ξ i x, a⟫ • ξ i x) (g0 : 0 < g₀) (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, G x a⟫) :
    ∃ (Q : E → Nsp E ι →L[ℝ] E) (R : E → E →L[ℝ] Nsp E ι), Data U s Q R S α ζ ∧ fr Q = G := by
  let b := stdOrthonormalBasis ℝ E
  let q : Fin (Module.finrank ℝ E) ⊕ ι → E → E := Sum.elim (fun k _ => √γr • b k) fun i x => √(γn * w i) • ξ i x
  have hq : ∀ j, BD (q j) := fun j => by
    rcases j with k | i
    · exact BD.const _
    · exact (hξ i).smul _
  have e : fr (famQ q) = G := by
    ext x a
    rw [fam_fr, Fintype.sum_sum_type, hG]
    congr 1
    · have := congrArg (fun u => γr • u) (b.sum_repr' a)
      rw [← this, smul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [q, Sum.elim_inl, real_inner_smul_left, smul_smul]
      congr 1
      rw [mul_right_comm, mul_self_sqrt g1]
    · rw [smul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [q, Sum.elim_inr, real_inner_smul_left, smul_smul]
      congr 1
      rw [mul_right_comm, mul_self_sqrt (mul_nonneg g2 (w0 i)), mul_assoc]
  obtain ⟨R, bR, hR⟩ := fam_inv hq g0 (by rw [e]; exact lo)
  exact ⟨famQ q, R, ⟨hU, gr, hs, α0, inw, fam_bd hq, bR, hR⟩, e⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- **The Poisson equation for the friction matrices of the algorithm.** `three` is the conclusion of the modules `Fric*`. -/
theorem poisson (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (hξ : ∀ i, BD (ξ i)) (w0 : ∀ i, 0 ≤ w i) (g1 : 0 ≤ γr) (g2 : 0 ≤ γn)
    (hG : ∀ x a, G x a = γr • a + γn • ∑ i, w i • ⟪ξ i x, a⟫ • ξ i x) (g0 : 0 < g₀) (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, G x a⟫)
    (three : ∀ (Q : E → Nsp E ι →L[ℝ] E) (R : E → E →L[ℝ] Nsp E ι), Data U s Q R S α ζ →
      ∃ (V : E × E → ℝ) (κ K c θ₀ h₀ : ℝ), Energy s Q V κ K c θ₀ h₀ ∧ Merge s Q V ∧ Keep s Q V) :
    Solv s G (volume.tilted fun x => -U x) := by
  obtain ⟨Q, R, D, e⟩ := data hU gr hs α0 inw hξ w0 g1 g2 hG g0 lo
  obtain ⟨V, κ, K, c, θ₀, h₀, H, hM, hK⟩ := three Q R D
  rw [← e]; exact FripSolve.solv D H hM hK

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- With a refresh friction `γr > 0` the lower bound holds for all fields. -/
theorem refresh_low (w0 : ∀ i, 0 ≤ w i) (g2 : 0 ≤ γn)
    (hG : ∀ x a, G x a = γr • a + γn • ∑ i, w i • ⟪ξ i x, a⟫ • ξ i x) (x a : E) : γr * ‖a‖ ^ 2 ≤ ⟪a, G x a⟫ := by
  rw [hG, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, inner_sum]
  have : 0 ≤ ∑ i, ⟪a, w i • ⟪ξ i x, a⟫ • ξ i x⟫ := sum_nonneg fun i _ => by
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm a]
    exact mul_nonneg (w0 i) (mul_self_nonneg _)
  nlinarith [mul_nonneg g2 this]

/-- **The Poisson equation with a refresh friction** `γr > 0`: no other condition on the fields than bounded derivatives. -/
theorem poisson_refresh (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (hξ : ∀ i, BD (ξ i)) (w0 : ∀ i, 0 ≤ w i) (g1 : 0 < γr) (g2 : 0 ≤ γn)
    (hG : ∀ x a, G x a = γr • a + γn • ∑ i, w i • ⟪ξ i x, a⟫ • ξ i x)
    (three : ∀ (Q : E → Nsp E ι →L[ℝ] E) (R : E → E →L[ℝ] Nsp E ι), Data U s Q R S α ζ →
      ∃ (V : E × E → ℝ) (κ K c θ₀ h₀ : ℝ), Energy s Q V κ K c θ₀ h₀ ∧ Merge s Q V ∧ Keep s Q V) :
    Solv s G (volume.tilted fun x => -U x) :=
  poisson hU gr hs α0 inw hξ w0 g1.le g2 hG g1 (refresh_low w0 g2 hG) three

section example_

/-- The friction matrix with one field, the bounded score `σ(-⟪a, x⟫) a` of logistic regression. -/
noncomputable def Gx (a x : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (innerSL ℝ (LogisticBias.score a 1 x)).smulRight (LogisticBias.score a 1 x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Gx_apply (a x b : E) : Gx a x b = (1 : ℝ) • b + (1 : ℝ) • ∑ _i : Fin 1, (1 : ℝ) • ⟪LogisticBias.score a 1 x, b⟫ •
    LogisticBias.score a 1 x := by simp [Gx]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **This friction matrix is not constant.** -/
theorem varies {a : E} (ha : a ≠ 0) : Gx a 0 ≠ Gx a a := by
  intro h
  have e := congrArg (fun T : E →L[ℝ] E => ⟪a, T a⟫) h
  have n0 : 0 < ‖a‖ ^ 2 := by have := norm_pos_iff.mpr ha; positivity
  simp only [Gx, _root_.add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    LogisticBias.score, mul_one, one_mul, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    inner_zero_right, neg_zero] at e
  have p0 := Real.sigmoid_pos (0 : ℝ)
  have p1 := Real.sigmoid_pos (-‖a‖ ^ 2)
  have q : sigmoid 0 ^ 2 = sigmoid (-‖a‖ ^ 2) ^ 2 := by
    have : 0 < (‖a‖ ^ 2) ^ 2 := by positivity
    refine mul_right_cancel₀ this.ne' ?_
    linear_combination e
  have := Real.sigmoid_injective ((sq_eq_sq₀ p0.le p1.le).mp q)
  linarith

/-- **One instance**: the target `N(0, I)` and the friction matrix `Gx a`, which is not constant for `a ≠ 0`. -/
theorem inst (a : E) (three : ∀ (S : ℕ → ℝ) (α ζ : ℝ) (Q : E → Nsp E (Fin 1) →L[ℝ] E) (R : E → E →L[ℝ] Nsp E (Fin 1)),
      Data (fun x : E => ‖x‖ ^ 2 / 2) (fun x => -x) Q R S α ζ →
      ∃ (V : E × E → ℝ) (κ K c θ₀ h₀ : ℝ), Energy (fun x => -x) Q V κ K c θ₀ h₀ ∧ Merge (fun x => -x) Q V ∧ Keep (fun x => -x) Q V) :
    Solv (fun x : E => -x) (Gx a) (volume.tilted fun x : E => -(‖x‖ ^ 2 / 2)) := by
  obtain ⟨S, hS⟩ := HypoGrad.half_force (E := E)
  exact poisson_refresh (S := S) (α := 1) (ζ := 0) (ι := Fin 1) (ξ := fun _ => LogisticBias.score a 1) (w := fun _ => 1)
    (contDiff_id.norm_sq ℝ |>.div_const 2) HypoGrad.half_sq hS one_pos HypoGrad.half_inw (fun _ => LogisticBias.score_bd a 1)
    (fun _ => zero_le_one) one_pos zero_le_one (Gx_apply a) (three S 1 0)

end example_

end RTS.FripEx
