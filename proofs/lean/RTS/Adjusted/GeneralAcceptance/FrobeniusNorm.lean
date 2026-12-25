import RTS.Adjusted.GeneralAcceptance.AcceptanceDefs

/-!
# The Frobenius norm of linear maps (paper: `thm:acceptance`)

`AccDefs.fro A = ∑ᵢ |A bᵢ|²` is the squared Frobenius norm of a linear map `A` of a Euclidean space, computed in `stdOrthonormalBasis`. This
module collects its general properties. Nothing here is special to the sampler, except the two lemmas at the end on the class `Smo`.

* Every orthonormal basis gives the same number (`fro_eq`), and `A` and its adjoint have the same number (`fro_adj`).
* The root `√(fro A)` is the norm of the vector `vec A = (A bᵢ)ᵢ` (`norm_vec`). So it satisfies the triangle inequality (`root_add_le`,
  `root_sub_le`), and `fro` is continuous (`fro_cont`).
* The Cauchy-Schwarz inequality `|∑ᵢ ⟪A bᵢ, B bᵢ⟫| ≤ √(fro A) √(fro B)` (`inner_le`), and its version for traces (`trace_le`).
* Composition with a map `J` that satisfies `|J x| ≤ κ |x|` costs the factor `κ²` on either side (`fro_comp_le`, `fro_left_le`).
* A family of linear maps with the Lipschitz constant `N` in the Frobenius norm has directional derivatives of Frobenius norm at most `N`
  (`deriv_le`). For a target of the class `Smo` this bounds the third derivative of the potential (`third_le`).
* The projection `tan u` on the tangent space of the unit sphere at `u`, and sums over this space (`tan_norm`, `sum_tan`,
  `fro_tan_le`).
-/

open Finset Filter Topology
open scoped RealInnerProductSpace InnerProduct

namespace RTS.AccFro

open AccDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι κ' : Type*} [Fintype ι] [Fintype κ']

/-! ### Independence of the basis -/

/-- The sum of `|A bᵢ|²` over an orthonormal basis equals the sum of `|Aᵀ cⱼ|²` over any other one. -/
theorem sum_adj (A : E →L[ℝ] E) (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ' ℝ E) :
    ∑ i, ‖A (b i)‖ ^ 2 = ∑ j, ‖(A†) (c j)‖ ^ 2 := by
  calc ∑ i, ‖A (b i)‖ ^ 2 = ∑ i, ∑ j, ⟪c j, A (b i)⟫ ^ 2 := sum_congr rfl fun i _ => (c.sum_sq_inner_right _).symm
    _ = ∑ j, ∑ i, ⟪c j, A (b i)⟫ ^ 2 := sum_comm
    _ = _ := sum_congr rfl fun j _ => by
      rw [← b.sum_sq_inner_left]
      exact sum_congr rfl fun i _ => by rw [ContinuousLinearMap.adjoint_inner_left]

/-- **The Frobenius norm in any orthonormal basis.** -/
theorem fro_eq (A : E →L[ℝ] E) (b : OrthonormalBasis ι ℝ E) : fro A = ∑ i, ‖A (b i)‖ ^ 2 := by
  rw [fro, sum_adj A _ b, sum_adj A b b]

/-- A linear map and its adjoint have the same Frobenius norm. -/
theorem fro_adj (A : E →L[ℝ] E) : fro (A†) = fro A := by
  rw [fro_eq A (stdOrthonormalBasis ℝ E), sum_adj A _ (stdOrthonormalBasis ℝ E)]; rfl

/-! ### The root as a norm -/

/-- The vector `(A bᵢ)ᵢ` of the images of the basis, as an element of a Euclidean space. -/
noncomputable def vec : (E →L[ℝ] E) →L[ℝ] PiLp 2 fun _ : Fin (Module.finrank ℝ E) => E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => WithLp.toLp 2 fun i => A (stdOrthonormalBasis ℝ E i)
      map_add' := fun A B => by ext i; simp
      map_smul' := fun c A => by ext i; simp }

/-- The entry `i` of `vec A` is `A bᵢ`. -/
theorem vec_apply (A : E →L[ℝ] E) (i : Fin (Module.finrank ℝ E)) : vec A i = A (stdOrthonormalBasis ℝ E i) := rfl

/-- The squared norm of `vec A` is `fro A`. -/
theorem sq_norm_vec (A : E →L[ℝ] E) : ‖vec A‖ ^ 2 = fro A := by
  rw [PiLp.norm_sq_eq_of_L2]; rfl

/-- The root of `fro A` is the norm of the vector `(A bᵢ)ᵢ`. -/
theorem norm_vec (A : E →L[ℝ] E) : ‖vec A‖ = √(fro A) := by
  rw [← sq_norm_vec, Real.sqrt_sq (norm_nonneg _)]

/-- The Frobenius norm is a continuous function of the linear map. -/
theorem fro_cont : Continuous (fro : (E →L[ℝ] E) → ℝ) := by
  have : (fro : (E →L[ℝ] E) → ℝ) = fun A => ‖vec A‖ ^ 2 := funext fun A => (sq_norm_vec A).symm
  rw [this]; fun_prop

/-- The zero map has the Frobenius norm zero. -/
theorem fro_zero : fro (0 : E →L[ℝ] E) = 0 := by simp [fro]

/-- `A` and `-A` have the same Frobenius norm. -/
theorem fro_neg (A : E →L[ℝ] E) : fro (-A) = fro A := by simp [fro]

/-- A factor `c` multiplies the squared Frobenius norm by `c²`. -/
theorem fro_smul (c : ℝ) (A : E →L[ℝ] E) : fro (c • A) = c ^ 2 * fro A := by
  simp [fro, norm_smul, mul_pow, mul_sum]

/-- The Frobenius distance of two maps is symmetric. -/
theorem fro_sub_comm (A B : E →L[ℝ] E) : fro (A - B) = fro (B - A) := by rw [← fro_neg, neg_sub]

/-- A factor `c` multiplies the Frobenius norm by `|c|`. -/
theorem root_smul (c : ℝ) (A : E →L[ℝ] E) : √(fro (c • A)) = |c| * √(fro A) := by
  rw [fro_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- **The triangle inequality** for the Frobenius norm. -/
theorem root_add_le (A B : E →L[ℝ] E) : √(fro (A + B)) ≤ √(fro A) + √(fro B) := by
  simp only [← norm_vec, map_add]; exact norm_add_le _ _

/-- The triangle inequality for a difference. -/
theorem root_sub_le (A B : E →L[ℝ] E) : √(fro (A - B)) ≤ √(fro A) + √(fro B) := by
  simp only [← norm_vec, map_sub]; exact norm_sub_le _ _

/-- The triangle inequality for squares: `fro (A + B) ≤ 2 fro A + 2 fro B`. -/
theorem fro_add_le (A B : E →L[ℝ] E) : fro (A + B) ≤ 2 * fro A + 2 * fro B := by
  simp only [← sq_norm_vec, map_add]
  nlinarith [norm_add_le (vec A) (vec B), norm_nonneg (vec A + vec B), sq_nonneg (‖vec A‖ - ‖vec B‖)]

/-- The operator norm is at most the Frobenius norm. -/
theorem apply_le (A : E →L[ℝ] E) (x : E) : ‖A x‖ ≤ √(fro A) * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (fro_nonneg A)]; exact sq_le_fro A x

/-- A bound `c²` for `fro A` gives the bound `c` for the Frobenius norm. -/
theorem root_le {A : E →L[ℝ] E} {c : ℝ} (c0 : 0 ≤ c) (h : fro A ≤ c ^ 2) : √(fro A) ≤ c :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq c0)

/-! ### The Cauchy-Schwarz inequality -/

/-- **The Cauchy-Schwarz inequality** for the Frobenius inner product, in any orthonormal basis. -/
theorem inner_le (A B : E →L[ℝ] E) (b : OrthonormalBasis ι ℝ E) : |∑ i, ⟪A (b i), B (b i)⟫| ≤ √(fro A) * √(fro B) := by
  rw [fro_eq A b, fro_eq B b]
  calc |∑ i, ⟪A (b i), B (b i)⟫| ≤ ∑ i, |⟪A (b i), B (b i)⟫| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖A (b i)‖ * ‖B (b i)‖ := sum_le_sum fun i _ => abs_real_inner_le_norm _ _
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The trace of a composition: `|∑ᵢ ⟪bᵢ, A (B bᵢ)⟫| ≤ √(fro A) √(fro B)`. -/
theorem trace_le (A B : E →L[ℝ] E) (b : OrthonormalBasis ι ℝ E) : |∑ i, ⟪b i, A (B (b i))⟫| ≤ √(fro A) * √(fro B) := by
  have h := inner_le (A†) B b
  simp only [ContinuousLinearMap.adjoint_inner_left] at h
  rwa [fro_adj] at h

/-! ### Compositions -/

/-- `fro (J ∘ A) ≤ κ² fro A` if `|J x| ≤ κ |x|`. -/
theorem fro_left_le {J : E →L[ℝ] E} {κ : ℝ} (hJ : ∀ x, ‖J x‖ ≤ κ * ‖x‖) (A : E →L[ℝ] E) : fro (J ∘L A) ≤ κ ^ 2 * fro A := by
  rw [fro, fro, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hJ _) 2

/-- `fro (A ∘ J) ≤ κ² fro A` if `|J x| ≤ κ |x|`. -/
theorem fro_comp_le {J : E →L[ℝ] E} {κ : ℝ} (κ0 : 0 ≤ κ) (hJ : ∀ x, ‖J x‖ ≤ κ * ‖x‖) (A : E →L[ℝ] E) : fro (A ∘L J) ≤ κ ^ 2 * fro A := by
  rw [← fro_adj (A ∘L J), ← fro_adj A, ContinuousLinearMap.adjoint_comp]
  refine fro_left_le (fun x => ?_) _
  have h : ‖J†‖ ≤ κ := by rw [LinearIsometryEquiv.norm_map]; exact J.opNorm_le_bound κ0 hJ
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- The bound of `fro_comp_le` for the Frobenius norm itself: composition with `J` costs the factor `κ`. -/
theorem root_comp_le {J : E →L[ℝ] E} {κ : ℝ} (κ0 : 0 ≤ κ) (hJ : ∀ x, ‖J x‖ ≤ κ * ‖x‖) (A : E →L[ℝ] E) :
    √(fro (A ∘L J)) ≤ κ * √(fro A) := by
  refine (Real.sqrt_le_sqrt (fro_comp_le κ0 hJ A)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq κ0]

/-- The identity has the squared Frobenius norm `D`. -/
theorem fro_id : fro (ContinuousLinearMap.id ℝ E) = Module.finrank ℝ E := by simp [fro]

/-- A map with `|J x| ≤ κ |x|` has `fro J ≤ κ² D`. -/
theorem fro_le_dim {J : E →L[ℝ] E} {κ : ℝ} (hJ : ∀ x, ‖J x‖ ≤ κ * ‖x‖) : fro J ≤ κ ^ 2 * Module.finrank ℝ E := by
  simpa [fro_id] using fro_left_le hJ (ContinuousLinearMap.id ℝ E)

/-! ### The tangent space of the unit sphere -/

/-- The projection `P x = x - ⟪u, x⟫ u` on the tangent space of the unit sphere at `u`. -/
noncomputable def tan (u : E) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (innerSL ℝ u).smulRight u

omit [FiniteDimensional ℝ E] in
/-- The projection as a formula. -/
theorem tan_apply (u x : E) : tan u x = x - ⟪u, x⟫ • u := by simp [tan]

omit [FiniteDimensional ℝ E] in
/-- The projection is orthogonal to `u`. -/
theorem tan_orth {u : E} (hu : ‖u‖ = 1) (x : E) : ⟪u, x - ⟪u, x⟫ • u⟫ = 0 := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]; ring

omit [FiniteDimensional ℝ E] in
/-- The projection on the tangent space at a unit vector does not increase the norm. -/
theorem tan_norm {u : E} (hu : ‖u‖ = 1) (x : E) : ‖x - ⟪u, x⟫ • u‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ⟪u, x⟫]

omit [FiniteDimensional ℝ E] in
/-- The image of the projection `tan u` is orthogonal to `u`. -/
theorem tan_mem {u : E} (hu : ‖u‖ = 1) (x : E) : ⟪u, tan u x⟫ = 0 := by rw [tan_apply]; exact tan_orth hu x

omit [FiniteDimensional ℝ E] in
/-- The projection `tan u` does not increase the norm. -/
theorem tan_le {u : E} (hu : ‖u‖ = 1) (x : E) : ‖tan u x‖ ≤ ‖x‖ := by rw [tan_apply]; exact tan_norm hu x

/-- The sum of `⟪A bᵢ, B P bᵢ⟫` with the projection `P` on the tangent space at `u`: the direction `u` is left out. -/
theorem sum_tan (A B : E →L[ℝ] E) (u : E) (b : OrthonormalBasis ι ℝ E) :
    ∑ i, ⟪A (b i), B (b i - ⟪u, b i⟫ • u)⟫ = ∑ i, ⟪A (b i), B (b i)⟫ - ⟪A u, B u⟫ := by
  have h : ∑ i, ⟪u, b i⟫ • A (b i) = A u := by
    have e := congrArg A (b.sum_repr' u)
    rw [_root_.map_sum] at e
    rw [← e]; exact sum_congr rfl fun i _ => by rw [map_smul, real_inner_comm]
  simp only [map_sub, map_smul, inner_sub_right, real_inner_smul_right, sum_sub_distrib]
  rw [← h, sum_inner]
  simp only [real_inner_smul_left, h]

/-- The projection on the tangent space has the squared Frobenius norm `D - 1`. -/
theorem fro_tan {u : E} (hu : ‖u‖ = 1) : fro (tan u) = Module.finrank ℝ E - 1 := by
  have h := sum_tan (ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ E) u (stdOrthonormalBasis ℝ E)
  have e : ∀ x : E, ‖tan u x‖ ^ 2 = ⟪x, x - ⟪u, x⟫ • u⟫ := fun x => by
    simp only [tan_apply, norm_sub_sq_real, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, hu, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_comm u x]; ring
  rw [fro, sum_congr rfl fun i _ => e _]
  simpa [hu] using h

/-- If `|L z| ≤ κ |z|` for the vectors `z` that are orthogonal to the unit vector `u`, then `fro (L ∘ P) ≤ κ² (D - 1)` with the projection `P` on
the tangent space at `u`. -/
theorem fro_tan_le {u : E} (hu : ‖u‖ = 1) {L : E →L[ℝ] E} {κ : ℝ} (hL : ∀ z, ⟪u, z⟫ = 0 → ‖L z‖ ≤ κ * ‖z‖) :
    fro (L ∘L tan u) ≤ κ ^ 2 * (Module.finrank ℝ E - 1) := by
  rw [← fro_tan hu, fro, fro, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hL _ (tan_mem hu _)) 2

/-- The same for the composition with a further map: `fro (A ∘ L ∘ P) ≤ κ² fro A`. -/
theorem fro_comp_tan_le {u : E} (hu : ‖u‖ = 1) {L : E →L[ℝ] E} {κ : ℝ} (κ0 : 0 ≤ κ) (hL : ∀ z, ⟪u, z⟫ = 0 → ‖L z‖ ≤ κ * ‖z‖) (A : E →L[ℝ] E) :
    fro (A ∘L (L ∘L tan u)) ≤ κ ^ 2 * fro A :=
  fro_comp_le κ0 (fun x => (hL _ (tan_mem hu x)).trans (mul_le_mul_of_nonneg_left (tan_le hu x) κ0)) A

/-! ### Lipschitz families -/

/-- **The derivative of a Lipschitz family.** If `F` has the Lipschitz constant `N` in the Frobenius norm, then its derivative in the direction
`v` has a Frobenius norm of at most `N |v|`. -/
theorem deriv_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : G → E →L[ℝ] E} {F' : G →L[ℝ] E →L[ℝ] E} {x : G} {N : ℝ}
    (N0 : 0 ≤ N) (hF : HasFDerivAt F F' x) (lip : ∀ᶠ y in 𝓝 x, fro (F y - F x) ≤ (N * ‖y - x‖) ^ 2) (v : G) : fro (F' v) ≤ (N * ‖v‖) ^ 2 := by
  have h : HasFDerivAt (fun y => vec (F y)) (vec ∘L F') x := (vec (E := E)).hasFDerivAt.comp x hF
  have b : ‖(vec : (E →L[ℝ] E) →L[ℝ] _) ∘L F'‖ ≤ N := h.le_of_lip' N0 (lip.mono fun y hy => by
    rw [← map_sub, norm_vec]; exact root_le (by positivity) hy)
  rw [← sq_norm_vec]
  exact pow_le_pow_left₀ (norm_nonneg _) ((((vec : (E →L[ℝ] E) →L[ℝ] _) ∘L F').le_opNorm v).trans (by gcongr)) 2

section target
variable [MeasurableSpace E] [BorelSpace E] {U : E → ℝ} {s : E → E} {M N : ℝ}

/-- **The third derivative of the potential** of a target of the class `Smo` has a Frobenius norm of at most `N |z|` in every direction `z`. -/
theorem third_le (T : Smo U s M N) (x z : E) : fro (fderiv ℝ (fderiv ℝ s) x z) ≤ (N * ‖z‖) ^ 2 :=
  deriv_le T.N0 (((T.C2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x).hasFDerivAt
    (.of_forall fun y => T.hes y x) z

/-- The same bound for the roots, for the Hessian at two points. -/
theorem root_hes (T : Smo U s M N) (x y : E) : √(fro (fderiv ℝ s x - fderiv ℝ s y)) ≤ N * ‖x - y‖ :=
  root_le (mul_nonneg T.N0 (norm_nonneg _)) (T.hes x y)

end target

end RTS.AccFro
