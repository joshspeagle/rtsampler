import Mathlib

/-!
# Functions of a symmetric matrix (paper on the thermostat: `sec:relation`)

The kicks of mCCAdL and NOGIN contain the matrices `exp (-Z/2)` and `(I + Z/4)⁻¹` for a positive semidefinite matrix `Z`. `IsFn Z f F` says
that the matrix `F` is `f(Z)`: every eigenvector of `Z` with the eigenvalue `l ≥ 0` is an eigenvector of `F` with the eigenvalue `f l`.

* `norm_le`, `form_le`: an inequality between two functions on `[0, ∞)` is an inequality between the two matrices.
* `isFn_exp`, `isFn_inverse`: the exponential and the inverse.
* `balanced t Z`: the matrix `f(Z)` with `f(z) = (1 - t - z/4) / (1 + t + z/4)`, by which NOGIN damps the velocity (`isFn_balanced`).
-/

open scoped RealInnerProductSpace
open Finset

set_option linter.unusedSectionVars false

namespace RTS.OtherKicks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `Z` is a positive semidefinite matrix. -/
structure Psd (Z : E →L[ℝ] E) : Prop where
  sym : ∀ x y, ⟪Z x, y⟫ = ⟪x, Z y⟫
  pos : ∀ x, 0 ≤ ⟪Z x, x⟫

/-- The matrix `F` is `f(Z)`, for a positive semidefinite matrix `Z`: it has the eigenvectors of `Z`, with the eigenvalues `f l`. -/
def IsFn (Z : E →L[ℝ] E) (f : ℝ → ℝ) (F : E →L[ℝ] E) : Prop := ∀ l x, 0 ≤ l → Z x = l • x → F x = f l • x

variable {Z F G : E →L[ℝ] E} {f g : ℝ → ℝ}

theorem Psd.zero : Psd (0 : E →L[ℝ] E) := ⟨fun x y => by simp, fun x => by simp⟩

theorem Psd.smul (hZ : Psd Z) {c : ℝ} (hc : 0 ≤ c) : Psd (c • Z) :=
  ⟨fun x y => by simp [inner_smul_left, inner_smul_right, hZ.sym x y], fun x => by simpa [inner_smul_left] using mul_nonneg hc (hZ.pos x)⟩

/-- A product of functions of `Z`. -/
theorem IsFn.mul (hF : IsFn Z f F) (hG : IsFn Z g G) : IsFn Z (fun l => f l * g l) (F * G) := fun l x l0 hx => by
  change F (G x) = _
  rw [hG l x l0 hx, map_smul, hF l x l0 hx, smul_smul, mul_comm]

/-- The exponential of a matrix on an eigenvector. -/
theorem exp_eigen [CompleteSpace E] {A : E →L[ℝ] E} {l : ℝ} {x : E} (h : A x = l • x) : NormedSpace.exp A x = Real.exp l • x := by
  have p : ∀ k : ℕ, (A ^ k) x = l ^ k • x := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      change (A ^ k) (A x) = _
      rw [h, map_smul, ih, smul_smul, pow_succ']
  have s1 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • A ^ k) (NormedSpace.exp A) := by
    rw [NormedSpace.exp_eq_tsum ℝ]; exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) A).hasSum
  have s2 := (ContinuousLinearMap.apply ℝ E x).hasSum s1
  have s3 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • l ^ k) • x) (NormedSpace.exp l • x) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) l).hasSum.smul_const x
  rw [Real.exp_eq_exp_ℝ]
  refine s2.unique (s3.congr_fun fun k => ?_)
  change ((k.factorial : ℝ)⁻¹ • A ^ k) x = _
  rw [smul_apply, p, smul_smul, smul_eq_mul]

/-- `exp (c Z)` is a function of `Z`. -/
theorem isFn_exp [CompleteSpace E] (Z : E →L[ℝ] E) (c : ℝ) : IsFn Z (fun l => Real.exp (c * l)) (NormedSpace.exp (c • Z)) :=
  fun l x _ hx => exp_eigen (by rw [smul_apply, hx, smul_smul])

variable [FiniteDimensional ℝ E]

/-- An orthonormal basis of eigenvectors. -/
theorem Psd.exists_basis (hZ : Psd Z) : ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (l : Fin (Module.finrank ℝ E) → ℝ),
    ∀ i, 0 ≤ l i ∧ Z (b i) = l i • b i := by
  have s : (Z : E →ₗ[ℝ] E).IsSymmetric := hZ.sym
  refine ⟨s.eigenvectorBasis rfl, s.eigenvalues rfl, fun i => ?_⟩
  have e : Z (s.eigenvectorBasis rfl i) = s.eigenvalues rfl i • s.eigenvectorBasis rfl i := s.apply_eigenvectorBasis rfl i
  refine ⟨?_, e⟩
  have := hZ.pos (s.eigenvectorBasis rfl i)
  rwa [e, real_inner_smul_left, real_inner_self_eq_norm_sq, (s.eigenvectorBasis rfl).orthonormal.1 i, one_pow, mul_one] at this

/-- The coordinates of `f(Z) x` in a basis of eigenvectors. -/
theorem IsFn.coord {ι : Type*} [Fintype ι] (hF : IsFn Z f F) {b : OrthonormalBasis ι ℝ E} {l : ι → ℝ}
    (hb : ∀ i, 0 ≤ l i ∧ Z (b i) = l i • b i) (x : E) (i : ι) : ⟪b i, F x⟫ = f (l i) * ⟪b i, x⟫ := by
  classical
  have h : ∀ j, F (b j) = f (l j) • b j := fun j => hF _ _ (hb j).1 (hb j).2
  have e : F x = ∑ j, (⟪b j, x⟫ * f (l j)) • b j := by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    exact sum_congr rfl fun j _ => by rw [map_smul, h, smul_smul, b.repr_apply_apply]
  rw [e, b.orthonormal.inner_right_fintype, mul_comm]

/-- **Inequalities between functions**, for the length of a vector. -/
theorem norm_le (hZ : Psd Z) (hF : IsFn Z f F) (hG : IsFn Z g G) (h : ∀ l, 0 ≤ l → |f l| ≤ |g l|) (x : E) : ‖F x‖ ≤ ‖G x‖ := by
  obtain ⟨b, l, hb⟩ := hZ.exists_basis
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right]
  refine sum_le_sum fun i _ => ?_
  rw [hF.coord hb, hG.coord hb, norm_mul, norm_mul, mul_pow, mul_pow]
  have := h _ (hb i).1
  simp only [Real.norm_eq_abs]
  gcongr

/-- **Inequalities between functions**, for the quadratic form. -/
theorem form_le (hZ : Psd Z) (hF : IsFn Z f F) (hG : IsFn Z g G) (h : ∀ l, 0 ≤ l → f l ≤ g l) (x : E) : ⟪F x, x⟫ ≤ ⟪G x, x⟫ := by
  obtain ⟨b, l, hb⟩ := hZ.exists_basis
  rw [← b.sum_inner_mul_inner, ← b.sum_inner_mul_inner]
  refine sum_le_sum fun i _ => ?_
  rw [real_inner_comm (b i) (F x), real_inner_comm (b i) (G x), hF.coord hb, hG.coord hb]
  nlinarith [mul_le_mul_of_nonneg_right (h _ (hb i).1) (mul_self_nonneg ⟪b i, x⟫)]

/-- A function of `Z` is a symmetric matrix. -/
theorem IsFn.sym (hZ : Psd Z) (hF : IsFn Z f F) (x y : E) : ⟪F x, y⟫ = ⟪x, F y⟫ := by
  obtain ⟨b, l, hb⟩ := hZ.exists_basis
  rw [← b.sum_inner_mul_inner, ← b.sum_inner_mul_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (b i) (F x), hF.coord hb, hF.coord hb, real_inner_comm (b i) x]
  ring

/-- `a I + c Z` is invertible for `a > 0` and `c ≥ 0`. -/
theorem Psd.isUnit (hZ : Psd Z) {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) : IsUnit (a • (1 : E →L[ℝ] E) + c • Z) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have inj : Function.Injective (a • (1 : E →L[ℝ] E) + c • Z) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have e : ⟪(a • (1 : E →L[ℝ] E) + c • Z) x, x⟫ = a * ‖x‖ ^ 2 + c * ⟪Z x, x⟫ := by
      change ⟪a • x + c • Z x, x⟫ = _
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [hx, inner_zero_left] at e
    have p := mul_nonneg hc (hZ.pos x)
    have : ‖x‖ ^ 2 = 0 := by nlinarith [mul_nonneg ha.le (sq_nonneg ‖x‖)]
    simpa using this
  exact ⟨inj, LinearMap.injective_iff_surjective (f := ((a • (1 : E →L[ℝ] E) + c • Z : E →L[ℝ] E) : E →ₗ[ℝ] E)).mp inj⟩

/-- `(a I + c Z)⁻¹` is a function of `Z`. -/
theorem isFn_inverse (hZ : Psd Z) {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    IsFn Z (fun l => (a + c * l)⁻¹) (Ring.inverse (a • (1 : E →L[ℝ] E) + c • Z)) := fun l x l0 hx => by
  have u := congrArg (fun T : E →L[ℝ] E => T x) (Ring.inverse_mul_cancel _ (hZ.isUnit ha hc))
  change Ring.inverse (a • (1 : E →L[ℝ] E) + c • Z) (a • x + c • Z x) = x at u
  rw [hx, smul_smul, ← add_smul, map_smul] at u
  have p : a + c * l ≠ 0 := by positivity
  change Ring.inverse (a • (1 : E →L[ℝ] E) + c • Z) x = (a + c * l)⁻¹ • x
  conv_rhs => rw [← u]
  rw [smul_smul, inv_mul_cancel₀ p, one_smul]

/-! ### The matrix of NOGIN -/

/-- **The matrix by which NOGIN damps the velocity**, `f(Z)` with `f(z) = (1 - t - z/4) / (1 + t + z/4)`. -/
noncomputable def balanced (t : ℝ) (Z : E →L[ℝ] E) : E →L[ℝ] E :=
  ((1 - t) • (1 : E →L[ℝ] E) - (1 / 4 : ℝ) • Z) * Ring.inverse ((1 + t) • (1 : E →L[ℝ] E) + (1 / 4 : ℝ) • Z)

theorem isFn_balanced (hZ : Psd Z) {t : ℝ} (ht : 0 ≤ t) : IsFn Z (fun l => (1 - t - l / 4) / (1 + t + l / 4)) (balanced t Z) := by
  have a : IsFn Z (fun l => 1 - t - l / 4) ((1 - t) • (1 : E →L[ℝ] E) - (1 / 4 : ℝ) • Z) := fun l x _ hx => by
    change (1 - t) • x - (1 / 4 : ℝ) • Z x = _
    rw [hx]; module
  have b := a.mul (isFn_inverse hZ (by linarith : 0 < 1 + t) (by norm_num : (0 : ℝ) ≤ 1 / 4))
  intro l x l0 hx
  rw [balanced, b l x l0 hx]
  congr 1
  rw [div_eq_mul_inv]; ring_nf

/-- The inverse and `balanced` depend continuously on `Z`. -/
theorem continuous_balanced {X : Type*} [TopologicalSpace X] {Y : X → E →L[ℝ] E} (cY : Continuous Y) (hY : ∀ x, Psd (Y x)) {t : ℝ}
    (ht : 0 ≤ t) : Continuous fun x => balanced t (Y x) := by
  refine Continuous.mul (by fun_prop) (continuous_iff_continuousAt.mpr fun x => ?_)
  obtain ⟨u, hu⟩ := (hY x).isUnit (by linarith : 0 < 1 + t) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have c := NormedRing.inverse_continuousAt u
  rw [hu] at c
  exact c.comp (f := fun x => (1 + t) • (1 : E →L[ℝ] E) + (1 / 4 : ℝ) • Y x) (by fun_prop)

end RTS.OtherKicks
