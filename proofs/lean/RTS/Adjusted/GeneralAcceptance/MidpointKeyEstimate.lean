import RTS.Adjusted.GeneralAcceptance.FrobeniusNorm
import RTS.Adjusted.GeneralAcceptance.SphereCalculus

/-!
# The key estimate at a midpoint (paper: `thm:acceptance`)

The potential `U` has the gradient `-s` and the Hessian `H = -Ds`. Let `p` and `q` be two maps of the sphere of directions into the space, and
`B u = Ds (p u) - Ds (q u)`, a symmetric matrix that depends on the direction `u`. A bound of `|B u u|` through the operator norm loses a factor
`√D`. The theorem `key` shows that the mean over the sphere does not lose it:

`d ∫ |B u u|² ≤ ((2 l + 2 m) N)²`, `d = D - 1`,

if the derivatives of `p` and `q` along the sphere have a norm of at most `l`, and `|p - q| ≤ 2 m`. The proof is the divergence theorem on the
sphere for the field `V u = B u (B u u)`, because `u · V u = |B u u|²`. The divergence has three parts. Each of them is a trace that contains
the third derivative of `U`. This derivative is symmetric in its three arguments, and the trace is at most a product of two Frobenius norms.

* `hess_sym`, `third_swap`, `third_sym`: the symmetry of the second and the third derivative.
* `div_le`: the bound of the divergence at one direction.
* `key`: the estimate.
-/

open MeasureTheory Measure Real Finset
open scoped RealInnerProductSpace

namespace RTS.AccPointKey

open Sampler AccDefs AccFro

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map `J` that scales tangent vectors by at most `l` satisfies `√(fro (J ∘ P)) ≤ l √(D - 1)`, with the projection `P` on the tangent space. -/
theorem root_comp_tan {u : E} (hu : ‖u‖ = 1) {J : E →L[ℝ] E} {l : ℝ} (l0 : 0 ≤ l) (hJ : ∀ v, ⟪u, v⟫ = 0 → ‖J v‖ ≤ l * ‖v‖) :
    √(fro (J ∘L tan u)) ≤ l * √(cod E) := by
  have hD : 1 ≤ Module.finrank ℝ E := by
    have : Nontrivial E := ⟨u, 0, fun h => by simp [h] at hu⟩
    exact Module.finrank_pos
  refine root_le (by positivity) ((fro_tan_le hu hJ).trans_eq ?_)
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg _), cod, Nat.cast_sub hD, Nat.cast_one]

variable [MeasurableSpace E] [BorelSpace E] {U : E → ℝ} {s : E → E} {M N : ℝ}

/-! ### Symmetry of the derivatives of the potential -/

/-- The Hessian of the potential is symmetric. -/
theorem hess_sym (T : Smo U s M N) (x a c : E) : ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫ := by
  have h1 : ∀ y, HasFDerivAt U (-(innerSL ℝ (s y))) y := fun y =>
    (T.grad y).hasFDerivAt.congr_fderiv (by ext w; simp)
  have h2 : HasFDerivAt (fun y => -(innerSL ℝ (s y))) (-((innerSL ℝ).comp (fderiv ℝ s x))) x :=
    (((innerSL ℝ).hasFDerivAt).comp x ((T.C1.differentiable one_ne_zero x).hasFDerivAt)).neg
  have k : -⟪fderiv ℝ s x a, c⟫ = -⟪fderiv ℝ s x c, a⟫ := second_derivative_symmetric h1 h2 a c
  rw [neg_inj.mp k, real_inner_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hess_diff (hs : ContDiff ℝ 2 s) (x : E) : HasFDerivAt (fderiv ℝ s) (fderiv ℝ (fderiv ℝ s) x) x :=
  ((hs.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt

/-- The third derivative of the potential does not change if two of its arguments are exchanged: the direction and the first argument. -/
theorem third_swap (T : Smo U s M N) (x a c : E) : fderiv ℝ (fderiv ℝ s) x a c = fderiv ℝ (fderiv ℝ s) x c a :=
  second_derivative_symmetric (fun y => (T.C1.differentiable one_ne_zero y).hasFDerivAt) (hess_diff T.C2 x) a c

/-- The third derivative of the potential is symmetric as a matrix, for every direction `k`. -/
theorem third_sym (T : Smo U s M N) (x k a c : E) : ⟪fderiv ℝ (fderiv ℝ s) x k a, c⟫ = ⟪a, fderiv ℝ (fderiv ℝ s) x k c⟫ := by
  have d := hess_diff T.C2 x
  have h1 : HasFDerivAt (fun y => ⟪fderiv ℝ s y a, c⟫) _ x := (d.clm_apply (hasFDerivAt_const a x)).inner ℝ (hasFDerivAt_const c x)
  have h2 : HasFDerivAt (fun y => ⟪a, fderiv ℝ s y c⟫) _ x := (hasFDerivAt_const a x).inner ℝ (d.clm_apply (hasFDerivAt_const c x))
  rw [show (fun y => ⟪fderiv ℝ s y a, c⟫) = fun y => ⟪a, fderiv ℝ s y c⟫ from funext fun y => hess_sym T y a c] at h1
  simpa using congrArg (fun L : E →L[ℝ] ℝ => L k) (h1.unique h2)

/-! ### The divergence at one direction -/

/-- The part of the divergence in which the third derivative acts on the vector `z`: `|∑ᵢ bᵢ · T[J P bᵢ] z| ≤ l √d N |z|`. -/
theorem trace_one (T : Smo U s M N) (x z : E) {u : E} (hu : ‖u‖ = 1) {J : E →L[ℝ] E} {l : ℝ} (l0 : 0 ≤ l)
    (hJ : ∀ v, ⟪u, v⟫ = 0 → ‖J v‖ ≤ l * ‖v‖) :
    |∑ i, ⟪stdOrthonormalBasis ℝ E i, fderiv ℝ (fderiv ℝ s) x (J (tan u (stdOrthonormalBasis ℝ E i))) z⟫| ≤ l * √(cod E) * (N * ‖z‖) := by
  have e : ∀ i, ⟪stdOrthonormalBasis ℝ E i, fderiv ℝ (fderiv ℝ s) x (J (tan u (stdOrthonormalBasis ℝ E i))) z⟫ =
      ⟪fderiv ℝ (fderiv ℝ s) x z (stdOrthonormalBasis ℝ E i), (J ∘L tan u) (stdOrthonormalBasis ℝ E i)⟫ := fun i => by
    rw [third_swap T, third_sym T]; rfl
  rw [sum_congr rfl fun i _ => e i, mul_comm (l * _)]
  refine (inner_le _ _ _).trans (mul_le_mul (root_le (mul_nonneg T.N0 (norm_nonneg _)) (third_le T x z)) (root_comp_tan hu l0 hJ) (sqrt_nonneg _)
    (mul_nonneg T.N0 (norm_nonneg _)))

/-- The part of the divergence in which the third derivative acts on `u`: `|∑ᵢ A bᵢ · T[J P bᵢ] u| ≤ l √(fro A) N`. -/
theorem trace_two (T : Smo U s M N) (x : E) (A : E →L[ℝ] E) {u : E} (hu : ‖u‖ = 1) {J : E →L[ℝ] E} {l : ℝ} (l0 : 0 ≤ l)
    (hJ : ∀ v, ⟪u, v⟫ = 0 → ‖J v‖ ≤ l * ‖v‖) :
    |∑ i, ⟪A (stdOrthonormalBasis ℝ E i), fderiv ℝ (fderiv ℝ s) x (J (tan u (stdOrthonormalBasis ℝ E i))) u⟫| ≤ √(fro A) * (l * N) := by
  have e : ∀ i, ⟪A (stdOrthonormalBasis ℝ E i), fderiv ℝ (fderiv ℝ s) x (J (tan u (stdOrthonormalBasis ℝ E i))) u⟫ =
      ⟪A (stdOrthonormalBasis ℝ E i), (fderiv ℝ (fderiv ℝ s) x u ∘L (J ∘L tan u)) (stdOrthonormalBasis ℝ E i)⟫ := fun i => by
    rw [third_swap T]; rfl
  have n : fro (fderiv ℝ (fderiv ℝ s) x u ∘L (J ∘L tan u)) ≤ (l * N) ^ 2 := by
    refine (fro_comp_tan_le hu l0 hJ _).trans ?_
    have := third_le T x u
    rw [hu, mul_one] at this
    rw [mul_pow]; gcongr
  rw [sum_congr rfl fun i _ => e i]
  exact (inner_le _ _ _).trans (mul_le_mul_of_nonneg_left (root_le (mul_nonneg l0 T.N0) n) (sqrt_nonneg _))

/-- **The divergence of `V u = B u (B u u)` at one direction.** Here `A = Ds x - Ds y` is the value of `B`, and `J`, `J'` are the derivatives of
the two maps. -/
theorem div_le (T : Smo U s M N) (x y : E) {u : E} (hu : ‖u‖ = 1) {J J' : E →L[ℝ] E} {l : ℝ} (l0 : 0 ≤ l)
    (hJ : ∀ v, ⟪u, v⟫ = 0 → ‖J v‖ ≤ l * ‖v‖) (hJ' : ∀ v, ⟪u, v⟫ = 0 → ‖J' v‖ ≤ l * ‖v‖) :
    let A := fderiv ℝ s x - fderiv ℝ s y
    let K := fun v => fderiv ℝ (fderiv ℝ s) x (J v) - fderiv ℝ (fderiv ℝ s) y (J' v)
    ∑ i, ⟪stdOrthonormalBasis ℝ E i, A (A (tan u (stdOrthonormalBasis ℝ E i)) + K (tan u (stdOrthonormalBasis ℝ E i)) u) +
      K (tan u (stdOrthonormalBasis ℝ E i)) (A u)⟫ ≤ fro A + 2 * l * N * √(fro A) + 2 * l * √(cod E) * N * ‖A u‖ := by
  intro A K
  have sA : ∀ a c, ⟪a, A c⟫ = ⟪A a, c⟫ := fun a c => by
    simp only [A, _root_.sub_apply, inner_sub_left, inner_sub_right, hess_sym T]
  have e : ∀ i, ⟪stdOrthonormalBasis ℝ E i, A (A (tan u (stdOrthonormalBasis ℝ E i)) + K (tan u (stdOrthonormalBasis ℝ E i)) u) +
      K (tan u (stdOrthonormalBasis ℝ E i)) (A u)⟫ = ⟪A (stdOrthonormalBasis ℝ E i), A (stdOrthonormalBasis ℝ E i - ⟪u, stdOrthonormalBasis ℝ E i⟫ • u)⟫ +
      (⟪A (stdOrthonormalBasis ℝ E i), fderiv ℝ (fderiv ℝ s) x (J (tan u (stdOrthonormalBasis ℝ E i))) u⟫ -
        ⟪A (stdOrthonormalBasis ℝ E i), fderiv ℝ (fderiv ℝ s) y (J' (tan u (stdOrthonormalBasis ℝ E i))) u⟫) +
      (⟪stdOrthonormalBasis ℝ E i, fderiv ℝ (fderiv ℝ s) x (J (tan u (stdOrthonormalBasis ℝ E i))) (A u)⟫ -
        ⟪stdOrthonormalBasis ℝ E i, fderiv ℝ (fderiv ℝ s) y (J' (tan u (stdOrthonormalBasis ℝ E i))) (A u)⟫) := fun i => by
    rw [inner_add_right, sA, inner_add_right, ← tan_apply]
    simp only [K, _root_.sub_apply, inner_sub_right]
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_tan]
  have a1 : ∑ i, ⟪A (stdOrthonormalBasis ℝ E i), A (stdOrthonormalBasis ℝ E i)⟫ = fro A := sum_congr rfl fun i _ => real_inner_self_eq_norm_sq _
  have a2 : 0 ≤ ⟪A u, A u⟫ := real_inner_self_nonneg
  have b1 := abs_le.mp (trace_two T x A hu l0 hJ)
  have b2 := abs_le.mp (trace_two T y A hu l0 hJ')
  have c1 := abs_le.mp (trace_one T x (A u) hu l0 hJ)
  have c2 := abs_le.mp (trace_one T y (A u) hu l0 hJ')
  rw [a1]
  linarith [b1.2, b2.1, c1.2, c2.1]

/-! ### The mean over the sphere -/

/-- A continuous function on the sphere is square integrable. -/
theorem memLp_dir [Nontrivial E] {f : Dir E → ℝ} (hf : Continuous f) : MemLp f 2 (unif E) :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr (AccSphere.int_dir (hf.pow 2))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Jensen's inequality for the square. -/
theorem sq_mean_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  have h := ProbabilityTheory.variance_nonneg f μ
  rw [ProbabilityTheory.variance_eq_sub hf] at h
  simpa using h

/-- **The key estimate.** For two maps `p`, `q` of the sphere of directions into the space, with derivatives of norm at most `l` along the sphere and
with `|p - q| ≤ 2 m`, the matrix `B u = Ds (p u) - Ds (q u)` satisfies `d ∫ |B u u|² ≤ ((2 l + 2 m) N)²`. -/
theorem key [Nontrivial E] (T : Smo U s M N) {p q : E → E} (hp : ∀ u : Dir E, ContDiffAt ℝ 1 p u) (hq : ∀ u : Dir E, ContDiffAt ℝ 1 q u) {l m : ℝ}
    (l0 : 0 ≤ l) (m0 : 0 ≤ m) (dp : ∀ (u : Dir E) (v : E), ⟪(u : E), v⟫ = 0 → ‖fderiv ℝ p u v‖ ≤ l * ‖v‖)
    (dq : ∀ (u : Dir E) (v : E), ⟪(u : E), v⟫ = 0 → ‖fderiv ℝ q u v‖ ≤ l * ‖v‖) (pq : ∀ u : Dir E, ‖p u - q u‖ ≤ 2 * m) :
    cod E * ∫ u : Dir E, ‖(fderiv ℝ s (p u) - fderiv ℝ s (q u)) u‖ ^ 2 ∂unif E ≤ ((2 * l + 2 * m) * N) ^ 2 := by
  have N0 := T.N0
  obtain ⟨B, hB⟩ : ∃ B : E → E →L[ℝ] E, B = fun u => fderiv ℝ s (p u) - fderiv ℝ s (q u) := ⟨_, rfl⟩
  have eB : ∀ u : E, fderiv ℝ s (p u) - fderiv ℝ s (q u) = B u := fun u => by rw [hB]
  simp only [eB]
  have cH : ContDiff ℝ 1 (fderiv ℝ s) := T.C2.fderiv_right (by norm_num)
  have cB : ∀ u : Dir E, ContDiffAt ℝ 1 B u := fun u => by
    rw [hB]; exact (cH.contDiffAt.comp (u : E) (hp u)).sub (cH.contDiffAt.comp (u : E) (hq u))
  have cBu : ∀ u : Dir E, ContDiffAt ℝ 1 (fun u => B u u) u := fun u => (cB u).clm_apply contDiffAt_id
  have cV : ∀ u : Dir E, ContDiffAt ℝ 1 (fun u => B u (B u u)) u := fun u => (cB u).clm_apply (cBu u)
  have h := AccSphere.div cV
  -- the left side is the mean of `|B u u|²`
  have sB : ∀ u a c, ⟪a, B u c⟫ = ⟪B u a, c⟫ := fun u a c => by
    simp only [hB, _root_.sub_apply, inner_sub_left, inner_sub_right, hess_sym T]
  have e1 : ∀ u : Dir E, ⟪(u : E), B u (B u u)⟫ = ‖B u u‖ ^ 2 := fun u => by rw [sB, real_inner_self_eq_norm_sq]
  simp only [e1] at h
  -- the bound of the divergence
  have fB : ∀ u : Dir E, √(fro (B u)) ≤ 2 * m * N := fun u => by
    rw [hB]
    refine (root_hes T _ _).trans ?_
    rw [mul_comm N]; exact mul_le_mul_of_nonneg_right (pq u) N0
  have b1 : ∀ u : Dir E, ∑ i, ⟪stdOrthonormalBasis ℝ E i, fderiv ℝ (fun u => B u (B u u)) u
      (stdOrthonormalBasis ℝ E i - ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ • (u : E))⟫ ≤ (2 * m * N) ^ 2 + 2 * l * N * (2 * m * N) + 2 * l * √(cod E) * N * ‖B u u‖ := fun u => by
    have hu : ‖(u : E)‖ = 1 := norm_dir u
    have d1 : HasFDerivAt B ((fderiv ℝ (fderiv ℝ s) (p u)).comp (fderiv ℝ p u) - (fderiv ℝ (fderiv ℝ s) (q u)).comp (fderiv ℝ q u)) u := by
      rw [hB]
      exact ((hess_diff T.C2 (p u)).comp (u : E) ((hp u).differentiableAt one_ne_zero).hasFDerivAt).sub
        ((hess_diff T.C2 (q u)).comp (u : E) ((hq u).differentiableAt one_ne_zero).hasFDerivAt)
    have d0 : HasFDerivAt (fun u : E => u) (ContinuousLinearMap.id ℝ E) u := hasFDerivAt_id _
    have d3 := d1.clm_apply (d1.clm_apply d0)
    have k := div_le T (p u) (q u) hu l0 (dp u) (dq u)
    simp only [eB] at k
    have f0 := sqrt_nonneg (fro (B u))
    have f1 : fro (B u) ≤ (2 * m * N) ^ 2 := by
      rw [← sq_sqrt (fro_nonneg (B u))]; exact pow_le_pow_left₀ f0 (fB u) 2
    have f2 : 2 * l * N * √(fro (B u)) ≤ 2 * l * N * (2 * m * N) := mul_le_mul_of_nonneg_left (fB u) (by positivity)
    refine (le_of_eq (sum_congr rfl fun i _ => ?_)).trans (k.trans (by linarith))
    rw [HasFDerivAt.fderiv d3]
    simp [tan_apply]
  have c1 : Continuous fun u : Dir E => ‖B u u‖ := (AccSphere.cont_dir fun u => (cBu u).continuousAt).norm
  have c2 : Continuous fun u : Dir E => ∑ i, ⟪stdOrthonormalBasis ℝ E i, fderiv ℝ (fun u => B u (B u u)) u
      (stdOrthonormalBasis ℝ E i - ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ • (u : E))⟫ := by
    have c3 : Continuous fun u : Dir E => fderiv ℝ (fun u => B u (B u u)) (u : E) :=
      AccSphere.cont_dir fun u => ((cV u).fderiv_right (m := 0) (by norm_num)).continuousAt
    fun_prop
  have i1 := AccSphere.int_dir c1
  have b2 := integral_mono (AccSphere.int_dir c2) ((integrable_const _).add (i1.const_mul _)) b1
  rw [← h] at b2
  simp only [Pi.add_apply] at b2
  rw [integral_add (integrable_const _) (i1.const_mul _), integral_const_mul, integral_const, probReal_univ, one_smul] at b2
  -- solve the quadratic inequality
  have j := sq_mean_le (memLp_dir c1)
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ u : Dir E, ‖B u u‖ ^ 2 ∂unif E := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ u : Dir E, ‖B u u‖ ∂unif E := ⟨_, rfl⟩
  rw [← hI] at b2 j ⊢
  rw [← hJ] at b2 j
  have I0 : 0 ≤ I := (sq_nonneg _).trans j
  have JI : J ≤ √I := le_sqrt_of_sq_le j
  have x2 : (√(cod E) * √I) ^ 2 = cod E * I := by rw [mul_pow, sq_sqrt (Nat.cast_nonneg _), sq_sqrt I0]
  obtain ⟨x, hx⟩ : ∃ x, x = √(cod E) * √I := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  rw [← hx] at x2
  have x3 : x ^ 2 ≤ (2 * m * N) ^ 2 + 2 * l * N * (2 * m * N) + 2 * l * N * x := by
    rw [x2, hx]
    refine b2.trans ?_
    have := mul_le_mul_of_nonneg_left JI (by positivity : 0 ≤ 2 * l * √(cod E) * N)
    linarith
  have x4 : x - l * N ≤ 2 * m * N + l * N := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    nlinarith
  rw [← x2]
  exact pow_le_pow_left₀ x0 (by linarith) 2

end RTS.AccPointKey
