import RTS.Dynamics.Flow.StepsToFlow

/-!
# Polygons of least energy in a ball

For a positive weight `a` with `∇a = 2 a F` the energy of a polygon `p_0, …, p_N` is `∑_{k < N} a(p_k) |p_{k+1} - p_k|²`.
Among the polygons in the closed ball of radius `R` that start at `x` and are on the sphere at the index `N` one has the least energy (`isCompact_Pol`).

* `move`: the change of the energy when one vertex moves.
* `euler`: the derivative of the energy in one vertex.
* `polygon`: up to the first index `m` with `|p_m| = R` a polygon of least energy satisfies
  `a(p_{j+1}) d_{j+1} = a(p_j) d_j + a(p_{j+1}) |d_{j+1}|² F(p_{j+1})`, `d_j = p_{j+1} - p_j`, and `∑_{k < m} |d_k|² ≤ V / N` with a number `V` that does not depend on `N`.
-/

open Real Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace RTS.LeavPoly

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The energy `∑_{k < N} a(p_k) |p_{k+1} - p_k|²` of a polygon. -/
noncomputable def en (a : E → ℝ) (N : ℕ) (p : ℕ → E) : ℝ := ∑ k ∈ Finset.range N, a (p k) * ‖p (k + 1) - p k‖ ^ 2

/-- The polygons in the closed ball of radius `R` that start at `x` and are on the sphere at the index `N`. -/
def Pol (x : E) (R : ℝ) (N : ℕ) : Set (ℕ → E) := {p | p 0 = x ∧ (∀ k, ‖p k‖ ≤ R) ∧ ‖p N‖ = R}

omit [InnerProductSpace ℝ E] in
/-- The energy is continuous in the vertices. -/
theorem continuous_en {a : E → ℝ} (ca : Continuous a) (N : ℕ) : Continuous (en a N) := by
  unfold en
  fun_prop

/-- This set of polygons is compact in the product topology. -/
theorem isCompact_Pol [FiniteDimensional ℝ E] (x : E) (R : ℝ) (N : ℕ) : IsCompact (Pol x R N) := by
  have h : Pol x R N = (Set.pi univ fun _ : ℕ => closedBall (0 : E) R) ∩ ({p | p 0 = x} ∩ {p | ‖p N‖ = R}) := by
    ext p
    simp only [Pol, Set.mem_ofPred_eq, mem_inter_iff, Set.mem_pi, mem_univ, true_implies, mem_closedBall_zero_iff]
    tauto
  have := FiniteDimensional.proper_real E
  rw [h]
  exact (isCompact_univ_pi fun _ => isCompact_closedBall 0 R).inter_right
    ((isClosed_eq (continuous_apply 0) continuous_const).inter (isClosed_eq (continuous_apply N).norm continuous_const))

/-- The polygon on a straight line. -/
theorem line_mem {x y : E} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ = R) {N : ℕ} (hN : 0 < N) :
    (fun k : ℕ => x + min ((k : ℝ) / N) 1 • (y - x)) ∈ Pol x R N := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨by simp, fun k => ?_, ?_⟩
  · have := (convex_closedBall (0 : E) R).add_smul_sub_mem (x := x) (y := y) (by simpa using hx) (by simpa using hy.le)
      (t := min ((k : ℝ) / N) 1) ⟨by positivity, min_le_right _ _⟩
    simpa using this
  · simp [div_self N0.ne', hy]

/-- Its energy is at most `A (2R)² / N` if `a ≤ A` on the ball. -/
theorem line_en {a : E → ℝ} {A : ℝ} {x y : E} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ = R) (hA : ∀ z, ‖z‖ ≤ R → a z ≤ A) (A0 : 0 ≤ A)
    {N : ℕ} (hN : 0 < N) : en a N (fun k : ℕ => x + min ((k : ℝ) / N) 1 • (y - x)) ≤ A * (2 * R) ^ 2 / N := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hp := line_mem hx hy hN
  have key : ∀ k ∈ Finset.range N, a (x + min ((k : ℝ) / N) 1 • (y - x)) *
      ‖(x + min (((k + 1 : ℕ) : ℝ) / N) 1 • (y - x)) - (x + min ((k : ℝ) / N) 1 • (y - x))‖ ^ 2 ≤ A * ((1 / N) ^ 2 * (2 * R) ^ 2) := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hk
    have e1 : min ((k : ℝ) / N) 1 = k / N := min_eq_left (by rw [div_le_one N0]; linarith)
    have e2 : min (((k + 1 : ℕ) : ℝ) / N) 1 = (k + 1) / N := by push_cast; exact min_eq_left (by rw [div_le_one N0]; linarith)
    have e3 : (x + min (((k + 1 : ℕ) : ℝ) / N) 1 • (y - x)) - (x + min ((k : ℝ) / N) 1 • (y - x)) = (1 / N : ℝ) • (y - x) := by
      rw [e1, e2]; module
    have e4 : ‖y - x‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
    have e5 : ‖(1 / N : ℝ) • (y - x)‖ ^ 2 ≤ (1 / N) ^ 2 * (2 * R) ^ 2 := by
      rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]; gcongr
    rw [e3]
    exact mul_le_mul (hA _ (hp.2.1 k)) e5 (by positivity) A0
  refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

omit [InnerProductSpace ℝ E] in
/-- The change of the energy when the vertex `j + 1` moves to `y`. -/
theorem move {a : E → ℝ} {N j : ℕ} (hj : j + 1 < N) (p : ℕ → E) (y : E) :
    en a N (Function.update p (j + 1) y) - en a N p =
      (a (p j) * ‖y - p j‖ ^ 2 + a y * ‖p (j + 2) - y‖ ^ 2) - (a (p j) * ‖p (j + 1) - p j‖ ^ 2 + a (p (j + 1)) * ‖p (j + 2) - p (j + 1)‖ ^ 2) := by
  unfold en
  rw [← Finset.sum_sub_distrib]
  have hs : ({j, j + 1} : Finset ℕ) ⊆ Finset.range N := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_subset hs, Finset.sum_pair (by omega)]
  · have h1 : Function.update p (j + 1) y j = p j := Function.update_of_ne (by omega) _ _
    have h2 : Function.update p (j + 1) y (j + 1) = y := Function.update_self _ _ _
    have h3 : Function.update p (j + 1) y (j + 1 + 1) = p (j + 1 + 1) := Function.update_of_ne (by omega) _ _
    simp only [h1, h2, h3]; ring
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [Function.update_of_ne hi.2, Function.update_of_ne (by omega : i + 1 ≠ j + 1)]; ring

/-- The derivative of the energy in one vertex vanishes at a local minimum. -/
theorem euler [CompleteSpace E] {a : E → ℝ} {g A B q : E} {α : ℝ} (ha : HasGradientAt a g q)
    (hm : IsLocalMin (fun y => α * ‖y - A‖ ^ 2 + a y * ‖B - y‖ ^ 2) q) :
    (2 * a q) • (B - q) = (2 * α) • (q - A) + ‖B - q‖ ^ 2 • g := by
  have d1 := ((hasFDerivAt_id (𝕜 := ℝ) q).sub_const A).norm_sq
  have d2 := ((hasFDerivAt_id (𝕜 := ℝ) q).const_sub B).norm_sq
  have h0 := hm.hasFDerivAt_eq_zero ((d1.const_mul α).add (ha.hasFDerivAt.mul d2))
  refine ext_inner_right ℝ fun v => ?_
  have h := DFunLike.congr_fun h0 v
  simp only [id, add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, neg_apply, ContinuousLinearMap.id_apply, inner_neg_right,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, nsmul_eq_mul, zero_apply] at h
  simp only [inner_add_left, real_inner_smul_left]
  push_cast at h
  linarith

/-- **Polygons of least energy.** They satisfy a discrete ray equation up to the first index `m` on the sphere, and the sum of the squares of the edges is at most `V / N`. -/
theorem polygon [FiniteDimensional ℝ E] [Nontrivial E] {a : E → ℝ} {F : E → E} (pos : ∀ y, 0 < a y)
    (ha : ∀ y, HasGradientAt a ((2 * a y) • F y) y) {x : E} {R : ℝ} (hx : ‖x‖ < R) :
    ∃ V, 0 < V ∧ ∀ N : ℕ, 0 < N → ∃ (m : ℕ) (p : ℕ → E), m < N ∧ p 0 = x ∧ ‖p (m + 1)‖ = R ∧ (∀ k, ‖p k‖ ≤ R) ∧ (∀ k ≤ m, ‖p k‖ < R) ∧
      ∑ k ∈ Finset.range (m + 1), ‖p (k + 1) - p k‖ ^ 2 ≤ V / N ∧
      ∀ j < m, a (p (j + 1)) • (p (j + 2) - p (j + 1)) = a (p j) • (p (j + 1) - p j) + (a (p (j + 1)) * ‖p (j + 2) - p (j + 1)‖ ^ 2) • F (p (j + 1)) := by
  have R0 : 0 < R := (norm_nonneg x).trans_lt hx
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun y => (ha y).continuousAt
  have := FiniteDimensional.proper_real E
  have ne : (closedBall (0 : E) R).Nonempty := ⟨x, by simpa using hx.le⟩
  obtain ⟨y₀, -, h₀⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn ne ca.continuousOn
  obtain ⟨y₁, -, h₁⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn ne ca.continuousOn
  have lo : ∀ z, ‖z‖ ≤ R → a y₀ ≤ a z := fun z hz => h₀ (by simpa using hz)
  have hi : ∀ z, ‖z‖ ≤ R → a z ≤ a y₁ := fun z hz => h₁ (by simpa using hz)
  obtain ⟨y, hy⟩ := exists_norm_eq E R0.le
  refine ⟨a y₁ * (2 * R) ^ 2 / a y₀, by have := pos y₁; have := pos y₀; positivity, fun N hN => ?_⟩
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨p, hp, hmin⟩ := (isCompact_Pol x R N).exists_isMinOn ⟨_, line_mem hx.le hy hN⟩ (continuous_en ca N).continuousOn
  have ex : ∃ k, ‖p k‖ = R := ⟨N, hp.2.2⟩
  classical
  have hm0 : Nat.find ex ≠ 0 := by
    intro h
    have := Nat.find_spec ex
    rw [h, hp.1] at this
    exact hx.ne this
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hmN : m + 1 ≤ N := by rw [← Nat.succ_eq_add_one, ← hm]; exact Nat.find_min' ex hp.2.2
  have hin : ∀ k ≤ m, ‖p k‖ < R := fun k hk => lt_of_le_of_ne (hp.2.1 k) (Nat.find_min ex (by omega))
  refine ⟨m, p, by omega, hp.1, ?_, hp.2.1, hin, ?_, fun j hj => ?_⟩
  · have := Nat.find_spec ex
    rwa [hm] at this
  · have e1 : en a N p ≤ a y₁ * (2 * R) ^ 2 / N := (hmin (line_mem hx.le hy hN)).trans (line_en hx.le hy hi (pos _).le hN)
    have e2 : a y₀ * ∑ k ∈ Finset.range (m + 1), ‖p (k + 1) - p k‖ ^ 2 ≤ en a N p := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (lo _ (hp.2.1 k)) (sq_nonneg _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmN) fun k _ _ => mul_nonneg (pos _).le (sq_nonneg _))
    have e3 := e2.trans e1
    rw [div_right_comm, le_div_iff₀ (pos y₀), mul_comm]
    exact e3
  · have hj1 := hin (j + 1) (by omega)
    have hm : IsLocalMin (fun y => a (p j) * ‖y - p j‖ ^ 2 + a y * ‖p (j + 2) - y‖ ^ 2) (p (j + 1)) := by
      have hb : ∀ᶠ y in 𝓝 (p (j + 1)), ‖y‖ < R := (isOpen_lt continuous_norm continuous_const).mem_nhds hj1
      filter_upwards [hb] with y hyR
      have hmem : Function.update p (j + 1) y ∈ Pol x R N := by
        refine ⟨by rw [Function.update_of_ne (by omega)]; exact hp.1, fun k => ?_, by rw [Function.update_of_ne (by omega)]; exact hp.2.2⟩
        by_cases hk : k = j + 1
        · rw [hk, Function.update_self]; exact hyR.le
        · rw [Function.update_of_ne hk]; exact hp.2.1 k
      have h1 : en a N p ≤ en a N (Function.update p (j + 1) y) := hmin hmem
      have h2 := move (a := a) (by omega : j + 1 < N) p y
      show a (p j) * ‖p (j + 1) - p j‖ ^ 2 + a (p (j + 1)) * ‖p (j + 2) - p (j + 1)‖ ^ 2 ≤ a (p j) * ‖y - p j‖ ^ 2 + a y * ‖p (j + 2) - y‖ ^ 2
      linarith
    have h := euler (ha _) hm
    have h2 : (2 : ℝ) • (a (p (j + 1)) • (p (j + 2) - p (j + 1))) =
        (2 : ℝ) • (a (p j) • (p (j + 1) - p j) + (a (p (j + 1)) * ‖p (j + 2) - p (j + 1)‖ ^ 2) • F (p (j + 1))) := by
      rw [smul_smul, h]; module
    exact smul_right_injective E two_ne_zero h2

end RTS.LeavPoly
