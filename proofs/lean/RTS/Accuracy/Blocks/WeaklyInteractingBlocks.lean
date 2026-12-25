import RTS.Accuracy.Blocks.SeminormCoupling

/-!
# Weakly interacting blocks (paper: `thm:delocal`)

* `Split`: a decomposition of the space into orthogonal blocks with the projections `P j`.
* `Weak`: the Hessian `H = -Ds` has blocks `m ≤ H_jj ≤ M` and `‖H_ij‖ ≤ Ω i j` for `i ≠ j`, and the rows of `Ω` have sums of at most `ω`.
* `weights`: for `ω < m` and numbers `l j ≥ 0` there are weights `a j ≥ 0` with `m a j = l j + ∑_{i ≠ j} a i Ω i j`, and their sum is at
  most `∑ l j / (m - ω)`.
* `dom_of_weak`: for `γ² ≥ 2 (m + M)` the seminorm `∑ a j ‖P j e‖` satisfies the condition `Dom` of `BlkCouple` with `∑ l j ‖P j d‖`.
* `Weak.low`: the whole Hessian is at least `m - ω`.
-/

open Real Finset Filter Topology
open scoped RealInnerProductSpace

namespace RTS.BlkWeight

open BlkCouple

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Blocks**: symmetric projections on orthogonal subspaces that add up to the identity. -/
structure Split (P : ι → E →L[ℝ] E) : Prop where
  tot : ∀ x, ∑ j, P j x = x
  sym : ∀ j x y, ⟪P j x, y⟫ = ⟪x, P j y⟫
  orth : ∀ i j x, i ≠ j → P i (P j x) = 0

variable {P : ι → E →L[ℝ] E}

theorem Split.idem (B : Split P) (j : ι) (x : E) : P j (P j x) = P j x := by
  have := B.tot (P j x)
  rwa [sum_eq_single j (fun i _ h => B.orth i j x h) (by simp)] at this

theorem Split.norm_le (B : Split P) (j : ι) (x : E) : ‖P j x‖ ≤ ‖x‖ := by
  have h : ‖P j x‖ * ‖P j x‖ ≤ ‖x‖ * ‖P j x‖ := by
    rw [← real_inner_self_eq_norm_mul_norm, B.sym, B.idem]; exact real_inner_le_norm _ _
  rcases (norm_nonneg (P j x)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right h h0

/-- The square of the norm is the sum over the blocks. -/
theorem Split.norm_sq (B : Split P) (x : E) : ‖x‖ ^ 2 = ∑ j, ‖P j x‖ ^ 2 := by
  have : ∀ j, ‖P j x‖ ^ 2 = ⟪x, P j x⟫ := fun j => by rw [← real_inner_self_eq_norm_sq, B.sym, B.idem]
  simp only [this]
  rw [← inner_sum, B.tot, real_inner_self_eq_norm_sq]

/-- The weighted sum of the norms of the blocks. -/
noncomputable def bn (a : ι → ℝ) (P : ι → E →L[ℝ] E) : Seminorm ℝ E :=
  Seminorm.of (fun e => ∑ j, |a j| * ‖P j e‖)
    (fun x y => by
      rw [← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_add, map_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _))
    (fun c x => by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [map_smul, norm_smul]; ring)

theorem bn_apply {a : ι → ℝ} (a0 : ∀ j, 0 ≤ a j) (e : E) : bn a P e = ∑ j, a j * ‖P j e‖ := by
  change ∑ j, |a j| * ‖P j e‖ = _
  exact sum_congr rfl fun j _ => by rw [abs_of_nonneg (a0 j)]

/-- In one block only one term remains. -/
theorem bn_block (B : Split P) {a : ι → ℝ} (a0 : ∀ j, 0 ≤ a j) (j : ι) (e : E) : bn a P (P j e) = a j * ‖P j e‖ := by
  rw [bn_apply a0, sum_eq_single j (fun i _ h => by rw [B.orth i j e h, norm_zero, mul_zero]) (by simp), B.idem]

/-- **Weak interactions between the blocks** of the Hessian `H = -Ds`. -/
structure Weak (P : ι → E →L[ℝ] E) (s : E → E) (m M ω : ℝ) (Ω : ι → ι → ℝ) : Prop where
  lo : ∀ x j u, m * ‖P j u‖ ^ 2 ≤ -⟪fderiv ℝ s x (P j u), P j u⟫
  hi : ∀ x j u, -⟪fderiv ℝ s x (P j u), P j u⟫ ≤ M * ‖P j u‖ ^ 2
  nonneg : ∀ i j, 0 ≤ Ω i j
  off : ∀ x i j, i ≠ j → ∀ u, ‖P i (fderiv ℝ s x (P j u))‖ ≤ Ω i j * ‖P j u‖
  row : ∀ i, ∑ j ∈ univ.erase i, Ω i j ≤ ω

/-! ### The weights -/

/-- The two orders of summation over the pairs outside the diagonal. -/
theorem swap_erase (F : ι → ι → ℝ) : ∑ j, ∑ i ∈ univ.erase j, F i j = ∑ i, ∑ j ∈ univ.erase i, F i j :=
  sum_comm' fun x y => by simp [ne_comm]

/-- **The weights exist.** They are the limit of an increasing iteration. -/
theorem weights {Ω : ι → ι → ℝ} {m ω : ℝ} (Ω0 : ∀ i j, 0 ≤ Ω i j) (row : ∀ i, ∑ j ∈ univ.erase i, Ω i j ≤ ω) (m0 : 0 < m)
    (hω : ω < m) {l : ι → ℝ} (l0 : ∀ j, 0 ≤ l j) :
    ∃ a : ι → ℝ, (∀ j, 0 ≤ a j) ∧ (∀ j, l j + ∑ i ∈ univ.erase j, a i * Ω i j = m * a j) ∧ ∑ j, a j ≤ (∑ j, l j) / (m - ω) := by
  have d0 : 0 < m - ω := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = (∑ j, l j) / (m - ω) := ⟨_, rfl⟩
  have lq : ∑ j, l j = q * (m - ω) := by rw [hq]; field_simp
  let T : (ι → ℝ) → ι → ℝ := fun a j => (l j + ∑ i ∈ univ.erase j, a i * Ω i j) / m
  have mT : Monotone T := fun a b h j => by
    refine div_le_div_of_nonneg_right (add_le_add le_rfl (sum_le_sum fun i _ => ?_)) m0.le
    exact mul_le_mul_of_nonneg_right (h i) (Ω0 i j)
  have z : (0 : ι → ℝ) ≤ T 0 := fun j => by simp only [T, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]; exact div_nonneg (l0 j) m0.le
  have mono : Monotone fun k => T^[k] 0 := mT.monotone_iterate_of_le_map z
  have pos : ∀ k j, 0 ≤ (T^[k] 0) j := fun k j => mono (Nat.zero_le k) j
  -- the sum of the weights is bounded along the iteration
  have swap : ∀ a : ι → ℝ, ∑ j, ∑ i ∈ univ.erase j, a i * Ω i j = ∑ i, a i * ∑ j ∈ univ.erase i, Ω i j := fun a => by
    simp only [mul_sum]; exact swap_erase fun i j => a i * Ω i j
  have bd : ∀ k, ∑ j, (T^[k] 0) j ≤ q := fun k => by
    induction k with
    | zero => simp only [Function.iterate_zero, id_eq, Pi.zero_apply, sum_const_zero]; rw [hq]; exact div_nonneg (sum_nonneg fun j _ => l0 j) d0.le
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change ∑ j, (l j + ∑ i ∈ univ.erase j, (T^[k] 0) i * Ω i j) / m ≤ q
      rw [← sum_div, div_le_iff₀ m0, sum_add_distrib, swap]
      have c : ∑ i, (T^[k] 0) i * ∑ j ∈ univ.erase i, Ω i j ≤ (∑ i, (T^[k] 0) i) * ω := by
        rw [sum_mul]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row i) (pos k i)
      rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
      · simp only [univ_eq_empty, sum_empty, add_zero] at lq ih ⊢; positivity
      · have ω0 : 0 ≤ ω := (sum_nonneg fun j _ => Ω0 i₀ j).trans (row i₀)
        have := mul_le_mul_of_nonneg_right ih ω0
        rw [lq]; linarith
  have up : ∀ j, BddAbove (Set.range fun k => (T^[k] 0) j) := fun j => ⟨q, by
    rintro _ ⟨k, rfl⟩
    exact (single_le_sum (fun i _ => pos k i) (mem_univ j)).trans (bd k)⟩
  have lim : ∀ j, Tendsto (fun k => (T^[k] 0) j) atTop (𝓝 (⨆ k, (T^[k] 0) j)) := fun j =>
    tendsto_atTop_ciSup (fun a b h => mono h j) (up j)
  refine ⟨fun j => ⨆ k, (T^[k] 0) j, fun j => ge_of_tendsto' (lim j) fun k => pos k j, fun j => ?_, ?_⟩
  · have a : Tendsto (fun k => (T^[k + 1] 0) j) atTop (𝓝 (⨆ k, (T^[k] 0) j)) := (tendsto_add_atTop_iff_nat 1).mpr (lim j)
    have b : Tendsto (fun k => (T^[k + 1] 0) j) atTop (𝓝 ((l j + ∑ i ∈ univ.erase j, (⨆ k, (T^[k] 0) i) * Ω i j) / m)) := by
      simp only [Function.iterate_succ_apply']
      exact ((tendsto_finsetSum _ fun i _ => (lim i).mul_const (Ω i j)).const_add (l j)).div_const m
    have := tendsto_nhds_unique a b
    change l j + ∑ i ∈ univ.erase j, (⨆ k, (T^[k] 0) i) * Ω i j = m * ⨆ k, (T^[k] 0) j
    rw [this]; field_simp
  · exact (le_of_tendsto' (tendsto_finsetSum _ fun j _ => lim j) bd).trans_eq hq

/-! ### The condition on the score -/

/-- A symmetric operator is bounded by its quadratic form. -/
theorem sym_norm {T : E →L[ℝ] E} (sym : ∀ a c, ⟪T a, c⟫ = ⟪a, T c⟫) {c : ℝ} (h : ∀ w, |⟪T w, w⟫| ≤ c * ‖w‖ ^ 2) (w : E) :
    ‖T w‖ ≤ c * ‖w‖ := by
  rcases (norm_nonneg w).eq_or_lt with w0 | w0
  · rw [norm_eq_zero.mp w0.symm, map_zero, norm_zero, mul_zero]
  rcases (norm_nonneg (T w)).eq_or_lt with t0 | t0
  · rw [← t0]
    have := (abs_nonneg _).trans (h w)
    exact mul_nonneg (nonneg_of_mul_nonneg_left this (by positivity)) w0.le
  obtain ⟨t, ht⟩ : ∃ t, t = ‖w‖ / ‖T w‖ := ⟨_, rfl⟩
  have tn : ‖t • T w‖ = ‖w‖ := by rw [norm_smul, ht, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp
  have a := (abs_le.mp (h (w + t • T w))).2
  have b := (abs_le.mp (h (w - t • T w))).1
  have p := parallelogram_law_with_norm ℝ w (t • T w)
  have e : ⟪T (w + t • T w), w + t • T w⟫ - ⟪T (w - t • T w), w - t • T w⟫ = 4 * (t * ‖T w‖ ^ 2) := by
    have s1 : ⟪T (t • T w), w⟫ = t * ‖T w‖ ^ 2 := by
      rw [map_smul, inner_smul_left, conj_trivial, sym, real_inner_self_eq_norm_sq]
    have s2 : ⟪T w, t • T w⟫ = t * ‖T w‖ ^ 2 := by rw [inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, s1, s2]
    ring
  have k : t * ‖T w‖ ^ 2 = ‖w‖ * ‖T w‖ := by rw [ht]; field_simp
  rw [tn] at p
  have p' : c * ‖w + t • T w‖ ^ 2 + c * ‖w - t • T w‖ ^ 2 = 4 * (‖w‖ * (c * ‖w‖)) := by linear_combination c * p
  have r : ‖w‖ * ‖T w‖ ≤ ‖w‖ * (c * ‖w‖) := by rw [k] at e; linarith
  exact le_of_mul_le_mul_left r w0

variable {s : E → E} {m M ω γ : ℝ} {Ω : ι → ι → ℝ}

/-- The block of `γ² / 4 + Ds` on the diagonal. -/
theorem Weak.diag (B : Split P) (W : Weak P s m M ω Ω) (sym : ∀ x a c, ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫)
    (hγ : 2 * (m + M) ≤ γ ^ 2) (x : E) (j : ι) (u : E) :
    ‖P j ((γ ^ 2 / 4) • P j u + fderiv ℝ s x (P j u))‖ ≤ (γ ^ 2 / 4 - m) * ‖P j u‖ := by
  let T : E →L[ℝ] E := (P j).comp (((γ ^ 2 / 4) • ContinuousLinearMap.id ℝ E + fderiv ℝ s x).comp (P j))
  have eT : ∀ w, T w = P j ((γ ^ 2 / 4) • P j w + fderiv ℝ s x (P j w)) := fun w => rfl
  have sT : ∀ a c, ⟪T a, c⟫ = ⟪a, T c⟫ := fun a c => by
    rw [eT, eT, B.sym, ← B.sym j a, inner_add_left, inner_smul_left, conj_trivial, sym, inner_add_right, inner_smul_right]
  have c0 : 0 ≤ γ ^ 2 / 4 - m ∨ ∀ w, P j w = 0 := by
    by_cases h : ∀ w, P j w = 0
    · exact .inr h
    · push Not at h
      obtain ⟨w, hw⟩ := h
      have n0 : 0 < ‖P j w‖ ^ 2 := by positivity
      have := (W.lo x j w).trans (W.hi x j w)
      have := le_of_mul_le_mul_right this n0
      exact .inl (by linarith)
  rcases c0 with c0 | c0
  · have q : ∀ w, |⟪T w, w⟫| ≤ (γ ^ 2 / 4 - m) * ‖w‖ ^ 2 := fun w => by
      have e : ⟪T w, w⟫ = γ ^ 2 / 4 * ‖P j w‖ ^ 2 + ⟪fderiv ℝ s x (P j w), P j w⟫ := by
        rw [eT, B.sym, inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
      have a1 := W.lo x j w
      have a2 := W.hi x j w
      have a3 : ‖P j w‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (B.norm_le j w) 2
      have a4 := mul_le_mul_of_nonneg_left a3 c0
      have a5 := mul_le_mul_of_nonneg_right hγ (sq_nonneg ‖P j w‖)
      rw [e]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have := sym_norm sT q (P j u)
    rwa [eT, B.idem] at this
  · rw [c0, c0 u]; simp

/-- **Weak interactions give the condition** of `BlkCouple` for the weighted sum of the norms of the blocks. -/
theorem dom_of_weak (B : Split P) (W : Weak P s m M ω Ω) (sym : ∀ x a c, ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫)
    (hγ : 2 * (m + M) ≤ γ ^ 2) {a l : ι → ℝ} (a0 : ∀ j, 0 ≤ a j) (l0 : ∀ j, 0 ≤ l j)
    (ha : ∀ j, l j + ∑ i ∈ univ.erase j, a i * Ω i j ≤ m * a j) : Dom s γ (bn a P) fun d => ∑ j, l j * ‖P j d‖ := by
  refine ⟨fun d => sum_nonneg fun j _ => mul_nonneg (l0 j) (norm_nonneg _), fun x d => ?_⟩
  -- one block of the vector
  have one : ∀ i, ‖P i ((γ ^ 2 / 4) • d + fderiv ℝ s x d)‖ ≤ (γ ^ 2 / 4 - m) * ‖P i d‖ + ∑ j ∈ univ.erase i, Ω i j * ‖P j d‖ := fun i => by
    have e : P i ((γ ^ 2 / 4) • d + fderiv ℝ s x d) =
        P i ((γ ^ 2 / 4) • P i d + fderiv ℝ s x (P i d)) + ∑ j ∈ univ.erase i, P i (fderiv ℝ s x (P j d)) := by
      have h : fderiv ℝ s x d = ∑ j, fderiv ℝ s x (P j d) := by rw [← _root_.map_sum, B.tot]
      rw [h, map_add, map_add, map_smul, map_smul, B.idem, _root_.map_sum, ← add_sum_erase _ _ (mem_univ i), add_assoc]
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add (W.diag B sym hγ x i d) ((norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)))
    exact W.off x i j (ne_of_mem_erase hj).symm d
  have swap : ∑ i, a i * ∑ j ∈ univ.erase i, Ω i j * ‖P j d‖ = ∑ j, (∑ i ∈ univ.erase j, a i * Ω i j) * ‖P j d‖ := by
    simp only [mul_sum, sum_mul, ← mul_assoc]
    exact (swap_erase fun i j => a i * Ω i j * ‖P j d‖).symm
  rw [bn_apply a0, bn_apply a0]
  have k1 : ∑ i, a i * ‖P i ((γ ^ 2 / 4) • d + fderiv ℝ s x d)‖ ≤
      ∑ i, a i * ((γ ^ 2 / 4 - m) * ‖P i d‖) + ∑ i, a i * ∑ j ∈ univ.erase i, Ω i j * ‖P j d‖ := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (one i) (a0 i)
  rw [swap] at k1
  have k2 : ∑ i, a i * ((γ ^ 2 / 4 - m) * ‖P i d‖) + ∑ j, (∑ i ∈ univ.erase j, a i * Ω i j) * ‖P j d‖ + ∑ j, l j * ‖P j d‖ ≤
      γ ^ 2 / 4 * ∑ j, a j * ‖P j d‖ := by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_right (ha j) (norm_nonneg (P j d))
    linarith
  linarith

/-- **The whole Hessian** is at least `m - ω`. -/
theorem Weak.low (B : Split P) (W : Weak P s m M ω Ω) (sym : ∀ x a c, ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫) (x w : E) :
    (m - ω) * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫ := by
  -- one entry of the quadratic form outside the diagonal
  have en : ∀ i j, i ≠ j → ⟪fderiv ℝ s x (P j w), P i w⟫ ≤ (Ω i j * ‖P i w‖ ^ 2 + Ω j i * ‖P j w‖ ^ 2) / 2 := fun i j h => by
    have p : ∀ i j, i ≠ j → |⟪fderiv ℝ s x (P j w), P i w⟫| ≤ Ω i j * ‖P j w‖ * ‖P i w‖ := fun i j h => by
      have : ⟪fderiv ℝ s x (P j w), P i w⟫ = ⟪P i (fderiv ℝ s x (P j w)), P i w⟫ := by rw [B.sym, B.idem]
      rw [this]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (W.off x i j h w) (norm_nonneg _))
    have a1 := p i j h
    have a2 := p j i h.symm
    have s1 : ⟪fderiv ℝ s x (P i w), P j w⟫ = ⟪fderiv ℝ s x (P j w), P i w⟫ := by rw [sym, real_inner_comm]
    rw [s1] at a2
    have o1 := W.nonneg i j
    have o2 := W.nonneg j i
    obtain ⟨y, hy⟩ : ∃ y, y = |⟪fderiv ℝ s x (P j w), P i w⟫| := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, u = ‖P i w‖ := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = ‖P j w‖ := ⟨_, rfl⟩
    have u0 : 0 ≤ u := hu ▸ norm_nonneg _
    have v0 : 0 ≤ v := hv ▸ norm_nonneg _
    rw [← hy, ← hu, ← hv] at a1 a2
    refine (le_abs_self _).trans ?_
    rw [← hy, ← hu, ← hv]
    rcases le_total (Ω i j) (Ω j i) with c | c
    · have : Ω i j * v ^ 2 ≤ Ω j i * v ^ 2 := mul_le_mul_of_nonneg_right c (sq_nonneg v)
      nlinarith [mul_nonneg o1 (sq_nonneg (u - v))]
    · have : Ω j i * u ^ 2 ≤ Ω i j * u ^ 2 := mul_le_mul_of_nonneg_right c (sq_nonneg u)
      nlinarith [mul_nonneg o2 (sq_nonneg (u - v))]
  have e : ⟪fderiv ℝ s x w, w⟫ = ∑ i, (⟪fderiv ℝ s x (P i w), P i w⟫ + ∑ j ∈ univ.erase i, ⟪fderiv ℝ s x (P j w), P i w⟫) := by
    have h : ⟪fderiv ℝ s x w, w⟫ = ∑ i, ∑ j, ⟪fderiv ℝ s x (P j w), P i w⟫ := by
      simp only [← sum_inner, ← inner_sum, ← _root_.map_sum, B.tot]
    rw [h]; exact sum_congr rfl fun i _ => (add_sum_erase _ _ (mem_univ i)).symm
  have r : ∑ i, ∑ j ∈ univ.erase i, ⟪fderiv ℝ s x (P j w), P i w⟫ ≤ ω * ∑ i, ‖P i w‖ ^ 2 := by
    refine (sum_le_sum fun i _ => sum_le_sum fun j hj => en i j (ne_of_mem_erase hj).symm).trans ?_
    simp only [add_div, sum_add_distrib]
    have sw : ∑ i, ∑ j ∈ univ.erase i, Ω j i * ‖P j w‖ ^ 2 / 2 = ∑ i, ∑ j ∈ univ.erase i, Ω i j * ‖P i w‖ ^ 2 / 2 :=
      swap_erase fun i j => Ω i j * ‖P i w‖ ^ 2 / 2
    rw [sw, ← two_mul, mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_right (W.row i) (sq_nonneg ‖P i w‖)
    rw [sum_mul] at this
    rw [← sum_div]; linarith
  have d : ∑ i, ⟪fderiv ℝ s x (P i w), P i w⟫ ≤ -m * ∑ i, ‖P i w‖ ^ 2 := by
    rw [mul_sum]; exact sum_le_sum fun i _ => by linarith [W.lo x i w]
  rw [e, sum_add_distrib, B.norm_sq w]
  linarith

end RTS.BlkWeight
