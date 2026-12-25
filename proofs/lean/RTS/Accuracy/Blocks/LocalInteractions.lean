import RTS.Accuracy.Blocks.DelocalizedEntries

/-!
# Local interactions of any strength (paper: `thm:delocal`)

The Hessian `H = -Ds` of the potential satisfies `m ≤ H ≤ M`. The blocks have distances `δ j` from the blocks on which `f` depends, and
`H_ij = 0` unless `δ i` and `δ j` differ by at most one. The rows of the bounds for `|H_ij|`, `i ≠ j`, have sums of at most `r`, and `r`
may be larger than `m`.
* `Local`: these conditions.
* `wt q`: the operator that multiplies the block `j` by `q ^ δ j`. `comm_le`: its commutator with `Ds` is at most `m / 2` in the weighted
  norm, if `2 r (1 - q) ≤ m q`. The largest such `q` is `2 r / (2 r + m)`.
* `loc_local`: the numbers `a j = (2 L / m) q ^ δ j` bound the velocity gradient of the solutions for a function `f` that is `L`-Lipschitz.
* `sum_dist`, `sum_const_dist`: the sum of these numbers does not grow with the number of blocks if the number of blocks at the distance `k`
  has a bound `N k` with `∑ N k q ^ k < ∞`.
Then `BlkDeloc.delocal`, `BlkDelocAvg.delocal_avg` and `BlkEntry.entry_bias` bound the bias and the error of averages.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.BlkLocal

open StepExpansion BiasFormula MinibatchBias BatchVar ExplGrad ExplAlgo NfxBias AlgoTwo TargetLaw BlkGeom BlkAlgo BlkCouple BlkWeight
  BlkDeloc BlkEntry
open ChainStep (Pk)
open CutSharp (nv Rb pp Kx BD)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α : Type*} [Fintype α] [DecidableEq α]
  {P : α → E →L[ℝ] E} {U : E → ℝ} {s : E → E} {γ m M r q L : ℝ} {Ω : α → α → ℝ} {δ : α → ℕ}

/-- **Local interactions**: `m ≤ H ≤ M`, and the block `H_ij` vanishes unless `δ i` and `δ j` differ by at most one. -/
structure Local (P : α → E →L[ℝ] E) (s : E → E) (m M r : ℝ) (Ω : α → α → ℝ) (δ : α → ℕ) : Prop where
  lo : ∀ x u, m * ‖u‖ ^ 2 ≤ -⟪fderiv ℝ s x u, u⟫
  hi : ∀ x u, -⟪fderiv ℝ s x u, u⟫ ≤ M * ‖u‖ ^ 2
  nonneg : ∀ i j, 0 ≤ Ω i j
  symm : ∀ i j, Ω i j = Ω j i
  off : ∀ x i j, i ≠ j → ∀ u, ‖P i (fderiv ℝ s x (P j u))‖ ≤ Ω i j * ‖P j u‖
  row : ∀ i, ∑ j ∈ univ.erase i, Ω i j ≤ r
  near : ∀ i j, i ≠ j → Ω i j ≠ 0 → δ i ≤ δ j + 1

/-- The operator with the weight `q ^ δ j` in the block `j`. -/
noncomputable def wt (P : α → E →L[ℝ] E) (δ : α → ℕ) (q : ℝ) : E →L[ℝ] E := ∑ j, q ^ δ j • P j

theorem wt_block (B : Split P) (j : α) (x : E) : P j (wt P δ q x) = q ^ δ j • P j x := by
  rw [wt, _root_.sum_apply, _root_.map_sum, sum_eq_single j (fun i _ h => by
    rw [_root_.smul_apply, map_smul, B.orth j i x h.symm, smul_zero]) (by simp), _root_.smul_apply, map_smul, B.idem]

theorem wt_norm (B : Split P) (q0 : 0 ≤ q) (x : E) : ‖wt P δ q x‖ ^ 2 = ∑ j, (q ^ δ j * ‖P j x‖) ^ 2 := by
  rw [B.norm_sq]
  exact sum_congr rfl fun j _ => by rw [wt_block B, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg q0 _)]

/-- The weights of two blocks that interact. -/
theorem wt_diff (q0 : 0 < q) (q1 : q ≤ 1) {a b : ℕ} (h1 : a ≤ b + 1) (h2 : b ≤ a + 1) : |q ^ a - q ^ b| ≤ (1 - q) / q * q ^ b := by
  have c : 0 ≤ (1 - q) / q := div_nonneg (by linarith) q0.le
  rcases lt_trichotomy a b with h | h | h
  · obtain rfl : b = a + 1 := by omega
    have : (1 - q) / q * q ^ (a + 1) = q ^ a - q ^ (a + 1) := by rw [pow_succ]; field_simp
    rw [this, abs_of_nonneg]
    rw [← this]; positivity
  · rw [h, sub_self, abs_zero]; positivity
  · obtain rfl : a = b + 1 := by omega
    have e : q ^ (b + 1) - q ^ b = -((1 - q) * q ^ b) := by rw [pow_succ]; ring
    rw [e, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ q0]; nlinarith

/-- **The commutator of the weights with the Hessian** is small in the weighted norm. -/
theorem comm_le (B : Split P) (W : Local P s m M r Ω δ) (q0 : 0 < q) (q1 : q ≤ 1) (hq : 2 * r * (1 - q) ≤ m * q) (m0 : 0 < m) (x d : E) :
    ‖wt P δ q (fderiv ℝ s x d) - fderiv ℝ s x (wt P δ q d)‖ ≤ m / 2 * ‖wt P δ q d‖ := by
  rcases isEmpty_or_nonempty α with h | ⟨⟨i₀⟩⟩
  · have z : ∀ y : E, y = 0 := fun y => by rw [← B.tot y]; simp
    rw [z (_ - _), norm_zero]; positivity
  have r0 : 0 ≤ r := (sum_nonneg fun j _ => W.nonneg i₀ j).trans (W.row i₀)
  obtain ⟨c, hc⟩ : ∃ c, c = (1 - q) / q := ⟨_, rfl⟩
  have c0 : 0 ≤ c := hc ▸ div_nonneg (by linarith) q0.le
  have cr : c * r ≤ m / 2 := by rw [hc, div_mul_eq_mul_div, div_le_iff₀ q0]; linarith
  let z : α → ℝ := fun j => q ^ δ j * ‖P j d‖
  have z0 : ∀ j, 0 ≤ z j := fun j => by positivity
  -- one block of the commutator
  have one : ∀ i, ‖P i (wt P δ q (fderiv ℝ s x d) - fderiv ℝ s x (wt P δ q d))‖ ≤ c * ∑ j ∈ univ.erase i, Ω i j * z j := fun i => by
    have e1 : P i (wt P δ q (fderiv ℝ s x d)) = ∑ j, q ^ δ i • P i (fderiv ℝ s x (P j d)) := by
      rw [wt_block B, ← smul_sum, ← _root_.map_sum, ← _root_.map_sum, B.tot]
    have e2 : P i (fderiv ℝ s x (wt P δ q d)) = ∑ j, q ^ δ j • P i (fderiv ℝ s x (P j d)) := by
      simp only [wt, _root_.sum_apply, _root_.map_sum, _root_.smul_apply, map_smul]
    rw [map_sub, e1, e2, ← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ i), sub_self, zero_add, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    have ij : i ≠ j := (ne_of_mem_erase hj).symm
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    rcases eq_or_ne (Ω i j) 0 with o | o
    · have := W.off x i j ij d
      rw [o, zero_mul] at this
      rw [le_antisymm this (norm_nonneg _), o]; simp
    · have a1 := wt_diff q0 q1 (W.near i j ij o) (W.near j i ij.symm (by rwa [← W.symm i j]))
      rw [← hc] at a1
      refine (mul_le_mul a1 (W.off x i j ij d) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
      simp only [z]; ring
  -- the bound for the matrix `Ω`
  have sch : ∑ i, (∑ j ∈ univ.erase i, Ω i j * z j) ^ 2 ≤ r ^ 2 * ∑ j, z j ^ 2 := by
    have a1 : ∀ i, (∑ j ∈ univ.erase i, Ω i j * z j) ^ 2 ≤ r * ∑ j ∈ univ.erase i, Ω i j * z j ^ 2 := fun i => by
      refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (univ.erase i) (r := fun j => Ω i j * z j) (f := fun j => Ω i j)
        (g := fun j => Ω i j * z j ^ 2) (fun j _ => W.nonneg i j) (fun j _ => mul_nonneg (W.nonneg i j) (sq_nonneg _))
        fun j _ => le_of_eq (by ring)).trans ?_
      exact mul_le_mul_of_nonneg_right (W.row i) (sum_nonneg fun j _ => mul_nonneg (W.nonneg i j) (sq_nonneg _))
    refine (sum_le_sum fun i _ => a1 i).trans ?_
    rw [← mul_sum, ← swap_erase (fun i j => Ω i j * z j ^ 2), pow_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ r0
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simp only [W.symm _ j]; exact W.row j
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [B.norm_sq, mul_pow, wt_norm B q0.le]
  have a2 : ∀ i, ‖P i (wt P δ q (fderiv ℝ s x d) - fderiv ℝ s x (wt P δ q d))‖ ^ 2 ≤ c ^ 2 * (∑ j ∈ univ.erase i, Ω i j * z j) ^ 2 := fun i => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (one i) 2
  refine (sum_le_sum fun i _ => a2 i).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left sch (sq_nonneg c)).trans ?_
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg c0 r0) cr 2) (sum_nonneg fun j _ => sq_nonneg _)

/-! ### The bounds for the solutions -/

/-- The weighted norm `c |D u|`, where `D` is the operator `wt`. -/
noncomputable def wn (P : α → E →L[ℝ] E) (δ : α → ℕ) (q c : ℝ) : Seminorm ℝ E :=
  Seminorm.of (fun u => |c| * ‖wt P δ q u‖)
    (fun x y => by rw [map_add, ← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _))
    (fun a x => by rw [map_smul, norm_smul]; ring)

theorem wn_apply {c : ℝ} (c0 : 0 ≤ c) (u : E) : wn P δ q c u = c * ‖wt P δ q u‖ := by
  change |c| * _ = _; rw [abs_of_nonneg c0]

/-- **Local interactions give the condition** of `BlkCouple` for the weighted norm. -/
theorem dom_local (B : Split P) (W : Local P s m M r Ω δ) (sym : ∀ x a c, ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫)
    (m0 : 0 < m) (q0 : 0 < q) (q1 : q ≤ 1) (hq : 2 * r * (1 - q) ≤ m * q) (hγ : 2 * (m + M) ≤ γ ^ 2) {c : ℝ} (c0 : 0 ≤ c) :
    Dom s γ (wn P δ q c) fun d => c * (m / 2 * ‖wt P δ q d‖) := by
  refine ⟨fun d => by positivity, fun x d => ?_⟩
  let T : E →L[ℝ] E := (γ ^ 2 / 4) • ContinuousLinearMap.id ℝ E + fderiv ℝ s x
  have eT : ∀ w, T w = (γ ^ 2 / 4) • w + fderiv ℝ s x w := fun w => rfl
  have sT : ∀ a c, ⟪T a, c⟫ = ⟪a, T c⟫ := fun a c => by
    rw [eT, eT, inner_add_left, inner_smul_left, conj_trivial, sym, inner_add_right, inner_smul_right]
  have t1 : ∀ w, ‖T w‖ ≤ (γ ^ 2 / 4 - m) * ‖w‖ := sym_norm sT fun w => by
    have e : ⟪T w, w⟫ = γ ^ 2 / 4 * ‖w‖ ^ 2 + ⟪fderiv ℝ s x w, w⟫ := by
      rw [eT, inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    have a1 := W.lo x w
    have a2 := W.hi x w
    have a5 := mul_le_mul_of_nonneg_right hγ (sq_nonneg ‖w‖)
    rw [e]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have e : wt P δ q ((γ ^ 2 / 4) • d + fderiv ℝ s x d) =
      T (wt P δ q d) + (wt P δ q (fderiv ℝ s x d) - fderiv ℝ s x (wt P δ q d)) := by
    rw [eT, map_add, map_smul]; abel
  have k : ‖wt P δ q ((γ ^ 2 / 4) • d + fderiv ℝ s x d)‖ ≤ (γ ^ 2 / 4 - m / 2) * ‖wt P δ q d‖ := by
    rw [e]; exact (norm_add_le _ _).trans ((add_le_add (t1 _) (comm_le B W q0 q1 hq m0 x d)).trans_eq (by ring))
  rw [wn_apply c0, wn_apply c0]
  have := mul_le_mul_of_nonneg_left k c0
  linarith

section solutions
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Local interactions.** Let `m ≤ H ≤ M` with `m > 0`, let the block `H_ij` vanish unless the distances `δ i` and `δ j` differ by at most
one, and let `f` be `L`-Lipschitz and depend only on the blocks with the distance zero. If `γ² ≥ 2 (m + M)`, then the numbers
`(2 L / m) q ^ δ j` bound the velocity gradient of every solution. The number `q < 1` depends only on the quotient `r / m`, where `r` bounds the
sums of the rows of the interactions. No bound for this quotient is needed. -/
theorem loc_local (p : Pot U s) (B : Split P) (W : Local P s m M r Ω δ) (m0 : 0 < m) (q0 : 0 < q) (q1 : q ≤ 1)
    (hq : 2 * r * (1 - q) ≤ m * q) (γ0 : 0 < γ) (hγ : 2 * (m + M) ≤ γ ^ 2) (L0 : 0 ≤ L) {f : E → ℝ}
    (hf : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => f z.1)
    (hl : ∀ x y, |f y - f x| ≤ L * √(∑ j with δ j = 0, ‖P j (y - x)‖ ^ 2)) : Loc P s γ f fun j => 2 * L / m * q ^ δ j := by
  have c0 : 0 ≤ 2 * L / m := by positivity
  refine ⟨fun j => by positivity, fun φ c t e z j => ?_⟩
  have h : ∀ x y, |f y - f x| ≤ 2 * L / m * (m / 2 * ‖wt P δ q (y - x)‖) := fun x y => by
    refine (hl x y).trans ?_
    rw [show 2 * L / m * (m / 2 * ‖wt P δ q (y - x)‖) = L * ‖wt P δ q (y - x)‖ by field_simp]
    refine mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩) L0
    rw [wt_norm B q0.le, sum_filter]
    refine sum_le_sum fun j _ => ?_
    split_ifs with h
    · rw [h, pow_zero, one_mul]
    · positivity
  have k := BlkGrad.grad p γ0 (dom_local B W (pot_sym p) m0 q0 q1 hq hγ c0) hf h φ c t e z (P j (gv φ z))
  have w1 : wt P δ q (P j (gv φ z)) = q ^ δ j • P j (gv φ z) := by
    rw [wt, _root_.sum_apply, sum_eq_single j (fun i _ h => by rw [_root_.smul_apply, B.orth i j _ h, smul_zero]) (by simp),
      _root_.smul_apply, B.idem]
  rw [wn_apply c0, w1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg q0.le _), ← mul_assoc, ← B.idem, ← B.sym, B.idem,
    real_inner_self_eq_norm_mul_norm, abs_mul_self] at k
  rcases (norm_nonneg (P j (gv φ z))).eq_or_lt with h | h
  · rw [← h]; positivity
  · exact le_of_mul_le_mul_right k h

end solutions

omit [DecidableEq α] in
/-- **The sum of the numbers** stays bounded when the number of blocks grows: at most `N k` blocks have the distance `k`, and
`∑ N k q ^ k` converges. -/
theorem sum_dist {N : ℕ → ℝ} (h : ∀ k, ((univ.filter fun j => δ j = k).card : ℝ) ≤ N k) (q0 : 0 ≤ q) (hs : Summable fun k => N k * q ^ k) :
    ∑ j, q ^ δ j ≤ ∑' k, N k * q ^ k := by
  classical
  rw [sum_comp (fun k => q ^ k) δ]
  refine (sum_le_sum fun k _ => ?_).trans (hs.sum_le_tsum (univ.image δ) fun k _ => ?_)
  · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (h k) (by positivity)
  · exact mul_nonneg ((Nat.cast_nonneg _).trans (h k)) (by positivity)

omit [DecidableEq α] in
/-- At most `N` blocks at every distance, as in a chain with `N = 2`. -/
theorem sum_const_dist {N : ℝ} (h : ∀ k, ((univ.filter fun j => δ j = k).card : ℝ) ≤ N) (q0 : 0 ≤ q) (q1 : q < 1) :
    ∑ j, q ^ δ j ≤ N / (1 - q) := by
  have g := (hasSum_geometric_of_lt_one q0 q1).mul_left N
  exact (sum_dist h q0 g.summable).trans_eq g.tsum_eq

end RTS.BlkLocal
