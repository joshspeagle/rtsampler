import RTS.Accuracy.Epochs.HeatMoments

/-!
# Heat of shuffled epochs, part 3: the errors inside an epoch, and averages over windows (paper: `prop:epoch-heat`)

An epoch uses `m` batches in a random order `v ω`. `Errs` says that their errors along `u` have mean `0` and variance `s`, and covariance
`-q` for two different steps of the same epoch. `hits j` is the mean square of the responses to the first `j` errors. `hits_succ` is its
recursion in `j`: the new error adds its own variance, and it meets the earlier errors of the same epoch through the covariance `-q`.
`mean_add` is the mean of these terms over the steps of an epoch.

`average_of_window` is a statement on sequences: if the means over `m` consecutive terms converge, then so do the means over the first terms.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Matrix Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.EpoHeat

open ChainStep StepSplitting SplitStep KineticRefresh RefreshExpansion EpoWord EpoLaw EpoRec

section errors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {β : Type*} {a : β → E} {γ h : ℝ} {u : E} {L : Fin 2 → ℝ}
variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {m : ℕ} {v : Ω → Fin m → β} {s q : ℝ}

/-- Along `u`, the errors of the batches of an epoch have mean `0` and variance `s`, and covariance `-q` for two different steps. -/
structure Errs (p : Ω → ℝ) (v : Ω → Fin m → β) (a : β → E) (u : E) (s q : ℝ) : Prop where
  mean : ∀ i, ∑ ω, p ω * ⟪u, a (v ω i)⟫ = 0
  var : ∀ i, ∑ ω, p ω * ⟪u, a (v ω i)⟫ ^ 2 = s
  cov : ∀ i j, i ≠ j → ∑ ω, p ω * (⟪u, a (v ω i)⟫ * ⟪u, a (v ω j)⟫) = -q

/-- The error along `u` in step `i` of the epoch. -/
noncomputable def er (v : Ω → Fin m → β) (a : β → E) (u : E) (ω : Ω) (i : ℕ) : ℝ := if hi : i < m then ⟪u, a (v ω ⟨i, hi⟩)⟫ else 0

theorem hit_snoc (w : List β) (b : β) :
    hit γ h a u L (w ++ [b]) = hit γ h a u (L ᵥ* stepM γ h) w + respL γ h L 0 * ⟪u, a b⟫ := by
  induction w with
  | nil => simp [hit]
  | cons c w ih => rw [List.cons_append, hit, hit, ih, List.length_append, List.length_singleton, respL_mul]; ring

omit [Fintype Ω] in
theorem hit_succ (ω : Ω) {j : ℕ} (hj : j < m) : hit γ h a u L ((List.ofFn (v ω)).take (j + 1)) =
    hit γ h a u (L ᵥ* stepM γ h) ((List.ofFn (v ω)).take j) + respL γ h L 0 * er v a u ω j := by
  rw [List.take_succ_eq_append_getElem (by simpa using hj), List.getElem_ofFn, hit_snoc, er, dite_eq_left hj]

omit [Fintype Ω] in
theorem hit_take (ω : Ω) {j : ℕ} (hj : j ≤ m) : ∀ L : Fin 2 → ℝ,
    hit γ h a u L ((List.ofFn (v ω)).take j) = ∑ i ∈ range j, respL γ h L (j - 1 - i) * er v a u ω i := by
  induction j with
  | zero => intro L; simp [hit]
  | succ j ih =>
    intro L
    rw [hit_succ ω hj, ih (Nat.le_of_succ_le hj), sum_range_succ, Nat.add_sub_cancel, Nat.sub_self]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [respL_mul, show j - 1 - i + 1 = j - i by omega]

/-- The mean square of the responses to the first `j` errors of an epoch. -/
noncomputable def hits (γ h : ℝ) (p : Ω → ℝ) (v : Ω → Fin m → β) (a : β → E) (u : E) (L : Fin 2 → ℝ) (j : ℕ) : ℝ :=
  ∑ ω, p ω * hit γ h a u L ((List.ofFn (v ω)).take j) ^ 2

theorem hit_mean (H : Errs p v a u s q) {j : ℕ} (hj : j ≤ m) :
    ∑ ω, p ω * hit γ h a u L ((List.ofFn (v ω)).take j) = 0 := by
  simp only [hit_take _ hj, mul_sum]
  rw [Finset.sum_comm]
  refine sum_eq_zero fun i hi => ?_
  have hi' : i < m := (mem_range.mp hi).trans_le hj
  have e : ∀ ω, p ω * (respL γ h L (j - 1 - i) * er v a u ω i) = respL γ h L (j - 1 - i) * (p ω * ⟪u, a (v ω ⟨i, hi'⟩)⟫) := fun ω => by
    rw [er, dite_eq_left hi']; ring
  simp only [e]
  rw [← mul_sum, H.mean, mul_zero]

/-- What step `j` of an epoch adds to the second moments. -/
noncomputable def add (γ h N s q : ℝ) (L : Fin 2 → ℝ) (j : ℕ) : ℝ :=
  cs γ h ^ 2 * N * L 1 ^ 2 + s * respL γ h L 0 ^ 2 - 2 * q * ∑ i ∈ range j, respL γ h L 0 * respL γ h L (j - i)

theorem hits_succ (H : Errs p v a u s q) {j : ℕ} (hj : j < m) : hits γ h p v a u L (j + 1) =
    hits γ h p v a u (L ᵥ* stepM γ h) j + s * respL γ h L 0 ^ 2 - 2 * q * ∑ i ∈ range j, respL γ h L 0 * respL γ h L (j - i) := by
  have c : ∑ ω, p ω * (hit γ h a u (L ᵥ* stepM γ h) ((List.ofFn (v ω)).take j) * er v a u ω j) =
      -q * ∑ i ∈ range j, respL γ h L (j - i) := by
    simp only [hit_take _ hj.le, sum_mul, mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have i1 := mem_range.mp hi
    have hi' : i < m := i1.trans hj
    have e : ∀ ω, p ω * (respL γ h (L ᵥ* stepM γ h) (j - 1 - i) * er v a u ω i * er v a u ω j) =
        respL γ h L (j - i) * (p ω * (⟪u, a (v ω ⟨i, hi'⟩)⟫ * ⟪u, a (v ω ⟨j, hj⟩)⟫)) := fun ω => by
      rw [er, er, dite_eq_left hi', dite_eq_left hj, respL_mul, show j - 1 - i + 1 = j - i by omega]; ring
    simp only [e]
    rw [← mul_sum, H.cov _ _ fun k => i1.ne (Fin.mk.inj_iff.mp k)]; ring
  have r : ∑ ω, p ω * er v a u ω j ^ 2 = s := by
    rw [← H.var ⟨j, hj⟩]; exact sum_congr rfl fun ω _ => by rw [er, dite_eq_left hj]
  have e : ∀ ω, p ω * hit γ h a u L ((List.ofFn (v ω)).take (j + 1)) ^ 2 =
      p ω * hit γ h a u (L ᵥ* stepM γ h) ((List.ofFn (v ω)).take j) ^ 2 +
        2 * respL γ h L 0 * (p ω * (hit γ h a u (L ᵥ* stepM γ h) ((List.ofFn (v ω)).take j) * er v a u ω j)) +
          respL γ h L 0 ^ 2 * (p ω * er v a u ω j ^ 2) := fun ω => by rw [hit_succ ω hj]; ring
  rw [hits, hits]
  simp only [e]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, c, r, ← mul_sum]
  ring

theorem hits_nonneg (hp : Wt p) (j : ℕ) : 0 ≤ hits γ h p v a u L j := sum_nonneg fun ω _ => mul_nonneg (hp.nn ω) (sq_nonneg _)

omit [InnerProductSpace ℝ E] in
theorem warm_succ (k : ℕ) : warm γ h u L (k + 1) = warm γ h u (L ᵥ* stepM γ h) k + cs γ h ^ 2 * ‖u‖ ^ 2 * L 1 ^ 2 := by
  have e : ∀ i, L ᵥ* stepM γ h ^ (i + 1) = L ᵥ* stepM γ h ᵥ* stepM γ h ^ i := fun i => by rw [Matrix.vecMul_vecMul, ← pow_succ']
  rw [warm, warm, sum_range_succ']; simp only [e, pow_zero, Matrix.vecMul_one]

/-- The mean of the extra terms over the steps of an epoch. -/
theorem mean_add (m0 : 0 < m) (N : ℝ) : (m : ℝ)⁻¹ * ∑ j ∈ range m, add γ h N s q L j = gain γ h N s q m L := by
  have : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
  simp only [add, gain, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  field_simp

end errors

/-! ### Time averages from averages over windows -/

/-- If the means over `m` consecutive terms of a nonnegative sequence converge, then so do the means over its first terms. -/
theorem average_of_window {g : ℕ → ℝ} (g0 : ∀ t, 0 ≤ g t) {m : ℕ} (m0 : 0 < m) {W : ℝ}
    (H : Tendsto (fun t => (m : ℝ)⁻¹ * ∑ j ∈ range m, g (t + j)) atTop (𝓝 W)) :
    Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ range T, g t) atTop (𝓝 W) := by
  have mp : (0 : ℝ) < m := by exact_mod_cast m0
  obtain ⟨B, hB⟩ := H.bddAbove_range
  have b : ∀ t, g t ≤ m * B := fun t => by
    have h1 : (m : ℝ)⁻¹ * ∑ j ∈ range m, g (t + j) ≤ B := hB ⟨t, rfl⟩
    have h2 : g (t + 0) ≤ ∑ j ∈ range m, g (t + j) := single_le_sum (f := fun j => g (t + j)) (fun j _ => g0 _) (mem_range.mpr m0)
    rw [inv_mul_le_iff₀ mp] at h1
    exact h2.trans h1
  have shift : ∀ T j : ℕ, ∑ t ∈ range T, g (t + j) - ∑ t ∈ range T, g t = ∑ i ∈ range j, g (T + i) - ∑ i ∈ range j, g i := fun T j => by
    have h1 := sum_range_add g T j
    have h2 := sum_range_add g j T
    rw [add_comm T j, h2] at h1
    simp only [add_comm j] at h1
    linarith
  have d : ∀ T : ℕ, |∑ t ∈ range T, (m : ℝ)⁻¹ * ∑ j ∈ range m, g (t + j) - ∑ t ∈ range T, g t| ≤ m * (m * B) := fun T => by
    have e : ∑ t ∈ range T, (m : ℝ)⁻¹ * ∑ j ∈ range m, g (t + j) - ∑ t ∈ range T, g t =
        (m : ℝ)⁻¹ * ∑ j ∈ range m, (∑ i ∈ range j, g (T + i) - ∑ i ∈ range j, g i) := by
      simp only [← shift]
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, Finset.sum_comm]
      field_simp
    have k : ∀ j ∈ range m, |∑ i ∈ range j, g (T + i) - ∑ i ∈ range j, g i| ≤ m * (m * B) := fun j hj => by
      have jm : (j : ℝ) ≤ m := by exact_mod_cast (mem_range.mp hj).le
      have mB : 0 ≤ m * B := (g0 0).trans (b 0)
      have u1 : ∑ i ∈ range j, g (T + i) ≤ m * (m * B) := (sum_le_card_nsmul _ _ _ fun i _ => b _).trans (by
        rw [card_range, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right jm mB)
      have u2 : ∑ i ∈ range j, g i ≤ m * (m * B) := (sum_le_card_nsmul _ _ _ fun i _ => b _).trans (by
        rw [card_range, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right jm mB)
      have l1 : 0 ≤ ∑ i ∈ range j, g (T + i) := sum_nonneg fun _ _ => g0 _
      have l2 : 0 ≤ ∑ i ∈ range j, g i := sum_nonneg fun _ _ => g0 _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [e, abs_mul, abs_of_pos (inv_pos.mpr mp), inv_mul_le_iff₀ mp]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ k).trans ?_)
    rw [card_range, nsmul_eq_mul]
  have z : Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * (∑ t ∈ range T, (m : ℝ)⁻¹ * ∑ j ∈ range m, g (t + j) - ∑ t ∈ range T, g t)) atTop (𝓝 0) := by
    have l : Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * (m * (m * B))) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (m * (m * B) : ℝ)
    refine squeeze_zero_norm (fun T => ?_) l
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (T : ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (d T) (by positivity)
  have := H.cesaro.sub z
  rw [sub_zero] at this
  exact this.congr fun T => by ring

end RTS.EpoHeat
