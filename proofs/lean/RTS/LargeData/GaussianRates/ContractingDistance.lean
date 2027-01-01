import RTS.LargeData.GaussianRates.GaussianTwoCopies

/-!
# A squared distance that contracts in one step (paper: `prop:gauss-rate`)

`GsrForm.Dat.contract` is a statement about linear functions of the state. For the existence of a stationary law a squared distance `W` of two states is
needed that decreases on average in every step. `Ph k D z` is the second moment of the linear function `z` on the difference of two copies after `k` steps
when the difference starts at `D`. If the sum of these numbers over a basis decays geometrically, then a finite weighted sum of them is such a distance (`weight_of_decay`).
`weight` is the case of the chains of `GsrForm.Dat`.
-/

open Finset Real
open scoped RealInnerProductSpace

namespace RTS.GsrWeight

open DampCov DampLimit NoiseLimit GsrForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {B : Type*} [Fintype B]
variable {p : B → ℝ} {K : B → E →L[ℝ] E} {A H J V : E →L[ℝ] E} {h c s q α l : ℝ}

/-- Positive quadratic functions of the difference of two states. -/
structure Qd (g : E × E → ℝ) : Prop where
  cg : Continuous g
  g0 : ∀ a, 0 ≤ g a
  am : ∀ t : ℝ, 0 < t → ∀ a b, g (a + b) ≤ (1 + t) * g a + (1 + t⁻¹) * g b
  ev : ∀ a, g (-a) = g a
  big : ∃ C, 0 ≤ C ∧ ∀ a, g a ≤ C * (‖a.1‖ ^ 2 + ‖a.2‖ ^ 2)

omit [FiniteDimensional ℝ E] in
theorem Qd.lin (z : E × E) : Qd fun D : E × E => lin 0 z D ^ 2 where
  cg := by unfold NoiseLimit.lin; fun_prop
  g0 := fun a => sq_nonneg _
  am := fun t ht a b => by
    have e : NoiseLimit.lin 0 z (a + b) = NoiseLimit.lin 0 z a + NoiseLimit.lin 0 z b := by
      simp only [NoiseLimit.lin, Prod.fst_add, Prod.snd_add, sub_zero, inner_add_right]; ring
    rw [e]
    obtain ⟨x, hx⟩ : ∃ x, x = NoiseLimit.lin 0 z a := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = NoiseLimit.lin 0 z b := ⟨_, rfl⟩
    rw [← hx, ← hy]
    have k : (1 + t) * x ^ 2 + (1 + t⁻¹) * y ^ 2 - (x + y) ^ 2 = t⁻¹ * (t * x - y) ^ 2 := by field_simp; ring
    have : 0 ≤ t⁻¹ * (t * x - y) ^ 2 := by positivity
    linarith
  ev := fun a => by
    have e : NoiseLimit.lin 0 z (-a) = -NoiseLimit.lin 0 z a := by
      simp only [NoiseLimit.lin, Prod.fst_neg, Prod.snd_neg, sub_zero, inner_neg_right]; ring
    rw [e, neg_sq]
  big := ⟨‖z.1‖ ^ 2 + ‖z.2‖ ^ 2, by positivity, fun a => by
    have a1 := abs_real_inner_le_norm z.1 a.1
    have a2 := abs_real_inner_le_norm z.2 a.2
    have k : |NoiseLimit.lin 0 z a| ≤ ‖z.1‖ * ‖a.1‖ + ‖z.2‖ * ‖a.2‖ := by
      simp only [NoiseLimit.lin, sub_zero]
      exact (abs_add_le _ _).trans (add_le_add a1 a2)
    calc NoiseLimit.lin 0 z a ^ 2 = |NoiseLimit.lin 0 z a| ^ 2 := (sq_abs _).symm
      _ ≤ (‖z.1‖ * ‖a.1‖ + ‖z.2‖ * ‖a.2‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) k 2
      _ ≤ _ := by nlinarith [sq_nonneg (‖z.1‖ * ‖a.2‖ - ‖z.2‖ * ‖a.1‖)]⟩

omit [FiniteDimensional ℝ E] in
theorem Qd.sum {ι : Type*} (u : Finset ι) {g : ι → E × E → ℝ} {a : ι → ℝ} (a0 : ∀ i, 0 ≤ a i) (hg : ∀ i, Qd (g i)) :
    Qd fun D => ∑ i ∈ u, a i * g i D where
  cg := continuous_finsetSum _ fun i _ => continuous_const.mul (hg i).cg
  g0 := fun D => sum_nonneg fun i _ => mul_nonneg (a0 i) ((hg i).g0 D)
  am := fun t ht x y => by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left ((hg i).am t ht x y) (a0 i)
    linarith
  ev := fun x => sum_congr rfl fun i _ => by rw [(hg i).ev]
  big := by
    choose C C0 hC using fun i => (hg i).big
    refine ⟨∑ i ∈ u, a i * C i, sum_nonneg fun i _ => mul_nonneg (a0 i) (C0 i), fun x => ?_⟩
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (hC i x) (a0 i)
    linarith

/-- The second moment of `z` on the difference after `k` steps, from the difference `D`. -/
noncomputable def Ph (p : B → ℝ) (K : B → E →L[ℝ] E) (H : E →L[ℝ] E) (h c : ℝ) (k : ℕ) (D z : E × E) : ℝ :=
  (Op p K H h c)^[k] (fun z => lin 0 z D ^ 2) z

omit [FiniteDimensional ℝ E] in
theorem Ph_succ (k : ℕ) (D z : E × E) : Ph p K H h c (k + 1) D z = ∑ b, p b * Ph p K H h c k D (T H h c (K b) z) := by
  rw [Ph, Function.iterate_succ_apply']; rfl

omit [FiniteDimensional ℝ E] in
theorem Ph_qd (p0 : ∀ b, 0 ≤ p b) (k : ℕ) : ∀ z, Qd fun D => Ph p K H h c k D z := by
  induction k with
  | zero => exact fun z => Qd.lin z
  | succ k ih =>
    intro z
    simp only [Ph_succ]
    exact Qd.sum _ p0 fun b => ih _

omit [FiniteDimensional ℝ E] in
/-- The first step instead of the last. `D' b` is the difference after a step with the batch `b`. -/
theorem Ph_first {D' : B → E × E} {D : E × E} (hD : ∀ b z, lin 0 z (D' b) = lin 0 (T H h c (K b) z) D) (k : ℕ) :
    ∀ z, ∑ b, p b * Ph p K H h c k (D' b) z = Ph p K H h c (k + 1) D z := by
  induction k with
  | zero =>
    intro z
    rw [Ph_succ]
    exact sum_congr rfl fun b _ => by simp only [Ph, Function.iterate_zero, id, hD]
  | succ k ih =>
    intro z
    rw [Ph_succ]
    simp only [← ih, Ph_succ, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

omit [FiniteDimensional ℝ E] in
theorem Ph_le (D : Dat p K A H J V h c s q α l) (k : ℕ) (d : E × E) : ∀ z, Ph p K H h c k d z ≤
    (⟪H d.1, d.1⟫ + 5 / 3 * ‖d.2‖ ^ 2) * (1 - rg h c α l) ^ k * Gt A J V h c z := by
  have r1 : 0 ≤ 1 - rg h c α l := by linarith [D.rg_mem.2]
  have N0 : 0 ≤ ⟪H d.1, d.1⟫ + 5 / 3 * ‖d.2‖ ^ 2 := by
    have := (mul_nonneg D.m0.le (sq_nonneg _)).trans (D.hm d.1)
    positivity
  induction k with
  | zero =>
    intro z
    have := D.probe z d.1 d.2
    simpa only [Ph, Function.iterate_zero, id, lin, sub_zero, pow_zero, mul_one] using this
  | succ k ih =>
    intro z
    have N1 := mul_nonneg N0 (pow_nonneg r1 k)
    rw [Ph_succ]
    refine (D.st.Op_mono ih z).trans ?_
    rw [Op_mul, pow_succ]
    calc _ ≤ (⟪H d.1, d.1⟫ + 5 / 3 * ‖d.2‖ ^ 2) * (1 - rg h c α l) ^ k * ((1 - rg h c α l) * Gt A J V h c z) :=
          mul_le_mul_of_nonneg_left (D.contract z) N1
      _ = _ := by ring

/-- The mean square of the difference after `k` steps. -/
noncomputable def Ps (p : B → ℝ) (K : B → E →L[ℝ] E) (H : E →L[ℝ] E) (h c : ℝ) (k : ℕ) (D : E × E) : ℝ :=
  ∑ i, 1 * (Ph p K H h c k D (stdOrthonormalBasis ℝ E i, 0)) + ∑ i, 1 * Ph p K H h c k D (0, stdOrthonormalBasis ℝ E i)

theorem Qd.add {f g : E × E → ℝ} (hf : Qd f) (hg : Qd g) : Qd fun D => f D + g D := by
  have := Qd.sum (univ : Finset Bool) (g := fun i => if i then f else g) (a := fun _ => 1) (fun _ => zero_le_one) fun i => by
    cases i <;> simpa
  simpa using this

theorem Ps_qd (p0 : ∀ b, 0 ≤ p b) (k : ℕ) : Qd (Ps p K H h c k) :=
  (Qd.sum _ (fun _ => zero_le_one) fun i => Ph_qd p0 k _).add (Qd.sum _ (fun _ => zero_le_one) fun i => Ph_qd p0 k _)

theorem Ps_zero (D : E × E) : Ps p K H h c 0 D = ‖D.1‖ ^ 2 + ‖D.2‖ ^ 2 := by
  have k : ∀ x : E, ∑ i, ⟪stdOrthonormalBasis ℝ E i, x⟫ ^ 2 = ‖x‖ ^ 2 := fun x => by
    rw [← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right x]
    exact sum_congr rfl fun i _ => by rw [norm_eq_abs, sq_abs]
  simp only [Ps, Ph, Function.iterate_zero, id, lin, inner_zero_left, add_zero, zero_add, sub_zero, one_mul, k]

theorem Ps_first {D' : B → E × E} {D : E × E} (hD : ∀ b z, lin 0 z (D' b) = lin 0 (T H h c (K b) z) D) (k : ℕ) :
    ∑ b, p b * Ps p K H h c k (D' b) = Ps p K H h c (k + 1) D := by
  simp only [Ps, one_mul, ← Ph_first hD k, mul_add, mul_sum, sum_add_distrib]
  rw [sum_comm]; congr 1; rw [sum_comm]

theorem Ps_le (D : Dat p K A H J V h c s q α l) : ∃ C, 0 ≤ C ∧ ∀ k d, Ps p K H h c k d ≤ C * (1 - rg h c α l) ^ k * Ps p K H h c 0 d := by
  have r1 : 0 ≤ 1 - rg h c α l := by linarith [D.rg_mem.2]
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ i, Gt A J V h c (stdOrthonormalBasis ℝ E i, 0) + ∑ i, Gt A J V h c (0, stdOrthonormalBasis ℝ E i) := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; exact add_nonneg (sum_nonneg fun i _ => D.Gt_nonneg _) (sum_nonneg fun i _ => D.Gt_nonneg _)
  refine ⟨(‖H‖ + 2) * G, by positivity, fun k d => ?_⟩
  have N : ⟪H d.1, d.1⟫ + 5 / 3 * ‖d.2‖ ^ 2 ≤ (‖H‖ + 2) * (‖d.1‖ ^ 2 + ‖d.2‖ ^ 2) := by
    have a := (real_inner_le_norm (H d.1) d.1).trans (mul_le_mul_of_nonneg_right (H.le_opNorm d.1) (norm_nonneg d.1))
    nlinarith [sq_nonneg ‖d.1‖, sq_nonneg ‖d.2‖, norm_nonneg H, mul_nonneg (norm_nonneg H) (sq_nonneg ‖d.2‖)]
  have P := pow_nonneg r1 k
  calc Ps p K H h c k d ≤ (⟪H d.1, d.1⟫ + 5 / 3 * ‖d.2‖ ^ 2) * (1 - rg h c α l) ^ k * G := by
        rw [Ps, hG, mul_add, mul_sum, mul_sum]
        simp only [one_mul]
        exact add_le_add (sum_le_sum fun i _ => Ph_le D k d _) (sum_le_sum fun i _ => Ph_le D k d _)
    _ ≤ (‖H‖ + 2) * (‖d.1‖ ^ 2 + ‖d.2‖ ^ 2) * (1 - rg h c α l) ^ k * G := by gcongr
    _ = _ := by rw [Ps_zero]; ring

/-- **A squared distance that contracts in every step**, if the mean square of the difference decays geometrically. It is a combination of squares
of linear functions. -/
theorem weight_of_decay (p0 : ∀ b, 0 ≤ p b) {C r : ℝ} (C0 : 0 ≤ C) (r0 : 0 < r) (r1 : r < 1)
    (hC : ∀ k d, Ps p K H h c k d ≤ C * (1 - r) ^ k * Ps p K H h c 0 d) : ∃ (W : E × E → ℝ) (ρ : ℝ), Qd W ∧ 0 < ρ ∧ ρ < 1 ∧
    (∀ d, ‖d.1‖ ^ 2 + ‖d.2‖ ^ 2 ≤ W d) ∧ W ∈ Submodule.span ℝ (Set.range fun z D : E × E => lin 0 z D ^ 2) ∧
    ∀ (D' : B → E × E) (d : E × E), (∀ b z, lin 0 z (D' b) = lin 0 (T H h c (K b) z) d) → ∑ b, p b * W (D' b) ≤ ρ * W d := by
  have sPh : ∀ k z, (fun D => Ph p K H h c k D z) ∈ Submodule.span ℝ (Set.range fun z D : E × E => lin 0 z D ^ 2) := fun k => by
    induction k with
    | zero => exact fun z => Submodule.subset_span ⟨z, rfl⟩
    | succ k ih =>
      intro z
      have : (fun D => Ph p K H h c (k + 1) D z) = ∑ b, p b • fun D => Ph p K H h c k D (T H h c (K b) z) := by
        funext D; rw [Ph_succ, Finset.sum_apply]; rfl
      rw [this]; exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (ih _)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 1 - r / 2 := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by linarith
  have ρ1 : ρ < 1 := by linarith
  have x1 : ρ⁻¹ * (1 - r) < 1 := by rw [inv_mul_lt_iff₀ ρ0]; linarith
  have x0 : 0 ≤ ρ⁻¹ * (1 - r) := mul_nonneg (inv_nonneg.mpr ρ0.le) (by linarith)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (C + 1) by positivity) x1
  have P0 : ∀ k d, 0 ≤ Ps p K H h c k d := fun k d => (Ps_qd p0 k).g0 d
  refine ⟨fun d => ∑ k ∈ range (n + 1), ρ⁻¹ ^ k * Ps p K H h c k d, ρ, Qd.sum _ (fun k => by positivity) fun k => Ps_qd p0 k, ρ0, ρ1,
    fun d => ?_, ?_, fun D' d hD => ?_⟩
  · rw [← Ps_zero (p := p) (K := K) (H := H) (h := h) (c := c) d]
    have := single_le_sum (f := fun k => ρ⁻¹ ^ k * Ps p K H h c k d) (fun k _ => mul_nonneg (by positivity) (P0 k d)) (mem_range.mpr n.succ_pos)
    simpa using this
  · have : (fun d => ∑ k ∈ range (n + 1), ρ⁻¹ ^ k * Ps p K H h c k d) = ∑ k ∈ range (n + 1), ρ⁻¹ ^ k •
        (∑ i, (fun D => Ph p K H h c k D (stdOrthonormalBasis ℝ E i, 0)) + ∑ i, fun D => Ph p K H h c k D (0, stdOrthonormalBasis ℝ E i)) := by
      funext d
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Ps, one_mul]
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => sPh _ _)
      (Submodule.sum_mem _ fun i _ => sPh _ _))
  · have e1 : ∑ b, p b * ∑ k ∈ range (n + 1), ρ⁻¹ ^ k * Ps p K H h c k (D' b) = ∑ k ∈ range (n + 1), ρ⁻¹ ^ k * Ps p K H h c (k + 1) d := by
      simp only [← Ps_first hD, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun b _ => by ring
    have e2 : ρ * ∑ k ∈ range (n + 1), ρ⁻¹ ^ k * Ps p K H h c k d =
        ∑ k ∈ range n, ρ⁻¹ ^ k * Ps p K H h c (k + 1) d + ρ * Ps p K H h c 0 d := by
      rw [sum_range_succ', mul_add, mul_sum, pow_zero, one_mul]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [pow_succ]; field_simp
    simp only
    rw [e1, e2, sum_range_succ]
    refine add_le_add le_rfl ?_
    have k1 := hC (n + 1) d
    have k2 : ρ⁻¹ ^ n * (C * (1 - r) ^ (n + 1)) ≤ ρ := by
      have a : ρ⁻¹ ^ n * (C * (1 - r) ^ (n + 1)) = C * (ρ⁻¹ * (1 - r)) ^ n * (1 - r) := by rw [mul_pow, pow_succ]; ring
      rw [a]
      have b : C * (ρ⁻¹ * (1 - r)) ^ n ≤ 1 := by
        calc _ ≤ C * (1 / (C + 1)) := mul_le_mul_of_nonneg_left hn.le C0
          _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
      calc _ ≤ 1 * (1 - r) := mul_le_mul_of_nonneg_right b (by linarith)
        _ ≤ ρ := by linarith
    calc ρ⁻¹ ^ n * Ps p K H h c (n + 1) d ≤ ρ⁻¹ ^ n * (C * (1 - r) ^ (n + 1) * Ps p K H h c 0 d) := by gcongr
      _ = ρ⁻¹ ^ n * (C * (1 - r) ^ (n + 1)) * Ps p K H h c 0 d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right k2 (P0 0 d)

/-- **A squared distance that contracts in every step**, for the chains of `GsrForm.Dat`. -/
theorem weight (D : Dat p K A H J V h c s q α l) : ∃ (W : E × E → ℝ) (ρ : ℝ), Qd W ∧ 0 < ρ ∧ ρ < 1 ∧ (∀ d, ‖d.1‖ ^ 2 + ‖d.2‖ ^ 2 ≤ W d) ∧
    ∀ (D' : B → E × E) (d : E × E), (∀ b z, lin 0 z (D' b) = lin 0 (T H h c (K b) z) d) → ∑ b, p b * W (D' b) ≤ ρ * W d := by
  obtain ⟨C, C0, hC⟩ := Ps_le D
  obtain ⟨W, ρ, QW, ρ0, ρ1, low, -, con⟩ := weight_of_decay D.st.p0 C0 D.rg_mem.1 D.rg_mem.2 hC
  exact ⟨W, ρ, QW, ρ0, ρ1, low, con⟩

end RTS.GsrWeight
