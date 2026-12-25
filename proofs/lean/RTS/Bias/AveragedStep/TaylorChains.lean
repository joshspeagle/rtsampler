import Mathlib

/-!
# Taylor expansions with uniform constants (paper: `thm:averaged`, `lem:onestep-noise`)

* `chain`: Taylor's formula for a chain `f 0, f 1, …` in which `f (i+1)` is the derivative of `f i`.
* `line`: the expansion of a `C^k` function along lines, with one constant for a whole ball.
* `sd2`, `sd3`, `sd4`: bounds on the second difference `F (z + d) + F (z - d) - 2 F z`.
* `landau`: a small function with a bounded fifth-order remainder has small second differences.
-/

open Set Finset Filter Topology
open scoped Nat ContDiff

namespace RTS.AvgTaylor

section chain
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Taylor's formula for a chain of derivatives. -/
theorem chain {T M : ℝ} (k : ℕ) {f : ℕ → ℝ → V}
    (hf : ∀ i < k, ∀ t, |t| ≤ T → HasDerivAt (f i) (f (i + 1) t) t) (hM : ∀ t, |t| ≤ T → ‖f k t‖ ≤ M)
    {t : ℝ} (ht : |t| ≤ T) : ‖f 0 t - ∑ i ∈ range k, (t ^ i / i !) • f i 0‖ ≤ M * |t| ^ k := by
  induction k generalizing f t with
  | zero => simpa using hM t ht
  | succ k ih =>
    have T0 : 0 ≤ T := (abs_nonneg t).trans ht
    have M0 : 0 ≤ M := (norm_nonneg _).trans (hM t ht)
    have sub : ∀ u ∈ uIcc 0 t, |u| ≤ |t| := fun u hu => by
      have := abs_sub_left_of_mem_uIcc hu
      simpa using this
    have step := fun u (hu : |u| ≤ T) => ih (f := fun i => f (i + 1)) (t := u)
      (fun i hi => hf (i + 1) (by omega)) hM hu
    have pd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => ∑ i ∈ range (k + 1), (u ^ i / i !) • f i 0)
        (∑ i ∈ range k, (u ^ i / i !) • f (i + 1) 0) u := fun u => by
      have h1 : ∀ i ∈ range (k + 1), HasDerivAt (fun u : ℝ => (u ^ i / i !) • f i 0)
          ((i * u ^ (i - 1) / i !) • f i 0) u := fun i _ =>
        ((hasDerivAt_pow i u).div_const _).smul_const _
      refine (HasDerivAt.fun_sum h1).congr_deriv ?_
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, zero_div, zero_smul, add_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      have : (i ! : ℝ) ≠ 0 := by positivity
      field_simp
    have hd : ∀ u ∈ uIcc 0 t, HasDerivWithinAt
        (fun u => f 0 u - ∑ i ∈ range (k + 1), (u ^ i / i !) • f i 0)
        (f 1 u - ∑ i ∈ range k, (u ^ i / i !) • f (i + 1) 0) (uIcc 0 t) u := fun u hu =>
      ((hf 0 (by omega) u ((sub u hu).trans ht)).sub (pd u)).hasDerivWithinAt
    have := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le hd (C := M * |t| ^ k)
      (fun u hu => (step u ((sub u hu).trans ht)).trans (by
        have := sub u hu; have := abs_nonneg u; gcongr)) left_mem_uIcc right_mem_uIcc
    have z0 : f 0 0 - ∑ i ∈ range (k + 1), ((0 : ℝ) ^ i / i !) • f i 0 = 0 := by
      rw [Finset.sum_range_succ']; simp
    simp only [z0, sub_zero, Real.norm_eq_abs] at this
    refine this.trans (le_of_eq (by ring))

end chain

section line
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F : Z → ℝ}

/-- `i`-th derivative of `t ↦ F (z + t d)`. -/
noncomputable def der (F : Z → ℝ) (i : ℕ) (z d : Z) : ℝ := iteratedFDeriv ℝ i F z fun _ => d

theorem der_zero (z d : Z) : der F 0 z d = F z := by simp [der]

theorem abs_der_le (i : ℕ) (z d : Z) : |der F i z d| ≤ ‖iteratedFDeriv ℝ i F z‖ * ‖d‖ ^ i := by
  have := (iteratedFDeriv ℝ i F z).le_opNorm fun _ => d
  simpa [der] using this

theorem hasDerivAt_der {k : ℕ} (hF : ContDiff ℝ k F) {i : ℕ} (hi : i < k) (z d : Z) (t : ℝ) :
    HasDerivAt (fun t : ℝ => der F i (z + t • d) d) (der F (i + 1) (z + t • d) d) t := by
  have h1 : Differentiable ℝ (iteratedFDeriv ℝ i F) :=
    hF.differentiable_iteratedFDeriv (by exact_mod_cast hi)
  have h2 : HasDerivAt (fun t : ℝ => z + t • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add z
  have h3 := (h1 (z + t • d)).hasFDerivAt.comp_hasDerivAt t h2
  have h4 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => Z) ℝ fun _ => d).hasFDerivAt
    (x := iteratedFDeriv ℝ i F (z + t • d))).comp_hasDerivAt t h3
  refine h4.congr_deriv ?_
  rw [der, iteratedFDeriv_succ_apply_left]
  rfl

variable [FiniteDimensional ℝ Z]

/-- Derivatives up to order `k` are bounded on balls. -/
theorem der_bound {k : ℕ} (hF : ContDiff ℝ k F) (R : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ i ≤ k, ∀ z, ‖z‖ ≤ R → ‖iteratedFDeriv ℝ i F z‖ ≤ B := by
  have h : ∀ i ≤ k, ∃ B, ∀ z ∈ Metric.closedBall (0 : Z) R, ‖iteratedFDeriv ℝ i F z‖ ≤ B := fun i hi =>
    (isCompact_closedBall (0 : Z) R).exists_bound_of_continuousOn
      (hF.continuous_iteratedFDeriv (by exact_mod_cast hi)).continuousOn
  choose! B hB using h
  refine ⟨∑ i ∈ range (k + 1), |B i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i hi z hz => ?_⟩
  refine (hB i hi z (by simpa using hz)).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _)
    (Finset.mem_range.mpr (by omega))

/-- **Uniform Taylor expansion along lines.** -/
theorem line {k : ℕ} (hF : ContDiff ℝ k F) (R T : ℝ) : ∃ B, 0 ≤ B ∧ ∀ z d : Z, ‖z‖ ≤ R →
    ∀ t : ℝ, |t| * ‖d‖ ≤ T → |F (z + t • d) - ∑ i ∈ range k, t ^ i / i ! * der F i z d| ≤
      B * (|t| * ‖d‖) ^ k := by
  obtain ⟨B, B0, hB⟩ := der_bound hF (R + T)
  refine ⟨B, B0, fun z d hz t ht => ?_⟩
  have := chain (V := ℝ) (T := |t|) (M := B * ‖d‖ ^ k) k (f := fun i t => der F i (z + t • d) d)
    (fun i hi t _ => hasDerivAt_der hF hi z d t) (fun s hs => by
      refine (abs_der_le k _ d).trans ?_
      gcongr
      refine hB k le_rfl _ ((norm_add_le _ _).trans ?_)
      rw [norm_smul, Real.norm_eq_abs]
      have : |s| * ‖d‖ ≤ |t| * ‖d‖ := by gcongr
      linarith) le_rfl
  simp only [zero_smul, add_zero, der_zero, smul_eq_mul, Real.norm_eq_abs] at this
  refine this.trans (le_of_eq (by rw [mul_pow]; ring))

omit [FiniteDimensional ℝ Z] in
/-- The derivatives along a line are found from any chain of derivatives. -/
theorem der_of_chain {k : ℕ} (hF : ContDiff ℝ k F) (z d : Z) {f : ℕ → ℝ → ℝ}
    (h0 : ∀ t, f 0 t = F (z + t • d)) (hf : ∀ i < k, ∀ t, HasDerivAt (f i) (f (i + 1) t) t) :
    ∀ i ≤ k, ∀ t, der F i (z + t • d) d = f i t := by
  intro i
  induction i with
  | zero => intro _ t; rw [der_zero, h0]
  | succ i ih =>
    intro hi t
    have h1 := hasDerivAt_der hF (by omega : i < k) z d t
    have e : (fun t : ℝ => der F i (z + t • d) d) = f i := funext fun s => ih (by omega) s
    rw [e] at h1
    exact h1.unique (hf i (by omega) t)

/-- The second difference. -/
def SD (F : Z → ℝ) (z d : Z) : ℝ := F (z + d) + F (z - d) - 2 * F z

theorem sd2 (hF : ContDiff ℝ 2 F) (R T : ℝ) : ∃ B, 0 ≤ B ∧ ∀ z d : Z, ‖z‖ ≤ R → ‖d‖ ≤ T →
    |SD F z d| ≤ B * ‖d‖ ^ 2 := by
  obtain ⟨B, B0, hB⟩ := line (k := 2) hF R T
  refine ⟨2 * B, by positivity, fun z d hz hd => ?_⟩
  have h1 := abs_le.mp (hB z d hz 1 (by simpa using hd))
  have h2 := abs_le.mp (hB z d hz (-1) (by simpa using hd))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, der_zero, abs_one, abs_neg, one_mul] at h1 h2
  norm_num at h1 h2
  rw [SD, sub_eq_add_neg z d]
  exact abs_le.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

theorem sd4 (hF : ContDiff ℝ 4 F) (R T : ℝ) : ∃ B, 0 ≤ B ∧ ∀ z d : Z, ‖z‖ ≤ R → ‖d‖ ≤ T →
    |SD F z d - der F 2 z d| ≤ B * ‖d‖ ^ 4 := by
  obtain ⟨B, B0, hB⟩ := line (k := 4) hF R T
  refine ⟨2 * B, by positivity, fun z d hz hd => ?_⟩
  have h1 := abs_le.mp (hB z d hz 1 (by simpa using hd))
  have h2 := abs_le.mp (hB z d hz (-1) (by simpa using hd))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, der_zero, abs_one, abs_neg, one_mul] at h1 h2
  norm_num [Nat.factorial] at h1 h2
  rw [SD, sub_eq_add_neg z d]
  exact abs_le.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

/-- The second derivative is Lipschitz on balls for a `C³` function. -/
theorem der2_lip (hF : ContDiff ℝ 3 F) (R : ℝ) : ∃ B, 0 ≤ B ∧ ∀ z z' d : Z, ‖z‖ ≤ R → ‖z'‖ ≤ R →
    |der F 2 z d - der F 2 z' d| ≤ B * ‖z - z'‖ * ‖d‖ ^ 2 := by
  obtain ⟨B, B0, hB⟩ := der_bound hF R
  have h1 : Differentiable ℝ (iteratedFDeriv ℝ 2 F) :=
    hF.differentiable_iteratedFDeriv (by norm_num)
  refine ⟨B, B0, fun z z' d hz hz' => ?_⟩
  have key := (convex_closedBall (0 : Z) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := iteratedFDeriv ℝ 2 F) (fun y _ => (h1 y).hasFDerivAt.hasFDerivWithinAt) (C := B)
    (fun y hy => by
      rw [norm_fderiv_iteratedFDeriv]
      exact hB 3 le_rfl y (by simpa using hy)) (x := z') (y := z) (by simpa using hz') (by simpa using hz)
  have := (iteratedFDeriv ℝ 2 F z - iteratedFDeriv ℝ 2 F z').le_opNorm fun _ => d
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  refine le_trans (le_of_eq ?_) (this.trans ?_)
  · rfl
  · gcongr

theorem sd3 (hF : ContDiff ℝ 3 F) (R T : ℝ) : ∃ B, 0 ≤ B ∧ ∀ z z' d : Z, ‖z‖ ≤ R → ‖z'‖ ≤ R → ‖d‖ ≤ T →
    |SD F z d - der F 2 z' d| ≤ B * (‖z - z'‖ + ‖d‖) * ‖d‖ ^ 2 := by
  obtain ⟨B, B0, hB⟩ := line (k := 3) hF R T
  obtain ⟨A, A0, hA⟩ := der2_lip hF R
  refine ⟨2 * B + A, by positivity, fun z z' d hz hz' hd => ?_⟩
  have h1 := abs_le.mp (hB z d hz 1 (by simpa using hd))
  have h2 := abs_le.mp (hB z d hz (-1) (by simpa using hd))
  have h3 := hA z z' d hz hz'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, der_zero, abs_one, abs_neg, one_mul] at h1 h2
  norm_num [Nat.factorial] at h1 h2
  have h4 : |SD F z d - der F 2 z d| ≤ 2 * B * ‖d‖ ^ 3 := by
    rw [SD, sub_eq_add_neg z d]
    exact abs_le.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  calc |SD F z d - der F 2 z' d| ≤ |SD F z d - der F 2 z d| + |der F 2 z d - der F 2 z' d| :=
        abs_sub_le _ _ _
    _ ≤ 2 * B * ‖d‖ ^ 3 + A * ‖z - z'‖ * ‖d‖ ^ 2 := add_le_add h4 h3
    _ ≤ _ := by
        have a1 : 0 ≤ B * ‖z - z'‖ * ‖d‖ ^ 2 := by positivity
        have a2 : 0 ≤ A * ‖d‖ * ‖d‖ ^ 2 := by positivity
        nlinarith

end line

/-- **Second differences of a small function.** If `f = c₀ + ⋯ + c₄ τ⁴ + r` with `|r| ≤ B |τ|⁵` and
`|f| ≤ M` for `|τ| ≤ ρ`, then `|f τ + f (-τ) - 2 f 0| ≤ 50 (M / ρ² + B ρ³) τ²`. -/
theorem landau {f : ℝ → ℝ} {c : ℕ → ℝ} {B M ρ : ℝ} (ρ0 : 0 < ρ) (B0 : 0 ≤ B)
    (h : ∀ t, |t| ≤ ρ → |f t - ∑ i ∈ range 5, t ^ i / i ! * c i| ≤ B * |t| ^ 5)
    (hM : ∀ t, |t| ≤ ρ → |f t| ≤ M) {t : ℝ} (ht : |t| ≤ ρ) :
    |f t + f (-t) - 2 * f 0| ≤ 50 * (M / ρ ^ 2 + B * ρ ^ 3) * t ^ 2 := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by simpa using ρ0.le))
  have f0 : f 0 = c 0 := by
    have := h 0 (by simpa using ρ0.le)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    norm_num at this
    linarith [sub_eq_zero.mp this]
  -- the even part
  have ev : ∀ t, |t| ≤ ρ → |f t + f (-t) - 2 * f 0 - (t ^ 2 * c 2 + t ^ 4 * (c 4 / 12))| ≤
      2 * B * |t| ^ 5 := fun t ht => by
    have h1 := abs_le.mp (h t ht)
    have h2 := abs_le.mp (h (-t) (by simpa using ht))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg] at h1 h2
    norm_num [Nat.factorial] at h1 h2
    rw [f0]
    refine abs_le.mpr ⟨?_, ?_⟩
    · nlinarith [h1.1, h2.1]
    · nlinarith [h1.2, h2.2]
  have b1 : |ρ ^ 2 * c 2 + ρ ^ 4 * (c 4 / 12)| ≤ 4 * M + 2 * B * ρ ^ 5 := by
    have h1 := abs_le.mp (ev ρ (by rw [abs_of_pos ρ0]))
    have h2 := abs_le.mp (hM ρ (by rw [abs_of_pos ρ0]))
    have h3 := abs_le.mp (hM (-ρ) (by rw [abs_neg, abs_of_pos ρ0]))
    have h4 := abs_le.mp (hM 0 (by simpa using ρ0.le))
    rw [abs_of_pos ρ0] at h1
    exact abs_le.mpr ⟨by linarith [h1.2], by linarith [h1.1]⟩
  have b2 : |(ρ / 2) ^ 2 * c 2 + (ρ / 2) ^ 4 * (c 4 / 12)| ≤ 4 * M + 2 * B * (ρ / 2) ^ 5 := by
    have p2 : 0 < ρ / 2 := by positivity
    have l2 : ρ / 2 ≤ ρ := by linarith
    have h1 := abs_le.mp (ev (ρ / 2) (by rwa [abs_of_pos p2]))
    have h2 := abs_le.mp (hM (ρ / 2) (by rwa [abs_of_pos p2]))
    have h3 := abs_le.mp (hM (-(ρ / 2)) (by rwa [abs_neg, abs_of_pos p2]))
    have h4 := abs_le.mp (hM 0 (by simpa using ρ0.le))
    rw [abs_of_pos p2] at h1
    exact abs_le.mpr ⟨by linarith [h1.2], by linarith [h1.1]⟩
  have q5 : 0 ≤ B * ρ ^ 5 := by positivity
  obtain ⟨b1l, b1u⟩ := abs_le.mp b1
  obtain ⟨b2l, b2u⟩ := abs_le.mp b2
  have c2 : |ρ ^ 2 * c 2| ≤ 23 * M + B * ρ ^ 5 := by
    refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith
  have c4 : |ρ ^ 4 * (c 4 / 12)| ≤ 27 * M + 3 * B * ρ ^ 5 := by
    refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith
  have e := ev t ht
  have t0 := abs_nonneg t
  have r2 : 0 < ρ ^ 2 := by positivity
  have x2 : |t ^ 2 * c 2| ≤ (23 * M + B * ρ ^ 5) / ρ ^ 2 * t ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg t), mul_comm]
    gcongr
    rw [le_div_iff₀ r2]
    calc |c 2| * ρ ^ 2 = |ρ ^ 2 * c 2| := by rw [abs_mul, abs_of_pos r2, mul_comm]
      _ ≤ _ := c2
  have t2 : t ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs]; gcongr
  have x4 : |t ^ 4 * (c 4 / 12)| ≤ (27 * M + 3 * B * ρ ^ 5) / ρ ^ 2 * t ^ 2 := by
    have r4 : 0 < ρ ^ 4 := by positivity
    have y : |c 4 / 12| ≤ (27 * M + 3 * B * ρ ^ 5) / ρ ^ 4 := by
      rw [le_div_iff₀ r4]
      calc |c 4 / 12| * ρ ^ 4 = |ρ ^ 4 * (c 4 / 12)| := by rw [abs_mul, abs_of_pos r4, mul_comm]
        _ ≤ _ := c4
    have N0 : 0 ≤ 27 * M + 3 * B * ρ ^ 5 := by positivity
    calc |t ^ 4 * (c 4 / 12)| = t ^ 2 * t ^ 2 * |c 4 / 12| := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 4)]; ring
      _ ≤ t ^ 2 * ρ ^ 2 * ((27 * M + 3 * B * ρ ^ 5) / ρ ^ 4) := by gcongr
      _ = _ := by field_simp
  have x5 : 2 * B * |t| ^ 5 ≤ 2 * B * ρ ^ 3 * t ^ 2 := by
    calc 2 * B * |t| ^ 5 = 2 * B * |t| ^ 3 * t ^ 2 := by rw [← sq_abs t]; ring
      _ ≤ _ := by gcongr
  have tot : |f t + f (-t) - 2 * f 0| ≤ (23 * M + B * ρ ^ 5) / ρ ^ 2 * t ^ 2 +
      (27 * M + 3 * B * ρ ^ 5) / ρ ^ 2 * t ^ 2 + 2 * B * ρ ^ 3 * t ^ 2 := by
    have h1 := abs_le.mp e
    have h2 := abs_le.mp x2
    have h3 := abs_le.mp x4
    exact abs_le.mpr ⟨by linarith [h1.1, h2.1, h3.1], by linarith [h1.2, h2.2, h3.2]⟩
  refine tot.trans ?_
  have : (23 * M + B * ρ ^ 5) / ρ ^ 2 * t ^ 2 + (27 * M + 3 * B * ρ ^ 5) / ρ ^ 2 * t ^ 2 +
      2 * B * ρ ^ 3 * t ^ 2 = (50 * (M / ρ ^ 2) + 6 * (B * ρ ^ 3)) * t ^ 2 := by
    field_simp; ring
  rw [this]
  have p1 : 0 ≤ M / ρ ^ 2 := by positivity
  have p2 : 0 ≤ B * ρ ^ 3 := by positivity
  gcongr
  linarith

/-- **Second differences of a small smooth function.** If `F (w, p) = O(|w|^m)` for the parameters `p`
in a bounded set and `F` is `C⁵`, then the second differences in `w` are `O(|v|² (|w| + |v|)^(m-2))`. -/
theorem small {W P : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {F : W × P → ℝ} (hF : ContDiff ℝ 5 F)
    {S : Set P} {R T A : ℝ} (T0 : 0 ≤ T) (A0 : 0 ≤ A) (hS : ∀ p ∈ S, ‖p‖ ≤ R) {m : ℕ} (hm : m ≤ 3)
    (h : ∀ p ∈ S, ∀ w, ‖w‖ ≤ 4 * T → |F (w, p)| ≤ A * ‖w‖ ^ (m + 2)) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ S, ∀ w v, ‖w‖ ≤ T → ‖v‖ ≤ T →
      |SD (fun w => F (w, p)) w v| ≤ C * ‖v‖ ^ 2 * (‖w‖ + ‖v‖) ^ m := by
  obtain ⟨B, B0, hB⟩ := line hF (T + |R|) (2 * T)
  refine ⟨50 * (A * 2 ^ (m + 2) + B * (2 * T) ^ (3 - m)), by positivity, fun p hp w v hw hv => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [SD]; ring_nf; try simp
  have n0 : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  set ρ := ‖w‖ + ‖v‖ with hρ
  have ρ0 : 0 < ρ := by have := norm_nonneg w; positivity
  have ρT : ρ ≤ 2 * T := by linarith
  set e : W := ‖v‖⁻¹ • v with he
  have e1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']
  have ev : ‖v‖ • e = v := by rw [he, smul_smul, mul_inv_cancel₀ n0.ne', one_smul]
  have d1 : ‖((e, 0) : W × P)‖ = 1 := by rw [Prod.norm_def, e1]; simp
  have z1 : ‖((w, p) : W × P)‖ ≤ T + |R| := by
    rw [Prod.norm_def]
    have := hS p hp
    exact max_le (by linarith [abs_nonneg R]) (by linarith [le_abs_self R])
  have key := landau (f := fun t : ℝ => F (w + t • e, p)) (c := fun i => der F i (w, p) (e, 0)) (B := B)
    (M := A * (2 * ρ) ^ (m + 2)) ρ0 B0 (fun t ht => by
      have := hB (w, p) (e, 0) z1 t (by rw [d1, mul_one]; linarith)
      rw [d1, mul_one] at this
      simpa using this) (fun t ht => by
      have b : ‖w + t • e‖ ≤ 2 * ρ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, e1, mul_one, Real.norm_eq_abs]
        linarith [norm_nonneg v]
      refine (h p hp _ (by linarith)).trans ?_
      gcongr) (t := ‖v‖) (by rw [abs_of_pos n0]; linarith [norm_nonneg w])
  have s1 : SD (fun w => F (w, p)) w v =
      F (w + ‖v‖ • e, p) + F (w + (-‖v‖) • e, p) - 2 * F (w + (0 : ℝ) • e, p) := by
    rw [neg_smul, ev, zero_smul, add_zero, ← sub_eq_add_neg]; rfl
  rw [s1]
  refine key.trans ?_
  have e2 : A * (2 * ρ) ^ (m + 2) / ρ ^ 2 = A * 2 ^ (m + 2) * ρ ^ m := by
    rw [mul_pow, pow_add ρ m 2]; field_simp
  have e3 : ρ ^ 3 = ρ ^ (3 - m) * ρ ^ m := by rw [← pow_add]; congr 1; omega
  have e4 : ρ ^ (3 - m) ≤ (2 * T) ^ (3 - m) := by gcongr
  rw [e2, e3]
  have r0 : 0 ≤ ρ ^ m := by positivity
  calc 50 * (A * 2 ^ (m + 2) * ρ ^ m + B * (ρ ^ (3 - m) * ρ ^ m)) * ‖v‖ ^ 2 ≤
        50 * (A * 2 ^ (m + 2) * ρ ^ m + B * ((2 * T) ^ (3 - m) * ρ ^ m)) * ‖v‖ ^ 2 := by gcongr
    _ = _ := by ring

end RTS.AvgTaylor
