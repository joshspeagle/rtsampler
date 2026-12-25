import Mathlib

/-!
# Second moments of a random linear recursion (paper: `thm:control`)

`Op p T F z = ∑ b, p b * F (T b z)` acts on functions of a finite-dimensional space `V`, for linear maps `T b`. `G` is
continuous, positive and homogeneous of degree two. If two applications of `Op` make `G` strictly smaller away from zero, some
equivalent function contracts in one application (`contract`), and `track` gives the geometric convergence of means and second
moments. -/

open Finset Filter Topology Real

namespace RTS.CostDecay

variable {V B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype B] {p : B → ℝ} {T : B → V →L[ℝ] V}
  {F G : V → ℝ}

/-- One step acting on functions. -/
def Op (p : B → ℝ) (T : B → V →L[ℝ] V) (F : V → ℝ) (z : V) : ℝ := ∑ b, p b * F (T b z)

theorem Op_mono (p0 : ∀ b, 0 ≤ p b) (h : ∀ z, F z ≤ G z) (z : V) : Op p T F z ≤ Op p T G z :=
  sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h _) (p0 b)

theorem Op_add (F G : V → ℝ) (z : V) : Op p T (fun z => F z + G z) z = Op p T F z + Op p T G z := by
  simp only [Op, mul_add, sum_add_distrib]

theorem Op_mul (t : ℝ) (F : V → ℝ) (z : V) : Op p T (fun z => t * F z) z = t * Op p T F z := by
  simp only [Op, mul_sum]; exact sum_congr rfl fun b _ => by ring

theorem Op_nonneg (p0 : ∀ b, 0 ≤ p b) (h : ∀ z, 0 ≤ F z) (z : V) : 0 ≤ Op p T F z := sum_nonneg fun b _ => mul_nonneg (p0 b)
    (h _)

theorem Op_cont (h : Continuous F) : Continuous (Op p T F) := by unfold Op; fun_prop

theorem Op_smul (h : ∀ (t : ℝ) z, F (t • z) = t ^ 2 * F z) (t : ℝ) (z : V) : Op p T F (t • z) = t ^ 2 * Op p T F z := by
  simp only [Op, map_smul, h, mul_sum]; exact sum_congr rfl fun b _ => by ring

/-- A continuous function that is homogeneous of degree two is bounded by `G`. If it is smaller than `G` away from zero, the
factor can be smaller than one. -/
theorem quad [FiniteDimensional ℝ V] (cF : Continuous F) (sF : ∀ (t : ℝ) z, F (t • z) = t ^ 2 * F z) (cG : Continuous G)
    (sG : ∀ (t : ℝ) z, G (t • z) = t ^ 2 * G z) (G1 : ∀ z, z ≠ 0 → 0 < G z) :
    (∃ D, 0 ≤ D ∧ ∀ z, |F z| ≤ D * G z) ∧ ((∀ z, z ≠ 0 → F z < G z) → ∃ κ, 0 < κ ∧ κ < 1 ∧ ∀ z, F z ≤ κ * G z) := by
  have F0 : F 0 = 0 := by have := sF 0 0; rwa [zero_smul, zero_pow two_ne_zero, zero_mul] at this
  have G0 : G 0 = 0 := by have := sG 0 0; rwa [zero_smul, zero_pow two_ne_zero, zero_mul] at this
  rcases (Metric.sphere (0 : V) 1).eq_empty_or_nonempty with e | e
  · have hz : ∀ z : V, z = 0 := fun z => by
      by_contra hz
      have nz := norm_pos_iff.mpr hz
      have : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : V) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nz.ne']
      rw [e] at this; exact this
    exact ⟨⟨0, le_rfl, fun z => by rw [hz z, F0]; simp⟩, fun _ => ⟨1 / 2,
        by norm_num, by norm_num, fun z => by rw [hz z, F0, G0]; simp⟩⟩
  · have ne : ∀ z ∈ Metric.sphere (0 : V) 1, z ≠ 0 := fun z hz h0 => by
      rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hz; exact zero_ne_one hz
    have ex : ∀ (R : V → ℝ), Continuous R → (∀ (t : ℝ) z, R (t • z) = t ^ 2 * R z) → ∃ y ∈ Metric.sphere (0 : V) 1, ∀ z, R z ≤
        R y / G y * G z := by
      intro R cR sR
      obtain ⟨y, hy, hm⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn e
        (cR.continuousOn.div cG.continuousOn fun z hz => (G1 z (ne z hz)).ne')
      refine ⟨y, hy, fun z => ?_⟩
      rcases eq_or_ne z 0 with rfl | hz
      · have R0 : R 0 = 0 := by have := sR 0 0; rwa [zero_smul, zero_pow two_ne_zero, zero_mul] at this
        rw [R0, G0, mul_zero]
      · have nz := norm_pos_iff.mpr hz
        have mm : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : V) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nz.ne']
        have a : R (‖z‖⁻¹ • z) / G (‖z‖⁻¹ • z) ≤ R y / G y := hm mm
        rwa [sR, sG, mul_div_mul_left _ _ (by positivity), div_le_iff₀ (G1 z hz)] at a
    refine ⟨?_, fun lt => ?_⟩
    · obtain ⟨y, hy, h⟩ := ex (fun z => |F z|) cF.abs fun t z => by rw [sF, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact ⟨|F y| / G y, div_nonneg (abs_nonneg _) (G1 y (ne y hy)).le, h⟩
    · obtain ⟨y, hy, h⟩ := ex F cF sF
      have gy := G1 y (ne y hy)
      have l1 : F y / G y < 1 := (div_lt_one gy).mpr (lt y (ne y hy))
      refine ⟨max (F y / G y) (1 / 2), lt_max_of_lt_right (by norm_num), max_lt l1 (by norm_num), fun z => (h z).trans ?_⟩
      refine mul_le_mul_of_nonneg_right (le_max_left _ _) ?_
      rcases eq_or_ne z 0 with rfl | hz
      · exact G0.ge
      · exact (G1 z hz).le

variable (p0 : ∀ b, 0 ≤ p b) (cG : Continuous G) (sG : ∀ (t : ℝ) z, G (t • z) = t ^ 2 * G z) (G1 : ∀ z, z ≠ 0 → 0 < G z)
  (le1 : ∀ z, Op p T G z ≤ G z) (lt2 : ∀ z, z ≠ 0 → Op p T (Op p T G) z < G z)
include p0 cG sG G1 le1 lt2

/-- Some function `L` with `G ≤ L ≤ A G` contracts in one step. -/
theorem contract [FiniteDimensional ℝ V] : ∃ (δ A : ℝ) (L : V → ℝ), 0 < δ ∧ δ < 1 ∧ 0 ≤ A ∧ (∀ z, 0 ≤ G z) ∧ (∀ z, G z ≤ L z) ∧
    (∀ z, L z ≤ A * G z) ∧
    ∀ z, Op p T L z ≤ δ ^ 2 * L z := by
  have G0 : ∀ z, 0 ≤ G z := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · have := sG 0 0; rw [zero_smul, zero_pow two_ne_zero, zero_mul] at this; exact this.ge
    · exact (G1 z hz).le
  obtain ⟨κ, κ0, κ1, hκ⟩ := (quad (F := Op p T (Op p T G)) (Op_cont (Op_cont cG)) (Op_smul (Op_smul sG)) cG sG G1).2 lt2
  obtain ⟨r, hr⟩ : ∃ r, r = √κ := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have rr : r * r = κ := by rw [hr]; exact mul_self_sqrt κ0.le
  have r1 : r < 1 := by nlinarith
  refine ⟨√r, 1 + r⁻¹, fun z => G z + r⁻¹ * Op p T G z, sqrt_pos.mpr r0, ?_,
      by positivity, G0, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · rw [sqrt_lt' one_pos]; simpa using r1
  · exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr r0.le) (Op_nonneg p0 G0 z))
  · have := mul_le_mul_of_nonneg_left (le1 z) (inv_nonneg.mpr r0.le)
    dsimp only; linarith
  · rw [Op_add, Op_mul, sq_sqrt r0.le]
    have := mul_le_mul_of_nonneg_left (hκ z) (inv_nonneg.mpr r0.le)
    have e : r⁻¹ * (κ * G z) = r * G z := by rw [← rr]; field_simp
    have e2 : r * (G z + r⁻¹ * Op p T G z) = r * G z + Op p T G z := by field_simp
    rw [e2]; linarith

/-- Means `l k` of a random linear recursion and errors `e k` of its second moments decay geometrically. -/
theorem track [FiniteDimensional ℝ V] {l e : ℕ → V → ℝ} {D : ℝ} (D0 : 0 ≤ D) (l0 : ∀ z, l 0 z ^ 2 ≤ D * G z)
    (e0 : ∀ z, e 0 z ≤ D * G z)
    (hl : ∀ k z, l (k + 1) z ^ 2 ≤ Op p T (fun z => l k z ^ 2) z)
    (he : ∀ k z, ∃ q, 0 ≤ q ∧ q ^ 2 ≤ D * G z * Op p T (fun z => l k z ^ 2) z ∧ e (k + 1) z ≤ Op p T (e k) z + 2 * q) :
    ∃ C γ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧ ∀ k z, l k z ^ 2 ≤ (C * γ ^ k) ^ 2 * G z ∧ e k z ≤ C * γ ^ k * G z := by
  obtain ⟨δ, A, L, δ0, δ1, A0, G0, hGL, hLA, hL⟩ := contract p0 cG sG G1 le1 lt2
  have L0 : ∀ z, 0 ≤ L z := fun z => (G0 z).trans (hGL z)
  have a : ∀ k z, l k z ^ 2 ≤ D * (δ ^ k) ^ 2 * L z := fun k => by
    induction k with
    | zero => intro z; simpa using (l0 z).trans (mul_le_mul_of_nonneg_left (hGL z) D0)
    | succ k ih =>
      intro z
      refine (hl k z).trans ((Op_mono p0 ih z).trans ?_)
      rw [Op_mul]
      calc _ ≤ D * (δ ^ k) ^ 2 * (δ ^ 2 * L z) := mul_le_mul_of_nonneg_left (hL z) (by positivity)
        _ = _ := by ring
  obtain ⟨c, hc⟩ : ∃ c, c = D + 2 * D / (1 - δ) := ⟨_, rfl⟩
  have d1 : 0 < 1 - δ := by linarith
  have c0 : D ≤ c := by rw [hc]; exact le_add_of_nonneg_right (by positivity)
  have c1 : c * δ + 2 * D ≤ c := by
    have : 2 * D / (1 - δ) * (1 - δ) = 2 * D := by field_simp
    have : c * (1 - δ) = D * (1 - δ) + 2 * D := by rw [hc, add_mul, this]
    nlinarith [mul_nonneg D0 d1.le]
  have hc0 := D0.trans c0
  have b : ∀ k z, e k z ≤ c * δ ^ k * L z := fun k => by
    induction k with
    | zero => intro z; simpa using (e0 z).trans (mul_le_mul c0 (hGL z) (G0 z) hc0)
    | succ k ih =>
      intro z
      obtain ⟨q, q0, q1, q2⟩ := he k z
      have h1 : Op p T (e k) z ≤ c * δ ^ k * (δ ^ 2 * L z) := by
        refine (Op_mono p0 ih z).trans ?_
        rw [Op_mul]; exact mul_le_mul_of_nonneg_left (hL z) (by positivity)
      have h2 : Op p T (fun z => l k z ^ 2) z ≤ D * (δ ^ (k + 1)) ^ 2 * L z := by
        refine (Op_mono p0 (a k) z).trans ?_
        rw [Op_mul]
        calc _ ≤ D * (δ ^ k) ^ 2 * (δ ^ 2 * L z) := mul_le_mul_of_nonneg_left (hL z) (by positivity)
          _ = _ := by ring
      have h3 : q ≤ D * δ ^ (k + 1) * L z := by
        refine abs_le_of_sq_le_sq' ?_ (by have := L0 z; positivity) |>.2
        have : D * G z * Op p T (fun z => l k z ^ 2) z ≤ D * L z * (D * (δ ^ (k + 1)) ^ 2 * L z) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hGL z) D0) h2 (Op_nonneg p0 (fun z => sq_nonneg _) z) (mul_nonneg D0 (L0 z))
        calc q ^ 2 ≤ D * L z * (D * (δ ^ (k + 1)) ^ 2 * L z) := q1.trans this
          _ = (D * δ ^ (k + 1) * L z) ^ 2 := by ring
      refine q2.trans ?_
      calc _ ≤ c * δ ^ k * (δ ^ 2 * L z) + 2 * (D * δ ^ (k + 1) * L z) := by linarith
        _ = (c * δ + 2 * D) * (δ ^ (k + 1) * L z) := by ring
        _ ≤ c * (δ ^ (k + 1) * L z) := mul_le_mul_of_nonneg_right c1 (by have := L0 z; positivity)
        _ = _ := by ring
  refine ⟨c * A + √(D * A), δ, by positivity, δ0, δ1, fun k z => ⟨?_, ?_⟩⟩
  · calc l k z ^ 2 ≤ D * (δ ^ k) ^ 2 * (A * G z) := (a k z).trans (mul_le_mul_of_nonneg_left (hLA z) (by positivity))
      _ = (√(D * A) * δ ^ k) ^ 2 * G z := by rw [mul_pow, sq_sqrt (by positivity)]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (G0 z)
        have : √(D * A) * δ ^ k ≤ (c * A + √(D * A)) * δ ^ k :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
        exact pow_le_pow_left₀ (by positivity) this 2
  · calc _ ≤ c * δ ^ k * (A * G z) := (b k z).trans (mul_le_mul_of_nonneg_left (hLA z) (by positivity))
      _ = c * A * δ ^ k * G z := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (G0 z)
        exact le_add_of_nonneg_right (sqrt_nonneg _)

/-- The equation `Γ = Op Γ + N` for a function `N ≥ 0` with `N ≤ D G`. The solution lies below every supersolution `F ≥ 0` and
above every subsolution that is bounded by a multiple of `G`. -/
theorem fixed [FiniteDimensional ℝ V] {N : V → ℝ} {D : ℝ} (N0 : ∀ z, 0 ≤ N z) (D0 : 0 ≤ D) (hN : ∀ z, N z ≤ D * G z) :
    ∃ Γ : V → ℝ, (∀ z, Γ z = Op p T Γ z + N z) ∧ (∀ z, 0 ≤ Γ z) ∧ (∃ D', 0 ≤ D' ∧ ∀ z, Γ z ≤ D' * G z) ∧
      (∀ F : V → ℝ, (∀ z, 0 ≤ F z) → (∀ z, Op p T F z + N z ≤ F z) → ∀ z, Γ z ≤ F z) ∧
      ∀ F : V → ℝ, (∃ D', 0 ≤ D' ∧ ∀ z, F z ≤ D' * G z) → (∀ z, F z ≤ Op p T F z + N z) → ∀ z, F z ≤ Γ z := by
  obtain ⟨δ, A, L, δ0, δ1, A0, G0, hGL, hLA, hL⟩ := contract p0 cG sG G1 le1 lt2
  have L0 : ∀ z, 0 ≤ L z := fun z => (G0 z).trans (hGL z)
  let S : ℕ → V → ℝ := fun k => (fun F z => Op p T F z + N z)^[k] fun _ => 0
  have Ss : ∀ k z, S (k + 1) z = Op p T (S k) z + N z := fun k z => by simp only [S, Function.iterate_succ_apply']
  have S0 : ∀ z, S 0 z = 0 := fun z => rfl
  have mono : ∀ k z, S k z ≤ S (k + 1) z := fun k => by
    induction k with
    | zero => intro z; rw [Ss, S0]; exact add_nonneg (Op_nonneg p0 (fun z => le_rfl) z) (N0 z)
    | succ k ih => intro z; rw [Ss k, Ss (k + 1)]; exact add_le_add (Op_mono p0 ih z) le_rfl
  have below : ∀ F : V → ℝ, (∀ z, 0 ≤ F z) → (∀ z, Op p T F z + N z ≤ F z) → ∀ k z, S k z ≤ F z := fun F F0 hF k => by
    induction k with
    | zero => exact F0
    | succ k ih => intro z; rw [Ss]; exact (add_le_add (Op_mono p0 ih z) le_rfl).trans (hF z)
  have d2 : 0 < 1 - δ ^ 2 := by nlinarith
  -- a multiple of `L` is a supersolution
  have super : ∀ z, Op p T (fun z => D / (1 - δ ^ 2) * L z) z + N z ≤ D / (1 - δ ^ 2) * L z := fun z => by
    rw [Op_mul]
    have h1 := mul_le_mul_of_nonneg_left (hL z) (by positivity : 0 ≤ D / (1 - δ ^ 2))
    have h2 := (hN z).trans (mul_le_mul_of_nonneg_left (hGL z) D0)
    have e : D / (1 - δ ^ 2) * (δ ^ 2 * L z) + D * L z = D / (1 - δ ^ 2) * L z := by field_simp; ring
    linarith
  have F0 : ∀ z, 0 ≤ D / (1 - δ ^ 2) * L z := fun z => mul_nonneg (by positivity) (L0 z)
  have lim : ∀ z, ∃ x, Tendsto (fun k => S k z) atTop (𝓝 x) := fun z =>
    ⟨_, tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k => mono k z) ⟨_, by rintro _ ⟨k, rfl⟩; exact below _ F0 super k z⟩⟩
  choose Γ hΓ using lim
  have fix : ∀ z, Γ z = Op p T Γ z + N z := fun z => by
    have h1 : Tendsto (fun k => S (k + 1) z) atTop (𝓝 (Op p T Γ z + N z)) := by
      simp only [Ss]
      refine Tendsto.add ?_ tendsto_const_nhds
      exact tendsto_finsetSum _ fun b _ => (hΓ _).const_mul _
    exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (hΓ z)) h1
  have sup : ∀ F : V → ℝ, (∀ z, 0 ≤ F z) → (∀ z, Op p T F z + N z ≤ F z) → ∀ z, Γ z ≤ F z := fun F F0 hF z =>
    le_of_tendsto (hΓ z) (Eventually.of_forall fun k => below F F0 hF k z)
  have Γ0 : ∀ z, 0 ≤ Γ z := fun z => ge_of_tendsto (hΓ z) (Eventually.of_forall fun k => by
    induction k generalizing z with
    | zero => exact le_rfl
    | succ k ih => rw [Ss]; exact add_nonneg (Op_nonneg p0 ih z) (N0 z))
  have up := sup _ F0 super
  refine ⟨Γ, fix, Γ0, ⟨D / (1 - δ ^ 2) * A, by positivity, fun z => (up z).trans ?_⟩, sup, fun F ⟨D', D0', hF'⟩ hF z => ?_⟩
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hLA z) (by positivity)
  · have key : ∀ k z, F z - Γ z ≤ D' * (δ ^ 2) ^ k * L z := fun k => by
      induction k with
      | zero => intro z; have := (hF' z).trans (mul_le_mul_of_nonneg_left (hGL z) D0'); rw [pow_zero, mul_one]; linarith [Γ0 z]
      | succ k ih =>
        intro z
        have h1 := Op_mono (T := T) p0 ih z
        rw [Op_mul] at h1
        have h2 : Op p T (fun z => F z - Γ z) z = Op p T F z - Op p T Γ z := by simp only [Op, mul_sub, sum_sub_distrib]
        have h3 := mul_le_mul_of_nonneg_left (hL z) (by positivity : 0 ≤ D' * (δ ^ 2) ^ k)
        rw [h2] at h1
        calc _ ≤ Op p T F z - Op p T Γ z := by rw [fix z]; linarith [hF z]
          _ ≤ D' * (δ ^ 2) ^ k * (δ ^ 2 * L z) := h1.trans h3
          _ = _ := by ring
    have t : Tendsto (fun k : ℕ => D' * (δ ^ 2) ^ k * L z) atTop (𝓝 (D' * 0 * L z)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by nlinarith)).const_mul _).mul_const _
    have := ge_of_tendsto t (Eventually.of_forall fun k => key k z)
    simp only [mul_zero, zero_mul] at this
    linarith

end RTS.CostDecay
