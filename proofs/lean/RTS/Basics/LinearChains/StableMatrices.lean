import Mathlib

/-!
# Stable linear chains and flows

A square matrix with all eigenvalues inside the unit circle has powers that tend to zero, and one
with all eigenvalues in the open left half plane has `exp (t M) → 0` at an exponential rate.
-/

open Filter Topology Matrix

namespace RTS.StableFlow

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem complete : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ _

/-- Eigenvalues inside the unit circle: the powers are bounded by a geometric sequence. -/
theorem pow_decay (A : Matrix n n ℂ) (h : ∀ z ∈ spectrum ℂ A, ‖z‖ < 1) :
    ∃ r < 1, 0 < r ∧ ∃ C, ∀ k : ℕ, ‖A ^ k‖ ≤ C * r ^ k := by
  have := complete (n := n)
  cases isEmpty_or_nonempty n
  · refine ⟨1 / 2, by norm_num, by norm_num, 0, fun k => ?_⟩
    have : A ^ k = 0 := Subsingleton.elim _ _
    simp [this]
  have hr : spectralRadius ℂ A < 1 := by
    obtain ⟨z, hz, e⟩ := spectrum.exists_eNorm_eq_spectralRadius A
    rw [← e, ← ofReal_norm, ENNReal.ofReal_lt_one]; exact h z hz
  obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  have h2 : r < 1 := by exact_mod_cast h2
  have r0 : 0 < r := by
    refine pos_iff_ne_zero.mpr fun h0 => ?_
    rw [h0] at h1; simp at h1
  have lim := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius A
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((lim.eventually (gt_mem_nhds h1)).and (eventually_ge_atTop 1))
  have big : ∀ k, N ≤ k → ‖A ^ k‖ ≤ (r : ℝ) ^ k := fun k hk => by
    obtain ⟨a, b⟩ := hN k hk
    have k0 : (0:ℝ) < k := by exact_mod_cast b
    have h3 := ENNReal.rpow_le_rpow a.le k0.le
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ k0.ne', ENNReal.rpow_one, ENNReal.rpow_natCast] at h3
    have : ‖A ^ k‖₊ ≤ r ^ k := by exact_mod_cast h3
    exact_mod_cast this
  refine ⟨r, by exact_mod_cast h2, by exact_mod_cast r0,
    1 + ∑ j ∈ Finset.range N, ‖A ^ j‖ / (r : ℝ) ^ j, fun k => ?_⟩
  have rk : (0:ℝ) < (r : ℝ) ^ k := by positivity
  have s0 : 0 ≤ ∑ j ∈ Finset.range N, ‖A ^ j‖ / (r : ℝ) ^ j := Finset.sum_nonneg fun j _ => by positivity
  rcases le_or_gt N k with hk | hk
  · calc ‖A ^ k‖ ≤ 1 * (r : ℝ) ^ k := by rw [one_mul]; exact big k hk
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) rk.le
  · have := Finset.single_le_sum (f := fun j => ‖A ^ j‖ / (r : ℝ) ^ j) (fun j _ => by positivity)
      (Finset.mem_range.mpr hk)
    rw [← div_le_iff₀ rk]; linarith

/-- Entries of the powers tend to zero. -/
theorem pow_entry (A : Matrix n n ℂ) (h : ∀ z ∈ spectrum ℂ A, ‖z‖ < 1) (i j : n) :
    Tendsto (fun k => (A ^ k) i j) atTop (𝓝 0) := by
  obtain ⟨r, r1, r0, C, hC⟩ := pow_decay A h
  have h1 : Tendsto (fun k => A ^ k) atTop (𝓝 0) := by
    refine squeeze_zero_norm hC ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).const_mul C
  have h2 := ((Matrix.entryLinearMap ℂ ℂ i j).continuous_of_finiteDimensional.tendsto 0).comp h1
  simpa [Function.comp_def] using h2

/-- The spectrum of `exp M` consists of exponentials of eigenvalues of `M`. -/
theorem spectrum_exp (M : Matrix n n ℂ) {z : ℂ} (hz : z ∈ spectrum ℂ (NormedSpace.exp M)) :
    ∃ l ∈ spectrum ℂ M, z = Complex.exp l := by
  have := complete (n := n)
  -- `exp M` is a polynomial in `M`
  have hcl : IsClosed ((Algebra.adjoin ℂ {M} : Subalgebra ℂ (Matrix n n ℂ)) : Set (Matrix n n ℂ)) :=
    (Subalgebra.toSubmodule (Algebra.adjoin ℂ {M})).isClosed_of_finiteDimensional
  have hmem : NormedSpace.exp M ∈ Algebra.adjoin ℂ {M} := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    refine hcl.mem_of_tendsto (NormedSpace.expSeries_summable' (𝕂 := ℂ) M).hasSum.tendsto_sum_nat
      (.of_forall fun k => ?_)
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℂ M) _) _
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have hp : Polynomial.aeval M p = NormedSpace.exp M := hp
  cases isEmpty_or_nonempty n
  · exact absurd hz (by simp [spectrum.of_subsingleton])
  rw [← hp, spectrum.map_polynomial_aeval_of_nonempty M p
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ M)] at hz
  obtain ⟨l, hl, e⟩ := hz
  refine ⟨l, hl, ?_⟩
  -- an eigenvector shows `p l = exp l`
  have hd : (algebraMap ℂ (Matrix n n ℂ) l - M).det = 0 := by
    by_contra h0
    exact hl ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h0))
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hv : M *ᵥ v = l • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec] at hv
    exact hv.symm
  have hk : ∀ k : ℕ, (M ^ k) *ᵥ v = l ^ k • v := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  let φ : Matrix n n ℂ →ₗ[ℂ] (n → ℂ) := (Matrix.mulVecBilin ℂ ℂ).flip v
  have hφ : ∀ A, φ A = A *ᵥ v := fun A => rfl
  have h1 : φ (NormedSpace.exp M) = Complex.exp l • v := by
    have s1 : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • M ^ k) (NormedSpace.exp M) := by
      rw [NormedSpace.exp_eq_tsum ℂ]; exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) M).hasSum
    have s2 := s1.map φ φ.continuous_of_finiteDimensional
    have s3 : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • l ^ k) • v) (NormedSpace.exp l • v) := by
      rw [NormedSpace.exp_eq_tsum ℂ]
      exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) l).hasSum.smul_const v
    rw [← Complex.exp_eq_exp_ℂ] at s3
    refine s2.unique (s3.congr_fun ?_)
    intro k
    rw [Function.comp_apply, map_smul, hφ, hk, smul_smul, smul_eq_mul]
  have h2 : φ (Polynomial.aeval M p) = p.eval l • v := by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, hφ, hk, smul_smul]
  rw [hp, h1] at h2
  obtain ⟨i, hi⟩ := Function.ne_iff.mp v0
  have h3 := congrFun h2 i
  simp only [Pi.smul_apply, smul_eq_mul] at h3
  rw [← e]; exact (mul_right_cancel₀ hi h3).symm

/-- Eigenvalues in the open left half plane: `exp (t M)` decays exponentially. -/
theorem exp_decay (M : Matrix n n ℂ) (h : ∀ z ∈ spectrum ℂ M, z.re < 0) :
    ∃ ε > 0, ∃ C ≥ 0, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • M)‖ ≤ C * Real.exp (-(ε * t)) := by
  have := complete (n := n)
  obtain ⟨r, r1, r0, C, hC⟩ := pow_decay (NormedSpace.exp M) fun z hz => by
    obtain ⟨l, hl, e⟩ := spectrum_exp M hz
    rw [e, Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr (h l hl)
  have C0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have hcont : Continuous fun t : ℝ => NormedSpace.exp (t • M) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const (𝕂 := ℝ) M t).continuousAt
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by simp))
  refine ⟨-Real.log r, by linarith [Real.log_neg r0 r1], C * K / r, by positivity, fun t ht => ?_⟩
  have h1 := Nat.floor_le ht
  have h2 := Nat.lt_floor_add_one t
  set k := ⌊t⌋₊
  have e1 : t • M = k • M + (t - k) • M := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← add_smul]; congr 1; ring
  have e2 : NormedSpace.exp (t • M) = NormedSpace.exp M ^ k * NormedSpace.exp ((t - k) • M) := by
    rw [e1, Matrix.exp_add_of_commute, Matrix.exp_nsmul]
    exact ((Commute.refl M).smul_left k).smul_right (t - k)
  have e3 : (r:ℝ) ^ k ≤ Real.exp (-(-Real.log r * t)) / r := by
    rw [le_div_iff₀ r0, ← pow_succ, ← Real.rpow_natCast, Real.rpow_def_of_pos r0]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    nlinarith [Real.log_neg r0 r1]
  calc ‖NormedSpace.exp (t • M)‖ ≤ ‖NormedSpace.exp M ^ k‖ * ‖NormedSpace.exp ((t - k) • M)‖ := by
        rw [e2]; exact norm_mul_le _ _
    _ ≤ (C * r ^ k) * K := mul_le_mul (hC k) (hK _ ⟨by linarith, by linarith⟩) (norm_nonneg _)
        (by positivity)
    _ ≤ (C * (Real.exp (-(-Real.log r * t)) / r)) * K := by gcongr
    _ = _ := by ring

/-- Solutions of `m' = M m` with all eigenvalues of `M` in the open left half plane decay
exponentially. -/
theorem ode_decay (M : Matrix n n ℝ) (h : ∀ z ∈ spectrum ℂ (M.map ((↑) : ℝ → ℂ)), z.re < 0) :
    ∃ ε > 0, ∃ C ≥ 0, ∀ m : ℝ → n → ℝ, (∀ t, HasDerivAt m (M *ᵥ m t) t) →
      ∀ t, 0 ≤ t → ‖m t‖ ≤ C * Real.exp (-(ε * t)) * ‖m 0‖ := by
  have := complete (n := n)
  obtain ⟨ε, hε, C, hC, H⟩ := exp_decay _ h
  refine ⟨ε, hε, C, hC, fun m hm t ht => ?_⟩
  set A := M.map ((↑) : ℝ → ℂ)
  let w : ℝ → n → ℂ := fun t i => (m t i : ℂ)
  have hw : ∀ t, HasDerivAt w (A *ᵥ w t) t := fun t => by
    refine hasDerivAt_pi.mpr fun i => ?_
    refine (((hasDerivAt_pi.mp (hm t)) i).ofReal_comp).congr_deriv ?_
    simp [A, w, Matrix.mulVec, dotProduct]
  have nw : ∀ t, ‖w t‖ = ‖m t‖ := fun t => by
    simp only [Pi.norm_def, w]
    congr 1
    refine Finset.sup_congr rfl fun i _ => ?_
    ext; simp
  -- `exp (-t A) w t` is constant
  let G : ℝ → n → ℂ := fun t => NormedSpace.exp (t • (-A)) *ᵥ w t
  have hE : ∀ t i j, HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (-A)) i j)
      ((NormedSpace.exp (t • (-A)) * (-A)) i j) t := fun t i j => by
    let ψ : Matrix n n ℂ →ₗ[ℝ] ℂ := Matrix.entryLinearMap ℝ ℂ i j
    exact (LinearMap.toContinuousLinearMap ψ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) t)
  have hG : ∀ t, HasDerivAt G 0 t := fun t => by
    refine hasDerivAt_pi.mpr fun i => ?_
    have h1 := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      (hE t i j).mul ((hasDerivAt_pi.mp (hw t)) j)
    refine h1.congr_deriv ?_
    rw [Finset.sum_add_distrib]
    change ((NormedSpace.exp (t • (-A)) * (-A)) *ᵥ w t) i +
      (NormedSpace.exp (t • (-A)) *ᵥ (A *ᵥ w t)) i = 0
    rw [Matrix.mulVec_mulVec, Matrix.mul_neg, Matrix.neg_mulVec]; simp
  have hc : G t = G 0 :=
    is_const_of_deriv_eq_zero (fun t => (hG t).differentiableAt) (fun t => (hG t).deriv) t 0
  have e0 : G 0 = w 0 := by simp [G, NormedSpace.exp_zero]
  have e1 : w t = NormedSpace.exp (t • A) *ᵥ w 0 := by
    rw [← e0, ← hc]
    simp only [G]
    rw [Matrix.mulVec_mulVec, ← Matrix.exp_add_of_commute _ _
      (((Commute.refl A).neg_right).smul_left t |>.smul_right t), smul_neg, add_neg_cancel,
      NormedSpace.exp_zero, Matrix.one_mulVec]
  rw [← nw, ← nw, e1]
  calc ‖NormedSpace.exp (t • A) *ᵥ w 0‖ ≤ ‖NormedSpace.exp (t • A)‖ * ‖w 0‖ :=
        Matrix.linfty_opNorm_mulVec _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (H t ht) (norm_nonneg _)

end RTS.StableFlow
