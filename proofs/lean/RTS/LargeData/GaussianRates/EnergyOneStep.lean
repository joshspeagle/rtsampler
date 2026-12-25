import RTS.LargeData.GaussianRates.EnergySquaredCut

/-!
# One step of the energy (paper: `prop:near-gauss`)

The energy of a state is `En = U (midpoint) + k |v|²`. `step_en` bounds it after a step for a fixed batch and refresh vector, and `work` bounds the mean of
its cut square `ph R` after a step: it decreases by a multiple of `min En R · |v|²`, where the factor contains the friction `σ²` and the smallest
eigenvalue `a` of the mean damping, and it increases by at most `Υ En + 1.5 n₁² Z + Υ² / 45`. `Z` bounds the mean square and `n₁` the size of the noise of the kick.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrWork

open RateEnergy RatePair ChainStep GsrPhi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **What is assumed of the potential.** The score `s` is the gradient of `-U`. -/
structure Pot (U : E → ℝ) (s : E → E) (H : E →L[ℝ] E) (m : E) (M h c : ℝ) : Prop where
  cU : Continuous U
  sm : Smooth U s M
  U0 : ∀ y, 0 ≤ U y
  U1 : ∀ y, U y ≤ ⟪H (y - m), y - m⟫
  M0 : 0 < M
  hM : M * h ^ 2 ≤ 1 - c

variable {U : E → ℝ} {s : E → E} {H : E →L[ℝ] E} {m : E} {M h c σ : ℝ}

theorem Pot.score_sq (P : Pot U s H m M h c) (y : E) : ‖s y‖ ^ 2 ≤ 2 * M * U y := by
  have a := P.sm y ((1 / M) • s y)
  have b := P.U0 (y + (1 / M) • s y)
  have M0 := P.M0
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, mul_pow, norm_eq_abs, sq_abs] at a
  have e : M / 2 * ((1 / M) ^ 2 * ‖s y‖ ^ 2) = 1 / 2 * (1 / M * ‖s y‖ ^ 2) := by field_simp
  rw [e] at a
  have k : 1 / M * ‖s y‖ ^ 2 ≤ 2 * U y := by linarith
  rw [one_div, inv_mul_le_iff₀ M0] at k
  linarith

/-- The weight of the velocity. -/
theorem kc_num (c2 : 1 / 2 ≤ c) (c1 : c ≤ 1) (hσ : σ ^ 2 = 1 - c ^ 2) :
    kc c = (1 + c) / 4 * (1 + σ ^ 2 / 4) ∧ 3 / 8 ≤ (1 + c) / 4 ∧ (1 + c) / 4 ≤ 1 / 2 ∧ (1 + c) / 4 ≤ kc c ∧ kc c ≤ 1 / 2 := by
  have q : 0 ≤ 1 - c ^ 2 := by nlinarith
  refine ⟨by rw [kc, hσ], by linarith, by linarith, ?_, ?_⟩
  · unfold kc; nlinarith
  · unfold kc; nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - c) (by nlinarith : (0 : ℝ) ≤ 4 - (1 + c) ^ 2)]

/-- The coefficient of the refresh vector. -/
noncomputable def Bv (s : E → E) (M h c σ : ℝ) (y v₁ : E) : E := (-(h / 2 * σ)) • s y + (σ * (M * h ^ 2 * (1 + c) / 4 + 2 * kc c * c)) • v₁

theorem Bv_le (P : Pot U s H m M h c) (c2 : 1 / 2 ≤ c) (c1 : c ≤ 1) (hσ : σ ^ 2 = 1 - c ^ 2) (y p : E) :
    ‖Bv s M h c σ y (p + h • s y)‖ ^ 2 ≤ 3.4 * σ ^ 2 * (U y + (1 + c) / 4 * ‖p‖ ^ 2) := by
  obtain ⟨β, hβ⟩ : ∃ β, β = M * h ^ 2 * (1 + c) / 4 + 2 * kc c * c := ⟨_, rfl⟩
  have M0 := P.M0
  have hM := P.hM
  have w0 : 0 ≤ M * h ^ 2 := by positivity
  have k0 := (kc_num c2 c1 hσ)
  have β0 : 0 ≤ β := by rw [hβ]; have : 0 ≤ kc c := by linarith [k0.2.1, k0.2.2.2.1]
                        positivity
  have β1 : β ≤ 1 := by
    have a : M * h ^ 2 * (1 + c) / 4 ≤ (1 - c) * (1 + c) / 4 := by gcongr
    have b : (1 - c) * (1 + c) / 4 + 2 * kc c * c ≤ 1 := by
      unfold kc
      have : 0 ≤ (1 - c) * (1 - c) := mul_self_nonneg _
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - c) (by linarith : 0 ≤ c - 1 / 2), mul_nonneg this (by linarith : 0 ≤ c - 1 / 2),
        mul_nonneg (mul_nonneg this (by linarith : 0 ≤ c - 1 / 2)) (by linarith : 0 ≤ c - 1 / 2)]
    rw [hβ]; linarith
  have e : Bv s M h c σ y (p + h • s y) = σ • (β • p + ((β - 1 / 2) * h) • s y) := by rw [Bv, ← hβ]; module
  rw [e, norm_smul, mul_pow, norm_eq_abs, sq_abs]
  have t : ‖β • p + ((β - 1 / 2) * h) • s y‖ ^ 2 ≤ 5 / 4 * ‖p‖ ^ 2 + 5 / 4 * U y := by
    have a := norm_add_le (β • p) (((β - 1 / 2) * h) • s y)
    rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs] at a
    have b1 : |β| * ‖p‖ ≤ ‖p‖ := mul_le_of_le_one_left (norm_nonneg _) (by rw [abs_of_nonneg β0]; exact β1)
    have b2 : (|(β - 1 / 2) * h| * ‖s y‖) ^ 2 ≤ 1 / 4 * U y := by
      rw [mul_pow, sq_abs]
      have c3 := P.score_sq y
      have c4 : (β - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
      calc _ ≤ ((β - 1 / 2) * h) ^ 2 * (2 * M * U y) := by gcongr
        _ = (β - 1 / 2) ^ 2 * (2 * (M * h ^ 2) * U y) := by ring
        _ ≤ 1 / 4 * (2 * (1 / 2) * U y) := by
            have u0 := P.U0 y
            gcongr; linarith
        _ = _ := by ring
    have b3 : ‖β • p + ((β - 1 / 2) * h) • s y‖ ≤ ‖p‖ + |(β - 1 / 2) * h| * ‖s y‖ := by linarith
    calc _ ≤ (‖p‖ + |(β - 1 / 2) * h| * ‖s y‖) ^ 2 := by gcongr
      _ ≤ 5 / 4 * ‖p‖ ^ 2 + 5 * (|(β - 1 / 2) * h| * ‖s y‖) ^ 2 := by nlinarith [sq_nonneg (‖p‖ - 4 * (|(β - 1 / 2) * h| * ‖s y‖))]
      _ ≤ _ := by linarith
  have u0 := P.U0 y
  have k1 : 5 / 4 * ‖p‖ ^ 2 ≤ 3.4 * ((1 + c) / 4 * ‖p‖ ^ 2) := by nlinarith [sq_nonneg ‖p‖, k0.2.1]
  calc _ ≤ σ ^ 2 * (5 / 4 * ‖p‖ ^ 2 + 5 / 4 * U y) := by gcongr
    _ ≤ σ ^ 2 * (3.4 * (U y + (1 + c) / 4 * ‖p‖ ^ 2)) := by gcongr; linarith
    _ = _ := by ring

variable {B : Type*} [Fintype B] {n : B → E → E} {K : B → E → E →L[ℝ] E}

/-- **The energy after a step** for one batch and one refresh vector. -/
theorem step_en (P : Pot U s H m M h c) (c0 : 0 ≤ c) (c1 : c ≤ 1) (hσ : σ ^ 2 = 1 - c ^ 2) (z : E × E) (b : B) (ζ : E) :
    0 ≤ En U (kc c) h (Fs s n K h c σ (z, (b, ζ))) ∧ En U (kc c) h (Fs s n K h c σ (z, (b, ζ))) ≤
      U (mid h z) + (1 + c) / 4 * ‖K b (mid h z) z.2 + h • n b (mid h z)‖ ^ 2 +
        ⟪ζ, Bv s M h c σ (mid h z) ((K b (mid h z) z.2 + h • n b (mid h z)) + h • s (mid h z))⟫ + σ ^ 2 * (kc c + M * h ^ 2 / 8) * ‖ζ‖ ^ 2 := by
  have k0 := (kc_bd c0 c1).1.le
  refine ⟨add_nonneg (P.U0 _) (by positivity), ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = mid h z := ⟨_, rfl⟩
  have ev : vk s n K h b y z.2 = (K b y z.2 + h • n b y) + h • s y := by unfold vk; module
  have q := quad (c := c) (σ := σ) (h := h) P.sm y (K b y z.2 + h • n b y) _ rfl ζ (kc c)
  have a := absorb (M := M) (h := h) (ϑ := 0) rfl (by have := P.M0; positivity) P.hM c0 c1 le_rfl (by norm_num) hσ (s y) ((K b y z.2 + h • n b y) + h • s y)
  rw [En, Fs_mid, Fs_vel, ← hy, ev, Bv]
  linarith

end RTS.GsrWork
