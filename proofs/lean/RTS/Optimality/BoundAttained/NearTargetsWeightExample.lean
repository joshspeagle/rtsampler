import RTS.Optimality.BoundAttained.NearTargetsEnergy
import RTS.Optimality.BoundAttained.NearTargetsWeight
import RTS.Accuracy.BiasSize.PoissonUniqueGaussian

/-!
# An example for the energy and the contraction of the weight (paper: `thm:optimal`)

`LamEn.energy` and `LamDrift.drift` assume bounds for the target, the friction matrix and the kicks of a step. This module shows in a simple case that all these
hypotheses hold together. The target is the standard normal law on the line, the friction is one, and the error in each step is a coin flip. The shift `p` of the
score is any smooth function that is bounded together with all its derivatives.
* `kickM`: the kicks satisfy `LamDefs.KickM`.
* `contracts`: the energy exists, and the weight contracts with the same constants for all `|t| ≤ 1`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.LamDriftEx

open LamDefs GrowWeight
open ChainStep (mid)
open CutSharp (BD)

variable {p : ℝ → ℝ} {t e B : ℝ}

/-- The law of a coin flip with the values `1` and `-1`. -/
noncomputable def coin : Measure ℝ := (2⁻¹ : ℝ≥0∞) • (dirac 1 + dirac (-1))

instance : IsProbabilityMeasure coin := ⟨by
  simp [coin, ← two_mul, one_add_one_eq_two, ENNReal.mul_inv_cancel, ENNReal.inv_mul_cancel]⟩

theorem coin_int (f : ℝ → ℝ) : ∫ w, f w ∂coin = (f 1 + f (-1)) / 2 := by
  rw [coin, integral_smul_measure, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)), integral_dirac,
    integral_dirac]
  simp; ring

/-- The score of the target `π_t` minus the friction, at the midpoint of a step. -/
noncomputable def force (p : ℝ → ℝ) (t e : ℝ) (z : ℝ × ℝ) : ℝ := -mid (e ^ 2) z - t * p (mid (e ^ 2) z) - z.2

/-- The kick of a step of the size `h = e ^ 2`, with a coin flip `w`. -/
noncomputable def kick (p : ℝ → ℝ) (t e : ℝ) (z : ℝ × ℝ) (w : ℝ) : ℝ := e ^ 2 * force p t e z + √2 * e * w

theorem inn (x a : ℝ) : ⟪x, a⟫ = x * a := by
  rw [real_inner_comm]; simp

theorem one_le_N (z : ℝ × ℝ) : 1 ≤ √(1 + ‖z‖ ^ 2) := one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖z‖])

theorem force_le (hB : ∀ x, ‖p x‖ ≤ B) (ht : |t| ≤ 1) (e0 : 0 < e) (e1 : e ≤ 1) (z : ℝ × ℝ) :
    |force p t e z| ≤ (3 + B) * √(1 + ‖z‖ ^ 2) := by
  have N1 := one_le_N z
  have zN : ‖z‖ ≤ √(1 + ‖z‖ ^ 2) := le_sqrt_of_sq_le (by linarith)
  obtain ⟨N, hN⟩ : ∃ N, N = √(1 + ‖z‖ ^ 2) := ⟨_, rfl⟩
  rw [← hN] at N1 zN ⊢
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have a : |z.1| ≤ N := (norm_fst_le z).trans zN
  have b : |z.2| ≤ N := (norm_snd_le z).trans zN
  have m : |mid (e ^ 2) z| ≤ 2 * N := by
    rw [mid, smul_eq_mul]
    calc |z.1 + e ^ 2 / 2 * z.2| ≤ |z.1| + |e ^ 2 / 2 * z.2| := abs_add_le _ _
      _ = |z.1| + e ^ 2 / 2 * |z.2| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ e ^ 2 / 2)]
      _ ≤ N + 1 * N := by gcongr; nlinarith
      _ = 2 * N := by ring
  have c : |t * p (mid (e ^ 2) z)| ≤ B * N := by
    rw [abs_mul]
    calc |t| * |p (mid (e ^ 2) z)| ≤ 1 * B := by gcongr; exact hB _
      _ ≤ B * N := by nlinarith
  rw [force]
  have m' := abs_le.mp m
  have c' := abs_le.mp c
  have b' := abs_le.mp b
  exact abs_le.mpr ⟨by linarith [m'.2, c'.2, b'.2], by linarith [m'.1, c'.1, b'.1]⟩

theorem kick_le (hB : ∀ x, ‖p x‖ ≤ B) (ht : |t| ≤ 1) (e0 : 0 < e) (e1 : e ≤ 1) (z : ℝ × ℝ) (w : ℝ) :
    ‖kick p t e z w‖ ≤ e ^ 2 * ((3 + B) * √(1 + ‖z‖ ^ 2)) + 2 * (e * |w|) := by
  have r : √2 ≤ 2 := sqrt_le_iff.mpr (by norm_num)
  rw [kick, norm_eq_abs]
  calc |e ^ 2 * force p t e z + √2 * e * w| ≤ |e ^ 2 * force p t e z| + |√2 * e * w| := abs_add_le _ _
    _ = e ^ 2 * |force p t e z| + √2 * (e * |w|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ e ^ 2), abs_of_nonneg (by positivity : 0 ≤ √2 * e), mul_assoc]
    _ ≤ _ := by gcongr; exact force_le hB ht e0 e1 z

/-- **The kicks satisfy the conditions** for the standard normal target, the friction one and every bounded smooth shift `p`. -/
theorem kickM (bp : BD p) : ∃ R, KickM coin (fun w => |w|) (kick p) (kick p) (fun x => -x) p (fun _ => ContinuousLinearMap.id ℝ ℝ) 1 R 1 := by
  obtain ⟨B, B0, hB⟩ := bp.bound
  obtain ⟨K, hK⟩ : ∃ K, K = 3 + B := ⟨_, rfl⟩
  have K3 : 3 ≤ K := by linarith
  obtain ⟨R, hR⟩ : ∃ R, R = K ^ 3 + 6 * K + K ^ 2 + 2 := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by linarith
  have k2 : 0 ≤ K ^ 2 := by positivity
  have k3 : 0 ≤ K ^ 3 := by positivity
  have R0 : 0 ≤ R := by rw [hR]; positivity
  have R1 : K ≤ R := by linarith
  have R2 : 2 ≤ R := by linarith
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have mk : ∀ t e, Measurable fun q : (ℝ × ℝ) × ℝ => kick p t e q.1 q.2 := fun t e => by
    have := bp.1.continuous.measurable
    unfold kick force mid; fun_prop
  have size : ∀ t : ℝ, |t| ≤ 1 → ∀ e, 0 < e → e ≤ 1 → ∀ z w, ‖kick p t e z w‖ ≤ R * (e * |w| + e ^ 2 * (1 + |w| ^ 2) * √(1 + ‖z‖ ^ 2)) :=
    fun t ht e e0 e1 z w => by
      have a := kick_le hB ht e0 e1 z w
      rw [← hK] at a
      have N1 := one_le_N z
      have b : K ≤ R * (1 + |w| ^ 2) := by nlinarith [mul_nonneg R0 (sq_nonneg |w|)]
      calc _ ≤ _ := a
        _ = (e ^ 2 * √(1 + ‖z‖ ^ 2)) * K + 2 * (e * |w|) := by ring
        _ ≤ (e ^ 2 * √(1 + ‖z‖ ^ 2)) * (R * (1 + |w| ^ 2)) + R * (e * |w|) := by gcongr
        _ = _ := by ring
  have cap : ∀ t : ℝ, |t| ≤ 1 → ∀ e, 0 < e → e ≤ 1 → ∀ z w, ‖kick p t e z w‖ ≤ R * (e * |w| + √(1 + ‖z‖ ^ 2)) := fun t ht e e0 e1 z w => by
    have a := kick_le hB ht e0 e1 z w
    rw [← hK] at a
    have e2 : e ^ 2 ≤ 1 := by nlinarith
    calc _ ≤ _ := a
      _ ≤ 1 * (R * √(1 + ‖z‖ ^ 2)) + R * (e * |w|) := by gcongr
      _ = _ := by ring
  have mean : ∀ t e z, ∫ w, kick p t e z w ∂coin = e ^ 2 * force p t e z := fun t e z => by
    rw [coin_int]; unfold kick; ring
  refine ⟨R, ⟨inferInstance, one_pos, le_rfl, R0, one_pos, mk, mk, by fun_prop, fun w => abs_nonneg w, ?_, size, size, cap, cap, ?_, ?_, ?_, ?_⟩⟩
  · rw [coin, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  · intro t ht e e0 e1 z
    have f := force_le hB ht e0 e1 z
    rw [← hK] at f
    rw [mean, norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ e ^ 2)]
    calc e ^ 2 * |force p t e z| ≤ e ^ 2 * (R * √(1 + ‖z‖ ^ 2)) := by gcongr; exact f.trans (by gcongr)
      _ = _ := by ring
  · intro t ht e e0 e1 z
    rw [mean, force]
    simp only [smul_eq_mul, ContinuousLinearMap.coe_id', id_eq, sub_self, norm_zero]
    positivity
  · intro t ht e e0 e1 z a b
    have f := force_le hB ht e0 e1 z
    rw [← hK] at f
    have N2 : √(1 + ‖z‖ ^ 2) ^ 2 = 1 + ‖z‖ ^ 2 := sq_sqrt (by positivity)
    have f2 : force p t e z ^ 2 ≤ R * (1 + ‖z‖ ^ 2) := by
      calc force p t e z ^ 2 = |force p t e z| ^ 2 := (sq_abs _).symm
        _ ≤ (K * √(1 + ‖z‖ ^ 2)) ^ 2 := by gcongr
        _ = K ^ 2 * (1 + ‖z‖ ^ 2) := by rw [mul_pow, N2]
        _ ≤ _ := by gcongr; linarith
    have q : ∫ w, ⟪kick p t e z w, a⟫ * ⟪kick p t e z w, b⟫ ∂coin - 2 * e ^ 2 * ⟪a, ContinuousLinearMap.id ℝ ℝ b⟫ =
        e ^ 4 * force p t e z ^ 2 * (a * b) := by
      rw [coin_int]
      simp only [inn, ContinuousLinearMap.coe_id', id_eq]
      unfold kick
      linear_combination (e ^ 2 * a * b) * h2
    rw [q, abs_mul, abs_mul a b, abs_of_nonneg (by positivity)]
    calc e ^ 4 * force p t e z ^ 2 * (|a| * |b|) ≤ e ^ 4 * (R * (1 + ‖z‖ ^ 2)) * (|a| * |b|) := by gcongr
      _ = _ := by rw [norm_eq_abs, norm_eq_abs]; ring
  · intro t ht e e0 e1 z a b c
    have f := force_le hB ht e0 e1 z
    rw [← hK] at f
    have N1 := one_le_N z
    obtain ⟨N, hN⟩ : ∃ N, N = √(1 + ‖z‖ ^ 2) := ⟨_, rfl⟩
    rw [← hN] at f N1 ⊢
    obtain ⟨F, hF⟩ : ∃ F, F = force p t e z := ⟨_, rfl⟩
    rw [← hF] at f
    have q : ∫ w, ⟪kick p t e z w, a⟫ * ⟪kick p t e z w, b⟫ * ⟪kick p t e z w, c⟫ ∂coin = (e ^ 6 * F ^ 3 + 6 * e ^ 4 * F) * (a * b * c) := by
      rw [coin_int]
      simp only [inn]
      unfold kick
      rw [← hF]
      linear_combination (3 * e ^ 4 * F * a * b * c) * h2
    have e2 : e ^ 6 ≤ e ^ 4 := pow_le_pow_of_le_one e0.le e1 (by norm_num)
    have N3 : N ≤ N ^ 3 := le_self_pow₀ N1 (by norm_num)
    have g : |e ^ 6 * F ^ 3 + 6 * e ^ 4 * F| ≤ R * e ^ 4 * N ^ 3 := by
      calc |e ^ 6 * F ^ 3 + 6 * e ^ 4 * F| ≤ |e ^ 6 * F ^ 3| + |6 * e ^ 4 * F| := abs_add_le _ _
        _ = e ^ 6 * |F| ^ 3 + 6 * e ^ 4 * |F| := by
          rw [abs_mul, abs_mul, abs_pow F, abs_of_nonneg (by positivity : 0 ≤ e ^ 6), abs_of_nonneg (by positivity : 0 ≤ 6 * e ^ 4)]
        _ ≤ e ^ 4 * (K * N) ^ 3 + 6 * e ^ 4 * (K * N ^ 3) := by
          gcongr
          exact f.trans (by gcongr)
        _ = (K ^ 3 + 6 * K) * (e ^ 4 * N ^ 3) := by ring
        _ ≤ R * (e ^ 4 * N ^ 3) := by gcongr; linarith
        _ = _ := by ring
    rw [q, abs_mul, abs_mul, abs_mul a b]
    calc _ ≤ R * e ^ 4 * N ^ 3 * (|a| * |b| * |c|) := by gcongr
      _ = _ := by rw [norm_eq_abs, norm_eq_abs, norm_eq_abs]

/-- **The hypotheses of the two theorems hold together.** For the standard normal target on the line, the friction one and every bounded smooth shift `p` there is an
energy `V`, and the weight contracts in the mean along each step, with the same constants for all `|t| ≤ 1`. -/
theorem contracts (bp : BD p) : ∃ V : ℝ × ℝ → ℝ, (∃ c₀ C₀, En V (fun x => -x) p (fun _ => ContinuousLinearMap.id ℝ ℝ) c₀ C₀) ∧
    ∃ θ₀, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ → ∃ e₁, 0 < e₁ ∧ e₁ ≤ 1 ∧ ∃ c₁, 0 < c₁ ∧ ∃ D, 0 ≤ D ∧ ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₁ → ∀ z,
      ∫⁻ y, ENNReal.ofReal (wt θ (e ^ 2) (V y)) ∂kern coin e (kick p t e) (kick p t e) z ≤
        ENNReal.ofReal ((1 - c₁ * e ^ 2) * wt θ (e ^ 2) (V z) + D * e ^ 2) := by
  have T : InfoValue.Target (fun x : ℝ => 1 / 2 * ‖x‖ ^ 2) (fun x => -((1 : ℝ) • x)) := InfoValue.of_size (HypoEq.gauss_target one_pos)
  simp only [one_smul] at T
  obtain ⟨V, c₀, C₀, H⟩ := LamEn.energy (g₀ := 1) (Gm := 1) (G := fun _ => ContinuousLinearMap.id ℝ ℝ) T bp one_pos
    (fun x b => by simp) (fun x => ContinuousLinearMap.norm_id_le)
  obtain ⟨R, K⟩ := kickM bp
  exact ⟨V, ⟨c₀, C₀, H⟩, LamDrift.drift (L := 1) K H fun x y => by rw [one_mul, neg_sub_neg, norm_sub_rev]⟩

end RTS.LamDriftEx
