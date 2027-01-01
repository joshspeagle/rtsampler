import RTS.Dynamics.PolarGaussian.PowerIterationRandomStart
import RTS.Dynamics.PolarGaussian.GaussianPolarStart
import RTS.Directional.StepRule.CurvatureAnySign

/-!
# The curvature from power iteration in the warm-up (paper: `thm:warm-up`, `lem:power`)

`est H K z = ‖Hᴷ⁺¹ z‖ / ‖Hᴷ z‖` is the estimate of the curvature after `K` steps of power iteration from `z`. For `z` with
the law `N(0, I)` and a step `h ≤ 0.4 / √(est H K z)`, `h² H ≤ g` fails with probability at most `√(D (0.16 / g)^(2 K + 2))`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace RTS.WarmPower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The estimate of the curvature after `K` steps of power iteration from `z`. -/
noncomputable def est (H : E →L[ℝ] E) (K : ℕ) (z : E) : ℝ := ‖H^[K + 1] z‖ / ‖H^[K] z‖

theorem iter_smul (H : E →L[ℝ] E) (K : ℕ) (c : ℝ) (z : E) : H^[K] (c • z) = c • H^[K] z := by
  induction K with
  | zero => rfl
  | succ K ih => rw [Function.iterate_succ_apply', ih, map_smul, ← Function.iterate_succ_apply' H]

/-- The length of the start does not matter. -/
theorem est_smul (H : E →L[ℝ] E) (K : ℕ) {c : ℝ} (c0 : c ≠ 0) (z : E) : est H K (c • z) = est H K z := by
  unfold est
  rw [iter_smul, iter_smul, norm_smul, norm_smul]
  exact mul_div_mul_left _ _ (norm_ne_zero_iff.mpr c0)

variable [FiniteDimensional ℝ E] {H : E →L[ℝ] E}

/-- The largest eigenvalue with a unit eigenvector. -/
theorem exists_top [Nontrivial E] (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) :
    ∃ (Λ : ℝ) (e : E), ‖e‖ = 1 ∧ H e = Λ • e ∧ ∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2 := by
  have hs : (H : E →ₗ[ℝ] E).IsSymmetric := sH
  have n0 : 0 < Module.finrank ℝ E := Module.finrank_pos
  let b := hs.eigenvectorBasis rfl
  let l := hs.eigenvalues rfl
  haveI : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0, n0⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max l
  refine ⟨l i, b i, b.orthonormal.1 i, hs.apply_eigenvectorBasis rfl i, fun x => ?_⟩
  have co : ∀ j, ⟪b j, H x⟫ = l j * ⟪b j, x⟫ := fun j => by
    rw [← sH]
    have : H (b j) = l j • b j := hs.apply_eigenvectorBasis rfl j
    rw [this, real_inner_smul_left]
  have e1 : ⟪H x, x⟫ = ∑ j, l j * ⟪b j, x⟫ ^ 2 := by
    rw [← b.sum_inner_mul_inner (H x) x]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm, co]; ring
  have e2 : ‖x‖ ^ 2 = ∑ j, ⟪b j, x⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x x]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm]; ring
  rw [e1, e2, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hi j) (sq_nonneg _)

theorem iter_ne (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (K : ℕ) {z : E} (z0 : z ≠ 0) : H^[K] z ≠ 0 := by
  induction K with
  | zero => exact z0
  | succ K ih =>
    rw [Function.iterate_succ_apply']
    intro k
    have := posH _ ih
    rw [k, inner_zero_left] at this
    exact lt_irrefl _ this

/-- **Power iteration from any start.** -/
theorem est_spec (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) {Λ : ℝ} {e : E} (he : ‖e‖ = 1)
    (hHe : H e = Λ • e)
    (hΛ : ∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) (K : ℕ) {z : E} (z0 : z ≠ 0) :
    0 < est H K z ∧ est H K z ≤ Λ ∧ ⟪z, e⟫ ^ 2 * Λ ^ (2 * K + 2) ≤ ‖z‖ ^ 2 * est H K z ^ (2 * K + 2) := by
  have nz : 0 < ‖z‖ := norm_pos_iff.mpr z0
  have p0 : 0 < est H K z := by
    unfold est
    exact div_pos (norm_pos_iff.mpr (iter_ne posH _ z0)) (norm_pos_iff.mpr (iter_ne posH _ z0))
  have pw : ∀ (n : ℕ) (x : E), ((H : E →ₗ[ℝ] E) ^ n) x = H^[n] x := fun n x => Module.End.pow_apply _ _ _
  have u1 : ‖(‖z‖⁻¹ • z)‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nz.ne']
  have u0 : ‖z‖⁻¹ • z ≠ 0 := by rw [← norm_ne_zero_iff, u1]; exact one_ne_zero
  have e0 : e ≠ 0 := by rw [← norm_ne_zero_iff, he]; exact one_ne_zero
  have Λ0 : 0 < Λ := by
    have a := posH e e0
    rwa [hHe, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one] at a
  obtain ⟨-, a, c⟩ := RevANorm.norm_ratio (H : E →ₗ[ℝ] E) sH (Λ := Λ) (fun μ x x0 hx => by
      have hx' : H x = μ • x := hx
      have a := posH x x0
      have b := hΛ x
      have n0 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr x0) 2
      rw [hx', real_inner_smul_left, real_inner_self_eq_norm_sq] at a b
      rw [abs_of_pos ((pos_iff_pos_of_mul_pos a).mpr n0)]
      exact le_of_mul_le_mul_right b n0)
    he hHe (abs_of_pos Λ0) u1 K (by rw [pw]; exact iter_ne posH K u0) (ρ := est H K (‖z‖⁻¹ • z)) (by rw [pw, pw]; rfl)
  rw [est_smul H K (inv_ne_zero nz.ne')] at a c
  refine ⟨p0, a, ?_⟩
  rw [real_inner_smul_left] at c
  have := mul_le_mul_of_nonneg_left c (sq_nonneg ‖z‖)
  calc _ = ‖z‖ ^ 2 * ((‖z‖⁻¹ * ⟪z, e⟫) ^ 2 * Λ ^ (2 * K + 2)) := by field_simp
    _ ≤ _ := this

/-- A step below the cap `0.4 / √ρ` satisfies `h² Λ ≤ g`, unless the start is nearly orthogonal to the top eigenvector. -/
theorem curvature (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) {Λ : ℝ} {e : E} (he : ‖e‖ = 1)
    (hHe : H e = Λ • e) (hΛ : ∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) (K : ℕ) {z : E} (z0 : z ≠ 0) {g h : ℝ} (g0 : 0 < g) (h0 : 0 < h)
    (hh : h ≤ 0.4 / √(est H K z))
    (hz : (0.16 / g) ^ (2 * K + 2) * ‖z‖ ^ 2 ≤ ⟪z, e⟫ ^ 2) : h ^ 2 * Λ ≤ g := by
  obtain ⟨p, q, c⟩ := est_spec sH posH he hHe hΛ K z0
  have nz : 0 < ‖z‖ := norm_pos_iff.mpr z0
  have Λ0 : 0 < Λ := p.trans_le q
  have h1 : h ^ 2 * est H K z ≤ 0.16 := by
    have := pow_le_pow_left₀ h0.le hh 2
    rw [div_pow, sq_sqrt p.le, le_div_iff₀ p] at this
    norm_num at this ⊢; exact this
  by_contra k
  rw [not_le] at k
  have a : g ^ (2 * K + 2) < (h ^ 2 * Λ) ^ (2 * K + 2) := pow_lt_pow_left₀ k g0.le (by omega)
  have b : (h ^ 2 * est H K z) ^ (2 * K + 2) ≤ 0.16 ^ (2 * K + 2) := pow_le_pow_left₀ (by positivity) h1 _
  have d : (0.16 / g) ^ (2 * K + 2) * ‖z‖ ^ 2 * (h ^ 2 * Λ) ^ (2 * K + 2) ≤ ‖z‖ ^ 2 * (h ^ 2 * est H K z) ^ (2 * K + 2) := by
    refine (mul_le_mul_of_nonneg_right hz (by positivity)).trans ?_
    rw [mul_pow, mul_pow]
    calc _ = (h ^ 2) ^ (2 * K + 2) * (⟪z, e⟫ ^ 2 * Λ ^ (2 * K + 2)) := by ring
      _ ≤ (h ^ 2) ^ (2 * K + 2) * (‖z‖ ^ 2 * est H K z ^ (2 * K + 2)) := by gcongr
      _ = _ := by ring
  have f : (0.16 / g) ^ (2 * K + 2) * ‖z‖ ^ 2 * g ^ (2 * K + 2) < ‖z‖ ^ 2 * 0.16 ^ (2 * K + 2) :=
    calc _ < (0.16 / g) ^ (2 * K + 2) * ‖z‖ ^ 2 * (h ^ 2 * Λ) ^ (2 * K + 2) := by gcongr
      _ ≤ _ := d
      _ ≤ _ := by gcongr
  rw [div_pow] at f
  refine absurd f (not_lt.mpr (le_of_eq ?_))
  field_simp

variable [MeasurableSpace E] [BorelSpace E]

/-- **The probability of a bad start.** -/
theorem bad_start {n : ℕ} (hn : Module.finrank ℝ E = n + 1) {e : E} (he : ‖e‖ = 1) {s : ℝ} (s0 : 0 ≤ s) (s3 : s ≤ 1 / 3) :
    stdGaussian E {z | z = 0 ∨ ⟪z, e⟫ ^ 2 < s * ‖z‖ ^ 2} ≤ ENNReal.ofReal √(s * (n + 1)) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have z : stdGaussian E {(0 : E)} = 0 := GaussianStart.absCont (measure_singleton (0 : E))
  have : {z : E | z = 0 ∨ ⟪z, e⟫ ^ 2 < s * ‖z‖ ^ 2} = {0} ∪ {z | ⟪z, e⟫ ^ 2 < s * ‖z‖ ^ 2} := by ext; simp
  rw [this]
  refine (measure_union_le _ _).trans ?_
  rw [z, zero_add]
  exact PowerStart.random_start hn he s0 s3

end RTS.WarmPower
