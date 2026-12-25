import RTS.Langevin.GeneralTargets.CoupledOneStep
import RTS.Dynamics.Step.NoisyStep
/-!
# One partial refresh (paper: `thm:langevin-general`)

The partial refresh replaces the unit vector `u` by the direction of `u + w` with `w = ν ξ`. `pr_four` expands it to third order with the remainder
`800 |w|⁴`, which holds for all `w`. The quadratic part has the mean `-(D-1)/2 ν² u`, and this is the friction of the refresh. `pr_mean` compares the
refreshed velocity with `q + α ξ` for an arbitrary vector `q`, in the mean over the normal vector `ξ`.

The modules `GelPr…` add a partial refresh after every step to the comparison in `GelLang`. `GelPrKick` is the expansion of the refresh, `GelPrVel` the
kick with a part of the friction, `GelPrMean` the mean over the normal vector of the refresh, `GelPrOne` and `GelPrStep` are one step of both chains,
`GelPrRun` has many steps of a general pair of chains, `GelPrRay` compares the ray tracer with refreshes and the reference chain, `GelPrLang` has the
theorem of the paper, `GelPrProd` single coordinates, and `GelPrEx` the statements in equilibrium. The header of `GelScore` lists the other modules.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.GelPrKick
open Sampler AnisoKick GelKick GelNoise GelVel GelOne NoisyStep
open ConstFrictionMoments (HI)

/-- `(1 + x)^{-1/2}` to third order. -/
theorem root_four {x y : ℝ} (hx : |x| ≤ 9 / 16) (y0 : 0 < y) (hy : y ^ 2 * (1 + x) = 1) :
    |y - (1 - x / 2 + 3 / 8 * x ^ 2 - 5 / 16 * x ^ 3)| ≤ 2 * x ^ 4 := by
  obtain ⟨x1, x2⟩ := abs_le.mp hx
  obtain ⟨p, hp⟩ : ∃ p, p = 1 - x / 2 + 3 / 8 * x ^ 2 - 5 / 16 * x ^ 3 := ⟨_, rfl⟩
  rw [← hp]
  have x3 : |x| ^ 3 ≤ (9 / 16) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hx 3
  rw [← abs_pow] at x3
  obtain ⟨x4, x5⟩ := abs_le.mp x3
  have p0 : 0 ≤ p := by rw [hp]; nlinarith [sq_nonneg x]
  have b : 1 / 2 ≤ y * (1 + x) := by
    have : (1 / 2 : ℝ) ^ 2 ≤ (y * (1 + x)) ^ 2 := by
      have : (y * (1 + x)) ^ 2 = 1 + x := by calc _ = y ^ 2 * (1 + x) * (1 + x) := by ring
          _ = _ := by rw [hy, one_mul]
      rw [this]; linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) (mul_nonneg y0.le (by linarith)) two_ne_zero).mp this
  have k : (p - y) * ((p + y) * (1 + x)) = x ^ 4 * (-(35 / 64) + 14 / 64 * x - 35 / 256 * x ^ 2 + 25 / 256 * x ^ 3) := by
    have : (p - y) * ((p + y) * (1 + x)) = p ^ 2 * (1 + x) - y ^ 2 * (1 + x) := by ring
    rw [this, hy, hp]; ring
  have k2 : |(p - y) * ((p + y) * (1 + x))| ≤ x ^ 4 := by
    rw [k, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 4)]
    refine mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨?_, ?_⟩) <;> nlinarith [sq_nonneg x]
  have b2 : 1 / 2 ≤ (p + y) * (1 + x) := by nlinarith [mul_nonneg p0 (by linarith : 0 ≤ 1 + x)]
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ (p + y) * (1 + x))] at k2
  rw [abs_sub_comm]
  nlinarith [mul_le_mul_of_nonneg_left b2 (abs_nonneg (p - y))]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- The quadratic part of the refresh. -/
noncomputable def qpr (u w : E) : E := (3 / 2 * ⟪u, w⟫ ^ 2 - ‖w‖ ^ 2 / 2) • u - ⟪u, w⟫ • w

/-- The cubic part of the refresh. -/
noncomputable def cpr (u w : E) : E := (3 / 2 * ⟪u, w⟫ * ‖w‖ ^ 2 - 5 / 2 * ⟪u, w⟫ ^ 3) • u + (3 / 2 * ⟪u, w⟫ ^ 2 - ‖w‖ ^ 2 / 2) • w

theorem two_smul_le {u : E} (hu : ‖u‖ = 1) (a b : ℝ) (w : E) : ‖a • u + b • w‖ ≤ |a| + |b| * ‖w‖ := by
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]

/-- The inner product with a unit vector as a multiple of the length. -/
theorem slope {u : E} (hu : ‖u‖ = 1) (w : E) : ∃ t : ℝ, |t| ≤ 1 ∧ ⟪u, w⟫ = t * ‖w‖ := by
  have h := inner_le hu w
  rcases (norm_nonneg w).eq_or_lt with e | e
  · exact ⟨0, by simp, by rw [← e] at h ⊢; rw [abs_nonpos_iff.mp h]; ring⟩
  · exact ⟨⟪u, w⟫ / ‖w‖, by rw [abs_div, abs_norm, div_le_one e]; exact h, by field_simp⟩

theorem cpr_le {u : E} (hu : ‖u‖ = 1) (w : E) : ‖cpr u w‖ ≤ 6 * ‖w‖ ^ 3 := by
  obtain ⟨t, ht, e⟩ := slope hu w
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖w‖ := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := by rw [hδ]; exact norm_nonneg w
  have t2 : t ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg t) ht
  refine (two_smul_le hu _ _ _).trans ?_
  rw [e, ← hδ]
  have a1 : |3 / 2 * (t * δ) * δ ^ 2 - 5 / 2 * (t * δ) ^ 3| ≤ 4 * δ ^ 3 := by
    have : 3 / 2 * (t * δ) * δ ^ 2 - 5 / 2 * (t * δ) ^ 3 = δ ^ 3 * (t * (3 / 2 - 5 / 2 * t ^ 2)) := by ring
    rw [this, abs_mul, abs_of_nonneg (by positivity), abs_mul]
    have : |3 / 2 - 5 / 2 * t ^ 2| ≤ 4 := abs_le.mpr ⟨by nlinarith, by nlinarith [sq_nonneg t]⟩
    have := mul_le_mul ht this (abs_nonneg _) zero_le_one
    nlinarith [pow_nonneg δ0 3]
  have a2 : |3 / 2 * (t * δ) ^ 2 - δ ^ 2 / 2| ≤ 2 * δ ^ 2 := by
    have : 3 / 2 * (t * δ) ^ 2 - δ ^ 2 / 2 = δ ^ 2 * (3 / 2 * t ^ 2 - 1 / 2) := by ring
    rw [this, abs_mul, abs_of_nonneg (by positivity)]
    have : |3 / 2 * t ^ 2 - 1 / 2| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg t], by nlinarith⟩
    nlinarith [pow_nonneg δ0 2]
  nlinarith [mul_le_mul_of_nonneg_right a2 δ0]

/-- **The partial refresh to third order**, with a remainder that holds for all vectors. -/
theorem pr_four (u : Dir E) (w : E) : ‖(nrm u ((u : E) + w) : E) - ((u : E) + proj (u : E) w + qpr (u : E) w + cpr (u : E) w)‖ ≤ 800 * ‖w‖ ^ 4 := by
  have hu := norm_dir u
  obtain ⟨t, ht, e⟩ := slope hu w
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖w‖ := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := by rw [hδ]; exact norm_nonneg w
  obtain ⟨t1, t1'⟩ := abs_le.mp ht
  have t2 : t ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg t) ht
  rw [← hδ] at e ⊢
  by_cases c : δ ≤ 1 / 4
  · have v0 : (u : E) + w ≠ 0 := fun h => by
      have := norm_sub_norm_le (u : E) (-w)
      rw [sub_neg_eq_add, h, norm_neg, hu, norm_zero, ← hδ] at this; linarith
    have n2 : ‖(u : E) + w‖ ^ 2 = 1 + (2 * (t * δ) + δ ^ 2) := by rw [norm_add_sq_real, hu, e, ← hδ]; ring
    obtain ⟨x, hx⟩ : ∃ x, x = 2 * (t * δ) + δ ^ 2 := ⟨_, rfl⟩
    have td : |t * δ| ≤ δ := by rw [abs_mul, abs_of_nonneg δ0]; exact mul_le_of_le_one_left δ0 ht
    obtain ⟨td1, td2⟩ := abs_le.mp td
    have xa : |x| ≤ 9 / 4 * δ := by rw [hx]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have np : 0 < ‖(u : E) + w‖ := norm_pos_iff.mpr v0
    have R := root_four (x := x) (y := ‖(u : E) + w‖⁻¹) (by linarith) (inv_pos.mpr np) (by rw [hx, ← n2, inv_pow]; field_simp)
    obtain ⟨P, hP⟩ : ∃ P, P = 1 - x / 2 + 3 / 8 * x ^ 2 - 5 / 16 * x ^ 3 := ⟨_, rfl⟩
    rw [← hP] at R
    have x4 : x ^ 4 ≤ 26 * δ ^ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg _) xa 4
      rw [pow_abs, abs_of_nonneg (by positivity : 0 ≤ x ^ 4)] at this
      nlinarith [pow_nonneg δ0 4]
    have E1 : (nrm u ((u : E) + w) : E) - ((u : E) + proj (u : E) w + qpr (u : E) w + cpr (u : E) w) = (‖(u : E) + w‖⁻¹ - P) • ((u : E) + w) +
        ((δ ^ 4 * (3 / 8 - 15 / 4 * t ^ 2 - 15 / 8 * (t * δ) - 5 / 16 * δ ^ 2)) • (u : E) +
          (δ ^ 3 * (3 / 2 * t - 5 / 2 * t * t ^ 2 + δ * (3 / 8 - 15 / 4 * t ^ 2 - 15 / 8 * (t * δ) - 5 / 16 * δ ^ 2))) • w) := by
      rw [nrm_coe v0, proj, qpr, cpr, e, ← hδ, hP, hx]; module
    have a1 : |3 / 8 - 15 / 4 * t ^ 2 - 15 / 8 * (t * δ) - 5 / 16 * δ ^ 2| ≤ 5 := abs_le.mpr ⟨by nlinarith, by nlinarith [sq_nonneg t, sq_nonneg δ]⟩
    have a2 : |3 / 2 * t - 5 / 2 * t * t ^ 2 + δ * (3 / 8 - 15 / 4 * t ^ 2 - 15 / 8 * (t * δ) - 5 / 16 * δ ^ 2)| ≤ 6 := by
      refine (abs_add_le _ _).trans ?_
      have b1 : |3 / 2 * t - 5 / 2 * t * t ^ 2| ≤ 4 := by
        have : 3 / 2 * t - 5 / 2 * t * t ^ 2 = t * (3 / 2 - 5 / 2 * t ^ 2) := by ring
        rw [this, abs_mul]
        have : |3 / 2 - 5 / 2 * t ^ 2| ≤ 4 := abs_le.mpr ⟨by nlinarith, by nlinarith [sq_nonneg t]⟩
        have := mul_le_mul ht this (abs_nonneg _) zero_le_one
        linarith
      have b2 : |δ * (3 / 8 - 15 / 4 * t ^ 2 - 15 / 8 * (t * δ) - 5 / 16 * δ ^ 2)| ≤ 1 / 4 * 5 := by
        rw [abs_mul, abs_of_nonneg δ0]; exact mul_le_mul c a1 (abs_nonneg _) (by norm_num)
      linarith
    rw [E1]
    refine (norm_add_le _ _).trans ((add_le_add_right (two_smul_le hu _ _ _) _).trans ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ ^ 4), abs_of_nonneg (by positivity : 0 ≤ δ ^ 3), ← hδ]
    have n1 : ‖(u : E) + w‖ ≤ 5 / 4 := (norm_add_le _ _).trans (by rw [hu, ← hδ]; linarith)
    have m1 : |‖(u : E) + w‖⁻¹ - P| * ‖(u : E) + w‖ ≤ 2 * (26 * δ ^ 4) * (5 / 4) :=
      mul_le_mul (R.trans (by linarith)) n1 (norm_nonneg _) (by positivity)
    have m2 : δ ^ 4 * |3 / 8 - 15 / 4 * t ^ 2 - 15 / 8 * (t * δ) - 5 / 16 * δ ^ 2| ≤ δ ^ 4 * 5 := mul_le_mul_of_nonneg_left a1 (by positivity)
    have m3 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ δ ^ 4)
    nlinarith [pow_nonneg δ0 4]
  · have c : 1 < 4 * δ := by linarith [not_le.mp c]
    have p2 := one_le_pow₀ (n := 2) c.le
    have p3 := one_le_pow₀ (n := 3) c.le
    have p4 := one_le_pow₀ (n := 4) c.le
    have n1 : ‖proj (u : E) w‖ ≤ 2 * δ := by
      rw [proj]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, ← hδ]
      have := inner_le hu w; rw [← hδ] at this; linarith
    have n2 : ‖qpr (u : E) w‖ ≤ 3 * δ ^ 2 := by
      have : qpr (u : E) w = (3 / 2 * ⟪(u : E), w⟫ ^ 2 - ‖w‖ ^ 2 / 2) • (u : E) + (-⟪(u : E), w⟫) • w := by rw [qpr]; module
      rw [this]
      refine (two_smul_le hu _ _ _).trans ?_
      rw [abs_neg, e, ← hδ]
      have : 3 / 2 * (t * δ) ^ 2 - δ ^ 2 / 2 = δ ^ 2 * (3 / 2 * t ^ 2 - 1 / 2) := by ring
      rw [this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ ^ 2), abs_mul, abs_of_nonneg δ0]
      have : |3 / 2 * t ^ 2 - 1 / 2| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg t], by nlinarith⟩
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ δ ^ 2)
      have := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ δ ^ 2)
      nlinarith
    have n3 := cpr_le hu w
    rw [← hδ] at n3
    refine (norm_sub_le _ _).trans ((add_le_add (norm_dir _).le (norm_add₄_le.trans (add_le_add (add_le_add (add_le_add hu.le n1) n2) n3))).trans ?_)
    have d2 : δ ^ 2 ≤ 16 * δ ^ 4 := by nlinarith [sq_nonneg δ]
    have d3 : δ ^ 3 ≤ 4 * δ ^ 4 := by nlinarith [pow_nonneg δ0 3]
    have d1 : δ ≤ 64 * δ ^ 4 := by nlinarith
    have d0 : 1 ≤ 256 * δ ^ 4 := p4.trans (le_of_eq (by ring))
    linarith

end RTS.GelPrKick
