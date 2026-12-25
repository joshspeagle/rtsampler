import RTS.Concentration.Coordinates.AnisotropicConcentration
import RTS.Concentration.Coordinates.LimitChainStable

/-!
# One coordinate of the noisy chain (paper: `ass:C`, `thm:limit`(i))

A coordinate `(√D x·e, √D u·e)` of the chain moves by the linear step of `e:limitchain` with random coefficients. The
coefficients are continuous functions of a few scalars. `near`: when these scalars are close to their limits, the step is close
to the step of the limit chain. `bad_le`: the scalars are close to their limits except on an event of probability `O(D^{-p/2})`,
under every law of the state for which `(|x|²/D, x·u/√D)` is close to its limit.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

set_option linter.unusedSectionVars false

namespace RTS.CoordStep

open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift CoordNoise CoordPath CoordDrift CoordConcentration
  LimitLinear
  CoordStable

section algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {h σ T R d κ ν : ℝ}

/-- `Z`, `λ` and `β` as functions of `(k, |g|², u·g)`. -/
noncomputable def Zc (q : ℝ × ℝ × ℝ) : ℝ := cosh √(q.1 ^ 2 * q.2.1) + q.1 * q.2.2 * a1 (q.1 ^ 2 * q.2.1)
noncomputable def Lc (q : ℝ × ℝ × ℝ) : ℝ := 1 / Zc q
noncomputable def Bc (q : ℝ × ℝ × ℝ) : ℝ := q.1 * (a1 (q.1 ^ 2 * q.2.1) + q.1 * q.2.2 * a2 (q.1 ^ 2 * q.2.1)) / Zc q

/-- The kick by `k g` is a combination of `u` and `g`. -/
theorem KK_lin {k : ℝ} (hk : 0 < k) (g : E) (u : Dir E) :
    (KK (k • g) u : E) = Lc (k, ‖g‖ ^ 2, ⟪(u : E), g⟫) • (u : E) + Bc (k, ‖g‖ ^ 2, ⟪(u : E), g⟫) • g := by
  rcases eq_or_ne g 0 with rfl | hg
  · rw [smul_zero, KK_zero]; simp [Lc, Zc]
  · have n0 : 0 < ‖g‖ := norm_pos_iff.mpr hg
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = k * ‖g‖ := ⟨_, rfl⟩
    have δ0 : 0 < δ := by rw [hδ]; positivity
    have e : √(δ ^ 2) = δ := sqrt_sq δ0.le
    have nw : ‖k • g‖ = δ := by rw [norm_smul, Real.norm_of_nonneg hk.le, hδ]
    have e2 : k ^ 2 * ‖g‖ ^ 2 = δ ^ 2 := by rw [hδ]; ring
    have hz : Z δ (δ⁻¹ • (k • g)) (u : E) = Zc (k, ‖g‖ ^ 2, ⟪(u : E), g⟫) := by
      simp only [Zc, Z, a1, e2, e, inner_smul_right]; ring
    have z0 : Zc (k, ‖g‖ ^ 2, ⟪(u : E), g⟫) ≠ 0 := by
      rw [← hz, ← nw]; exact (ZK_pos (k • g) u).ne'
    change kick ‖k • g‖ (‖k • g‖⁻¹ • (k • g)) (u : E) = _
    rw [nw, kick, hz, smul_add, smul_smul, smul_smul, smul_smul]
    congr 2
    · rw [Lc, one_div]
    · simp only [Bc, a1, a2, e2, e, inner_smul_right]
      field_simp

/-- The field at the midpoint with its noise. -/
noncomputable def fld (h σ d : ℝ) (s : E × Dir E) (ζ : E) : E := -mid h s.1 s.2 + (σ / d) • ζ

noncomputable def qs (h σ d κ : ℝ) (s : E × Dir E) (ζ : E) : ℝ × ℝ × ℝ :=
  (κ * h, ‖fld h σ d s ζ‖ ^ 2, ⟪(s.2 : E), fld h σ d s ζ⟫)

theorem dirK_lin (hk : 0 < κ * h) (s : E × Dir E) (ζ : E) :
    (dirK h σ d κ s.1 s.2 ζ : E) = Lc (qs h σ d κ s ζ) • (s.2 : E) + Bc (qs h σ d κ s ζ) • fld h σ d s ζ := KK_lin hk _ _

/-- The coordinate `(√D x·e, √D u·e)`, with `X = x/√D`. -/
noncomputable def co (d : ℝ) (e : E) (s : E × Dir E) : Fin 2 → ℝ := ![d * ⟪e, s.1⟫, d * ⟪e, (s.2 : E)⟫]

/-- The linear step with coefficients `(λ, β, ρ, ρ')`. -/
noncomputable def lin (h σ : ℝ) (c : ℝ × ℝ × ℝ × ℝ) (z w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![z 0 + h / 2 * z 1 + h / 2 * (c.1 * z 1 + c.2.1 * (-(z 0 + h / 2 * z 1) + σ * w 0)),
    c.2.2.1 * (c.1 * z 1 + c.2.1 * (-(z 0 + h / 2 * z 1) + σ * w 0)) + c.2.2.2 * w 1]

/-- The coefficients of `e:limitchain`. -/
noncomputable def c0 (h σ T R : ℝ) : ℝ × ℝ × ℝ × ℝ := (lv h σ R, bv h σ R, rf T, √(1 - rf T ^ 2))

theorem next_lin (h σ T R c : ℝ) (z w : Fin 2 → ℝ) : next h σ T R c z w = lin h σ (c0 h σ T R) z ![c * w 0, w 1] := by
  simp [next, lin, c0]

/-- **One step of a coordinate.** -/
theorem co_step (hd : d ≠ 0) (hk : 0 < κ * h) (e : E) (s : E × Dir E) (ζ ζ' : E)
    (hne : (dirK h σ d κ s.1 s.2 ζ : E) + ν • ζ' ≠ 0) :
    co d e (step h σ d κ ν s (ζ, ζ')) = lin h σ (Lc (qs h σ d κ s ζ), Bc (qs h σ d κ s ζ),
      ‖(dirK h σ d κ s.1 s.2 ζ : E) + ν • ζ'‖⁻¹, ‖(dirK h σ d κ s.1 s.2 ζ : E) + ν • ζ'‖⁻¹ * (ν * d)) (co d e s)
        ![⟪e, ζ⟫, ⟪e, ζ'⟫] := by
  obtain ⟨L, hL⟩ : ∃ L, L = Lc (qs h σ d κ s ζ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Bc (qs h σ d κ s ζ) := ⟨_, rfl⟩
  have v : d * ⟪e, (dirK h σ d κ s.1 s.2 ζ : E)⟫ = L * (d * ⟪e, (s.2 : E)⟫) +
      B * (-(d * ⟪e, s.1⟫ + h / 2 * (d * ⟪e, (s.2 : E)⟫)) + σ * ⟪e, ζ⟫) := by
    rw [dirK_lin hk, ← hL, ← hB, inner_add_right, inner_smul_right, inner_smul_right, fld, inner_add_right, inner_neg_right,
      inner_smul_right, mid, inner_add_right, inner_smul_right]
    field_simp
  rw [← hL, ← hB]
  funext i
  fin_cases i
  · change d * ⟪e, mid h s.1 s.2 + (h / 2) • (dirK h σ d κ s.1 s.2 ζ : E)⟫ = _
    rw [inner_add_right, inner_smul_right, mul_add, mul_left_comm d (h / 2), v, mid, inner_add_right, inner_smul_right,
      mul_add, mul_left_comm d (h / 2)]
    rfl
  · change d * ⟪e, (nrm (dirK h σ d κ s.1 s.2 ζ) ((dirK h σ d κ s.1 s.2 ζ : E) + ν • ζ') : E)⟫ = _
    rw [nrm_coe hne, inner_smul_right, inner_add_right, inner_smul_right]
    generalize ‖(dirK h σ d κ s.1 s.2 ζ : E) + ν • ζ'‖⁻¹ = a
    rw [show d * (a * (⟪e, (dirK h σ d κ s.1 s.2 ζ : E)⟫ + ν * ⟪e, ζ'⟫)) =
      a * (d * ⟪e, (dirK h σ d κ s.1 s.2 ζ : E)⟫) + a * (ν * d) * ⟪e, ζ'⟫ by ring, v]
    simp [lin, co]

/-- A change of the coefficients. -/
theorem lin_pert (h0 : 0 ≤ h) (hσ : 0 ≤ σ) (c₀ : ℝ × ℝ × ℝ × ℝ) : ∃ A, 0 < A ∧ ∀ (c : ℝ × ℝ × ℝ × ℝ) (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
    dist c c₀ ≤ ε → ∀ z w : Fin 2 → ℝ, ‖lin h σ c z w - lin h σ c₀ z w‖ ≤ A * ε * (‖z‖ + ‖w‖) := by
  obtain ⟨a, ha⟩ : ∃ a, a = 1 + h / 2 + σ := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  refine ⟨h / 2 * (1 + a) + ((|c₀.1| + |c₀.2.1| * a) + (|c₀.2.2.1| + 1) * (1 + a) + 1),
    by positivity, fun c ε ε0 ε1 hc z w => ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff, max_le_iff, dist_eq, dist_eq, dist_eq, dist_eq] at hc
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have z0 := norm_le_pi_norm z 0
  have z1 := norm_le_pi_norm z 1
  have w0 := norm_le_pi_norm w 0
  have w1 := norm_le_pi_norm w 1
  rw [norm_eq_abs] at z0 z1 w0 w1
  have nz := norm_nonneg z
  have nw := norm_nonneg w
  obtain ⟨S, hS⟩ : ∃ S, S = ‖z‖ + ‖w‖ := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; positivity
  obtain ⟨y, hy⟩ : ∃ y, y = -(z 0 + h / 2 * z 1) + σ * w 0 := ⟨_, rfl⟩
  have ys : |y| ≤ a * S := by
    have t1 := abs_add_le (-(z 0 + h / 2 * z 1)) (σ * w 0)
    have t2 := abs_add_le (z 0) (h / 2 * z 1)
    rw [abs_neg, abs_mul, abs_of_nonneg hσ] at t1
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h / 2)] at t2
    rw [hy, ha, hS]
    nlinarith [mul_le_mul_of_nonneg_left z1 (by positivity : 0 ≤ h / 2), mul_le_mul_of_nonneg_left w0 hσ,
      mul_nonneg (by positivity : 0 ≤ h / 2) nw, mul_nonneg hσ nz]
  have z1S : |z 1| ≤ S := by rw [hS]; linarith
  have w1S : |w 1| ≤ S := by rw [hS]; linarith
  have dv : |(c.1 * z 1 + c.2.1 * y) - (c₀.1 * z 1 + c₀.2.1 * y)| ≤ ε * ((1 + a) * S) := by
    rw [show (c.1 * z 1 + c.2.1 * y) - (c₀.1 * z 1 + c₀.2.1 * y) = (c.1 - c₀.1) * z 1 + (c.2.1 - c₀.2.1) * y by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul c1 z1S (abs_nonneg _) ε0
    have := mul_le_mul c2 ys (abs_nonneg _) ε0
    linarith
  have v0 : |c₀.1 * z 1 + c₀.2.1 * y| ≤ (|c₀.1| + |c₀.2.1| * a) * S := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_left z1S (abs_nonneg c₀.1)
    have := mul_le_mul_of_nonneg_left ys (abs_nonneg c₀.2.1)
    linarith
  have c3' : |c.2.2.1| ≤ |c₀.2.2.1| + 1 := by
    have := abs_add_le (c.2.2.1 - c₀.2.2.1) c₀.2.2.1
    rw [sub_add_cancel] at this; linarith
  rw [← hS]
  have T1 : 0 ≤ (|c₀.1| + |c₀.2.1| * a) + (|c₀.2.2.1| + 1) * (1 + a) + 1 := by positivity
  have T0 : 0 ≤ h / 2 * (1 + a) := by positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  fin_cases i
  · change |(z 0 + h / 2 * z 1 + h / 2 * (c.1 * z 1 + c.2.1 * (-(z 0 + h / 2 * z 1) + σ * w 0))) -
      (z 0 + h / 2 * z 1 + h / 2 * (c₀.1 * z 1 + c₀.2.1 * (-(z 0 + h / 2 * z 1) + σ * w 0)))| ≤ _
    rw [← hy, show (z 0 + h / 2 * z 1 + h / 2 * (c.1 * z 1 + c.2.1 * y)) - (z 0 + h / 2 * z 1 + h / 2 *
      (c₀.1 * z 1 + c₀.2.1 * y)) =
      h / 2 * ((c.1 * z 1 + c.2.1 * y) - (c₀.1 * z 1 + c₀.2.1 * y)) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h / 2)]
    have := mul_le_mul_of_nonneg_left dv (by positivity : 0 ≤ h / 2)
    have := mul_nonneg T1 (mul_nonneg ε0 S0)
    linarith
  · change |(c.2.2.1 * (c.1 * z 1 + c.2.1 * (-(z 0 + h / 2 * z 1) + σ * w 0)) + c.2.2.2 * w 1) -
      (c₀.2.2.1 * (c₀.1 * z 1 + c₀.2.1 * (-(z 0 + h / 2 * z 1) + σ * w 0)) + c₀.2.2.2 * w 1)| ≤ _
    rw [← hy, show (c.2.2.1 * (c.1 * z 1 + c.2.1 * y) + c.2.2.2 * w 1) - (c₀.2.2.1 * (c₀.1 * z 1 + c₀.2.1 * y) +
      c₀.2.2.2 * w 1) =
      c.2.2.1 * ((c.1 * z 1 + c.2.1 * y) - (c₀.1 * z 1 + c₀.2.1 * y)) + (c.2.2.1 - c₀.2.2.1) * (c₀.1 * z 1 + c₀.2.1 * y) +
        (c.2.2.2 - c₀.2.2.2) * w 1 by ring]
    refine ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have b1 := mul_le_mul c3' dv (abs_nonneg _) (by positivity)
    have b2 := mul_le_mul c3 v0 (abs_nonneg _) ε0
    have b3 := mul_le_mul c4 w1S (abs_nonneg _) ε0
    have b4 := mul_nonneg T0 (mul_nonneg ε0 S0)
    linarith

/-! ### The coefficients at the limit -/

/-- The coefficients as a function of `((k, |g|², u·g), |v' + νζ'|², ν²D)`. -/
noncomputable def coef (t : (ℝ × ℝ × ℝ) × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ := (Lc t.1, Bc t.1, (√t.2.1)⁻¹, (√t.2.1)⁻¹ * √t.2.2)

noncomputable def t0 (h σ T R : ℝ) : (ℝ × ℝ × ℝ) × ℝ × ℝ := ((h, R + h ^ 2 / 4 + σ ^ 2, -(h / 2)), 1 + T, T)

theorem Zc_t0 (h0 : 0 < h) : Zc (h, R + h ^ 2 / 4 + σ ^ 2, -(h / 2)) = Zv h σ R := by
  have e : h ^ 2 * (R + h ^ 2 / 4 + σ ^ 2) = xs h σ R := rfl
  simp only [Zc, e, a1, sqrt_xs h0, Zv]; ring

theorem coef_t0 (h0 : 0 < h) (hR : 0 < R) (hT : 0 ≤ T) : coef (t0 h σ T R) = c0 h σ T R := by
  have e : h ^ 2 * (R + h ^ 2 / 4 + σ ^ 2) = xs h σ R := rfl
  simp only [coef, t0, c0, Lc, Bc, Zc_t0 h0, e]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only; rw [bv_eq h0 hR]; ring
  · simp only; rw [rf, one_div]
  · simp only; rw [one_sub_rf hT, rf, one_div]

theorem a1_cont {x : ℝ} (x0 : 0 < x) : ContinuousAt a1 x :=
  ((continuous_sinh.comp continuous_sqrt).continuousAt).div continuous_sqrt.continuousAt (sqrt_pos.mpr x0).ne'

theorem a2_cont {x : ℝ} (x0 : 0 < x) : ContinuousAt a2 x :=
  (((continuous_cosh.comp continuous_sqrt).sub continuous_const).continuousAt).div continuousAt_id x0.ne'

theorem Zc_cont {q : ℝ × ℝ × ℝ} (hq : 0 < q.1 ^ 2 * q.2.1) : ContinuousAt Zc q := by
  have cx : Continuous fun t : ℝ × ℝ × ℝ => t.1 ^ 2 * t.2.1 := by fun_prop
  have k1 : ContinuousAt (fun t : ℝ × ℝ × ℝ => a1 (t.1 ^ 2 * t.2.1)) q :=
    ContinuousAt.comp (g := a1) (f := fun t : ℝ × ℝ × ℝ => t.1 ^ 2 * t.2.1) (a1_cont hq) cx.continuousAt
  exact ((continuous_cosh.comp (continuous_sqrt.comp cx)).continuousAt).add
    ((by fun_prop : Continuous fun t : ℝ × ℝ × ℝ => t.1 * t.2.2).continuousAt.mul k1)

theorem Lc_cont {q : ℝ × ℝ × ℝ} (hq : 0 < q.1 ^ 2 * q.2.1) (hz : Zc q ≠ 0) : ContinuousAt Lc q :=
  continuousAt_const.div (Zc_cont hq) hz

theorem Bc_cont {q : ℝ × ℝ × ℝ} (hq : 0 < q.1 ^ 2 * q.2.1) (hz : Zc q ≠ 0) : ContinuousAt Bc q := by
  have cx : Continuous fun t : ℝ × ℝ × ℝ => t.1 ^ 2 * t.2.1 := by fun_prop
  have k1 : ContinuousAt (fun t : ℝ × ℝ × ℝ => a1 (t.1 ^ 2 * t.2.1)) q :=
    ContinuousAt.comp (g := a1) (f := fun t : ℝ × ℝ × ℝ => t.1 ^ 2 * t.2.1) (a1_cont hq) cx.continuousAt
  have k2 : ContinuousAt (fun t : ℝ × ℝ × ℝ => a2 (t.1 ^ 2 * t.2.1)) q :=
    ContinuousAt.comp (g := a2) (f := fun t : ℝ × ℝ × ℝ => t.1 ^ 2 * t.2.1) (a2_cont hq) cx.continuousAt
  exact (continuous_fst.continuousAt.mul (k1.add ((by fun_prop : Continuous fun t : ℝ × ℝ × ℝ => t.1 * t.2.2).continuousAt.mul
    k2))).div (Zc_cont hq) hz

theorem coef_cont (h0 : 0 < h) (hR : 0 < R) (hσ : 0 < σ) (hT : 0 ≤ T) : ContinuousAt coef (t0 h σ T R) := by
  have x0 : 0 < h ^ 2 * (R + h ^ 2 / 4 + σ ^ 2) := by positivity
  have z0 : Zc (h, R + h ^ 2 / 4 + σ ^ 2, -(h / 2)) ≠ 0 := by rw [Zc_t0 h0]; exact (Zv_pos h0 hR hσ).ne'
  have s0 : √(1 + T) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
  have kL : ContinuousAt (fun t : (ℝ × ℝ × ℝ) × ℝ × ℝ => Lc t.1) (t0 h σ T R) :=
    ContinuousAt.comp (g := Lc) (f := fun t : (ℝ × ℝ × ℝ) × ℝ × ℝ => t.1)
      (Lc_cont (q := (h, R + h ^ 2 / 4 + σ ^ 2, -(h / 2))) x0 z0)
      continuous_fst.continuousAt
  have kB : ContinuousAt (fun t : (ℝ × ℝ × ℝ) × ℝ × ℝ => Bc t.1) (t0 h σ T R) :=
    ContinuousAt.comp (g := Bc) (f := fun t : (ℝ × ℝ × ℝ) × ℝ × ℝ => t.1)
      (Bc_cont (q := (h, R + h ^ 2 / 4 + σ ^ 2, -(h / 2))) x0 z0)
      continuous_fst.continuousAt
  have ks : ContinuousAt (fun t : (ℝ × ℝ × ℝ) × ℝ × ℝ => (√t.2.1)⁻¹) (t0 h σ T R) :=
    (by fun_prop : Continuous fun t : (ℝ × ℝ × ℝ) × ℝ × ℝ => √t.2.1).continuousAt.inv₀ s0
  have km : ContinuousAt (fun t : (ℝ × ℝ × ℝ) × ℝ × ℝ => √t.2.2) (t0 h σ T R) :=
    (by fun_prop : Continuous fun t : (ℝ × ℝ × ℝ) × ℝ × ℝ => √t.2.2).continuousAt
  exact kL.prodMk (kB.prodMk (ks.prodMk (ks.mul km)))

end algebra

section near

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {h σ T R d κ ν η : ℝ} {K : E →L[ℝ] E}

/-- The scalars of the state and of the noise are within `η` of their limits. -/
structure Good (h σ d κ R η : ℝ) (K : E →L[ℝ] E) (p : (E × Dir E) × (E × E)) : Prop where
  ob : dist (obs p.1) (R, 0) < η
  g1 : |Yn d (K p.2.1)| ≤ η * d
  g2 : |‖mid h p.1.1 p.1.2‖⁻¹ * ⟪mid h p.1.1 p.1.2, K p.2.1⟫| ≤ η * d
  g3 : |⟪(p.1.2 : E), K p.2.1⟫| ≤ η * d
  g4 : |⟪(dirK h σ d κ p.1.1 p.1.2 (K p.2.1) : E), p.2.2⟫| ≤ η * d
  g5 : |Yn d p.2.2| ≤ η * d

/-- The scalars that determine the coefficients of one step. -/
noncomputable def tv (h σ d κ ν : ℝ) (K : E →L[ℝ] E) (p : (E × Dir E) × (E × E)) : (ℝ × ℝ × ℝ) × ℝ × ℝ :=
  (qs h σ d κ p.1 (K p.2.1), ‖(dirK h σ d κ p.1.1 p.1.2 (K p.2.1) : E) + ν • p.2.2‖ ^ 2, ν ^ 2 * d ^ 2)

theorem sq_yn (hd : d ≠ 0) (x : E) : ‖x‖ ^ 2 = d ^ 2 + d * Yn d x := by unfold Yn; field_simp; ring

theorem good_dist (P : Par E h σ T d κ ν) (hR : 0 < R) (η1 : η ≤ 1) (hν : |ν ^ 2 * d ^ 2 - T| ≤ η)
    {p : (E × Dir E) × (E × E)} (G : Good h σ d κ R η K p) :
    dist (tv h σ d κ ν K p) (t0 h σ T R) ≤ ((1 + h) + 2 * σ * (R + h ^ 2 / 4 + h + 2) + σ ^ 2 + σ + 2 * T + 4) * η +
      2 * h / d := by
  have d0 : 0 < d := by linarith [P.d4]
  have h0 := P.h0
  have hσ := P.hσ
  have hT := P.hT
  have η0 : 0 ≤ η := (abs_nonneg _).trans hν
  obtain ⟨m, hm⟩ : ∃ m, m = mid h p.1.1 p.1.2 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = K p.2.1 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (p.1.2 : E) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (dirK h σ d κ p.1.1 p.1.2 (K p.2.1) : E) := ⟨_, rfl⟩
  have nw : ‖w‖ = 1 := by rw [hw]; exact unit_dir _
  have g1 := G.g1; have g2 := G.g2; have g3 := G.g3; have g4 := G.g4; have g5 := G.g5
  rw [← hz] at g1
  rw [← hz, ← hm] at g2
  rw [← hz, ← hu] at g3
  rw [← hw] at g4
  -- the midpoint
  have M := (mobs_dist h0.le p.1 R 0).trans (mul_le_mul_of_nonneg_left G.ob.le (by linarith))
  rw [Prod.dist_eq, max_le_iff, dist_eq, dist_eq, mobs, ← hm, ← hu] at M
  simp only [mul_zero, add_zero, zero_add] at M
  obtain ⟨M1, M2⟩ := M
  have mb : ‖m‖ ≤ R + h ^ 2 / 4 + h + 2 := by
    have := (abs_le.mp M1).2
    nlinarith [sq_nonneg (‖m‖ - 1), mul_le_mul_of_nonneg_left η1 (by linarith : 0 ≤ 1 + h)]
  have g2' : |⟪m, z⟫| ≤ (R + h ^ 2 / 4 + h + 2) * (η * d) := by
    rcases eq_or_ne m 0 with h | h
    · rw [h, inner_zero_left, abs_zero]; positivity
    · have n0 : 0 < ‖m‖ := norm_pos_iff.mpr h
      rw [abs_mul, abs_of_pos (inv_pos.mpr n0), inv_mul_le_iff₀ n0] at g2
      exact g2.trans (mul_le_mul_of_nonneg_right mb (by positivity))
  have e1 : ‖fld h σ d p.1 z‖ ^ 2 = ‖m‖ ^ 2 - 2 * (σ / d) * ⟪m, z⟫ + σ ^ 2 + σ ^ 2 * (Yn d z / d) := by
    rw [fld, ← hm, norm_add_sq_real, norm_neg, inner_neg_left, inner_smul_right, norm_smul, mul_pow, sq_yn d0.ne' z, norm_eq_abs,
      sq_abs]
    field_simp; ring
  have e2 : ⟪u, fld h σ d p.1 z⟫ = -⟪m, u⟫ + σ / d * ⟪u, z⟫ := by
    rw [fld, ← hm, inner_add_right, inner_neg_right, inner_smul_right, real_inner_comm]
  have e3 : ‖w + ν • p.2.2‖ ^ 2 = 1 + 2 * ν * ⟪w, p.2.2⟫ + ν ^ 2 * d ^ 2 + ν ^ 2 * d ^ 2 * (Yn d p.2.2 / d) := by
    rw [norm_add_sq_real, nw, inner_smul_right, norm_smul, mul_pow, sq_yn d0.ne' p.2.2, norm_eq_abs, sq_abs]
    field_simp; ring
  have dv : ∀ {a B : ℝ}, |a| ≤ B * (η * d) → |a / d| ≤ B * η := fun {a B} h => by
    rw [abs_div, abs_of_pos d0, div_le_iff₀ d0]; linarith
  have y1 : |Yn d z / d| ≤ 1 * η := dv (by linarith)
  have y5 : |Yn d p.2.2 / d| ≤ 1 * η := dv (by linarith)
  have i2 := dv g2'
  have i3 : |⟪u, z⟫ / d| ≤ 1 * η := dv (by linarith)
  have i4 : |⟪w, p.2.2⟫ / d| ≤ 1 * η := dv (by linarith)
  have N0 : 0 ≤ ν * d := mul_nonneg P.hν d0.le
  have N1 : (ν * d) ^ 2 ≤ T + 1 := by
    have := (abs_le.mp P.hνT).2
    nlinarith
  have N2 : 2 * (ν * d) ≤ T + 2 := by nlinarith [sq_nonneg (ν * d - 1)]
  have c0 : 0 ≤ 2 * h / d := by positivity
  have B0 : 0 ≤ R + h ^ 2 / 4 + h + 2 := by positivity
  have t1 : 0 ≤ (1 + h) * η := by positivity
  have t2 : 0 ≤ 2 * σ * (R + h ^ 2 / 4 + h + 2) * η := by positivity
  have t3 : 0 ≤ σ ^ 2 * η := by positivity
  have t4 : 0 ≤ σ * η := by positivity
  have t5 : 0 ≤ T * η := by positivity
  have E : dist (tv h σ d κ ν K p) (t0 h σ T R) = max (max |κ * h - h| (max |‖fld h σ d p.1 z‖ ^ 2 - (R + h ^ 2 / 4 + σ ^ 2)|
      |⟪u, fld h σ d p.1 z⟫ - -(h / 2)|)) (max |‖w + ν • p.2.2‖ ^ 2 - (1 + T)| |ν ^ 2 * d ^ 2 - T|) := by
    rw [hz, hu, hw]; rfl
  rw [E]
  refine max_le (max_le ?_ (max_le ?_ ?_)) (max_le ?_ ?_)
  · have k := P.k1.2
    rw [show κ * h - h = (κ - 1) * h by ring, abs_mul, abs_of_pos h0]
    have := mul_le_mul_of_nonneg_right k h0.le
    rw [show 2 / d * h = 2 * h / d by ring] at this
    linarith
  · rw [e1, show ‖m‖ ^ 2 - 2 * (σ / d) * ⟪m, z⟫ + σ ^ 2 + σ ^ 2 * (Yn d z / d) - (R + h ^ 2 / 4 + σ ^ 2) =
      (‖m‖ ^ 2 - (R + h ^ 2 / 4)) + (-(2 * σ) * (⟪m, z⟫ / d)) + σ ^ 2 * (Yn d z / d) by ring]
    refine ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * σ), abs_of_pos (by positivity : 0 < σ ^ 2)]
    have := mul_le_mul_of_nonneg_left i2 (by positivity : 0 ≤ 2 * σ)
    have := mul_le_mul_of_nonneg_left y1 (by positivity : 0 ≤ σ ^ 2)
    linarith
  · rw [e2, show -⟪m, u⟫ + σ / d * ⟪u, z⟫ - -(h / 2) = -(⟪m, u⟫ - h / 2) + σ * (⟪u, z⟫ / d) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos hσ]
    have := mul_le_mul_of_nonneg_left i3 hσ.le
    linarith
  · rw [e3, show 1 + 2 * ν * ⟪w, p.2.2⟫ + ν ^ 2 * d ^ 2 + ν ^ 2 * d ^ 2 * (Yn d p.2.2 / d) - (1 + T) =
      2 * (ν * d) * (⟪w, p.2.2⟫ / d) + (ν * d) ^ 2 * (Yn d p.2.2 / d) + (ν ^ 2 * d ^ 2 - T) by field_simp; ring]
    refine ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans ?_
    rw [abs_mul (2 * (ν * d)), abs_mul ((ν * d) ^ 2), abs_of_nonneg (by positivity : 0 ≤ 2 * (ν * d)), abs_of_nonneg
      (by positivity : 0 ≤ (ν * d) ^ 2)]
    have := mul_le_mul N2 i4 (abs_nonneg _) (by linarith)
    have := mul_le_mul N1 y5 (abs_nonneg _) (by linarith)
    linarith
  · have : 0 ≤ ((1 + h) + 2 * σ * (R + h ^ 2 / 4 + h + 2) + σ ^ 2 + σ + 2 * T + 3) * η := by positivity
    linarith

/-- **On the good event a coordinate follows the limit chain.** -/
theorem near (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) : ∃ η, 0 < η ∧ ∃ D₀, ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ)
      (K : E →L[ℝ] E), Par E h σ T d κ ν → D₀ ≤ d →
      |ν ^ 2 * d ^ 2 - T| ≤ η → ∀ p : (E × Dir E) × (E × E), Good h σ d κ R η K p → ∀ e : E,
        ‖co d e (step h σ d κ ν p.1 (K p.2.1, p.2.2)) - lin h σ (c0 h σ T R) (co d e p.1) ![⟪e, K p.2.1⟫, ⟪e, p.2.2⟫]‖ ≤
          ε * (‖co d e p.1‖ + ‖(![⟪e, K p.2.1⟫, ⟪e, p.2.2⟫] : Fin 2 → ℝ)‖) := by
  obtain ⟨A, A0, HA⟩ := lin_pert h0.le hσ.le (c0 h σ T R)
  have e0 : 0 < min 1 (ε / A) := lt_min one_pos (by positivity)
  obtain ⟨δ, δ0, Hδ⟩ := Metric.continuousAt_iff.mp (coef_cont h0 hR hσ hT) _ e0
  rw [coef_t0 h0 hR hT] at Hδ
  obtain ⟨B, hB⟩ : ∃ B, B = (1 + h) + 2 * σ * (R + h ^ 2 / 4 + h + 2) + σ ^ 2 + σ + 2 * T + 4 := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = min δ (1 / 2) := ⟨_, rfl⟩
  have δ'0 : 0 < δ' := by rw [hδ']; exact lt_min δ0 (by norm_num)
  refine ⟨min 1 (δ' / (4 * B)), lt_min one_pos (by positivity), 8 * h / δ', ?_⟩
  intro E _ _ _ _ _ d κ ν K P hd hν p G e
  have d0 : 0 < d := by linarith [P.d4]
  have kh : 0 < κ * h := mul_pos (by linarith [P.k1.1]) P.h0
  have D := good_dist P hR (min_le_left _ _) hν G
  rw [← hB] at D
  have D' : dist (tv h σ d κ ν K p) (t0 h σ T R) < δ' := by
    have b1 : B * min 1 (δ' / (4 * B)) ≤ δ' / 4 := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) B0.le).trans (le_of_eq ?_)
      field_simp
    have b2 : 2 * h / d ≤ δ' / 4 := by
      rw [div_le_iff₀ δ'0] at hd
      rw [div_le_div_iff₀ d0 (by norm_num)]; linarith
    linarith
  -- the refreshed velocity is not zero
  have S : |‖(dirK h σ d κ p.1.1 p.1.2 (K p.2.1) : E) + ν • p.2.2‖ ^ 2 - (1 + T)| < 1 / 2 := by
    have := (le_max_left _ _).trans ((le_max_right (dist (tv h σ d κ ν K p).1 (t0 h σ T R).1) (dist (tv h σ d κ ν K p).2
      (t0 h σ T R).2)).trans D'.le)
    have h1 : |‖(dirK h σ d κ p.1.1 p.1.2 (K p.2.1) : E) + ν • p.2.2‖ ^ 2 - (1 + T)| < δ' :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right (dist (tv h σ d κ ν K p).1 (t0 h σ T R).1) _)) D'
    exact h1.trans_le (by rw [hδ']; exact min_le_right _ _)
  have ne : (dirK h σ d κ p.1.1 p.1.2 (K p.2.1) : E) + ν • p.2.2 ≠ 0 := by
    intro h; rw [h, norm_zero] at S
    have := (abs_lt.mp S).1
    norm_num at this; linarith
  have C := (Hδ (D'.trans_le (by rw [hδ']; exact min_le_left _ _))).le
  have ce : coef (tv h σ d κ ν K p) = (Lc (qs h σ d κ p.1 (K p.2.1)), Bc (qs h σ d κ p.1 (K p.2.1)),
      ‖(dirK h σ d κ p.1.1 p.1.2 (K p.2.1) : E) + ν • p.2.2‖⁻¹,
      ‖(dirK h σ d κ p.1.1 p.1.2 (K p.2.1) : E) + ν • p.2.2‖⁻¹ * (ν * d)) := by
    simp only [coef, tv]
    rw [sqrt_sq (norm_nonneg _), ← mul_pow, sqrt_sq (mul_nonneg P.hν d0.le)]
  rw [co_step d0.ne' kh e p.1 (K p.2.1) p.2.2 ne, ← ce]
  refine (HA _ _ e0.le (min_le_left _ _) C _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc A * min 1 (ε / A) ≤ A * (ε / A) := mul_le_mul_of_nonneg_left (min_le_right _ _) A0.le
    _ = ε := by field_simp

end near

section prob

/-- A tail bound from an exponential moment. -/
theorem tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} (mX : Measurable X) {A t : ℝ}
    (H : ∫⁻ ω, ENNReal.ofReal (exp |X ω|) ∂P ≤ ENNReal.ofReal A) : P {ω | ¬ |X ω| ≤ t} ≤ ENNReal.ofReal (A * exp (-t)) := by
  have e0 : ENNReal.ofReal (exp t) ≠ 0 := (ENNReal.ofReal_pos.mpr (exp_pos t)).ne'
  refine (CoordProb.mono_set P (q := fun ω => ENNReal.ofReal (exp t) ≤ ENNReal.ofReal (exp |X ω|)) fun ω hω => ?_).trans
    ((meas_ge_le_lintegral_div (by fun_prop) e0 ENNReal.ofReal_ne_top).trans ?_)
  · exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (not_le.mp hω).le)
  · refine (ENNReal.div_le_div_right H _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos (exp_pos t), exp_neg, div_eq_mul_inv]

/-- An exponential tail is below every power. -/
theorem tail_poly {A η d : ℝ} (A0 : 0 ≤ A) (hη : 0 < η) (d0 : 0 < d) (p : ℕ) :
    A * exp (-(η * d)) ≤ A * (p ! / η ^ p) * (1 / d) ^ p := by
  have k := Real.pow_div_factorial_le_exp (η * d) (by positivity) p
  have f0 : (0 : ℝ) < p ! := by exact_mod_cast p.factorial_pos
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ A0
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  calc (1 : ℝ) = p ! / η ^ p * (1 / d) ^ p * ((η * d) ^ p / p !) := by rw [mul_pow, one_div, inv_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left k (by positivity)

/-- A bound on the inner integral. -/
theorem int_le {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] (μ : Measure S) [IsProbabilityMeasure μ] (N : Measure Ω)
    [SFinite N] {f : S × Ω → ℝ≥0∞} (mf : Measurable f) {B : ℝ≥0∞} (H : ∀ s, ∫⁻ ω, f (s, ω) ∂N ≤ B) : ∫⁻ q, f q ∂μ.prod N ≤
      B := by
  rw [lintegral_prod _ mf.aemeasurable]
  exact (lintegral_mono H).trans_eq (by simp)

section five

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {h σ T d κ ν c : ℝ} {K : E →L[ℝ] E}

/-- The five scalars of the noise. -/
noncomputable def X1 (d : ℝ) (K : E →L[ℝ] E) (q : (E × Dir E) × (E × E)) : ℝ := Yn d (K q.2.1)
noncomputable def X2 (h : ℝ) (K : E →L[ℝ] E) (q : (E × Dir E) × (E × E)) : ℝ :=
  ‖mid h q.1.1 q.1.2‖⁻¹ * ⟪mid h q.1.1 q.1.2, K q.2.1⟫
noncomputable def X3 (K : E →L[ℝ] E) (q : (E × Dir E) × (E × E)) : ℝ := ⟪(q.1.2 : E), K q.2.1⟫
noncomputable def X4 (h σ d κ : ℝ) (K : E →L[ℝ] E) (q : (E × Dir E) × (E × E)) : ℝ :=
  ⟪(dirK h σ d κ q.1.1 q.1.2 (K q.2.1) : E), q.2.2⟫
noncomputable def X5 (d : ℝ) (q : (E × Dir E) × (E × E)) : ℝ := Yn d q.2.2

theorem mu : Measurable fun q : (E × Dir E) × (E × E) => (q.1.2 : E) :=
  measurable_subtypeVal.comp (measurable_snd.comp measurable_fst)

theorem mK (K : E →L[ℝ] E) : Measurable fun q : (E × Dir E) × (E × E) => K q.2.1 :=
  K.continuous.measurable.comp (measurable_fst.comp measurable_snd)

theorem mmid : Measurable fun q : (E × Dir E) × (E × E) => mid h q.1.1 q.1.2 := by
  have := mu (E := E)
  simp only [mid]; exact (measurable_fst.comp measurable_fst).add (this.const_smul (h / 2))

theorem mdir : Measurable fun q : (E × Dir E) × (E × E) => (dirK h σ d κ q.1.1 q.1.2 (K q.2.1) : E) := by
  have k : ∀ f : (E × Dir E) × E → E, Measurable f → Measurable fun q : (E × Dir E) × (E × E) => f (q.1, K q.2.1) :=
    fun f hf => hf.comp (measurable_fst.prodMk (mK K))
  exact k (fun q => (dirK h σ d κ q.1.1 q.1.2 q.2 : E)) (measurable_subtypeVal.comp measurable_dirK)

theorem mX1 : Measurable (X1 d K) := (measurable_Yn d).comp (mK K)
theorem mX2 : Measurable (X2 h K) := (mmid.norm.inv).mul (mmid.inner (mK K))
theorem mX3 : Measurable (X3 K) := mu.inner (mK K)
theorem mX4 : Measurable (X4 h σ d κ K) := mdir.inner (measurable_snd.comp measurable_snd)
theorem mX5 : Measurable (X5 (E := E) d) := (measurable_Yn d).comp (measurable_snd.comp measurable_snd)

/-- An integral over the first noise. -/
theorem int_fst {f : E → ℝ≥0∞} (hf : Measurable f) : ∫⁻ ω, f ω.1 ∂NL E = ∫⁻ ζ, f ζ ∂stdGaussian E := by
  have e := lintegral_map (μ := (stdGaussian E).prod (stdGaussian E)) hf (measurable_fst : Measurable (Prod.fst : E × E → E))
  rw [Measure.map_fst_prod, measure_univ, one_smul] at e
  exact e.symm

theorem tailJ (μ : Measure (E × Dir E)) [IsProbabilityMeasure μ] {X : (E × Dir E) × (E × E) → ℝ} (mX : Measurable X) {A t : ℝ}
    (H : ∀ s, ∫⁻ ω, ENNReal.ofReal (exp |X (s, ω)|) ∂NL E ≤ ENNReal.ofReal A) :
    (μ.prod (NL E)) {q | ¬ |X q| ≤ t} ≤ ENNReal.ofReal (A * exp (-t)) :=
  tail mX (int_le μ (NL E) (f := fun q => ENNReal.ofReal (exp |X q|)) (by fun_prop) H)

theorem exp_X1 (P : Par E h σ T d κ ν) (hK : Nrm K c) (hd : 4 * c ≤ d) (s : E × Dir E) :
    ∫⁻ ω, ENNReal.ofReal (exp |X1 d K (s, ω)|) ∂NL E ≤ ENNReal.ofReal (2 * exp (4 * c)) := by
  have m : Measurable fun ζ : E => ENNReal.ofReal (exp |Yn d (K ζ)|) := by
    have := (measurable_Yn (E := E) d).comp K.continuous.measurable
    simp only [Function.comp_def] at this
    fun_prop
  exact (int_fst m).trans_le (exp_abs_sqK hK (by linarith [P.d4]) P.hD hd)

theorem exp_X2 (hK : Nrm K c) (s : E × Dir E) :
    ∫⁻ ω, ENNReal.ofReal (exp |X2 h K (s, ω)|) ∂NL E ≤ ENNReal.ofReal (2 * exp (4 * c)) := by
  have m : Measurable fun ζ : E => ENNReal.ofReal (exp |‖mid h s.1 s.2‖⁻¹ * ⟪mid h s.1 s.2, K ζ⟫|) := by fun_prop
  refine (int_fst m).trans_le ?_
  rcases eq_or_ne (mid h s.1 s.2) 0 with h0 | h0
  · simp only [h0, norm_zero, inv_zero, zero_mul, abs_zero, exp_zero, lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp (4 * c), hK.c0])
  · have := exp_abs_innerK hK (w := ‖mid h s.1 s.2‖⁻¹ • mid h s.1 s.2) (by rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)])
    simpa only [inner_smul_left, RCLike.conj_to_real] using this

theorem exp_X3 (hK : Nrm K c) (s : E × Dir E) :
    ∫⁻ ω, ENNReal.ofReal (exp |X3 K (s, ω)|) ∂NL E ≤ ENNReal.ofReal (2 * exp (4 * c)) := by
  have m : Measurable fun ζ : E => ENNReal.ofReal (exp |⟪(s.2 : E), K ζ⟫|) := by fun_prop
  exact (int_fst m).trans_le (exp_abs_innerK hK (unit_dir s.2))

theorem sec {X : (E × Dir E) × (E × E) → ℝ} (mX : Measurable X) (s : E × Dir E) :
    Measurable fun ω : E × E => ENNReal.ofReal (exp |X (s, ω)|) := by
  have m : Measurable fun q => ENNReal.ofReal (exp |X q|) := by fun_prop
  exact m.comp measurable_prodMk_left

theorem exp_one_inner {w : E} (hw : ‖w‖ = 1) :
    ∫⁻ x : E, ENNReal.ofReal (exp |⟪w, x⟫|) ∂stdGaussian E ≤ ENNReal.ofReal (2 * exp (4 * 1)) := by
  have o : ∀ x : E, (1 : E →L[ℝ] E) x = x := fun _ => rfl
  have := exp_abs_innerK (nrm_one (E := E)) hw
  simpa only [o] using this

theorem exp_one_sq (P : Par E h σ T d κ ν) : ∫⁻ x : E, ENNReal.ofReal (exp |Yn d x|) ∂stdGaussian E ≤ ENNReal.ofReal
    (2 * exp (4 * 1)) := by
  have o : ∀ x : E, (1 : E →L[ℝ] E) x = x := fun _ => rfl
  have := exp_abs_sqK (nrm_one (E := E)) (by linarith [P.d4]) P.hD (by linarith [P.d4])
  simpa only [o] using this

theorem exp_X4 (s : E × Dir E) :
    ∫⁻ ω, ENNReal.ofReal (exp |X4 h σ d κ K (s, ω)|) ∂NL E ≤ ENNReal.ofReal (2 * exp (4 * 1)) := by
  have H : ∀ ζ : E, ∫⁻ ζ', ENNReal.ofReal (exp |X4 h σ d κ K (s, (ζ, ζ'))|) ∂stdGaussian E ≤ ENNReal.ofReal (2 * exp (4 * 1)) :=
    fun ζ => by
      have e : ∀ ζ', X4 h σ d κ K (s, (ζ, ζ')) = ⟪(dirK h σ d κ s.1 s.2 (K ζ) : E), ζ'⟫ := fun _ => rfl
      simp only [e]
      exact exp_one_inner (unit_dir _)
  exact int_le (stdGaussian E) (stdGaussian E) (sec mX4 s) H

theorem exp_X5 (P : Par E h σ T d κ ν) (s : E × Dir E) :
    ∫⁻ ω, ENNReal.ofReal (exp |X5 d (s, ω)|) ∂NL E ≤ ENNReal.ofReal (2 * exp (4 * 1)) := by
  have H : ∀ ζ : E, ∫⁻ ζ', ENNReal.ofReal (exp |X5 d (s, (ζ, ζ'))|) ∂stdGaussian E ≤ ENNReal.ofReal (2 * exp (4 * 1)) :=
    fun ζ => by
      have e : ∀ ζ', X5 d (s, (ζ, ζ')) = Yn d ζ' := fun _ => rfl
      simp only [e]
      exact exp_one_sq P
  exact int_le (stdGaussian E) (stdGaussian E) (sec mX5 s) H

end five

variable {h σ T : ℝ}

/-- **The good event has high probability** under every law of the state whose scalars are close to `(R, 0)`. -/
theorem bad_le {η : ℝ} (hη : 0 < η) (c : ℝ) (p : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ) (K : E →L[ℝ] E), Par E h σ T d κ ν → Nrm K c →
      4 * c ≤ d →
      ∀ (R : ℝ) (μ : Measure (E × Dir E)), IsProbabilityMeasure μ →
        (μ.prod (NL E)) {q | ¬ Good h σ d κ R η K q} ≤ μ {s | η ≤ dist (obs s) (R, 0)} + ENNReal.ofReal (C * (1 / d) ^ p) := by
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * exp (4 * c) + 2 * exp (4 * 1) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have A1 : ENNReal.ofReal (2 * exp (4 * c)) ≤ ENNReal.ofReal A :=
    ENNReal.ofReal_le_ofReal (by rw [hA]; linarith [exp_pos (4 * 1 : ℝ)])
  have A2 : ENNReal.ofReal (2 * exp (4 * 1)) ≤ ENNReal.ofReal A := ENNReal.ofReal_le_ofReal
    (by rw [hA]; linarith [exp_pos (4 * c)])
  refine ⟨5 * (A * (p ! / η ^ p)), by positivity, ?_⟩
  intro E _ _ _ _ _ d κ ν K P hK hd R μ _
  have d0 : 0 < d := by linarith [P.d4]
  obtain ⟨B, hB⟩ : ∃ B, B = ENNReal.ofReal (A * exp (-(η * d))) := ⟨_, rfl⟩
  have k1 := tailJ μ (mX1 (d := d) (K := K)) (t := η * d) fun s => (exp_X1 P hK hd s).trans A1
  have k2 := tailJ μ (mX2 (h := h) (K := K)) (t := η * d) fun s => (exp_X2 hK s).trans A1
  have k3 := tailJ μ (mX3 (K := K)) (t := η * d) fun s => (exp_X3 hK s).trans A1
  have k4 := tailJ μ (mX4 (h := h) (σ := σ) (d := d) (κ := κ) (K := K)) (t := η * d) fun s => (exp_X4 s).trans A2
  have k5 := tailJ μ (mX5 (E := E) (d := d)) (t := η * d) fun s => (exp_X5 P s).trans A2
  rw [← hB] at k1 k2 k3 k4 k5
  have k0 : (μ.prod (NL E)) {q | η ≤ dist (obs q.1) (R, 0)} = μ {s | η ≤ dist (obs s) (R, 0)} := by
    have e : {q : (E × Dir E) × (E × E) | η ≤ dist (obs q.1) (R, 0)} = {s | η ≤ dist (obs s) (R, 0)} ×ˢ Set.univ := by ext; simp
    rw [e, Measure.prod_prod, measure_univ, mul_one]
  have T : B ≤ ENNReal.ofReal (A * (p ! / η ^ p) * (1 / d) ^ p) := by
    rw [hB]; exact ENNReal.ofReal_le_ofReal (tail_poly A0 hη d0 p)
  have U : (μ.prod (NL E)) {q | ¬ Good h σ d κ R η K q} ≤ (μ.prod (NL E)) {q | η ≤ dist (obs q.1) (R, 0)} +
      (B + (B + (B + (B + B)))) := by
    refine (CoordProb.cover _ (r := fun q => ¬ Good h σ d κ R η K q ∧ ¬ η ≤ dist (obs q.1) (R, 0)) fun q a b => ⟨a, b⟩).trans
      (add_le_add_right ?_ _)
    refine (CoordProb.cover _ (r := fun q => (¬ Good h σ d κ R η K q ∧ ¬ η ≤ dist (obs q.1) (R, 0)) ∧ |X1 d K q| ≤ η * d)
      fun q a b => ⟨a, not_not.mp b⟩).trans (add_le_add k1 ?_)
    refine (CoordProb.cover _ (r := fun q => ((¬ Good h σ d κ R η K q ∧ ¬ η ≤ dist (obs q.1) (R, 0)) ∧ |X1 d K q| ≤ η * d) ∧
      |X2 h K q| ≤ η * d) fun q a b => ⟨a, not_not.mp b⟩).trans (add_le_add k2 ?_)
    refine (CoordProb.cover _ (r := fun q => (((¬ Good h σ d κ R η K q ∧ ¬ η ≤ dist (obs q.1) (R, 0)) ∧ |X1 d K q| ≤ η * d) ∧
      |X2 h K q| ≤ η * d) ∧ |X3 K q| ≤ η * d) fun q a b => ⟨a, not_not.mp b⟩).trans (add_le_add k3 ?_)
    refine (CoordProb.cover _ (q := fun q => ¬ |X4 h σ d κ K q| ≤ η * d) (r := fun q => ¬ |X5 d q| ≤ η * d)
      fun q a b c => ?_).trans (add_le_add k4 k5)
    obtain ⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩ := a
    exact a0 ⟨not_le.mp a1, a2, a3, a4, not_not.mp b, c⟩
  refine U.trans ?_
  rw [k0]
  refine add_le_add_right ((add_le_add T (add_le_add T (add_le_add T (add_le_add T T)))).trans_eq ?_) _
  have q0 : 0 ≤ A * (p ! / η ^ p) * (1 / d) ^ p := by positivity
  rw [← ENNReal.ofReal_add q0 q0, ← ENNReal.ofReal_add q0 (by positivity), ← ENNReal.ofReal_add q0 (by positivity),
    ← ENNReal.ofReal_add q0 (by positivity)]
  congr 1; ring

end prob

end RTS.CoordStep
