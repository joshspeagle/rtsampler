import RTS.Langevin.SquareTimes.TwoStepCommonPart

/-!
# The velocity pair after a partial refresh (paper: `thm:observable-times`(i), minorization)

For `ν² D → T > 0` the refresh `u ↦ (u + ν ξ)/|u + ν ξ|` alone gives the pair `(x·u, √D u·e)` a density that is bounded below on every ball,
from all states with bounded observables (`refr_low`). The noise varies along `e` and along the part of `x` that is orthogonal to `e`. The
length `|u + ν ξ|` is almost constant, so the pair is an affine function of these two coordinates up to a small error (`alg`).
-/

open MeasureTheory Measure Real ProbabilityTheory Metric
open scoped RealInnerProductSpace ENNReal

namespace RTS.ObsRefr

open Sampler NoisyStep StepNoise StepMoments StepDrift CoordStep ObsState ObsNoise ObsFrame ObsKick

/-- An affine map times a factor that is almost constant. -/
theorem alg {A B k₁ k₂ k₃ ρ L C : ℝ} {g : ℝ × ℝ → ℝ} (hρ : 0 ≤ ρ) (g0 : ∀ z, ‖z‖ ≤ ρ → 0 ≤ g z ∧ g z ≤ 1) (hA : |A| ≤ C)
    (hB : |B| ≤ C) (h1 : ∀ z, ‖z‖ ≤ ρ → |g z * k₁ - 1| ≤ 1 / 8) (h2 : ∀ z, ‖z‖ ≤ ρ → |g z * k₂ - 1| ≤ 1 / 8)
    (h3 : ∀ z, ‖z‖ ≤ ρ → |g z * k₃| ≤ 1 / 8) (hL : ∀ z z', ‖z‖ ≤ ρ → ‖z'‖ ≤ ρ → |g z - g z'| ≤ L * ‖z - z'‖)
    (hk : L * (C + (|k₁| + |k₂| + |k₃|) * ρ) ≤ 1 / 4) :
    (∀ z : ℝ × ℝ, z = 0 → ‖((g z * (A + k₁ * z.1 + k₃ * z.2), g z * (B + k₂ * z.2)) : ℝ × ℝ)‖ ≤ C) ∧ ∀ z z' : ℝ × ℝ, ‖z‖ ≤ ρ → ‖z'‖ ≤ ρ →
      ‖((g z * (A + k₁ * z.1 + k₃ * z.2), g z * (B + k₂ * z.2)) : ℝ × ℝ) - (g z' * (A + k₁ * z'.1 + k₃ * z'.2), g z' * (B + k₂ * z'.2)) -
        (z - z')‖ ≤ 1 / 2 * ‖z - z'‖ := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans hA
  constructor
  · rintro z rfl
    obtain ⟨a, b⟩ := g0 0 (by simpa using hρ)
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · change |g 0 * (A + k₁ * 0 + k₃ * 0)| ≤ C
      rw [mul_zero, mul_zero, add_zero, add_zero, abs_mul, abs_of_nonneg a]
      exact (mul_le_of_le_one_left (abs_nonneg _) b).trans hA
    · change |g 0 * (B + k₂ * 0)| ≤ C
      rw [mul_zero, add_zero, abs_mul, abs_of_nonneg a]
      exact (mul_le_of_le_one_left (abs_nonneg _) b).trans hB
  · intro z z' hz hz'
    have n1 : |z.1 - z'.1| ≤ ‖z - z'‖ := norm_fst_le (z - z')
    have n2 : |z.2 - z'.2| ≤ ‖z - z'‖ := norm_snd_le (z - z')
    have n3 : |z'.1| ≤ ρ := (norm_fst_le z').trans hz'
    have n4 : |z'.2| ≤ ρ := (norm_snd_le z').trans hz'
    have g1 := hL z z' hz hz'
    have Δ1 := norm_nonneg (z - z')
    obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = ‖z - z'‖ := ⟨_, rfl⟩
    rw [← hΔ] at n1 n2 g1 Δ1 ⊢
    have q : |g z - g z'| * (C + (|k₁| + |k₂| + |k₃|) * ρ) ≤ 1 / 4 * Δ := by
      calc _ ≤ L * Δ * (C + (|k₁| + |k₂| + |k₃|) * ρ) := mul_le_mul_of_nonneg_right g1 (by positivity)
        _ = L * (C + (|k₁| + |k₂| + |k₃|) * ρ) * Δ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hk Δ1
    have m1 := mul_le_mul (h1 z hz) n1 (abs_nonneg _) (by norm_num)
    have m2 := mul_le_mul (h2 z hz) n2 (abs_nonneg _) (by norm_num)
    have m3 := mul_le_mul (h3 z hz) n2 (abs_nonneg _) (by norm_num)
    have a1 : |k₁ * z'.1| ≤ |k₁| * ρ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left n3 (abs_nonneg _)
    have a2 : |k₂ * z'.2| ≤ |k₂| * ρ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left n4 (abs_nonneg _)
    have a3 : |k₃ * z'.2| ≤ |k₃| * ρ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left n4 (abs_nonneg _)
    have b1 : 0 ≤ |k₁| * ρ := by positivity
    have b2 : 0 ≤ |k₂| * ρ := by positivity
    have b3 : 0 ≤ |k₃| * ρ := by positivity
    have w1 : |A + k₁ * z'.1 + k₃ * z'.2| ≤ C + (|k₁| + |k₂| + |k₃|) * ρ := by
      have := abs_add_three A (k₁ * z'.1) (k₃ * z'.2)
      linarith
    have w2 : |B + k₂ * z'.2| ≤ C + (|k₁| + |k₂| + |k₃|) * ρ := by
      have := abs_add_le B (k₂ * z'.2)
      linarith
    have c1 := mul_le_mul_of_nonneg_left w1 (abs_nonneg (g z - g z'))
    have c2 := mul_le_mul_of_nonneg_left w2 (abs_nonneg (g z - g z'))
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · change |g z * (A + k₁ * z.1 + k₃ * z.2) - g z' * (A + k₁ * z'.1 + k₃ * z'.2) - (z.1 - z'.1)| ≤ _
      rw [show g z * (A + k₁ * z.1 + k₃ * z.2) - g z' * (A + k₁ * z'.1 + k₃ * z'.2) - (z.1 - z'.1) =
        (g z * k₁ - 1) * (z.1 - z'.1) + g z * k₃ * (z.2 - z'.2) + (g z - g z') * (A + k₁ * z'.1 + k₃ * z'.2) by ring]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul, abs_mul (g z * k₃), abs_mul (g z - g z')]
      linarith
    · change |g z * (B + k₂ * z.2) - g z' * (B + k₂ * z'.2) - (z.2 - z'.2)| ≤ _
      rw [show g z * (B + k₂ * z.2) - g z' * (B + k₂ * z'.2) - (z.2 - z'.2) =
        (g z * k₂ - 1) * (z.2 - z'.2) + (g z - g z') * (B + k₂ * z'.2) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul (g z - g z')]
      linarith

/-- The squared length after the refresh as a function of two coordinates of the noise. -/
noncomputable def ll (d ν q₀ v₁ v₂ S₀ i₁ i₂ : ℝ) (z : ℝ × ℝ) : ℝ :=
  1 + 2 * ν * (q₀ + z.1 * i₁ * v₁ + z.2 * i₂ * v₂) + ν ^ 2 * (d ^ 2 + S₀ + (z.1 * i₁) ^ 2 + (z.2 * i₂) ^ 2)

/-- It is almost constant. -/
theorem ll_close {T d ν N₀ M₀ ρ q₀ v₁ v₂ S₀ i₁ i₂ : ℝ} (hd : 1 ≤ d) (ν0 : 0 ≤ ν) (hν : ν * d ≤ N₀) (hρ : 0 ≤ ρ) (i10 : 0 ≤ i₁) (i20 : 0 ≤ i₂)
    (hq : |q₀| ≤ M₀) (hv1 : |v₁| ≤ 1) (hv2 : |v₂| ≤ 1) (hS : |S₀| ≤ d * M₀) :
    (∀ z, ‖z‖ ≤ ρ → |ll d ν q₀ v₁ v₂ S₀ i₁ i₂ z - (1 + T)| ≤ |ν ^ 2 * d ^ 2 - T| +
      (2 * N₀ * (M₀ + ρ * i₁ + ρ * i₂) + N₀ ^ 2 * (M₀ + (ρ * i₁) ^ 2 + (ρ * i₂) ^ 2)) / d) ∧
    ∀ z z', ‖z‖ ≤ ρ → ‖z'‖ ≤ ρ → |ll d ν q₀ v₁ v₂ S₀ i₁ i₂ z - ll d ν q₀ v₁ v₂ S₀ i₁ i₂ z'| ≤
      (2 * N₀ * (i₁ + i₂) + N₀ ^ 2 * (2 * ρ * i₁ ^ 2 + 2 * ρ * i₂ ^ 2)) / d * ‖z - z'‖ := by
  have d0 : 0 < d := by linarith
  have N0 : 0 ≤ N₀ := (by positivity : 0 ≤ ν * d).trans hν
  have M0 : 0 ≤ M₀ := (abs_nonneg _).trans hq
  have ν1 : ν ≤ N₀ / d := by rwa [le_div_iff₀ d0]
  have ν2 : ν ^ 2 * d ≤ N₀ ^ 2 / d := by
    rw [le_div_iff₀ d0]
    calc ν ^ 2 * d * d = (ν * d) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hν 2
  have ν3 : ν ^ 2 ≤ N₀ ^ 2 / d := (le_mul_of_one_le_right (by positivity) hd).trans ν2
  have co : ∀ z : ℝ × ℝ, ‖z‖ ≤ ρ → |z.1| ≤ ρ ∧ |z.2| ≤ ρ := fun z hz => ⟨(norm_fst_le z).trans hz, (norm_snd_le z).trans hz⟩
  constructor
  · intro z hz
    obtain ⟨z1, z2⟩ := co z hz
    have e : ll d ν q₀ v₁ v₂ S₀ i₁ i₂ z - (1 + T) = (ν ^ 2 * d ^ 2 - T) + (2 * ν * (q₀ + z.1 * i₁ * v₁ + z.2 * i₂ * v₂) +
        ν ^ 2 * (S₀ + (z.1 * i₁) ^ 2 + (z.2 * i₂) ^ 2)) := by unfold ll; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans ?_))
    have t1 : |z.1 * i₁ * v₁| ≤ ρ * i₁ := by
      rw [abs_mul, abs_mul, abs_of_nonneg i10]
      exact (mul_le_of_le_one_right (by positivity) hv1).trans (mul_le_mul_of_nonneg_right z1 i10)
    have t2 : |z.2 * i₂ * v₂| ≤ ρ * i₂ := by
      rw [abs_mul, abs_mul, abs_of_nonneg i20]
      exact (mul_le_of_le_one_right (by positivity) hv2).trans (mul_le_mul_of_nonneg_right z2 i20)
    have t3 : |q₀ + z.1 * i₁ * v₁ + z.2 * i₂ * v₂| ≤ M₀ + ρ * i₁ + ρ * i₂ := (abs_add_three _ _ _).trans (by linarith)
    have t4 : (z.1 * i₁) ^ 2 ≤ (ρ * i₁) ^ 2 := by
      rw [← sq_abs, abs_mul, abs_of_nonneg i10]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right z1 i10) 2
    have t5 : (z.2 * i₂) ^ 2 ≤ (ρ * i₂) ^ 2 := by
      rw [← sq_abs, abs_mul, abs_of_nonneg i20]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right z2 i20) 2
    have s1 : |2 * ν * (q₀ + z.1 * i₁ * v₁ + z.2 * i₂ * v₂)| ≤ 2 * (N₀ / d) * (M₀ + ρ * i₁ + ρ * i₂) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ν)]
      exact mul_le_mul (by linarith) t3 (abs_nonneg _) (by positivity)
    have s2 : |ν ^ 2 * (S₀ + (z.1 * i₁) ^ 2 + (z.2 * i₂) ^ 2)| ≤ N₀ ^ 2 / d * (M₀ + (ρ * i₁) ^ 2 + (ρ * i₂) ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ν ^ 2)]
      have a1 : |S₀ + (z.1 * i₁) ^ 2 + (z.2 * i₂) ^ 2| ≤ d * M₀ + ((ρ * i₁) ^ 2 + (ρ * i₂) ^ 2) := by
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_of_nonneg (sq_nonneg (z.1 * i₁)), abs_of_nonneg (sq_nonneg (z.2 * i₂))]; linarith
      calc _ ≤ ν ^ 2 * (d * M₀ + ((ρ * i₁) ^ 2 + (ρ * i₂) ^ 2)) := mul_le_mul_of_nonneg_left a1 (by positivity)
        _ = ν ^ 2 * d * M₀ + ν ^ 2 * ((ρ * i₁) ^ 2 + (ρ * i₂) ^ 2) := by ring
        _ ≤ N₀ ^ 2 / d * M₀ + N₀ ^ 2 / d * ((ρ * i₁) ^ 2 + (ρ * i₂) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_right ν2 M0) (mul_le_mul_of_nonneg_right ν3 (by positivity))
        _ = _ := by ring
    refine (add_le_add s1 s2).trans (le_of_eq ?_)
    ring
  · intro z z' hz hz'
    obtain ⟨z1, z2⟩ := co z hz
    obtain ⟨z3, z4⟩ := co z' hz'
    have n1 : |z.1 - z'.1| ≤ ‖z - z'‖ := norm_fst_le (z - z')
    have n2 : |z.2 - z'.2| ≤ ‖z - z'‖ := norm_snd_le (z - z')
    have Δ1 := norm_nonneg (z - z')
    obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = ‖z - z'‖ := ⟨_, rfl⟩
    rw [← hΔ] at n1 n2 Δ1 ⊢
    have e : ll d ν q₀ v₁ v₂ S₀ i₁ i₂ z - ll d ν q₀ v₁ v₂ S₀ i₁ i₂ z' = 2 * ν * (v₁ * i₁ * (z.1 - z'.1) + v₂ * i₂ * (z.2 - z'.2)) +
        ν ^ 2 * (i₁ ^ 2 * (z.1 + z'.1) * (z.1 - z'.1) + i₂ ^ 2 * (z.2 + z'.2) * (z.2 - z'.2)) := by unfold ll; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have t1 : |v₁ * i₁ * (z.1 - z'.1) + v₂ * i₂ * (z.2 - z'.2)| ≤ (i₁ + i₂) * Δ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg i10, abs_of_nonneg i20]
      have := mul_le_mul (mul_le_of_le_one_left i10 hv1) n1 (abs_nonneg _) i10
      have := mul_le_mul (mul_le_of_le_one_left i20 hv2) n2 (abs_nonneg _) i20
      linarith
    have t2 : |i₁ ^ 2 * (z.1 + z'.1) * (z.1 - z'.1) + i₂ ^ 2 * (z.2 + z'.2) * (z.2 - z'.2)| ≤ (2 * ρ * i₁ ^ 2 + 2 * ρ * i₂ ^ 2) * Δ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg i₁), abs_of_nonneg (sq_nonneg i₂)]
      have a1 : |z.1 + z'.1| ≤ 2 * ρ := (abs_add_le _ _).trans (by linarith)
      have a2 : |z.2 + z'.2| ≤ 2 * ρ := (abs_add_le _ _).trans (by linarith)
      have := mul_le_mul (mul_le_mul_of_nonneg_left a1 (sq_nonneg i₁)) n1 (abs_nonneg _) (by positivity)
      have := mul_le_mul (mul_le_mul_of_nonneg_left a2 (sq_nonneg i₂)) n2 (abs_nonneg _) (by positivity)
      linarith
    have s1 : |2 * ν * (v₁ * i₁ * (z.1 - z'.1) + v₂ * i₂ * (z.2 - z'.2))| ≤ 2 * (N₀ / d) * ((i₁ + i₂) * Δ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ν)]
      exact mul_le_mul (by linarith) t1 (abs_nonneg _) (by positivity)
    have s2 : |ν ^ 2 * (i₁ ^ 2 * (z.1 + z'.1) * (z.1 - z'.1) + i₂ ^ 2 * (z.2 + z'.2) * (z.2 - z'.2))| ≤
        N₀ ^ 2 / d * ((2 * ρ * i₁ ^ 2 + 2 * ρ * i₂ ^ 2) * Δ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ν ^ 2)]
      exact mul_le_mul ν3 t2 (abs_nonneg _) (by positivity)
    refine (add_le_add s1 s2).trans (le_of_eq ?_)
    ring

/-- The inverse root is a contraction above one. -/
theorem inv_sqrt {l l' : ℝ} (h : 1 ≤ l) (h' : 1 ≤ l') : |(√l)⁻¹ - (√l')⁻¹| ≤ |l - l'| := by
  have a : 1 ≤ √l := one_le_sqrt.mpr h
  have b : 1 ≤ √l' := one_le_sqrt.mpr h'
  have a2 : √l ^ 2 = l := sq_sqrt (by linarith)
  have b2 : √l' ^ 2 = l' := sq_sqrt (by linarith)
  have e : (√l)⁻¹ - (√l')⁻¹ = (√l' - √l) / (√l * √l') := by field_simp
  have f : |l - l'| = |√l' - √l| * (√l + √l') := by
    rw [← abs_of_pos (by linarith : 0 < √l + √l'), ← abs_mul, abs_sub_comm l]
    congr 1; linear_combination a2 - b2
  rw [e, abs_div, abs_of_pos (by positivity : 0 < √l * √l'), f]
  refine (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le a b)).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))

/-- The limits of the two slopes. -/
theorem slopes {T R : ℝ} (hT : 0 < T) (hR : 0 < R) : ∃ η : ℝ, 0 < η ∧ ∀ l M W : ℝ, |l - (1 + T)| ≤ η → |M - T| ≤ η → |W - R| ≤ η →
    |(√l)⁻¹ * (√M * √W * (√(1 + T) / (√T * √R))) - 1| ≤ 1 / 8 ∧ |(√l)⁻¹ * (√M * (√(1 + T) / √T)) - 1| ≤ 1 / 8 := by
  have s0 : √(1 + T) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
  have t0 : √T ≠ 0 := (sqrt_pos.mpr hT).ne'
  have r0 : √R ≠ 0 := (sqrt_pos.mpr hR).ne'
  have c1 : ContinuousAt (fun p : ℝ × ℝ × ℝ => (√p.1)⁻¹ * (√p.2.1 * √p.2.2 * (√(1 + T) / (√T * √R)))) (1 + T, T, R) := by
    have a : Continuous fun p : ℝ × ℝ × ℝ => √p.2.1 * √p.2.2 := by fun_prop
    exact ContinuousAt.mul (ContinuousAt.inv₀ (by fun_prop) s0) (a.mul_const _).continuousAt
  have c2 : ContinuousAt (fun p : ℝ × ℝ × ℝ => (√p.1)⁻¹ * (√p.2.1 * (√(1 + T) / √T))) (1 + T, T, R) := by
    have a : Continuous fun p : ℝ × ℝ × ℝ => √p.2.1 := by fun_prop
    exact ContinuousAt.mul (ContinuousAt.inv₀ (by fun_prop) s0) (a.mul_const _).continuousAt
  obtain ⟨η₁, h1, H1⟩ := Metric.continuousAt_iff.mp c1 (1 / 8) (by norm_num)
  obtain ⟨η₂, h2, H2⟩ := Metric.continuousAt_iff.mp c2 (1 / 8) (by norm_num)
  refine ⟨min η₁ η₂ / 2, by positivity, fun l M W hl hM hW => ?_⟩
  have m0 : 0 < min η₁ η₂ := lt_min h1 h2
  have D : dist ((l, M, W) : ℝ × ℝ × ℝ) (1 + T, T, R) < min η₁ η₂ := by
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [Real.dist_eq]
    exact lt_of_le_of_lt (max_le hl (max_le hM hW)) (by linarith)
  have a1 := H1 (D.trans_le (min_le_left _ _))
  have a2 := H2 (D.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at a1 a2
  have e1 : (√(1 + T))⁻¹ * (√T * √R * (√(1 + T) / (√T * √R))) = 1 := by field_simp
  have e2 : (√(1 + T))⁻¹ * (√T * (√(1 + T) / √T)) = 1 := by field_simp
  simp only [e1, e2] at a1 a2
  exact ⟨a1.le, a2.le⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The partial refresh. -/
noncomputable def rf (ν : ℝ) (s : E × Dir E) (ξ : E) : E × Dir E := (s.1, nrm s.2 ((s.2 : E) + ν • ξ))

theorem rf_vel {d R ν : ℝ} {e : E} {s : E × Dir E} {ξ : E} (h : 0 < ‖(s.2 : E) + ν • ξ‖) : (yy d R e (rf ν s ξ)).1 =
    (‖(s.2 : E) + ν • ξ‖⁻¹ * (d * ⟪s.1, (s.2 : E)⟫ + ν * d * ⟪s.1, ξ⟫), ‖(s.2 : E) + ν • ξ‖⁻¹ * (d * ⟪e, (s.2 : E)⟫ + ν * d * ⟪e, ξ⟫)) := by
  change (d * ⟪s.1, (nrm s.2 ((s.2 : E) + ν • ξ) : E)⟫, d * ⟪e, (nrm s.2 ((s.2 : E) + ν • ξ) : E)⟫) = _
  rw [nrm_coe (norm_pos_iff.mp h)]
  simp only [inner_smul_right, inner_add_right]
  exact Prod.ext (by ring) (by ring)

theorem rf_pos {d R ν : ℝ} {e : E} {s : E × Dir E} {ξ : E} : (yy d R e (rf ν s ξ)).2 = (yy d R e s).2 := rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem rf_meas (ν : ℝ) : Measurable fun p : (E × Dir E) × E => rf ν p.1 p.2 := by
  have m : Measurable fun p : (E × Dir E) × E => ((p.1.2, (p.1.2 : E) + ν • p.2) : Dir E × E) :=
    (measurable_snd.comp measurable_fst).prodMk
      ((measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)).add (measurable_snd.const_smul ν))
  exact (measurable_fst.comp measurable_fst).prodMk (StepMoments.measurable_nrm.comp m)

/-- One noise of the two. -/
theorem map_one {Y : Type*} [MeasurableSpace Y] {F : E → Y} (mF : Measurable F) :
    (NL E).map (fun ω => F ω.1) = (stdGaussian E).map F := by
  have := Measure.map_map (μ := NL E) mF (measurable_fst : Measurable (Prod.fst : E × E → E))
  rw [NL, Measure.map_fst_prod, measure_univ, one_smul] at this
  exact this.symm

set_option maxHeartbeats 1000000 in
/-- **The law of the velocity pair after a partial refresh** has a density that is bounded below on every ball. -/
theorem refr_low {T R : ℝ} (hT : 0 < T) (hR : 0 < R) (C Λ : ℝ) : ∃ m D₀ δ : ℝ, 0 < m ∧ 0 < δ ∧ ∀ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {h σ : ℝ} (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d →
      |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ e : E, ‖e‖ = 1 → ∀ s : E × Dir E, ‖yy d R e s‖ ≤ C →
        ENNReal.ofReal m • (volume : Measure (ℝ × ℝ)).restrict (closedBall 0 Λ) ≤ (stdGaussian E).map fun ξ => (yy d R e (rf ν s ξ)).1 := by
  obtain ⟨η, η0, Hη⟩ := slopes hT hR
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = √T * √R / √(1 + T) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = √T / √(1 + T) := ⟨_, rfl⟩
  have s0 : 0 < √(1 + T) := sqrt_pos.mpr (by linarith)
  have t0 : 0 < √T := sqrt_pos.mpr hT
  have r0 : 0 < √R := sqrt_pos.mpr hR
  have c10 : 0 < c₁ := by rw [hc₁]; positivity
  have c20 : 0 < c₂ := by rw [hc₂]; positivity
  obtain ⟨i₁, hi₁⟩ : ∃ i, i = c₁⁻¹ := ⟨_, rfl⟩
  obtain ⟨i₂, hi₂⟩ : ∃ i, i = c₂⁻¹ := ⟨_, rfl⟩
  have i10 : 0 < i₁ := by rw [hi₁]; positivity
  have i20 : 0 < i₂ := by rw [hi₂]; positivity
  have i1e : i₁ = √(1 + T) / (√T * √R) := by rw [hi₁, hc₁, inv_div]
  have i2e : i₂ = √(1 + T) / √T := by rw [hi₂, hc₂, inv_div]
  obtain ⟨C', hC'⟩ : ∃ C', C' = |C| := ⟨_, rfl⟩
  have C0 : 0 ≤ C' := by rw [hC']; exact abs_nonneg C
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 * (C' + |Λ|) := ⟨_, rfl⟩
  have ρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, N₀ = √(T + 1) := ⟨_, rfl⟩
  have N0 : 0 ≤ N₀ := by rw [hN₀]; exact sqrt_nonneg _
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, M₀ = 2628 := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = 2 * N₀ * (M₀ + ρ * i₁ + ρ * i₂) + N₀ ^ 2 * (M₀ + (ρ * i₁) ^ 2 + (ρ * i₂) ^ 2) := ⟨_, rfl⟩
  have K10 : 0 ≤ K₁ := by rw [hK₁, hM₀]; positivity
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = 2 * N₀ * (i₁ + i₂) + N₀ ^ 2 * (2 * ρ * i₁ ^ 2 + 2 * ρ * i₂ ^ 2) := ⟨_, rfl⟩
  have K20 : 0 ≤ K₂ := by rw [hK₂]; positivity
  obtain ⟨K₃, hK₃⟩ : ∃ K₃, K₃ = C' + (N₀ * √(R + 1) * i₁ + N₀ * i₂ + 1 / 8) * ρ := ⟨_, rfl⟩
  have K30 : 0 ≤ K₃ := by rw [hK₃]; positivity
  obtain ⟨η', hη'⟩ : ∃ η', η' = min η (min T 1) := ⟨_, rfl⟩
  have η'0 : 0 < η' := by rw [hη']; exact lt_min η0 (lt_min hT one_pos)
  have e1 : η' ≤ η := by rw [hη']; exact min_le_left _ _
  have e2 : η' ≤ T := by rw [hη']; exact (min_le_right _ _).trans (min_le_left _ _)
  have e3 : η' ≤ 1 := by rw [hη']; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨m, m0, hm⟩ := gg_low c10.ne' c20.ne' ρ
  refine ⟨m / 8, max 1 (max (2 * K₁ / η') (max (4 * K₂ * K₃) (max ((2 * C' + C' ^ 2) / η') (8 * N₀ * C' * i₂)))), η' / 2, by positivity,
    by positivity, ?_⟩
  intro E _ _ _ _ _ h σ d κ ν P hd hν e he s hs
  have d1 : 1 ≤ d := (le_max_left _ _).trans hd
  have hd := (le_max_right _ _).trans hd
  have d2 := (le_max_left _ _).trans hd
  have hd := (le_max_right _ _).trans hd
  have d3 := (le_max_left _ _).trans hd
  have hd := (le_max_right _ _).trans hd
  have d4 := (le_max_left _ _).trans hd
  have d5 := (le_max_right _ _).trans hd
  have d0 : 0 < d := by linarith
  rw [div_le_iff₀ η'0] at d2 d4
  have hE : 2 ≤ Module.finrank ℝ E := by have := P.h16; omega
  have ν0 : 0 ≤ ν := P.hν
  obtain ⟨b1, b2, b3, b4⟩ := yy_bound d0 (hs.trans ((le_abs_self C).trans hC'.symm.le))
  obtain ⟨n, hn, en, hX⟩ := exists_normal hE s.1 (⟨e, by simpa using he⟩ : Dir E)
  change ⟪e, n⟫ = 0 at en
  change s.1 = ⟪s.1, e⟫ • e + √(‖s.1‖ ^ 2 - ⟪s.1, e⟫ ^ 2) • n at hX
  obtain ⟨W, hW⟩ : ∃ W, W = ‖s.1‖ ^ 2 - ⟪s.1, e⟫ ^ 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ⟪s.1, e⟫ := ⟨_, rfl⟩
  rw [← hW, ← ht] at hX
  rw [real_inner_comm, ← ht] at b4
  have ne : ⟪n, e⟫ = 0 := by rw [real_inner_comm]; exact en
  have nn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have ee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have bt : |t| ≤ C' / d := by rw [le_div_iff₀ d0]; rwa [abs_mul, abs_of_pos d0, mul_comm] at b4
  have bR : |‖s.1‖ ^ 2 - R| ≤ 2 * C' / d := by rw [le_div_iff₀ d0]; rwa [abs_mul, abs_of_pos d0, mul_comm] at b3
  have bW : |W - R| ≤ η' := by
    have a1 : t ^ 2 ≤ C' ^ 2 / d := by
      rw [← sq_abs]
      calc |t| ^ 2 ≤ (C' / d) * (C' / d) := by rw [sq]; exact mul_le_mul bt bt (abs_nonneg _) (by positivity)
        _ ≤ (C' / d) * C' := mul_le_mul_of_nonneg_left (div_le_self C0 d1) (by positivity)
        _ = _ := by ring
    have a2 : (2 * C' + C' ^ 2) / d ≤ η' := by rw [div_le_iff₀ d0]; linarith
    rw [hW, ← ht, show ‖s.1‖ ^ 2 - t ^ 2 - R = (‖s.1‖ ^ 2 - R) - t ^ 2 by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg t)]
    calc _ ≤ 2 * C' / d + C' ^ 2 / d := add_le_add bR a1
      _ = (2 * C' + C' ^ 2) / d := by ring
      _ ≤ _ := a2
  have W1 : √W ≤ √(R + 1) := sqrt_le_sqrt (by linarith [(abs_le.mp bW).2])
  obtain ⟨M, hM⟩ : ∃ M, M = ν ^ 2 * d ^ 2 := ⟨_, rfl⟩
  rw [← hM] at hν
  have sM : √M = ν * d := by rw [hM, ← mul_pow, sqrt_sq (by positivity)]
  have νN : ν * d ≤ N₀ := by rw [← sM, hN₀]; exact sqrt_le_sqrt (by linarith [(abs_le.mp hν).2])
  have hvu : ‖(s.2 : E)‖ = 1 := unit_dir s.2
  have v1 : |⟪(s.2 : E), n⟫| ≤ 1 := by have := abs_real_inner_le_norm (s.2 : E) n; rwa [hvu, hn, one_mul] at this
  have v2 : |⟪(s.2 : E), e⟫| ≤ 1 := by have := abs_real_inner_le_norm (s.2 : E) e; rwa [hvu, he, one_mul] at this
  have G := good (P := NL E) Finset.univ (sc_meas d (s.2 : E) n e) (fun i _ => sc_exp P (unit_dir s.2) hn he i) (t := 36) (t_ok (by simp))
  have mf0 : Measurable fun ξ : E => (yy d R e (rf ν s ξ)).1 :=
    measurable_fst.comp ((yy_meas d R e).comp ((rf_meas ν).comp measurable_prodMk_left))
  have mF : Measurable fun ω : E × E => (yy d R e (rf ν s ω.1)).1 := mf0.comp measurable_fst
  have mG : MeasurableSet {ω : E × E | ∀ i ∈ Finset.univ, |sc d (s.2 : E) n e i ω| ≤ 36} := by
    have : {ω : E × E | ∀ i ∈ Finset.univ, |sc d (s.2 : E) n e i ω| ≤ 36} = ⋂ i, {ω | |sc d (s.2 : E) n e i ω| ≤ 36} := by ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_le (sc_meas d (s.2 : E) n e i).abs measurable_const
  rw [← map_one mf0]
  refine Measure.le_iff.mpr fun A mA => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply mA, Measure.map_apply mF mA]
  have key := spread (N₂ := stdGaussian E) hn he ne c10.ne' c20.ne' (ρ := ρ) (Λ := Λ) m0 hm mF MeasurableSet.univ mG G
    (fun p hp => by
      have hp' : ∀ i, |sc d (s.2 : E) n e i p| ≤ 36 := fun i => hp i (Finset.mem_univ i)
      obtain ⟨ζ, ζ'⟩ := p
      have p1 : |⟪(s.2 : E), ζ⟫| ≤ 36 := hp' 0
      have p2 : |⟪n, ζ⟫| ≤ 36 := hp' 1
      have p3 : |⟪e, ζ⟫| ≤ 36 := hp' 2
      have p4 : |Yn d ζ| ≤ 36 := hp' 3
      obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ = ⟪(s.2 : E), ζ⟫ - ⟪n, ζ⟫ * ⟪(s.2 : E), n⟫ - ⟪e, ζ⟫ * ⟪(s.2 : E), e⟫ := ⟨_, rfl⟩
      obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = d * Yn d ζ - ⟪n, ζ⟫ ^ 2 - ⟪e, ζ⟫ ^ 2 := ⟨_, rfl⟩
      have bq : |q₀| ≤ M₀ := by
        have a1 := mul_le_mul p2 v1 (abs_nonneg _) (by norm_num)
        have a2 := mul_le_mul p3 v2 (abs_nonneg _) (by norm_num)
        rw [← abs_mul] at a1 a2
        rw [hq₀, hM₀]
        refine (abs_sub _ _).trans ?_
        have := abs_sub ⟪(s.2 : E), ζ⟫ (⟪n, ζ⟫ * ⟪(s.2 : E), n⟫)
        linarith
      have bS : |S₀| ≤ d * M₀ := by
        have a1 : ⟪n, ζ⟫ ^ 2 ≤ 36 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) p2 2
        have a2 : ⟪e, ζ⟫ ^ 2 ≤ 36 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) p3 2
        have a3 : |d * Yn d ζ| ≤ d * 36 := by rw [abs_mul, abs_of_pos d0]; exact mul_le_mul_of_nonneg_left p4 d0.le
        rw [hS₀, hM₀]
        refine (abs_sub _ _).trans ?_
        have := abs_sub (d * Yn d ζ) (⟪n, ζ⟫ ^ 2)
        rw [abs_of_nonneg (sq_nonneg ⟪n, ζ⟫)] at this
        rw [abs_of_nonneg (sq_nonneg ⟪e, ζ⟫)]
        linarith
      obtain ⟨g1, g2⟩ := ll_close (T := T) d1 ν0 νN ρ0 i10.le i20.le bq v1 v2 bS
      obtain ⟨l, hl⟩ : ∃ l, l = ll d ν q₀ ⟪(s.2 : E), n⟫ ⟪(s.2 : E), e⟫ S₀ i₁ i₂ := ⟨_, rfl⟩
      rw [← hl, ← hK₁, ← hM] at g1
      rw [← hl, ← hK₂] at g2
      have g3 : ∀ z, ‖z‖ ≤ ρ → |l z - (1 + T)| ≤ η' := fun z hz => by
        have : K₁ / d ≤ η' / 2 := by rw [div_le_iff₀ d0]; linarith
        linarith [g1 z hz]
      have g4 : ∀ z, ‖z‖ ≤ ρ → 1 ≤ l z := fun z hz => by linarith [(abs_le.mp (g3 z hz)).1]
      -- the vector after the refresh
      have y1 : ∀ z, ⟪n, comb n e c₁ c₂ ζ z⟫ = z.1 * i₁ := fun z => by
        simp only [comb, inner_add_right, inner_sub_right, inner_smul_right, nn, ne, hi₁]; ring
      have y2 : ∀ z, ⟪e, comb n e c₁ c₂ ζ z⟫ = z.2 * i₂ := fun z => by
        simp only [comb, inner_add_right, inner_sub_right, inner_smul_right, ee, en, hi₂]; ring
      have y3 : ∀ z, ⟪(s.2 : E), comb n e c₁ c₂ ζ z⟫ = q₀ + z.1 * i₁ * ⟪(s.2 : E), n⟫ + z.2 * i₂ * ⟪(s.2 : E), e⟫ := fun z => by
        simp only [comb, inner_add_right, inner_sub_right, inner_smul_right, hq₀, hi₁, hi₂]; ring
      have y4 : ∀ z, ‖comb n e c₁ c₂ ζ z‖ ^ 2 = d ^ 2 + S₀ + (z.1 * i₁) ^ 2 + (z.2 * i₂) ^ 2 := fun z => by
        have a : ‖ζ‖ ^ 2 = d ^ 2 + d * Yn d ζ := by unfold Yn; field_simp; ring
        have b : ‖comb n e c₁ c₂ ζ z‖ ^ 2 = ‖ζ‖ ^ 2 - ⟪n, ζ⟫ ^ 2 - ⟪e, ζ⟫ ^ 2 + (z.1 * i₁) ^ 2 + (z.2 * i₂) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          simp only [comb, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right, nn,
            ee, en, ne, real_inner_comm n ζ, real_inner_comm e ζ, hi₁, hi₂]
          ring
        rw [b, a, hS₀]; ring
      have y5 : ∀ z, ‖(s.2 : E) + ν • comb n e c₁ c₂ ζ z‖ ^ 2 = l z := fun z => by
        rw [norm_add_sq_real, hvu, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, y3, y4, hl]; unfold ll; ring
      have y6 : ∀ z, ‖z‖ ≤ ρ → ‖(s.2 : E) + ν • comb n e c₁ c₂ ζ z‖ = √(l z) := fun z _ => by
        rw [← y5, sqrt_sq (norm_nonneg _)]
      have y7 : ∀ z, ⟪s.1, comb n e c₁ c₂ ζ z⟫ = t * (z.2 * i₂) + √W * (z.1 * i₁) := fun z => by
        conv_lhs => rw [hX]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, y1, y2]
      have y8 : ∀ z, ‖z‖ ≤ ρ → (yy d R e (rf ν s (comb n e c₁ c₂ ζ z))).1 =
          ((√(l z))⁻¹ * (d * ⟪s.1, (s.2 : E)⟫ + √M * √W * i₁ * z.1 + √M * t * i₂ * z.2),
            (√(l z))⁻¹ * (d * ⟪e, (s.2 : E)⟫ + √M * i₂ * z.2)) := fun z hz => by
        have p0 : 0 < √(l z) := sqrt_pos.mpr (by linarith [g4 z hz])
        rw [rf_vel (by rw [y6 z hz]; exact p0), y6 z hz, y7, y2, sM]
        refine Prod.ext ?_ ?_ <;> (simp only; ring)
      have sl := fun z hz => Hη (l z) M W ((g3 z hz).trans e1) (hν.trans (by linarith)) (bW.trans e1)
      have k3 : |√M * t * i₂| ≤ 1 / 8 := by
        rw [abs_mul, abs_mul, sM, abs_of_nonneg (by positivity : 0 ≤ ν * d), abs_of_pos i20]
        calc ν * d * |t| * i₂ ≤ N₀ * (C' / d) * i₂ := by gcongr
          _ = 8 * N₀ * C' * i₂ / d / 8 := by ring
          _ ≤ _ := by rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 8), div_le_iff₀ d0]; linarith
      have k1 : |√M * √W * i₁| ≤ N₀ * √(R + 1) * i₁ := by
        rw [sM, abs_of_nonneg (by positivity)]; gcongr
      have k2 : |√M * i₂| ≤ N₀ * i₂ := by
        rw [sM, abs_of_nonneg (by positivity)]; gcongr
      have gg0 : ∀ z, ‖z‖ ≤ ρ → 0 ≤ (√(l z))⁻¹ ∧ (√(l z))⁻¹ ≤ 1 := fun z hz =>
        ⟨by positivity, inv_le_one_of_one_le₀ (one_le_sqrt.mpr (g4 z hz))⟩
      obtain ⟨r1, r2⟩ := alg (A := d * ⟪s.1, (s.2 : E)⟫) (B := d * ⟪e, (s.2 : E)⟫) (k₁ := √M * √W * i₁) (k₂ := √M * i₂) (k₃ := √M * t * i₂)
        (L := K₂ / d) (C := C') ρ0 gg0 b1 b2 (fun z hz => by rw [i1e]; exact (sl z hz).1) (fun z hz => by rw [i2e]; exact (sl z hz).2)
        (fun z hz => by
          rw [abs_mul, abs_of_nonneg (gg0 z hz).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (gg0 z hz).2).trans k3)
        (fun z z' hz hz' => (inv_sqrt (g4 z hz) (g4 z' hz')).trans (g2 z z' hz hz'))
        (by
          have a1 : C' + (|√M * √W * i₁| + |√M * i₂| + |√M * t * i₂|) * ρ ≤ K₃ := by
            rw [hK₃]; gcongr
          calc _ ≤ K₂ / d * K₃ := mul_le_mul_of_nonneg_left a1 (by positivity)
            _ = 4 * K₂ * K₃ / d / 4 := by ring
            _ ≤ _ := by rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4), div_le_iff₀ d0]; linarith)
      have z0 : ‖(0 : ℝ × ℝ)‖ ≤ ρ := by rw [norm_zero]; exact ρ0
      refine ⟨fun z _ => Set.mem_univ _, fun z hz z' hz' => ?_, ?_⟩
      · simp only
        rw [y8 z hz, y8 z' hz']
        exact r2 z z' hz hz'
      · simp only
        rw [y8 0 z0]
        refine (add_le_add (r1 0 rfl) (le_abs_self Λ)).trans ?_
        rw [hρ]; linarith) mA
  refine key.trans (measure_mono fun ω hω => hω.1)

end RTS.ObsRefr
