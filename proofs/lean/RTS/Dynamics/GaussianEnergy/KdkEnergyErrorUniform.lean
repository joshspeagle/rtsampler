import RTS.Dynamics.GaussianEnergy.KdkEnergyError
import RTS.Dynamics.GaussianEnergy.SamplerAgainstRotation
import RTS.Dynamics.GaussianEnergy.RapidityStepOnSampler

/-!
# The energy error of KDK steps, uniformly in the start
(paper: `rem:beskos-kdk`(i))

`LargeKdk.uniform_kdk` bounds the scalar form of the energy error. Here the bound is stated for the sampler itself on
`ℝ^D`, `D = n + 1`, with `h_⊥ = ℓ D^{-1/4}`, `K = ⌊ϑ/h_⊥ + 1/2⌋` KDK steps and a start `x₀` that is not parallel to `u₀`.
-/

open Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.RevLKdk

open Sampler GaussianStart RadialStep Trajectory MartsLimit EnergyLaw

/-- `rem:beskos-kdk`(i) as printed, with `q₀ = x₀·u₀`, `m̃₀ = (|x₀|² - q₀² - n)/√(2n)` and `V₀ = (m̃₀ + κ) + i q₀`. -/
theorem uniform {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) : ∃ (C r : ℝ) (D₀ : ℕ), 0 < C ∧ 0 < r ∧
    ∀ (n : ℕ) (z : Phase (Sp n)), D₀ ≤ n + 1 → ‖BeskosSampler.V ℓ n z‖ ≤ r * ((n : ℝ) + 1) ^ (1 / 8 : ℝ) →
      (¬ ∃ c : ℝ, z.1 = c • (z.2 : Sp n)) →
      |LargeKdk.W ℓ ϑ n z - kap ℓ / 2 *
          (((mm z - n) / √(2 * n) - kap ℓ / 2) * (cos (√2 * ϑ) - 1) + qq z * sin (√2 * ϑ))| ≤
        C * (1 + ‖BeskosSampler.V ℓ n z‖) * ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ) := by
  obtain ⟨C, hC, r, hr, t₀, h0, H⟩ := LargeKdk.uniform_kdk hℓ hϑ
  obtain ⟨D₁, h2, hD⟩ := BeskosSampler.large h0
  obtain ⟨N, hN⟩ := eventually_atTop.mp (LargeKdk.steps_pos hℓ hϑ)
  refine ⟨C, r, max D₁ (N + 1), hC, hr, fun n z hn hV hz => ?_⟩
  have n1 : D₁ ≤ n + 1 := (le_max_left _ _).trans hn
  have n2 : N ≤ n := by have := (le_max_right D₁ (N + 1)).trans hn; omega
  have t0 := tt_pos n
  have n0 : 0 < n := by omega
  have pz : 0 < mm z := (AdjStep.mm_pos_iff z).mpr hz
  have h1 := hN n n2
  have c : cod (Sp n) = n := cod_Sp n
  have hs : ⌊ϑ / (ℓ * ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ)) + 1 / 2⌋₊ = steps ℓ ϑ (tt n) - 1 + 1 := by
    rw [Nat.sub_add_cancel h1, steps, BeskosSampler.tt_two]
  have E := LargeKdk.energy_eq_kdk (z := z) hℓ t0 (by rw [nn_tt, c]) (by rw [c]; exact n0) (steps ℓ ϑ (tt n) - 1) pz
  have eW : LargeKdk.W ℓ ϑ n z = LargeKdk.WK ℓ (tt n) (steps ℓ ϑ (tt n) - 1) (BeskosSampler.V ℓ n z) := by
    rw [BeskosSampler.V_eq, ← E, LargeKdk.W, hs, BeskosSampler.hh_tt]
  have eF : kap ℓ / 2 * (((mm z - n) / √(2 * n) - kap ℓ / 2) * (cos (√2 * ϑ) - 1) + qq z * sin (√2 * ϑ)) =
      LargeKdk.FK ℓ ϑ (BeskosSampler.V ℓ n z) := by
    simp only [LargeKdk.FK, BeskosSampler.V]; ring
  have p : 0 < ℓ * tt n ^ 2 := by positivity
  have K1 : |((steps ℓ ϑ (tt n) - 1 : ℕ) : ℝ) * (ℓ * tt n ^ 2) - ϑ| ≤ 2 * (ℓ * tt n ^ 2) := by
    have f : |((steps ℓ ϑ (tt n) : ℕ) : ℝ) * (ℓ * tt n ^ 2) - ϑ| ≤ ℓ * tt n ^ 2 / 2 := floor_steps p hϑ
    rw [Nat.cast_sub h1, Nat.cast_one]
    rw [abs_le] at f ⊢
    constructor <;> nlinarith [f.1, f.2]
  rw [eW, eF, ← BeskosSampler.tt_two]
  exact H (tt n) _ _ t0 (hD n n1) (by rw [div_eq_mul_one_div, BeskosSampler.tt_inv]; exact hV) K1

end RTS.RevLKdk
