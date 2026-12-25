import RTS.HighDim.EnergyVariance.RadialAutocorrelation
import RTS.Bias.Shadow.GaussianEnergyVariance

/-!
# The variance of the energy error at small steps and large dimension (paper: `res:VarW-limit`)

`thm:energy`(i) gives `Var W/(D h_⊥⁴) → D/(36(D-1)) (1 - r_m(√D ϑ))` as the step tends to zero at fixed `D`, and
`LargeVarW.profile` gives the limit `sin²(ϑ/√2)/18` of the right side as `D → ∞`.
-/

open MeasureTheory Real Filter Topology ProbabilityTheory

namespace RTS.LargeVarLimit

open RTS.Sampler RTS.GaussianStart RTS.FlowVarW RTS.LargeFlow RTS.LargeVarW RTS.MartsLimit

/-- `res:VarW-limit`, the limit of the variance: with `K` DKD steps along the arc `√D ϑ`, that is `h = √D ϑ/K` and
`h_⊥ = ϑ/K`, the ratio `Var W/(D h_⊥⁴)` has the limit `D/(36(D-1)) (1 - r_m(√D ϑ))` as `K → ∞` at fixed `D = n + 1 ≥ 2`,
and this limit tends to `sin²(ϑ/√2)/18` as `D → ∞`. -/
theorem variance_limit {ϑ : ℝ} (hϑ : 0 < ϑ) : ∃ g : ℕ → ℝ,
    (∀ n, 1 ≤ n → Tendsto (fun K : ℕ => Var[ShadowEnergy.WK (√(dm (Sp n)) * ϑ / K) K; rho (L0 : Sp n → ℝ)] /
        (dm (Sp n) * (ϑ / K) ^ 4)) atTop (𝓝 (g n))) ∧
      (∀ n, g n = dm (Sp n) / (36 * (dm (Sp n) - 1)) * (1 - rm (Sp n) (√(dm (Sp n)) * ϑ))) ∧
      Tendsto g atTop (𝓝 (1 / 18 * sin (ϑ / √2) ^ 2)) := by
  refine ⟨_, fun n hn => ?_, fun n => rfl, profile hϑ.le⟩
  have hD : 2 ≤ Module.finrank ℝ (Sp n) := by simp; omega
  have N2 := two_le_dm hD
  obtain ⟨d, hd⟩ : ∃ d, d = dm (Sp n) := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; linarith
  have d1 : 0 < d - 1 := by rw [hd]; linarith
  obtain ⟨S, hS⟩ : ∃ S, S = √d * ϑ := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have s2 : √d ^ 2 = d := sq_sqrt d0.le
  obtain ⟨C, C0, H⟩ := ShadowEnergy.energy_error hD S0
  have fin : (Module.finrank ℝ (Sp n) : ℝ) = d := by rw [hd, dm]
  rw [fin] at H
  rw [← hd, ← hS]
  have small : Tendsto (fun K : ℕ => C * d ^ 2 * (ϑ / (K : ℝ)) ^ 2) atTop (𝓝 0) := by
    have := ((tendsto_const_div_atTop_nhds_zero_nat ϑ).pow 2).const_mul (C * d ^ 2)
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun K => norm_nonneg _) ?_ small
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ⌈S⌉₊] with K hK hSK
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h := (H K hK ((Nat.le_ceil S).trans (by exact_mod_cast hSK))).1
  obtain ⟨V, hV⟩ : ∃ V, V = Var[ShadowEnergy.WK (S / K) K; rho (L0 : Sp n → ℝ)] := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = rm (Sp n) S := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = ϑ / (K : ℝ) := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; positivity
  have e1 : (S / K) ^ 4 = d ^ 2 * p ^ 4 := by
    rw [hS, hp, mul_div_assoc, mul_pow, show √d ^ 4 = (√d ^ 2) ^ 2 by ring, s2]
  have e2 : (S / K) ^ 6 = d ^ 3 * p ^ 6 := by
    rw [hS, hp, mul_div_assoc, mul_pow, show √d ^ 6 = (√d ^ 2) ^ 3 by ring, s2]
  rw [← hV, ← hr, e1, e2] at h
  rw [← hV, ← hr, ← hp, norm_eq_abs]
  have e3 : V / (d * p ^ 4) - d / (36 * (d - 1)) * (1 - r) =
      (V - d ^ 2 * p ^ 4 / (36 * (d - 1)) * (1 - r)) / (d * p ^ 4) := by field_simp
  rw [e3, abs_div, abs_of_pos (by positivity : 0 < d * p ^ 4), div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

end RTS.LargeVarLimit
