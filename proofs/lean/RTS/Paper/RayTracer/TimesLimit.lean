import RTS.Langevin.SquareTimes.EveryStationaryLawTimes

/-!
# The autocorrelation times for `D → ∞` and then `h → 0`

This file contains a step of the proof of Proposition 5(ii), and a reader of the statements can skip it.

`all_times` combines the theorems of the archive on the autocorrelation times at a fixed step (`ObsMain.observable_times`, `ObsAll.coordinate_times`) with the
limits `h → 0` of the limit chains (`ObsAll.lim_x`, `ObsCost.lim_e`, `ObsCost.lim_r`). They hold for every refresh factor that is `1 - γ_r h` up to
`(3/2) (γ_r h)²` (`CoordNoisy.Scaled`), so they include the factor `(1 + 2 γ_r h)^{-1/2}` of the paper.
-/

open MeasureTheory Real Matrix

namespace RTS.Paper.RayTracer.PaperRefresh

open Sampler StepMoments StepDrift Existence CoordNoisy LangevinLimit RadiusOscLaw ObsMain ObsCost ObsAll

variable {γn γr : ℝ}

/-- From an autocorrelation time in steps to the time `n h`. -/
theorem in_time {h t t₀ L ε : ℝ} (h0 : 0 < h) (h1 : |t - t₀| ≤ ε / 2 / h) (h2 : |h * t₀ - L| ≤ ε / 2) : |h * t - L| ≤ ε := by
  have b1 : |h * (t - t₀)| ≤ ε / 2 := by
    rw [abs_mul, abs_of_pos h0]
    calc h * |t - t₀| ≤ h * (ε / 2 / h) := mul_le_mul_of_nonneg_left h1 h0.le
      _ = ε / 2 := by field_simp
  have e : h * t - L = h * (t - t₀) + (h * t₀ - L) := by ring
  rw [e]
  linarith [abs_add_le (h * (t - t₀)) (h * t₀ - L)]

/-- **The autocorrelation times for `D → ∞` and then `h → 0`**, under every stationary distribution. The autocorrelations are absolutely summable, and with
`γ = γ_n + γ_r` the integrated autocorrelation times in the time `n h` are close to `2 γ` for `x₁`, to `(1 + γ²)/γ` for `x₁²` and to `γ` for `|x|²`. -/
theorem all_times (hγ : 0 < γn) (hr : 0 ≤ γr) {ε : ℝ} (hε : 0 < ε) : ∃ h1, 0 < h1 ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h1 →
    ∃ D₀ : ℝ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → ν ^ 2 * d ^ 2 = T → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ →
        Stationary h σ d κ ν μ → ∀ e : E, ‖e‖ = 1 →
          (Summable (fun k => |cor h σ d κ ν μ (fX d e) k|) ∧ |h * iat (cor h σ d κ ν μ (fX d e)) - 2 * (γn + γr)| ≤ ε) ∧
          (Summable (fun k => |cor h σ d κ ν μ (fE d e) k|) ∧
            |h * iat (cor h σ d κ ν μ (fE d e)) - (1 + (γn + γr) ^ 2) / (γn + γr)| ≤ ε) ∧
          Summable (fun k => |cor h σ d κ ν μ (fR d e) k|) ∧ |h * iat (cor h σ d κ ν μ (fR d e)) - (γn + γr)| ≤ ε := by
  have e2 := half_pos hε
  obtain ⟨h₀, C₀, Rs, h00, C00, H⟩ := observable_times hγ hr
  obtain ⟨h₀', C₀', Rs', h00', C00', H'⟩ := coordinate_times hγ hr
  obtain ⟨h1, h10, Hx⟩ := lim_x hγ hr C₀' e2
  obtain ⟨h2, h20, He⟩ := lim_e hγ hr C₀ e2
  obtain ⟨h3, h30, Hr⟩ := lim_r hγ hr C₀ e2
  refine ⟨min (min h₀ h₀') (min h1 (min h2 h3)), by positivity, fun h σ T S hh => ?_⟩
  simp only [le_min_iff] at hh
  obtain ⟨⟨a0, a0'⟩, a1, a2, a3⟩ := hh
  obtain ⟨SR, hR, -, -, ⟨C₁, θ₁, D₁, δ₁, _, -, θ10, θ11, δ10, -, -, B1, T1⟩, r, b, st, pos, ⟨C₂, θ₂, D₂, δ₂, _, -, θ20, θ21, δ20, -, rb, B2, T2⟩⟩ :=
    H h σ T S a0
  obtain ⟨SR', hR', ⟨C₃, θ₃, D₃, δ₃, _, -, θ30, θ31, δ30, -, -, B3, T3⟩⟩ := H' h σ T S a0'
  have sm : Summable (RadiusLinPath.rho (JJ h σ T (Rs h)) (b * bᵀ)) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one θ20.le θ21).mul_left C₂) rb
  have l3 := Hx h σ T (Rs' h) S a1 SR'.hR hR' SR'.fix
  have l1 := He h σ T (Rs h) S a2 SR.hR hR SR.fix
  have l2 := Hr h σ T (Rs h) S a3 SR.hR hR r b st pos sm
  have pp : 0 < ε / 2 / h := div_pos e2 S.h0
  obtain ⟨E₁, η₁, η10, K1⟩ := T1 _ pp
  obtain ⟨E₂, η₂, η20, K2⟩ := T2 _ pp
  obtain ⟨E₃, η₃, η30, K3⟩ := T3 _ pp
  refine ⟨max (max D₁ E₁) (max (max D₂ E₂) (max D₃ E₃)), ?_⟩
  intro E _ _ _ _ _ d κ ν P hd hν μ pμ hμ e he
  simp only [max_le_iff] at hd
  obtain ⟨⟨d1, d1'⟩, ⟨d2, d2'⟩, d3, d3'⟩ := hd
  have z : ∀ {δ : ℝ}, 0 < δ → |ν ^ 2 * d ^ 2 - T| ≤ δ := fun hδ => by rw [hν, sub_self, abs_zero]; exact hδ.le
  have sums : ∀ {ρ : ℕ → ℝ} {C θ : ℝ}, 0 < θ → θ < 1 → (∀ k, |ρ k| ≤ C * θ ^ k) → Summable fun k => |ρ k| := fun h0 h1 hb =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb ((summable_geometric_of_lt_one h0.le h1).mul_left _)
  exact ⟨⟨sums θ30 θ31 (B3 E d κ ν P d3 (z δ30) μ pμ hμ e he).2.2.1, in_time S.h0 (K3 E d κ ν P d3' (z η30) μ pμ hμ e he) l3⟩,
    ⟨sums θ10 θ11 (B1 E d κ ν P d1 (z δ10) μ pμ hμ e he).2.2.1, in_time S.h0 (K1 E d κ ν P d1' (z η10) μ pμ hμ e he) l1⟩,
    sums θ20 θ21 (B2 E d κ ν P d2 (z δ20) μ pμ hμ e he).2.2.1, in_time S.h0 (K2 E d κ ν P d2' (z η20) μ pμ hμ e he) l2⟩

end RTS.Paper.RayTracer.PaperRefresh
