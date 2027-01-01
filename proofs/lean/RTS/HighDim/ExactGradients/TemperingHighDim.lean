import RTS.HighDim.ExactGradients.HighDimBias
import RTS.Concentration.FullRefreshes.CycleConcentration

/-!
# The limit map for noise at a fixed variance and full refreshes (paper: `res:tempering`(ii))

The noisy DKD chain with a full refresh after every `K` steps, at a fixed noise variance `σ² ≤ vb`.

* `half`: the refreshed limit map halves the distance to its fixed radius `R_σ` after finitely many trajectories, from every
  bounded set, for `h ≤ h₀` and `ϑ₀ ≤ K h ≤ ϑ₁ < π/√2`.
-/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusTemper

open Sampler RadialChain RadiusStep RadiusMap RadiusAttract RadiusSeries AdaptedDistance CoordRate CoordCycleMap
  CoordCycleChain CoordCycleConc
  CoordPath CoordNoise StepDrift RadiusChain
open NoisyStep (Fl)

/-- For one control, `W` is the distance of the iterate. -/
theorem W_one (f : ℝ × ℝ → ℝ × ℝ) (c : ℝ × ℝ) (n : ℕ) (z : ℝ × ℝ) : W (fun _ : Unit => f) c n z = dist (f^[n] z) c := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [W, Function.iterate_succ_apply]; simp only [ih]; exact Finset.sup'_const _ _

/-- The iterates of the refreshed cycle in terms of the map `G`. -/
theorem iter_eq {h σ : ℝ} (h0 : 0 < h) (K : ℕ) {R : ℝ} (hR : 0 ≤ R) : (Fl h σ 0)^[K] (R, 0) = (FF h (σ ^ 2))^[K] (R, 0) := by
  have m0 : ((R, (0 : ℝ)) : ℝ × ℝ).2 ^ 2 ≤ ((R, (0 : ℝ)) : ℝ × ℝ).1 := by simpa using hR
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        FF_eq_Fl h0 (RadiusStep.iter_mem h0 (sq_nonneg σ) m0 K).1]

theorem cyc_eq {h σ : ℝ} (h0 : 0 < h) (K : ℕ) {z : ℝ × ℝ} (hz : 0 ≤ z.1) : cyc h σ K z = (G h (σ ^ 2) K z.1, 0) := by
  rw [cyc, iter_eq h0 K hz, G]

theorem cyc_iter {h σ : ℝ} (h0 : 0 < h) (K : ℕ) {z : ℝ × ℝ} (hz : 0 ≤ z.1) (n : ℕ) :
    (cyc h σ K)^[n + 1] z = ((G h (σ ^ 2) K)^[n + 1] z.1, 0) ∧ 0 ≤ (G h (σ ^ 2) K)^[n + 1] z.1 := by
  induction n with
  | zero => exact ⟨by simpa using cyc_eq h0 K hz, by simpa using G_nonneg h0 (sq_nonneg σ) K hz⟩
  | succ n ih =>
    have e : (G h (σ ^ 2) K)^[n + 1 + 1] z.1 = G h (σ ^ 2) K ((G h (σ ^ 2) K)^[n + 1] z.1) := Function.iterate_succ_apply' _ _ _
    rw [e]
    refine ⟨?_, G_nonneg h0 (sq_nonneg σ) K ih.2⟩
    rw [Function.iterate_succ_apply', ih.1]
    exact cyc_eq h0 K ih.2

/-- **Attraction at a fixed noise variance.** -/
theorem half {ϑ₀ ϑ₁ vb : ℝ} (hϑ : 0 < ϑ₀) (h01 : ϑ₀ ≤ ϑ₁) (hϑ₁ : ϑ₁ * √2 < π) (hv : 0 ≤ vb) :
    ∃ h₀, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ (h σ : ℝ) (K : ℕ), 0 < h → h ≤ h₀ → σ ^ 2 ≤ vb → ϑ₀ ≤ K * h → K * h ≤ ϑ₁ →
      ∃ R, |R - 1| ≤ 1 / 4 ∧ FF h (σ ^ 2) (R, 0) = (R, 0) ∧
        ∀ M, ∃ n, n ≠ 0 ∧ ∀ z ∈ XM M, W (fun _ : Unit => cyc h σ K) (R, 0) n z ≤ 2⁻¹ * dist z (R, 0) := by
  obtain ⟨M₀, hM₀, C, C0, Rs, H⟩ := attract hϑ hϑ₁ h01 hv
  obtain ⟨M₁, -, h01', h5, h₀, h00, h1, Λ, Λ0, N, N0, A⟩ := H 0
  refine ⟨h₀, h00, h1, fun h σ K h0 hh sv k0 k1 => ?_⟩
  have v0 := sq_nonneg σ
  obtain ⟨At, -, -⟩ := A h (σ ^ 2) K h0 hh v0 sv k0 k1
  obtain ⟨R, hR⟩ : ∃ R, R = Rs h (σ ^ 2) := ⟨_, rfl⟩
  rw [← hR] at At
  refine ⟨R, At.near, At.fix, fun M => ?_⟩
  have emb : ∀ {R : ℝ}, 0 ≤ R → ((R, (0 : ℝ)) : ℝ × ℝ).2 ^ 2 ≤ ((R, (0 : ℝ)) : ℝ × ℝ).1 := fun hR => by simpa using hR
  obtain ⟨n, n0, hn⟩ := extend (G := G h (σ ^ 2) K) (c := R) (M₀ := M₀) (M₁ := M₁) (τ := ϑ₀ / 8) (Λ := Λ) (N := N)
      (by positivity)
    Λ0 h01' h5 At.near (fun R hR => G_nonneg h0 v0 K hR)
    (fun R hR hM => At.far (R, 0) (emb hR) hM (by positivity)) At.inv (G_fix K At.fix)
    (fun R R' r0 r1 r0' r1' => by
      have a := At.lip (R, 0) (R', 0) ⟨emb r0, r1⟩ ⟨emb r0', r1'⟩
      have b : ‖((R, (0 : ℝ)) : ℝ × ℝ) - (R', 0)‖ = |R - R'| := by
        rw [Prod.mk_sub_mk, Prod.norm_def]; simp
      rw [b] at a
      exact (norm_fst_le _).trans a) At.halve M
  refine ⟨n, n0, fun z hz => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0
  have z0 : 0 ≤ z.1 := (sq_nonneg _).trans hz.1
  rw [W_one, (cyc_iter h0 K z0 m).1, Prod.dist_eq]
  simp only [dist_self, Real.dist_eq]
  rw [max_eq_left (abs_nonneg _)]
  refine (hn z.1 z0 hz.2).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _

end RTS.RadiusTemper
