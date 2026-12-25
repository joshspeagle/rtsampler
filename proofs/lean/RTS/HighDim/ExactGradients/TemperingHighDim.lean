import RTS.HighDim.ExactGradients.HighDimBias
import RTS.HighDim.ExactGradients.NoisyRadiusExpansions
import RTS.Concentration.FullRefreshes.CycleConcentration

/-!
# Noise at a fixed variance and full refreshes, `D → ∞` (paper: `res:tempering`(ii))

The noisy DKD chain with a full refresh after every `K` steps, at a fixed noise variance `σ² ≤ vb`.

* `half`: the refreshed limit map halves the distance to its fixed radius `R_σ` after finitely many trajectories, from every
  bounded set, for `h ≤ h₀` and `ϑ₀ ≤ K h ≤ ϑ₁ < π/√2`.
* `tempering`: stationary laws exist for large `D`, and under stationary laws of the noisy and of the noiseless chain the
  difference of the values of `E|x|²/D` tends to `σ² (h²/12 + h⁴/240) - σ⁴ h⁴/720 + O(h⁶)`.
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

/-- **`res:tempering`(ii).** Exact kicks on `N(0, I_D)` with isotropic noise of variance `σ² ≤ vb`, a full refresh after every
`K` steps, `h ≤ h₀` and `ϑ₀ ≤ K h ≤ ϑ₁ < π/√2`. Stationary laws of the trajectory ends exist for large `D`. As `D → ∞` the
difference of `E|x|²/D` between the noisy and the noiseless chain tends to a number `b` at the rate `D^{-1/2}`, and `b` has the
stated series. -/
theorem tempering {ϑ₀ ϑ₁ vb : ℝ} (hϑ : 0 < ϑ₀) (h01 : ϑ₀ ≤ ϑ₁) (hϑ₁ : ϑ₁ * √2 < π) (hv : 0 ≤ vb) :
    ∃ h₀, 0 < h₀ ∧ ∃ C, 0 ≤ C ∧ ∀ (h σ : ℝ) (K : ℕ), 0 < h → h ≤ h₀ → 0 < σ → σ ^ 2 ≤ vb → ϑ₀ ≤ K * h → K * h ≤ ϑ₁ →
      ∃ b, |b - (σ ^ 2 * (h ^ 2 / 12 + h ^ 4 / 240) - σ ^ 4 * h ^ 4 / 720)| ≤ C * h ^ 6 ∧ ∃ C', 0 ≤ C' ∧ ∃ D₀ : ℝ,
        ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
          (d κ : ℝ), Par E h σ 0 d κ 0 → D₀ ≤ d →
          (∃ μ : Measure E, IsProbabilityMeasure μ ∧ Stat (cycK h σ d κ 1 fun _ : Unit => K) (cycN (dirac ()) E) μ) ∧
          (∃ μ₀ : Measure E, IsProbabilityMeasure μ₀ ∧ (ends (ray E (√(Module.finrank ℝ E) * h) K)).Invariant μ₀) ∧
          ∀ μ μ₀ : Measure E, IsProbabilityMeasure μ → Stat (cycK h σ d κ 1 fun _ : Unit => K) (cycN (dirac ()) E) μ →
            IsProbabilityMeasure μ₀ → (ends (ray E (√(Module.finrank ℝ E) * h) K)).Invariant μ₀ →
            Integrable (fun x => ‖x‖ ^ 2) μ ∧ Integrable (fun x => ‖x‖ ^ 2) μ₀ ∧
              |(∫ x, ‖x‖ ^ 2 ∂μ) - (∫ x, ‖x‖ ^ 2 ∂μ₀) / Module.finrank ℝ E - b| ≤ C' * (1 / d) := by
  obtain ⟨h1, h10, h11, H1⟩ := half hϑ h01 hϑ₁ hv
  obtain ⟨h2, h20, h28, C2, C20, D2, h480, H2⟩ := RadiusBias.mean_rate hϑ h01 hϑ₁
  obtain ⟨h3, h30, C3, C30, H3⟩ := RadiusOrders.tempering hv
  obtain ⟨h4, h40, D4, H4⟩ := RadiusMean.exists_stationary hϑ h01 hϑ₁
  refine ⟨min (min h1 h2) (min (min h3 h4) (ϑ₀ / 22)), by positivity, C3, C30, fun h σ K h0 hh hσ sv k0 k1 => ?_⟩
  have hh1 : h ≤ h1 := hh.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hh2 : h ≤ h2 := hh.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hh3 : h ≤ h3 := hh.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hh4 : h ≤ h4 := hh.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hh5 : h ≤ ϑ₀ / 22 := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
  have k22 : ∀ _ : Unit, 22 ≤ K := fun _ => by
    have h3 : (22 : ℝ) * h ≤ K * h := by linarith
    exact_mod_cast le_of_mul_le_mul_right h3 h0
  obtain ⟨R, R1, fix, ha⟩ := H1 h σ K h0 hh1 sv k0 k1
  obtain ⟨δ, ⟨d0, hd⟩, -⟩ := LimitOrbit.exists_unique_rapidity h0
  obtain ⟨Rc1, fixc⟩ := RadiusExact.Rc_fix h0 (by linarith) d0 hd
  obtain ⟨Cp, Cp0, D1, HR⟩ := rate h0 hσ (fun _ : Unit => K) k22 ha 1 one_ne_zero
  obtain ⟨D3, HE⟩ := CoordCycleConc.exists_stationary h0 hσ 1
  have ser := H3 h (σ ^ 2) R (δ / sinh δ) h0 hh3 (sq_nonneg σ) sv R1 fix Rc1 fixc
  refine ⟨R - δ / sinh δ, by rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring]; exact ser, Cp + C2, by positivity,
    max (max D1 D3) (max D2 D4), ?_⟩
  intro E _ _ _ _ _ d κ P hdD
  have e1 : D1 ≤ d := ((le_max_left _ _).trans (le_max_left _ _)).trans hdD
  have e3 : D3 ≤ d := ((le_max_right _ _).trans (le_max_left _ _)).trans hdD
  have e2 : (D2 : ℝ) ≤ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hdD
  have e4 : (D4 : ℝ) ≤ d := ((le_max_right _ _).trans (le_max_right _ _)).trans hdD
  have d1 : 4 ≤ d := P.d4
  have dd : d ≤ Module.finrank ℝ E := by rw [← P.hD]; nlinarith
  have f2 : D2 ≤ Module.finrank ℝ E := by exact_mod_cast e2.trans dd
  have f4 : D4 ≤ Module.finrank ℝ E := by exact_mod_cast e4.trans dd
  have ed : √(Module.finrank ℝ E : ℝ) = d := by rw [← P.hD, sqrt_sq P.hd]
  refine ⟨HE E d κ 1 P nrm_one e3 Unit (fun _ => K) (dirac ()) k22, ?_, fun μ μ₀ p s p₀ s₀ => ?_⟩
  · obtain ⟨μ₀, a, b, -⟩ := H4 E f4 h K h0 hh4 k0 k1
    exact ⟨μ₀, a, b⟩
  · obtain ⟨I0, m0⟩ := H2 E f2 h K h0 hh2 k0 k1 μ₀ s₀ δ d0 hd
    have main := HR E d κ 1 P nrm_one e1 (dirac ()) μ p s
    have e : ∀ X : E, dist (obsC X) (R, 0) = |‖X‖ ^ 2 - R| := fun X => by rw [Prod.dist_eq]; simp [obsC, Real.dist_eq]
    simp only [e, pow_one] at main
    have mX : Measurable fun x : E => ‖x‖ ^ 2 - R := by fun_prop
    have I : Integrable (fun x : E => ‖x‖ ^ 2 - R) μ := by
      refine ⟨mX.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      simp only [Real.norm_eq_abs]
      exact main.trans_lt ENNReal.ofReal_lt_top
    have I2 : Integrable (fun x : E => ‖x‖ ^ 2) μ :=
      (I.add (integrable_const R)).congr (ae_of_all _ fun x => by simp)
    refine ⟨I2, I0, ?_⟩
    have e3 : (∫ x, ‖x‖ ^ 2 ∂μ) - R = ∫ x, (‖x‖ ^ 2 - R) ∂μ := by rw [integral_sub I2 (integrable_const _)]; simp
    have m1 : |(∫ x, ‖x‖ ^ 2 ∂μ) - R| ≤ Cp * (1 / d) := by
      rw [e3]
      refine (abs_integral_le_integral_abs).trans ?_
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal I.abs
          (ae_of_all _ fun x => abs_nonneg _)]
      exact main
    rw [ed] at m0
    calc |(∫ x, ‖x‖ ^ 2 ∂μ) - (∫ x, ‖x‖ ^ 2 ∂μ₀) / Module.finrank ℝ E - (R - δ / sinh δ)|
        = |((∫ x, ‖x‖ ^ 2 ∂μ) - R) - ((∫ x, ‖x‖ ^ 2 ∂μ₀) / Module.finrank ℝ E - δ / sinh δ)| := by congr 1; ring
      _ ≤ Cp * (1 / d) + C2 * (1 / d) := (abs_sub _ _).trans (add_le_add m1 m0)
      _ = _ := by ring

end RTS.RadiusTemper
