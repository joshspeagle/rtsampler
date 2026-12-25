import RTS.Bias.NoisyChain.WeightedTrajectoryMean
import RTS.Bias.RadialTargets.BiasPotential

/-!
# The rescaled weight of a noisy trajectory (paper: `thm:gauss`, `res:tempering`, `res:state-noise`)

For the noise level `σ g(x)`, the score factor `1 + χ t²` and `K` DKD steps of size `t = S/K`, the mean weight over the noise is
`1 + t² [-∫₀^T F₃(z_r) dr + (c σ²/12) ∫₀^T g(x_r)² s(x_r)·u_r dr - χ ∫₀^T s(x_r)·u_r dr] + o(t²)` after `k` steps, `T = k t`, uniformly on bounded sets and
uniformly in `σ`, `χ` and `k ≤ K` (`weight_conv`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

set_option linter.unusedSectionVars false

namespace RTS.BiasExp

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasTame BiasOne BiasRun BiasPath AvgGauss BiasSource BiasMain BiasPot BiasErgodic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

variable {L : E → ℝ} {sg : E → ℝ} {a t : ℝ} {m b M Γ γ sb Ls : ℝ}

/-- A continuous function agrees on a bounded set with a bounded continuous one. -/
theorem cut {f : Phase E → ℝ} (cf : Continuous f) (R : ℝ) : ∃ f' : Phase E → ℝ, Continuous f' ∧ Gr f' ∧ ∀ z, ‖z.1‖ ≤ R → f' z = f z := by
  obtain ⟨B, B0, hB⟩ := phase_bdd cf R
  have c : Continuous fun z => max (-B) (min B (f z)) := by fun_prop
  refine ⟨fun z => max (-B) (min B (f z)), c, ⟨c.measurable, B, 0, B0, le_rfl, fun z => ?_⟩, fun z hz => ?_⟩
  · rw [zero_mul, exp_zero, mul_one, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · have := abs_le.mp (hB z hz)
    simp only []
    rw [min_eq_right this.2, max_eq_right this.1]

theorem lev_cont {g : E → ℝ} (hg : Lev g sb Ls) (Ls0 : 0 ≤ Ls) : Continuous g :=
  (LipschitzWith.of_dist_le_mul (K := ⟨Ls, Ls0⟩) fun x y => by rw [Real.dist_eq, dist_eq_norm]; exact hg.lip x y).continuous

theorem lev_smul {g : E → ℝ} (hg : Lev g sb Ls) {σ Sg : ℝ} (hσ : |σ| ≤ Sg) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) : Lev (fun x => σ * g x) (Sg * sb) (Sg * Ls) := by
  have S0 := (abs_nonneg σ).trans hσ
  refine ⟨hg.meas.const_mul σ, fun x => ?_, fun x y => ?_⟩
  · rw [abs_mul]; exact mul_le_mul hσ (hg.bd x) (abs_nonneg _) S0
  · rw [← mul_sub, abs_mul, mul_assoc]; exact mul_le_mul hσ (hg.lip x y) (abs_nonneg _) S0

/-- The integral of `f` along the trajectory of length `S`. -/
noncomputable def along (L : E → ℝ) (S : ℝ) (f : Phase E → ℝ) (z : Phase E) : ℝ := ∫ r in (0 : ℝ)..S, f (fl L r z)

/-- The function `g(x) s(x)·u`. -/
noncomputable def pw (L : E → ℝ) (g : E → ℝ) (z : Phase E) : ℝ := g z.1 * ⟪scr L z.1, (z.2 : E)⟫

theorem pw_cont (h : Tame L m b M Γ γ) {g : E → ℝ} (cg : Continuous g) : Continuous (pw L g) :=
  (cg.comp continuous_fst).mul ((h.contScr.continuous.comp continuous_fst).inner (continuous_subtype_val.comp continuous_snd))

theorem along_congr (h : Tame L m b M Γ γ) {S R T : ℝ} (T0 : 0 ≤ T) (hT : T ≤ S) {f f' : Phase E → ℝ} (e : ∀ z, ‖z.1‖ ≤ R + S → f' z = f z) {z : Phase E}
    (hz : ‖z.1‖ ≤ R) : along L T f' z = along L T f z := by
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le T0] at hr
  refine e _ ?_
  have := norm_flow_le (fld_lip h) r z
  rw [abs_of_nonneg hr.1] at this
  exact this.trans (by linarith [hr.2])

theorem along_cont (h : Tame L m b M Γ γ) (S : ℝ) {f : Phase E → ℝ} (cf : Continuous f) : Continuous (along L S f) := by
  have c : Continuous (Function.uncurry fun (z : Phase E) (r : ℝ) => f (fl L r z)) :=
    cf.comp ((continuous_flow (fld_lip h)).comp (continuous_snd.prodMk continuous_fst))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' c 0 S

/-- Averages of the values along noisy trajectories converge to the integral along the flow. -/
theorem sum_conv (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S X R : ℝ} (S0 : 0 < S) (X0 : 0 ≤ X) (R0 : 0 ≤ R) (sb0 : 0 ≤ sb)
    (Ls0 : 0 ≤ Ls) {f : Phase E → ℝ} (cf : Continuous f) (gf : Gr f) {ε : ℝ} (ε0 : 0 < ε) : ∃ K₀ : ℕ, 1 ≤ K₀ ∧ S ≤ K₀ ∧ ∀ K ≥ K₀, ∀ sg a,
      Par (E := E) sg a (S / K) sb Ls → |a - 1| ≤ X * (S / K) ^ 2 → ∀ n ≤ K, ∀ z : Phase E, ‖z.1‖ ≤ R →
        |S / K * ∑ k ∈ Finset.range n, EW L sg a (S / K) k f z - along L (n * (S / K)) f z| ≤ ε := by
  obtain ⟨K₁, h1, hS, H1⟩ := avg_conv h hD S0 X0 R0 sb0 Ls0 cf gf (ε := ε / (2 * S)) (by positivity)
  obtain ⟨K₂, h2, H2⟩ := riemann h S0 R cf (ε := ε / 2) (by positivity)
  refine ⟨max K₁ K₂, h1.trans (le_max_left _ _), hS.trans (by exact_mod_cast le_max_left _ _), fun K hK sg a p ha n hn z hz => ?_⟩
  have k1 := (le_max_left _ _).trans hK
  have K0' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have nK : (n : ℝ) ≤ K := by exact_mod_cast hn
  have a1 := H2 K ((le_max_right _ _).trans hK) n hn z hz
  have a2 : |S / K * ∑ k ∈ Finset.range n, EW L sg a (S / K) k f z - S / K * ∑ k ∈ Finset.range n, f (fl L (k * (S / K)) z)| ≤ ε / 2 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg p.t0]
    have b : |∑ k ∈ Finset.range n, (EW L sg a (S / K) k f z - f (fl L (k * (S / K)) z))| ≤ ∑ _k ∈ Finset.range n, ε / (2 * S) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => H1 K k1 sg a p ha k ((Finset.mem_range.mp hk).le.trans hn) z hz)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at b
    have b' : (n : ℝ) * (ε / (2 * S)) ≤ K * (ε / (2 * S)) := by gcongr
    refine (mul_le_mul_of_nonneg_left (b.trans b') p.t0).trans (le_of_eq ?_)
    field_simp
  have a3 := abs_sub_le (S / K * ∑ k ∈ Finset.range n, EW L sg a (S / K) k f z) (S / K * ∑ k ∈ Finset.range n, f (fl L (k * (S / K)) z))
    (along L (n * (S / K)) f z)
  have a1' : |S / K * ∑ k ∈ Finset.range n, f (fl L (k * (S / K)) z) - along L (n * (S / K)) f z| ≤ ε / 2 := a1
  linarith

/-- The limit of the rescaled weight. Here `θ` stands for `c σ²/12`. -/
noncomputable def wlim (L : E → ℝ) (S : ℝ) (g : E → ℝ) (θ χ : ℝ) (z : Phase E) : ℝ :=
  θ * along L S (pw L fun x => g x ^ 2) z - χ * along L S (pw L fun _ => 1) z - along L S (ShadowThird.F3 L) z

theorem weight_conv (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S Sg X R : ℝ} (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (R0 : 0 ≤ R)
    (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) {g : E → ℝ} (hg : Lev g sb Ls) {ε : ℝ} (ε0 : 0 < ε) : ∃ K₀ : ℕ, 1 ≤ K₀ ∧ S ≤ K₀ ∧ ∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg →
      |χ| ≤ X → ∀ n ≤ K, ∀ z : Phase E, ‖z.1‖ ≤ R → |(EW L (fun x => σ * g x) (1 + χ * (S / K) ^ 2) (S / K) n (fun _ => 1) z - 1) / (S / K) ^ 2 -
        wlim L (n * (S / K)) g (nn⁻¹ / 12 * σ ^ 2) χ z| ≤ ε := by
  obtain ⟨c0, cp, c1, cc⟩ := cod_facts (E := E) hD
  have cg := lev_cont hg Ls0
  have sb0' : 0 ≤ Sg * sb := by positivity
  have Ls0' : 0 ≤ Sg * Ls := by positivity
  obtain ⟨f₁, cf₁, g₁, e₁⟩ := cut (F3_cont h) (R + S)
  have cg2 : Continuous fun x => g x ^ 2 := cg.pow 2
  obtain ⟨f₂, cf₂, g₂, e₂⟩ := cut (pw_cont h cg2) (R + S)
  obtain ⟨f₃, cf₃, g₃, e₃⟩ := cut (pw_cont h (continuous_const (y := (1 : ℝ)))) (R + S)
  obtain ⟨C, C0, hC⟩ := state_local h hD (R + S) sb0' Ls0' X0
  obtain ⟨A, B, A0, B0, hW⟩ := weight_bound h hD sb0' (Sg * Ls) S0.le X0
  obtain ⟨T₂, hT₂⟩ : ∃ T₂, T₂ = nn⁻¹ / 12 * Sg ^ 2 + 1 := ⟨_, rfl⟩
  have T20 : 0 < T₂ := by rw [hT₂]; positivity
  obtain ⟨K₁, k1, s1, H1⟩ := sum_conv h hD S0 X0 R0 sb0' Ls0' cf₁ g₁ (ε := ε / 4) (by positivity)
  obtain ⟨K₂, k2, s2, H2⟩ := sum_conv h hD S0 X0 R0 sb0' Ls0' cf₂ g₂ (ε := ε / (4 * T₂)) (by positivity)
  obtain ⟨K₃, k3, s3, H3⟩ := sum_conv h hD S0 X0 R0 sb0' Ls0' cf₃ g₃ (ε := ε / (4 * (X + 1))) (by positivity)
  obtain ⟨A', hA'⟩ : ∃ A', A' = A * exp (B * R) := ⟨_, rfl⟩
  have A0' : 0 ≤ A' := by rw [hA']; positivity
  obtain ⟨K₄, k4⟩ := exists_nat_ge (max (S * (S * C * A') / (ε / 4)) (S * (X + 1)))
  refine ⟨max (max K₁ K₂) (max K₃ K₄), (k1.trans (le_max_left _ _)).trans (le_max_left _ _),
    s1.trans (by exact_mod_cast (le_max_left K₁ K₂).trans (le_max_left _ _)), fun K hK σ χ hσ hχ n hn z hz => ?_⟩
  have q1 : K₁ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have q2 : K₂ ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have q3 : K₃ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have q4 : K₄ ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have K0' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have q4' : (K₄ : ℝ) ≤ K := by exact_mod_cast q4
  have small : S / K * (S * C * A') ≤ ε / 4 := by
    have h1 := ((le_max_left _ _).trans k4).trans q4'
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ K0']; linarith
  have small2 : S / K * (X + 1) ≤ 1 := by
    have h1 := ((le_max_right _ _).trans k4).trans q4'
    rw [div_mul_eq_mul_div, div_le_iff₀ K0']; linarith
  have Kt : (K : ℝ) * (S / K) = S := by field_simp
  have nK : (n : ℝ) ≤ K := by exact_mod_cast hn
  obtain ⟨t, ht⟩ : ∃ t, t = S / K := ⟨_, rfl⟩
  have tp : 0 < t := by rw [ht]; positivity
  have H1' := H1 K q1 (fun x => σ * g x) (1 + χ * (S / K) ^ 2)
  have H2' := H2 K q2 (fun x => σ * g x) (1 + χ * (S / K) ^ 2)
  have H3' := H3 K q3 (fun x => σ * g x) (1 + χ * (S / K) ^ 2)
  rw [← ht] at H1' H2' H3' small small2 Kt ⊢
  have T0 : 0 ≤ (n : ℝ) * t := by positivity
  have TS : (n : ℝ) * t ≤ S := by rw [← Kt]; gcongr
  have t1 : t ≤ 1 := by nlinarith [mul_nonneg tp.le X0]
  have Xt : X * t ^ 2 ≤ 1 := by nlinarith [mul_nonneg tp.le X0]
  have ha : |1 + χ * t ^ 2 - 1| ≤ X * t ^ 2 := by
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact mul_le_mul_of_nonneg_right hχ (sq_nonneg t)
  have lev := lev_smul hg hσ sb0 Ls0
  have p : Par (fun x => σ * g x) (1 + χ * t ^ 2) t (Sg * sb) (Sg * Ls) := ⟨lev, tp.le, t1, ha.trans Xt⟩
  have H1' := H1' p ha n hn z hz
  have H2' := H2' p ha n hn z hz
  have H3' := H3' p ha n hn z hz
  rw [along_congr h T0 TS e₁ hz] at H1'
  rw [along_congr h T0 TS e₂ hz] at H2'
  rw [along_congr h T0 TS e₃ hz] at H3'
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = nn⁻¹ / 12 * σ ^ 2 := ⟨_, rfl⟩
  have θ0 : 0 ≤ θ := by rw [hθ]; positivity
  have θT : θ ≤ T₂ := by
    have : σ ^ 2 ≤ Sg ^ 2 := sq_le_sq' (abs_le.mp hσ).1 (abs_le.mp hσ).2
    have : nn⁻¹ / 12 * σ ^ 2 ≤ nn⁻¹ / 12 * Sg ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
    rw [hθ, hT₂]; linarith
  rw [← hθ]
  obtain ⟨T, hT⟩ : ∃ T : Phase E → ℝ, T = fun y => (θ * f₂ y - χ * f₃ y) - f₁ y := ⟨_, rfl⟩
  have gT : Gr T := by rw [hT]; exact ((g₂.smul θ).sub (g₃.smul χ)).sub g₁
  obtain ⟨Q1, hQ1⟩ : ∃ Q1 : Phase E → ℝ, Q1 = fun y => Q L (fun x => σ * g x) (1 + χ * t ^ 2) t (fun _ => 1) y - 1 := ⟨_, rfl⟩
  have gQ : Gr Q1 := by rw [hQ1]; exact (Q_gr h hD p sb0' gr_one).sub gr_one
  have Gb : ∀ y : Phase E, ‖y.1‖ ≤ R + S → |Q1 y - t ^ 3 * T y| ≤ C * t ^ 4 := fun y hy => by
    have k := hC (fun x => σ * g x) lev χ hχ y t hy tp.le t1 Xt
    have e : rate L (fun x => σ * g x) χ y = T y := by
      rw [hT]; simp only []
      rw [e₁ y hy, e₂ y hy, e₃ y hy, rate, pw, pw, hθ]; ring
    rw [e] at k
    rw [hQ1]; simp only []
    rwa [Q_one, add_sub_cancel_left]
  have E1 : ∀ k, EW L (fun x => σ * g x) (1 + χ * t ^ 2) t k Q1 z = EW L (fun x => σ * g x) (1 + χ * t ^ 2) t k (fun y => Q1 y - t ^ 3 * T y) z +
      t ^ 3 * ((θ * EW L (fun x => σ * g x) (1 + χ * t ^ 2) t k f₂ z - χ * EW L (fun x => σ * g x) (1 + χ * t ^ 2) t k f₃ z) -
        EW L (fun x => σ * g x) (1 + χ * t ^ 2) t k f₁ z) := fun k => by
    have eT : EW L (fun x => σ * g x) (1 + χ * t ^ 2) t k T z = (θ * EW L (fun x => σ * g x) (1 + χ * t ^ 2) t k f₂ z -
        χ * EW L (fun x => σ * g x) (1 + χ * t ^ 2) t k f₃ z) - EW L (fun x => σ * g x) (1 + χ * t ^ 2) t k f₁ z := by
      rw [hT, EW_sub h hD p sb0' k ((g₂.smul θ).sub (g₃.smul χ)) g₁, EW_sub h hD p sb0' k (g₂.smul θ) (g₃.smul χ), EW_smul, EW_smul]
    rw [← eT, EW_sub h hD p sb0' k gQ (gT.smul (t ^ 3)), EW_smul]; ring
  have G1 : ∀ k ∈ Finset.range n, |EW L (fun x => σ * g x) (1 + χ * t ^ 2) t k (fun y => Q1 y - t ^ 3 * T y) z| ≤ C * t ^ 4 * A' := fun k hk => by
    have kS : (k : ℝ) * t ≤ S := by
      rw [← Kt]; refine mul_le_mul_of_nonneg_right ?_ tp.le
      exact_mod_cast (Finset.mem_range.mp hk).le.trans hn
    refine (EW_le h hD p sb0' k fun y hy => Gb y (hy.trans (by linarith))).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (hW _ _ t p ha k kS z).1.trans ?_
    rw [hA']; gcongr
  have tel := telescope h hD p sb0' n z
  have tel' : EW L (fun x => σ * g x) (1 + χ * t ^ 2) t n (fun _ => 1) z - 1 = ∑ k ∈ Finset.range n, EW L (fun x => σ * g x) (1 + χ * t ^ 2) t k Q1 z := by
    rw [tel, hQ1]
  simp only [E1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at tel'
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = ∑ k ∈ Finset.range n, EW L (fun x => σ * g x) (1 + χ * t ^ 2) t k (fun y => Q1 y - t ^ 3 * T y) z := ⟨_, rfl⟩
  have G2 : |s₀| ≤ K * (C * t ^ 4 * A') := by
    have b := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum G1)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at b
    rw [hs₀]; exact b.trans (by gcongr)
  rw [← hs₀] at tel'
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = ∑ k ∈ Finset.range n, EW L (fun x => σ * g x) (1 + χ * t ^ 2) t k f₁ z := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = ∑ k ∈ Finset.range n, EW L (fun x => σ * g x) (1 + χ * t ^ 2) t k f₂ z := ⟨_, rfl⟩
  obtain ⟨s₃, hs₃⟩ : ∃ s₃, s₃ = ∑ k ∈ Finset.range n, EW L (fun x => σ * g x) (1 + χ * t ^ 2) t k f₃ z := ⟨_, rfl⟩
  rw [← hs₁, ← hs₂, ← hs₃] at tel'
  rw [← hs₁] at H1'
  rw [← hs₂] at H2'
  rw [← hs₃] at H3'
  rw [tel', wlim]
  have e5 : (s₀ + t ^ 3 * (θ * s₂ - χ * s₃ - s₁)) / t ^ 2 = s₀ / t ^ 2 + (θ * (t * s₂) - χ * (t * s₃) - t * s₁) := by field_simp
  rw [e5]
  have b0 : |s₀ / t ^ 2| ≤ ε / 4 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < t ^ 2), div_le_iff₀ (by positivity)]
    calc |s₀| ≤ K * (C * t ^ 4 * A') := G2
      _ = t * ((K * t) * C * A') * t ^ 2 := by ring
      _ ≤ ε / 4 * t ^ 2 := by rw [Kt]; gcongr
  obtain ⟨i₁, hi₁⟩ : ∃ i₁, i₁ = along L (n * t) (ShadowThird.F3 L) z := ⟨_, rfl⟩
  obtain ⟨i₂, hi₂⟩ : ∃ i₂, i₂ = along L (n * t) (pw L fun x => g x ^ 2) z := ⟨_, rfl⟩
  obtain ⟨i₃, hi₃⟩ : ∃ i₃, i₃ = along L (n * t) (pw L fun _ => 1) z := ⟨_, rfl⟩
  rw [← hi₁] at H1' ⊢
  rw [← hi₂] at H2' ⊢
  rw [← hi₃] at H3' ⊢
  have e6 : s₀ / t ^ 2 + (θ * (t * s₂) - χ * (t * s₃) - t * s₁) - (θ * i₂ - χ * i₃ - i₁) =
      s₀ / t ^ 2 + θ * (t * s₂ - i₂) + -χ * (t * s₃ - i₃) + -(t * s₁ - i₁) := by ring
  rw [e6]
  have b2 : |θ * (t * s₂ - i₂)| ≤ ε / 4 := by
    rw [abs_mul, abs_of_nonneg θ0]
    calc θ * |t * s₂ - i₂| ≤ T₂ * (ε / (4 * T₂)) := mul_le_mul θT H2' (abs_nonneg _) T20.le
      _ = ε / 4 := by field_simp
  have b3 : |-χ * (t * s₃ - i₃)| ≤ ε / 4 := by
    rw [abs_mul, abs_neg]
    calc |χ| * |t * s₃ - i₃| ≤ (X + 1) * (ε / (4 * (X + 1))) := mul_le_mul (by linarith) H3' (abs_nonneg _) (by linarith)
      _ = ε / 4 := by field_simp
  have b1 : |-(t * s₁ - i₁)| ≤ ε / 4 := by rw [abs_neg]; exact H1'
  have c1' := abs_add_le (s₀ / t ^ 2 + θ * (t * s₂ - i₂) + -χ * (t * s₃ - i₃)) (-(t * s₁ - i₁))
  have c2 := abs_add_le (s₀ / t ^ 2 + θ * (t * s₂ - i₂)) (-χ * (t * s₃ - i₃))
  have c3 := abs_add_le (s₀ / t ^ 2) (θ * (t * s₂ - i₂))
  linarith

end RTS.BiasExp
