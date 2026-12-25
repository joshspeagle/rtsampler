import RTS.Bias.GaussianRemainder.NoisyWeightGaussian
import RTS.Bias.NoisyChain.TemperingEveryRecord

/-!
# Weak score noise on the Gaussian with the remainder `O(h⁴ + σ² h³)` (paper: `thm:gauss`, `prop:detemper`(ii))

`N(0, I_D)`, `D ≥ 3`, `0 < S < π √((D-1)/3)`, `K` DKD steps of size `h = S/K`, fresh noise of level `σ` in every step, full refreshment.

* `run_weight`: the mean weight of a noisy trajectory is `1 + h² (G_θ(φ_S z) - G_θ(z)) + O(h⁴ + (σ² + |χ|) h³)` for the score factor `1 + χ h²`, `θ = c σ²/12 - χ`.
* `noise_rate`: `μ f = π f + h² ∫ a f dπ + (c σ²/12 - χ) h² Cov(f, L) + O(h⁴ + (σ² + |χ|) h³)`, uniformly over `|σ| ≤ σ̄`, `|χ| ≤ X` and the measurable `f` with
  `|f| ≤ e^{λ|x|}`.
* `gauss_rate`: the case `χ = 0` (`thm:gauss`).
* `detemper_rate`: the case `χ = c σ²/12`, where the noise term of order `h²` is absent (`prop:detemper`(ii)).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.CausticNoise
open Sampler Existence FlowMap FlowSteps RadialChain GaussianStart ShadowThm ShadowMain ShadowGauss ShadowEnergy
  BiasHarris BiasAbstract BiasKernel BiasMain BiasTame BiasSource BiasPot BiasLimit BiasErgodic BiasRun BiasDrift BiasGauss BiasOne BiasPath BiasExp BiasNoise
  CausticMean CausticSol CausticStep CausticOne

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "cc" => (cod E : ℝ)⁻¹

/-! ### The mean weight of a trajectory -/

/-- **The mean weight of a noisy trajectory.** -/
theorem run_weight (hD : 2 ≤ Module.finrank ℝ E) {Sg X S : ℝ} (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (S0 : 0 ≤ S) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ σ χ t : ℝ, |σ| ≤ Sg → |χ| ≤ X → 0 ≤ t → t ≤ 1 → |χ * t ^ 2| ≤ 1 → ∀ K : ℕ, K * t ≤ S → ∀ z : Phase E,
      |EW L0 (fun _ => σ) (1 + χ * t ^ 2) t K (fun _ => 1) z - 1 -
          t ^ 2 * (Gf (cc * σ ^ 2 / 12 - χ) (fl L0 (K * t) z) - Gf (cc * σ ^ 2 / 12 - χ) z)| ≤
        (t ^ 4 + (σ ^ 2 + |χ|) * t ^ 3) * (A * exp (B * ‖z.1‖)) := by
  obtain ⟨c0, c1⟩ := c_bounds hD
  obtain ⟨C₀, B₀, C00, B00, hG⟩ := Gf_sm (E := E) (Sg ^ 2 + X)
  obtain ⟨A₁, B₁, A10, B10, H1⟩ := one_glob (E := E) hD Sg0
  obtain ⟨A₂, B₂, A20, B20, H2⟩ := step_err (E := E) hD Sg0 X0 B00
  obtain ⟨A₃, B₃, A30, B30, H3⟩ := weight_bound (E := E) tame_L0 hD Sg0 0 S0 X0
  obtain ⟨A₄, B₄, A40, B40, H4⟩ := run_err (E := E) hD Sg0 X0 B00 S0
  have e : EB fun r => S * ((A₁ * exp (B₁ * r + B₁ * S) + C₀ * (A₂ * exp (B₂ * r + B₂ * S))) * (A₃ * exp (B₃ * r + 0))) + C₀ * (A₄ * exp (B₄ * r + 0)) :=
    ((EB.const _).mul ((((EB.const _).mul (EB.exp B10 _)).add ((EB.const _).mul ((EB.const _).mul (EB.exp B20 _)))).mul
      ((EB.const _).mul (EB.exp B30 _)))).add ((EB.const _).mul ((EB.const _).mul (EB.exp B40 _)))
  obtain ⟨A, B, A0, B0, hE⟩ := e
  refine ⟨A, B, A0, B0, fun σ χ t hσ hχ t0 t1 hχt K hK z => ?_⟩
  have h := tame_L0 (E := E)
  have x0 := norm_nonneg z.1
  have t2p := sq_nonneg t
  have p : Par (E := E) (fun _ => σ) (1 + χ * t ^ 2) t Sg 0 := par_const t0 t1 hσ (by rwa [add_sub_cancel_left])
  have ha : |1 + χ * t ^ 2 - 1| ≤ X * t ^ 2 := by
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg t2p]; exact mul_le_mul_of_nonneg_right hχ t2p
  have s2 : σ ^ 2 ≤ Sg ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hσ 2
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = cc * σ ^ 2 / 12 - χ := ⟨_, rfl⟩
  have θb : |θ| ≤ Sg ^ 2 + X := by
    rw [hθ]
    refine (abs_sub _ _).trans (add_le_add ?_ hχ)
    rw [abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_right c1 (sq_nonneg σ)
    linarith [sq_nonneg σ]
  rw [← hθ]
  have hF := hG θ θb
  have gF : Gr (Gf θ : Phase E → ℝ) := hF.gr C00 B00
  obtain ⟨w, hw⟩ : ∃ w, w = σ ^ 2 + |χ| := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; positivity
  have σw : σ ^ 2 ≤ w := by rw [hw]; linarith [abs_nonneg χ]
  rw [← hw]
  obtain ⟨a, haa⟩ : ∃ a, a = 1 + χ * t ^ 2 := ⟨_, rfl⟩
  have q1 : ∀ y : Phase E, Q L0 (fun _ => σ) a t (fun _ => 1) y = mE L0 t (χ * t ^ 2) σ y := fun y => by rw [Q_one, haa, add_sub_cancel_left]
  rw [← haa] at p ha ⊢
  -- one step
  have one : ∀ y : Phase E, |(Q L0 (fun _ => σ) a t (fun _ => 1) y - 1) - t ^ 2 * (Q L0 (fun _ => σ) a t (Gf θ) y - Gf θ y)| ≤
      (t ^ 5 + w * t ^ 4) * (A₁ * exp (B₁ * ‖y.1‖) + C₀ * (A₂ * exp (B₂ * ‖y.1‖))) := fun y => by
    have k1 := H1 t χ σ t0 t1 hχt hσ y
    rw [← hθ, ← hw, ← q1 y] at k1
    have k2 := mul_le_mul_of_nonneg_left (H2 C₀ _ C00 hF σ _ t p ha y) t2p
    have e : (Q L0 (fun _ => σ) a t (fun _ => 1) y - 1) - t ^ 2 * (Q L0 (fun _ => σ) a t (Gf θ) y - Gf θ y) =
        (Q L0 (fun _ => σ) a t (fun _ => 1) y - 1 - t ^ 2 * (Gf θ (fl L0 t y) - Gf θ y)) -
          t ^ 2 * (Q L0 (fun _ => σ) a t (Gf θ) y - Gf θ (fl L0 t y)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg t2p]
    have k3 : t ^ 2 * ((t ^ 3 + t ^ 2 * σ ^ 2) * (C₀ * (A₂ * exp (B₂ * ‖y.1‖)))) ≤ (t ^ 5 + w * t ^ 4) * (C₀ * (A₂ * exp (B₂ * ‖y.1‖))) := by
      calc _ = (t ^ 5 + σ ^ 2 * t ^ 4) * (C₀ * (A₂ * exp (B₂ * ‖y.1‖))) := by ring
        _ ≤ _ := by gcongr
    linarith
  -- the sums
  have g1 : Gr fun y : Phase E => Q L0 (fun _ => σ) a t (fun _ => 1) y - 1 := (Q_gr h hD p Sg0 gr_one).sub gr_one
  have g2 : Gr fun y : Phase E => Q L0 (fun _ => σ) a t (Gf θ) y - Gf θ y := (Q_gr h hD p Sg0 gF).sub gF
  have sum1 := telescope h hD p Sg0 K z
  have sum2 : EW L0 (fun _ => σ) a t K (Gf θ) z - Gf θ z = ∑ k ∈ Finset.range K, EW L0 (fun _ => σ) a t k (fun y => Q L0 (fun _ => σ) a t (Gf θ) y - Gf θ y) z := by
    have e := Finset.sum_range_sub (fun k => EW L0 (fun _ => σ) a t k (Gf θ) z) K
    rw [EW_zero] at e
    rw [← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [EW_last h hD p Sg0 gF, ← EW_sub h hD p Sg0 k (Q_gr h hD p Sg0 gF) gF]
  have sum3 : EW L0 (fun _ => σ) a t K (fun _ => 1) z - 1 - t ^ 2 * (EW L0 (fun _ => σ) a t K (Gf θ) z - Gf θ z) = ∑ k ∈ Finset.range K,
      EW L0 (fun _ => σ) a t k (fun y => (Q L0 (fun _ => σ) a t (fun _ => 1) y - 1) - t ^ 2 * (Q L0 (fun _ => σ) a t (Gf θ) y - Gf θ y)) z := by
    rw [sum1, sum2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← EW_smul, ← EW_sub h hD p Sg0 k g1 (g2.smul (t ^ 2))]
  have b3 : |∑ k ∈ Finset.range K, EW L0 (fun _ => σ) a t k (fun y => (Q L0 (fun _ => σ) a t (fun _ => 1) y - 1) -
      t ^ 2 * (Q L0 (fun _ => σ) a t (Gf θ) y - Gf θ y)) z| ≤ (t ^ 4 + w * t ^ 3) *
        (S * ((A₁ * exp (B₁ * ‖z.1‖ + B₁ * S) + C₀ * (A₂ * exp (B₂ * ‖z.1‖ + B₂ * S))) * (A₃ * exp (B₃ * ‖z.1‖)))) := by
    have each : ∀ k ∈ Finset.range K, |EW L0 (fun _ => σ) a t k (fun y => (Q L0 (fun _ => σ) a t (fun _ => 1) y - 1) -
        t ^ 2 * (Q L0 (fun _ => σ) a t (Gf θ) y - Gf θ y)) z| ≤
          (t ^ 5 + w * t ^ 4) * (A₁ * exp (B₁ * ‖z.1‖ + B₁ * S) + C₀ * (A₂ * exp (B₂ * ‖z.1‖ + B₂ * S))) * (A₃ * exp (B₃ * ‖z.1‖)) := fun k hk => by
      have kS : (k : ℝ) * t ≤ S := (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hk).le) t0).trans hK
      have v0 : 0 ≤ (t ^ 5 + w * t ^ 4) * (A₁ * exp (B₁ * ‖z.1‖ + B₁ * S) + C₀ * (A₂ * exp (B₂ * ‖z.1‖ + B₂ * S))) := by positivity
      refine (EW_le h hD p Sg0 k (B := (t ^ 5 + w * t ^ 4) * (A₁ * exp (B₁ * ‖z.1‖ + B₁ * S) + C₀ * (A₂ * exp (B₂ * ‖z.1‖ + B₂ * S)))) fun y hy => ?_).trans
        (mul_le_mul_of_nonneg_left (H3 _ a t p ha k kS z).1 v0)
      refine (one y).trans ?_
      have ny : ‖y.1‖ ≤ ‖z.1‖ + S := by linarith
      rw [← mul_add, ← mul_add]
      gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum each).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc _ = K * t * ((t ^ 4 + w * t ^ 3) * ((A₁ * exp (B₁ * ‖z.1‖ + B₁ * S) + C₀ * (A₂ * exp (B₂ * ‖z.1‖ + B₂ * S))) * (A₃ * exp (B₃ * ‖z.1‖)))) := by ring
      _ ≤ S * ((t ^ 4 + w * t ^ 3) * ((A₁ * exp (B₁ * ‖z.1‖ + B₁ * S) + C₀ * (A₂ * exp (B₂ * ‖z.1‖ + B₂ * S))) * (A₃ * exp (B₃ * ‖z.1‖)))) := by gcongr
      _ = _ := by ring
  rw [← sum3] at b3
  have b4 := mul_le_mul_of_nonneg_left (H4 C₀ _ C00 hF σ a t p ha K hK z) t2p
  have b5 : t ^ 2 * ((t ^ 2 + t * σ ^ 2) * (C₀ * (A₄ * exp (B₄ * ‖z.1‖)))) ≤ (t ^ 4 + w * t ^ 3) * (C₀ * (A₄ * exp (B₄ * ‖z.1‖))) := by
    calc _ = (t ^ 4 + σ ^ 2 * t ^ 3) * (C₀ * (A₄ * exp (B₄ * ‖z.1‖))) := by ring
      _ ≤ _ := by gcongr
  have e : EW L0 (fun _ => σ) a t K (fun _ => 1) z - 1 - t ^ 2 * (Gf θ (fl L0 (K * t) z) - Gf θ z) =
      (EW L0 (fun _ => σ) a t K (fun _ => 1) z - 1 - t ^ 2 * (EW L0 (fun _ => σ) a t K (Gf θ) z - Gf θ z)) +
        t ^ 2 * (EW L0 (fun _ => σ) a t K (Gf θ) z - Gf θ (fl L0 (K * t) z)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg t2p]
  have q := (le_abs_self _).trans (hE _ x0)
  beta_reduce at q
  rw [add_zero, add_zero] at q
  have v1 : 0 ≤ t ^ 4 + w * t ^ 3 := by positivity
  have := mul_le_mul_of_nonneg_left q v1
  linarith

/-! ### The two weighted errors -/

variable [Nontrivial E]

/-- The mean over the direction of the leading term. -/
theorem mean_Gf (S θ χ : ℝ) (x : E) : Integrable (fun u : Dir E => Gf (θ - χ) (fl L0 S (x, u)) - Gf (θ - χ) (x, u)) (unif E) ∧
    ∫ u, (Gf (θ - χ) (fl L0 S (x, u)) - Gf (θ - χ) (x, u)) ∂unif E = qn (L0 : E → ℝ) S (fun _ => 1) θ χ x := by
  have h := tame_L0 (E := E)
  have cL := h.smooth.continuous
  have pt : ∀ u : Dir E, Gf (θ - χ) (fl L0 S (x, u)) - Gf (θ - χ) (x, u) =
      (ph L0 (DKD 1) (fl L0 S (x, u)) - ph L0 (DKD 1) (x, u)) + (θ - χ) * (L0 x - L0 (fl L0 S (x, u)).1) := fun u => by
    simp only [Gf, ph_L0, L0]; ring
  have i1 : Integrable (fun u : Dir E => ph (L0 : E → ℝ) (DKD 1) (fl L0 S (x, u)) - ph L0 (DKD 1) (x, u)) (unif E) :=
    int_cont (f := fun z => ph (L0 : E → ℝ) (DKD 1) (fl L0 S z) - ph L0 (DKD 1) z) (((phi_cont h (DKD 1)).comp (cont_fl h S)).sub (phi_cont h (DKD 1))) x
  have i2 : Integrable (fun u : Dir E => (L0 (fl (L0 : E → ℝ) S (x, u)).1 : ℝ)) (unif E) :=
    int_cont (f := fun z => L0 (fl (L0 : E → ℝ) S z).1) (cL.comp (continuous_fst.comp (cont_fl h S))) x
  have i3 : Integrable (fun u : Dir E => (θ - χ) * (L0 x - L0 (fl (L0 : E → ℝ) S (x, u)).1)) (unif E) := ((integrable_const _).sub i2).const_mul _
  simp only [pt]
  refine ⟨i1.add i3, ?_⟩
  rw [integral_add i1 i3, integral_const_mul, integral_sub (integrable_const _) i2, integral_const, probReal_univ, one_smul, qn]
  simp only [one_pow]
  rw [nsrc_one h S x, int_Pk h S cL.measurable, src]; ring

theorem Fk_one (S : ℝ) (K : ℕ) (σ χ : ℝ) (k : ℕ) : Fk (L0 : E → ℝ) (fun _ => 1) S K σ χ k =
    endp (gn (scr L0) (fun _ => σ) (1 + χ * (S / K) ^ 2)) (DKD (S / K)) k := by rw [Fk]; simp only [mul_one]

theorem Wk_one (S : ℝ) (K : ℕ) (σ χ : ℝ) (k : ℕ) : Wk (L0 : E → ℝ) (fun _ => 1) S K σ χ k =
    eerr L0 (gn (scr L0) (fun _ => σ) (1 + χ * (S / K) ^ 2)) (DKD (S / K)) k := by rw [Wk]; simp only [mul_one]

/-- **The density of the noisy chain.** -/
theorem dens_noise (hD : 2 ≤ Module.finrank ℝ E) {Sg X S : ℝ} (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (S0 : 0 < S) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ K : ℕ, 0 < K → S / K ≤ 1 → ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → |χ * (S / K) ^ 2| ≤ 1 → ∀ x : E,
      |dn ((unif E).prod (noise E K)) (Wk L0 (fun _ => 1) S K σ χ K) x - 1 - (S / K) ^ 2 * qn L0 S (fun _ => 1) (cc / 12 * σ ^ 2) χ x| ≤
        A * exp (B * ‖x‖) * ((S / K) ^ 4 + (σ ^ 2 + |χ|) * (S / K) ^ 3) := by
  obtain ⟨A, B, A0, B0, H⟩ := run_weight (E := E) hD Sg0 X0 S0.le
  refine ⟨A, B, A0, B0, fun K hK h1 σ χ hσ hχ hχt x => ?_⟩
  have h := tame_L0 (E := E)
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have Kh : (K : ℝ) * (S / K) = S := by field_simp
  have h0 : 0 ≤ S / K := by positivity
  have p : Par (E := E) (fun _ => σ) (1 + χ * (S / K) ^ 2) (S / K) Sg 0 := par_const h0 h1 hσ (by rwa [add_sub_cancel_left])
  obtain ⟨j1, j2⟩ := mean_Gf S (cc / 12 * σ ^ 2) χ x
  obtain ⟨-, i1⟩ := gr_dir (EW_gr h hD p Sg0 gr_one K) x
  have i2 : Integrable (fun u : Dir E => EW L0 (fun _ => σ) (1 + χ * (S / K) ^ 2) (S / K) K (fun _ => 1) (x, u) - 1) (unif E) := i1.sub (integrable_const _)
  rw [Wk_one, dn_eq h hD p Sg0 K x, ← j2]
  have e : ∫ u, EW L0 (fun _ => σ) (1 + χ * (S / K) ^ 2) (S / K) K (fun _ => 1) (x, u) ∂unif E - 1 -
      (S / K) ^ 2 * ∫ u, (Gf (cc / 12 * σ ^ 2 - χ) (fl L0 S (x, u)) - Gf (cc / 12 * σ ^ 2 - χ) (x, u)) ∂unif E =
      ∫ u, (EW L0 (fun _ => σ) (1 + χ * (S / K) ^ 2) (S / K) K (fun _ => 1) (x, u) - 1 -
        (S / K) ^ 2 * (Gf (cc / 12 * σ ^ 2 - χ) (fl L0 S (x, u)) - Gf (cc / 12 * σ ^ 2 - χ) (x, u))) ∂unif E := by
    rw [integral_sub i2 (j1.const_mul _), integral_sub i1 (integrable_const _), integral_const, probReal_univ, one_smul, integral_const_mul]
  rw [e]
  refine CausticRate.mean_le fun u => ?_
  have k := H σ χ (S / K) hσ hχ h0 h1 hχt K Kh.le (x, u)
  rw [Kh, show cc * σ ^ 2 / 12 = cc / 12 * σ ^ 2 by ring] at k
  exact k.trans (le_of_eq (mul_comm _ _))

/-- **The adjoint of the noisy chain** on functions of the class. -/
theorem adj_noise (hD : 2 ≤ Module.finrank ℝ E) {Sg X S C B : ℝ} (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (S0 : 0 < S) (C0 : 0 ≤ C) (B0 : 0 ≤ B) : ∃ A' B' : ℝ, 0 ≤ A' ∧ 0 ≤ B' ∧
    ∀ F : E → ℝ, Continuous F → Sm C B (fun z : Phase E => F z.1) → ∀ K : ℕ, 0 < K → S / K ≤ 1 → ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → |χ * (S / K) ^ 2| ≤ 1 → ∀ x : E,
      |adj ((unif E).prod (noise E K)) (Fk L0 (fun _ => 1) S K σ χ K) (Wk L0 (fun _ => 1) S K σ χ K) F x - ∫ y, F y ∂Pk L0 S x| ≤
        A' * exp (B' * ‖x‖) * ((S / K) ^ 2 + S / K * σ ^ 2) := by
  obtain ⟨A, B', A0, B0', H⟩ := run_err (E := E) hD Sg0 X0 B0 S0.le
  refine ⟨C * A, B', by positivity, B0', fun F cF hF K hK h1 σ χ hσ hχ hχt x => ?_⟩
  have h := tame_L0 (E := E)
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have Kh : (K : ℝ) * (S / K) = S := by field_simp
  have h0 : 0 ≤ S / K := by positivity
  have p : Par (E := E) (fun _ => σ) (1 + χ * (S / K) ^ 2) (S / K) Sg 0 := par_const h0 h1 hσ (by rwa [add_sub_cancel_left])
  have ha : |1 + χ * (S / K) ^ 2 - 1| ≤ X * (S / K) ^ 2 := by
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg (S / (K : ℝ)))]; exact mul_le_mul_of_nonneg_right hχ (sq_nonneg _)
  have gF : Gr fun z : Phase E => F z.1 := hF.gr C0 B0
  obtain ⟨-, i1⟩ := gr_dir (EW_gr h hD p Sg0 gF K) x
  have i2 : Integrable (fun u : Dir E => F (fl (L0 : E → ℝ) S (x, u)).1) (unif E) :=
    int_cont (f := fun z => F (fl (L0 : E → ℝ) S z).1) (cF.comp (continuous_fst.comp (cont_fl h S))) x
  rw [Fk_one, Wk_one, adj_eq h hD p Sg0 K gF x, int_Pk h S cF.measurable, ← integral_sub i1 i2]
  refine CausticRate.mean_le fun u => ?_
  have k := H C _ C0 hF σ _ (S / K) p ha K Kh.le (x, u)
  rw [Kh] at k
  refine k.trans (le_of_eq ?_)
  ring

/-! ### The bias -/

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
theorem sq_sm : ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ Sm C B fun z : Phase E => ‖z.1‖ ^ 2 :=
  Sm.of_red (E := E) (g := Prod.fst) (fun z => by simp only [red]; rw [abs_of_nonneg (sq_nonneg _)])
    (fun b p p' h h' => by
      have : |p.1 - p'.1| ≤ ‖p - p'‖ := norm_fst_le (p - p')
      have b0 : 0 ≤ b := (abs_nonneg _).trans h
      nlinarith [norm_nonneg (p - p')])
    fun b p p₁ p₂ h => by
      have : |p₁.1 + p₂.1 - 2 * p.1| ≤ ‖p₁ + p₂ - (2 : ℝ) • p‖ := norm_fst_le (p₁ + p₂ - (2 : ℝ) • p)
      have b0 : 0 ≤ b := (abs_nonneg _).trans h
      nlinarith [norm_nonneg (p₁ + p₂ - (2 : ℝ) • p), sq_nonneg ‖p₁ - p‖, sq_nonneg ‖p₂ - p‖]

omit [Nontrivial E] in
/-- The density correction belongs to the class, uniformly in the noise level and the score factor. -/
theorem an_sm {a : E → ℝ} {C B : ℝ} (C0 : 0 ≤ C) (B0 : 0 ≤ B) (ha : Sm C B fun z : Phase E => a z.1) (Θ : ℝ) : ∃ C' B' : ℝ, 0 ≤ C' ∧ 0 ≤ B' ∧
    ∀ θ χ : ℝ, |θ - χ| ≤ Θ → Sm C' B' fun z : Phase E => an L0 a (fun x => L0 x - ∫ y, L0 y ∂pos (L0 : E → ℝ)) θ χ z.1 := by
  obtain ⟨C₂, B₂, C20, B20, h2⟩ := sq_sm (E := E)
  obtain ⟨k, hk⟩ : ∃ k, k = Module.finrank ℝ E / 2 * log (2 * π) - ∫ y, L0 y ∂pos (L0 : E → ℝ) := ⟨_, rfl⟩
  have h3 := (h2.smul (1 / 2)).add (by positivity) B20 (abs_nonneg k) le_rfl (Sm.const k)
  refine ⟨C + |Θ| * (|(1 / 2 : ℝ)| * C₂ + |k|), B + (B₂ + 0), by positivity, by positivity, fun θ χ hθ => ?_⟩
  have h4 := ha.add C0 B0 (by positivity) (by positivity) (h3.smul (θ - χ))
  have h5 := h4.mono (by positivity) (C' := C + |Θ| * (|(1 / 2 : ℝ)| * C₂ + |k|)) (by have := hθ.trans (le_abs_self Θ); gcongr) le_rfl
  have e : (fun z : Phase E => an L0 a (fun x => L0 x - ∫ y, L0 y ∂pos (L0 : E → ℝ)) θ χ z.1) = fun z => a z.1 + (θ - χ) * (1 / 2 * ‖z.1‖ ^ 2 + k) := by
    funext z; rw [an, hk, L0]; ring
  rw [e]; exact h5

/-- **`thm:gauss` and `prop:detemper`(ii) in one statement.** The standard Gaussian in dimension `D ≥ 3`, `0 < S < π √((D-1)/3)`, `K` DKD steps of size `h = S/K` with
the scores `(1 + χ h²)(s(x) + σ ζ)`. For all large `K` the chain has exactly one stationary law `μ K σ χ`, with geometric convergence that is uniform in `K`, `σ` and `χ`,
and the bias is `h² ∫ a f dπ + (c σ²/12 - χ) h² Cov(f, L)` up to `C₁ (h⁴ + (σ² + |χ|) h³)`. The function `a` is the one of `thm:gauss-clean`. -/
theorem noise_rate (hD : 3 ≤ Module.finrank ℝ E) {S lam Sg X : ℝ} (hS : S ∈ Ioo 0 (π * √(((Module.finrank ℝ E : ℝ) - 1) / 3))) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg)
    (X0 : 0 ≤ X) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Erg (Nr (L0 : E → ℝ) S K σ (1 + χ * (S / K) ^ 2) K) (wt lam) C ρ M' (μ K σ χ)) ∧
      Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ χ - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * ∫ x, a x * f x ∂stdGaussian E - (cc / 12 * σ ^ 2 - χ) * (S / K) ^ 2 * covL L0 f| ≤
          C₁ * ((S / K) ^ 4 + (σ ^ 2 + |χ|) * (S / K) ^ 3) := by
  have hD2 : 2 ≤ Module.finrank ℝ E := by omega
  have S0 := hS.1
  rw [← CausticRate.sturm_len hD2] at hS
  have h := tame_L0 (E := E)
  haveI := h.prob
  obtain ⟨c0, c1⟩ := c_bounds hD2
  obtain ⟨C, ρ, M', K₀, μ, a, Er, pa, -⟩ := BiasNoise.gauss_step (E := E) hD S0 l0 Sg0 X0
  obtain ⟨-, q₁, K₂, C₅, ρ₅, M₅, K₃, hE⟩ := uerg_radial (E := E) rot_L0 h hD S0 Sg0 le_rfl l0
  obtain ⟨K₄, k4, H4⟩ := large (E := E) (Sg := Sg) S0 X0 zero_le_one le_rfl lev_one
  obtain ⟨A, ba⟩ := pa.bd
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (ba 0)) (wt_pos _ _)
  have a0 := pa.mean
  rw [pos_L0] at a0
  obtain ⟨C₂, B₂, C20, B20, r1, r2⟩ := reg hD hS l0 pa.cont ba pa.eq a0
  obtain ⟨C₃, B₃, C30, B30, sa⟩ := Sm.of_pos A0 l0.le C20 B20 ba r1 r2
  obtain ⟨C₄, B₄, C40, B40, sn⟩ := an_sm C30 B30 sa (Sg ^ 2 + X)
  obtain ⟨Ad, Bd, Ad0, Bd0, hd⟩ := dens_noise (E := E) hD2 Sg0 X0 S0
  obtain ⟨Aa, Ba, Aa0, Ba0, haa⟩ := adj_noise (E := E) hD2 Sg0 X0 S0 C40 B40
  have pn := pot_L (E := E) h l0 S
  obtain ⟨A', bn⟩ := pn.bd
  have en : ∀ x : E, (L0 x - ∫ y, L0 y ∂pos (L0 : E → ℝ)) - ∫ y, (L0 y - ∫ y, L0 y ∂pos (L0 : E → ℝ)) ∂Pk L0 S x =
      nsrc L0 S (fun x => (fun _ : E => (1 : ℝ)) x ^ 2) x := by simpa only [one_pow] using pn.eq
  have hT : ∀ C : ℝ, Integrable (fun x : E => exp (C * ‖x‖)) (pos (L0 : E → ℝ)) := h.expint
  have Id : 0 ≤ ∫ x : E, exp ((Bd + lam) * ‖x‖) ∂pos (L0 : E → ℝ) := integral_nonneg fun _ => (exp_pos _).le
  have Ia : 0 ≤ ∫ x : E, exp ((Ba + lam) * ‖x‖) ∂pos (L0 : E → ℝ) := integral_nonneg fun _ => (exp_pos _).le
  obtain ⟨Cc, hCc⟩ : ∃ Cc, Cc = |C / (1 - ρ)| := ⟨_, rfl⟩
  refine ⟨C, ρ, M', max K₀ (max K₃ K₄), μ, a, fun K hK => Er K ((le_max_left _ _).trans hK), pa,
    Cc * (Ad * (∫ x : E, exp ((Bd + lam) * ‖x‖) ∂pos (L0 : E → ℝ)) + Aa * ∫ x : E, exp ((Ba + lam) * ‖x‖) ∂pos (L0 : E → ℝ)),
    by rw [hCc]; positivity, fun K hK σ χ hσ hχ f mf hf => ?_⟩
  have hK0 : K₀ ≤ K := (le_max_left _ _).trans hK
  have hK3 : K₃ ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans hK)
  have hK4 : K₄ ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans hK)
  have hKp : 0 < K := by omega
  obtain ⟨tp, t1, H5⟩ := H4 K hK4
  obtain ⟨-, -, hχt⟩ := H5 σ χ hσ hχ
  have hχ1 : |χ * (S / K) ^ 2| ≤ 1 := hχt.trans (by norm_num)
  have ET : Erg (Nk (L0 : E → ℝ) (fun _ => 1) S K σ χ K) (wt lam) C ρ M' (μ K σ χ) := by rw [Nk_Nr]; exact Er K hK0 σ χ hσ hχ
  have DT : Drift (Nk (L0 : E → ℝ) (fun _ => 1) S K σ χ K) (wt lam) q₁ K₂ := by
    have c' := abs_le.mp hχt
    rw [Nk_nF]
    exact (hE K hK3 _ (by simpa only [mul_one] using rad_const (E := E) Sg σ hσ) _ (by linarith [c'.1]) (by linarith [c'.2])).1
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = cc / 12 * σ ^ 2 := ⟨_, rfl⟩
  have θb : |θ - χ| ≤ Sg ^ 2 + X := by
    refine (abs_sub _ _).trans (add_le_add ?_ hχ)
    have s2 : σ ^ 2 ≤ Sg ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hσ 2
    rw [hθ, abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_right c1 (sq_nonneg σ)
    linarith [sq_nonneg σ]
  have R := rev_k (E := E) h (g := fun _ => (1 : ℝ)) measurable_const S K σ χ K
  have mV : Measurable (wt lam : E → ℝ) := meas_wt lam
  have V1 : ∀ x : E, 1 ≤ wt lam x := one_le_wt l0.le
  obtain ⟨b, hb⟩ : ∃ b : E → ℝ, b = an L0 a (fun x => L0 x - ∫ y, L0 y ∂pos (L0 : E → ℝ)) θ χ := ⟨_, rfl⟩
  have cb : Continuous b := by rw [hb]; exact an_cont h pa.cont pn.cont θ χ
  have sb : Sm C₄ B₄ fun z : Phase E => b z.1 := by rw [hb]; exact sn θ χ θb
  obtain ⟨Ab, Ab0, hAb⟩ : ∃ Ab, 0 ≤ Ab ∧ ∀ x : E, |b x| ≤ Ab * wt lam x := by
    refine ⟨A + |θ| * A' + |χ| * A', ?_, fun x => ?_⟩
    · have : 0 ≤ A' := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (bn 0)) (wt_pos _ _)
      positivity
    · rw [hb, an]
      refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      rw [abs_mul, abs_mul]
      have k1 := mul_le_mul_of_nonneg_left (bn x) (abs_nonneg θ)
      have k2 := mul_le_mul_of_nonneg_left (bn x) (abs_nonneg χ)
      have k3 := ba x
      linarith
  have eb : ∀ x, b x - ∫ y, b y ∂Pk L0 S x = qn L0 S (fun _ => 1) θ χ x := by rw [hb]; exact an_solve h pa.cont pn.cont pa.eq en θ χ
  have b0 : ∫ x, b x ∂pos (L0 : E → ℝ) = 0 := by
    rw [hb]
    exact an_mean h l0 (A := max A A') pa.cont pn.cont (fun x => (ba x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (wt_pos _ _).le))
      (fun x => (bn x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (wt_pos _ _).le)) pa.mean pn.mean θ χ
  have mw : Measurable (dn ((unif E).prod (noise E K)) (Wk (L0 : E → ℝ) (fun _ => 1) S K σ χ K)) :=
    ((R.mW.neg.exp).stronglyMeasurable.integral_prod_right').measurable
  have ma' : Measurable (adj ((unif E).prod (noise E K)) (Fk L0 (fun _ => 1) S K σ χ K) (Wk L0 (fun _ => 1) S K σ χ K) b) :=
    (((cb.measurable.comp R.mF).mul R.mW.neg.exp).stronglyMeasurable.integral_prod_right').measurable
  haveI := markov_Pk (E := E) h S
  haveI : IsMarkovKernel (Nk (L0 : E → ℝ) (fun _ => 1) S K σ χ K) := markov_ker R.mF
  have mb : Measurable fun x => ∫ y, b y ∂Pk L0 S x := (cb.measurable.stronglyMeasurable.integral_kernel).measurable
  have mq : Measurable (qn (L0 : E → ℝ) S (fun _ => 1) θ χ) := by
    have e : qn (L0 : E → ℝ) S (fun _ => 1) θ χ = fun x => b x - ∫ y, b y ∂Pk L0 S x := funext fun x => (eb x).symm
    rw [e]; exact cb.measurable.sub mb
  have iVV : Integrable (fun p : E × (Dir E × (Fin K → E)) => wt lam p.1 * wt lam (Fk L0 (fun _ => 1) S K σ χ K p)) ((pos L0).prod ((unif E).prod (noise E K))) := by
    have i := ((hT (2 * lam)).const_mul (exp (lam * S))).comp_fst ((unif E).prod (noise E K))
    refine i.mono' ((mV.comp measurable_fst).mul (mV.comp R.mF)).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_pos (wt_pos _ _) (wt_pos _ _)).le]
    simp only [wt]
    rw [← exp_add, ← exp_add]
    refine exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (path_k (L := (L0 : E → ℝ)) (g := fun _ => 1) S0.le K σ χ le_rfl p) l0.le
    linarith
  have dd := hd K hKp t1 σ χ hσ hχ hχ1
  rw [← hθ] at dd
  obtain ⟨j1, k1⟩ := CausticRate.weighted_le (lam := lam) hT ((mw.sub_const 1).sub (mq.const_mul ((S / K) ^ 2))) dd
  obtain ⟨j2, k2⟩ := CausticRate.weighted_le (lam := lam) hT (ma'.sub mb) (haa b cb sb K hKp t1 σ χ hσ hχ hχ1)
  have ia : Integrable (fun x => |b x| * wt lam x) (pos L0) :=
    (CausticRate.weighted_le (lam := lam) hT cb.measurable (C := Ab) (B := lam) (k := 1) fun x => by rw [mul_one]; exact hAb x).1
  have main := ET.bias DT (hT lam) (κ := (S / K) ^ 2) (sq_nonneg _)
    (w := dn ((unif E).prod (noise E K)) (Wk L0 (fun _ => 1) S K σ χ K)) (a := b)
    (a' := adj ((unif E).prod (noise E K)) (Fk L0 (fun _ => 1) S K σ χ K) (Wk L0 (fun _ => 1) S K σ χ K) b)
    (b := fun x => ∫ y, b y ∂Pk L0 S x) (q := qn L0 S (fun _ => 1) θ χ)
    (fun G mG ⟨B, hG⟩ => (R.pairing mV V1 iVV cb.measurable hAb mG hG).1) (fun G mG ⟨B, hG⟩ => (R.pairing mV V1 iVV cb.measurable hAb mG hG).2)
    eb b0 cb.measurable mw ma' mb j1 ia j2 mf hf
  have ep : ∫ x, b x * f x ∂pos (L0 : E → ℝ) = ∫ x, a x * f x ∂pos (L0 : E → ℝ) + (θ - χ) * covL L0 f := by
    rw [hb, an_pair h l0 pa pn θ χ mf hf, (covL_eq h l0 mf (A := 1) fun x => by rw [one_mul]; exact hf x).2]; ring
  rw [ep, pos_L0] at main
  rw [← hθ]
  have r0 : 0 < 1 - ρ := by linarith [ET.r1]
  have eC : C / (1 - ρ) = Cc := by rw [hCc, abs_of_nonneg (div_nonneg ET.C0.le r0.le)]
  rw [eC] at main
  have Cc0 : 0 ≤ Cc := by rw [hCc]; positivity
  rw [pos_L0] at k1 k2 Id Ia ⊢
  obtain ⟨t, ht⟩ : ∃ t, t = S / K := ⟨_, rfl⟩
  rw [← ht] at main k1 k2 tp ⊢
  have t2p := sq_nonneg t
  have w1 : t ^ 2 * (t ^ 2 + t * σ ^ 2) ≤ t ^ 4 + (σ ^ 2 + |χ|) * t ^ 3 := by
    have : 0 ≤ |χ| * t ^ 3 := by positivity
    linarith
  refine le_trans (le_of_eq ?_) (main.trans ?_)
  · congr 1; ring
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Cc0
    have k3 := mul_le_mul_of_nonneg_left k2 t2p
    have k4 := mul_le_mul_of_nonneg_left w1 (mul_nonneg Aa0 Ia)
    refine (add_le_add k1 k3).trans ?_
    linarith

/-- **`thm:gauss`.** The standard Gaussian in dimension `D ≥ 3`, `0 < S < π √((D-1)/3)`, scores `s(x) + σ ζ`: the bias is `h² ∫ a f dπ + η Cov(f, L)` with
`η = c σ² h²/12`, up to `C₁ (h⁴ + σ² h³)`, uniformly over `|σ| ≤ σ̄` and the measurable `f` with `|f| ≤ e^{λ|x|}`. -/
theorem gauss_rate (hD : 3 ≤ Module.finrank ℝ E) {S lam Sg : ℝ} (hS : S ∈ Ioo 0 (π * √(((Module.finrank ℝ E : ℝ) - 1) / 3))) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Erg (Nc (L0 : E → ℝ) S K σ) (wt lam) C ρ M' (μ K σ)) ∧ Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * ∫ x, a x * f x ∂stdGaussian E - σ ^ 2 * cc * (S / K) ^ 2 / 12 * covL L0 f| ≤
          C₁ * ((S / K) ^ 4 + σ ^ 2 * (S / K) ^ 3) := by
  obtain ⟨C, ρ, M', K₀, μ, a, h1, pa, C₁, C10, h2⟩ := noise_rate (E := E) hD hS l0 Sg0 le_rfl (X := 0)
  refine ⟨C, ρ, M', K₀, fun K σ => μ K σ 0, a, fun K hK σ hσ => ?_, pa, C₁, C10, fun K hK σ hσ f mf hf => ?_⟩
  · have := h1 K hK σ 0 hσ (by simp)
    rwa [← Nk_Nr, Nk_one] at this
  · have := h2 K hK σ 0 hσ (by simp) f mf hf
    rw [abs_zero, add_zero] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; ring

/-- **`prop:detemper`(ii).** Under the hypotheses of `thm:gauss` let every score be multiplied by `1 + η`, `η = σ² c h²/12`. The bias is `h² ∫ a f dπ` up to
`C₁ (h⁴ + σ² h³)`, with the same function `a`, so the term `η Cov(f, L)` is absent. -/
theorem detemper_rate (hD : 3 ≤ Module.finrank ℝ E) {S lam Sg : ℝ} (hS : S ∈ Ioo 0 (π * √(((Module.finrank ℝ E : ℝ) - 1) / 3))) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Erg (Nr (L0 : E → ℝ) S K σ (1 + σ ^ 2 * cc * (S / K) ^ 2 / 12) K) (wt lam) C ρ M' (μ K σ)) ∧
      Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * ∫ x, a x * f x ∂stdGaussian E| ≤ C₁ * ((S / K) ^ 4 + σ ^ 2 * (S / K) ^ 3) := by
  obtain ⟨c0, c1⟩ := c_bounds (E := E) (by omega)
  obtain ⟨C, ρ, M', K₀, μ, a, h1, pa, C₁, C10, h2⟩ := noise_rate (E := E) hD hS l0 Sg0 (X := cc / 12 * Sg ^ 2) (by positivity)
  have e : ∀ (K : ℕ) (σ : ℝ), 1 + cc / 12 * σ ^ 2 * (S / K) ^ 2 = 1 + σ ^ 2 * cc * (S / K) ^ 2 / 12 := fun K σ => by ring
  refine ⟨C, ρ, M', K₀, fun K σ => μ K σ (cc / 12 * σ ^ 2), a, fun K hK σ hσ => ?_, pa, 2 * C₁, by positivity, fun K hK σ hσ f mf hf => ?_⟩
  · have := h1 K hK σ _ hσ (theta_bd hσ)
    rwa [e] at this
  · have r := h2 K hK σ _ hσ (theta_bd hσ) f mf hf
    rw [sub_self, zero_mul, zero_mul, sub_zero, abs_of_nonneg (show 0 ≤ cc / 12 * σ ^ 2 by positivity)] at r
    refine r.trans ?_
    have t0 : 0 ≤ S / K := div_nonneg hS.1.le (Nat.cast_nonneg K)
    have k : cc * (C₁ * (σ ^ 2 * (S / K) ^ 3)) ≤ 1 * (C₁ * (σ ^ 2 * (S / K) ^ 3)) := mul_le_mul_of_nonneg_right c1 (by positivity)
    have k1 : 0 ≤ C₁ * (S / K) ^ 4 := by positivity
    have k2 : 0 ≤ C₁ * (σ ^ 2 * (S / K) ^ 3) := by positivity
    linarith

/-- The function `a` is the same in `thm:gauss-clean`, `thm:gauss` and `prop:detemper`(ii): the equation, the growth bound and the mean determine it. -/
theorem same_a (hD : 3 ≤ Module.finrank ℝ E) {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) {a a' : E → ℝ} (h : Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a)
    (h' : Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a') : a = a' := by
  obtain ⟨⟨q₀, K₁, C, ρ, M', D, Er⟩, -⟩ := uerg_radial (E := E) (sb := 0) (Ls := 0) rot_L0 tame_L0 hD S0 le_rfl le_rfl l0
  exact h.unique tame_L0 D Er h'

/-- The hypotheses hold for `D = 3`, `S = 1`, `λ = 1` and `σ̄ = 1`. -/
theorem instance_three : ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure (EuclideanSpace ℝ (Fin 3)), ∃ a : EuclideanSpace ℝ (Fin 3) → ℝ,
    (∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ 1 → Erg (Nc (L0 : EuclideanSpace ℝ (Fin 3) → ℝ) 1 K σ) (wt 1) C ρ M' (μ K σ)) ∧
      Pot (L0 : EuclideanSpace ℝ (Fin 3) → ℝ) 1 1 (src L0 (DKD 1) 1) a ∧
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ 1 → ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ, Measurable f → (∀ x, |f x| ≤ wt 1 x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂stdGaussian _ - (1 / K) ^ 2 * ∫ x, a x * f x ∂stdGaussian _ -
          σ ^ 2 * (cod (EuclideanSpace ℝ (Fin 3)) : ℝ)⁻¹ * (1 / K) ^ 2 / 12 * covL L0 f| ≤ C₁ * ((1 / K) ^ 4 + σ ^ 2 * (1 / K) ^ 3) := by
  refine gauss_rate (E := EuclideanSpace ℝ (Fin 3)) (by simp) ⟨one_pos, ?_⟩ one_pos zero_le_one
  rw [finrank_euclideanSpace_fin]
  have h1 : (1 / 2 : ℝ) ≤ √((((3 : ℕ) : ℝ) - 1) / 3) := by
    refine Real.le_sqrt_of_sq_le ?_
    norm_num
  nlinarith [Real.pi_gt_three]

end RTS.CausticNoise
