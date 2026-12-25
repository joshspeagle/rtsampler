import RTS.Bias.NoisyChain.NoisyBiasSource

/-!
# Density and adjoint of the chain with noise (paper: `thm:gauss`, `res:tempering`, `res:state-noise`)

`Nk L g S K σ χ k` is the kernel of `k` DKD steps of size `h = S/K` with a uniform initial direction, the noise level `σ g(x)` and the score factor
`1 + χ h²`. For `k = K` it is the refreshed chain. Uniformly in `|σ| ≤ σ̄`, `|χ| ≤ X`, `k ≤ K` and in `x` on bounded sets:

* `dn_conv`: the mean of `e^{-W}` is `1 + h² q(x) + o(h²)` with `q = E_u[φ(z_T) - φ(z_0)] + (c σ²/12) E_u ∫₀^T g² s·u - χ (L - P_T L)`, `T = k h`.
* `adj_conv`: the adjoint of the kernel applied to a continuous function `f` tends to `P_T f`.

`dn_bd` and `adj_bd` are bounds with exponential growth in `x`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

set_option linter.unusedSectionVars false

namespace RTS.BiasExp

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasTame BiasOne BiasRun BiasPath AvgGauss BiasSource BiasMain BiasPot BiasErgodic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

/-- The position after `k` steps of size `S/K` with the noise level `σ g(x)` and the score factor `1 + χ (S/K)²`. -/
noncomputable def Fk (L g : E → ℝ) (S : ℝ) (K : ℕ) (σ χ : ℝ) (k : ℕ) : E × (Dir E × (Fin k → E)) → E :=
  endp (gn (scr L) (fun x => σ * g x) (1 + χ * (S / K) ^ 2)) (DKD (S / K)) k

/-- The energy error of these steps. -/
noncomputable def Wk (L g : E → ℝ) (S : ℝ) (K : ℕ) (σ χ : ℝ) (k : ℕ) : E × (Dir E × (Fin k → E)) → ℝ :=
  eerr L (gn (scr L) (fun x => σ * g x) (1 + χ * (S / K) ^ 2)) (DKD (S / K)) k

/-- The kernel of `k` steps with a uniform initial direction. -/
noncomputable def Nk (L g : E → ℝ) (S : ℝ) (K : ℕ) (σ χ : ℝ) (k : ℕ) : Kernel E E := ker ((unif E).prod (noise E k)) (Fk L g S K σ χ k)

/-- The leading term of the density of `k` steps, `T = k S/K`. Here `θ` stands for `c σ²/12`. -/
noncomputable def qn (L : E → ℝ) (T : ℝ) (g : E → ℝ) (θ χ : ℝ) (x : E) : ℝ :=
  src L (DKD 1) T x + θ * nsrc L T (fun x => g x ^ 2) x - χ * nsrc L T (fun _ => 1) x

variable {L : E → ℝ} {g : E → ℝ} {m b M Γ γ sb Ls S Sg X : ℝ}

/-- The parameters are admissible for all large `K`. -/
theorem large (S0 : 0 < S) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (hg : Lev g sb Ls) : ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, 0 < S / K ∧ S / K ≤ 1 ∧
    ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Par (fun x => σ * g x) (1 + χ * (S / K) ^ 2) (S / K) (Sg * sb) (Sg * Ls) ∧
      |1 + χ * (S / K) ^ 2 - 1| ≤ X * (S / K) ^ 2 ∧ |χ * (S / K) ^ 2| ≤ 1 / 2 := by
  obtain ⟨K₁, k1⟩ := exists_nat_ge (S * (2 * X + 1))
  refine ⟨K₁ + 1, by omega, fun K hK => ?_⟩
  have K0' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have k2 : (K₁ : ℝ) ≤ K := by exact_mod_cast (by omega : K₁ ≤ K)
  have small : S / K * (2 * X + 1) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ K0']; linarith
  obtain ⟨t, ht⟩ : ∃ t, t = S / K := ⟨_, rfl⟩
  have tp : 0 < t := by rw [ht]; positivity
  rw [← ht] at small ⊢
  have t1 : t ≤ 1 := by nlinarith [mul_nonneg tp.le X0]
  have Xt : X * t ^ 2 ≤ 1 / 2 := by nlinarith [mul_nonneg tp.le X0]
  refine ⟨tp, t1, fun σ χ hσ hχ => ?_⟩
  have ha : |χ * t ^ 2| ≤ X * t ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact mul_le_mul_of_nonneg_right hχ (sq_nonneg t)
  have ha' : |1 + χ * t ^ 2 - 1| ≤ X * t ^ 2 := by rwa [add_sub_cancel_left]
  exact ⟨⟨lev_smul hg hσ sb0 Ls0, tp.le, t1, ha'.trans (by linarith)⟩, ha', ha.trans Xt⟩

/-- The length of `k ≤ K` steps. -/
theorem len_le {K k : ℕ} (K0 : 0 < K) (S0 : 0 ≤ S) (hk : k ≤ K) : 0 ≤ (k : ℝ) * (S / K) ∧ (k : ℝ) * (S / K) ≤ S := by
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have hk' : (k : ℝ) ≤ K := by exact_mod_cast hk
  refine ⟨by positivity, ?_⟩
  calc (k : ℝ) * (S / K) ≤ K * (S / K) := by gcongr
    _ = S := by field_simp

variable [Nontrivial E]

theorem int_cont {f : Phase E → ℝ} (cf : Continuous f) (x : E) : Integrable (fun u : Dir E => f (x, u)) (unif E) := by
  obtain ⟨B, B0, hB⟩ := phase_bdd cf ‖x‖
  exact (int_dir (cf.measurable.comp measurable_prodMk_left) fun u => hB (x, u) le_rfl).1

theorem gr_dir {F : Phase E → ℝ} (hF : Gr F) (x : E) : (Measurable fun u : Dir E => F (x, u)) ∧ Integrable (fun u : Dir E => F (x, u)) (unif E) := by
  obtain ⟨mF, A, B, A0, B0, hb⟩ := hF
  have m1 : Measurable fun u : Dir E => F (x, u) := mF.comp measurable_prodMk_left
  exact ⟨m1, (int_dir m1 (A := A * exp (B * ‖x‖)) fun u => hb (x, u)).1⟩

/-- The mean over the direction of the limit in `weight_conv`. -/
theorem wlim_int (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {T : ℝ} (T0 : 0 ≤ T) (cg : Continuous g) (θ χ : ℝ) (x : E) :
    Integrable (fun u : Dir E => wlim L T g θ χ (x, u)) (unif E) ∧ ∫ u, wlim L T g θ χ (x, u) ∂unif E = qn L T g θ χ x := by
  have cg2 : Continuous fun x => g x ^ 2 := cg.pow 2
  have i1 := int_cont (along_cont h T (F3_cont h)) x
  have i2 := (int_cont (along_cont h T (pw_cont h cg2)) x).const_mul θ
  have i3 := (int_cont (along_cont h T (pw_cont h (continuous_const (y := (1 : ℝ))))) x).const_mul χ
  refine ⟨(i2.sub i3).sub i1, ?_⟩
  have e1 : src L (DKD 1) T x = -∫ u, along L T (ShadowThird.F3 L) (x, u) ∂unif E := by
    rw [← MeasureTheory.integral_neg, src]
    exact integral_congr_ae (.of_forall fun u => (along_F3 h hD T0 (x, u)).symm)
  have e2 : ∫ u, wlim L T g θ χ (x, u) ∂unif E = (θ * nsrc L T (fun x => g x ^ 2) x - χ * nsrc L T (fun _ => 1) x) -
      ∫ u, along L T (ShadowThird.F3 L) (x, u) ∂unif E := by
    rw [nsrc, nsrc, ← integral_const_mul, ← integral_const_mul, ← integral_sub i2 i3]
    exact integral_sub (i2.sub i3) i1
  rw [e2, qn, e1]; ring

theorem dn_conv (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls)
    (hg : Lev g sb Ls) {R : ℝ} (R0 : 0 ≤ R) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ k ≤ K, ∀ x : E, ‖x‖ ≤ R →
      |(dn ((unif E).prod (noise E k)) (Wk L g S K σ χ k) x - 1) / (S / K) ^ 2 - qn L (k * (S / K)) g (nn⁻¹ / 12 * σ ^ 2) χ x| ≤ ε := by
  obtain ⟨K₁, k1, -, H⟩ := weight_conv h hD S0 Sg0 X0 R0 sb0 Ls0 hg ε0
  obtain ⟨K₂, k2, H2⟩ := large (Sg := Sg) S0 X0 sb0 Ls0 hg
  refine ⟨max K₁ K₂, k1.trans (le_max_left _ _), fun K hK σ χ hσ hχ k hk x hx => ?_⟩
  have K1 := (le_max_left _ _).trans hK
  obtain ⟨tp, -, H3⟩ := H2 K ((le_max_right _ _).trans hK)
  obtain ⟨p, ha, -⟩ := H3 σ χ hσ hχ
  have sb0' : 0 ≤ Sg * sb := by positivity
  have cg := lev_cont hg Ls0
  obtain ⟨j1, j2⟩ := wlim_int h hD (len_le (by omega) S0.le hk).1 cg (nn⁻¹ / 12 * σ ^ 2) χ x
  obtain ⟨-, i1⟩ := gr_dir (EW_gr h hD p sb0' gr_one k) x
  have i2 : Integrable (fun u : Dir E => (EW L (fun x => σ * g x) (1 + χ * (S / K) ^ 2) (S / K) k (fun _ => 1) (x, u) - 1) / (S / K) ^ 2) (unif E) :=
    (i1.sub (integrable_const (1 : ℝ))).div_const ((S / K) ^ 2)
  rw [Wk, dn_eq h hD p sb0' k x, ← j2]
  have e : (∫ u, EW L (fun x => σ * g x) (1 + χ * (S / K) ^ 2) (S / K) k (fun _ => 1) (x, u) ∂unif E - 1) / (S / K) ^ 2 -
      ∫ u, wlim L (k * (S / K)) g (nn⁻¹ / 12 * σ ^ 2) χ (x, u) ∂unif E =
      ∫ u, ((EW L (fun x => σ * g x) (1 + χ * (S / K) ^ 2) (S / K) k (fun _ => 1) (x, u) - 1) / (S / K) ^ 2 -
        wlim L (k * (S / K)) g (nn⁻¹ / 12 * σ ^ 2) χ (x, u)) ∂unif E := by
    rw [integral_sub i2 j1, integral_div]
    congr 2
    rw [integral_sub i1 (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [e, ← Real.norm_eq_abs]
  have r := norm_integral_le_of_norm_le (integrable_const ε) (.of_forall fun u : Dir E =>
    (show ‖(EW L (fun x => σ * g x) (1 + χ * (S / K) ^ 2) (S / K) k (fun _ => 1) (x, u) - 1) / (S / K) ^ 2 -
      wlim L (k * (S / K)) g (nn⁻¹ / 12 * σ ^ 2) χ (x, u)‖ ≤ ε from H K K1 σ χ hσ hχ k hk (x, u) hx)) (μ := unif E)
  rwa [integral_const, probReal_univ, one_smul] at r

theorem dn_bd (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls)
    (hg : Lev g sb Ls) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ k ≤ K, ∀ x : E,
      |(dn ((unif E).prod (noise E k)) (Wk L g S K σ χ k) x - 1) / (S / K) ^ 2| ≤ A * exp (B * ‖x‖) := by
  have sb0' : 0 ≤ Sg * sb := by positivity
  obtain ⟨A, B, A0, B0, hW⟩ := weight_bound h hD sb0' (Sg * Ls) S0.le X0
  obtain ⟨K₂, k2, H2⟩ := large (Sg := Sg) S0 X0 sb0 Ls0 hg
  refine ⟨A, B, A0, B0, K₂, k2, fun K hK σ χ hσ hχ k hk x => ?_⟩
  obtain ⟨tp, -, H3⟩ := H2 K hK
  obtain ⟨p, ha, -⟩ := H3 σ χ hσ hχ
  have K0' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  obtain ⟨mE', i1⟩ := gr_dir (EW_gr h hD p sb0' gr_one k) x
  have e : ∫ u, EW L (fun x => σ * g x) (1 + χ * (S / K) ^ 2) (S / K) k (fun _ => 1) (x, u) ∂unif E - 1 =
      ∫ u, (EW L (fun x => σ * g x) (1 + χ * (S / K) ^ 2) (S / K) k (fun _ => 1) (x, u) - 1) ∂unif E := by
    rw [integral_sub i1 (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [Wk, dn_eq h hD p sb0' k x, e, abs_div, abs_of_pos (by positivity : 0 < (S / (K : ℝ)) ^ 2), div_le_iff₀ (by positivity)]
  have Kt := (len_le (by omega) S0.le hk).2
  refine (int_dir (mE'.sub_const 1) (A := (S / K) ^ 2 * (A * exp (B * ‖x‖))) fun u => (hW _ _ _ p ha k Kt (x, u)).2).2.trans (le_of_eq ?_)
  ring

theorem adj_conv (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls)
    (hg : Lev g sb Ls) {f : E → ℝ} (cf : Continuous f) (gf : Gr fun z : Phase E => f z.1) {R : ℝ} (R0 : 0 ≤ R) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ k ≤ K, ∀ x : E, ‖x‖ ≤ R →
      |adj ((unif E).prod (noise E k)) (Fk L g S K σ χ k) (Wk L g S K σ χ k) f x - ∫ y, f y ∂Pk L (k * (S / K)) x| ≤ ε := by
  have sb0' : 0 ≤ Sg * sb := by positivity
  have Ls0' : 0 ≤ Sg * Ls := by positivity
  obtain ⟨K₁, k1, -, H⟩ := avg_conv h hD S0 X0 R0 sb0' Ls0' (cf.comp continuous_fst) gf ε0
  obtain ⟨K₂, k2, H2⟩ := large (Sg := Sg) S0 X0 sb0 Ls0 hg
  refine ⟨max K₁ K₂, k1.trans (le_max_left _ _), fun K hK σ χ hσ hχ k hk x hx => ?_⟩
  obtain ⟨tp, -, H3⟩ := H2 K ((le_max_right _ _).trans hK)
  obtain ⟨p, ha, -⟩ := H3 σ χ hσ hχ
  have cE : Continuous fun z : Phase E => f (fl L (k * (S / K)) z).1 := cf.comp (continuous_fst.comp (cont_fl h _))
  have i2 := int_cont cE x
  obtain ⟨-, i1⟩ := gr_dir (EW_gr h hD p sb0' gf k) x
  rw [Fk, Wk, adj_eq h hD p sb0' k gf x, int_Pk h _ cf.measurable, ← integral_sub i1 i2, ← Real.norm_eq_abs]
  have pt : ∀ u : Dir E, ‖EW L (fun x => σ * g x) (1 + χ * (S / K) ^ 2) (S / K) k (fun z => f z.1) (x, u) - f (fl L (k * (S / K)) (x, u)).1‖ ≤ ε :=
    fun u => H K ((le_max_left _ _).trans hK) (fun x => σ * g x) _ p ha k hk (x, u) hx
  have r := norm_integral_le_of_norm_le (integrable_const ε) (.of_forall pt) (μ := unif E)
  rwa [integral_const, probReal_univ, one_smul] at r

theorem adj_bd (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls)
    (hg : Lev g sb Ls) {lam : ℝ} (l0 : 0 ≤ lam) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X →
      ∀ k ≤ K, ∀ (f : E → ℝ) (c : ℝ), Measurable f → 0 ≤ c → (∀ x, |f x| ≤ c * wt lam x) → ∀ x : E,
        |adj ((unif E).prod (noise E k)) (Fk L g S K σ χ k) (Wk L g S K σ χ k) f x| ≤ c * (A * exp (B * ‖x‖)) := by
  have sb0' : 0 ≤ Sg * sb := by positivity
  obtain ⟨A, B, A0, B0, hW⟩ := weight_bound h hD sb0' (Sg * Ls) S0.le X0
  obtain ⟨K₂, k2, H2⟩ := large (Sg := Sg) S0 X0 sb0 Ls0 hg
  refine ⟨exp (lam * S) * A, lam + B, by positivity, by positivity, K₂, k2, fun K hK σ χ hσ hχ k hk f c mf c0 hf x => ?_⟩
  obtain ⟨tp, -, H3⟩ := H2 K hK
  obtain ⟨p, ha, -⟩ := H3 σ χ hσ hχ
  have Kt := (len_le (by omega) S0.le hk).2
  have gf : Gr fun z : Phase E => f z.1 := ⟨mf.comp measurable_fst, c, lam, c0, l0, fun z => hf z.1⟩
  obtain ⟨mE', -⟩ := gr_dir (EW_gr h hD p sb0' gf k) x
  rw [Fk, Wk, adj_eq h hD p sb0' k gf x]
  refine (int_dir mE' (A := c * exp (lam * (‖x‖ + S)) * (A * exp (B * ‖x‖))) fun u => ?_).2.trans (le_of_eq ?_)
  · refine (EW_le h hD p sb0' k (B := c * exp (lam * (‖x‖ + S))) fun y hy => (hf y.1).trans ?_).trans ?_
    · have hy' : ‖y.1‖ ≤ ‖x‖ + k * (S / K) := hy
      have hy2 : ‖y.1‖ ≤ ‖x‖ + S := by linarith
      unfold wt; gcongr
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (hW _ _ _ p ha k Kt (x, u)).1
  · rw [show lam * (‖x‖ + S) = lam * S + lam * ‖x‖ by ring, add_mul lam B ‖x‖, exp_add, exp_add]; ring

/-- The adjoint is linear. -/
theorem adj_lin (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {K : ℕ} {σ χ sb' Ls' : ℝ}
    (p : Par (E := E) (fun x => σ * g x) (1 + χ * (S / K) ^ 2) (S / K) sb' Ls') (sb0 : 0 ≤ sb') (k : ℕ)
    {f₁ f₂ f₃ : E → ℝ} (g₁ : Gr fun z : Phase E => f₁ z.1) (g₂ : Gr fun z : Phase E => f₂ z.1) (g₃ : Gr fun z : Phase E => f₃ z.1) (c₂ c₃ : ℝ) (x : E) :
    adj ((unif E).prod (noise E k)) (Fk L g S K σ χ k) (Wk L g S K σ χ k) (fun y => f₁ y + c₂ * f₂ y - c₃ * f₃ y) x =
      adj ((unif E).prod (noise E k)) (Fk L g S K σ χ k) (Wk L g S K σ χ k) f₁ x +
        c₂ * adj ((unif E).prod (noise E k)) (Fk L g S K σ χ k) (Wk L g S K σ χ k) f₂ x -
          c₃ * adj ((unif E).prod (noise E k)) (Fk L g S K σ χ k) (Wk L g S K σ χ k) f₃ x := by
  have key : ∀ {f : E → ℝ}, (Gr fun z : Phase E => f z.1) →
      Integrable (fun θ => f (Fk L g S K σ χ k (x, θ)) * exp (-Wk L g S K σ χ k (x, θ))) ((unif E).prod (noise E k)) := fun {f} hf =>
    (int_prod h hD p sb0 k hf x).congr (.of_forall fun θ => mul_comm _ _)
  have i1 := key g₁
  have i2 := (key g₂).const_mul c₂
  have i3 := (key g₃).const_mul c₃
  have i12 : Integrable (fun θ => f₁ (Fk L g S K σ χ k (x, θ)) * exp (-Wk L g S K σ χ k (x, θ)) +
    c₂ * (f₂ (Fk L g S K σ χ k (x, θ)) * exp (-Wk L g S K σ χ k (x, θ)))) ((unif E).prod (noise E k)) := i1.add i2
  rw [adj, adj, adj, adj, ← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2, ← integral_sub i12 i3]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  simp only []
  ring

end RTS.BiasExp
