import RTS.Bias.NoisyChain.NoisyChainDensity
import RTS.Bias.RadialTargets.CleanBiasGaussian

/-!
# The bias of the chain with noisy scores (paper: `thm:gauss`, `res:tempering`, `res:state-noise`, `prop:detemper`)

`Nk L g S K σ χ K` is the refreshed chain with `K` DKD steps of size `h = S/K`, the noise level `σ g(x)` and the score factor `1 + χ h²`. If the chains are
geometrically ergodic with constants that do not depend on `K`, `σ` and `χ`, their stationary laws satisfy
`μ f = π f + h² [⟨a, f⟩ + (c σ²/12) ⟨a_g, f⟩ - χ Cov(f, L)] + o(h²)`,
uniformly over `|σ| ≤ σ̄`, `|χ| ≤ X` and all measurable `f` with `|f| ≤ e^{λ|x|}` (`noise_end`). Here `a - P a = E_u[φ(z_S) - φ(z_0)]` and
`a_g - P a_g = E_u ∫₀^S g(x_r)² s(x_r)·u_r dr`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

set_option linter.unusedSectionVars false

namespace RTS.BiasNoise

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasLimit BiasTame BiasOne BiasRun BiasPath BiasSource BiasMain
  BiasPot BiasErgodic BiasExp

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

variable {L : E → ℝ} {g : E → ℝ} {m b M Γ γ sb Ls S Sg X lam : ℝ}

/-- The density correction for the noise coefficient `θ = c σ²/12` and the score factor `1 + χ h²`. -/
noncomputable def an (L a aₙ : E → ℝ) (θ χ : ℝ) (x : E) : ℝ := a x + θ * aₙ x - χ * (L x - ∫ y, L y ∂pos L)

/-- The energy grows slower than every exponential weight. -/
theorem L_growth (h : Tame L m b M Γ γ) (l0 : 0 < lam) : ∃ A, 0 < A ∧ ∀ x, |L x| ≤ A * wt lam x := by
  have M0 := h.M0
  have s0 := norm_nonneg (scr L 0)
  obtain ⟨A', A0', hA'⟩ := quad_wt (E := E) l0
  refine ⟨(|L 0| + ‖scr L 0‖ + M + 1) * A', by positivity, fun x => ?_⟩
  have nx := norm_nonneg x
  have k := L_diff h 0 x
  rw [sub_zero, norm_zero, zero_add] at k
  have k2 : |L x| ≤ |L 0| + (‖scr L 0‖ + M * ‖x‖) * ‖x‖ := by
    have := abs_sub_abs_le_abs_sub (L x) (L 0); linarith
  have k3 : |L 0| + (‖scr L 0‖ + M * ‖x‖) * ‖x‖ ≤ (|L 0| + ‖scr L 0‖ + M + 1) * (1 + ‖x‖) ^ 2 := by
    have := abs_nonneg (L 0)
    nlinarith [mul_nonneg s0 nx, mul_nonneg M0.le nx, mul_nonneg this nx, mul_nonneg s0 (sq_nonneg ‖x‖), mul_nonneg M0.le (sq_nonneg ‖x‖),
      mul_nonneg this (sq_nonneg ‖x‖), sq_nonneg ‖x‖]
  calc |L x| ≤ (|L 0| + ‖scr L 0‖ + M + 1) * (1 + ‖x‖) ^ 2 := k2.trans k3
    _ ≤ (|L 0| + ‖scr L 0‖ + M + 1) * (A' * wt lam x) := by gcongr; exact hA' x
    _ = _ := by ring

variable [Nontrivial E]

theorem rev_k (h : Tame L m b M Γ γ) (mg : Measurable g) (S : ℝ) (K : ℕ) (σ χ : ℝ) (k : ℕ) :
    Rev (pos L) ((unif E).prod (noise E k)) (Fk L g S K σ χ k) (Wk L g S K σ χ k) := by
  haveI := h.prob
  exact rev_run h.smooth.continuous.measurable (meas_gn h.contScr.continuous.measurable (mg.const_mul σ) _) rfl k (iid_rev k _)

theorem path_k (S0 : 0 ≤ S) (K : ℕ) (σ χ : ℝ) {k : ℕ} (hk : k ≤ K) (p : E × (Dir E × (Fin k → E))) : ‖Fk L g S K σ χ k p‖ ≤ ‖p.1‖ + S := by
  have t0 : 0 ≤ S / K := by positivity
  have k1 := disp_run (L := L) (sg := fun x => σ * g x) (a := 1 + χ * (S / K) ^ 2) t0 k p.2.2 (p.1, p.2.1)
  refine le_trans k1 (add_le_add le_rfl ?_)
  rcases Nat.eq_zero_or_pos K with rfl | K0
  · obtain rfl : k = 0 := by omega
    simpa using S0
  · exact (len_le K0 S0 hk).2

theorem P_lin (h : Tame L m b M Γ γ) (T : ℝ) {f₁ f₂ f₃ : E → ℝ} (c₁ : Continuous f₁) (c₂ : Continuous f₂) (c₃ : Continuous f₃) (r₂ r₃ : ℝ) (x : E) :
    ∫ y, (f₁ y + r₂ * f₂ y - r₃ * f₃ y) ∂Pk L T x = ∫ y, f₁ y ∂Pk L T x + r₂ * ∫ y, f₂ y ∂Pk L T x - r₃ * ∫ y, f₃ y ∂Pk L T x := by
  have key : ∀ {f : E → ℝ}, Continuous f → Integrable (fun u : Dir E => f (fl L T (x, u)).1) (unif E) := fun {f} cf =>
    int_cont (f := fun z => f (fl L T z).1) (cf.comp (continuous_fst.comp (cont_fl h T))) x
  have i1 := key c₁
  have i2 := (key c₂).const_mul r₂
  have i3 := (key c₃).const_mul r₃
  have c : Continuous fun y => f₁ y + r₂ * f₂ y - r₃ * f₃ y := (c₁.add (c₂.const_mul _)).sub (c₃.const_mul _)
  have i12 : Integrable (fun u : Dir E => f₁ (fl L T (x, u)).1 + r₂ * f₂ (fl L T (x, u)).1) (unif E) := i1.add i2
  rw [int_Pk h T c.measurable, int_Pk h T c₁.measurable, int_Pk h T c₂.measurable, int_Pk h T c₃.measurable, integral_sub i12 i3, integral_add i1 i2,
    integral_const_mul, integral_const_mul]

theorem Pk_bd (h : Tame L m b M Γ γ) {T : ℝ} (T0 : 0 ≤ T) (hT : T ≤ S) (l0 : 0 ≤ lam) {f : E → ℝ} (mf : Measurable f) {c : ℝ} (c0 : 0 ≤ c)
    (hf : ∀ x, |f x| ≤ c * wt lam x) (x : E) : |∫ y, f y ∂Pk L T x| ≤ c * (exp (lam * S) * wt lam x) := by
  rw [int_Pk h T mf]
  have mm : Measurable fun u : Dir E => f (fl L T (x, u)).1 := mf.comp ((continuous_fst.comp (cont_fl h T)).measurable.comp measurable_prodMk_left)
  refine (int_dir mm fun u => (hf _).trans ?_).2
  refine mul_le_mul_of_nonneg_left ?_ c0
  have k : ‖(fl L T (x, u)).1‖ ≤ ‖x‖ + T := fl_norm h T0 (x, u)
  unfold wt
  rw [← exp_add]
  refine exp_le_exp.mpr ?_
  nlinarith

/-- The leading term of the density grows slower than every exponential weight, uniformly in the length. -/
theorem qn_growth (h : Tame L m b M Γ γ) (hS : 0 ≤ S) (l0 : 0 < lam) (hg : Lev g sb Ls) (T₂ X : ℝ) (T20 : 0 ≤ T₂) (X0 : 0 ≤ X) : ∃ A, 0 < A ∧
    ∀ T, 0 ≤ T → T ≤ S → ∀ θ χ : ℝ, |θ| ≤ T₂ → |χ| ≤ X → ∀ x, |qn L T g θ χ x| ≤ A * wt lam x := by
  have M0 := h.M0
  have s0 := norm_nonneg (scr L 0)
  obtain ⟨A₁, A10, h1⟩ := phi_quad h (DKD 1)
  obtain ⟨A', A0', hA'⟩ := quad_wt (E := E) l0
  obtain ⟨G, hG⟩ : ∃ G, G = sb ^ 2 := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  have hg2 : ∀ x, |g x ^ 2| ≤ G := fun x => by rw [abs_pow, hG]; exact pow_le_pow_left₀ (abs_nonneg _) (hg.bd x) 2
  obtain ⟨B, hB⟩ : ∃ B, B = ‖scr L 0‖ + M * (1 + S) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨(A₁ * ((1 + S) ^ 2 + 1) + T₂ * (S * (G * B)) + X * (S * (1 * B)) + 1) * A', by positivity, fun T T0 hT θ χ hθ hχ x => ?_⟩
  have nx := norm_nonneg x
  have e2 : 1 + ‖x‖ ≤ (1 + ‖x‖) ^ 2 := by nlinarith
  have b1 : |src L (DKD 1) T x| ≤ A₁ * ((1 + S) ^ 2 + 1) * (1 + ‖x‖) ^ 2 := by
    have mm : Measurable fun u : Dir E => ph L (DKD 1) (fl L T (x, u)) - ph L (DKD 1) (x, u) :=
      ((((phi_cont h (DKD 1)).comp (cont_fl h T)).sub (phi_cont h (DKD 1))).measurable).comp measurable_prodMk_left
    refine (int_dir mm fun u => ?_).2
    refine (abs_sub _ _).trans ?_
    have k1 := h1 (fl L T (x, u))
    have k2 := h1 (x, u)
    have k3 : (1 + ‖(fl L T (x, u)).1‖) ^ 2 ≤ ((1 + S) * (1 + ‖x‖)) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have : ‖(fl L T (x, u)).1‖ ≤ ‖x‖ + T := fl_norm h T0 (x, u)
      nlinarith [mul_nonneg hS nx]
    calc |ph L (DKD 1) (fl L T (x, u))| + |ph L (DKD 1) (x, u)| ≤ A₁ * ((1 + S) * (1 + ‖x‖)) ^ 2 + A₁ * (1 + ‖x‖) ^ 2 :=
          add_le_add (k1.trans (mul_le_mul_of_nonneg_left k3 A10)) k2
      _ = _ := by ring
  have b2 : ∀ {g' : E → ℝ} {G' : ℝ}, Continuous g' → 0 ≤ G' → (∀ x, |g' x| ≤ G') → |nsrc L T g' x| ≤ S * (G' * B) * (1 + ‖x‖) ^ 2 := fun {g' G'} cg' G0' hg' => by
    have mm : Measurable fun u : Dir E => along L T (pw L g') (x, u) := (along_cont h T (pw_cont h cg')).measurable.comp measurable_prodMk_left
    refine (int_dir mm (A := T * (G' * (‖scr L 0‖ + M * (‖x‖ + T)))) fun u => along_bound h T0 hg' (x, u)).2.trans ?_
    have e1 : ‖scr L 0‖ + M * (‖x‖ + T) ≤ B * (1 + ‖x‖) := by
      rw [hB]; nlinarith [mul_nonneg s0 nx, mul_nonneg (mul_nonneg M0.le hS) nx, mul_le_mul_of_nonneg_left hT M0.le]
    calc T * (G' * (‖scr L 0‖ + M * (‖x‖ + T))) ≤ S * (G' * (B * (1 + ‖x‖))) := by gcongr
      _ = S * (G' * B) * (1 + ‖x‖) := by ring
      _ ≤ S * (G' * B) * (1 + ‖x‖) ^ 2 := by gcongr
  have Ls0 : 0 ≤ Ls ∨ ∀ x y : E, g x = g y := by
    rcases le_or_gt 0 Ls with hl | hl
    · exact Or.inl hl
    · refine Or.inr fun x y => ?_
      have := hg.lip x y
      have k : Ls * ‖x - y‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hl.le (norm_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (this.trans k) (abs_nonneg _)))
  have cg : Continuous g := by
    rcases Ls0 with hl | hc
    · exact lev_cont hg hl
    · have : g = fun _ => g 0 := funext fun x => hc x 0
      rw [this]; exact continuous_const
  have b3 := b2 (cg.pow 2) G0 hg2
  have b4 := b2 (continuous_const (y := (1 : ℝ))) zero_le_one fun _ => by simp
  have b5 : |qn L T g θ χ x| ≤ (A₁ * ((1 + S) ^ 2 + 1) + T₂ * (S * (G * B)) + X * (S * (1 * B)) + 1) * (1 + ‖x‖) ^ 2 := by
    rw [qn]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    rw [abs_mul, abs_mul]
    have c1 : |θ| * |nsrc L T (fun x => g x ^ 2) x| ≤ T₂ * (S * (G * B) * (1 + ‖x‖) ^ 2) := mul_le_mul hθ b3 (abs_nonneg _) T20
    have c2 : |χ| * |nsrc L T (fun _ => 1) x| ≤ X * (S * (1 * B) * (1 + ‖x‖) ^ 2) := mul_le_mul hχ b4 (abs_nonneg _) X0
    nlinarith [sq_nonneg (1 + ‖x‖)]
  refine b5.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA' x) (by positivity)

theorem theta_bd {σ : ℝ} (hσ : |σ| ≤ Sg) : |nn⁻¹ / 12 * σ ^ 2| ≤ nn⁻¹ / 12 * Sg ^ 2 := by
  have c0 : 0 ≤ nn⁻¹ / 12 := by positivity
  have : σ ^ 2 ≤ Sg ^ 2 := sq_le_sq' (abs_le.mp hσ).1 (abs_le.mp hσ).2
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left this c0

/-- The centred energy. -/
theorem L0_growth (h : Tame L m b M Γ γ) (l0 : 0 < lam) : ∃ A, 0 < A ∧ ∀ x, |L x - ∫ y, L y ∂pos L| ≤ A * wt lam x := by
  obtain ⟨A, A0, hA⟩ := L_growth h l0
  refine ⟨A + |∫ y, L y ∂pos L|, by positivity, fun x => (abs_sub _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (hA x) (le_mul_of_one_le_right (abs_nonneg _) (one_le_wt l0.le x))

theorem an_bd (h : Tame L m b M Γ γ) (l0 : 0 < lam) {a aₙ : E → ℝ} {A : ℝ} (ba : ∀ x, |a x| ≤ A * wt lam x) (bn : ∀ x, |aₙ x| ≤ A * wt lam x)
    (T₂ X : ℝ) (T20 : 0 ≤ T₂) (X0 : 0 ≤ X) : ∃ A', 0 < A' ∧ ∀ θ χ : ℝ, |θ| ≤ T₂ → |χ| ≤ X → ∀ x, |an L a aₙ θ χ x| ≤ A' * wt lam x := by
  obtain ⟨B, B0, hB⟩ := L0_growth h l0
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (ba 0)) (wt_pos _ _)
  refine ⟨A + T₂ * A + X * B + 1, by positivity, fun θ χ hθ hχ x => ?_⟩
  have w0 := (wt_pos lam x).le
  rw [an]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  rw [abs_mul, abs_mul]
  have c1 := mul_le_mul hθ (bn x) (abs_nonneg _) T20
  have c2 := mul_le_mul hχ (hB x) (abs_nonneg _) X0
  have c3 := ba x
  nlinarith

theorem an_cont (h : Tame L m b M Γ γ) {a aₙ : E → ℝ} (ca : Continuous a) (cn : Continuous aₙ) (θ χ : ℝ) : Continuous (an L a aₙ θ χ) :=
  (ca.add (cn.const_mul _)).sub ((h.smooth.continuous.sub continuous_const).const_mul _)

theorem gr_fst {f : E → ℝ} (mf : Measurable f) {A : ℝ} (l0 : 0 ≤ lam) (hf : ∀ x, |f x| ≤ A * wt lam x) : Gr fun z : Phase E => f z.1 :=
  ⟨mf.comp measurable_fst, A, lam, nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hf 0)) (wt_pos _ _), l0, fun z => hf z.1⟩

/-- The adjoint of `k` steps applied to the density correction, uniformly in all parameters. -/
theorem adj_an (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls)
    (hg : Lev g sb Ls) (l0 : 0 < lam) {a aₙ : E → ℝ} (ca : Continuous a) (cn : Continuous aₙ) {A : ℝ} (ba : ∀ x, |a x| ≤ A * wt lam x)
    (bn : ∀ x, |aₙ x| ≤ A * wt lam x) {R : ℝ} (R0 : 0 ≤ R) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ k ≤ K, ∀ x : E, ‖x‖ ≤ R →
      |adj ((unif E).prod (noise E k)) (Fk L g S K σ χ k) (Wk L g S K σ χ k) (an L a aₙ (nn⁻¹ / 12 * σ ^ 2) χ) x -
        ∫ y, an L a aₙ (nn⁻¹ / 12 * σ ^ 2) χ y ∂Pk L (k * (S / K)) x| ≤ ε := by
  obtain ⟨B, B0, hB⟩ := L0_growth h l0
  have cL : Continuous fun x => L x - ∫ y, L y ∂pos L := h.smooth.continuous.sub continuous_const
  have g₁ := gr_fst ca.measurable l0.le ba
  have g₂ := gr_fst cn.measurable l0.le bn
  have g₃ := gr_fst cL.measurable l0.le hB
  obtain ⟨T₂, hT₂⟩ : ∃ T₂, T₂ = nn⁻¹ / 12 * Sg ^ 2 := ⟨_, rfl⟩
  have T20 : 0 ≤ T₂ := by rw [hT₂]; positivity
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = ε / (1 + T₂ + X) := ⟨_, rfl⟩
  have ε10 : 0 < ε₁ := by rw [hε₁]; positivity
  obtain ⟨K₁, k1, H1⟩ := adj_conv h hD S0 Sg0 X0 sb0 Ls0 hg ca g₁ R0 ε10
  obtain ⟨K₂, k2, H2⟩ := adj_conv h hD S0 Sg0 X0 sb0 Ls0 hg cn g₂ R0 ε10
  obtain ⟨K₃, k3, H3⟩ := adj_conv h hD S0 Sg0 X0 sb0 Ls0 hg cL g₃ R0 ε10
  obtain ⟨K₄, k4, H4⟩ := large (Sg := Sg) S0 X0 sb0 Ls0 hg
  refine ⟨max (max K₁ K₂) (max K₃ K₄), (k1.trans (le_max_left _ _)).trans (le_max_left _ _), fun K hK σ χ hσ hχ k hk x hx => ?_⟩
  have q1 : K₁ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have q2 : K₂ ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have q3 : K₃ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have q4 : K₄ ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  obtain ⟨p, -, -⟩ := (H4 K q4).2.2 σ χ hσ hχ
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = nn⁻¹ / 12 * σ ^ 2 := ⟨_, rfl⟩
  have θT : |θ| ≤ T₂ := by rw [hθ, hT₂]; exact theta_bd hσ
  rw [← hθ]
  have e1 := adj_lin h hD p (by positivity) k (f₃ := fun x => L x - ∫ y, L y ∂pos L) g₁ g₂ g₃ θ χ x
  have e2 := P_lin h (k * (S / K)) ca cn cL θ χ x
  have e : adj ((unif E).prod (noise E k)) (Fk L g S K σ χ k) (Wk L g S K σ χ k) (an L a aₙ θ χ) x - ∫ y, an L a aₙ θ χ y ∂Pk L (k * (S / K)) x =
      (adj ((unif E).prod (noise E k)) (Fk L g S K σ χ k) (Wk L g S K σ χ k) a x - ∫ y, a y ∂Pk L (k * (S / K)) x) +
        θ * (adj ((unif E).prod (noise E k)) (Fk L g S K σ χ k) (Wk L g S K σ χ k) aₙ x - ∫ y, aₙ y ∂Pk L (k * (S / K)) x) -
          χ * (adj ((unif E).prod (noise E k)) (Fk L g S K σ χ k) (Wk L g S K σ χ k) (fun x => L x - ∫ y, L y ∂pos L) x -
            ∫ y, (L y - ∫ y, L y ∂pos L) ∂Pk L (k * (S / K)) x) := by
    have e1' : adj ((unif E).prod (noise E k)) (Fk L g S K σ χ k) (Wk L g S K σ χ k) (an L a aₙ θ χ) x = _ := e1
    have e2' : ∫ y, an L a aₙ θ χ y ∂Pk L (k * (S / K)) x = _ := e2
    rw [e1', e2']; ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul]
  have c1 := H1 K q1 σ χ hσ hχ k hk x hx
  have c2 := mul_le_mul θT (H2 K q2 σ χ hσ hχ k hk x hx) (abs_nonneg _) T20
  have c3 := mul_le_mul hχ (H3 K q3 σ χ hσ hχ k hk x hx) (abs_nonneg _) X0
  have e3 : ε₁ + T₂ * ε₁ + X * ε₁ = ε := by rw [hε₁]; field_simp
  linarith

/-- The equation for the density correction. -/
theorem an_solve (h : Tame L m b M Γ γ) {a aₙ : E → ℝ} (ca : Continuous a) (cn : Continuous aₙ) (ea : ∀ x, a x - ∫ y, a y ∂Pk L S x = src L (DKD 1) S x)
    (en : ∀ x, aₙ x - ∫ y, aₙ y ∂Pk L S x = nsrc L S (fun x => g x ^ 2) x) (θ χ : ℝ) (x : E) :
    an L a aₙ θ χ x - ∫ y, an L a aₙ θ χ y ∂Pk L S x = qn L S g θ χ x := by
  haveI := markov_Pk h S
  have cL : Continuous fun x => L x - ∫ y, L y ∂pos L := h.smooth.continuous.sub continuous_const
  have e2 : ∫ y, an L a aₙ θ χ y ∂Pk L S x = _ := P_lin h S ca cn cL θ χ x
  have e3 : ∫ y, (L y - ∫ y, L y ∂pos L) ∂Pk L S x = ∫ y, L y ∂Pk L S x - ∫ y, L y ∂pos L := by
    have i : Integrable (fun u : Dir E => L (fl L S (x, u)).1) (unif E) :=
      int_cont (f := fun z => L (fl L S z).1) (h.smooth.continuous.comp (continuous_fst.comp (cont_fl h S))) x
    rw [int_Pk h S cL.measurable, int_Pk h S h.smooth.continuous.measurable, integral_sub i (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [e2, e3, qn, nsrc_one h S x, ← ea x, ← en x, an]; ring

theorem pos_int (h : Tame L m b M Γ γ) {f : E → ℝ} (mf : Measurable f) {A : ℝ} (hf : ∀ x, |f x| ≤ A * wt lam x) : Integrable f (pos L) :=
  ((h.expint lam).const_mul A).mono' mf.aestronglyMeasurable (.of_forall hf)

theorem an_mean (h : Tame L m b M Γ γ) (l0 : 0 < lam) {a aₙ : E → ℝ} (ca : Continuous a) (cn : Continuous aₙ) {A : ℝ} (ba : ∀ x, |a x| ≤ A * wt lam x)
    (bn : ∀ x, |aₙ x| ≤ A * wt lam x) (a0 : ∫ x, a x ∂pos L = 0) (n0 : ∫ x, aₙ x ∂pos L = 0) (θ χ : ℝ) : ∫ x, an L a aₙ θ χ x ∂pos L = 0 := by
  haveI := h.prob
  obtain ⟨B, B0, hB⟩ := L_growth h l0
  have i1 := pos_int h ca.measurable ba
  have i2 := (pos_int h cn.measurable bn).const_mul θ
  have iL := pos_int h h.smooth.continuous.measurable hB
  have i3 : Integrable (fun x => χ * (L x - ∫ y, L y ∂pos L)) (pos L) := (iL.sub (integrable_const _)).const_mul χ
  have i12 : Integrable (fun x => a x + θ * aₙ x) (pos L) := i1.add i2
  have e : ∫ x, an L a aₙ θ χ x ∂pos L = ∫ x, (a x + θ * aₙ x - χ * (L x - ∫ y, L y ∂pos L)) ∂pos L := rfl
  rw [e, integral_sub i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, a0, n0, integral_sub iL (integrable_const _), integral_const,
    probReal_univ, one_smul]
  ring

/-- **The bias of the chain with noise**, for one family of stationary laws and one solution of the two equations. -/
theorem noise_end (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb)
    (Ls0 : 0 ≤ Ls) (hg : Lev g sb Ls) {q₁ K₂ C₁ ρ₁ M₁ : ℝ} {K₀ : ℕ} {μ : ℕ → ℝ → ℝ → Measure E}
    (hE : ∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X →
      Drift (Nk L g S K σ χ K) (wt lam) q₁ K₂ ∧ Erg (Nk L g S K σ χ K) (wt lam) C₁ ρ₁ M₁ (μ K σ χ))
    {a aₙ : E → ℝ} (ca : Continuous a) (cn : Continuous aₙ) {A : ℝ} (ba : ∀ x, |a x| ≤ A * wt lam x) (bn : ∀ x, |aₙ x| ≤ A * wt lam x)
    (ea : ∀ x, a x - ∫ y, a y ∂Pk L S x = src L (DKD 1) S x) (en : ∀ x, aₙ x - ∫ y, aₙ y ∂Pk L S x = nsrc L S (fun x => g x ^ 2) x)
    (a0 : ∫ x, a x ∂pos L = 0) (n0 : ∫ x, aₙ x ∂pos L = 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ K₃ : ℕ, 1 ≤ K₃ ∧ ∀ K ≥ K₃, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
      |∫ y, f y ∂μ K σ χ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, an L a aₙ (nn⁻¹ / 12 * σ ^ 2) χ x * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  classical
  haveI := h.prob
  haveI := markov_Pk h S
  by_contra hc
  push_neg at hc
  let Bad : ℕ → ℝ × ℝ → Prop := fun K p => |p.1| ≤ Sg ∧ |p.2| ≤ X ∧ ∃ f : E → ℝ, Measurable f ∧ (∀ x, |f x| ≤ wt lam x) ∧
    ε * (S / K) ^ 2 < |∫ y, f y ∂μ K p.1 p.2 - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, an L a aₙ (nn⁻¹ / 12 * p.1 ^ 2) p.2 x * f x ∂pos L|
  let p : ℕ → ℝ × ℝ := fun K => if hK : ∃ p, Bad K p then hK.choose else (0, 0)
  have hp : ∀ K, (∃ q, Bad K q) → Bad K (p K) := fun K hK => by
    simp only [p]; rw [dif_pos hK]; exact hK.choose_spec
  have hp1 : ∀ K, |(p K).1| ≤ Sg ∧ |(p K).2| ≤ X := fun K => by
    by_cases hK : ∃ q, Bad K q
    · exact ⟨(hp K hK).1, (hp K hK).2.1⟩
    · simp only [p]; rw [dif_neg hK]; simpa using ⟨Sg0, X0⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T₂, T₂ = nn⁻¹ / 12 * Sg ^ 2 := ⟨_, rfl⟩
  have T20 : 0 ≤ T₂ := by rw [hT₂]; positivity
  have hθ : ∀ K, |nn⁻¹ / 12 * (p K).1 ^ 2| ≤ T₂ := fun K => by rw [hT₂]; exact theta_bd (hp1 K).1
  obtain ⟨A₃, A30, h3⟩ := an_bd h l0 ba bn T₂ X T20 X0
  obtain ⟨A₄, A40, h4⟩ := qn_growth h S0.le l0 hg T₂ X T20 X0
  obtain ⟨A₅, B₅, A50, B50, K₅, k5, h5⟩ := dn_bd h hD S0 Sg0 X0 sb0 Ls0 hg
  obtain ⟨A₆, B₆, A60, B60, K₆, k6, h6⟩ := adj_bd h hD S0 Sg0 X0 sb0 Ls0 hg l0.le
  have cq : ∀ K, Measurable (qn L S g (nn⁻¹ / 12 * (p K).1 ^ 2) (p K).2) := fun K => by
    have cg2 : Continuous fun x => g x ^ 2 := (lev_cont hg Ls0).pow 2
    exact (((src_cont h (DKD 1) S).add ((nsrc_cont h S cg2).const_mul _)).sub ((nsrc_cont h S continuous_const).const_mul _)).measurable
  have F : Fam (pos L) (fun K => (unif E).prod (noise E K)) (fun K => Fk L g S K (p K).1 (p K).2 K) (fun K => Wk L g S K (p K).1 (p K).2 K) S :=
    ⟨fun K => inferInstance, fun K => rev_k h hg.meas S K _ _ K, fun K q => path_k S0.le K _ _ le_rfl q⟩
  have eK : ∀ {K : ℕ}, 1 ≤ K → (K : ℝ) * (S / K) = S := fun {K} hK => by
    have : (0 : ℝ) < K := by exact_mod_cast hK
    field_simp
  have key := main (fun C => h.expint C) l0.le F (P := Pk L S) (lam := q₁) (K₁ := K₂) (C := C₁) (ρ := ρ₁) (M := M₁) (μ := fun K => μ K (p K).1 (p K).2)
    (by filter_upwards [eventually_ge_atTop K₀] with K hK using (hE K hK _ _ (hp1 K).1 (hp1 K).2).1)
    (by filter_upwards [eventually_ge_atTop K₀] with K hK using (hE K hK _ _ (hp1 K).1 (hp1 K).2).2)
    (κ := fun K => (S / K) ^ 2)
    (by filter_upwards [eventually_gt_atTop 0] with K hK
        have : (0 : ℝ) < K := by exact_mod_cast hK
        positivity)
    (a := fun K => an L a aₙ (nn⁻¹ / 12 * (p K).1 ^ 2) (p K).2) (q := fun K => qn L S g (nn⁻¹ / 12 * (p K).1 ^ 2) (p K).2)
    (fun K => (an_cont h ca cn _ _).measurable) cq (A := A₃) (fun K x => h3 _ _ (hθ K) (hp1 K).2 x) (fun K x => an_solve h ca cn ea en _ _ x)
    (fun K => an_mean h l0 ca cn ba bn a0 n0 _ _)
    (fun x => by
      rw [Metric.tendsto_atTop]
      intro δ δ0
      obtain ⟨K₁, k1, H1⟩ := dn_conv h hD S0 Sg0 X0 sb0 Ls0 hg (norm_nonneg x) (ε := δ / 2) (by positivity)
      refine ⟨K₁, fun K hK => ?_⟩
      have r := H1 K hK _ _ (hp1 K).1 (hp1 K).2 K le_rfl x le_rfl
      rw [eK (k1.trans hK)] at r
      rw [Real.dist_eq, sub_zero]; linarith)
    (A₁ := A₅ + A₄) (B₁ := B₅ + lam)
    (by filter_upwards [eventually_ge_atTop K₅] with K hK x
        have r1 := h5 K hK _ _ (hp1 K).1 (hp1 K).2 K le_rfl x
        have r2 := h4 S S0.le le_rfl _ _ (hθ K) (hp1 K).2 x
        have e1 : exp (B₅ * ‖x‖) ≤ exp ((B₅ + lam) * ‖x‖) := exp_le_exp.mpr (by nlinarith [norm_nonneg x])
        have e2 : wt lam x ≤ exp ((B₅ + lam) * ‖x‖) := exp_le_exp.mpr (by nlinarith [norm_nonneg x, mul_nonneg B50 (norm_nonneg x)])
        refine (abs_sub _ _).trans ?_
        rw [add_mul]
        exact add_le_add (r1.trans (mul_le_mul_of_nonneg_left e1 A50)) (r2.trans (mul_le_mul_of_nonneg_left e2 A40.le)))
    (fun x => by
      rw [Metric.tendsto_atTop]
      intro δ δ0
      obtain ⟨K₁, k1, H1⟩ := adj_an h hD S0 Sg0 X0 sb0 Ls0 hg l0 ca cn ba bn (norm_nonneg x) (ε := δ / 2) (by positivity)
      refine ⟨K₁, fun K hK => ?_⟩
      have r := H1 K hK _ _ (hp1 K).1 (hp1 K).2 K le_rfl x le_rfl
      rw [eK (k1.trans hK)] at r
      rw [Real.dist_eq, sub_zero]; linarith)
    (A₂ := A₃ * A₆ + A₃ * exp (lam * S)) (B₂ := B₆ + lam)
    (by filter_upwards [eventually_ge_atTop K₆] with K hK x
        have r1 := h6 K hK _ _ (hp1 K).1 (hp1 K).2 K le_rfl _ A₃ (an_cont h ca cn _ _).measurable A30.le (h3 _ _ (hθ K) (hp1 K).2) x
        have r2 := Pk_bd h S0.le le_rfl l0.le (an_cont h ca cn _ _).measurable A30.le (h3 _ _ (hθ K) (hp1 K).2) x
        have e1 : exp (B₆ * ‖x‖) ≤ exp ((B₆ + lam) * ‖x‖) := exp_le_exp.mpr (by nlinarith [norm_nonneg x])
        have e2 : wt lam x ≤ exp ((B₆ + lam) * ‖x‖) := exp_le_exp.mpr (by nlinarith [norm_nonneg x, mul_nonneg B60 (norm_nonneg x)])
        refine (abs_sub _ _).trans ?_
        rw [add_mul, mul_assoc, mul_assoc]
        refine add_le_add (r1.trans ?_) (r2.trans ?_)
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 A60) A30.le
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 (exp_pos _).le) A30.le)
    ε0
  obtain ⟨K₇, h7⟩ := eventually_atTop.mp key
  obtain ⟨K, hK, σ, χ, hσ, hχ, f, mf, hf, hbad⟩ := hc (max K₇ 1) (le_max_right _ _)
  obtain ⟨-, -, f', mf', hf', hbad'⟩ := hp K ⟨(σ, χ), hσ, hχ, f, mf, hf, hbad⟩
  exact absurd (h7 K ((le_max_left _ _).trans hK) f' mf' hf') (not_le.mpr hbad')

end RTS.BiasNoise
