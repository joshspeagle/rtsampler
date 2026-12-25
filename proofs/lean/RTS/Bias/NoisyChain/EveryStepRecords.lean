import RTS.Bias.NoisyChain.StateDependentNoise

/-!
# Every-step records (paper: `res:tempering`(i), `res:poisson`, `res:state-noise`(ii))

The chain starts a trajectory from its stationary law and records the position after each step. Uniformly in the step `k ≤ K`, with `T = k h`,
`E f(x_k) = π f + h² [⟨P_T a + E_u[φ(z_T) - φ(z_0)], f⟩ + (c σ²/12) ⟨P_T a_g + E_u ∫₀^T g² s·u, f⟩ - χ Cov(f, L)] + o(h²)` (`step_bias`).
For a constant noise level the second bracket is `L - π L` for every `k`, so the noise adds `η Cov(f, L)` to every record (`const_step`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

set_option linter.unusedSectionVars false

namespace RTS.BiasNoise

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity ShadowGauss BiasHarris BiasAbstract BiasKernel BiasLimit BiasTame BiasOne BiasRun BiasPath
  BiasSource BiasMain BiasPot BiasErgodic BiasExp BiasGauss BiasDrift GaussianStart

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

variable {L : E → ℝ} {g : E → ℝ} {m b M Γ γ sb Ls S Sg X lam : ℝ}

/-- An integral against the target is small if the integrand is small on a large ball and has an exponential bound. -/
theorem tail (h : Tame L m b M Γ γ) (lam : ℝ) {A : ℝ} (B : ℝ) (A0 : 0 ≤ A) {ε : ℝ} (ε0 : 0 < ε) : ∃ R δ : ℝ, 0 ≤ R ∧ 0 < δ ∧ ∀ ψ f : E → ℝ,
    (∀ x, ‖x‖ ≤ R → |ψ x| ≤ δ) → (∀ x, |ψ x| ≤ A * exp (B * ‖x‖)) → (∀ x, |f x| ≤ wt lam x) → |∫ x, ψ x * f x ∂pos L| ≤ ε := by
  have i1 := h.expint lam
  have i2 := h.expint (B + lam + 1)
  obtain ⟨I₁, hI₁⟩ : ∃ I, I = ∫ x, exp (lam * ‖x‖) ∂pos L := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I, I = ∫ x, exp ((B + lam + 1) * ‖x‖) ∂pos L := ⟨_, rfl⟩
  have I10 : 0 ≤ I₁ := by rw [hI₁]; exact integral_nonneg fun x => (exp_pos _).le
  have I20 : 0 ≤ I₂ := by rw [hI₂]; exact integral_nonneg fun x => (exp_pos _).le
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * A * (I₂ + 1) / ε := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hR]; positivity
  refine ⟨R, ε / (2 * (I₁ + 1)), R0, by positivity, fun ψ f h1 h2 hf => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / (2 * (I₁ + 1)) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  rw [← hδ] at h1
  have pt : ∀ x, ‖ψ x * f x‖ ≤ δ * exp (lam * ‖x‖) + A * exp (-R) * exp ((B + lam + 1) * ‖x‖) := fun x => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_or_gt ‖x‖ R with hx | hx
    · have k := mul_le_mul (h1 x hx) (hf x) (abs_nonneg _) δ0.le
      have : 0 ≤ A * exp (-R) * exp ((B + lam + 1) * ‖x‖) := by positivity
      unfold wt at k; linarith
    · have k := mul_le_mul (h2 x) (hf x) (abs_nonneg _) (by positivity)
      have e1 : A * exp (B * ‖x‖) * wt lam x ≤ A * exp (-R) * exp ((B + lam + 1) * ‖x‖) := by
        unfold wt
        rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) A0
        linarith
      have : 0 ≤ δ * exp (lam * ‖x‖) := by positivity
      linarith
  have i3 : Integrable (fun x => δ * exp (lam * ‖x‖) + A * exp (-R) * exp ((B + lam + 1) * ‖x‖)) (pos L) :=
    (i1.const_mul δ).add (i2.const_mul (A * exp (-R)))
  have k := norm_integral_le_of_norm_le i3 (.of_forall pt)
  rw [Real.norm_eq_abs] at k
  refine k.trans ?_
  have e : ∫ x, (δ * exp (lam * ‖x‖) + A * exp (-R) * exp ((B + lam + 1) * ‖x‖)) ∂pos L = δ * I₁ + A * exp (-R) * I₂ := by
    rw [integral_add (i1.const_mul δ) (i2.const_mul _), integral_const_mul, integral_const_mul, hI₁, hI₂]
  rw [e]
  have b1 : δ * I₁ ≤ ε / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have b2 : A * exp (-R) * I₂ ≤ ε / 2 := by
    have k1 : 1 + R ≤ exp R := by linarith [add_one_le_exp R]
    have k2 : exp (-R) ≤ 1 / (1 + R) := by rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by positivity) k1
    calc A * exp (-R) * I₂ ≤ A * (1 / (1 + R)) * (I₂ + 1) := by gcongr; linarith
      _ = A * (I₂ + 1) / (1 + R) := by ring
      _ ≤ ε / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : ε * R = 2 * A * (I₂ + 1) := by rw [hR]; field_simp
        nlinarith
  linarith

variable [Nontrivial E]

theorem Nk_int (h : Tame L m b M Γ γ) (mg : Measurable g) (S : ℝ) (K : ℕ) (σ χ : ℝ) (k : ℕ) {f : E → ℝ} (mf : Measurable f) (x : E) :
    ∫ y, f y ∂Nk L g S K σ χ k x = ∫ θ, f (Fk L g S K σ χ k (x, θ)) ∂((unif E).prod (noise E k)) := by
  have r := rev_k h mg S K σ χ k
  rw [Nk, ker_apply r.mF]
  exact integral_map (r.mF.comp measurable_prodMk_left).aemeasurable mf.aestronglyMeasurable

theorem Nk_bd (h : Tame L m b M Γ γ) (mg : Measurable g) (S0 : 0 ≤ S) (l0 : 0 ≤ lam) (K : ℕ) (σ χ : ℝ) {k : ℕ} (hk : k ≤ K) {f : E → ℝ}
    (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x) (x : E) : |∫ y, f y ∂Nk L g S K σ χ k x| ≤ exp (lam * S) * wt lam x := by
  rw [Nk_int h mg S K σ χ k mf, ← Real.norm_eq_abs]
  have r := norm_integral_le_of_norm_le (integrable_const (exp (lam * S) * wt lam x)) (.of_forall fun θ : Dir E × (Fin k → E) =>
    (show ‖f (Fk L g S K σ χ k (x, θ))‖ ≤ exp (lam * S) * wt lam x by
      rw [Real.norm_eq_abs]
      refine (hf _).trans ?_
      have q := path_k (L := L) (g := g) S0 K σ χ hk (x, θ)
      unfold wt
      rw [← exp_add]
      refine exp_le_exp.mpr ?_
      have q' : ‖Fk L g S K σ χ k (x, θ)‖ ≤ ‖x‖ + S := q
      nlinarith)) (μ := (unif E).prod (noise E k))
  rwa [integral_const, probReal_univ, one_smul] at r

/-- **Every-step records.** The expansion of `E f(x_k)` in the stationary chain, uniformly in `k ≤ K`, `|σ| ≤ Sg`, `|χ| ≤ X` and `|f| ≤ e^{lam |x|}`. -/
theorem step_bias (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb)
    (Ls0 : 0 ≤ Ls) (hg : Lev g sb Ls) {μ : ℕ → ℝ → ℝ → Measure E} {a aₙ : E → ℝ} (pa : Pot L S lam (src L (DKD 1) S) a)
    (pn : Pot L S lam (nsrc L S fun x => g x ^ 2) aₙ)
    (H : ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
      |∫ y, f y ∂μ K σ χ - ∫ y, f y ∂pos L - (S / K) ^ 2 * (∫ x, a x * f x ∂pos L + nn⁻¹ / 12 * σ ^ 2 * ∫ x, aₙ x * f x ∂pos L - χ * covL L f)| ≤
        ε * (S / K) ^ 2) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
      |∫ x, ∫ y, f y ∂Nk L g S K σ χ k x ∂μ K σ χ - ∫ y, f y ∂pos L - (S / K) ^ 2 *
        ∫ x, (∫ y, an L a aₙ (nn⁻¹ / 12 * σ ^ 2) χ y ∂Pk L (k * (S / K)) x + qn L (k * (S / K)) g (nn⁻¹ / 12 * σ ^ 2) χ x) * f x ∂pos L| ≤
          ε * (S / K) ^ 2 := by
  haveI := h.prob
  obtain ⟨A₁, hA₁⟩ := pa.bd
  obtain ⟨A₂, hA₂⟩ := pn.bd
  obtain ⟨A, hA⟩ : ∃ A, A = max A₁ A₂ := ⟨_, rfl⟩
  have ba : ∀ x, |a x| ≤ A * wt lam x := fun x =>
    (hA₁ x).trans (mul_le_mul_of_nonneg_right (by rw [hA]; exact le_max_left _ _) (wt_pos _ _).le)
  have bn : ∀ x, |aₙ x| ≤ A * wt lam x := fun x =>
    (hA₂ x).trans (mul_le_mul_of_nonneg_right (by rw [hA]; exact le_max_right _ _) (wt_pos _ _).le)
  obtain ⟨T₂, hT₂⟩ : ∃ T₂, T₂ = nn⁻¹ / 12 * Sg ^ 2 := ⟨_, rfl⟩
  have T20 : 0 ≤ T₂ := by rw [hT₂]; positivity
  obtain ⟨A₃, A30, h3⟩ := an_bd h l0 ba bn T₂ X T20 X0
  obtain ⟨A₄, A40, h4⟩ := qn_growth h S0.le l0 hg T₂ X T20 X0
  obtain ⟨A₅, B₅, A50, B50, K₅, k5, h5⟩ := dn_bd h hD S0 Sg0 X0 sb0 Ls0 hg
  obtain ⟨A₆, B₆, A60, B60, K₆, k6, h6⟩ := adj_bd h hD S0 Sg0 X0 sb0 Ls0 hg l0.le
  have cw : ∀ θ χ : ℝ, Continuous (an L a aₙ θ χ) := fun θ χ => an_cont h pa.cont pn.cont θ χ
  have wexp : ∀ {B' : ℝ}, 0 ≤ B' → ∀ x : E, wt lam x ≤ exp ((B' + lam) * ‖x‖) := fun hB x =>
    exp_le_exp.mpr (by nlinarith [norm_nonneg x, mul_nonneg hB (norm_nonneg x)])
  have eexp : ∀ {B' : ℝ}, ∀ x : E, exp (B' * ‖x‖) ≤ exp ((B' + lam) * ‖x‖) := fun x => exp_le_exp.mpr (by nlinarith [norm_nonneg x])
  obtain ⟨R₁, δ₁, R10, δ10, t1⟩ := tail h lam (A := A₅ + A₄) (B₅ + lam) (by positivity) (ε := ε / 3) (by positivity)
  obtain ⟨R₂, δ₂, R20, δ20, t2⟩ := tail h lam (A := A₃ * A₆ + A₃ * exp (lam * S)) (B₆ + lam) (by positivity) (ε := ε / 3) (by positivity)
  obtain ⟨K₁, H1⟩ := H (ε / (3 * exp (lam * S))) (by positivity)
  obtain ⟨K₂, k2, H2⟩ := dn_conv h hD S0 Sg0 X0 sb0 Ls0 hg R10 δ10
  obtain ⟨K₃, k3, H3⟩ := adj_an h hD S0 Sg0 X0 sb0 Ls0 hg l0 pa.cont pn.cont ba bn R20 δ20
  refine ⟨K₁ + K₂ + K₃ + K₅ + K₆, fun K hK σ χ hσ hχ k hk f mf hf => ?_⟩
  have K0 : 0 < K := by omega
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  obtain ⟨T, hT⟩ : ∃ T, T = (k : ℝ) * (S / K) := ⟨_, rfl⟩
  obtain ⟨T0, TS⟩ := len_le K0 S0.le hk
  rw [← hT] at T0 TS
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = nn⁻¹ / 12 * σ ^ 2 := ⟨_, rfl⟩
  have θT : |θ| ≤ T₂ := by rw [hθ, hT₂]; exact theta_bd hσ
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (S / (K : ℝ)) ^ 2 := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have c2 := H2 K (by omega) σ χ hσ hχ k hk
  have c3 := H3 K (by omega) σ χ hσ hχ k hk
  have c5 := h5 K (by omega) σ χ hσ hχ k hk
  have c6 := h6 K (by omega) σ χ hσ hχ k hk _ A₃ (cw θ χ).measurable A30.le (h3 θ χ θT hχ)
  have c1 := H1 K (by omega) σ χ hσ hχ
  simp only [← hT, ← hθ, ← hκ] at c1 c2 c3 c5 ⊢
  have hf1 : ∀ x, |f x| ≤ 1 * wt lam x := fun x => by rw [one_mul]; exact hf x
  -- the pairing
  have r := rev_k h hg.meas S K σ χ k
  have mw : Measurable (wt lam : E → ℝ) := meas_wt lam
  have iVV : Integrable (fun p : E × (Dir E × (Fin k → E)) => wt lam p.1 * wt lam (Fk L g S K σ χ k p)) ((pos L).prod ((unif E).prod (noise E k))) := by
    have i0 := ((h.expint (lam + lam)).const_mul (exp (lam * S))).comp_fst ((unif E).prod (noise E k))
    refine i0.mono' ((mw.comp measurable_fst).mul (mw.comp r.mF)).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_pos (wt_pos _ _) (wt_pos _ _)).le]
    unfold wt
    rw [← exp_add, ← exp_add]
    refine exp_le_exp.mpr ?_
    have := path_k (L := L) (g := g) S0.le K σ χ hk p
    nlinarith
  obtain ⟨⟨j1, e1⟩, j2, j3, e2⟩ := r.pairing mw (one_le_wt l0.le) iVV (cw θ χ).measurable (h3 θ χ θT hχ) mf hf1
  obtain ⟨G, hG⟩ : ∃ G : E → ℝ, G = fun x => ∫ y, f y ∂Nk L g S K σ χ k x := ⟨_, rfl⟩
  have e1' : ∫ x, G x ∂pos L = ∫ x, dn ((unif E).prod (noise E k)) (Wk L g S K σ χ k) x * f x ∂pos L := by rw [hG]; exact e1
  have e2' : ∫ x, an L a aₙ θ χ x * G x ∂pos L =
      ∫ x, adj ((unif E).prod (noise E k)) (Fk L g S K σ χ k) (Wk L g S K σ χ k) (an L a aₙ θ χ) x * f x ∂pos L := by rw [hG]; exact e2
  have mG : Measurable G := by rw [hG]; exact (mf.stronglyMeasurable.integral_kernel).measurable
  have bG : ∀ x, |G x| ≤ exp (lam * S) * wt lam x := fun x => by rw [hG]; exact Nk_bd h hg.meas S0.le l0.le K σ χ hk mf hf x
  -- the end-point theorem for `G`
  have s1 : |∫ y, G y ∂μ K σ χ - ∫ y, G y ∂pos L - κ * ∫ x, an L a aₙ θ χ x * G x ∂pos L| ≤ ε / 3 * κ := by
    have es := exp_pos (lam * S)
    have mG' : Measurable fun x => (exp (lam * S))⁻¹ * G x := mG.const_mul _
    have bG' : ∀ x, |(exp (lam * S))⁻¹ * G x| ≤ wt lam x := fun x => by
      rw [abs_mul, abs_of_pos (inv_pos.mpr es), inv_mul_le_iff₀ es]; exact bG x
    have q := c1 _ mG' bG'
    rw [← an_pair h l0 pa pn θ χ mG' bG'] at q
    have e3 : (fun x => an L a aₙ θ χ x * ((exp (lam * S))⁻¹ * G x)) = fun x => (exp (lam * S))⁻¹ * (an L a aₙ θ χ x * G x) := by funext x; ring
    rw [e3, integral_const_mul, integral_const_mul, integral_const_mul] at q
    have e4 : (exp (lam * S))⁻¹ * ∫ y, G y ∂μ K σ χ - (exp (lam * S))⁻¹ * ∫ y, G y ∂pos L - κ * ((exp (lam * S))⁻¹ * ∫ x, an L a aₙ θ χ x * G x ∂pos L) =
      (exp (lam * S))⁻¹ * (∫ y, G y ∂μ K σ χ - ∫ y, G y ∂pos L - κ * ∫ x, an L a aₙ θ χ x * G x ∂pos L) := by ring
    rw [e4, abs_mul, abs_of_pos (inv_pos.mpr es), inv_mul_le_iff₀ es] at q
    refine q.trans (le_of_eq ?_)
    field_simp
  -- the density
  have cg2 : Continuous fun x => g x ^ 2 := (lev_cont hg Ls0).pow 2
  have cqn : Continuous (qn L T g θ χ) :=
    ((src_cont h (DKD 1) T).add ((nsrc_cont h T cg2).const_mul _)).sub ((nsrc_cont h T continuous_const).const_mul _)
  have cP : Continuous fun x => ∫ y, an L a aₙ θ χ y ∂Pk L T x := feller h T (cw θ χ)
  have jf := pos_int h mf hf1
  have prod_int : ∀ {φ : E → ℝ} {A' : ℝ}, Continuous φ → (∀ x, |φ x| ≤ A' * wt lam x) → Integrable (fun x => φ x * f x) (pos L) := fun {φ A'} cφ hφ => by
    have A0' : 0 ≤ A' := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hφ 0)) (wt_pos _ _)
    refine ((h.expint (lam + lam)).const_mul A').mono' (cφ.measurable.mul mf).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, exp_add]
    calc |φ x| * |f x| ≤ (A' * wt lam x) * wt lam x := mul_le_mul (hφ x) (hf x) (abs_nonneg _) (mul_nonneg A0' (wt_pos _ _).le)
      _ = _ := by unfold wt; ring
  have j4 := prod_int cqn (h4 T T0 TS θ χ θT hχ)
  have bP : ∀ x, |∫ y, an L a aₙ θ χ y ∂Pk L T x| ≤ A₃ * exp (lam * S) * wt lam x := fun x => by
    rw [mul_assoc]; exact Pk_bd h T0 TS l0.le (cw θ χ).measurable A30.le (h3 θ χ θT hχ) x
  have j5 := prod_int cP bP
  have s2 : |∫ x, ((dn ((unif E).prod (noise E k)) (Wk L g S K σ χ k) x - 1) / κ - qn L T g θ χ x) * f x ∂pos L| ≤ ε / 3 := by
    refine t1 _ f (fun x hx => c2 x hx) (fun x => ?_) hf
    refine (abs_sub _ _).trans ?_
    rw [add_mul]
    exact add_le_add ((c5 x).trans (mul_le_mul_of_nonneg_left (eexp x) A50)) ((h4 T T0 TS θ χ θT hχ x).trans (mul_le_mul_of_nonneg_left (wexp B50 x) A40.le))
  have s3 : |∫ x, (adj ((unif E).prod (noise E k)) (Fk L g S K σ χ k) (Wk L g S K σ χ k) (an L a aₙ θ χ) x - ∫ y, an L a aₙ θ χ y ∂Pk L T x) * f x ∂pos L| ≤
      ε / 3 := by
    refine t2 _ f (fun x hx => c3 x hx) (fun x => ?_) hf
    refine (abs_sub _ _).trans ?_
    rw [add_mul, mul_assoc]
    refine add_le_add ((c6 x).trans ?_) ((bP x).trans ?_)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (eexp x) A60) A30.le
    · exact mul_le_mul_of_nonneg_left (wexp B60 x) (by positivity)
  have j6 : Integrable (fun x => (dn ((unif E).prod (noise E k)) (Wk L g S K σ χ k) x - 1) / κ * f x) (pos L) := by
    have e : (fun x => (dn ((unif E).prod (noise E k)) (Wk L g S K σ χ k) x - 1) / κ * f x) =
      fun x => κ⁻¹ * (dn ((unif E).prod (noise E k)) (Wk L g S K σ χ k) x * f x - f x) := by funext x; field_simp
    rw [e]; exact (j1.sub jf).const_mul _
  have e5 : κ * ∫ x, ((dn ((unif E).prod (noise E k)) (Wk L g S K σ χ k) x - 1) / κ - qn L T g θ χ x) * f x ∂pos L =
      ∫ x, G x ∂pos L - ∫ x, f x ∂pos L - κ * ∫ x, qn L T g θ χ x * f x ∂pos L := by
    simp only [sub_mul]
    rw [integral_sub j6 j4, mul_sub]
    congr 1
    rw [← integral_const_mul, e1', ← integral_sub j1 jf]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only []; field_simp
  have e6 : ∫ x, (adj ((unif E).prod (noise E k)) (Fk L g S K σ χ k) (Wk L g S K σ χ k) (an L a aₙ θ χ) x - ∫ y, an L a aₙ θ χ y ∂Pk L T x) * f x ∂pos L =
      ∫ x, an L a aₙ θ χ x * G x ∂pos L - ∫ x, (∫ y, an L a aₙ θ χ y ∂Pk L T x) * f x ∂pos L := by
    simp only [sub_mul]
    rw [integral_sub j3 j5, e2']
  have e7 : ∫ x, (∫ y, an L a aₙ θ χ y ∂Pk L T x + qn L T g θ χ x) * f x ∂pos L =
      ∫ x, (∫ y, an L a aₙ θ χ y ∂Pk L T x) * f x ∂pos L + ∫ x, qn L T g θ χ x * f x ∂pos L := by
    simp only [add_mul]
    exact integral_add j5 j4
  have eG : ∫ x, ∫ y, f y ∂Nk L g S K σ χ k x ∂μ K σ χ = ∫ x, G x ∂μ K σ χ := by rw [hG]
  rw [eG, e7]
  rw [e6] at s3
  have s2' : |κ * ∫ x, ((dn ((unif E).prod (noise E k)) (Wk L g S K σ χ k) x - 1) / κ - qn L T g θ χ x) * f x ∂pos L| ≤ κ * (ε / 3) := by
    rw [abs_mul, abs_of_pos κ0]; exact mul_le_mul_of_nonneg_left s2 κ0.le
  rw [e5] at s2'
  have s3' := mul_le_mul_of_nonneg_left s3 κ0.le
  rw [← abs_of_pos κ0, ← abs_mul, abs_of_pos κ0] at s3'
  have fin : ∀ {u v w x y z e : ℝ}, u = x + y + z → |x| ≤ e / 3 * κ → |y| ≤ κ * (e / 3) → |z| ≤ κ * (e / 3) → |u| ≤ e * κ := fun {u v w x y z e} hu hx hy hz => by
    rw [hu]
    have := abs_add_le (x + y) z
    have := abs_add_le x y
    linarith
  exact fin (v := 0) (w := 0) (by ring) s1 s2' s3'

end RTS.BiasNoise
