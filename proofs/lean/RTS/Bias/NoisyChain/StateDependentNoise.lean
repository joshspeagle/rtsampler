import RTS.Bias.NoisyChain.NoiseTempers

/-!
# A noise level that depends on the position (paper: `res:state-noise`(ii))

The scores are `s(x) + g(x) ζ` with a bounded Lipschitz noise level `g`. Write `g² ∇L = ∇ψ + w` with any `C¹` function `ψ` of controlled growth.

* `nsrc_split`: the source of the noise is `ψ - P ψ - E_u ∫₀^S w(x_r)·u_r dr`.
* `state_noise`: the stationary law is `π (1 + h² a + (c h²/12) (ψ - π ψ + a_w)) + o(h²)`, where `a_w` solves the equation with the source of `w` and is bounded by
  `C/(1-ρ)` times the bound of this source.
* `state_grad`: if `g² ∇L = ∇ψ` the noise contributes `(c h²/12) (ψ - π ψ)`.
* `radial_state`: for a radial target and a radial noise level in dimension `D ≥ 3` the latter case holds at every `S > 0`, with
  `ψ(x) = ∫₀^{|x|} g(r e)² ∂_e L(r e) dr`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

set_option linter.unusedSectionVars false

namespace RTS.BiasNoise

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity ShadowGauss BiasHarris BiasAbstract BiasKernel BiasLimit BiasTame BiasOne BiasRun BiasPath
  BiasSource BiasMain BiasPot BiasErgodic BiasExp BiasGauss BiasDrift GaussianStart BiasRadial

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

/-- The part of `g² ∇L` that is left after the gradient `G` is removed. -/
noncomputable def rest (L g : E → ℝ) (G : E → E) (x : E) : E := g x ^ 2 • gradient L x - G x

/-- The source of a vector field `w`: `-E_u ∫₀^S w(x_r)·u_r dr`. -/
noncomputable def wsrc (L : E → ℝ) (S : ℝ) (w : E → E) (x : E) : ℝ :=
  -∫ u, along L S (fun z => ⟪w z.1, (z.2 : E)⟫) (x, u) ∂unif E

/-- The covariance of two functions under the target. -/
noncomputable def cv (L f φ : E → ℝ) : ℝ := ∫ x, f x * φ x ∂pos L - (∫ x, f x ∂pos L) * ∫ x, φ x ∂pos L

/-- The refreshed chain with `K` DKD steps of size `S/K` and the scores `s(x) + g(x) ζ`, with an independent standard Gaussian vector `ζ` in each step. -/
noncomputable def Ns (L g : E → ℝ) (S : ℝ) (K : ℕ) : Kernel E E :=
  ker ((unif E).prod (noise E K)) (endp (fun ζ x => nn⁻¹ • (scr L x + g x • ζ)) (DKD (S / K)) K)

theorem Nk_Ns (L g : E → ℝ) (S : ℝ) (K : ℕ) : Nk L g S K 1 0 K = Ns L g S K := by
  rw [Nk, Fk, Ns]
  congr 2
  funext ζ x
  rw [gn, zero_mul, add_zero, one_mul, one_mul]

variable {L : E → ℝ} {g ψ : E → ℝ} {G : E → E} {m b M Γ γ sb Ls S X lam : ℝ}

theorem inner_cont (h : Tame L m b M Γ γ) {w : E → E} (cw : Continuous w) : Continuous fun z : Phase E => ⟪w z.1, (z.2 : E)⟫ :=
  (cw.comp continuous_fst).inner (continuous_subtype_val.comp continuous_snd)

/-- The integral of a gradient along the trajectory. -/
theorem along_grad (h : Tame L m b M Γ γ) (S : ℝ) (hψ : ∀ x, HasGradientAt ψ (G x) x) (cG : Continuous G) (z : Phase E) :
    along L S (fun z => ⟪G z.1, (z.2 : E)⟫) z = ψ (fl L S z).1 - ψ z.1 := by
  have hd : ∀ r : ℝ, HasDerivAt (fun r => ψ (fl L r z).1) ⟪G (fl L r z).1, ((fl L r z).2 : E)⟫ r := fun r => by
    have h1 := (isRay_flow (fld_lip h) z).comp_deriv (V := ψ) (fun x => (hψ x).hasFDerivAt) r
    rw [InnerProductSpace.toDual_apply_apply] at h1
    exact h1
  have c : Continuous fun r : ℝ => ⟪G (fl L r z).1, ((fl L r z).2 : E)⟫ :=
    (inner_cont h cG).comp ((continuous_flow (fld_lip h)).comp (by fun_prop : Continuous fun r : ℝ => (r, z)))
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (c.intervalIntegrable 0 S)
  have e0 : fl L 0 z = z := flow_zero (fld_lip h) z
  rw [along, k, e0]

/-- The gradient is continuous. -/
theorem grad_cont (h : Tame L m b M Γ γ) : Continuous fun x => gradient L x := h.contScr.continuous.neg.congr fun x => neg_neg (gradient L x)

variable [Nontrivial E]

theorem wsrc_cont (h : Tame L m b M Γ γ) (S : ℝ) {w : E → E} (cw : Continuous w) : Continuous (wsrc L S w) :=
  (cont_mean (along_cont h S (inner_cont h cw))).neg

/-- The source of the noise for `g² ∇L = ∇ψ + w`. -/
theorem nsrc_split (h : Tame L m b M Γ γ) (S : ℝ) (cg : Continuous g) (hψ : ∀ x, HasGradientAt ψ (G x) x) (cG : Continuous G) (x : E) :
    nsrc L S (fun x => g x ^ 2) x = ψ x - ∫ y, ψ y ∂Pk L S x + wsrc L S (rest L g G) x := by
  have cg2 : Continuous fun x => g x ^ 2 := cg.pow 2
  have cψ : Continuous ψ := continuous_iff_continuousAt.mpr fun x => (hψ x).differentiableAt.continuousAt
  have cL := grad_cont h
  have cw : Continuous (rest L g G) := (cg2.smul cL).sub cG
  have cr := fun u : Dir E => (continuous_flow (fld_lip h)).comp (by fun_prop : Continuous fun r : ℝ => (r, ((x, u) : Phase E)))
  have pt : ∀ u : Dir E, along L S (pw L fun x => g x ^ 2) (x, u) = (ψ x - ψ (fl L S (x, u)).1) - along L S (fun z => ⟪rest L g G z.1, (z.2 : E)⟫) (x, u) := fun u => by
    have e1 : ∀ z : Phase E, pw L (fun x => g x ^ 2) z = -(⟪G z.1, (z.2 : E)⟫ + ⟪rest L g G z.1, (z.2 : E)⟫) := fun z => by
      rw [pw, rest, inner_sub_left, real_inner_smul_left, scr, inner_neg_left]; ring
    have i1 : IntervalIntegrable (fun r => ⟪G (fl L r (x, u)).1, ((fl L r (x, u)).2 : E)⟫) volume 0 S := ((inner_cont h cG).comp (cr u)).intervalIntegrable 0 S
    have i2 : IntervalIntegrable (fun r => ⟪rest L g G (fl L r (x, u)).1, ((fl L r (x, u)).2 : E)⟫) volume 0 S := ((inner_cont h cw).comp (cr u)).intervalIntegrable 0 S
    have k := along_grad h S hψ cG (x, u)
    simp only [along] at k ⊢
    simp only [e1]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_add i1 i2, k]; ring
  have i3 : Integrable (fun u : Dir E => ψ (fl L S (x, u)).1) (unif E) := int_cont (f := fun z => ψ (fl L S z).1) (cψ.comp (continuous_fst.comp (cont_fl h S))) x
  have i4 := int_cont (along_cont h S (inner_cont h cw)) x
  have i5 : Integrable (fun u : Dir E => ψ x - ψ (fl L S (x, u)).1) (unif E) := (integrable_const _).sub i3
  rw [nsrc]
  simp only [pt]
  rw [integral_sub i5 i4, integral_sub (integrable_const _) i3, integral_const, probReal_univ, one_smul, int_Pk h S cψ.measurable, wsrc]
  rfl

/-- The solution of the equation is bounded by `C/(1-ρ)` times the bound of the source. -/
theorem Pot.bound (h : Tame L m b M Γ γ) {q₀ K₁ C ρ M' : ℝ} (D : Drift (Pk L S) (wt lam) q₀ K₁) (Er : Erg (Pk L S) (wt lam) C ρ M' (pos L))
    {q a : E → ℝ} (ha : Pot L S lam q a) (cq : Continuous q) {A : ℝ} (A0 : 0 < A) (hq : ∀ x, |q x| ≤ A * wt lam x) (x : E) :
    |a x| ≤ A * (C / (1 - ρ)) * wt lam x := by
  haveI := markov_Pk h S
  haveI := h.prob
  obtain ⟨A₁, hA₁⟩ := ha.bd
  have ia := pos_int h ha.cont.measurable hA₁
  have iq : ∫ x, q x ∂pos L = 0 := by
    have ip : Integrable (fun x => ∫ y, a y ∂Pk L S x) (pos L) := by
      have e : (fun x => ∫ y, a y ∂Pk L S x) = fun x => a x - q x := funext fun x => by rw [← ha.eq x]; ring
      rw [e]; exact ia.sub (pos_int h cq.measurable hq)
    have st : ∫ x, ∫ y, a y ∂Pk L S x ∂pos L = ∫ y, a y ∂pos L := by
      have k := (StepBias.comp_int (k := Pk L S) (μ := pos L) (f := a) (by rw [Er.stat]; exact ia)).2
      rw [Er.stat] at k; exact k.symm
    simp only [← ha.eq]
    rw [integral_sub ia ip, st, sub_self]
  obtain ⟨a', ca, ba, ea, a0, -⟩ := potential h D Er cq A0 hq iq
  rw [ha.unique h D Er ⟨ca, ⟨_, ba⟩, ea, a0⟩]
  exact ba x

/-- The solution for the noise splits in the same way as the source. -/
theorem Pot.split (h : Tame L m b M Γ γ) {aₙ : E → ℝ} (ha : Pot L S lam (nsrc L S fun x => g x ^ 2) aₙ) (cg : Continuous g)
    (hψ : ∀ x, HasGradientAt ψ (G x) x) (cG : Continuous G) (l0 : 0 < lam) {A : ℝ} (bψ : ∀ x, |ψ x| ≤ A * wt lam x) :
    Pot L S lam (wsrc L S (rest L g G)) fun x => aₙ x - (ψ x - ∫ y, ψ y ∂pos L) := by
  haveI := h.prob
  haveI := markov_Pk h S
  have cψ : Continuous ψ := continuous_iff_continuousAt.mpr fun x => (hψ x).differentiableAt.continuousAt
  obtain ⟨A₁, hA₁⟩ := ha.bd
  have iψ := pos_int h cψ.measurable bψ
  have ia := pos_int h ha.cont.measurable hA₁
  have c0 : Continuous fun x => ψ x - ∫ y, ψ y ∂pos L := cψ.sub continuous_const
  have c1 : Continuous fun x => aₙ x - (ψ x - ∫ y, ψ y ∂pos L) := ha.cont.sub c0
  refine ⟨c1, ⟨A₁ + (A + |∫ y, ψ y ∂pos L|), fun x => ?_⟩, fun x => ?_, ?_⟩
  · have w1 := one_le_wt l0.le x
    refine (abs_sub _ _).trans ?_
    have k : |ψ x - ∫ y, ψ y ∂pos L| ≤ (A + |∫ y, ψ y ∂pos L|) * wt lam x := by
      refine (abs_sub _ _).trans ?_
      rw [add_mul]
      exact add_le_add (bψ x) (le_mul_of_one_le_right (abs_nonneg _) w1)
    rw [add_mul]
    exact add_le_add (hA₁ x) k
  · have i1 : Integrable (fun u : Dir E => aₙ (fl L S (x, u)).1) (unif E) := int_cont (f := fun z => aₙ (fl L S z).1) (ha.cont.comp (continuous_fst.comp (cont_fl h S))) x
    have i2 : Integrable (fun u : Dir E => ψ (fl L S (x, u)).1) (unif E) := int_cont (f := fun z => ψ (fl L S z).1) (cψ.comp (continuous_fst.comp (cont_fl h S))) x
    have i3 : Integrable (fun u : Dir E => ψ (fl L S (x, u)).1 - ∫ y, ψ y ∂pos L) (unif E) := i2.sub (integrable_const _)
    have e1 := ha.eq x
    have e2 := nsrc_split h S cg hψ cG x
    rw [int_Pk h S ha.cont.measurable] at e1
    rw [int_Pk h S cψ.measurable] at e2
    rw [int_Pk h S c1.measurable, integral_sub i1 i3, integral_sub i2 (integrable_const _), integral_const, probReal_univ, one_smul]
    linarith
  · have i3 : Integrable (fun x => ψ x - ∫ y, ψ y ∂pos L) (pos L) := iψ.sub (integrable_const _)
    rw [integral_sub ia i3, ha.mean, integral_sub iψ (integrable_const _), integral_const, probReal_univ, one_smul]; ring

theorem cv_eq (h : Tame L m b M Γ γ) {φ : E → ℝ} (mφ : Measurable φ) {A : ℝ} (bφ : ∀ x, |φ x| ≤ A * wt lam x) {f : E → ℝ} (mf : Measurable f)
    (hf : ∀ x, |f x| ≤ wt lam x) : Integrable (fun x => (φ x - ∫ y, φ y ∂pos L) * f x) (pos L) ∧
      ∫ x, (φ x - ∫ y, φ y ∂pos L) * f x ∂pos L = cv L f φ := by
  haveI := h.prob
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (bφ 0)) (wt_pos _ _)
  have i1 : Integrable (fun x => f x * φ x) (pos L) := by
    refine ((h.expint (lam + lam)).const_mul A).mono' (mf.mul mφ).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, exp_add]
    calc |f x| * |φ x| ≤ wt lam x * (A * wt lam x) := mul_le_mul (hf x) (bφ x) (abs_nonneg _) (wt_pos _ _).le
      _ = _ := by unfold wt; ring
  have i2 := (pos_int h mf (A := 1) fun x => by rw [one_mul]; exact hf x).const_mul (∫ y, φ y ∂pos L)
  have e : (fun x => (φ x - ∫ y, φ y ∂pos L) * f x) = fun x => f x * φ x - (∫ y, φ y ∂pos L) * f x := by funext x; ring
  rw [e]
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2, integral_const_mul, cv]; ring

/-- **A noise level that depends on the position** (`res:state-noise`(ii)). Here `g² ∇L = ∇ψ + w` with `w = rest L g ∇ψ`. -/
theorem state_noise (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (hg : Lev g sb Ls)
    {Q : (E → ℝ) → Prop} (U : UErgN L S lam Q) (hQ : ∀ σ : ℝ, |σ| ≤ 1 → Q fun x => σ * g x) (hψ : ∀ x, HasGradientAt ψ (G x) x) (cG : Continuous G)
    {A : ℝ} (bψ : ∀ x, |ψ x| ≤ A * wt lam x) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a aw : E → ℝ,
      (∀ K ≥ K₀, Erg (Ns L g S K) (wt lam) C ρ M' (μ K)) ∧
      Pot L S lam (src L (DKD 1) S) a ∧ Pot L S lam (wsrc L S (rest L g G)) aw ∧
      (∃ C' : ℝ, ∀ B : ℝ, 0 < B → (∀ x, |wsrc L S (rest L g G) x| ≤ B * wt lam x) → ∀ x, |aw x| ≤ B * C' * wt lam x) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L -
          nn⁻¹ / 12 * (S / K) ^ 2 * (cv L f ψ + ∫ x, aw x * f x ∂pos L)| ≤ ε * (S / K) ^ 2 := by
  haveI := h.prob
  obtain ⟨⟨q₀, K₁, C', ρ', N', D, Er⟩, -⟩ := id U
  obtain ⟨C, ρ, M', K₀, μ, a, aₙ, h1, pa, pn, h2⟩ := noisy_bias h hD S0 l0 zero_le_one le_rfl sb0 Ls0 hg U hQ (X := 0)
  have cg := lev_cont hg Ls0
  have cψ : Continuous ψ := continuous_iff_continuousAt.mpr fun x => (hψ x).differentiableAt.continuousAt
  have pw' := pn.split h cg hψ cG l0 bψ
  have cL := grad_cont h
  have cw : Continuous (rest L g G) := ((cg.pow 2).smul cL).sub cG
  refine ⟨C, ρ, M', K₀, fun K => μ K 1 0, a, _, fun K hK => ?_, pa, pw', ⟨C' / (1 - ρ'), fun B B0 hB x => ?_⟩, fun ε ε0 => ?_⟩
  · have := h1 K hK 1 0 (by simp) (by simp)
    rwa [Nk_Ns] at this
  · exact pw'.bound h D Er (wsrc_cont h S cw) B0 hB x
  · obtain ⟨K₁, H⟩ := h2 ε ε0
    refine ⟨K₁, fun K hK f mf hf => ?_⟩
    have r := H K hK 1 0 (by simp) (by simp) f mf hf
    obtain ⟨j1, j2⟩ := cv_eq h cψ.measurable bψ mf hf
    obtain ⟨A₂, hA₂⟩ := pw'.bd
    have A20 : 0 ≤ A₂ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hA₂ 0)) (wt_pos _ _)
    have j3 : Integrable (fun x => (aₙ x - (ψ x - ∫ y, ψ y ∂pos L)) * f x) (pos L) := by
      refine ((h.expint (lam + lam)).const_mul A₂).mono' (pw'.cont.measurable.mul mf).aestronglyMeasurable (.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, exp_add]
      calc |aₙ x - (ψ x - ∫ y, ψ y ∂pos L)| * |f x| ≤ (A₂ * wt lam x) * wt lam x := mul_le_mul (hA₂ x) (hf x) (abs_nonneg _) (mul_nonneg A20 (wt_pos _ _).le)
        _ = _ := by unfold wt; ring
    have e : ∫ x, aₙ x * f x ∂pos L = cv L f ψ + ∫ x, (aₙ x - (ψ x - ∫ y, ψ y ∂pos L)) * f x ∂pos L := by
      rw [← j2, ← integral_add j1 j3]
      exact integral_congr_ae (.of_forall fun x => by simp only []; ring)
    rw [e] at r
    refine le_trans (le_of_eq ?_) r
    congr 1; ring

/-- If `g² ∇L` is a gradient, the noise multiplies the target by `1 + (c h²/12) (ψ - π ψ)` at leading order. -/
theorem state_grad (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (hg : Lev g sb Ls)
    {Q : (E → ℝ) → Prop} (U : UErgN L S lam Q) (hQ : ∀ σ : ℝ, |σ| ≤ 1 → Q fun x => σ * g x) (hψ : ∀ x, HasGradientAt ψ (g x ^ 2 • gradient L x) x)
    {A : ℝ} (bψ : ∀ x, |ψ x| ≤ A * wt lam x) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, Erg (Ns L g S K) (wt lam) C ρ M' (μ K)) ∧ Pot L S lam (src L (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L - nn⁻¹ / 12 * (S / K) ^ 2 * cv L f ψ| ≤ ε * (S / K) ^ 2 := by
  have cL := grad_cont h
  obtain ⟨C, ρ, M', K₀, μ, a, aw, h1, pa, pw', ⟨C', hC⟩, h2⟩ :=
    state_noise h hD S0 l0 sb0 Ls0 hg U hQ hψ (((lev_cont hg Ls0).pow 2).smul cL) bψ
  have w0 : rest L g (fun x => g x ^ 2 • gradient L x) = fun _ => 0 := funext fun x => sub_self _
  have s0 : ∀ x, wsrc L S (rest L g fun x => g x ^ 2 • gradient L x) x = 0 := fun x => by
    rw [w0, wsrc]; simp only [inner_zero_left, along, intervalIntegral.integral_zero, MeasureTheory.integral_zero, neg_zero]
  have a0 : ∀ x, aw x = 0 := fun x => by
    have w1 := wt_pos lam x
    refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun δ δ0 => ?_) (abs_nonneg _))
    have k : |C'| * wt lam x < |C'| * wt lam x + 1 := by linarith
    have p0 : 0 < |C'| * wt lam x + 1 := by positivity
    have r := hC (δ / (|C'| * wt lam x + 1)) (by positivity) (fun y => by rw [s0, abs_zero]; exact (mul_pos (by positivity) (wt_pos _ _)).le) x
    refine r.trans ?_
    rw [zero_add, mul_assoc, div_mul_eq_mul_div, div_le_iff₀ p0]
    have : C' * wt lam x ≤ |C'| * wt lam x := mul_le_mul_of_nonneg_right (le_abs_self _) w1.le
    nlinarith
  refine ⟨C, ρ, M', K₀, μ, a, h1, pa, fun ε ε0 => ?_⟩
  obtain ⟨K₁, H⟩ := h2 ε ε0
  refine ⟨K₁, fun K hK f mf hf => ?_⟩
  have r := H K hK f mf hf
  simpa only [a0, zero_mul, MeasureTheory.integral_zero, add_zero] using r

/-- The derivative along the ray through `e`. -/
noncomputable def ray (L g : E → ℝ) (e : E) (r : ℝ) : ℝ := g (r • e) ^ 2 * ⟪gradient L (r • e), e⟫

/-- The potential of `g² ∇L` for radial functions `L` and `g`. -/
noncomputable def rpot (L g : E → ℝ) (e : E) (x : E) : ℝ := ∫ r in (0 : ℝ)..‖x‖, ray L g e r

theorem hasFDerivAt_norm' {x : E} (hx : x ≠ 0) : HasFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have n0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)
  have e1 : (fun y : E => √(‖y‖ ^ 2)) = fun y => ‖y‖ := funext fun y => Real.sqrt_sq (norm_nonneg _)
  rw [e1, Real.sqrt_sq n0.le] at h1
  refine h1.congr_fderiv ?_
  ext v
  change 1 / (2 * ‖x‖) * (2 • innerSL ℝ x) v = ‖x‖⁻¹ * innerSL ℝ x v
  have e2 : (2 • innerSL ℝ x) v = 2 * innerSL ℝ x v := by rw [two_smul, two_mul]; rfl
  rw [e2]; field_simp

theorem ray_cont (h : Tame L m b M Γ γ) (cg : Continuous g) (e : E) : Continuous (ray L g e) := by
  have c : Continuous fun r : ℝ => r • e := continuous_id.smul continuous_const
  exact ((cg.comp c).pow 2).mul (((grad_cont h).comp c).inner continuous_const)

/-- For radial `L` and `g` the field `g² ∇L` is the gradient of `rpot`. -/
theorem rpot_grad (hrot : ∀ (j : E ≃ₗᵢ[ℝ] E) x, L (j x) = L x) (h : Tame L m b M Γ γ) (hgr : ∀ (j : E ≃ₗᵢ[ℝ] E) x, g (j x) = g x) (cg : Continuous g)
    {e : E} (he : ‖e‖ = 1) (x : E) : HasGradientAt (rpot L g e) (g x ^ 2 • gradient L x) x := by
  have R := scr_rot (h.smooth.differentiable (by norm_num)) hrot
  have cr := ray_cont h cg e
  have F : ∀ r : ℝ, HasDerivAt (fun r => ∫ t in (0 : ℝ)..r, ray L g e t) (ray L g e r) r := fun r => (cr.integral_hasStrictDerivAt 0 r).hasDerivAt
  rcases eq_or_ne x 0 with rfl | hx
  · have g0 : gradient L (0 : E) = 0 := by
      have k := R (LinearIsometryEquiv.neg ℝ) 0
      simp only [LinearIsometryEquiv.coe_neg, neg_zero, scr, neg_neg] at k
      have : (2 : ℝ) • gradient L (0 : E) = 0 := by rw [two_smul]; nth_rewrite 1 [← k]; simp
      exact (smul_eq_zero.mp this).resolve_left two_ne_zero
    have r0 : ray L g e 0 = 0 := by rw [ray, zero_smul, g0, inner_zero_left, mul_zero]
    rw [g0, smul_zero, hasGradientAt_iff_hasFDerivAt, map_zero, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c c0
    have k := hasDerivAt_iff_isLittleO_nhds_zero.mp (F 0)
    rw [Asymptotics.isLittleO_iff] at k
    have k2 := k c0
    have nt : Tendsto (fun y : E => ‖y‖) (𝓝 0) (𝓝 0) := by simpa using (continuous_norm (E := E)).tendsto 0
    filter_upwards [nt.eventually k2] with y hy
    simp only [zero_add, intervalIntegral.integral_same, sub_zero, r0, smul_zero, norm_norm] at hy
    simp only [zero_add, rpot, norm_zero, intervalIntegral.integral_same, sub_zero]
    have e0 : (∫ r in (0 : ℝ)..‖y‖, ray L g e r) - (0 : E →L[ℝ] ℝ) y = ∫ r in (0 : ℝ)..‖y‖, ray L g e r := sub_zero _
    rw [e0]; exact hy
  · have n0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h1 := (F ‖x‖).comp_hasFDerivAt x (hasFDerivAt_norm' hx)
    rw [hasGradientAt_iff_hasFDerivAt]
    refine HasFDerivAt.congr_fderiv h1 ?_
    obtain ⟨u, hu⟩ : ∃ u : Dir E, (u : E) = ‖x‖⁻¹ • x := ⟨⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]; field_simp⟩, rfl⟩
    have xu : x = ‖x‖ • (u : E) := by rw [hu, smul_smul, mul_inv_cancel₀ n0.ne', one_smul]
    obtain ⟨j, hj⟩ : ∃ j : E ≃ₗᵢ[ℝ] E, j e = (u : E) := ⟨(ℝ ∙ (e - (u : E)))ᗮ.reflection, Submodule.reflection_sub (by rw [he, norm_dir])⟩
    have e1 : j (‖x‖ • e) = x := by rw [map_smul, hj]; exact xu.symm
    have e2 : g x = g (‖x‖ • e) := by rw [← hgr j (‖x‖ • e), e1]
    have e3 : scr L x = j (scr L (‖x‖ • e)) := by rw [← R j (‖x‖ • e), e1]
    have e4 : ⟪(u : E), scr L (‖x‖ • (u : E))⟫ = ⟪scr L (‖x‖ • e), e⟫ := by
      rw [← xu, e3, ← hj, j.inner_map_map, real_inner_comm]
    have e5 : scr L x = ⟪scr L (‖x‖ • e), e⟫ • (u : E) := by
      have := R.par ‖x‖ u
      rw [e4, ← xu] at this; exact this
    have e6 : gradient L x = ⟪gradient L (‖x‖ • e), e⟫ • (u : E) := by
      simp only [scr, inner_neg_left, neg_smul, neg_inj] at e5; exact e5
    ext v
    rw [InnerProductSpace.toDual_apply_apply, e6, ray, e2, hu]
    simp only [real_inner_smul_left]
    change g (‖x‖ • e) ^ 2 * ⟪gradient L (‖x‖ • e), e⟫ * (‖x‖⁻¹ * innerSL ℝ x v) = _
    rw [innerSL_apply_apply]; ring

theorem rpot_growth (h : Tame L m b M Γ γ) (l0 : 0 < lam) (hg : ∀ x, |g x| ≤ sb) {e : E} (he : ‖e‖ = 1) : ∃ A, ∀ x, |rpot L g e x| ≤ A * wt lam x := by
  have M0 := h.M0
  have s0 := norm_nonneg (scr L 0)
  obtain ⟨A', A0', hA'⟩ := quad_wt (E := E) l0
  refine ⟨sb ^ 2 * (‖scr L 0‖ + M) * A', fun x => ?_⟩
  have nx := norm_nonneg x
  have k := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := ‖x‖) (C := sb ^ 2 * (‖scr L 0‖ + M * ‖x‖)) (f := ray L g e) fun r hr => by
    rw [uIoc_of_le nx] at hr
    have n1 : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr.1.le]
    have k1 := h.growth (r • e)
    rw [n1] at k1
    have k2 : ‖gradient L (r • e)‖ ≤ ‖scr L 0‖ + M * ‖x‖ := by
      have e1 : ‖gradient L (r • e)‖ = ‖scr L (r • e)‖ := (norm_neg _).symm
      rw [e1]; nlinarith [mul_le_mul_of_nonneg_left hr.2 M0.le]
    rw [ray, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hg _) 2) ?_ (abs_nonneg _) (sq_nonneg _)
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [he, mul_one]
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg nx] at k
  rw [rpot]
  refine k.trans ?_
  have k3 : (‖scr L 0‖ + M * ‖x‖) * ‖x‖ ≤ (‖scr L 0‖ + M) * (1 + ‖x‖) ^ 2 := by
    nlinarith [mul_nonneg s0 nx, mul_nonneg M0.le nx, mul_nonneg s0 (sq_nonneg ‖x‖), mul_nonneg M0.le (sq_nonneg ‖x‖)]
  calc sb ^ 2 * (‖scr L 0‖ + M * ‖x‖) * ‖x‖ = sb ^ 2 * ((‖scr L 0‖ + M * ‖x‖) * ‖x‖) := by ring
    _ ≤ sb ^ 2 * ((‖scr L 0‖ + M) * (1 + ‖x‖) ^ 2) := by gcongr
    _ ≤ sb ^ 2 * ((‖scr L 0‖ + M) * (A' * wt lam x)) := by gcongr; exact hA' x
    _ = _ := by ring

/-- **Radial targets with a radial noise level** (`res:state-noise`(ii)), every `S > 0`: the law is `π (1 + h² a + (c h²/12) (ψ - π ψ)) + o(h²)` with
`ψ(x) = ∫₀^{|x|} g(r e)² ∂_e L(r e) dr`. -/
theorem radial_state (hrot : ∀ (j : E ≃ₗᵢ[ℝ] E) x, L (j x) = L x) (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam)
    (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (hg : Lev g sb Ls) (hgr : ∀ (j : E ≃ₗᵢ[ℝ] E) x, g (j x) = g x) {e : E} (he : ‖e‖ = 1) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, Erg (Ns L g S K) (wt lam) C ρ M' (μ K)) ∧ Pot L S lam (src L (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L - nn⁻¹ / 12 * (S / K) ^ 2 * cv L f (rpot L g e)| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨A, hA⟩ := rpot_growth h l0 hg.bd he
  have hQ : ∀ σ : ℝ, |σ| ≤ 1 → (fun sg : E → ℝ => Lev sg sb Ls ∧ ∀ (j : E ≃ₗᵢ[ℝ] E) x, sg (j x) = sg x) fun x => σ * g x := fun σ hσ => by
    refine ⟨?_, fun j x => by simp only [hgr]⟩
    have := lev_smul hg hσ sb0 Ls0
    simpa only [one_mul] using this
  exact state_grad h (by omega) S0 l0 sb0 Ls0 hg (uerg_radial hrot h hD S0 sb0 Ls0 l0) hQ (rpot_grad hrot h hgr (lev_cont hg Ls0) he) hA

end RTS.BiasNoise
