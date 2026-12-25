import RTS.Bias.GaussianRemainder.TemperingRemainder

/-!
# The remainder `O(h⁴ + σ² h³)` at every step of the trajectory (paper: `thm:gauss`, `prop:detemper`(ii))

`N(0, I_D)`, `D ≥ 3`, `0 < S < π √((D-1)/3)`. The stationary chain starts a trajectory from its stationary law, and `x_k` is the position after `k ≤ K` steps of size
`h = S/K`, `T = k h`. Then `E f(x_k) = π f + h² ⟨a_T, f⟩ + (c σ²/12 - χ) h² Cov(f, L) + O(h⁴ + (σ² + |χ|) h³)` with `a_T = P_T a + E_u[φ(z_T) - φ(z_0)]`, uniformly in `k ≤ K`,
`|σ| ≤ σ̄`, `|χ| ≤ X` and the measurable `f` with `|f| ≤ e^{λ|x|}` (`record_rate`). The case `χ = 0` is `thm:gauss` (`gauss_record`), and `χ = c σ²/12` is
`prop:detemper`(ii) (`detemper_record`). The last record `k = K` is the stationary law of the chain.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.CausticRecord
open Sampler Existence FlowMap FlowSteps RadialChain GaussianStart ShadowThm ShadowMain ShadowGauss ShadowEnergy
  BiasHarris BiasAbstract BiasKernel BiasMain BiasTame BiasSource BiasPot BiasLimit BiasErgodic BiasRun BiasDrift BiasGauss BiasOne BiasPath BiasExp BiasNoise
  CausticMean CausticSol CausticStep CausticOne CausticNoise

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "cc" => (cod E : ℝ)⁻¹

/-- An integral against a test function is at most the weighted norm. -/
theorem pair_le {pr : Measure E} {lam : ℝ} {g f : E → ℝ} (mg : Measurable g) (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x)
    (i : Integrable (fun x => |g x| * wt lam x) pr) : Integrable (fun x => g x * f x) pr ∧ |∫ x, g x * f x ∂pr| ≤ ∫ x, |g x| * wt lam x ∂pr := by
  have pt : ∀ x, ‖g x * f x‖ ≤ |g x| * wt lam x := fun x => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
  refine ⟨i.mono' (mg.mul mf).aestronglyMeasurable (.of_forall pt), ?_⟩
  have := norm_integral_le_of_norm_le i (.of_forall pt)
  rwa [Real.norm_eq_abs] at this

variable [Nontrivial E]

/-- **The density of the position after `k` steps.** -/
theorem dens_rec (hD : 2 ≤ Module.finrank ℝ E) {Sg X S : ℝ} (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (S0 : 0 < S) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ K : ℕ, 0 < K → S / K ≤ 1 → ∀ k ≤ K, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → |χ * (S / K) ^ 2| ≤ 1 → ∀ x : E,
      |dn ((unif E).prod (noise E k)) (Wk L0 (fun _ => 1) S K σ χ k) x - 1 - (S / K) ^ 2 * qn L0 (k * (S / K)) (fun _ => 1) (cc / 12 * σ ^ 2) χ x| ≤
        A * exp (B * ‖x‖) * ((S / K) ^ 4 + (σ ^ 2 + |χ|) * (S / K) ^ 3) := by
  obtain ⟨A, B, A0, B0, H⟩ := run_weight (E := E) hD Sg0 X0 S0.le
  refine ⟨A, B, A0, B0, fun K hK h1 k hk σ χ hσ hχ hχt x => ?_⟩
  have h := tame_L0 (E := E)
  obtain ⟨-, TS⟩ := len_le hK S0.le hk
  have h0 : 0 ≤ S / K := by positivity
  have p : Par (E := E) (fun _ => σ) (1 + χ * (S / K) ^ 2) (S / K) Sg 0 := par_const h0 h1 hσ (by rwa [add_sub_cancel_left])
  obtain ⟨T, hT⟩ : ∃ T, T = (k : ℝ) * (S / K) := ⟨_, rfl⟩
  obtain ⟨j1, j2⟩ := mean_Gf T (cc / 12 * σ ^ 2) χ x
  obtain ⟨-, i1⟩ := gr_dir (EW_gr h hD p Sg0 gr_one k) x
  have i2 : Integrable (fun u : Dir E => EW L0 (fun _ => σ) (1 + χ * (S / K) ^ 2) (S / K) k (fun _ => 1) (x, u) - 1) (unif E) := i1.sub (integrable_const _)
  rw [Wk_one, dn_eq h hD p Sg0 k x, ← hT, ← j2]
  have e : ∫ u, EW L0 (fun _ => σ) (1 + χ * (S / K) ^ 2) (S / K) k (fun _ => 1) (x, u) ∂unif E - 1 -
      (S / K) ^ 2 * ∫ u, (Gf (cc / 12 * σ ^ 2 - χ) (fl L0 T (x, u)) - Gf (cc / 12 * σ ^ 2 - χ) (x, u)) ∂unif E =
      ∫ u, (EW L0 (fun _ => σ) (1 + χ * (S / K) ^ 2) (S / K) k (fun _ => 1) (x, u) - 1 -
        (S / K) ^ 2 * (Gf (cc / 12 * σ ^ 2 - χ) (fl L0 T (x, u)) - Gf (cc / 12 * σ ^ 2 - χ) (x, u))) ∂unif E := by
    rw [integral_sub i2 (j1.const_mul _), integral_sub i1 (integrable_const _), integral_const, probReal_univ, one_smul, integral_const_mul]
  rw [e]
  refine CausticRate.mean_le fun u => ?_
  have q := H σ χ (S / K) hσ hχ h0 h1 hχt k TS (x, u)
  rw [← hT, show cc * σ ^ 2 / 12 = cc / 12 * σ ^ 2 by ring] at q
  exact q.trans (le_of_eq (mul_comm _ _))

/-- **The adjoint of `k` steps** on functions of the class. -/
theorem adj_rec (hD : 2 ≤ Module.finrank ℝ E) {Sg X S C B : ℝ} (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (S0 : 0 < S) (C0 : 0 ≤ C) (B0 : 0 ≤ B) : ∃ A' B' : ℝ, 0 ≤ A' ∧ 0 ≤ B' ∧
    ∀ F : E → ℝ, Continuous F → Sm C B (fun z : Phase E => F z.1) → ∀ K : ℕ, 0 < K → S / K ≤ 1 → ∀ k ≤ K, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → |χ * (S / K) ^ 2| ≤ 1 →
      ∀ x : E, |adj ((unif E).prod (noise E k)) (Fk L0 (fun _ => 1) S K σ χ k) (Wk L0 (fun _ => 1) S K σ χ k) F x - ∫ y, F y ∂Pk L0 (k * (S / K)) x| ≤
        A' * exp (B' * ‖x‖) * ((S / K) ^ 2 + S / K * σ ^ 2) := by
  obtain ⟨A, B', A0, B0', H⟩ := run_err (E := E) hD Sg0 X0 B0 S0.le
  refine ⟨C * A, B', by positivity, B0', fun F cF hF K hK h1 k hk σ χ hσ hχ hχt x => ?_⟩
  have h := tame_L0 (E := E)
  obtain ⟨-, TS⟩ := len_le hK S0.le hk
  have h0 : 0 ≤ S / K := by positivity
  have p : Par (E := E) (fun _ => σ) (1 + χ * (S / K) ^ 2) (S / K) Sg 0 := par_const h0 h1 hσ (by rwa [add_sub_cancel_left])
  have ha : |1 + χ * (S / K) ^ 2 - 1| ≤ X * (S / K) ^ 2 := by
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg (S / (K : ℝ)))]; exact mul_le_mul_of_nonneg_right hχ (sq_nonneg _)
  have gF : Gr fun z : Phase E => F z.1 := hF.gr C0 B0
  obtain ⟨T, hT⟩ : ∃ T, T = (k : ℝ) * (S / K) := ⟨_, rfl⟩
  obtain ⟨-, i1⟩ := gr_dir (EW_gr h hD p Sg0 gF k) x
  have i2 : Integrable (fun u : Dir E => F (fl (L0 : E → ℝ) T (x, u)).1) (unif E) :=
    int_cont (f := fun z => F (fl (L0 : E → ℝ) T z).1) (cF.comp (continuous_fst.comp (cont_fl h T))) x
  rw [Fk_one, Wk_one, adj_eq h hD p Sg0 k gF x, ← hT, int_Pk h T cF.measurable, ← integral_sub i1 i2]
  refine CausticRate.mean_le fun u => ?_
  have q := H C _ C0 hF σ _ (S / K) p ha k TS (x, u)
  rw [← hT] at q
  refine q.trans (le_of_eq ?_)
  ring

/-- The pairing with the density correction of the noisy chain. -/
theorem pair_an {S lam : ℝ} (l0 : 0 < lam) {q a : E → ℝ} (pa : Pot (L0 : E → ℝ) S lam q a) (θ χ : ℝ) {f : E → ℝ} (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x) :
    ∫ x, an L0 a (fun x => L0 x - ∫ y, L0 y ∂pos (L0 : E → ℝ)) θ χ x * f x ∂pos (L0 : E → ℝ) = ∫ x, a x * f x ∂pos (L0 : E → ℝ) + (θ - χ) * covL L0 f := by
  have h := tame_L0 (E := E)
  rw [an_pair h l0 pa (pot_L (E := E) h l0 S) θ χ mf hf, (covL_eq h l0 mf (A := 1) fun x => by rw [one_mul]; exact hf x).2]; ring

omit [Nontrivial E] [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- From the end of the trajectory to an earlier step. Here `w` is the density and `a'` the adjoint of the first `k` steps, `G` is the mean of `f` after `k` steps, and `I` is
the mean of `G` under the stationary law. -/
theorem record_identity [NormedSpace ℝ E] {pr : Measure E} {f G b w a' P q : E → ℝ} {I t : ℝ} (j1 : Integrable (fun x => w x * f x) pr)
    (e1 : ∫ x, G x ∂pr = ∫ x, w x * f x ∂pr) (j3 : Integrable (fun x => a' x * f x) pr) (e2 : ∫ x, b x * G x ∂pr = ∫ x, a' x * f x ∂pr) (jf : Integrable f pr)
    (j4 : Integrable (fun x => q x * f x) pr) (j5 : Integrable (fun x => P x * f x) pr) :
    I - ∫ x, f x ∂pr - t * ∫ x, (P x + q x) * f x ∂pr =
      (I - ∫ x, G x ∂pr - t * ∫ x, b x * G x ∂pr) + ∫ x, (w x - 1 - t * q x) * f x ∂pr + t * ∫ x, (a' x - P x) * f x ∂pr := by
  have h1 : ∫ x, (w x - 1 - t * q x) * f x ∂pr = ∫ x, w x * f x ∂pr - ∫ x, f x ∂pr - t * ∫ x, q x * f x ∂pr := by
    have pt : ∀ x, (w x - 1 - t * q x) * f x = w x * f x - f x - t * (q x * f x) := fun x => by ring
    have j6 : Integrable (fun x => w x * f x - f x) pr := j1.sub jf
    simp only [pt]
    rw [integral_sub j6 (j4.const_mul _), integral_sub j1 jf, integral_const_mul]
  have h2 : ∫ x, (a' x - P x) * f x ∂pr = ∫ x, a' x * f x ∂pr - ∫ x, P x * f x ∂pr := by
    simp only [sub_mul]; exact integral_sub j3 j5
  have h3 : ∫ x, (P x + q x) * f x ∂pr = ∫ x, P x * f x ∂pr + ∫ x, q x * f x ∂pr := by
    simp only [add_mul]; exact integral_add j5 j4
  rw [h1, h2, h3, e1, e2]; ring

/-- The bound at the trajectory ends for test functions that are bounded by a multiple of the weight. -/
theorem scaled_end {S lam : ℝ} (l0 : 0 < lam) {q a : E → ℝ} (pa : Pot (L0 : E → ℝ) S lam q a) {μ : Measure E} {θ χ t r Λ : ℝ} (Λ0 : 0 < Λ)
    (H : ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
      |∫ y, f y ∂μ - ∫ y, f y ∂pos (L0 : E → ℝ) - t * ∫ x, a x * f x ∂pos (L0 : E → ℝ) - (θ - χ) * t * covL L0 f| ≤ r)
    {G : E → ℝ} (mG : Measurable G) (bG : ∀ x, |G x| ≤ Λ * wt lam x) :
    |∫ y, G y ∂μ - ∫ y, G y ∂pos (L0 : E → ℝ) - t * ∫ x, an L0 a (fun x => L0 x - ∫ y, L0 y ∂pos (L0 : E → ℝ)) θ χ x * G x ∂pos (L0 : E → ℝ)| ≤ Λ * r := by
  have mG' : Measurable fun x => Λ⁻¹ * G x := mG.const_mul _
  have bG' : ∀ x, |Λ⁻¹ * G x| ≤ wt lam x := fun x => by
    rw [abs_mul, abs_of_pos (inv_pos.mpr Λ0), inv_mul_le_iff₀ Λ0]; exact bG x
  have k := H _ mG' bG'
  have e4 := pair_an l0 pa θ χ mG' bG'
  generalize an L0 a (fun x => L0 x - ∫ y, L0 y ∂pos (L0 : E → ℝ)) θ χ = b at e4 ⊢
  have e3 : (fun x => b x * (Λ⁻¹ * G x)) = fun x => Λ⁻¹ * (b x * G x) := by funext x; ring
  rw [e3, integral_const_mul] at e4
  have e5 : ∫ y, Λ⁻¹ * G y ∂μ - ∫ y, Λ⁻¹ * G y ∂pos (L0 : E → ℝ) - t * ∫ x, a x * (Λ⁻¹ * G x) ∂pos (L0 : E → ℝ) - (θ - χ) * t * covL L0 (fun x => Λ⁻¹ * G x) =
      Λ⁻¹ * (∫ y, G y ∂μ - ∫ y, G y ∂pos (L0 : E → ℝ) - t * ∫ x, b x * G x ∂pos (L0 : E → ℝ)) := by
    rw [integral_const_mul, integral_const_mul]
    linear_combination t * e4
  rwa [e5, abs_mul, abs_of_pos (inv_pos.mpr Λ0), inv_mul_le_iff₀ Λ0] at k

/-- Below the Sturm length the density correction of the noisy chain belongs to the class, uniformly in the noise level and the score factor. -/
theorem corr_sm (hD : 3 ≤ Module.finrank ℝ E) {S lam : ℝ} (hS : S ∈ Ioo 0 (π * √(((Module.finrank ℝ E : ℝ) - 1) / 3))) (l0 : 0 < lam) {a : E → ℝ}
    (pa : Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a) (Θ : ℝ) : ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ θ χ : ℝ, |θ - χ| ≤ Θ →
      Sm C B fun z : Phase E => an L0 a (fun x => L0 x - ∫ y, L0 y ∂pos (L0 : E → ℝ)) θ χ z.1 := by
  rw [← CausticRate.sturm_len (by omega)] at hS
  obtain ⟨A, ba⟩ := pa.bd
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (ba 0)) (wt_pos _ _)
  have a0 := pa.mean
  rw [pos_L0] at a0
  obtain ⟨C₂, B₂, C20, B20, r1, r2⟩ := reg hD hS l0 pa.cont ba pa.eq a0
  obtain ⟨C₃, B₃, C30, B30, sa⟩ := Sm.of_pos A0 l0.le C20 B20 ba r1 r2
  exact an_sm C30 B30 sa Θ

/-- Its growth. -/
theorem corr_bd {S lam : ℝ} (l0 : 0 < lam) {q a : E → ℝ} (pa : Pot (L0 : E → ℝ) S lam q a) (θ χ : ℝ) : ∃ A, 0 ≤ A ∧
    ∀ x, |an L0 a (fun x => L0 x - ∫ y, L0 y ∂pos (L0 : E → ℝ)) θ χ x| ≤ A * wt lam x := by
  obtain ⟨A, ba⟩ := pa.bd
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (ba 0)) (wt_pos _ _)
  obtain ⟨A', bn⟩ := (pot_L (E := E) tame_L0 l0 S).bd
  have A'0 : 0 ≤ A' := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (bn 0)) (wt_pos _ _)
  refine ⟨A + |θ| * A' + |χ| * A', by positivity, fun x => ?_⟩
  rw [an]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul]
  have k1 := mul_le_mul_of_nonneg_left (bn x) (abs_nonneg θ)
  have k2 := mul_le_mul_of_nonneg_left (bn x) (abs_nonneg χ)
  have k3 := ba x
  linarith

/-- The two weighted errors of `k` steps against a test function. -/
theorem two_errors (hD : 3 ≤ Module.finrank ℝ E) {S lam Sg X : ℝ} (hS : S ∈ Ioo 0 (π * √(((Module.finrank ℝ E : ℝ) - 1) / 3))) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg)
    (X0 : 0 ≤ X) {a : E → ℝ} (pa : Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 0 < K → S / K ≤ 1 → ∀ k ≤ K, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X →
      |χ * (S / K) ^ 2| ≤ 1 → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
      |∫ x, (dn ((unif E).prod (noise E k)) (Wk L0 (fun _ => 1) S K σ χ k) x - 1 - (S / K) ^ 2 * qn L0 (k * (S / K)) (fun _ => 1) (cc / 12 * σ ^ 2) χ x) * f x
        ∂pos (L0 : E → ℝ)| ≤ C * ((S / K) ^ 4 + (σ ^ 2 + |χ|) * (S / K) ^ 3) ∧
      |∫ x, (adj ((unif E).prod (noise E k)) (Fk L0 (fun _ => 1) S K σ χ k) (Wk L0 (fun _ => 1) S K σ χ k)
          (an L0 a (fun x => L0 x - ∫ y, L0 y ∂pos (L0 : E → ℝ)) (cc / 12 * σ ^ 2) χ) x -
        ∫ y, an L0 a (fun x => L0 x - ∫ y, L0 y ∂pos (L0 : E → ℝ)) (cc / 12 * σ ^ 2) χ y ∂Pk L0 (k * (S / K)) x) * f x ∂pos (L0 : E → ℝ)| ≤
          C * ((S / K) ^ 2 + S / K * σ ^ 2) := by
  have hD2 : 2 ≤ Module.finrank ℝ E := by omega
  have S0 := hS.1
  have h := tame_L0 (E := E)
  obtain ⟨c0, c1⟩ := c_bounds hD2
  obtain ⟨C₄, B₄, C40, B40, sn⟩ := corr_sm hD hS l0 pa (Sg ^ 2 + X)
  obtain ⟨Ad, Bd, Ad0, Bd0, hd⟩ := dens_rec (E := E) hD2 Sg0 X0 S0
  obtain ⟨Aa, Ba, Aa0, Ba0, haa⟩ := adj_rec (E := E) hD2 Sg0 X0 S0 C40 B40
  have pn := pot_L (E := E) h l0 S
  have hT : ∀ C : ℝ, Integrable (fun x : E => exp (C * ‖x‖)) (pos (L0 : E → ℝ)) := h.expint
  obtain ⟨Id, hId⟩ : ∃ Id, Id = ∫ x : E, exp ((Bd + lam) * ‖x‖) ∂pos (L0 : E → ℝ) := ⟨_, rfl⟩
  obtain ⟨Ia, hIa⟩ : ∃ Ia, Ia = ∫ x : E, exp ((Ba + lam) * ‖x‖) ∂pos (L0 : E → ℝ) := ⟨_, rfl⟩
  have Id0 : 0 ≤ Id := by rw [hId]; exact integral_nonneg fun _ => (exp_pos _).le
  have Ia0 : 0 ≤ Ia := by rw [hIa]; exact integral_nonneg fun _ => (exp_pos _).le
  refine ⟨Ad * Id + Aa * Ia, by positivity, fun K hKp t1 k hk σ χ hσ hχ hχ1 f mf hf => ?_⟩
  have θb : |cc / 12 * σ ^ 2 - χ| ≤ Sg ^ 2 + X := by
    refine (abs_sub _ _).trans (add_le_add ?_ hχ)
    have s2 : σ ^ 2 ≤ Sg ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hσ 2
    rw [abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_right c1 (sq_nonneg σ)
    linarith [sq_nonneg σ]
  have R := rev_k (E := E) h (g := fun _ => (1 : ℝ)) measurable_const S K σ χ k
  have cb := an_cont h pa.cont pn.cont (cc / 12 * σ ^ 2) χ
  have sb := sn (cc / 12 * σ ^ 2) χ θb
  have dd := hd K hKp t1 k hk σ χ hσ hχ hχ1
  have da := haa _ cb sb K hKp t1 k hk σ χ hσ hχ hχ1
  generalize an L0 a (fun x => L0 x - ∫ y, L0 y ∂pos (L0 : E → ℝ)) (cc / 12 * σ ^ 2) χ = b at cb da ⊢
  have mw : Measurable (dn ((unif E).prod (noise E k)) (Wk (L0 : E → ℝ) (fun _ => 1) S K σ χ k)) :=
    ((R.mW.neg.exp).stronglyMeasurable.integral_prod_right').measurable
  have ma' : Measurable (adj ((unif E).prod (noise E k)) (Fk L0 (fun _ => 1) S K σ χ k) (Wk L0 (fun _ => 1) S K σ χ k) b) :=
    (((cb.measurable.comp R.mF).mul R.mW.neg.exp).stronglyMeasurable.integral_prod_right').measurable
  have cqn : Continuous (qn (L0 : E → ℝ) (k * (S / K)) (fun _ => 1) (cc / 12 * σ ^ 2) χ) :=
    ((src_cont h (DKD 1) _).add ((nsrc_cont h _ (continuous_const.pow 2)).const_mul _)).sub ((nsrc_cont h _ continuous_const).const_mul _)
  have cP : Continuous fun x => ∫ y, b y ∂Pk L0 (k * (S / K)) x := feller h _ cb
  have t0 : 0 ≤ S / K := by positivity
  constructor
  · have m1 := (mw.sub_const 1).sub (cqn.measurable.const_mul ((S / K) ^ 2))
    obtain ⟨i1, k1⟩ := CausticRate.weighted_le (lam := lam) hT m1 dd
    refine ((pair_le m1 mf hf i1).2.trans k1).trans ?_
    rw [← hId]
    exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg Aa0 Ia0]) (by positivity)
  · have m2 := ma'.sub cP.measurable
    obtain ⟨i2, k2⟩ := CausticRate.weighted_le (lam := lam) hT m2 da
    refine ((pair_le m2 mf hf i2).2.trans k2).trans ?_
    rw [← hIa]
    exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg Ad0 Id0]) (by positivity)

/-- **Every step of the trajectory, with the rate.** The standard Gaussian in dimension `D ≥ 3`, `0 < S < π √((D-1)/3)`, the scores `(1 + χ h²)(s(x) + σ ζ)`. -/
theorem record_rate (hD : 3 ≤ Module.finrank ℝ E) {S lam Sg X : ℝ} (hS : S ∈ Ioo 0 (π * √(((Module.finrank ℝ E : ℝ) - 1) / 3))) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg)
    (X0 : 0 ≤ X) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Erg (Nr (L0 : E → ℝ) S K σ (1 + χ * (S / K) ^ 2) K) (wt lam) C ρ M' (μ K σ χ)) ∧
      Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂Nr (L0 : E → ℝ) S K σ (1 + χ * (S / K) ^ 2) k x ∂μ K σ χ - ∫ y, f y ∂stdGaussian E -
          (S / K) ^ 2 * ∫ x, rcd L0 a (k * (S / K)) x * f x ∂stdGaussian E - (cc / 12 * σ ^ 2 - χ) * (S / K) ^ 2 * covL L0 f| ≤
          C₁ * ((S / K) ^ 4 + (σ ^ 2 + |χ|) * (S / K) ^ 3) := by
  have S0 := hS.1
  have h := tame_L0 (E := E)
  haveI := h.prob
  obtain ⟨C, ρ, M', K₀, μ, a, Er, pa, C₁, C10, H⟩ := noise_rate (E := E) hD hS l0 Sg0 X0
  obtain ⟨C₂, C20, HE⟩ := two_errors hD hS l0 Sg0 X0 pa
  obtain ⟨K₄, k4, H4⟩ := large (E := E) (Sg := Sg) S0 X0 zero_le_one le_rfl lev_one
  refine ⟨C, ρ, M', max K₀ K₄, μ, a, fun K hK => Er K ((le_max_left _ _).trans hK), pa, exp (lam * S) * C₁ + 2 * C₂, by positivity,
    fun K hK σ χ hσ hχ k hk f mf hf => ?_⟩
  have hK0 : K₀ ≤ K := (le_max_left _ _).trans hK
  have hKp : 0 < K := by have := (le_max_right K₀ K₄).trans hK; omega
  obtain ⟨tp, t1, H5⟩ := H4 K ((le_max_right _ _).trans hK)
  have hχ1 : |χ * (S / K) ^ 2| ≤ 1 := (H5 σ χ hσ hχ).2.2.trans (by norm_num)
  obtain ⟨T0, TS⟩ := len_le hKp S0.le hk
  have H' := H K hK0 σ χ hσ hχ
  obtain ⟨s2, s3⟩ := HE K hKp t1 k hk σ χ hσ hχ hχ1 f mf hf
  have θT : |cc / 12 * σ ^ 2| ≤ cc / 12 * Sg ^ 2 := theta_bd hσ
  obtain ⟨A₄, A40, h4⟩ := qn_growth (E := E) h S0.le l0 lev_one (cc / 12 * Sg ^ 2) X (by positivity) X0
  have h4' := h4 _ T0 TS _ χ θT hχ
  obtain ⟨Ab, Ab0, hAb⟩ := corr_bd l0 pa (cc / 12 * σ ^ 2) χ
  have cb := an_cont h pa.cont (pot_L (E := E) h l0 S).cont (cc / 12 * σ ^ 2) χ
  have eT := noise_rcd h pa.cont (aₙ := fun x => L0 x - ∫ y, L0 y ∂pos (L0 : E → ℝ)) rfl (k * (S / K)) (cc / 12 * σ ^ 2) χ
  have mG : Measurable fun x => ∫ y, f y ∂Nk L0 (fun _ => 1) S K σ χ k x := (mf.stronglyMeasurable.integral_kernel).measurable
  have bG := Nk_bd (E := E) h (g := fun _ => (1 : ℝ)) measurable_const S0.le l0.le K σ χ hk mf hf
  rw [← pos_L0] at H' ⊢
  have s1 := scaled_end l0 pa (exp_pos (lam * S)) H' mG bG
  have R := rev_k (E := E) h (g := fun _ => (1 : ℝ)) measurable_const S K σ χ k
  have eK : ∀ x, ∫ y, f y ∂Nr L0 S K σ (1 + χ * (S / K) ^ 2) k x = ∫ y, f y ∂Nk L0 (fun _ => 1) S K σ χ k x := fun x => by rw [Nk_Nr]
  simp only [eK]
  have hf1 : ∀ x, |f x| ≤ 1 * wt lam x := fun x => by rw [one_mul]; exact hf x
  have jf := pos_int h mf hf1
  obtain ⟨j6, j7⟩ := covL_eq h l0 mf hf1
  have j8 := rcd_int h l0 pa T0 mf hf
  have cqn : Continuous (qn (L0 : E → ℝ) (k * (S / K)) (fun _ => 1) (cc / 12 * σ ^ 2) χ) :=
    ((src_cont h (DKD 1) _).add ((nsrc_cont h _ (continuous_const.pow 2)).const_mul _)).sub ((nsrc_cont h _ continuous_const).const_mul _)
  have j4 := mul_int h cqn h4' mf hf
  have pr := path_k (L := (L0 : E → ℝ)) (g := fun _ => 1) S0.le K σ χ hk
  generalize an L0 a (fun x => L0 x - ∫ y, L0 y ∂pos (L0 : E → ℝ)) (cc / 12 * σ ^ 2) χ = b at *
  have cP : Continuous fun x => ∫ y, b y ∂Pk L0 (k * (S / K)) x := feller h _ cb
  have bP : ∀ x, |∫ y, b y ∂Pk L0 (k * (S / K)) x| ≤ Ab * exp (lam * S) * wt lam x := fun x => by
    rw [mul_assoc]; exact Pk_bd h T0 TS l0.le cb.measurable Ab0 hAb x
  have j5 := mul_int h cP bP mf hf
  have mV : Measurable (wt lam : E → ℝ) := meas_wt lam
  have iVV : Integrable (fun p : E × (Dir E × (Fin k → E)) => wt lam p.1 * wt lam (Fk L0 (fun _ => 1) S K σ χ k p)) ((pos L0).prod ((unif E).prod (noise E k))) := by
    have i := ((h.expint (2 * lam)).const_mul (exp (lam * S))).comp_fst ((unif E).prod (noise E k))
    refine i.mono' ((mV.comp measurable_fst).mul (mV.comp R.mF)).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_pos (wt_pos _ _) (wt_pos _ _)).le]
    simp only [wt]
    rw [← exp_add, ← exp_add]
    refine exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (pr p) l0.le
    linarith
  obtain ⟨⟨j1, e1⟩, j2, j3, e2⟩ := R.pairing mV (one_le_wt l0.le) iVV cb.measurable hAb mf hf1
  have key := record_identity (I := ∫ x, ∫ y, f y ∂Nk L0 (fun _ => 1) S K σ χ k x ∂μ K σ χ) (t := (S / K) ^ 2) j1 e1 j3 e2 jf j4 j5
  have e7 : ∫ x, (∫ y, b y ∂Pk L0 (k * (S / K)) x + qn L0 (k * (S / K)) (fun _ => 1) (cc / 12 * σ ^ 2) χ x) * f x ∂pos L0 =
      ∫ x, rcd L0 a (k * (S / K)) x * f x ∂pos L0 + (cc / 12 * σ ^ 2 - χ) * covL L0 f := by
    rw [← j7, ← integral_const_mul, ← integral_add j8 (j6.const_mul _)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [eT]; ring
  rw [e7] at key
  generalize ∫ x, ∫ y, f y ∂Nk L0 (fun _ => 1) S K σ χ k x ∂μ K σ χ = I at key s1 ⊢
  generalize ∫ x, (dn ((unif E).prod (noise E k)) (Wk L0 (fun _ => 1) S K σ χ k) x - 1 -
    (S / K) ^ 2 * qn L0 (k * (S / K)) (fun _ => 1) (cc / 12 * σ ^ 2) χ x) * f x ∂pos L0 = I₂ at key s2
  generalize ∫ x, (adj ((unif E).prod (noise E k)) (Fk L0 (fun _ => 1) S K σ χ k) (Wk L0 (fun _ => 1) S K σ χ k) b x - ∫ y, b y ∂Pk L0 (k * (S / K)) x) * f x ∂pos L0 = I₃ at key s3
  generalize S / (K : ℝ) = t at *
  have e8 : I - ∫ x, f x ∂pos L0 - t ^ 2 * ∫ x, rcd L0 a (k * t) x * f x ∂pos L0 - (cc / 12 * σ ^ 2 - χ) * t ^ 2 * covL L0 f =
      I - ∫ x, f x ∂pos L0 - t ^ 2 * (∫ x, rcd L0 a (k * t) x * f x ∂pos L0 + (cc / 12 * σ ^ 2 - χ) * covL L0 f) := by ring
  rw [e8, key]
  have t2p := sq_nonneg t
  have s3' : |t ^ 2 * I₃| ≤ C₂ * (t ^ 4 + (σ ^ 2 + |χ|) * t ^ 3) := by
    rw [abs_mul, abs_of_nonneg t2p]
    refine (mul_le_mul_of_nonneg_left s3 t2p).trans ?_
    have : 0 ≤ C₂ * (|χ| * t ^ 3) := by have := tp.le; positivity
    linarith
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add s1 s2)) s3').trans (le_of_eq ?_))
  ring

/-- **`thm:gauss` at every step of the trajectory, with the rate.** Scores `s(x) + σ ζ`. -/
theorem gauss_record (hD : 3 ≤ Module.finrank ℝ E) {S lam Sg : ℝ} (hS : S ∈ Ioo 0 (π * √(((Module.finrank ℝ E : ℝ) - 1) / 3))) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Erg (Nr (L0 : E → ℝ) S K σ 1 K) (wt lam) C ρ M' (μ K σ)) ∧ Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂Nr (L0 : E → ℝ) S K σ 1 k x ∂μ K σ - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * ∫ x, rcd L0 a (k * (S / K)) x * f x ∂stdGaussian E -
          σ ^ 2 * cc * (S / K) ^ 2 / 12 * covL L0 f| ≤ C₁ * ((S / K) ^ 4 + σ ^ 2 * (S / K) ^ 3) := by
  obtain ⟨C, ρ, M', K₀, μ, a, h1, pa, C₁, C10, h2⟩ := record_rate (E := E) hD hS l0 Sg0 le_rfl (X := 0)
  refine ⟨C, ρ, M', K₀, fun K σ => μ K σ 0, a, fun K hK σ hσ => ?_, pa, C₁, C10, fun K hK σ hσ k hk f mf hf => ?_⟩
  · have := h1 K hK σ 0 hσ (by simp)
    rwa [zero_mul, add_zero] at this
  · have := h2 K hK σ 0 hσ (by simp) k hk f mf hf
    simp only [zero_mul, add_zero, abs_zero] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; ring

/-- **`prop:detemper`(ii) at every step of the trajectory, with the rate.** Every score is multiplied by `1 + η`, `η = σ² c h²/12`, and the term `η Cov(f, L)` is absent. -/
theorem detemper_record (hD : 3 ≤ Module.finrank ℝ E) {S lam Sg : ℝ} (hS : S ∈ Ioo 0 (π * √(((Module.finrank ℝ E : ℝ) - 1) / 3))) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Erg (Nr (L0 : E → ℝ) S K σ (1 + σ ^ 2 * cc * (S / K) ^ 2 / 12) K) (wt lam) C ρ M' (μ K σ)) ∧
      Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂Nr (L0 : E → ℝ) S K σ (1 + σ ^ 2 * cc * (S / K) ^ 2 / 12) k x ∂μ K σ - ∫ y, f y ∂stdGaussian E -
          (S / K) ^ 2 * ∫ x, rcd L0 a (k * (S / K)) x * f x ∂stdGaussian E| ≤ C₁ * ((S / K) ^ 4 + σ ^ 2 * (S / K) ^ 3) := by
  obtain ⟨c0, c1⟩ := c_bounds (E := E) (by omega)
  obtain ⟨C, ρ, M', K₀, μ, a, h1, pa, C₁, C10, h2⟩ := record_rate (E := E) hD hS l0 Sg0 (X := cc / 12 * Sg ^ 2) (by positivity)
  have e : ∀ (K : ℕ) (σ : ℝ), 1 + cc / 12 * σ ^ 2 * (S / K) ^ 2 = 1 + σ ^ 2 * cc * (S / K) ^ 2 / 12 := fun K σ => by ring
  refine ⟨C, ρ, M', K₀, fun K σ => μ K σ (cc / 12 * σ ^ 2), a, fun K hK σ hσ => ?_, pa, 2 * C₁, by positivity, fun K hK σ hσ k hk f mf hf => ?_⟩
  · have := h1 K hK σ _ hσ (theta_bd hσ)
    rwa [e] at this
  · have r := h2 K hK σ _ hσ (theta_bd hσ) k hk f mf hf
    rw [sub_self, zero_mul, zero_mul, sub_zero, abs_of_nonneg (show 0 ≤ cc / 12 * σ ^ 2 by positivity)] at r
    simp only [e] at r
    refine r.trans ?_
    have t0 : 0 ≤ S / K := div_nonneg hS.1.le (Nat.cast_nonneg K)
    have k0 : cc * (C₁ * (σ ^ 2 * (S / K) ^ 3)) ≤ 1 * (C₁ * (σ ^ 2 * (S / K) ^ 3)) := mul_le_mul_of_nonneg_right c1 (by positivity)
    have k1 : 0 ≤ C₁ * (S / K) ^ 4 := by positivity
    have k2 : 0 ≤ C₁ * (σ ^ 2 * (S / K) ^ 3) := by positivity
    linarith

/-- **Instance of `record_rate`.** `N(0, I_3)`, `S = 1 < π √(2/3)`, `λ = 1`, noise levels `|σ| ≤ 1` and factors `1 + χ h²` with `|χ| ≤ 1`. -/
theorem record_three : ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → ℝ → Measure (EuclideanSpace ℝ (Fin 3)), ∃ a : EuclideanSpace ℝ (Fin 3) → ℝ,
    (∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ 1 → |χ| ≤ 1 → Erg (Nr (L0 : EuclideanSpace ℝ (Fin 3) → ℝ) 1 K σ (1 + χ * (1 / K) ^ 2) K) (wt 1) C ρ M' (μ K σ χ)) ∧
      Pot (L0 : EuclideanSpace ℝ (Fin 3) → ℝ) 1 1 (src L0 (DKD 1) 1) a ∧
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ 1 → |χ| ≤ 1 → ∀ k ≤ K, ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ, Measurable f → (∀ x, |f x| ≤ wt 1 x) →
        |∫ x, ∫ y, f y ∂Nr (L0 : EuclideanSpace ℝ (Fin 3) → ℝ) 1 K σ (1 + χ * (1 / K) ^ 2) k x ∂μ K σ χ - ∫ y, f y ∂stdGaussian _ -
          (1 / K) ^ 2 * ∫ x, rcd L0 a (k * (1 / K)) x * f x ∂stdGaussian _ - ((cod (EuclideanSpace ℝ (Fin 3)) : ℝ)⁻¹ / 12 * σ ^ 2 - χ) * (1 / K) ^ 2 * covL L0 f| ≤
          C₁ * ((1 / K) ^ 4 + (σ ^ 2 + |χ|) * (1 / K) ^ 3) := by
  refine record_rate (E := EuclideanSpace ℝ (Fin 3)) (by simp) ⟨one_pos, ?_⟩ one_pos zero_le_one zero_le_one
  rw [finrank_euclideanSpace_fin]
  have h1 : (1 / 2 : ℝ) ≤ √((((3 : ℕ) : ℝ) - 1) / 3) := by
    refine Real.le_sqrt_of_sq_le ?_
    norm_num
  nlinarith [Real.pi_gt_three]

end RTS.CausticRecord
