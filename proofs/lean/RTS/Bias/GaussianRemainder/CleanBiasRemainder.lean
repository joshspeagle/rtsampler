import RTS.Bias.GaussianRemainder.BiasDensityRegularity

/-!
# The bias of the clean chain on the Gaussian with the remainder `O(h⁴)` (paper: `thm:gauss-clean`(ii))

`gauss_clean_rate`: for the DKD chain with `K` steps of size `h = S/K` on `N(0, I_D)`, `D ≥ 3`, and `0 < S < π √((D-1)/3)`,
`μ_h f = π f + h² ∫ a f dπ + O(h⁴)`, uniformly over the measurable `f` with `|f| ≤ e^{λ|x|}`. The stationary laws `μ_h` and the density `a`
are those of `BiasGauss.gauss_clean`. Two weighted `L¹` errors enter: the mean of `e^{-W}` over the direction (`dens_rate`), and the
difference of the adjoint of the kernel and of the kernel with exact trajectories, applied to `a` (`adj_rate`), where the regularity
of `a` below the Sturm length is used.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.CausticRate
open Sampler Existence FlowMap FlowSteps RadialChain GaussianStart ShadowThm ShadowMain ShadowWord ShadowGauss ShadowEnergy KdkGeneral
  BiasHarris BiasAbstract BiasKernel BiasMain BiasTame BiasSource BiasPot BiasLimit BiasErgodic BiasClean BiasRun BiasDrift BiasGauss CausticMean CausticSol

theorem exp2 (w : ℝ) : |exp (-w) - 1 + w| ≤ w ^ 2 * exp |w| := by
  have h := exp_taylor (-w) 2
  rw [abs_neg, sq_abs] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  simp [Finset.sum_range_succ]; ring

theorem exp1 (w : ℝ) : |exp (-w) - 1| ≤ |w| * exp |w| := by rw [abs_sub_comm]; exact exp_one w

/-- `ϱ⁴ ≤ 24 e^ϱ`. -/
theorem pow4 {ϱ : ℝ} (h : 0 ≤ ϱ) : ϱ ^ 4 ≤ 24 * exp ϱ := by
  have := Real.pow_div_factorial_le_exp ϱ h 4
  rw [div_le_iff₀ (by positivity)] at this
  norm_num [Nat.factorial] at this
  linarith

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem werr_eq (S : ℝ) (K : ℕ) (z : Phase E) : werr (L0 : E → ℝ) (DKD 1) S K z = WK (S / K) K z := by
  rw [werr, WK, fld_G, DKD_scale (S / K)]

theorem wend_eq (S : ℝ) (K : ℕ) (z : Phase E) :
    wend (L0 : E → ℝ) (DKD 1) S K z = (st (pull (cod E : ℝ)⁻¹) (DKD (S / K)))^[K] z := by
  rw [wend, fld_G, G_pull, ← DKD_scale]

omit [Nontrivial E] in
/-- The leading part of the energy error is the change of the modifier. -/
theorem W1_ph (h S : ℝ) (z : Phase E) :
    h ^ 2 * (ph (L0 : E → ℝ) (DKD 1) (fl L0 S z) - ph L0 (DKD 1) z) = -W1 E h S z := by
  have e : mR (red (fl (L0 : E → ℝ) S z)) = mm (flow (FlowVarW.G E) S z) := by rw [fl, fld_G]; rfl
  have e2 : mR (red z) = mm z := rfl
  rw [ph_L0, ph_L0, W1, e, e2]; ring

theorem meas_red : Measurable (red : Phase E → ℝ × ℝ) := by unfold red; fun_prop

theorem meas_W1 (h S : ℝ) : Measurable (W1 E h S) := by
  have mm : Measurable mR := by unfold mR; fun_prop
  have m1 : Measurable fun z : Phase E => mR (red (fl (L0 : E → ℝ) S z)) := by
    simp only [red_fl]; exact mm.comp ((measurable_flowR _ _).comp meas_red)
  have e : W1 E h S = fun z => -((cod E : ℝ)⁻¹ * h ^ 2 / 12) * (mR (red (fl (L0 : E → ℝ) S z)) - mR (red z)) := by
    funext z; rw [W1, fl, fld_G]; rfl
  rw [e]
  exact (m1.sub (mm.comp meas_red)).const_mul _

/-- A bound for a mean over the direction. -/
theorem mean_le {F : Dir E → ℝ} {k : ℝ} (h : ∀ u, |F u| ≤ k) : |∫ u, F u ∂unif E| ≤ k := by
  have := norm_integral_le_of_norm_le_const (μ := unif E) (f := F) (C := k) (.of_forall h)
  rwa [probReal_univ, mul_one] at this

theorem int_bdd {F : Dir E → ℝ} (mF : Measurable F) {k : ℝ} (h : ∀ u, |F u| ≤ k) : Integrable F (unif E) :=
  Integrable.of_bound mF.aestronglyMeasurable k (.of_forall h)

/-- **The mean of `e^{-W}` over the direction**: `E_u e^{-W} = 1 + h² q + O(h⁴)`. -/
theorem dens_rate (hD : 2 ≤ Module.finrank ℝ E) {S : ℝ} (S0 : 0 < S) : ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ K : ℕ, 0 < K → S ≤ K → ∀ x : E,
    |dn (unif E) (werr L0 (DKD 1) S K) x - 1 - (S / K) ^ 2 * src L0 (DKD 1) S x| ≤ C * exp (B * ‖x‖) * (S / K) ^ 4 := by
  obtain ⟨C, a, C1, a0, H⟩ := envelope (E := E) hD S0.le
  refine ⟨5 * C ^ 3, 3 * a, by positivity, by positivity, fun K hK hSK x => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨h, hh⟩ : ∃ h, h = S / K := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; positivity
  have h1 : h ≤ 1 := by rw [hh, div_le_one K0]; exact hSK
  have mW : Measurable (WK (E := E) h K) := by
    have := (meas_wend tame_L0 (DKD 1) S K (E := E)).2
    rwa [funext (werr_eq S K), ← hh] at this
  have mx : Measurable fun u : Dir E => (x, u) := measurable_prodMk_left
  obtain ⟨X, hX⟩ : ∃ X, X = exp (a * ‖x‖) := ⟨_, rfl⟩
  have X1 : 1 ≤ X := by rw [hX]; exact one_le_exp (by positivity)
  have H' : ∀ u : Dir E, |W1 E h S (x, u)| ≤ C * X * h ^ 2 ∧ |WK h K (x, u) - W1 E h S (x, u)| ≤ C * X * h ^ 4 ∧ exp |WK h K (x, u)| ≤ C * X := fun u => by
    have := H K hK hSK (x, u); rwa [← hh, ← hX] at this
  have pw : ∀ u : Dir E, |exp (-WK h K (x, u)) - 1 - -W1 E h S (x, u)| ≤ 5 * C ^ 3 * X ^ 3 * h ^ 4 := fun u => by
    obtain ⟨b1, b2, b3⟩ := H' u
    generalize WK h K (x, u) = w at b2 b3 ⊢
    generalize W1 E h S (x, u) = w1 at b1 b2 ⊢
    have CX : 1 ≤ C * X := one_le_mul_of_one_le_of_one_le C1 X1
    have h42 : h ^ 4 ≤ h ^ 2 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
    have bw : |w| ≤ 2 * (C * X) * h ^ 2 := by
      have := abs_add_le (w - w1) w1
      rw [sub_add_cancel] at this
      nlinarith
    have bw2 : w ^ 2 ≤ 4 * (C * X) ^ 2 * h ^ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg _) bw 2
      rw [sq_abs] at this
      exact this.trans (le_of_eq (by ring))
    have e : exp (-w) - 1 - -w1 = (exp (-w) - 1 + w) - (w - w1) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have k1 := (exp2 w).trans (mul_le_mul bw2 b3 (exp_pos _).le (by positivity))
    have k2 : C * X * h ^ 4 ≤ (C * X) ^ 3 * h ^ 4 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc C * X = C * X * 1 := (mul_one _).symm
        _ ≤ C * X * (C * X) ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ CX) (by positivity)
        _ = (C * X) ^ 3 := by ring
    calc _ ≤ 4 * (C * X) ^ 2 * h ^ 4 * (C * X) + (C * X) ^ 3 * h ^ 4 := add_le_add k1 (b2.trans k2)
      _ = _ := by ring
  have i1 : Integrable (fun u : Dir E => exp (-WK h K (x, u))) (unif E) := int_bdd ((mW.comp mx).neg.exp) (k := C * X) fun u => by
    rw [abs_of_pos (exp_pos _)]
    exact (exp_le_exp.mpr (neg_le_abs _)).trans (H' u).2.2
  have i2 : Integrable (fun u : Dir E => -W1 E h S (x, u)) (unif E) := int_bdd ((meas_W1 h S).comp mx).neg (k := C * X * h ^ 2) fun u => by
    rw [abs_neg]; exact (H' u).1
  have e1 : dn (unif E) (werr L0 (DKD 1) S K) x - 1 - (S / K) ^ 2 * src L0 (DKD 1) S x =
      ∫ u, (exp (-WK h K (x, u)) - 1 - -W1 E h S (x, u)) ∂unif E := by
    have i3 : Integrable (fun u : Dir E => exp (-WK h K (x, u)) - 1) (unif E) := i1.sub (integrable_const _)
    rw [integral_sub i3 i2, integral_sub i1 (integrable_const _), integral_const, probReal_univ, one_smul, dn, src,
      ← integral_const_mul]
    simp only [werr_eq, W1_ph, hh]
  rw [e1]
  refine (mean_le pw).trans (le_of_eq ?_)
  rw [hX, hh, ← exp_nat_mul, show ((3 : ℕ) : ℝ) * (a * ‖x‖) = 3 * a * ‖x‖ by push_cast; ring]

/-- **The adjoint of the kernel applied to a function that is Lipschitz in `|x|²`** differs from the kernel with exact trajectories by `O(h²)`. -/
theorem adj_rate (hD : 2 ≤ Module.finrank ℝ E) {S : ℝ} (S0 : 0 < S) {a : E → ℝ} (ca : Continuous a) {A lam : ℝ} (l0 : 0 ≤ lam)
    (ba : ∀ x, |a x| ≤ A * wt lam x) {C₀ B₀ : ℝ} (C0 : 0 ≤ C₀) (B0 : 0 ≤ B₀)
    (La : ∀ b, ∀ x y : E, ‖x‖ ≤ b → ‖y‖ ≤ b → |a x - a y| ≤ C₀ * exp (B₀ * b) * |‖x‖ ^ 2 - ‖y‖ ^ 2|) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ K : ℕ, 0 < K → S ≤ K → ∀ x : E,
      |adj (unif E) (cF L0 (DKD 1) S K) (werr L0 (DKD 1) S K) a x - ∫ y, a y ∂Pk L0 S x| ≤ C * exp (B * ‖x‖) * (S / K) ^ 2 := by
  obtain ⟨C, r, C1, r0, H⟩ := envelope (E := E) hD S0.le
  obtain ⟨c0, c1⟩ := c_bounds hD
  have A0 : 0 ≤ A := by
    have := (abs_nonneg _).trans (ba 0); rw [wt, norm_zero, mul_zero, exp_zero, mul_one] at this; exact this
  obtain ⟨D, hDd⟩ : ∃ D, D = S * darc (DKD 1) := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hDd]; exact mul_nonneg S0.le (darc_nonneg _)
  set C₁ := A * exp (lam * D) * (2 * C ^ 2)
  set C₂ := C₀ * exp (B₀ * (D + S)) * (S * (15 * (24 * exp (S + 1))) * exp ((2 + 2 * (S + 1)) * S))
  refine ⟨C₁ + C₂, (lam + 2 * r) + (B₀ + 1 + 2 * S), by positivity, by positivity, fun K hK hSK x => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨h, hh⟩ : ∃ h, h = S / K := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; positivity
  have h1 : h ≤ 1 := by rw [hh, div_le_one K0]; exact hSK
  have Kh : K * h = S := by rw [hh]; field_simp
  have n0 := norm_nonneg x
  have mx : Measurable fun u : Dir E => (x, u) := measurable_prodMk_left
  have mc : Measurable (cF (L0 : E → ℝ) (DKD 1) S K) := meas_cF tame_L0 (DKD 1) S K
  have mW : Measurable (werr (L0 : E → ℝ) (DKD 1) S K) := (meas_wend tame_L0 (DKD 1) S K).2
  have nK : ∀ u : Dir E, ‖cF (L0 : E → ℝ) (DKD 1) S K (x, u)‖ ≤ ‖x‖ + D := fun u => by rw [hDd]; exact path_clean tame_L0 (DKD 1) S0.le K (x, u)
  have nS : ∀ u : Dir E, ‖(fl (L0 : E → ℝ) S (x, u)).1‖ ≤ ‖x‖ + S := fun u => fl_norm tame_L0 S0.le (x, u)
  have a1 : ∀ u : Dir E, |a (cF L0 (DKD 1) S K (x, u))| ≤ A * exp (lam * D) * exp (lam * ‖x‖) := fun u => by
    refine (ba _).trans ?_
    rw [wt, mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) A0
    have := mul_le_mul_of_nonneg_left (nK u) l0
    linarith
  have w1 : ∀ u : Dir E, |exp (-werr L0 (DKD 1) S K (x, u)) - 1| ≤ 2 * C ^ 2 * exp (2 * r * ‖x‖) * h ^ 2 := fun u => by
    obtain ⟨b1, b2, b3⟩ := H K hK hSK (x, u)
    rw [← hh] at b1 b2 b3
    rw [werr_eq, ← hh]
    simp only at b1 b2 b3
    have h42 : h ^ 4 ≤ h ^ 2 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
    have eX := exp_pos (r * ‖x‖)
    have bw : |WK h K (x, u)| ≤ 2 * (C * exp (r * ‖x‖)) * h ^ 2 := by
      have := abs_add_le (WK h K (x, u) - W1 E h S (x, u)) (W1 E h S (x, u))
      rw [sub_add_cancel] at this
      have := mul_le_mul_of_nonneg_left h42 (show 0 ≤ C * exp (r * ‖x‖) by positivity)
      linarith
    refine (exp1 _).trans ((mul_le_mul bw b3 (exp_pos _).le (by positivity)).trans (le_of_eq ?_))
    rw [show 2 * r * ‖x‖ = r * ‖x‖ + r * ‖x‖ by ring, exp_add]; ring
  have g1 : ∀ u : Dir E, |a (cF L0 (DKD 1) S K (x, u)) - a (fl L0 S (x, u)).1| ≤ C₂ * exp ((B₀ + 1 + 2 * S) * ‖x‖) * h ^ 2 := fun u => by
    have k := La (‖x‖ + (D + S)) _ _ ((nK u).trans (by linarith)) ((nS u).trans (by linarith))
    have ge := ShadowRate.global_err c0 c1 h0.le h1 (ϱ := ‖x‖ + (S + 1)) (by linarith) (x, u) K (by simp only; nlinarith)
    rw [Kh] at ge
    have e1 : cF (L0 : E → ℝ) (DKD 1) S K (x, u) = ((st (pull (cod E : ℝ)⁻¹) (DKD h))^[K] (x, u)).1 := by
      rw [cF, wend_eq, ← hh]
    have e2 : (fl (L0 : E → ℝ) S (x, u)) = flow (pull (cod E : ℝ)⁻¹) S (x, u) := by rw [fl, fld_G, G_pull]
    have d1 : |‖cF (L0 : E → ℝ) (DKD 1) S K (x, u)‖ ^ 2 - ‖(fl (L0 : E → ℝ) S (x, u)).1‖ ^ 2| ≤
        K * (15 * (‖x‖ + (S + 1)) ^ 4 * h ^ 3) * exp ((2 + 2 * (‖x‖ + (S + 1))) * S) := by
      rw [e1, e2, ← Real.dist_eq]
      refine le_trans ?_ ge
      rw [Prod.dist_eq]; exact le_max_left _ _
    have d2 : K * (15 * (‖x‖ + (S + 1)) ^ 4 * h ^ 3) * exp ((2 + 2 * (‖x‖ + (S + 1))) * S) ≤
        S * (15 * (24 * exp (S + 1))) * exp ((2 + 2 * (S + 1)) * S) * exp ((1 + 2 * S) * ‖x‖) * h ^ 2 := by
      have p := pow4 (show 0 ≤ ‖x‖ + (S + 1) by positivity)
      calc _ = S * h ^ 2 * (15 * (‖x‖ + (S + 1)) ^ 4) * exp ((2 + 2 * (‖x‖ + (S + 1))) * S) := by rw [← Kh]; ring
        _ ≤ S * h ^ 2 * (15 * (24 * exp (‖x‖ + (S + 1)))) * exp ((2 + 2 * (‖x‖ + (S + 1))) * S) := by gcongr
        _ = _ := by
          rw [show (2 + 2 * (‖x‖ + (S + 1))) * S = (2 + 2 * (S + 1)) * S + 2 * S * ‖x‖ by ring,
            show (1 + 2 * S) * ‖x‖ = ‖x‖ + 2 * S * ‖x‖ by ring]
          simp only [exp_add]; ring
    refine k.trans ((mul_le_mul_of_nonneg_left (d1.trans d2) (by positivity)).trans (le_of_eq ?_))
    rw [show B₀ * (‖x‖ + (D + S)) = B₀ * (D + S) + B₀ * ‖x‖ by ring, show (B₀ + 1 + 2 * S) * ‖x‖ = B₀ * ‖x‖ + (1 + 2 * S) * ‖x‖ by ring]
    simp only [C₂, exp_add]; ring
  have pw : ∀ u : Dir E, |a (cF L0 (DKD 1) S K (x, u)) * exp (-werr L0 (DKD 1) S K (x, u)) - a (fl L0 S (x, u)).1| ≤
      (C₁ + C₂) * exp (((lam + 2 * r) + (B₀ + 1 + 2 * S)) * ‖x‖) * h ^ 2 := fun u => by
    have e : a (cF L0 (DKD 1) S K (x, u)) * exp (-werr L0 (DKD 1) S K (x, u)) - a (fl L0 S (x, u)).1 =
      a (cF L0 (DKD 1) S K (x, u)) * (exp (-werr L0 (DKD 1) S K (x, u)) - 1) + (a (cF L0 (DKD 1) S K (x, u)) - a (fl L0 S (x, u)).1) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have t1 := mul_le_mul (a1 u) (w1 u) (abs_nonneg _) (by positivity)
    have f1 : exp ((lam + 2 * r) * ‖x‖) ≤ exp (((lam + 2 * r) + (B₀ + 1 + 2 * S)) * ‖x‖) := exp_le_exp.mpr (by
      have : 0 ≤ (B₀ + 1 + 2 * S) * ‖x‖ := by positivity
      linarith)
    have f2 : exp ((B₀ + 1 + 2 * S) * ‖x‖) ≤ exp (((lam + 2 * r) + (B₀ + 1 + 2 * S)) * ‖x‖) := exp_le_exp.mpr (by
      have : 0 ≤ (lam + 2 * r) * ‖x‖ := by positivity
      linarith)
    calc _ ≤ C₁ * exp ((lam + 2 * r) * ‖x‖) * h ^ 2 + C₂ * exp ((B₀ + 1 + 2 * S) * ‖x‖) * h ^ 2 := by
          refine add_le_add (t1.trans (le_of_eq ?_)) (g1 u)
          rw [show (lam + 2 * r) * ‖x‖ = lam * ‖x‖ + 2 * r * ‖x‖ by ring, exp_add]; simp only [C₁]; ring
      _ ≤ C₁ * exp (((lam + 2 * r) + (B₀ + 1 + 2 * S)) * ‖x‖) * h ^ 2 + C₂ * exp (((lam + 2 * r) + (B₀ + 1 + 2 * S)) * ‖x‖) * h ^ 2 := by gcongr
      _ = _ := by ring
  have mS : Measurable fun u : Dir E => a (fl L0 S (x, u)).1 := ca.measurable.comp ((meas_fend tame_L0 S).comp mx)
  have m1 : Measurable fun u : Dir E => a (cF L0 (DKD 1) S K (x, u)) * exp (-werr L0 (DKD 1) S K (x, u)) :=
    (ca.measurable.comp (mc.comp mx)).mul ((mW.comp mx).neg.exp)
  have i2 : Integrable (fun u : Dir E => a (fl L0 S (x, u)).1) (unif E) := int_bdd mS (k := A * exp (lam * (‖x‖ + S))) fun u => by
    refine (ba _).trans ?_
    rw [wt]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (nS u) l0)) A0
  have i1 : Integrable (fun u : Dir E => a (cF L0 (DKD 1) S K (x, u)) * exp (-werr L0 (DKD 1) S K (x, u))) (unif E) := by
    have := (int_bdd (m1.sub mS) pw).add i2
    refine this.congr (.of_forall fun u => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [int_Pk tame_L0 S ca.measurable, adj, ← integral_sub i1 i2, ← hh]
  exact mean_le pw

/-- The weighted error of a bound with exponential growth. -/
theorem weighted_le {pr : Measure E} (hT : ∀ C : ℝ, Integrable (fun x => exp (C * ‖x‖)) pr) {g : E → ℝ} (mg : Measurable g) {C B lam k : ℝ}
    (hg : ∀ x, |g x| ≤ C * exp (B * ‖x‖) * k) : Integrable (fun x => |g x| * wt lam x) pr ∧
      ∫ x, |g x| * wt lam x ∂pr ≤ C * (∫ x, exp ((B + lam) * ‖x‖) ∂pr) * k := by
  have b : ∀ x, |g x| * wt lam x ≤ C * k * exp ((B + lam) * ‖x‖) := fun x => by
    refine (mul_le_mul_of_nonneg_right (hg x) (wt_pos _ _).le).trans (le_of_eq ?_)
    rw [wt, add_mul, exp_add]; ring
  have i : Integrable (fun x => |g x| * wt lam x) pr := ((hT (B + lam)).const_mul (C * k)).mono' (mg.abs.mul (meas_wt lam)).aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (wt_pos _ _).le)]; exact b x)
  refine ⟨i, (integral_mono i ((hT (B + lam)).const_mul (C * k)) b).trans (le_of_eq ?_)⟩
  rw [integral_const_mul]; ring

theorem DKD_pal : (DKD 1).reverse = DKD 1 := rfl

/-- The Sturm length in the two forms. -/
theorem sturm_len (hD : 2 ≤ Module.finrank ℝ E) : π / √(3 * (cod E : ℝ)⁻¹) = π * √(((Module.finrank ℝ E : ℝ) - 1) / 3) := by
  have e : (cod E : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by unfold cod; rw [Nat.cast_sub (by omega)]; simp
  have h0 : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
    linarith
  rw [e, ← SturmFlow.S1_eq h0, one_div]

/-- **`thm:gauss-clean` with the remainder of part (ii)**, DKD splitting, `D ≥ 3`. The first part repeats `gauss_clean`: for all large `K` the chain
with `K` steps of size `h = S/K` has exactly one stationary law `μ K`, the convergence to it is geometric with constants that do not depend on
`K`, and `a` is the solution of `a - P a = q` with mean zero. The last clause is the bound `C₁ h⁴` for the remainder. -/
theorem gauss_clean_rate (hD : 3 ≤ Module.finrank ℝ E) {S lam : ℝ} (hS : S ∈ Ioo 0 (π * √(((Module.finrank ℝ E : ℝ) - 1) / 3))) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, Erg (Tk L0 (DKD 1) S K) (wt lam) C ρ M' (μ K) ∧ ∀ g : E ≃ₗᵢ[ℝ] E, (μ K).map g = μ K) ∧
      Erg (Pk L0 S) (wt lam) C ρ M' (stdGaussian E) ∧ Continuous a ∧ (∃ A, ∀ x, |a x| ≤ A * wt lam x) ∧
      (∀ x, a x - ∫ y, a y ∂Pk L0 S x = src L0 (DKD 1) S x) ∧ ∫ x, a x ∂stdGaussian E = 0 ∧
      (∀ x, HasSum (fun n => ∫ y, src L0 (DKD 1) S y ∂(Pk L0 S ^ n) x) (a x)) ∧
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ K ≥ K₀, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * ∫ x, a x * f x ∂stdGaussian E| ≤ C₁ * (S / K) ^ 4 := by
  have hD2 : 2 ≤ Module.finrank ℝ E := by omega
  have S0 := hS.1
  rw [← sturm_len hD2] at hS
  obtain ⟨C, ρ, M', K₀, μ, a, Er, EP, ca, ⟨A, ba⟩, ea, a0, hs, -⟩ := gauss_clean (E := E) hD (Or.inl rfl) S0 l0
  have sch := scheme_DKD (E := E) tame_L0 hD2
  obtain ⟨q, K₁, C', ρ', M₁, K₂, H⟩ := erg_radial (E := E) rot_L0 tame_L0 hD sch.pos sch.pal sch.ds sch.ks S0 le_rfl le_rfl l0 (sb := 0) (Ls := 0)
  have Dr : ∀ K ≥ K₂, Drift (Tk (L0 : E → ℝ) (DKD 1) S K) (wt lam) q K₁ := fun K hK => by
    have := (H K hK (fun _ => 0) lev_zero (fun _ _ => rfl) 1 (by norm_num) (by norm_num)).1
    rwa [ker_clean tame_L0 (DKD 1) S K] at this
  obtain ⟨C₀, B₀, C00, B00, La, -⟩ := reg hD hS l0 ca ba ea a0
  obtain ⟨Cd, Bd, Cd0, Bd0, hd⟩ := dens_rate (E := E) hD2 S0
  obtain ⟨Ca, Ba, Ca0, Ba0, haa⟩ := adj_rate hD2 S0 ca l0.le ba C00 B00 La
  have hT : ∀ C : ℝ, Integrable (fun x : E => exp (C * ‖x‖)) (stdGaussian E) := fun C => by rw [← pos_L0]; exact tame_L0.expint C
  have r1 : 0 < 1 - ρ := by linarith [EP.r1]
  have Id : 0 ≤ ∫ x : E, exp ((Bd + lam) * ‖x‖) ∂stdGaussian E := integral_nonneg fun _ => (exp_pos _).le
  have Ia : 0 ≤ ∫ x : E, exp ((Ba + lam) * ‖x‖) ∂stdGaussian E := integral_nonneg fun _ => (exp_pos _).le
  have C0 := EP.C0
  refine ⟨C, ρ, M', max K₀ (max K₂ (⌈S⌉₊ + 1)), μ, a, fun K hK => Er K ((le_max_left _ _).trans hK), EP, ca, ⟨A, ba⟩, ea, a0, hs,
    C / (1 - ρ) * (Cd * (∫ x : E, exp ((Bd + lam) * ‖x‖) ∂stdGaussian E) + Ca * ∫ x : E, exp ((Ba + lam) * ‖x‖) ∂stdGaussian E), by positivity,
    fun K hK f mf hf => ?_⟩
  have hK2 : K₂ ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans hK)
  have hK3 : ⌈S⌉₊ + 1 ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans hK)
  have hKp : 0 < K := by omega
  have hSK : S ≤ K := (Nat.le_ceil S).trans (by exact_mod_cast (by omega : ⌈S⌉₊ ≤ K))
  have R := rev_clean (E := E) tame_L0 DKD_pal S K
  rw [pos_L0] at R
  have mV : Measurable (wt lam : E → ℝ) := meas_wt lam
  have V1 : ∀ x : E, 1 ≤ wt lam x := one_le_wt l0.le
  have mw : Measurable (dn (unif E) (werr (L0 : E → ℝ) (DKD 1) S K)) := ((R.mW.neg.exp).stronglyMeasurable.integral_prod_right').measurable
  have ma' : Measurable (adj (unif E) (cF L0 (DKD 1) S K) (werr L0 (DKD 1) S K) a) :=
    (((ca.measurable.comp R.mF).mul R.mW.neg.exp).stronglyMeasurable.integral_prod_right').measurable
  haveI := markov_Pk (E := E) tame_L0 S
  haveI := markov_Tk (E := E) tame_L0 (DKD 1) S K
  have mb : Measurable fun x => ∫ y, a y ∂Pk L0 S x := (ca.measurable.stronglyMeasurable.integral_kernel).measurable
  have iVV : Integrable (fun p : E × Dir E => wt lam p.1 * wt lam (cF L0 (DKD 1) S K p)) ((stdGaussian E).prod (unif E)) := by
    have i := ((hT (2 * lam)).const_mul (exp (lam * (S * darc (DKD 1))))).comp_fst (unif E)
    refine i.mono' ((mV.comp measurable_fst).mul (mV.comp R.mF)).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_pos (wt_pos _ _) (wt_pos _ _)).le]
    simp only [wt]
    rw [← exp_add, ← exp_add]
    refine exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (path_clean tame_L0 (DKD 1) S0.le K p) l0.le
    linarith
  have mq : Measurable (src (L0 : E → ℝ) (DKD 1) S) := (src_cont tame_L0 (DKD 1) S).measurable
  obtain ⟨j1, k1⟩ := weighted_le (lam := lam) hT ((mw.sub_const 1).sub (mq.const_mul ((S / K) ^ 2))) (hd K hKp hSK)
  obtain ⟨j2, k2⟩ := weighted_le (lam := lam) hT (ma'.sub mb) (haa K hKp hSK)
  have ia : Integrable (fun x => |a x| * wt lam x) (stdGaussian E) :=
    (weighted_le (lam := lam) hT ca.measurable (C := A) (B := lam) (k := 1) fun x => by rw [mul_one]; exact ba x).1
  have main := (Er K ((le_max_left _ _).trans hK)).1.bias (Dr K hK2) (hT lam) (κ := (S / K) ^ 2) (sq_nonneg _)
    (w := dn (unif E) (werr L0 (DKD 1) S K)) (a := a) (a' := adj (unif E) (cF L0 (DKD 1) S K) (werr L0 (DKD 1) S K) a)
    (b := fun x => ∫ y, a y ∂Pk L0 S x) (q := src L0 (DKD 1) S)
    (fun G mG ⟨B, hG⟩ => (R.pairing mV V1 iVV ca.measurable ba mG hG).1) (fun G mG ⟨B, hG⟩ => (R.pairing mV V1 iVV ca.measurable ba mG hG).2)
    ea a0 ca.measurable mw ma' mb j1 ia j2 mf hf
  refine main.trans ?_
  have hκ : (0 : ℝ) ≤ (S / K) ^ 2 := sq_nonneg _
  calc _ ≤ C / (1 - ρ) * (Cd * (∫ x : E, exp ((Bd + lam) * ‖x‖) ∂stdGaussian E) * (S / K) ^ 4 +
        (S / K) ^ 2 * (Ca * (∫ x : E, exp ((Ba + lam) * ‖x‖) ∂stdGaussian E) * (S / K) ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add k1 (mul_le_mul_of_nonneg_left k2 hκ)) (by positivity)
    _ = _ := by ring

end RTS.CausticRate
