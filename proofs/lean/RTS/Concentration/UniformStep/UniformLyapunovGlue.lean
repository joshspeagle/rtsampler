import RTS.Concentration.UniformStep.UniformCoreDecrease
import RTS.Concentration.UniformStep.FarDriftOneStep
import RTS.Concentration.UniformStep.UniformLocalPowers

/-!
# A Lyapunov function outside a neighbourhood of the fixed point, and stationarity (`lem:unif-glue`, used for `thm:uniform`)
-/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.DstarGlue

open Sampler NoisyStep DstarNear StepMoments DstarState DstarFlow DstarQuad DstarFarDrift

/-! ### Stationarity -/

/-- If `W ≥ 0` satisfies `E W₁ + a ≤ W + c` at every state, then `∫ a ≤ c` under every stationary probability law. `W` need not be
integrable. -/
theorem stat_le {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {μ : Measure S} {P : Measure Ω} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure P] {st : S → Ω → S} (mst : Measurable fun p : S × Ω => st p.1 p.2)
    (hμ : (μ.prod P).map (fun p => st p.1 p.2) = μ) {W a : S → ℝ} (mW : Measurable W) (W0 : ∀ s, 0 ≤ W s) (ma : Measurable a)
    (a0 : ∀ s, 0 ≤ a s) {c : ℝ} (c0 : 0 ≤ c) (iW : ∀ s, Integrable (fun ω => W (st s ω)) P)
    (H : ∀ s, ∫ ω, W (st s ω) ∂P + a s ≤ W s + c) : ∫⁻ s, ENNReal.ofReal (a s) ∂μ ≤ ENNReal.ofReal c := by
  have key : ∀ N : ℕ, ∫⁻ s, {s | W s ≤ N}.indicator (fun s => ENNReal.ofReal (a s)) s ∂μ ≤ ENNReal.ofReal c := fun N => by
    have N0 : (0 : ℝ) ≤ N := N.cast_nonneg
    obtain ⟨w, hw⟩ : ∃ w : S → ℝ, w = fun s => min (W s) N := ⟨_, rfl⟩
    have mw : Measurable w := by rw [hw]; exact mW.min measurable_const
    have w0 : ∀ s, 0 ≤ w s := fun s => by rw [hw]; exact le_min (W0 s) N0
    have wN : ∀ s, w s ≤ N := fun s => by rw [hw]; exact min_le_right _ _
    have wW : ∀ s, w s ≤ W s := fun s => by rw [hw]; exact min_le_left _ _
    have bw : ∀ s, |w s| ≤ N := fun s => by rw [abs_of_nonneg (w0 s)]; exact wN s
    have iw : Integrable w μ := integrable_bdd mw ⟨N, bw⟩
    have mc : Measurable fun p : S × Ω => w (st p.1 p.2) := mw.comp mst
    have ic : Integrable (fun p : S × Ω => w (st p.1 p.2)) (μ.prod P) := integrable_bdd mc ⟨N, fun p => bw _⟩
    have e1 : ∫ s, w s ∂μ = ∫ s, ∫ ω, w (st s ω) ∂P ∂μ := by
      conv_lhs => rw [← hμ]
      rw [integral_map mst.aemeasurable mw.aestronglyMeasurable, integral_prod _ ic]
    have ig : Integrable (fun s => ∫ ω, w (st s ω) ∂P) μ := ic.integral_prod_left
    have mA : MeasurableSet {s | W s ≤ N} := measurableSet_le mW measurable_const
    have pt : ∀ s, {s | W s ≤ N}.indicator a s ≤ w s - ∫ ω, w (st s ω) ∂P + c := fun s => by
      have is : Integrable (fun ω => w (st s ω)) P := integrable_bdd (mc.comp measurable_prodMk_left) ⟨N, fun _ => bw _⟩
      by_cases hs : W s ≤ N
      · rw [indicator_of_mem (by exact hs)]
        have h1 : ∫ ω, w (st s ω) ∂P ≤ ∫ ω, W (st s ω) ∂P := integral_mono is (iW s) fun ω => wW _
        have h2 : w s = W s := by rw [hw]; exact min_eq_left hs
        linarith [H s]
      · rw [indicator_of_notMem (by exact hs)]
        have h1 : ∫ ω, w (st s ω) ∂P ≤ N := by
          refine (integral_mono is (integrable_const (N : ℝ)) fun ω => wN _).trans (by simp)
        have h2 : w s = N := by rw [hw]; exact min_eq_right (not_le.mp hs).le
        linarith
    have i0 : Integrable (fun s => w s - ∫ ω, w (st s ω) ∂P) μ := iw.sub ig
    have ir : Integrable (fun s => w s - ∫ ω, w (st s ω) ∂P + c) μ := i0.add (integrable_const c)
    have n0 : ∀ s, 0 ≤ {s | W s ≤ N}.indicator a s := fun s => indicator_nonneg (fun s _ => a0 s) s
    have il : Integrable ({s | W s ≤ N}.indicator a) μ := by
      refine ir.mono' (ma.indicator mA).aestronglyMeasurable (.of_forall fun s => ?_)
      rw [Real.norm_of_nonneg (n0 s)]; exact pt s
    have h3 : ∫ s, {s | W s ≤ N}.indicator a s ∂μ ≤ c := by
      refine (integral_mono il ir pt).trans (le_of_eq ?_)
      rw [integral_add i0 (integrable_const c), integral_sub iw ig, ← e1]; simp
    calc ∫⁻ s, {s | W s ≤ N}.indicator (fun s => ENNReal.ofReal (a s)) s ∂μ =
          ∫⁻ s, ENNReal.ofReal ({s | W s ≤ N}.indicator a s) ∂μ := by
            refine lintegral_congr fun s => ?_
            by_cases hs : s ∈ {s | W s ≤ N} <;> simp [hs]
      _ = ENNReal.ofReal (∫ s, {s | W s ≤ N}.indicator a s ∂μ) := (ofReal_integral_eq_lintegral_ofReal il (.of_forall n0)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal h3
  have mono : Monotone fun (N : ℕ) s => {s | W s ≤ N}.indicator (fun s => ENNReal.ofReal (a s)) s := fun N M hNM s => by
    refine indicator_le_indicator_of_subset (fun s hs => ?_) (fun _ => zero_le) s
    exact le_trans (show W s ≤ N from hs) (by exact_mod_cast hNM)
  have sup : ∀ s, ⨆ N : ℕ, {s | W s ≤ N}.indicator (fun s => ENNReal.ofReal (a s)) s = ENNReal.ofReal (a s) := fun s => by
    refine le_antisymm (iSup_le fun N => indicator_le_self' (fun _ _ => zero_le) s) ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (W s)
    refine le_trans (le_of_eq ?_) (le_iSup _ N)
    rw [indicator_of_mem (by exact hN)]
  calc ∫⁻ s, ENNReal.ofReal (a s) ∂μ = ∫⁻ s, ⨆ N : ℕ, {s | W s ≤ N}.indicator (fun s => ENNReal.ofReal (a s)) s ∂μ := by
        simp only [sup]
    _ = ⨆ N : ℕ, ∫⁻ s, {s | W s ≤ N}.indicator (fun s => ENNReal.ofReal (a s)) s ∂μ :=
        lintegral_iSup (fun N => ma.ennreal_ofReal.indicator (measurableSet_le mW measurable_const)) mono
    _ ≤ _ := iSup_le key

/-! ### The function `U` -/

theorem Vc_bdd {e M₂ : ℝ} (he : 0 ≤ e) {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) : |Vc e M₂ z| ≤ 1 + e := by
  obtain ⟨R, Q⟩ := z
  simp only at hz
  have R0 : 0 ≤ R := (sq_nonneg Q).trans hz
  have h1 : |Vb e (R, Q)| ≤ 1 + e := by
    have x1 : 1 + R ≤ exp R := by linarith [add_one_le_exp R]
    have x2 : (1 + R) * exp (-R) ≤ 1 := by
      rw [exp_neg, ← div_eq_mul_inv]; exact (div_le_one (exp_pos R)).mpr x1
    have x0 := exp_pos (-R)
    have a1 : |(R - Q ^ 2) * exp (-R)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (by linarith), abs_of_pos x0]
      refine le_trans ?_ x2
      gcongr; linarith [sq_nonneg Q]
    have a2 : |Q * (R - 1) * exp (-(2 * R))| ≤ 1 := by
      have q1 : |Q| ≤ 1 + R := abs_le_of_sq_le_sq (by nlinarith) (by linarith)
      have q2 : |R - 1| ≤ 1 + R := abs_le.mpr ⟨by linarith, by linarith⟩
      have e2 : exp (-(2 * R)) = exp (-R) * exp (-R) := by rw [← exp_add]; congr 1; ring
      rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), e2]
      calc |Q| * |R - 1| * (exp (-R) * exp (-R)) ≤ (1 + R) * (1 + R) * (exp (-R) * exp (-R)) := by gcongr
        _ = ((1 + R) * exp (-R)) * ((1 + R) * exp (-R)) := by ring
        _ ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
    simp only [Vb]
    refine (abs_add_le _ _).trans (add_le_add (by rwa [abs_neg]) ?_)
    rw [abs_mul, abs_of_nonneg he]; exact mul_le_of_le_one_right he a2
  rw [Vc, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans h1

section U
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def UU (e M₂ C₂ l₀ α K h : ℝ) (s : E × Dir E) : ℝ := 1 + α * (Vc e M₂ (obs s) + K * (ff C₂ l₀ h s - 1))

theorem ff_ge (C₂ l₀ h : ℝ) (s : E × Dir E) : 1 ≤ ff C₂ l₀ h s := one_le_cosh _

theorem UU_ge {e M₂ C₂ l₀ α K h : ℝ} (he : 0 ≤ e) (hα : 0 ≤ α) (hK : 0 ≤ K) (h4 : α * (1 + e) ≤ 1 / 4) (s : E × Dir E) :
    3 / 4 ≤ UU e M₂ C₂ l₀ α K h s := by
  have h1 := mul_le_mul_of_nonneg_left (Vc_bdd (M₂ := M₂) he (obs_le s)) hα
  have h2 : 0 ≤ α * (K * (ff C₂ l₀ h s - 1)) := by have := ff_ge C₂ l₀ h s; have : 0 ≤ ff C₂ l₀ h s - 1 := by linarith
                                                   positivity
  have h3 := mul_le_mul_of_nonneg_left (neg_abs_le (Vc e M₂ (obs s))) hα
  unfold UU; linarith

theorem UU_le {e M₂ C₂ l₀ α K h : ℝ} (he : 0 ≤ e) (hα : 0 ≤ α) (h4 : α * (1 + e) ≤ 1 / 4) {s : E × Dir E}
    (hs : ff C₂ l₀ h s = 1) : UU e M₂ C₂ l₀ α K h s ≤ 5 / 4 := by
  have h1 := mul_le_mul_of_nonneg_left (Vc_bdd (M₂ := M₂) he (obs_le s)) hα
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self (Vc e M₂ (obs s))) hα
  unfold UU; rw [hs]; linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_Vobs (e M₂ : ℝ) : Measurable fun s : E × Dir E => Vc e M₂ (obs s) :=
  (contDiff_Vc e M₂).continuous.measurable.comp measurable_obs

theorem measurable_UU (e M₂ C₂ l₀ α K h : ℝ) : Measurable (UU e M₂ C₂ l₀ α K h : E × Dir E → ℝ) := by
  have h1 := measurable_Vobs (E := E) e M₂
  have h2 := measurable_ff (E := E) C₂ l₀ h
  unfold UU; fun_prop

end U

theorem half_cosh_le {y : ℝ} (hy : 1 ≤ y) : cosh y / 2 ≤ sinh y := by
  have h1 : 3 * exp (-y) ≤ exp y := by
    have a1 : (3 : ℝ) ≤ exp (2 * y) := by linarith [add_one_le_exp (2 * y)]
    have a2 : exp y = exp (2 * y) * exp (-y) := by rw [← exp_add]; congr 1; ring
    rw [a2]; exact mul_le_mul_of_nonneg_right a1 (exp_pos _).le
  rw [cosh_eq, sinh_eq]; linarith

theorem cosh_le_two {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ 1) : cosh y ≤ 2 := by
  have h1 : cosh y ≤ cosh 1 := cosh_le_cosh.mpr (by rw [abs_of_nonneg h0, abs_of_nonneg zero_le_one]; exact hy)
  have h2 := exp_one_lt_d9
  have h3 : exp (-1) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  rw [cosh_eq 1] at h1; linarith

theorem Db_ge {γn e M c₇ q R Q : ℝ} (hγ : 0 < γn) (e0 : 0 < e) (hc : c₇ = min γn (e / 2) * exp (-(2 * M))) (R0 : 0 ≤ R)
    (R1 : R ≤ M) (hq : q ≤ (R - 1) ^ 2 + Q ^ 2) : c₇ * q ≤ Db γn e (R, Q) := by
  have x1 : exp (-(2 * M)) ≤ exp (-R) := exp_le_exp.mpr (by linarith)
  have x2 : exp (-(2 * M)) ≤ exp (-(2 * R)) := exp_le_exp.mpr (by linarith)
  have m1 : min γn (e / 2) ≤ γn := min_le_left _ _
  have m2 : min γn (e / 2) ≤ e / 2 := min_le_right _ _
  have m0 : 0 < min γn (e / 2) := lt_min hγ (by positivity)
  have y0 := exp_pos (-(2 * M))
  have z1 : min γn (e / 2) * exp (-(2 * M)) ≤ γn * exp (-R) := mul_le_mul m1 x1 y0.le hγ.le
  have z2 : min γn (e / 2) * exp (-(2 * M)) ≤ e / 2 * exp (-(2 * R)) := mul_le_mul m2 x2 y0.le (by positivity)
  have c0 : 0 ≤ c₇ := by rw [hc]; positivity
  have w1 := mul_le_mul_of_nonneg_right z1 (sq_nonneg Q)
  have w2 := mul_le_mul_of_nonneg_right z2 (sq_nonneg (R - 1))
  have w3 := mul_le_mul_of_nonneg_left hq c0
  rw [← hc] at w1 w2
  simp only [Db]
  linarith

/-- `U` decreases by at least `c h f` in mean outside every neighbourhood of the fixed point. -/
theorem outer_drift {γn Γ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) : ∃ C₂ l₀ M₂ α K : ℝ, 0 ≤ C₂ ∧ 6 + 9 / 4 * C₂ ≤ l₀ ∧ 0 < α ∧ 0 < K ∧
    α * (1 + ep γn Γ) ≤ 1 / 4 ∧ ∀ C q₁ : ℝ, 0 ≤ C → 0 < q₁ → ∃ c h₁ D₀ : ℝ, 0 < c ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → h ≤ h₁ → D₀ ≤ d ^ 2 → ∀ R₀ : ℝ, |R₀ - 1| ≤ C * h → ∀ s : E × Dir E,
      Integrable (fun ω => UU (ep γn Γ) M₂ C₂ l₀ α K h (step h σ d κ ν s ω)) (NL E) ∧
      (q₁ ≤ qf (th γn Γ) ((obs s).1 - R₀) (obs s).2 →
        ∫ ω, UU (ep γn Γ) M₂ C₂ l₀ α K h (step h σ d κ ν s ω) ∂NL E + h * (c * ff C₂ l₀ h s) ≤
          UU (ep γn Γ) M₂ C₂ l₀ α K h s) := by
  obtain ⟨C₂, l₀, Cf, hf, C20, hl, Cf0, hf0, hf1, HF⟩ := far_drift hγ hΓ
  have l6 : 6 ≤ l₀ := by linarith
  obtain ⟨M₂, hM⟩ : ∃ M₂, M₂ = (l₀ + 2) ^ 2 + 2 := ⟨_, rfl⟩
  have M0 : 0 ≤ M₂ := by rw [hM]; positivity
  obtain ⟨Cv, hv, Cv0, hv0, hv1, HV⟩ := DstarCore.core_drift hγ hΓ M0
  have e0 : 0 < ep γn Γ := ep_pos hγ
  obtain ⟨θ0, θ1, -⟩ := th_spec (Γ := Γ) hγ
  generalize th γn Γ = θ at *
  generalize ep γn Γ = e at *
  obtain ⟨α, hα⟩ : ∃ α, α = 1 / (4 * (1 + e)) := ⟨_, rfl⟩
  have α0 : 0 < α := by rw [hα]; positivity
  have α4 : α * (1 + e) ≤ 1 / 4 := by rw [hα]; apply le_of_eq; field_simp
  obtain ⟨K, hK⟩ : ∃ K, K = 32 * Cv + 1 := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  refine ⟨C₂, l₀, M₂, α, K, C20, hl, α0, K0, α4, fun C q₁ C0 q10 => ?_⟩
  obtain ⟨c₇, hc7⟩ : ∃ c₇, c₇ = min γn (e / 2) * exp (-(2 * M₂)) := ⟨_, rfl⟩
  have c70 : 0 < c₇ := by rw [hc7]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = Cv + 2 * K * Cf := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have cq : 0 < c₇ * q₁ := by positivity
  obtain ⟨T, hT⟩ : ∃ T, T = 1 + 128 * Cf + 32 * A / (c₇ * q₁) + 8 * C ^ 2 / q₁ := ⟨_, rfl⟩
  have T1 : 1 ≤ T := by rw [hT]; linarith [(by positivity : 0 ≤ 128 * Cf + 32 * A / (c₇ * q₁) + 8 * C ^ 2 / q₁)]
  have T0 : 0 < T := by linarith
  have use : ∀ x : ℝ, 0 ≤ x → x * T ≤ 1 → 128 * Cf * x ≤ 1 ∧ 32 * A * x ≤ c₇ * q₁ ∧ 8 * C ^ 2 * x ≤ q₁ := fun x x0 hx => by
    have b1 : 0 ≤ 128 * Cf * x := by positivity
    have b2 : 0 ≤ 32 * A / (c₇ * q₁) * x := by positivity
    have b3 : 0 ≤ 8 * C ^ 2 / q₁ * x := by positivity
    have e1 : x * T = x + 128 * Cf * x + 32 * A / (c₇ * q₁) * x + 8 * C ^ 2 / q₁ * x := by rw [hT]; ring
    rw [e1] at hx
    refine ⟨by linarith, ?_, ?_⟩
    · have : 32 * A / (c₇ * q₁) * x ≤ 1 := by linarith
      rwa [div_mul_eq_mul_div, div_le_one cq] at this
    · have : 8 * C ^ 2 / q₁ * x ≤ 1 := by linarith
      rwa [div_mul_eq_mul_div, div_le_one q10] at this
  refine ⟨min (3 * α / 64) (α * (c₇ * q₁) / 32), min (min hf hv) (1 / T), T, by positivity, by positivity,
    ((min_le_left _ _).trans (min_le_left _ _)).trans hf1, ?_⟩
  intro E _ _ _ _ _ h σ d κ ν P hh hD R₀ hR₀ s
  have h0 := P.par.h0
  have hhf : h ≤ hf := (hh.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hhv : h ≤ hv := (hh.trans (min_le_left _ _)).trans (min_le_right _ _)
  have h1 : h ≤ 1 := hhf.trans hf1
  have hT1 : h * T ≤ 1 := by have := hh.trans (min_le_right _ _); rwa [le_div_iff₀ T0] at this
  have D0 : 0 < d ^ 2 := by linarith [P.d16]
  obtain ⟨i, hi⟩ : ∃ i, i = 1 / d ^ 2 := ⟨_, rfl⟩
  have i0 : 0 ≤ i := by rw [hi]; positivity
  have iT : i * T ≤ 1 := by rw [hi, one_div_mul_eq_div]; exact (div_le_one D0).mpr hD
  have hε : h ^ 2 + h / d ^ 2 = h * (h + i) := by rw [hi]; ring
  obtain ⟨u1, u2, u3⟩ := use h h0.le hT1
  obtain ⟨v1, v2, -⟩ := use i i0 iT
  obtain ⟨F1, F2⟩ := HF E h σ d κ ν P hhf s
  obtain ⟨V1, V2⟩ := HV E h σ d κ ν P hhv s
  rw [hε] at F2 V2
  have mstep : Measurable fun ω : E × E => step h σ d κ ν s ω := measurable_step.comp measurable_prodMk_left
  have iV : Integrable (fun ω => Vc e M₂ (obs (step h σ d κ ν s ω))) (NL E) :=
    integrable_bdd ((measurable_Vobs e M₂).comp mstep) ⟨1 + e, fun ω => Vc_bdd e0.le (obs_le _)⟩
  have iF : Integrable (fun ω => K * (ff C₂ l₀ h (step h σ d κ ν s ω) - 1)) (NL E) :=
    (F1.sub (integrable_const 1)).const_mul K
  have iVF : Integrable (fun ω => α * (Vc e M₂ (obs (step h σ d κ ν s ω)) + K * (ff C₂ l₀ h (step h σ d κ ν s ω) - 1))) (NL E) :=
    (iV.add iF).const_mul α
  refine ⟨(integrable_const 1).add iVF, fun hq => ?_⟩
  have eU : ∫ ω, UU e M₂ C₂ l₀ α K h (step h σ d κ ν s ω) ∂NL E = 1 + α * (∫ ω, Vc e M₂ (obs (step h σ d κ ν s ω)) ∂NL E +
      K * (∫ ω, ff C₂ l₀ h (step h σ d κ ν s ω) ∂NL E - 1)) := by
    simp only [UU]
    rw [integral_add (integrable_const 1) iVF, integral_const_mul α, integral_add iV iF, integral_const_mul K,
      integral_sub F1 (integrable_const 1)]; simp
  rw [eU, UU]
  have f1 := ff_ge C₂ l₀ h s
  have y0 := yp_nonneg C₂ l₀ h s
  obtain ⟨c, hc⟩ : ∃ c, c = min (3 * α / 64) (α * (c₇ * q₁) / 32) := ⟨_, rfl⟩
  have c1 : c ≤ 3 * α / 64 := by rw [hc]; exact min_le_left _ _
  have c2 : c ≤ α * (c₇ * q₁) / 32 := by rw [hc]; exact min_le_right _ _
  rw [← hc]
  have hfc : ff C₂ l₀ h s = cosh (yp C₂ l₀ h s) := rfl
  rcases le_total 1 (yp C₂ l₀ h s) with hy | hy
  · -- far away
    have s1 := half_cosh_le hy
    rw [← hfc] at s1
    generalize ∫ ω, ff C₂ l₀ h (step h σ d κ ν s ω) ∂NL E = I₁ at *
    generalize ∫ ω, Vc e M₂ (obs (step h σ d κ ν s ω)) ∂NL E = I₂ at *
    generalize ff C₂ l₀ h s = f at *
    generalize sinh (yp C₂ l₀ h s) = sh at *
    generalize Vc e M₂ (obs s) = v at *
    have hf0 : 0 ≤ h * f := mul_nonneg h0.le (by linarith)
    have t1 : Cf * (h * (h + i)) * f ≤ 1 / 64 * (h * f) := by
      have : Cf * (h + i) ≤ 1 / 64 := by linarith
      calc Cf * (h * (h + i)) * f = Cf * (h + i) * (h * f) := by ring
        _ ≤ _ := by gcongr
    have t2 : h / 8 * (f / 2) ≤ h / 8 * sh := by gcongr
    have t3 : I₁ - f ≤ -(3 / 64 * (h * f)) := by linarith
    have t4 : I₂ - v ≤ Cv * (h * f) := by
      have : Cv * h ≤ Cv * (h * f) := by gcongr; exact le_mul_of_one_le_right h0.le f1
      linarith
    have t5 := mul_le_mul_of_nonneg_left t3 K0.le
    have t6 : I₂ - v + K * (I₁ - f) ≤ -(3 / 64 * (h * f)) := by
      have : 0 ≤ Cv * (h * f) := by positivity
      rw [hK] at t5 ⊢; linarith
    have t7 := mul_le_mul_of_nonneg_left t6 α0.le
    have t8 := mul_le_mul_of_nonneg_right c1 hf0
    linarith
  · -- bounded states away from the fixed point
    have f2 : ff C₂ l₀ h s ≤ 2 := cosh_le_two y0 hy
    have sh0 : 0 ≤ sinh (yp C₂ l₀ h s) := sinh_nonneg_iff.mpr y0
    have X1 : ‖s.1‖ ≤ l₀ + 2 := by
      have a1 := (mid_norm h0.le s.1 s.2).1
      have a2 := LL_ge C20 (mid h s.1 s.2) s.2
      have a4 : DstarRadial.LL C₂ (mid h s.1 s.2) s.2 - l₀ ≤ yp C₂ l₀ h s := le_max_left _ _
      linarith
    have R1 : (obs s).1 ≤ M₂ - 2 := by
      rw [hM, add_sub_cancel_right]; exact pow_le_pow_left₀ (norm_nonneg _) X1 2
    have R0 : 0 ≤ (obs s).1 := (sq_nonneg _).trans (obs_le s)
    have V3 := V2 (by linarith)
    have DB : c₇ * (q₁ / 8) ≤ Db γn e (obs s) := by
      have q2 := hq.trans (qf_le θ0.le θ1 _ _)
      have q3 : (R₀ - 1) ^ 2 ≤ q₁ / 8 := by
        rw [← sq_abs]
        calc |R₀ - 1| ^ 2 ≤ (C * h) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hR₀ 2
          _ = C ^ 2 * (h * h) := by ring
          _ ≤ C ^ 2 * (1 * h) := by gcongr
          _ ≤ q₁ / 8 := by linarith
      have q4 : q₁ / 8 ≤ ((obs s).1 - 1) ^ 2 + (obs s).2 ^ 2 := by
        have : ((obs s).1 - R₀) ^ 2 ≤ 2 * ((obs s).1 - 1) ^ 2 + 2 * (R₀ - 1) ^ 2 := by
          nlinarith [sq_nonneg ((obs s).1 - 1 + (R₀ - 1))]
        linarith [sq_nonneg (obs s).2]
      have R2 : (obs s).1 ≤ M₂ := by linarith
      exact Db_ge hγ e0 hc7 R0 R2 q4
    generalize ∫ ω, ff C₂ l₀ h (step h σ d κ ν s ω) ∂NL E = I₁ at *
    generalize ∫ ω, Vc e M₂ (obs (step h σ d κ ν s ω)) ∂NL E = I₂ at *
    generalize ff C₂ l₀ h s = f at *
    generalize sinh (yp C₂ l₀ h s) = sh at *
    generalize Vc e M₂ (obs s) = v at *
    generalize Db γn e (obs s) = db at *
    have hi0 : 0 ≤ h * (h + i) := by positivity
    have t1 : Cf * (h * (h + i)) * f ≤ Cf * (h * (h + i)) * 2 := by gcongr
    have t2 : 0 ≤ h / 8 * sh := by positivity
    have t3 := mul_le_mul_of_nonneg_left DB h0.le
    have t4 : I₁ - f ≤ 2 * Cf * (h * (h + i)) := by linarith
    have t5 := mul_le_mul_of_nonneg_left t4 K0.le
    have t6 : A * (h + i) ≤ c₇ * q₁ / 16 := by linarith
    have t7 := mul_le_mul_of_nonneg_left t6 h0.le
    have t8 : I₂ - v + K * (I₁ - f) ≤ -(h * (c₇ * q₁ / 16)) := by rw [hA] at t7; linarith
    have t9 := mul_le_mul_of_nonneg_left t8 α0.le
    have t10 : c * f ≤ α * (c₇ * q₁) / 32 * 2 := mul_le_mul c2 f2 (by linarith) (by positivity)
    have t11 := mul_le_mul_of_nonneg_left t10 h0.le
    linarith

end RTS.DstarGlue
