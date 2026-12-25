import RTS.Dynamics.ProductTargets.ProductFlowLimit
import RTS.Dynamics.ProductTargets.ProductAcceptance

/-!
# The constants of the product theorem along the flow, and the normal target (paper: `thm:product`)

`product_flow`: the limits of `ProductTarget.product_target` hold with `G(ϑ) = Var V_ϑ` and `J(ϑ) = E Δ_ϑ²`, where `V_ϑ` and the
displacement `Δ_ϑ` are taken along the flow of `x' = v`, `v' = -L₁'(x)` (`AdjFlow`). `normal`: for `L₁ = x²/2` the hypotheses of
`product_target` hold, `G = sin²(ϑ/√2)/18` and `J = 2 (1 - cos ϑ)`. Both are positive for `0 < ϑ < √2 π`, so
`ProductTarget.best_acceptance` applies there with exactly one best `ℓ`.
-/

open Real MeasureTheory Measure ProbabilityTheory Filter Topology

namespace RTS.AdjProduct

open Sampler ScoreMoments PairLaw PairMeans CoordLimit SamplerRun ProductStart Fluctuation ProductLimit ProductJump ProductTarget
open MartsLimit (Sp cod_Sp)
open LeapMap (w w0 S)
open StepFun (Eta)
open AdjFlow (fl Vt)

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ}

/-- The four limits of `thm:product` with the constants `G` and `J`, for the sampler started in its stationary law, with
`h_⊥ = ℓ D^{-1/4}` and `K = ⌊ϑ/h_⊥ + 1/2⌋`: the energy error, the acceptance rate, the number of steps and the squared jump per
gradient. -/
def Limits (L s : ℝ → ℝ) (ϑ G J : ℝ) : Prop := ∀ ℓ : ℝ, 0 < ℓ → ∀ v : NNReal, (v : ℝ) = ℓ ^ 4 * G →
  (∀ φ : BoundedContinuousFunction ℝ ℝ, Tendsto (fun n => ∫ z, φ (W L s ℓ ϑ n z) ∂rh L n) atTop
    (𝓝 (∫ w, φ w ∂gaussianReal (v / 2) v))) ∧
  Tendsto (fun n => ∫ z, ac L s ℓ ϑ n z ∂rh L n) atTop (𝓝 (2 * Tuning.Phi (-√(ℓ ^ 4 * G) / 2))) ∧
  Tendsto (fun n => (Kn ℓ ϑ n : ℝ) / ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) atTop (𝓝 (ϑ / ℓ)) ∧
  Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 / 4 : ℝ) * esj L s ℓ ϑ n) atTop
    (𝓝 (J * (2 * Tuning.Phi (-√(ℓ ^ 4 * G) / 2)) / (ϑ / ℓ)))

set_option maxHeartbeats 1600000 in
/-- `ProductTarget.product` for given limit functions `f` of the corrector and `g` of the displacement. -/
theorem product_of (P : Pot L s s1 s2 s3 M) {ϑ : ℝ} (hϑ : 0 < ϑ) {f g : LeapMap.Z → ℝ} {p : ℕ} {C Cg : ℝ}
    (C0 : 0 ≤ C) (mf : Measurable f) (hf : ∀ z, |f z| ≤ C * w s z ^ p)
    (hV : ∀ (η : Eta) (n : ℕ), 0 < η.1 → Ks ϑ η.1 n → ∀ z, |Expansion.V L s s1 s2 η.1 n z - f z| ≤ C * η.1 * w s z ^ p)
    (Cg0 : 0 ≤ Cg) (mg : Measurable g) (hg : ∀ z, |g z| ≤ Cg * w s z)
    (hd : ∀ (η : Eta) (n : ℕ), 0 < η.1 → Ks ϑ η.1 n → ∀ z, |(((S s η.1)^[n] z).1 - z.1) - g z| ≤ Cg * η.1 * w s z) :
    Limits L s ϑ (Var[f; mu L]) (∫ z, g z ^ 2 ∂mu L) := by
  intro ℓ hℓ v hv
  have pr := prob P
  let Pr : Measure (ℕ → LeapMap.Z) := Measure.infinitePi fun _ => mu L
  let Y : ℕ → (ℕ → LeapMap.Z) → LeapMap.Z := fun i ω => ω i
  have hY : ∀ i, HasLaw (Y i) (mu L) Pr := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval_infinitePi _ i).map_eq⟩
  have hi : iIndepFun Y Pr := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
    change Pr.map id = _
    rw [Measure.map_id]
    change Measure.infinitePi (fun _ => mu L) = _
    congr 1; funext i; exact (hY i).map_eq.symm
  have hph := ph_law P hY hi
  have mW := W_meas P ℓ ϑ
  have T := W_law hY hi P hϑ C0 mf hf hV hℓ hv
  have mac : ∀ n, Measurable (ac L s ℓ ϑ n) := fun n => by have := mW n; unfold ac; fun_prop
  have ac0 : ∀ n z, 0 ≤ ac L s ℓ ϑ n z := fun n z => le_min zero_le_one (exp_pos _).le
  have ac1 : ∀ n z, |ac L s ℓ ϑ n z| ≤ 1 := fun n z => by rw [abs_of_nonneg (ac0 n z)]; exact min_le_left _ _
  -- the energy error
  have R1 : ∀ φ : BoundedContinuousFunction ℝ ℝ, Tendsto (fun n => ∫ z, φ (W L s ℓ ϑ n z) ∂rh L n) atTop
      (𝓝 (∫ w, φ w ∂gaussianReal (v / 2) v)) := fun φ => by
    have := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ T.forall_aemeasurable aemeasurable_id).mp T φ
    exact this.congr fun n => ((hph n).integral_comp (f := fun z => φ (W L s ℓ ϑ n z))
      (φ.continuous.measurable.comp (mW n)).aestronglyMeasurable)
  -- the acceptance rate
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = NNReal.sqrt v := ⟨_, rfl⟩
  have σ2 : σ ^ 2 = v := by rw [hσ]; exact NNReal.sq_sqrt v
  have σe : (σ : ℝ) = √(ℓ ^ 4 * Var[f; mu L]) := by rw [← hv, ← σ2]; push_cast; exact (sqrt_sq σ.2).symm
  have T' : TendstoInDistribution (fun n ω => W L s ℓ ϑ n (ph (X Y n ω))) atTop (id : ℝ → ℝ) (fun _ => Pr)
      (gaussianReal ((σ : ℝ) ^ 2 / 2) (σ ^ 2)) := by
    have : (σ : ℝ) ^ 2 = v := by rw [← σ2]; push_cast; rfl
    rw [this, σ2]; exact T
  have A := EnergyLaw.acceptance_tendsto T'
  have A2 : Tendsto (fun n => ∫ ω, ac L s ℓ ϑ n (ph (X Y n ω)) ∂Pr) atTop
      (𝓝 (2 * Tuning.Phi (-√(ℓ ^ 4 * Var[f; mu L]) / 2))) := by
    have B := (ENNReal.tendsto_toReal (by finiteness)).comp A
    rw [ENNReal.toReal_mul, σe] at B
    rw [Tuning.Phi, cdf_eq_real]
    refine B.congr fun n => ?_
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω => ac0 n _)
      ((mac n).comp_aemeasurable (hph n).aemeasurable).aestronglyMeasurable]
    rfl
  have R2 := A2.congr fun n => ((hph n).integral_comp (mac n).aestronglyMeasurable)
  refine ⟨R1, R2, Kn_lim hℓ hϑ, ?_⟩
  -- the squared jump
  have mj : ∀ n, Measurable (jp s (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) (Kn ℓ ϑ n) : Phase (Sp n) → ℝ) := fun n => jp_meas P _ _ n
  have Q := prod_lim (Pr := Pr) (Y := fun n ω => jp s (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) (Kn ℓ ϑ n) (ph (X Y n ω)))
    (a := fun n ω => ac L s ℓ ϑ n (ph (X Y n ω))) (B := (ϑ + 1) ^ 2)
    (fun n => (mj n).comp_aemeasurable (hph n).aemeasurable) (fun n => (mac n).comp_aemeasurable (hph n).aemeasurable)
    ((jp_bound hℓ hϑ).mono fun n h ω => h _) (fun n ω => ac1 n _) (jump_measure hY hi P hϑ Cg0 mg hg hd hℓ) A2
  have Q2 := Q.congr fun n => ((hph n).integral_comp
    (f := fun z => jp s (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) (Kn ℓ ϑ n) z * ac L s ℓ ϑ n z)
    ((mj n).mul (mac n)).aestronglyMeasurable)
  refine (Q2.div (Kn_lim hℓ hϑ) (by positivity)).congr fun n => ?_
  have D0 : (0 : ℝ) < ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by positivity
  simp only [esj, Pi.div_apply]
  rw [div_div_eq_mul_div, mul_comm (∫ z, _ ∂_), mul_div_assoc]

/-- `G(ϑ) = Var V_ϑ`. -/
noncomputable def GG (L s s1 s2 : ℝ → ℝ) (ϑ : ℝ) : ℝ := Var[Vt L s s1 s2 ϑ; mu L]

/-- `J(ϑ) = E Δ_ϑ²`, with the displacement `Δ_ϑ` under the flow. -/
noncomputable def JJ (L s : ℝ → ℝ) (ϑ : ℝ) : ℝ := ∫ z, ((fl s ϑ z).1 - z.1) ^ 2 ∂mu L

/-- **`thm:product` with the constants along the flow.** -/
theorem product_flow (P : Pot L s s1 s2 s3 M) {ϑ : ℝ} (hϑ : 0 < ϑ) : Limits L s ϑ (GG L s s1 s2 ϑ) (JJ L s ϑ) := by
  obtain ⟨p, C, C0, mf, hf, hV⟩ := AdjFlow.V_flow P hϑ.le
  obtain ⟨Cg, Cg0, mg, hg, hd⟩ := AdjFlow.disp_flow P hϑ.le
  exact product_of P hϑ C0 mf hf hV Cg0 mg hg hd

/-- The same under the hypotheses of the paper. -/
theorem product_target_flow (hL : ContDiff ℝ 4 L) (hb : ∀ k, 2 ≤ k → k ≤ 4 → ∀ x, |iteratedDeriv k L x| ≤ M)
    (hl : ∀ x y, |iteratedDeriv 4 L x - iteratedDeriv 4 L y| ≤ M * |x - y|) (int : Integrable fun x => exp (-L x))
    {ϑ : ℝ} (hϑ : 0 < ϑ) : Limits L (fun x => -deriv L x) ϑ
      (GG L (fun x => -deriv L x) (fun x => -iteratedDeriv 2 L x) (fun x => -iteratedDeriv 3 L x) ϑ)
      (JJ L (fun x => -deriv L x) ϑ) :=
  product_flow (pot hL hb hl int) hϑ

/-- The constants are determined by the limits. -/
theorem limits_unique {ϑ G J G' J' : ℝ} (hϑ : 0 < ϑ) (G0 : 0 ≤ G) (G0' : 0 ≤ G') (h : Limits L s ϑ G J)
    (h' : Limits L s ϑ G' J') : G = G' ∧ J = J' := by
  obtain ⟨-, a, -, b⟩ := h 1 one_pos G.toNNReal (by rw [Real.coe_toNNReal _ G0]; ring)
  obtain ⟨-, a', -, b'⟩ := h' 1 one_pos G'.toNNReal (by rw [Real.coe_toNNReal _ G0']; ring)
  have e := tendsto_nhds_unique a a'
  have e1 := Tuning.Phi_strictMono.injective (mul_left_cancel₀ two_ne_zero e)
  have e2 : √G = √G' := by simpa using e1
  have e3 : G = G' := by rw [← sq_sqrt G0, ← sq_sqrt G0', e2]
  refine ⟨e3, ?_⟩
  subst e3
  have f := tendsto_nhds_unique b b'
  have p := Tuning.Phi_pos (-√(1 ^ 4 * G) / 2)
  have q : ϑ / 1 ≠ 0 := by rw [div_one]; exact hϑ.ne'
  rw [div_left_inj' q] at f
  exact mul_right_cancel₀ (by positivity) f

/-! ### The normal target -/

noncomputable def nL (x : ℝ) : ℝ := x ^ 2 / 2

theorem nL_has (x : ℝ) : HasDerivAt nL x x := by
  have h : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by simpa using ((hasDerivAt_id' x).fun_pow 2).div_const 2
  exact h

theorem nL_deriv : deriv nL = fun x => x := funext fun x => (nL_has x).deriv

theorem nL_two : iteratedDeriv 2 nL = fun _ => 1 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, nL_deriv]; funext x; exact deriv_id x

theorem nL_three : iteratedDeriv 3 nL = fun _ => 0 := by
  rw [iteratedDeriv_succ, nL_two]; funext x; exact deriv_const x 1

theorem nL_four : iteratedDeriv 4 nL = fun _ => 0 := by
  rw [iteratedDeriv_succ, nL_three]; funext x; exact deriv_const x 0

theorem nL_int : Integrable fun x => exp (-nL x) := by
  refine (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).congr (.of_forall fun x => ?_)
  simp only [nL]; congr 1; ring

/-- The hypotheses of `product_target` for `L₁ = x²/2`. -/
theorem nL_hyp : ContDiff ℝ 4 nL ∧ (∀ k, 2 ≤ k → k ≤ 4 → ∀ x, |iteratedDeriv k nL x| ≤ 1) ∧
    (∀ x y, |iteratedDeriv 4 nL x - iteratedDeriv 4 nL y| ≤ 1 * |x - y|) ∧ Integrable fun x => exp (-nL x) := by
  refine ⟨by unfold nL; fun_prop, fun k h2 h4 x => ?_, fun x y => ?_, nL_int⟩
  · interval_cases k
    · rw [nL_two]; norm_num
    · rw [nL_three]; norm_num
    · rw [nL_four]; norm_num
  · rw [nL_four]; simp

theorem nP : Pot nL (fun x => -x) (fun _ => -1) (fun _ => 0) (fun _ => 0) 1 := by
  exact ⟨le_rfl, fun x => (nL_has x).congr_deriv (neg_neg x).symm, fun x => (hasDerivAt_id' x).fun_neg,
    fun x => hasDerivAt_const x _, fun x => hasDerivAt_const x _,
    fun x => by norm_num, fun x => by norm_num, fun x => by norm_num, fun x y => by simp, nL_int⟩

/-- The flow is the rotation. -/
theorem nfl (z : LeapMap.Z) {t : ℝ} (ht : 0 ≤ t) :
    fl (fun x => -x) t z = (z.1 * cos t + z.2 * sin t, -z.1 * sin t + z.2 * cos t) := by
  refine (AdjFlow.fl_unique nP (z := z) (Θ := t)
    (y := fun t => (z.1 * cos t + z.2 * sin t, -z.1 * sin t + z.2 * cos t)) (by simp)
    (fun r _ => ?_) t ⟨ht, le_rfl⟩).symm
  have a := ((hasDerivAt_cos r).const_mul z.1).fun_add ((hasDerivAt_sin r).const_mul z.2)
  have b := ((hasDerivAt_sin r).const_mul (-z.1)).fun_add ((hasDerivAt_cos r).const_mul z.2)
  refine ((a.prodMk b).congr_deriv ?_).hasDerivWithinAt
  simp only [AdjFlow.X]
  ext <;> simp <;> ring

theorem nJ {ϑ : ℝ} (hϑ : 0 ≤ ϑ) : JJ nL (fun x => -x) ϑ = 2 * (1 - cos ϑ) := by
  have := prob nP
  obtain ⟨a, b⟩ := mean_s1 nP
  obtain ⟨g2, -⟩ := gauss_two
  have v2 : ∫ z : LeapMap.Z, z.2 ^ 2 ∂mu nL = 1 := by
    have := mean_prod nP (fun _ => 1) fun v => v ^ 2
    have pr := isProbabilityMeasure_tilted (nP).int
    simpa [g2] using this
  have x2 : ∫ z : LeapMap.Z, z.1 ^ 2 ∂mu nL = 1 := by
    have k : kap nL (fun x => -x) = ∫ z : LeapMap.Z, z.1 ^ 2 ∂mu nL := by simp [kap]
    have a : ∫ z : LeapMap.Z, (-1 : ℝ) * z.2 ^ 2 ∂mu nL = -kap nL (fun x => -x) := a
    rw [integral_const_mul, v2] at a
    linarith
  have xv : ∫ z : LeapMap.Z, z.1 * z.2 ∂mu nL = 0 := by
    rw [← neg_eq_zero, ← integral_neg, ← b]; congr 1; funext z; ring
  have w1 : ∀ z : LeapMap.Z, |z.1| ≤ w (fun x => -x) z ∧ |z.2| ≤ w (fun x => -x) z := fun z => by
    unfold w; rw [abs_neg]; constructor <;> linarith [abs_nonneg z.1, abs_nonneg z.2]
  have i1 : Integrable (fun z : LeapMap.Z => z.1 ^ 2) (mu nL) := int_of nP (by fun_prop) (C := 1) (p := 2) fun z => by
    rw [abs_pow, one_mul]; gcongr; exact (w1 z).1
  have i2 : Integrable (fun z : LeapMap.Z => z.2 ^ 2) (mu nL) := int_of nP (by fun_prop) (C := 1) (p := 2) fun z => by
    rw [abs_pow, one_mul]; gcongr; exact (w1 z).2
  have i3 : Integrable (fun z : LeapMap.Z => z.1 * z.2) (mu nL) := int_of nP (by fun_prop) (C := 1) (p := 2) fun z => by
    have := (w0 (fun x => -x) z).le
    rw [abs_mul, one_mul, sq]; gcongr; exacts [(w1 z).1, (w1 z).2]
  have e : ∀ z : LeapMap.Z, ((fl (fun x => -x) ϑ z).1 - z.1) ^ 2 =
      (cos ϑ - 1) ^ 2 * z.1 ^ 2 + (2 * (cos ϑ - 1) * sin ϑ * (z.1 * z.2) + sin ϑ ^ 2 * z.2 ^ 2) := fun z => by
    rw [nfl z hϑ]; ring
  simp only [JJ, e]
  have j1 : ∫ z : LeapMap.Z, ((cos ϑ - 1) ^ 2 * z.1 ^ 2 + (2 * (cos ϑ - 1) * sin ϑ * (z.1 * z.2) + sin ϑ ^ 2 * z.2 ^ 2)) ∂mu nL =
      ∫ z : LeapMap.Z, (cos ϑ - 1) ^ 2 * z.1 ^ 2 ∂mu nL +
        ∫ z : LeapMap.Z, (2 * (cos ϑ - 1) * sin ϑ * (z.1 * z.2) + sin ϑ ^ 2 * z.2 ^ 2) ∂mu nL :=
    integral_add (i1.const_mul _) ((i3.const_mul _).add (i2.const_mul _))
  have j2 : ∫ z : LeapMap.Z, (2 * (cos ϑ - 1) * sin ϑ * (z.1 * z.2) + sin ϑ ^ 2 * z.2 ^ 2) ∂mu nL =
      ∫ z : LeapMap.Z, 2 * (cos ϑ - 1) * sin ϑ * (z.1 * z.2) ∂mu nL + ∫ z : LeapMap.Z, sin ϑ ^ 2 * z.2 ^ 2 ∂mu nL :=
    integral_add (i3.const_mul _) (i2.const_mul _)
  rw [j1, j2, integral_const_mul, integral_const_mul, integral_const_mul, x2, xv, v2]
  nlinarith [sin_sq_add_cos_sq ϑ]

/-- The potential, the field, the start and the energy error are those of `MartsLimit`. -/
theorem nLD (n : ℕ) : (LD nL (lz1 nL) : Sp n → ℝ) = GaussianStart.L0 := by
  have b : lz1 nL = 1 / 2 * log (2 * π) := by
    have : ∫ x, exp (-nL x) = √(2 * π) := by
      have := integral_gaussian (1 / 2)
      rw [show π / (1 / 2) = 2 * π by ring] at this
      rw [← this]; congr 1; funext x; simp only [nL]; congr 1; ring
    rw [lz1, this, log_sqrt (by positivity)]; ring
  funext x
  rw [LD, b, GaussianStart.L0, Finset.sum_add_distrib, EuclideanSpace.real_norm_sq_eq]
  simp only [nL, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, finrank_euclideanSpace, Finset.sum_div]
  push_cast; ring

theorem nfld (n : ℕ) : (fld fun x => -x : Unit → Sp n → Sp n) = MartsLimit.field := by
  funext _ x
  rw [fld, MartsLimit.field, cod_Sp, ← smul_neg]
  congr 1

theorem nW (ℓ ϑ : ℝ) (n : ℕ) : W nL (fun x => -x) ℓ ϑ n = MartsLimit.W ℓ ϑ n := by
  rw [W, nLD, nfld]; rfl

theorem nG {ϑ G J : ℝ} (hϑ : 0 < ϑ) (G0 : 0 ≤ G) (h : Limits nL (fun x => -x) ϑ G J) : G = 1 / 18 * sin (ϑ / √2) ^ 2 := by
  obtain ⟨-, a, -, -⟩ := h 1 one_pos G.toNNReal (by rw [Real.coe_toNNReal _ G0]; ring)
  have g0 : 0 ≤ 1 / 18 * sin (ϑ / √2) ^ 2 := by positivity
  obtain ⟨σ, hσ⟩ : ∃ σ : NNReal, (σ : ℝ) = √(1 / 18 * sin (ϑ / √2) ^ 2) := ⟨⟨_, sqrt_nonneg _⟩, rfl⟩
  have σ2 : (σ : ℝ) ^ 2 = 1 / 18 * sin (ϑ / √2) ^ 2 := by rw [hσ, sq_sqrt g0]
  obtain ⟨-, b⟩ := MartsLimit.marts_limit one_pos hϑ (σ := σ) (by rw [σ2]; ring)
  have b' : Tendsto (fun n => ∫ z, ac nL (fun x => -x) 1 ϑ n z ∂rh nL n) atTop (𝓝 (2 * Tuning.Phi (-(σ : ℝ) / 2))) := by
    have B := (ENNReal.tendsto_toReal (by finiteness)).comp b
    rw [ENNReal.toReal_mul] at B
    rw [Tuning.Phi, cdf_eq_real]
    refine B.congr fun n => ?_
    have m : Measurable (ac nL (fun x => -x) 1 ϑ n) := by have := W_meas nP 1 ϑ n; unfold ac; fun_prop
    have z0 : ∀ z, 0 ≤ ac nL (fun x => -x) 1 ϑ n z := fun z => le_min zero_le_one (exp_pos _).le
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall z0) m.aestronglyMeasurable]
    simp only [Function.comp_apply, rh, nLD, ac, nW]
  have e := Tuning.Phi_strictMono.injective (mul_left_cancel₀ two_ne_zero (tendsto_nhds_unique a b'))
  have e2 : √G = σ := by simpa using e
  rw [← sq_sqrt G0, e2, σ2]

/-- **`product_target` and `best_acceptance` for `L₁ = x²/2`** and `0 < ϑ < √2 π`. The constants are `G = sin²(ϑ/√2)/18`, as
for the Gaussian target in `thm:energy`(iii), and `J = 2 (1 - cos ϑ)`. Both are positive, and exactly one `ℓ` is best. -/
theorem normal {ϑ : ℝ} (hϑ : 0 < ϑ) (h2 : ϑ < √2 * π) :
    ∃ G J : ℝ, G = 1 / 18 * sin (ϑ / √2) ^ 2 ∧ J = 2 * (1 - cos ϑ) ∧ 0 < G ∧ 0 < J ∧
    G = GG nL (fun x => -x) (fun _ => -1) (fun _ => 0) ϑ ∧ J = JJ nL (fun x => -x) ϑ ∧
    Limits nL (fun x => -deriv nL x) ϑ G J ∧
    ∃ wb, 0 < wb ∧ Tuning.Phi (-wb / 2) = wb * Tuning.phi (wb / 2) ∧ ∃ ℓs, 0 < ℓs ∧ √(ℓs ^ 4 * G) = wb ∧ ∀ ℓ, 0 < ℓ → ℓ ≠ ℓs →
      J * (2 * Tuning.Phi (-√(ℓ ^ 4 * G) / 2)) / (ϑ / ℓ) < J * (2 * Tuning.Phi (-√(ℓs ^ 4 * G) / 2)) / (ϑ / ℓs) := by
  obtain ⟨c, b, l, i⟩ := nL_hyp
  obtain ⟨G, J, G0, J0, h⟩ := product_target c b l i hϑ
  have h : Limits nL (fun x => -deriv nL x) ϑ G J := h
  have h' := h
  rw [nL_deriv] at h'
  have eG := nG hϑ G0 h'
  obtain ⟨u1, u2⟩ := limits_unique hϑ G0 (variance_nonneg _ _) h' (product_flow nP hϑ)
  have eJ : J = 2 * (1 - cos ϑ) := by rw [u2, nJ hϑ.le]
  have s2 : 0 < √2 := by positivity
  have p1 : 0 < sin (ϑ / √2) := sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ s2]; linarith)
  have Gp : 0 < G := by rw [eG]; positivity
  have Jp : 0 < J := by
    rw [eJ]
    have q : ϑ < 2 * π := h2.trans (by
      have : √2 < 2 := by rw [sqrt_lt' two_pos]; norm_num
      have := pi_pos
      gcongr)
    have : cos ϑ < 1 := by
      refine lt_of_le_of_ne (cos_le_one ϑ) fun e => ?_
      obtain ⟨k, hk⟩ := (cos_eq_one_iff ϑ).mp e
      have pi0 := pi_pos
      have k0 : 0 < (k : ℝ) := by by_contra hc; nlinarith [not_lt.mp hc]
      have k1 : (k : ℝ) < 1 := by by_contra hc; nlinarith [not_lt.mp hc]
      have : 0 < k := by exact_mod_cast k0
      have : k < 1 := by exact_mod_cast k1
      omega
    linarith
  obtain ⟨wb, w0, hw, H⟩ := best_acceptance
  obtain ⟨ℓs, l0, e, H⟩ := H G J ϑ Gp Jp.le hϑ
  exact ⟨G, J, eG, eJ, Gp, Jp, u1, u2, h, wb, w0, hw, ℓs, l0, e, fun ℓ hℓ hne => (H ℓ hℓ).2 Jp hne⟩

end RTS.AdjProduct
