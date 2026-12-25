import RTS.Bias.RadialTargets.BiasTheoremFamily
import RTS.Bias.RadialTargets.UniformDrift
import RTS.Adjusted.Exactness.AdjustedKernel

/-!
# Drift and minorization of an adjusted chain (paper: `prop:kdk-ergodic`)

`ak ν F W` is the chain that draws `θ ~ ν`, moves from `x` to `F (x, θ)` with probability `min {1, e^{-W (x, θ)}}` and stays at
`x` otherwise.

* `transfer`: if the acceptance probability is at least `c` on the balls that `n` moves can reach, then `n` steps of the
  adjusted chain dominate `c^n` times `n` steps of the chain that always moves. So a minorization of the second chain on a ball
  gives one of the first.
* `drift_ak`: a drift condition for `e^{λ|x|}`, if far from the origin the moves outwards are short except on a rare event, and
  with a probability that is bounded below the move is directed inwards and accepted with a probability that is bounded below.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace RTS.KergAcc

open BiasKernel BiasMain BiasHarris

section general

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {ν : Measure Θ} {F : X × Θ → X} {W : X × Θ → ℝ}

/-- The adjusted chain: move to `F (x, θ)` with probability `min {1, e^{-W}}`, else stay. -/
noncomputable def ak (ν : Measure Θ) (mF : Measurable F) (mW : Measurable W) : Kernel X X :=
  ExactChain.draw ν (acc W) F Prod.fst (measurable_acc mW) mF measurable_fst

variable [IsProbabilityMeasure ν] (mF : Measurable F) (mW : Measurable W)

theorem lint_ak {f : X → ℝ≥0∞} (hf : Measurable f) (x : X) :
    ∫⁻ y, f y ∂ak ν mF mW x = ∫⁻ θ, (acc W (x, θ) * f (F (x, θ)) + (1 - acc W (x, θ)) * f x) ∂ν :=
  ExactChain.lintegral_draw _ _ _ hf x

theorem markov_ak : IsMarkovKernel (ak ν mF mW) := ExactChain.markov_draw _ _ _ fun p => acc_le_one p

theorem acc_low {C : ℝ} (C0 : 0 ≤ C) {p : X × Θ} (h : W p ≤ C) : ENNReal.ofReal (exp (-C)) ≤ acc W p := by
  refine le_min ?_ (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg h)))
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (exp_le_one_iff.mpr (neg_nonpos.mpr C0))

/-- **Transfer of lower bounds** from the chain that always moves to the adjusted chain. -/
theorem transfer {N : X → ℝ} {S : ℝ} (path : ∀ x θ, N (F (x, θ)) ≤ N x + S) {c : ℝ≥0∞} {A : Set X} (hA : MeasurableSet A)
    (n : ℕ) :
    ∀ r : ℝ, (∀ x θ, N x ≤ r + n * S → c ≤ acc W (x, θ)) → 0 ≤ S → ∀ x, N x ≤ r → c ^ n * (ker ν F ^ n) x A ≤ (ak ν mF mW ^ n)
      x A := by
  haveI := markov_ak (ν := ν) mF mW
  haveI : IsMarkovKernel (ker ν F) := markov_ker mF
  induction n with
  | zero => intro r _ _ x _; rw [pow_zero, pow_zero, pow_zero, one_mul]
  | succ n ih =>
    intro r hc S0 x hx
    have ih' := ih (r + S) (fun y θ hy => hc y θ (by push_cast; linarith)) S0
    have m1 : Measurable fun y => (ker ν F ^ n) y A := Kernel.measurable_coe _ hA
    have m2 : Measurable fun y => (ak ν mF mW ^ n) y A := Kernel.measurable_coe _ hA
    have m3 : Measurable fun θ => (ker ν F ^ n) (F (x, θ)) A := m1.comp (mF.comp measurable_prodMk_left)
    have n0 : (0 : ℝ) ≤ (n + 1 : ℕ) * S := by positivity
    rw [add_comm n 1, Kernel.pow_add_apply_eq_lintegral _ _ _ _ hA, Kernel.pow_add_apply_eq_lintegral _ _ _ _ hA, pow_one,
      pow_one,
      lintegral_ker mF m1, lint_ak mF mW m2, ← lintegral_const_mul _ m3]
    refine lintegral_mono fun θ => ?_
    calc c ^ (1 + n) * (ker ν F ^ n) (F (x, θ)) A = c * (c ^ n * (ker ν F ^ n) (F (x, θ)) A) :=
           by rw [pow_add, pow_one, mul_assoc]
      _ ≤ acc W (x, θ) * (ak ν mF mW ^ n) (F (x, θ)) A :=
          mul_le_mul' (hc x θ (by linarith)) (ih' _ ((path x θ).trans (by linarith)))
      _ ≤ _ := le_self_add

/-- A mean of a function that is small on `G` and may be large on the rare event `B`. -/
theorem split3 {f : Θ → ℝ≥0∞} {G B : Set Θ} (mG : MeasurableSet G) (mB : MeasurableSet B) {v a b g η p : ℝ} (v0 : 0 ≤ v)
    (b0 : 0 ≤ b)
    (g0 : 0 ≤ g) (ga : g ≤ a) (η0 : 0 ≤ η) (p0 : 0 ≤ p) (hG : ∀ θ ∈ G, f θ ≤ ENNReal.ofReal ((a - g) * v))
    (hN : ∀ θ ∉ B, f θ ≤ ENNReal.ofReal (a * v)) (hB : ∀ θ, f θ ≤ ENNReal.ofReal (b * v)) (pG : ENNReal.ofReal p ≤ ν G)
    (pB : ν B ≤ ENNReal.ofReal η) : ∫⁻ θ, f θ ∂ν ≤ ENNReal.ofReal ((a + b * η - g * p) * v) := by
  have a0 : 0 ≤ a := g0.trans ga
  have pt : ∀ θ, f θ + G.indicator (fun _ => ENNReal.ofReal (g * v)) θ ≤
      ENNReal.ofReal (a * v) + B.indicator (fun _ => ENNReal.ofReal (b * v)) θ := fun θ => by
    by_cases h1 : θ ∈ G
    · rw [indicator_of_mem h1]
      refine le_trans ?_ le_self_add
      refine (add_le_add (hG θ h1) le_rfl).trans ?_
      rw [← ENNReal.ofReal_add (mul_nonneg (by linarith) v0) (mul_nonneg g0 v0)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    · rw [indicator_of_notMem h1, add_zero]
      by_cases h2 : θ ∈ B
      · rw [indicator_of_mem h2]; exact (hB θ).trans le_add_self
      · exact (hN θ h2).trans le_self_add
  have I := lintegral_mono (μ := ν) pt
  rw [lintegral_add_right _ (measurable_const.indicator mG), lintegral_add_left measurable_const, lintegral_indicator_const mG,
    lintegral_indicator_const mB, lintegral_const, measure_univ, mul_one] at I
  have I2 : ∫⁻ θ, f θ ∂ν + ENNReal.ofReal (g * v * p) ≤ ENNReal.ofReal (a * v + b * v * η) := by
    refine (add_le_add le_rfl ?_).trans (I.trans ?_)
    · rw [ENNReal.ofReal_mul (mul_nonneg g0 v0)]; exact mul_le_mul' le_rfl pG
    · rw [ENNReal.ofReal_add (mul_nonneg a0 v0) (by positivity), ENNReal.ofReal_mul (mul_nonneg b0 v0)]
      exact add_le_add le_rfl (mul_le_mul' le_rfl pB)
  refine (ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top I2).trans ?_
  rw [← ENNReal.ofReal_sub _ (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end general

section drift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν] {F : E × Θ → E} {W : E × Θ → ℝ}

/-- One step of the adjusted chain, seen in the weight. -/
theorem mix_le {a : ℝ≥0∞} (a1 : a ≤ 1) {v w u : ℝ} (hv : v ≤ u) (hw : w ≤ u) :
    a * ENNReal.ofReal w + (1 - a) * ENNReal.ofReal v ≤ ENNReal.ofReal u := by
  calc a * ENNReal.ofReal w + (1 - a) * ENNReal.ofReal v ≤ a * ENNReal.ofReal u + (1 - a) * ENNReal.ofReal u := by gcongr
    _ = ENNReal.ofReal u := by rw [← add_mul, add_tsub_cancel_of_le a1, one_mul]

/-- An accepted move that decreases the weight. -/
theorem mix_dec {a : ℝ≥0∞} (a1 : a ≤ 1) {α v w θ : ℝ} (α0 : 0 ≤ α) (α1 : α ≤ 1) (ha : ENNReal.ofReal α ≤ a) (v0 : 0 ≤ v)
    (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1)
    (hw : w ≤ θ * v) : a * ENNReal.ofReal w + (1 - a) * ENNReal.ofReal v ≤ ENNReal.ofReal ((1 - α * (1 - θ)) * v) := by
  have at' : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top a1
  obtain ⟨t, ht⟩ : ∃ t, t = a.toReal := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; exact ENNReal.toReal_nonneg
  have t1 : t ≤ 1 := by rw [ht]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
  have ea : a = ENNReal.ofReal t := by rw [ht, ENNReal.ofReal_toReal at']
  have αt : α ≤ t := by rw [ea] at ha; exact (ENNReal.ofReal_le_ofReal_iff t0).mp ha
  have e1 : (1 : ℝ≥0∞) - ENNReal.ofReal t = ENNReal.ofReal (1 - t) := by rw [ENNReal.ofReal_sub _ t0, ENNReal.ofReal_one]
  rw [ea, e1]
  calc ENNReal.ofReal t * ENNReal.ofReal w + ENNReal.ofReal (1 - t) * ENNReal.ofReal v ≤
        ENNReal.ofReal t * ENNReal.ofReal (θ * v) + ENNReal.ofReal (1 - t) * ENNReal.ofReal v := by gcongr
    _ = ENNReal.ofReal (t * (θ * v) + (1 - t) * v) := by
        rw [← ENNReal.ofReal_mul t0, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity)
          (mul_nonneg (by linarith) v0)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_right αt (mul_nonneg (by linarith : 0 ≤ 1 - θ) v0)
        linarith

/-- **A drift condition for the adjusted chain.** -/
theorem drift_ak (mF : Measurable F) (mW : Measurable W) {S lam δ C R₀ ζ η p q : ℝ} (S0 : 0 ≤ S) (l0 : 0 < lam) (δ0 : 0 ≤ δ)
    (C0 : 0 ≤ C)
    (ζ0 : 0 ≤ ζ) (η0 : 0 ≤ η) (p0 : 0 ≤ p) (path : ∀ x θ, ‖F (x, θ)‖ ≤ ‖x‖ + S)
    (far : ∀ x : E, R₀ ≤ ‖x‖ → ∃ G B : Set Θ, MeasurableSet G ∧ MeasurableSet B ∧ ENNReal.ofReal p ≤ ν G ∧ ν B ≤
      ENNReal.ofReal η ∧
      (∀ θ ∈ G, ‖F (x, θ)‖ ≤ ‖x‖ - δ ∧ W (x, θ) ≤ C) ∧ ∀ θ ∉ B, ‖F (x, θ)‖ ≤ ‖x‖ + ζ)
    (q0 : 0 ≤ q) (q1 : q < 1) (hq : exp (lam * ζ) + exp (lam * S) * η - exp (-C) * (1 - exp (-(lam * δ))) * p ≤ q) :
    Drift (ak ν mF mW) (wt lam) q (exp (lam * (R₀ + S))) := by
  refine ⟨meas_wt lam, one_le_wt l0.le, q0, q1, exp_pos _, fun x => ?_⟩
  rw [lint_ak mF mW (meas_wt lam).ennreal_ofReal]
  have w0 : 0 < wt lam x := exp_pos _
  have step : ∀ {t : ℝ} {θ : Θ}, ‖F (x, θ)‖ ≤ ‖x‖ + t → wt lam (F (x, θ)) ≤ exp (lam * t) * wt lam x := fun {t θ} ht => by
    simp only [wt]; rw [← exp_add]
    exact exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left ht l0.le; linarith)
  have grow : ∀ {t : ℝ}, 0 ≤ t → wt lam x ≤ exp (lam * t) * wt lam x := fun {t} ht =>
    le_mul_of_one_le_left w0.le (one_le_exp (by positivity))
  rcases lt_or_ge ‖x‖ R₀ with hx | hx
  · have : ∀ θ, acc W (x, θ) * ENNReal.ofReal (wt lam (F (x, θ))) + (1 - acc W (x, θ)) * ENNReal.ofReal (wt lam x) ≤
        ENNReal.ofReal (q * wt lam x + exp (lam * (R₀ + S))) := fun θ => by
      have h2 : 0 ≤ q * wt lam x := mul_nonneg q0 w0.le
      refine mix_le (acc_le_one _) ?_ ?_
      · have : wt lam x ≤ exp (lam * (R₀ + S)) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) l0.le)
        linarith
      · have : wt lam (F (x, θ)) ≤ exp (lam * (R₀ + S)) :=
          exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((path x θ).trans (by linarith)) l0.le)
        linarith
    refine (lintegral_mono this).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  · obtain ⟨G, B, mG, mB, pG, pB, hG, hB⟩ := far x hx
    have e1 : exp (-(lam * δ)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have e2 : exp (-C) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr C0)
    have e3 : 1 ≤ exp (lam * ζ) := one_le_exp (by positivity)
    have g0 : 0 ≤ exp (-C) * (1 - exp (-(lam * δ))) := mul_nonneg (exp_pos _).le (by linarith)
    have g1 : exp (-C) * (1 - exp (-(lam * δ))) ≤ 1 := mul_le_one₀ e2 (by linarith) (by linarith [exp_pos (-(lam * δ))])
    refine (split3 mG mB (a := exp (lam * ζ)) (b := exp (lam * S)) (g := exp (-C) * (1 - exp (-(lam * δ))))
      w0.le (exp_pos _).le g0
      (g1.trans e3) η0 p0 (fun θ hθ => ?_) (fun θ hθ => ?_) (fun θ => ?_) pG pB).trans ?_
    · obtain ⟨h1, h2⟩ := hG θ hθ
      refine (mix_dec (acc_le_one _) (exp_pos _).le e2 (acc_low C0 h2) w0.le (exp_pos (-(lam * δ))).le e1 ?_).trans ?_
      · have := step (t := -δ) (θ := θ) (by linarith)
        rwa [show lam * -δ = -(lam * δ) by ring] at this
      · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) w0.le)
    · exact mix_le (acc_le_one _) (grow ζ0) (step (hB θ hθ))
    · exact mix_le (acc_le_one _) (grow S0) (step (path x θ))
    · refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_right hq w0.le
      have := exp_pos (lam * (R₀ + S))
      linarith

end drift

end RTS.KergAcc
