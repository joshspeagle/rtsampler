import RTS.Cost.Subsampling.SequentialSubsampling

/-!
# Lower bounds for sequential subsampling with a general oracle (paper: `thm:floor`(i) and `thm:price`)

`Informed`: an oracle whose answers carry at most the information `I` per datum-gradient about the parameter in the direction
`δ`. `cramer_rao`: a fixed parameter. `bayes`: a random parameter, which also covers equivariant samplers. `bayes_stopping`:
stopping times without a bound. `Informed.map`: functions of the answers. `Informed.batch`: batches whose size is chosen as the
run goes. -/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace RTS.CostOracle

open CostSequential
open Oracle (integral_of_lintegral lawOf chi ratio shift_start ratio_facts measurable_ratio mean_mp lintegral_lawOf)

variable {V Z A Q W : Type*} [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Q] [MeasurableSpace W]

section General

variable [AddCommGroup V] [Module ℝ V] [MeasurableSpace V]

/-- An oracle with information at most `I` per datum-gradient in the direction `δ`. `G θ q z` is the answer to the question `q`
at the parameter `θ` for the draw `z`, `Λ t θ q z` is the likelihood ratio of the parameters `θ + t δ` and `θ`, and `b q` is the
cost. -/
structure Informed (ν : Measure Z) (G : V → Q → Z → A) (δ : V) (Λ : ℝ → V → Q → Z → ℝ) (b : Q → ℝ) (I : ℝ) : Prop where
  mG : Measurable fun p : (V × Q) × Z => G p.1.1 p.1.2 p.2
  mΛ : ∀ t, Measurable fun p : (V × Q) × Z => Λ t p.1.1 p.1.2 p.2
  nn : ∀ t θ q z, 0 ≤ Λ t θ q z
  mb : Measurable b
  b0 : ∀ q, 0 ≤ b q
  law : ∀ t θ q (F : A → ℝ≥0∞), Measurable F →
    ∫⁻ z, F (G (θ + t • δ) q z) ∂ν = ∫⁻ z, F (G θ q z) * ENNReal.ofReal (Λ t θ q z) ∂ν
  info : ∃ κ : ℝ → ℝ, Tendsto (fun t => κ t / t ^ 2) (𝓝[≠] 0) (𝓝 I) ∧ ∀ᶠ t in 𝓝[≠] (0:ℝ), 0 ≤ κ t ∧
    ∀ θ q, ∫⁻ z, ENNReal.ofReal (Λ t θ q z ^ 2) ∂ν ≤ ENNReal.ofReal (exp (κ t * b q))

variable {ν : Measure Z} [IsProbabilityMeasure ν] {G : V → Q → Z → A} {δ : V} {Λ : ℝ → V → Q → Z → ℝ} {b : Q → ℝ} {I : ℝ}

theorem Informed.g (H : Informed ν G δ Λ b I) (θ : V) : Measurable fun p : Q × Z => G θ p.1 p.2 :=
  H.mG.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

theorem Informed.l (H : Informed ν G δ Λ b I) (t : ℝ) (θ : V) : Measurable fun p : Q × Z => Λ t θ p.1 p.2 :=
  (H.mΛ t).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

/-- The bound for a parameter `Θ w` that may depend on the start `w`, with a weight `r t` on the start. -/
theorem information (H : Informed ν G δ Λ b I) {μ : Measure W} [IsProbabilityMeasure μ] {Θ : W → V} (mΘ : Measurable Θ)
    {rule : ℕ → W × (ℕ → A) → Q} (mr : ∀ k, Measurable (rule k)) (a₀ : A) (n : ℕ) {B : ℝ}
    (hB : ∀ w ζ, used rule (G (Θ w)) a₀ b n w ζ ≤ B) {r : ℝ → W → ℝ} (ms : ∀ t, Measurable (r t)) (r0 : ∀ t w, 0 ≤ r t w)
    (hr : ∀ᶠ t in 𝓝[≠] (0:ℝ), MemLp (r t) 2 μ ∧ ∫ w, r t w ∂μ = 1) {I₀ : ℝ}
    (hI : Tendsto (fun t => (∫ w, r t w ^ 2 ∂μ - 1) / t ^ 2) (𝓝[≠] 0) (𝓝 I₀))
    {T : W × (ℕ → Z) → ℝ} (hT : MemLp T 2 (μ.prod (draws ν))) {d : ℝ}
    (hd : Tendsto (fun t => (∫ ω, T ω * (r t ω.1 * lr rule (G (Θ ω.1)) a₀ (Λ t (Θ ω.1)) n ω.1 ω.2) ∂μ.prod (draws ν) -
      ∫ ω, T ω ∂μ.prod (draws ν)) / t) (𝓝[≠] 0) (𝓝 d)) :
    d ^ 2 ≤ Var[T; μ.prod (draws ν)] * (I₀ + I * ∫ ω : W × (ℕ → Z), used rule (G (Θ ω.1)) a₀ b n ω.1 ω.2 ∂μ.prod (draws ν)) := by
  obtain ⟨κ, hκ, hE⟩ := H.info
  have mN : Measurable fun ω : W × (ℕ → Z) => used rule (G (Θ ω.1)) a₀ b n ω.1 ω.2 :=
    measurable_used H.mG H.mb mr (mΘ.comp measurable_fst) measurable_fst n fun j _ => by fun_prop
  have mL : ∀ t, Measurable fun ω : W × (ℕ → Z) => lr rule (G (Θ ω.1)) a₀ (Λ t (Θ ω.1)) n ω.1 ω.2 := fun t =>
    measurable_lr H.mG (H.mΛ t) mr (mΘ.comp measurable_fst) measurable_fst n fun j _ => by fun_prop
  have N0 : ∀ ω : W × (ℕ → Z), 0 ≤ used rule (G (Θ ω.1)) a₀ b n ω.1 ω.2 := fun ω => used_nonneg H.b0 _ _ _
  refine gain (B := B) mN N0 (fun ω => hB _ _) hκ hI ?_ hT hd
  filter_upwards [hE, hr] with t ⟨h0, h1⟩ ⟨h2, h3⟩
  have m1 : Measurable fun ω : W × (ℕ → Z) => r t ω.1 * lr rule (G (Θ ω.1)) a₀ (Λ t (Θ ω.1)) n ω.1 ω.2 :=
    ((ms t).comp measurable_fst).mul (mL t)
  have m2 : Measurable fun ω : W × (ℕ → Z) => (r t ω.1 * lr rule (G (Θ ω.1)) a₀ (Λ t (Θ ω.1)) n ω.1 ω.2) ^ 2 *
      exp (-(κ t * used rule (G (Θ ω.1)) a₀ b n ω.1 ω.2)) := (m1.pow_const 2).mul (measurable_exp.comp (mN.const_mul _).neg)
  have L0 : ∀ ω : W × (ℕ → Z), 0 ≤ r t ω.1 * lr rule (G (Θ ω.1)) a₀ (Λ t (Θ ω.1)) n ω.1 ω.2 := fun ω =>
    mul_nonneg (r0 _ _) (lr_nonneg (H.nn t _) _ _ _)
  have X0 : ∀ ω : W × (ℕ → Z), 0 ≤ (r t ω.1 * lr rule (G (Θ ω.1)) a₀ (Λ t (Θ ω.1)) n ω.1 ω.2) ^ 2 *
      exp (-(κ t * used rule (G (Θ ω.1)) a₀ b n ω.1 ω.2)) := fun ω => by positivity
  -- the discounted second moment
  have a1 : ∫⁻ ω : W × (ℕ → Z), ENNReal.ofReal ((r t ω.1 * lr rule (G (Θ ω.1)) a₀ (Λ t (Θ ω.1)) n ω.1 ω.2) ^ 2 *
      exp (-(κ t * used rule (G (Θ ω.1)) a₀ b n ω.1 ω.2))) ∂μ.prod (draws ν) ≤ ENNReal.ofReal (∫ w, r t w ^ 2 ∂μ) := by
    rw [lintegral_prod _ m2.ennreal_ofReal.aemeasurable, ofReal_integral_eq_lintegral_ofReal h2.integrable_sq
      (.of_forall fun w => sq_nonneg _)]
    refine lintegral_mono fun w => ?_
    have e : ∀ ζ : ℕ → Z, ENNReal.ofReal ((r t w * lr rule (G (Θ w)) a₀ (Λ t (Θ w)) n w ζ) ^ 2 *
        exp (-(κ t * used rule (G (Θ w)) a₀ b n w ζ))) =
        ENNReal.ofReal (r t w ^ 2) * ENNReal.ofReal (lr rule (G (Θ w)) a₀ (Λ t (Θ w)) n w ζ ^ 2 *
            exp (-(κ t * used rule (G (Θ w)) a₀ b n w ζ))) :=
      fun ζ => by rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow, mul_assoc]
    simp only [e]
    have m3 : Measurable fun ζ : ℕ → Z => ENNReal.ofReal (lr rule (G (Θ w)) a₀ (Λ t (Θ w)) n w ζ ^ 2 *
        exp (-(κ t * used rule (G (Θ w)) a₀ b n w ζ))) :=
      ((((mL t).comp measurable_prodMk_left).pow_const 2).mul
        (measurable_exp.comp ((mN.comp measurable_prodMk_left).const_mul _).neg)).ennreal_ofReal
    rw [lintegral_const_mul _ m3]
    refine (mul_le_mul_right (discounted (H.g _) (H.l t _) H.mb mr (h1 _) w n) _).trans (le_of_eq (mul_one _))
  have iX : Integrable (fun ω : W × (ℕ → Z) => (r t ω.1 * lr rule (G (Θ ω.1)) a₀ (Λ t (Θ ω.1)) n ω.1 ω.2) ^ 2 *
      exp (-(κ t * used rule (G (Θ ω.1)) a₀ b n ω.1 ω.2))) (μ.prod (draws ν)) := by
    refine ⟨m2.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall X0)]
    exact a1.trans_lt ENNReal.ofReal_lt_top
  refine ⟨h0, ?_, ?_, ?_⟩
  · refine (memLp_two_iff_integrable_sq m1.aestronglyMeasurable).mpr ((iX.mul_const (exp (κ t * B))).mono'
      (m1.pow_const 2).aestronglyMeasurable (.of_forall fun ω => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_assoc, ← exp_add]
    refine le_mul_of_one_le_right (sq_nonneg _) (one_le_exp ?_)
    linarith [mul_le_mul_of_nonneg_left (hB ω.1 ω.2) h0]
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall L0) m1.aestronglyMeasurable,
        lintegral_prod _ m1.ennreal_ofReal.aemeasurable]
    have e : ∀ w, ∫⁻ ζ, ENNReal.ofReal (r t w * lr rule (G (Θ w)) a₀ (Λ t (Θ w)) n w ζ) ∂draws ν = ENNReal.ofReal (r t w) :=
        fun w => by
      simp only [ENNReal.ofReal_mul (r0 t w)]
      have m4 : Measurable fun ζ : ℕ → Z => ENNReal.ofReal (lr rule (G (Θ w)) a₀ (Λ t (Θ w)) n w ζ) :=
        ((mL t).comp measurable_prodMk_left).ennreal_ofReal
      rw [lintegral_const_mul _ m4, lintegral_lr (H.g _) (H.g _) (H.l t _) (H.nn t _) mr (H.law t _), mul_one]
    simp only [e]
    rw [← integral_eq_lintegral_of_nonneg_ae (.of_forall (r0 t)) (ms t).aestronglyMeasurable, h3]
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall X0) m2.aestronglyMeasurable]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top a1).trans (le_of_eq ?_)
    rw [ENNReal.toReal_ofReal (integral_nonneg fun w => sq_nonneg _)]; ring

/-- Change of measure for the pair of the start and the answers. -/
theorem change_joint (H : Informed ν G δ Λ b I) {μ : Measure W} [IsProbabilityMeasure μ] {Θ : W → V} (mΘ : Measurable Θ)
    [MeasurableAdd V] {rule : ℕ → W × (ℕ → A) → Q} (mr : ∀ k, Measurable (rule k)) (a₀ : A) (n : ℕ) (t : ℝ)
    {F : W × (ℕ → A) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω : W × (ℕ → Z), F (ω.1, run rule (G (Θ ω.1 + t • δ)) a₀ ω.1 ω.2 n) ∂μ.prod (draws ν) =
      ∫⁻ ω : W × (ℕ → Z), F (ω.1, run rule (G (Θ ω.1)) a₀ ω.1 ω.2 n) *
        ENNReal.ofReal (lr rule (G (Θ ω.1)) a₀ (Λ t (Θ ω.1)) n ω.1 ω.2) ∂μ.prod (draws ν) := by
  have mΘ' : Measurable fun w => Θ w + t • δ := by
    have : (fun w => Θ w + t • δ) = fun w => t • δ + Θ w := by funext w; exact add_comm _ _
    rw [this]; exact mΘ.const_add _
  have m0 : Measurable fun ω : W × (ℕ → Z) => (ω.1, run rule (G (Θ ω.1)) a₀ ω.1 ω.2 n) :=
    measurable_fst.prodMk (measurable_run H.mG mr (mΘ.comp measurable_fst) measurable_fst n fun j _ => by fun_prop)
  have m1 : Measurable fun ω : W × (ℕ → Z) => (ω.1, run rule (G (Θ ω.1 + t • δ)) a₀ ω.1 ω.2 n) :=
    measurable_fst.prodMk (measurable_run (θ := fun ω : W × (ℕ → Z) => Θ ω.1 +
        t • δ) H.mG mr (mΘ'.comp measurable_fst) measurable_fst n
      fun j _ => by fun_prop)
  have mL : Measurable fun ω : W × (ℕ → Z) => lr rule (G (Θ ω.1)) a₀ (Λ t (Θ ω.1)) n ω.1 ω.2 :=
    measurable_lr H.mG (H.mΛ t) mr (mΘ.comp measurable_fst) measurable_fst n fun j _ => by fun_prop
  refine (lintegral_prod _ (hF.comp m1).aemeasurable).trans (Eq.trans ?_
    (lintegral_prod _ ((hF.comp m0).mul mL.ennreal_ofReal).aemeasurable).symm)
  exact lintegral_congr fun w => change (a₀ := a₀) (H.g (Θ w)) (H.g (Θ w + t • δ)) (H.l t (Θ w))
      (H.nn t (Θ w)) mr (H.law t (Θ w)) w n
    (F := fun a => F (w, a)) (hF.comp (measurable_const.prodMk measurable_id))

/-- **A fixed parameter**: a start that does not depend on the parameter `θ`. `T` is any statistic of the start, the auxiliary
randomness and the answers, and `d` is the derivative of its mean along `δ`. -/
theorem cramer_rao (H : Informed ν G δ Λ b I) [MeasurableAdd V] {μ : Measure W} [IsProbabilityMeasure μ] (θ : V)
    {rule : ℕ → W × (ℕ → A) → Q} (mr : ∀ k, Measurable (rule k)) (a₀ : A) (n : ℕ) {B : ℝ}
    (hB : ∀ w ζ, used rule (G θ) a₀ b n w ζ ≤ B) {T : W × (ℕ → A) → ℝ} (mT : Measurable T)
    (hT : MemLp (fun ω : W × (ℕ → Z) => T (ω.1, run rule (G θ) a₀ ω.1 ω.2 n)) 2 (μ.prod (draws ν))) {d : ℝ}
    (hd : HasDerivAt (fun u : ℝ => ∫ ω : W × (ℕ → Z), T (ω.1, run rule (G (θ + u • δ)) a₀ ω.1 ω.2 n) ∂μ.prod (draws ν)) d 0) :
    d ^ 2 ≤ Var[fun ω : W × (ℕ → Z) => T (ω.1, run rule (G θ) a₀ ω.1 ω.2 n); μ.prod (draws ν)] *
      (I * ∫ ω : W × (ℕ → Z), used rule (G θ) a₀ b n ω.1 ω.2 ∂μ.prod (draws ν)) := by
  have key : ∀ t : ℝ, ∫ ω : W × (ℕ → Z), T (ω.1, run rule (G (θ + t • δ)) a₀ ω.1 ω.2 n) ∂μ.prod (draws ν) =
      ∫ ω : W × (ℕ → Z), T (ω.1, run rule (G θ) a₀ ω.1 ω.2 n) * lr rule (G θ) a₀ (Λ t θ) n ω.1 ω.2 ∂μ.prod (draws ν) := fun t =>
          by
    refine integral_of_lintegral ?_ ?_ (fun ω => lr_nonneg (H.nn t _) _ _ _) ?_
      (fun F hF => change_joint H (Θ := fun _ => θ) measurable_const mr a₀ n t hF) mT
    · exact measurable_fst.prodMk (measurable_run (θ := fun _ : W × (ℕ → Z) => θ +
          t • δ) H.mG mr measurable_const measurable_fst n
        fun j _ => by fun_prop)
    · exact measurable_fst.prodMk (measurable_run (θ := fun _ : W × (ℕ → Z) => θ) H.mG mr measurable_const measurable_fst n
        fun j _ => by fun_prop)
    · exact measurable_lr (θ := fun _ : W × (ℕ → Z) => θ) H.mG (H.mΛ t) mr measurable_const measurable_fst n fun j _ =>
          by fun_prop
  have := information H (μ := μ) (Θ := fun _ => θ) measurable_const mr a₀ n hB (r := fun _ _ => 1) (fun _ => measurable_const)
    (fun _ _ => zero_le_one) (.of_forall fun _ => ⟨memLp_const 1, by simp⟩) (I₀ := 0) (by simp) hT (d := d) (by
      refine (hasDerivAt_iff_tendsto_slope_zero.mp hd).congr fun t => ?_
      simp only [zero_add, one_mul, zero_smul, add_zero, smul_eq_mul]
      rw [key t]; ring)
  rwa [zero_add] at this

/-- A sampler may use any function of the answers. -/
theorem Informed.map (H : Informed ν G δ Λ b I) {A' : Type*} [MeasurableSpace A'] {φ : Q × A → A'} (mφ : Measurable φ) :
    Informed ν (fun θ q z => φ (q, G θ q z)) δ Λ b I where
  mG := mφ.comp (measurable_fst.snd.prodMk H.mG)
  mΛ := H.mΛ
  nn := H.nn
  mb := H.mb
  b0 := H.b0
  law t θ q F hF := H.law t θ q (fun a => F (φ (q, a))) (hF.comp (mφ.comp (measurable_const.prodMk measurable_id)))
  info := H.info

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Q] in
/-- The answers to the same question `q`, asked `m` times. -/
theorem run_const (q : Q) (g : Q → Z → A) (a₀ : A) (w : W) (ζ : ℕ → Z) (m j : ℕ) :
    run (fun _ (_ : W × (ℕ → A)) => q) g a₀ w ζ m j = if j < m then g q (ζ j) else a₀ := by
  induction m with
  | zero => simp [run]
  | succ m ih =>
    rw [run_succ]
    by_cases h : j = m
    · subst h; simp
    · rw [Function.update_of_ne h, ih]
      have : j < m + 1 ↔ j < m := by omega
      simp only [this]

/-- Batches: the question `(q, m)` returns `m` independent answers to `q` and costs `m` times as much. The size `m` may be zero,
so a sampler can stop, and it may depend on the past, because the sampler chooses the pair `(q, m)`. -/
theorem Informed.batch (H : Informed ν G δ Λ b I) (a₀ : A) :
    Informed (draws ν) (fun θ (q : Q × ℕ) ζ => run (fun _ (_ : Unit × (ℕ → A)) => q.1) (G θ) a₀ () ζ q.2) δ
      (fun t θ q ζ => lr (fun _ (_ : Unit × (ℕ → A)) => q.1) (G θ) a₀ (Λ t θ) q.2 () ζ) (fun q => q.2 * b q.1) I where
  mG := by
    have : ∀ m : ℕ, Measurable fun p : (V × Q) × (ℕ → Z) => run (fun _ (_ : Unit × (ℕ → A)) => p.1.2) (G p.1.1) a₀ () p.2 m :=
        fun m => by
      refine measurable_pi_iff.mpr fun j => ?_
      simp only [run_const]
      split_ifs with h
      · exact H.mG.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
      · exact measurable_const
    exact (measurable_from_prod_countable_left (f := fun p : ((V × Q) × (ℕ → Z)) × ℕ =>
      run (fun _ (_ : Unit × (ℕ → A)) => p.1.1.2) (G p.1.1.1) a₀ () p.1.2 p.2) this).comp
      (((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd).prodMk measurable_fst.snd.snd)
  mΛ t := by
    have : ∀ m : ℕ, Measurable fun p : (V × Q) × (ℕ → Z) => lr (fun _ (_ : Unit × (ℕ → A)) => p.1.2)
        (G p.1.1) a₀ (Λ t p.1.1) m () p.2 := fun m => by
      unfold lr
      exact Finset.measurable_fun_prod _ fun k _ =>
          (H.mΛ t).comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
    exact (measurable_from_prod_countable_left (f := fun p : ((V × Q) × (ℕ → Z)) × ℕ =>
      lr (fun _ (_ : Unit × (ℕ → A)) => p.1.1.2) (G p.1.1.1) a₀ (Λ t p.1.1.1) p.2 () p.1.2) this).comp
      (((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd).prodMk measurable_fst.snd.snd)
  nn t θ q ζ := lr_nonneg (H.nn t θ) _ _ _
  mb := (measurable_from_nat.comp measurable_snd).mul (H.mb.comp measurable_fst)
  b0 q := mul_nonneg (Nat.cast_nonneg _) (H.b0 _)
  law t θ q F hF := change (H.g _) (H.g _) (H.l t _) (H.nn t _) (fun _ => measurable_const) (H.law t _) () q.2 hF
  info := by
    obtain ⟨κ, h1, h2⟩ := H.info
    refine ⟨κ, h1, h2.mono fun t ⟨h0, h⟩ => ⟨h0, fun θ q => ?_⟩⟩
    have d := discounted (rule := fun _ (_ : Unit × (ℕ → A)) => q.1) (a₀ := a₀) (H.g θ)
        (H.l t θ) H.mb (fun _ => measurable_const) (h θ) () q.2
    have u : ∀ ζ : ℕ → Z, used (fun _ (_ : Unit × (ℕ → A)) => q.1) (G θ) a₀ b q.2 () ζ = q.2 * b q.1 := fun ζ => by
      simp [used]
    simp only [u] at d
    have e : ∀ ζ : ℕ → Z, ENNReal.ofReal (lr (fun _ (_ : Unit × (ℕ → A)) => q.1) (G θ) a₀ (Λ t θ) q.2 () ζ ^ 2) =
        ENNReal.ofReal (exp (κ t * (q.2 * b q.1))) *
          ENNReal.ofReal (lr (fun _ (_ : Unit × (ℕ → A)) => q.1) (G θ) a₀ (Λ t θ) q.2 () ζ ^ 2 *
              exp (-(κ t * (q.2 * b q.1)))) := fun ζ => by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, mul_comm (exp _), mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul_right d _).trans (le_of_eq (mul_one _))

end General

end RTS.CostOracle
