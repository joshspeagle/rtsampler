import RTS.Cost.Subsampling.GeneralOracleBound

/-!
# A random parameter, stopping times and long runs (paper: `thm:floor`(i) and `thm:price`)

The parameter `θ` has a positive density `p` with finite information `Ip` for shifts along `δ`. The sampler knows the start `w`
and the answers. For an equivariant sampler `θ` is the parameter relative to the start, and `p` is the law of that offset. -/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace RTS.CostBayes

open CostSequential CostOracle
open Oracle (integral_of_lintegral lawOf chi ratio shift_start ratio_facts measurable_ratio mean_mp lintegral_lawOf)

variable {V Z A Q W : Type*} [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Q] [MeasurableSpace W]

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Q] [MeasurableSpace W] in
/-- A run that ignores a part of the start. -/
theorem run_comap {W' : Type*} (f : W' → W) (rule : ℕ → W × (ℕ → A) → Q) (g : Q → Z → A) (a₀ : A) (w : W') (ζ : ℕ → Z) (n : ℕ) :
    run (fun k q => rule k (f q.1, q.2)) g a₀ w ζ n = run rule g a₀ (f w) ζ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, run_succ, ih]

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Q] [MeasurableSpace W] in
theorem used_comap {W' : Type*} (f : W' → W) (rule : ℕ → W × (ℕ → A) → Q) (g : Q → Z → A) (a₀ : A) (b : Q → ℝ) (w : W')
    (ζ : ℕ → Z)
    (n : ℕ) : used (fun k q => rule k (f q.1, q.2)) g a₀ b n w ζ = used rule g a₀ b n (f w) ζ := by
  unfold used; simp only [run_comap]

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasureSpace V] [BorelSpace V] [SecondCountableTopology V]
  [(volume : Measure V).IsAddRightInvariant] {p : V → ℝ} [IsProbabilityMeasure (lawOf p)]

omit [NormedSpace ℝ V] in
theorem shift_first (mp : Measurable p) (p0 : ∀ y, 0 < p y) (u : V) {Y : Type*} [MeasurableSpace Y] {μ : Measure W}
    [IsProbabilityMeasure μ]
    {R : Measure Y} [IsProbabilityMeasure R] {F : (V × W) × Y → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω : (V × W) × Y, F ((ω.1.1 + u, ω.1.2), ω.2) ∂((lawOf p).prod μ).prod R =
      ∫⁻ ω : (V × W) × Y, F ω * ENNReal.ofReal (ratio p u ω.1.1) ∂((lawOf p).prod μ).prod R := by
  have mr := (measurable_ratio mp u).ennreal_ofReal
  have g1 : Measurable fun ω : (V × W) × Y => F ((ω.1.1 + u, ω.1.2), ω.2) := hF.comp (by fun_prop)
  have g2 : Measurable fun ω : (V × W) × Y => F ω * ENNReal.ofReal (ratio p u ω.1.1) := hF.mul (mr.comp measurable_fst.fst)
  have k0 : Measurable fun q : V × W => ∫⁻ ζ, F (q, ζ) ∂R := hF.lintegral_prod_right'
  rw [lintegral_prod _ g1.aemeasurable, lintegral_prod _ g2.aemeasurable]
  have a1 : ∀ q : V × W, ∫⁻ ζ, F (q, ζ) * ENNReal.ofReal (ratio p u q.1) ∂R =
      (∫⁻ ζ, F (q, ζ) ∂R) * ENNReal.ofReal (ratio p u q.1) := fun q =>
    lintegral_mul_const _ (hF.comp (measurable_const.prodMk measurable_id))
  simp only [a1]
  have k1 : Measurable fun q : V × W => ∫⁻ ζ, F ((q.1 + u, q.2), ζ) ∂R :=
    k0.comp (by fun_prop : Measurable fun q : V × W => (q.1 + u, q.2))
  have k2 : Measurable fun q : V × W => (∫⁻ ζ, F (q, ζ) ∂R) * ENNReal.ofReal (ratio p u q.1) := k0.mul (mr.comp measurable_fst)
  rw [lintegral_prod _ k1.aemeasurable, lintegral_prod _ k2.aemeasurable]
  have a2 : ∀ y : V, ∫⁻ w, (∫⁻ ζ, F ((y, w), ζ) ∂R) * ENNReal.ofReal (ratio p u y) ∂μ =
      (∫⁻ w, ∫⁻ ζ, F ((y, w), ζ) ∂R ∂μ) * ENNReal.ofReal (ratio p u y) := fun y =>
    lintegral_mul_const _ (k0.comp (measurable_const.prodMk measurable_id))
  simp only [a2]
  exact shift_start mp p0 u (H := fun y => ∫⁻ w, ∫⁻ ζ, F ((y, w), ζ) ∂R ∂μ) k0.lintegral_prod_right'

variable {ν : Measure Z} [IsProbabilityMeasure ν] {G : V → Q → Z → A} {δ : V} {Λ : ℝ → V → Q → Z → ℝ} {b : Q → ℝ} {I : ℝ}

omit [SecondCountableTopology V] [(volume : Measure V).IsAddRightInvariant] [IsProbabilityMeasure (lawOf p)]
    [IsProbabilityMeasure ν]
  [BorelSpace V] in
theorem info_nonneg (H : Informed ν G δ Λ b I) : 0 ≤ I := by
  obtain ⟨κ, h1, h2⟩ := H.info
  exact ge_of_tendsto h1 (h2.mono fun t h => div_nonneg h.1 (sq_nonneg t))

/-- **A random parameter** with a fixed number of questions. The parameter is random with density `p`. The function `ψ` of the parameter changes by `c` per unit
shift along `δ`, and `T` is any estimate of `ψ` from the start and the answers. -/
theorem bayes (H : Informed ν G δ Λ b I) (mp : Measurable p) (p0 : ∀ y, 0 < p y) {Ip : ℝ} (hI0 : 0 ≤ Ip)
    (hI : Tendsto (fun t : ℝ => chi p (t • δ) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0) (𝓝 (ENNReal.ofReal Ip)))
    {μ : Measure W} [IsProbabilityMeasure μ] {rule : ℕ → W × (ℕ → A) → Q} (mr : ∀ k, Measurable (rule k)) (a₀ : A) (n : ℕ)
    {B : ℝ} (hB : ∀ θ w ζ, used rule (G θ) a₀ b n w ζ ≤ B) {ψ : V → ℝ} (mψ : Measurable ψ) {c : ℝ}
    (hψ : ∀ θ (t : ℝ), ψ (θ + t • δ) = ψ θ + t * c) {T : W × (ℕ → A) → ℝ} (mT : Measurable T)
    (h2 : MemLp (fun ω : (V × W) × (ℕ → Z) => T (ω.1.2, run rule (G ω.1.1) a₀ ω.1.2 ω.2 n) - ψ ω.1.1) 2
      (((lawOf p).prod μ).prod (draws ν))) :
    c ^ 2 ≤ Var[fun ω : (V × W) × (ℕ → Z) => T (ω.1.2, run rule (G ω.1.1) a₀ ω.1.2 ω.2 n) - ψ ω.1.1;
        ((lawOf p).prod μ).prod (draws ν)] *
      (Ip + I * ∫ ω : (V × W) × (ℕ → Z), used rule (G ω.1.1) a₀ b n ω.1.2 ω.2 ∂((lawOf p).prod μ).prod (draws ν)) := by
  let rule' : ℕ → (V × W) × (ℕ → A) → Q := fun k q => rule k (q.1.2, q.2)
  have mr' : ∀ k, Measurable (rule' k) := fun k => (mr k).comp (measurable_fst.snd.prodMk measurable_snd)
  have er : ∀ (g : Q → Z → A) (q : V × W) ζ, run rule' g a₀ q ζ n = run rule g a₀ q.2 ζ n := fun g q ζ =>
      run_comap Prod.snd rule g a₀ q ζ n
  have eu : ∀ (g : Q → Z → A) (q : V × W) ζ, used rule' g a₀ b n q ζ = used rule g a₀ b n q.2 ζ := fun g q ζ =>
    used_comap Prod.snd rule g a₀ b q ζ n
  have r0 : ∀ (t : ℝ) (q : V × W), 0 ≤ ratio p (-(t • δ)) q.1 := fun t q => (div_pos (p0 _) (p0 _)).le
  have ms : ∀ t : ℝ, Measurable fun q : V × W => ratio p (-(t • δ)) q.1 := fun t => (measurable_ratio mp _).comp measurable_fst
  have mp1 : MeasurePreserving (Prod.fst : V × W → V) ((lawOf p).prod μ) (lawOf p) := measurePreserving_fst
  -- small shifts have a finite chi-square distance
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 (-0)) := continuous_neg.tendsto 0
      rw [neg_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_ne_zero.mpr ht
  have hI' : Tendsto (fun t : ℝ => chi p (-(t • δ)) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0) (𝓝 (ENNReal.ofReal Ip)) := by
    refine (hI.comp hneg).congr fun t => ?_
    simp only [Function.comp_apply, neg_smul, neg_sq]
  have fin : ∀ᶠ t in 𝓝[≠] (0:ℝ), chi p (-(t • δ)) ≠ ∞ := by
    filter_upwards [hI'.eventually (gt_mem_nhds ENNReal.ofReal_lt_top), self_mem_nhdsWithin] with t ht t0 h
    rw [h, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at ht
    exact lt_irrefl _ ht
  have R : ∀ t : ℝ, chi p (-(t • δ)) ≠ ∞ → MemLp (fun q : V × W => ratio p (-(t • δ)) q.1) 2 ((lawOf p).prod μ) ∧
      ∫ q : V × W, ratio p (-(t • δ)) q.1 ∂(lawOf p).prod μ = 1 ∧
      ∫ q : V × W, ratio p (-(t • δ)) q.1 ^ 2 ∂(lawOf p).prod μ - 1 = (chi p (-(t • δ))).toReal := fun t h => by
    obtain ⟨h1, h2, h3⟩ := ratio_facts mp p0 h
    refine ⟨h1.comp_measurePreserving mp1, ?_, ?_⟩
    · rw [← h2]; exact mean_mp mp1 (measurable_ratio mp _)
    · rw [← h3]; congr 1; exact mean_mp mp1 ((measurable_ratio mp _).pow_const 2)
  let S : (V × W) × (ℕ → A) → ℝ := fun q => T (q.1.2, q.2) - ψ q.1.1
  have mS : Measurable S := (mT.comp (measurable_fst.snd.prodMk measurable_snd)).sub (mψ.comp measurable_fst.fst)
  have key : ∀ t : ℝ, ∫ ω : (V × W) × (ℕ → Z), S (ω.1, run rule' (G ω.1.1) a₀ ω.1 ω.2 n) *
      (ratio p (-(t • δ)) ω.1.1 * lr rule' (G ω.1.1) a₀ (Λ t ω.1.1) n ω.1 ω.2) ∂((lawOf p).prod μ).prod (draws ν) =
      ∫ ω : (V × W) × (ℕ → Z), S (ω.1, run rule' (G ω.1.1) a₀ ω.1 ω.2 n) ∂((lawOf p).prod μ).prod (draws ν) + t * c := fun t =>
          by
    have m0 : Measurable fun ω : (V × W) × (ℕ → Z) => (ω.1, run rule' (G ω.1.1) a₀ ω.1 ω.2 n) :=
      measurable_fst.prodMk (measurable_run H.mG mr' measurable_fst.fst measurable_fst n fun j _ => by fun_prop)
    have m1 : Measurable fun ω : (V × W) × (ℕ → Z) => (ω.1, run rule' (G (ω.1.1 + t • δ)) a₀ ω.1 ω.2 n) :=
      measurable_fst.prodMk (measurable_run (θ := fun ω : (V × W) × (ℕ → Z) => ω.1.1 + t • δ) H.mG mr'
        (measurable_fst.fst.add_const _) measurable_fst n fun j _ => by fun_prop)
    have mL : Measurable fun ω : (V × W) × (ℕ → Z) => lr rule' (G ω.1.1) a₀ (Λ t ω.1.1) n ω.1 ω.2 :=
      measurable_lr H.mG (H.mΛ t) mr' measurable_fst.fst measurable_fst n fun j _ => by fun_prop
    have mX : Measurable fun ω : (V × W) × (ℕ → Z) => (((ω.1.1 + -(t • δ), ω.1.2) : V × W), run rule (G ω.1.1) a₀ ω.1.2 ω.2 n) :=
      ((measurable_fst.fst.add_const _).prodMk measurable_fst.snd).prodMk
        (measurable_run H.mG mr measurable_fst.fst measurable_fst.snd n fun j _ => by fun_prop)
    have := integral_of_lintegral (P := ((lawOf p).prod μ).prod (draws ν)) mX m0
      (L := fun ω => ratio p (-(t • δ)) ω.1.1 * lr rule' (G ω.1.1) a₀ (Λ t ω.1.1) n ω.1 ω.2)
      (fun ω => mul_nonneg (r0 t ω.1) (lr_nonneg (H.nn t _) _ _ _)) (((ms t).comp measurable_fst).mul mL) (fun F hF => ?_) mS
    · rw [← this]
      have e : ∀ ω : (V × W) × (ℕ → Z), S (((ω.1.1 + -(t • δ), ω.1.2) : V × W), run rule (G ω.1.1) a₀ ω.1.2 ω.2 n) =
          (T (ω.1.2, run rule (G ω.1.1) a₀ ω.1.2 ω.2 n) - ψ ω.1.1) + t * c := fun ω => by
        have := hψ (ω.1.1 + -(t • δ)) t
        rw [neg_add_cancel_right] at this
        simp only [S]; linarith
      simp only [e]
      rw [integral_add (h2.integrable one_le_two) (integrable_const _)]
      simp only [S, er]
      simp
    · have b1 := shift_first (μ := μ) (R := draws ν) mp p0 (-(t • δ)) (hF.comp m1)
      have b2 := change_joint H (μ := (lawOf p).prod μ) (Θ := Prod.fst) measurable_fst mr' a₀ n t
        (F := fun q => F q * ENNReal.ofReal (ratio p (-(t • δ)) q.1.1)) (hF.mul ((ms t).comp measurable_fst).ennreal_ofReal)
      simp only [Function.comp_def, neg_add_cancel_right, er] at b1 b2 ⊢
      refine b1.trans (b2.trans (lintegral_congr fun ω => ?_))
      rw [ENNReal.ofReal_mul (r0 t ω.1), mul_assoc]
  have hS : (fun ω : (V × W) × (ℕ → Z) => S (ω.1, run rule' (G ω.1.1) a₀ ω.1 ω.2 n)) =
      fun ω => T (ω.1.2, run rule (G ω.1.1) a₀ ω.1.2 ω.2 n) - ψ ω.1.1 := by funext ω; simp only [S, er]
  have fin2 := information H (μ := (lawOf p).prod μ) (Θ := Prod.fst) measurable_fst mr' a₀ n (B := B)
    (fun q ζ => by rw [eu]; exact hB _ _ _) (r := fun t q => ratio p (-(t • δ)) q.1) ms r0 (fin.mono fun t h =>
        ⟨(R t h).1, (R t h).2.1⟩)
    (I₀ := Ip) ?_ (T := fun ω => S (ω.1, run rule' (G ω.1.1) a₀ ω.1 ω.2 n)) (by rw [hS]; exact h2) (d := c) ?_
  · rw [hS] at fin2
    simpa only [eu] using fin2
  · have := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hI'
    rw [ENNReal.toReal_ofReal hI0] at this
    refine this.congr' ?_
    filter_upwards [fin] with t ht
    rw [(R t ht).2.2, Function.comp_apply, ENNReal.toReal_div, ENNReal.toReal_ofReal (sq_nonneg t)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t t0
    have t0 : t ≠ 0 := t0
    rw [key t, add_sub_cancel_left, mul_div_cancel_left₀ _ t0]

/-- The same bound for the mean squared error. -/
theorem bayes_mse (H : Informed ν G δ Λ b I) (mp : Measurable p) (p0 : ∀ y, 0 < p y) {Ip : ℝ} (hI0 : 0 ≤ Ip)
    (hI : Tendsto (fun t : ℝ => chi p (t • δ) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0) (𝓝 (ENNReal.ofReal Ip)))
    {μ : Measure W} [IsProbabilityMeasure μ] {rule : ℕ → W × (ℕ → A) → Q} (mr : ∀ k, Measurable (rule k)) (a₀ : A) (n : ℕ)
    {B : ℝ} (hB : ∀ θ w ζ, used rule (G θ) a₀ b n w ζ ≤ B) {ψ : V → ℝ} (mψ : Measurable ψ) {c : ℝ}
    (hψ : ∀ θ (t : ℝ), ψ (θ + t • δ) = ψ θ + t * c) {T : W × (ℕ → A) → ℝ} (mT : Measurable T)
    (h2 : MemLp (fun ω : (V × W) × (ℕ → Z) => T (ω.1.2, run rule (G ω.1.1) a₀ ω.1.2 ω.2 n) - ψ ω.1.1) 2
      (((lawOf p).prod μ).prod (draws ν))) :
    c ^ 2 ≤ (∫ ω : (V × W) × (ℕ → Z), (T (ω.1.2, run rule (G ω.1.1) a₀ ω.1.2 ω.2 n) -
        ψ ω.1.1) ^ 2 ∂((lawOf p).prod μ).prod (draws ν)) *
      (Ip + I * ∫ ω : (V × W) × (ℕ → Z), used rule (G ω.1.1) a₀ b n ω.1.2 ω.2 ∂((lawOf p).prod μ).prod (draws ν)) := by
  refine (bayes H mp p0 hI0 hI mr a₀ n hB mψ hψ mT h2).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [variance_eq_sub h2]
    simp only [Pi.pow_apply]
    linarith [sq_nonneg (∫ ω : (V × W) × (ℕ → Z), (T (ω.1.2, run rule (G ω.1.1) a₀ ω.1.2 ω.2 n) - ψ ω.1.1)
      ∂((lawOf p).prod μ).prod (draws ν))]
  · exact add_nonneg hI0 (mul_nonneg (info_nonneg H) (integral_nonneg fun ω => used_nonneg H.b0 _ _ _))

/-- **Stopping times without a bound.** `st n` is the event that the run has stopped after `n` questions,
which the sampler decides from its start and its answers. `S` is the final estimate, computed by `T n` when the run has stopped
after `n` questions. The expected cost is at most `N`. The bound for each `n` is a separate application of `bayes_mse`, so the
questions `rule n` may depend on `n`. The cost of the first `n` questions of `rule n` is at most `B n`, but neither the number of
questions nor the cost of the whole run needs a bound: a run whose questions have no bound can be cut in a different way for each `n`. -/
theorem bayes_stopping (H : Informed ν G δ Λ b I) (mp : Measurable p) (p0 : ∀ y, 0 < p y) {Ip : ℝ} (hI0 : 0 ≤ Ip)
    (hI : Tendsto (fun t : ℝ => chi p (t • δ) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0) (𝓝 (ENNReal.ofReal Ip)))
    {μ : Measure W} [IsProbabilityMeasure μ] {rule : ℕ → ℕ → W × (ℕ → A) → Q} (mr : ∀ n k, Measurable (rule n k)) (a₀ : A) {B : ℕ → ℝ}
    (hB : ∀ n θ w ζ, used (rule n) (G θ) a₀ b n w ζ ≤ B n) {ψ : V → ℝ} (mψ : Measurable ψ) {c : ℝ}
    (hψ : ∀ θ (t : ℝ), ψ (θ + t • δ) = ψ θ + t * c) (h2ψ : MemLp ψ 2 (lawOf p)) {st : ℕ → Set (W × (ℕ → A))} (mst : ∀ n, MeasurableSet (st n)) {T : ℕ → W × (ℕ → A) → ℝ}
    (mT : ∀ n, Measurable (T n)) {S : (V × W) × (ℕ → Z) → ℝ}
    (hS : ∀ n (ω : (V × W) × (ℕ → Z)), (ω.1.2, run (rule n) (G ω.1.1) a₀ ω.1.2 ω.2 n) ∈ st n →
      T n (ω.1.2, run (rule n) (G ω.1.1) a₀ ω.1.2 ω.2 n) = S ω)
    (stop : ∀ᵐ ω : (V × W) × (ℕ → Z) ∂((lawOf p).prod μ).prod (draws ν), ∀ᶠ n in atTop,
      (ω.1.2, run (rule n) (G ω.1.1) a₀ ω.1.2 ω.2 n) ∈ st n)
    (h2 : MemLp (fun ω : (V × W) × (ℕ → Z) => S ω - ψ ω.1.1) 2 (((lawOf p).prod μ).prod (draws ν))) {N : ℝ}
    (hN : ∀ n, ∫ ω : (V × W) × (ℕ → Z), used (rule n) (G ω.1.1) a₀ b n ω.1.2 ω.2 ∂((lawOf p).prod μ).prod (draws ν) ≤ N) :
    c ^ 2 ≤ (∫ ω : (V × W) × (ℕ → Z), (S ω - ψ ω.1.1) ^ 2 ∂((lawOf p).prod μ).prod (draws ν)) * (Ip + I * N) := by
  classical
  have mp1 : MeasurePreserving (fun ω : (V × W) × (ℕ → Z) => ω.1.1) (((lawOf p).prod μ).prod (draws ν)) (lawOf p) :=
    measurePreserving_fst.comp measurePreserving_fst
  have hψ2 : MemLp (fun ω : (V × W) × (ℕ → Z) => ψ ω.1.1) 2 (((lawOf p).prod μ).prod (draws ν)) := h2ψ.comp_measurePreserving mp1
  have m0 : ∀ n, Measurable fun ω : (V × W) × (ℕ → Z) => (ω.1.2, run (rule n) (G ω.1.1) a₀ ω.1.2 ω.2 n) := fun n =>
    measurable_fst.snd.prodMk (measurable_run H.mG (mr n) measurable_fst.fst measurable_fst.snd n fun j _ => by fun_prop)
  let T' : ℕ → W × (ℕ → A) → ℝ := fun n => (st n).indicator (T n)
  have mT' : ∀ n, Measurable (T' n) := fun n => (mT n).indicator (mst n)
  let X : ℕ → (V × W) × (ℕ → Z) → ℝ := fun n ω => T' n (ω.1.2, run (rule n) (G ω.1.1) a₀ ω.1.2 ω.2 n) - ψ ω.1.1
  have mX : ∀ n, Measurable (X n) := fun n => ((mT' n).comp (m0 n)).sub (mψ.comp measurable_fst.fst)
  have cases : ∀ n ω, X n ω = S ω - ψ ω.1.1 ∨ X n ω = -ψ ω.1.1 := fun n ω => by
    by_cases h : (ω.1.2, run (rule n) (G ω.1.1) a₀ ω.1.2 ω.2 n) ∈ st n
    · left; simp only [X, T', Set.indicator_of_mem h, hS n ω h]
    · right; simp only [X, T', Set.indicator_of_notMem h, zero_sub]
  have bd : ∀ n ω, X n ω ^ 2 ≤ (S ω - ψ ω.1.1) ^ 2 + ψ ω.1.1 ^ 2 := fun n ω => by
    rcases cases n ω with h | h <;> rw [h]
    · linarith [sq_nonneg (ψ ω.1.1)]
    · rw [neg_sq]; linarith [sq_nonneg (S ω - ψ ω.1.1)]
  have iD : Integrable (fun ω : (V × W) × (ℕ → Z) => (S ω - ψ ω.1.1) ^ 2 + ψ ω.1.1 ^ 2) (((lawOf p).prod μ).prod (draws ν)) :=
    h2.integrable_sq.add hψ2.integrable_sq
  have LX : ∀ n, MemLp (X n) 2 (((lawOf p).prod μ).prod (draws ν)) := fun n =>
    (memLp_two_iff_integrable_sq (mX n).aestronglyMeasurable).mpr (iD.mono' ((mX n).pow_const 2).aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact bd n ω))
  have lim : Tendsto (fun n => ∫ ω, X n ω ^ 2 ∂((lawOf p).prod μ).prod (draws ν)) atTop
      (𝓝 (∫ ω : (V × W) × (ℕ → Z), (S ω - ψ ω.1.1) ^ 2 ∂((lawOf p).prod μ).prod (draws ν))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ((mX n).pow_const 2).aestronglyMeasurable) iD
      (fun n => .of_forall fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact bd n ω) ?_
    filter_upwards [stop] with ω h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with n hn
    simp only [X, T', Set.indicator_of_mem hn, hS n ω hn]
  have I0 := info_nonneg H
  refine ge_of_tendsto' (lim.mul_const (Ip + I * N)) fun n => ?_
  refine (bayes_mse H mp p0 hI0 hI (mr n) a₀ n (hB n) mψ hψ (mT' n) (LX n)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun ω => sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left (hN n) I0]

/-- Runs of growing length. If `n Var` tends to `avar` and the cost per record to `crec`, then
`avar · crec ≥ c² / I`. -/
theorem long_run {v N : ℕ → ℝ} {c Ip I avar crec : ℝ} (h : ∀ n, 0 < n → c ^ 2 ≤ v n * (Ip + I * N n))
    (hv : Tendsto (fun n : ℕ => n * v n) atTop (𝓝 avar)) (hN : Tendsto (fun n : ℕ => N n / n) atTop (𝓝 crec)) :
    c ^ 2 ≤ avar * crec * I := by
  have h0 : Tendsto (fun n : ℕ => Ip / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have h1 := hv.mul (h0.add (hN.const_mul I))
  rw [zero_add, show avar * (I * crec) = avar * crec * I by ring] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  refine (h n hn).trans_eq ?_
  field_simp

end RTS.CostBayes
