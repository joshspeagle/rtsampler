import RTS.Cost.AdaptiveRuns.EquivariantSamplerBound

/-!
# The information bound for sequential subsampling (paper: `thm:floor`(i) and `thm:price`)

A sampler asks questions about an unknown parameter `θ`. The answer to the question `q` is a function `G θ q z` of the parameter
and of a fresh draw `z`, and it costs `b q` datum-gradients. The questions may depend on all past answers, so batch sizes and
stopping are chosen as the run goes. If moving the parameter by `t δ` changes the law of every answer by at most `I t² b` in
chi-square distance, to leading order, then the derivative of the mean of a statistic along `δ` is at most
`√(Var · I · E cost)`. -/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace RTS.CostSequential

/-! ### From a discounted second moment to an information bound -/

theorem second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {L N : Ω → ℝ} {κ v B : ℝ}
    (hL : MemLp L 2 P) (hL1 : ∫ ω, L ω ∂P = 1) (mN : Measurable N) (N0 : ∀ ω, 0 ≤ N ω) (NB : ∀ ω, N ω ≤ B) (κ0 : 0 ≤ κ)
    (h : ∫ ω, L ω ^ 2 * exp (-(κ * N ω)) ∂P ≤ 1 + v) :
    ∫ ω, L ω ^ 2 ∂P - 1 ≤ v + κ * (∫ ω, N ω ∂P + B * (((1 + v) * exp (κ * B) - 1) + 2 * √((1 + v) * exp (κ * B) - 1))) +
      κ ^ 2 * B ^ 2 * exp (κ * B) * (1 + v) := by
  have B0 : 0 ≤ B := by
    obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    exact (N0 ω).trans (NB ω)
  have i2 : Integrable (fun ω => L ω ^ 2) P := hL.integrable_sq
  have i1 : Integrable L P := hL.integrable one_le_two
  have x0 : ∀ ω, 0 ≤ κ * N ω := fun ω => mul_nonneg κ0 (N0 ω)
  have xB : ∀ ω, κ * N ω ≤ κ * B := fun ω => mul_le_mul_of_nonneg_left (NB ω) κ0
  have iN : Integrable N P := (integrable_const B).mono' mN.aestronglyMeasurable
    (.of_forall fun ω => by rw [Real.norm_of_nonneg (N0 ω)]; exact NB ω)
  have mE : AEStronglyMeasurable (fun ω => exp (-(κ * N ω))) P := by fun_prop
  have hX : ∀ ω, 0 ≤ L ω ^ 2 * exp (-(κ * N ω)) ∧ L ω ^ 2 * exp (-(κ * N ω)) ≤ L ω ^ 2 := fun ω =>
    ⟨by positivity, mul_le_of_le_one_right (sq_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr (x0 ω)))⟩
  have iX : Integrable (fun ω => L ω ^ 2 * exp (-(κ * N ω))) P := i2.mono' (i2.aestronglyMeasurable.mul mE)
    (.of_forall fun ω => by rw [Real.norm_of_nonneg (hX ω).1]; exact (hX ω).2)
  have iNL : Integrable (fun ω => N ω * L ω ^ 2) P :=
      (i2.const_mul B).mono' (mN.aestronglyMeasurable.mul i2.aestronglyMeasurable)
    (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (mul_nonneg (N0 ω) (sq_nonneg _))]; exact mul_le_mul_of_nonneg_right (NB ω) (sq_nonneg _))
  have undo : ∀ ω, L ω ^ 2 = L ω ^ 2 * exp (-(κ * N ω)) * exp (κ * N ω) := fun ω => by
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  -- the plain second moment
  have hV : ∫ ω, L ω ^ 2 ∂P - 1 ≤ (1 + v) * exp (κ * B) - 1 := by
    have : ∫ ω, L ω ^ 2 ∂P ≤ (∫ ω, L ω ^ 2 * exp (-(κ * N ω)) ∂P) * exp (κ * B) := by
      rw [← integral_mul_const]
      refine integral_mono i2 (iX.mul_const _) fun ω => ?_
      change L ω ^ 2 ≤ L ω ^ 2 * exp (-(κ * N ω)) * exp (κ * B)
      calc L ω ^ 2 = _ := undo ω
        _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (xB ω)) (hX ω).1
    have := this.trans (mul_le_mul_of_nonneg_right h (exp_pos _).le)
    linarith
  have hL' : MemLp (fun ω => L ω - 1) 2 P := hL.sub (memLp_const 1)
  have eV : ∫ ω, (L ω - 1) ^ 2 ∂P = ∫ ω, L ω ^ 2 ∂P - 1 := by
    have e : ∀ ω, (L ω - 1) ^ 2 = L ω ^ 2 - (2 * L ω - 1) := fun ω => by ring
    have j : Integrable (fun ω => 2 * L ω - 1) P := (i1.const_mul 2).sub (integrable_const 1)
    simp only [e]
    rw [integral_sub i2 j, integral_sub (i1.const_mul 2) (integrable_const 1), integral_const_mul, hL1]
    simp; norm_num
  have V0 : 0 ≤ ∫ ω, L ω ^ 2 ∂P - 1 := by rw [← eV]; exact integral_nonneg fun ω => sq_nonneg _
  have hq : ∫ ω, |L ω ^ 2 - 1| ∂P ≤ ((1 + v) * exp (κ * B) - 1) + 2 * √((1 + v) * exp (κ * B) - 1) := by
    have hb := integral_abs_le_sqrt hL'
    rw [eV] at hb
    have j1 := hL'.integrable_sq
    have j2 : Integrable (fun ω => 2 * |L ω - 1|) P := (hL'.integrable one_le_two).abs.const_mul 2
    calc ∫ ω, |L ω ^ 2 - 1| ∂P ≤ ∫ ω, ((L ω - 1) ^ 2 + 2 * |L ω - 1|) ∂P := by
          refine integral_mono (i2.sub (integrable_const 1)).abs (j1.add j2) fun ω => ?_
          have : L ω ^ 2 - 1 = (L ω - 1) ^ 2 + 2 * (L ω - 1) := by ring
          simp only [this]
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_two]
      _ = (∫ ω, L ω ^ 2 ∂P - 1) + 2 * ∫ ω, |L ω - 1| ∂P := by rw [integral_add j1 j2, integral_const_mul, eV]
      _ ≤ _ := by linarith [sqrt_le_sqrt hV]
  have hNL : ∫ ω, N ω * L ω ^ 2 ∂P ≤ ∫ ω, N ω ∂P + B * (((1 + v) * exp (κ * B) - 1) + 2 * √((1 + v) * exp (κ * B) - 1)) := by
    have j : Integrable (fun ω => B * |L ω ^ 2 - 1|) P := (i2.sub (integrable_const 1)).abs.const_mul B
    have : ∫ ω, N ω * L ω ^ 2 ∂P ≤ ∫ ω, (N ω + B * |L ω ^ 2 - 1|) ∂P := by
      refine integral_mono iNL (iN.add j) fun ω => ?_
      change N ω * L ω ^ 2 ≤ N ω + B * |L ω ^ 2 - 1|
      have a := mul_le_mul_of_nonneg_left (le_abs_self (L ω ^ 2 - 1)) (N0 ω)
      have b := mul_le_mul_of_nonneg_right (NB ω) (abs_nonneg (L ω ^ 2 - 1))
      linarith
    rw [integral_add iN j, integral_const_mul] at this
    exact this.trans (by linarith [mul_le_mul_of_nonneg_left hq B0])
  -- the pointwise expansion
  have key : ∀ ω, L ω ^ 2 ≤ L ω ^ 2 * exp (-(κ * N ω)) + κ * (N ω * L ω ^ 2) +
      κ ^ 2 * B ^ 2 * exp (κ * B) * (L ω ^ 2 * exp (-(κ * N ω))) := fun ω => by
    obtain ⟨a, b⟩ := hX ω
    have e := (exp_sub_bounds (x0 ω)).2
    have s : (κ * N ω) ^ 2 * exp (κ * N ω) ≤ κ ^ 2 * B ^ 2 * exp (κ * B) := by
      rw [← mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (x0 ω) (xB ω) 2) (exp_le_exp.mpr (xB ω)) (exp_pos _).le (sq_nonneg _)
    have m1 := mul_le_mul_of_nonneg_left (by linarith : exp (κ * N ω) ≤ 1 + κ * N ω + κ ^ 2 * B ^ 2 * exp (κ * B)) a
    rw [← undo ω] at m1
    have m2 := mul_le_mul_of_nonneg_right b (x0 ω)
    linarith
  have k1 : Integrable (fun ω => κ * (N ω * L ω ^ 2)) P := iNL.const_mul κ
  have k2 : Integrable (fun ω => κ ^ 2 * B ^ 2 * exp (κ * B) * (L ω ^ 2 * exp (-(κ * N ω)))) P := iX.const_mul _
  have k3 : Integrable (fun ω => L ω ^ 2 * exp (-(κ * N ω)) + κ * (N ω * L ω ^ 2)) P := iX.add k1
  have fin := integral_mono i2 (k3.add k2) key
  simp only [Pi.add_apply] at fin
  rw [integral_add k3 k2, integral_add iX k1, integral_const_mul, integral_const_mul] at fin
  have c0 : 0 ≤ κ ^ 2 * B ^ 2 * exp (κ * B) := by positivity
  linarith [mul_le_mul_of_nonneg_left hNL κ0, mul_le_mul_of_nonneg_left h c0]

theorem sq_tendsto : Tendsto (fun t : ℝ => t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have t0 : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using t0.pow 2

theorem tendsto_zero {f : ℝ → ℝ} {a : ℝ} (h : Tendsto (fun t => f t / t ^ 2) (𝓝[≠] 0) (𝓝 a)) : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
  have := h.mul sq_tendsto
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_mul_cancel₀ _ (pow_ne_zero 2 ht)

/-- The information bound for a family `L t` of likelihood ratios whose second moments, discounted by the cost `N`, are close to
one. -/
theorem gain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℝ} {B I I₀ d : ℝ}
    (mN : Measurable N) (N0 : ∀ ω, 0 ≤ N ω) (NB : ∀ ω, N ω ≤ B) {L : ℝ → Ω → ℝ} {κ v : ℝ → ℝ}
    (hκ : Tendsto (fun t => κ t / t ^ 2) (𝓝[≠] 0) (𝓝 I)) (hv : Tendsto (fun t => v t / t ^ 2) (𝓝[≠] 0) (𝓝 I₀))
    (H : ∀ᶠ t in 𝓝[≠] (0:ℝ), 0 ≤ κ t ∧ MemLp (L t) 2 P ∧ ∫ ω, L t ω ∂P = 1 ∧
      ∫ ω, L t ω ^ 2 * exp (-(κ t * N ω)) ∂P ≤ 1 + v t)
    {T : Ω → ℝ} (hT : MemLp T 2 P) (hd : Tendsto (fun t => (∫ ω, T ω * L t ω ∂P - ∫ ω, T ω ∂P) / t) (𝓝[≠] 0) (𝓝 d)) :
    d ^ 2 ≤ Var[T; P] * (I₀ + I * ∫ ω, N ω ∂P) := by
  have κ0 := tendsto_zero hκ
  have v0 := tendsto_zero hv
  let U : ℝ → ℝ := fun t => (1 + v t) * exp (κ t * B) - 1
  have hE : Tendsto (fun t => exp (κ t * B)) (𝓝[≠] 0) (𝓝 1) := by
    have := (continuous_exp.tendsto _).comp (κ0.mul_const B)
    simpa [Function.comp_def] using this
  have hU : Tendsto U (𝓝[≠] 0) (𝓝 0) := by
    have := ((v0.const_add 1).mul hE).sub_const 1
    simpa [U] using this
  have hs : Tendsto (fun t => √(U t)) (𝓝[≠] 0) (𝓝 0) := by simpa using hU.sqrt
  have lim : Tendsto (fun t => v t / t ^ 2 + κ t / t ^ 2 * (∫ ω, N ω ∂P + B * (U t + 2 * √(U t))) +
      κ t / t ^ 2 * κ t * B ^ 2 * exp (κ t * B) * (1 + v t)) (𝓝[≠] 0) (𝓝 (I₀ + I * ∫ ω, N ω ∂P)) := by
    have a1 := hκ.mul (((hU.add (hs.const_mul 2)).const_mul B).const_add (∫ ω, N ω ∂P))
    have a2 := (((hκ.mul κ0).mul_const (B ^ 2)).mul hE).mul (v0.const_add 1)
    simpa using (hv.add a1).add a2
  refine le_of_tendsto_of_tendsto (hd.pow 2) (lim.const_mul (Var[T; P])) ?_
  filter_upwards [H, self_mem_nhdsWithin] with t ⟨h0, h1, h2, h3⟩ ht
  have ht : t ≠ 0 := ht
  have t2 : 0 < t ^ 2 := by positivity
  have a := likelihood_ratio_bound hT h1 h2
  rw [← variance_eq_integral hT.aestronglyMeasurable.aemeasurable] at a
  have b := mul_le_mul_of_nonneg_left (second_moment h1 h2 mN N0 NB h0 h3) (variance_nonneg T P)
  rw [div_pow, div_le_iff₀ t2]
  refine (a.trans b).trans (le_of_eq ?_)
  simp only [U]
  field_simp

/-! ### Independent draws -/

variable {Z : Type*} [MeasurableSpace Z]

/-- The law of a sequence of independent draws. -/
noncomputable def draws (ν : Measure Z) [IsProbabilityMeasure ν] : Measure (ℕ → Z) := infinitePi fun _ => ν

variable {ν : Measure Z} [IsProbabilityMeasure ν]

instance : IsProbabilityMeasure (draws ν) := by unfold draws; infer_instance

variable (Z) in
/-- The σ-algebra of the first `n` draws. -/
def past (n : ℕ) : MeasurableSpace (ℕ → Z) := ⨆ i ∈ Set.Iio n, MeasurableSpace.comap (fun ω : ℕ → Z => ω i) inferInstance

theorem past_le (n : ℕ) : past Z n ≤ (inferInstance : MeasurableSpace (ℕ → Z)) :=
  iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

theorem past_mono {m n : ℕ} (h : m ≤ n) : past Z m ≤ past Z n :=
  iSup₂_le fun i hi => le_iSup₂_of_le i (lt_of_lt_of_le hi h) le_rfl

theorem measurable_draw {i n : ℕ} (h : i < n) : Measurable[past Z n] fun ω : ℕ → Z => ω i :=
  Measurable.of_comap_le (le_iSup₂_of_le (f := fun i (_ : i ∈ Set.Iio n) =>
    MeasurableSpace.comap (fun ω : ℕ → Z => ω i) inferInstance) i h le_rfl)

/-- A function of the first `n` draws and the next draw have a product law. -/
theorem law_pair {𝓧 : Type*} [MeasurableSpace 𝓧] {n : ℕ} {X : (ℕ → Z) → 𝓧} (hX : Measurable[past Z n] X) :
    (draws ν).map (fun ω => (X ω, ω n)) = ((draws ν).map X).prod ν := by
  have ind : iIndepFun (fun i (ω : ℕ → Z) => ω i) (draws ν) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ x => x) fun _ => measurable_id
  have i1 := indep_iSup_of_disjoint (S := Set.Iio n) (T := {n})
    (fun i => (measurable_pi_apply i).comap_le) ((iIndepFun_iff_iIndep _ _ _).mp ind) (by simp)
  have i2 : IndepFun X (fun ω : ℕ → Z => ω n) (draws ν) := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left i1 hX.comap_le) ?_
    exact le_iSup₂_of_le (f := fun i (_ : i ∈ ({n} : Set ℕ)) =>
      MeasurableSpace.comap (fun ω : ℕ → Z => ω i) inferInstance) n rfl le_rfl
  have := i2.map_prod_eq_prod_map_map (hX.mono (past_le n) le_rfl).aemeasurable (measurable_pi_apply n).aemeasurable
  rw [this]
  congr 1
  exact infinitePi_map_eval (fun _ : ℕ => ν) n

theorem next {𝓧 : Type*} [MeasurableSpace 𝓧] {n : ℕ} {X : (ℕ → Z) → 𝓧} (hX : Measurable[past Z n] X) {f : 𝓧 × Z → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ ω, f (X ω, ω n) ∂draws ν = ∫⁻ ω, ∫⁻ z, f (X ω, z) ∂ν ∂draws ν := by
  have mX := hX.mono (past_le n) le_rfl
  have m : Measurable fun ω : ℕ → Z => (X ω, ω n) := mX.prodMk (measurable_pi_apply n)
  rw [← lintegral_map (μ := draws ν) hf m, law_pair hX, lintegral_prod _ hf.aemeasurable,
    lintegral_map hf.lintegral_prod_right' mX]

/-! ### Runs -/

variable {A Q W : Type*} [MeasurableSpace A] [MeasurableSpace Q] [MeasurableSpace W]

/-- The answers after `n` questions. Question `k + 1` is `rule k (w, a)`, where `w` is the start with the auxiliary randomness
and `a` holds the past answers, with `a₀` in the places that are not filled yet. The answer to `q` is `g q z` with a fresh draw
`z`. -/
def run (rule : ℕ → W × (ℕ → A) → Q) (g : Q → Z → A) (a₀ : A) (w : W) (ζ : ℕ → Z) : ℕ → (ℕ → A)
  | 0 => fun _ => a₀
  | k + 1 => Function.update (run rule g a₀ w ζ k) k (g (rule k (w, run rule g a₀ w ζ k)) (ζ k))

/-- The cost of the first `n` questions. -/
noncomputable def used (rule : ℕ → W × (ℕ → A) → Q) (g : Q → Z → A) (a₀ : A) (b : Q → ℝ) (n : ℕ) (w : W) (ζ : ℕ → Z) : ℝ :=
  ∑ k ∈ range n, b (rule k (w, run rule g a₀ w ζ k))

/-- The likelihood ratio of the first `n` answers, for the ratio `l q z` of one answer. -/
noncomputable def lr (rule : ℕ → W × (ℕ → A) → Q) (g : Q → Z → A) (a₀ : A) (l : Q → Z → ℝ) (n : ℕ) (w : W) (ζ : ℕ → Z) : ℝ :=
  ∏ k ∈ range n, l (rule k (w, run rule g a₀ w ζ k)) (ζ k)

variable {rule : ℕ → W × (ℕ → A) → Q} {g g' : Q → Z → A} {a₀ : A} {l : Q → Z → ℝ} {b : Q → ℝ}

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Q] [MeasurableSpace W] in
theorem run_succ (w : W) (ζ : ℕ → Z) (k : ℕ) : run rule g a₀ w ζ (k + 1) =
    Function.update (run rule g a₀ w ζ k) k (g (rule k (w, run rule g a₀ w ζ k)) (ζ k)) := rfl

/-- The answers are measurable in the parameter, the start and the first draws. -/
theorem measurable_run {V : Type*} [MeasurableSpace V] {G : V → Q → Z → A}
    (mG : Measurable fun p : (V × Q) × Z => G p.1.1 p.1.2 p.2)
    (mr : ∀ k, Measurable (rule k)) {𝓧 : Type*} {m : MeasurableSpace 𝓧} {θ : 𝓧 → V} {w : 𝓧 → W} {ζ : 𝓧 → ℕ → Z}
        (hθ : Measurable θ)
    (hw : Measurable w) (n : ℕ) (hz : ∀ j < n, Measurable fun x => ζ x j) : Measurable fun x => run rule (G (θ x)) a₀ (w x)
        (ζ x) n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have ih := ih fun j hj => hz j (hj.trans n.lt_succ_self)
    have h1 : Measurable fun x => G (θ x) (rule n (w x, run rule (G (θ x)) a₀ (w x) (ζ x) n)) (ζ x n) :=
      mG.comp ((hθ.prodMk ((mr n).comp (hw.prodMk ih))).prodMk (hz n n.lt_succ_self))
    refine measurable_pi_iff.mpr fun j => ?_
    by_cases hj : j = n
    · subst hj; simpa [run] using h1
    · simpa [run, hj, Function.comp_def] using (measurable_pi_apply j).comp ih

theorem measurable_lr {V : Type*} [MeasurableSpace V] {G : V → Q → Z → A}
    (mG : Measurable fun p : (V × Q) × Z => G p.1.1 p.1.2 p.2)
    {Λ : V → Q → Z → ℝ} (mΛ : Measurable fun p : (V × Q) × Z => Λ p.1.1 p.1.2 p.2)
    (mr : ∀ k, Measurable (rule k)) {𝓧 : Type*} {m : MeasurableSpace 𝓧} {θ : 𝓧 → V} {w : 𝓧 → W} {ζ : 𝓧 → ℕ → Z}
        (hθ : Measurable θ)
    (hw : Measurable w) (n : ℕ) (hz : ∀ j < n, Measurable fun x => ζ x j) :
    Measurable fun x => lr rule (G (θ x)) a₀ (Λ (θ x)) n (w x) (ζ x) := by
  unfold lr
  refine Finset.measurable_fun_prod _ fun k hk => ?_
  have hk := mem_range.mp hk
  have h1 := measurable_run (a₀ := a₀) mG mr hθ hw k fun j hj => hz j (hj.trans hk)
  exact mΛ.comp ((hθ.prodMk ((mr k).comp (hw.prodMk h1))).prodMk (hz k hk))

theorem measurable_used {V : Type*} [MeasurableSpace V] {G : V → Q → Z → A}
    (mG : Measurable fun p : (V × Q) × Z => G p.1.1 p.1.2 p.2)
    (mb : Measurable b) (mr : ∀ k, Measurable (rule k)) {𝓧 : Type*} {m : MeasurableSpace 𝓧} {θ : 𝓧 → V} {w : 𝓧 → W}
        {ζ : 𝓧 → ℕ → Z}
    (hθ : Measurable θ) (hw : Measurable w) (n : ℕ) (hz : ∀ j < n, Measurable fun x => ζ x j) :
    Measurable fun x => used rule (G (θ x)) a₀ b n (w x) (ζ x) := by
  unfold used
  refine Finset.measurable_fun_sum _ fun k hk => ?_
  have hk := mem_range.mp hk
  exact mb.comp ((mr k).comp (hw.prodMk (measurable_run (a₀ := a₀) mG mr hθ hw k fun j hj => hz j (hj.trans hk))))

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Q] [MeasurableSpace W] in
theorem lr_succ (n : ℕ) (w : W) (ζ : ℕ → Z) : lr rule g a₀ l (n + 1) w ζ =
    lr rule g a₀ l n w ζ * l (rule n (w, run rule g a₀ w ζ n)) (ζ n) := prod_range_succ _ _

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Q] [MeasurableSpace W] in
theorem lr_nonneg (l0 : ∀ q z, 0 ≤ l q z) (n : ℕ) (w : W) (ζ : ℕ → Z) : 0 ≤ lr rule g a₀ l n w ζ :=
  prod_nonneg fun _ _ => l0 _ _

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Q] [MeasurableSpace W] in
theorem used_nonneg (b0 : ∀ q, 0 ≤ b q) (n : ℕ) (w : W) (ζ : ℕ → Z) : 0 ≤ used rule g a₀ b n w ζ :=
  sum_nonneg fun _ _ => b0 _

omit [MeasurableSpace A] in
/-- A function of two arguments, read as a family with a trivial parameter. -/
theorem lift_meas {C : Type*} [MeasurableSpace C] {f : Q → Z → C} (h : Measurable fun p : Q × Z => f p.1 p.2) :
    Measurable fun p : (Unit × Q) × Z => f p.1.2 p.2 := h.comp (measurable_fst.snd.prodMk measurable_snd)

/-- Change of measure: the answers of the oracle `g'` have the density `lr` with respect to those of `g`. -/
theorem change (mg : Measurable fun p : Q × Z => g p.1 p.2) (mg' : Measurable fun p : Q × Z => g' p.1 p.2)
    (ml : Measurable fun p : Q × Z => l p.1 p.2) (l0 : ∀ q z, 0 ≤ l q z) (mr : ∀ k, Measurable (rule k))
    (law : ∀ q (F : A → ℝ≥0∞), Measurable F → ∫⁻ z, F (g' q z) ∂ν = ∫⁻ z, F (g q z) * ENNReal.ofReal (l q z) ∂ν)
    (w : W) (n : ℕ) {F : (ℕ → A) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ζ, F (run rule g' a₀ w ζ n) ∂draws ν = ∫⁻ ζ, F (run rule g a₀ w ζ n) * ENNReal.ofReal (lr rule g a₀ l n w ζ) ∂draws ν :=
        by
  induction n generalizing F with
  | zero => simp [run, lr]
  | succ n ih =>
    have ma : ∀ {f : Q → Z → A}, (Measurable fun p : Q × Z => f p.1 p.2) → Measurable[past Z n] fun ζ : ℕ → Z =>
        run rule f a₀ w ζ n :=
      fun {f} mf => measurable_run (G := fun _ : Unit => f) (m := past Z n) (θ := fun _ => ()) (w := fun _ => w)
          (ζ := fun ζ => ζ)
        (lift_meas mf) mr measurable_const measurable_const n fun j hj => measurable_draw hj
    have mM : Measurable[past Z n] fun ζ : ℕ → Z => lr rule g a₀ l n w ζ :=
      measurable_lr (G := fun _ : Unit => g) (Λ := fun _ : Unit => l) (m := past Z n) (θ := fun _ => ()) (w := fun _ => w)
          (ζ := fun ζ => ζ)
        (lift_meas mg) (lift_meas ml) mr measurable_const measurable_const n fun j hj => measurable_draw hj
    have mq : Measurable fun p : (ℕ → A) × Z => rule n (w, p.1) := (mr n).comp (measurable_const.prodMk measurable_fst)
    have mu : ∀ {f : Q → Z → A}, (Measurable fun p : Q × Z => f p.1 p.2) →
        Measurable fun p : (ℕ → A) × Z => F (Function.update p.1 n (f (rule n (w, p.1)) p.2)) := fun {f} mf => by
      refine hF.comp (measurable_pi_iff.mpr fun j => ?_)
      by_cases hj : j = n
      · subst hj; simpa [Function.comp_def] using mf.comp (mq.prodMk measurable_snd)
      · simpa [hj, Function.comp_def] using (measurable_pi_apply j).comp (measurable_fst (α := ℕ → A) (β := Z))
    let H : (ℕ → A) × Z → ℝ≥0∞ := fun p => F (Function.update p.1 n (g (rule n (w, p.1)) p.2)) *
        ENNReal.ofReal (l (rule n (w, p.1)) p.2)
    have mH : Measurable H := (mu mg).mul (ml.comp (mq.prodMk measurable_snd)).ennreal_ofReal
    have mK : Measurable fun a : ℕ → A => ∫⁻ z, H (a, z) ∂ν := mH.lintegral_prod_right'
    have e1 := next (ν := ν) (ma mg') (f := fun p => F (Function.update p.1 n (g' (rule n (w, p.1)) p.2))) (mu mg')
    have e2 : ∀ a, ∫⁻ z, F (Function.update a n (g' (rule n (w, a)) z)) ∂ν = ∫⁻ z, H (a, z) ∂ν := fun a =>
      law _ (fun x => F (Function.update a n x)) (hF.comp (measurable_update a))
    simp only [e2] at e1
    simp only [run_succ]
    rw [e1, ih mK]
    have e3 := next (ν := ν) (mM.prodMk (ma mg)) (f := fun q : (ℝ × (ℕ → A)) × Z => H (q.1.2, q.2) * ENNReal.ofReal q.1.1)
      ((mH.comp (measurable_fst.snd.prodMk measurable_snd)).mul measurable_fst.fst.ennreal_ofReal)
    refine Eq.trans (lintegral_congr fun ζ => ?_) (e3.symm.trans (lintegral_congr fun ζ => ?_))
    · exact (lintegral_mul_const _ (mH.comp (measurable_const.prodMk measurable_id))).symm
    · change F _ * ENNReal.ofReal (l _ _) * ENNReal.ofReal (lr rule g a₀ l n w ζ) = _
      rw [lr_succ, ENNReal.ofReal_mul (lr_nonneg l0 _ _ _), mul_assoc, mul_comm (ENNReal.ofReal (l _ _))]

/-- The likelihood ratio has mean one. -/
theorem lintegral_lr (mg : Measurable fun p : Q × Z => g p.1 p.2) (mg' : Measurable fun p : Q × Z => g' p.1 p.2)
    (ml : Measurable fun p : Q × Z => l p.1 p.2) (l0 : ∀ q z, 0 ≤ l q z) (mr : ∀ k, Measurable (rule k))
    (law : ∀ q (F : A → ℝ≥0∞), Measurable F → ∫⁻ z, F (g' q z) ∂ν = ∫⁻ z, F (g q z) * ENNReal.ofReal (l q z) ∂ν) (w : W)
        (n : ℕ) :
    ∫⁻ ζ, ENNReal.ofReal (lr rule g a₀ l n w ζ) ∂draws ν = 1 := by
  have := change (a₀ := a₀) mg mg' ml l0 mr law w n (F := fun _ => 1) measurable_const
  simpa using this.symm

/-- The squared likelihood ratio, discounted by `exp (κ b)` for each question, is a supermartingale. -/
theorem discounted (mg : Measurable fun p : Q × Z => g p.1 p.2) (ml : Measurable fun p : Q × Z => l p.1 p.2) (mb : Measurable b)
    (mr : ∀ k, Measurable (rule k)) {κ : ℝ} (h : ∀ q, ∫⁻ z, ENNReal.ofReal (l q z ^ 2) ∂ν ≤ ENNReal.ofReal (exp (κ * b q)))
        (w : W) (n : ℕ) :
    ∫⁻ ζ, ENNReal.ofReal (lr rule g a₀ l n w ζ ^ 2 * exp (-(κ * used rule g a₀ b n w ζ))) ∂draws ν ≤ 1 := by
  induction n with
  | zero => simp [lr, used]
  | succ n ih =>
    have ma : Measurable[past Z n] fun ζ : ℕ → Z => rule n (w, run rule g a₀ w ζ n) :=
      (mr n).comp (measurable_const.prodMk (measurable_run (G := fun _ : Unit => g) (m := past Z n) (θ := fun _ => ()) (w :=
          fun _ => w)
        (ζ := fun ζ => ζ) (lift_meas mg) mr measurable_const measurable_const n fun j hj => measurable_draw hj))
    have mM : Measurable[past Z n] fun ζ : ℕ → Z => lr rule g a₀ l n w ζ ^ 2 * exp (-(κ * used rule g a₀ b n w ζ)) := by
      have h1 := measurable_lr (a₀ := a₀) (G := fun _ : Unit => g) (Λ := fun _ : Unit => l) (m := past Z n) (θ := fun _ => ())
        (w := fun _ => w) (ζ := fun ζ => ζ) (lift_meas mg) (lift_meas ml) mr measurable_const measurable_const n fun j hj =>
            measurable_draw hj
      have h2 := measurable_used (a₀ := a₀) (G := fun _ : Unit => g) (m := past Z n) (θ := fun _ => ())
        (w := fun _ => w) (ζ := fun ζ => ζ) (lift_meas mg) mb mr measurable_const measurable_const n fun j hj =>
            measurable_draw hj
      exact (h1.pow_const 2).mul (measurable_exp.comp (h2.const_mul κ).neg)
    have e := next (ν := ν) (mM.prodMk ma)
      (f := fun q : (ℝ × Q) × Z => ENNReal.ofReal q.1.1 * (ENNReal.ofReal (exp (-(κ * b q.1.2))) *
          ENNReal.ofReal (l q.1.2 q.2 ^ 2)))
      (measurable_fst.fst.ennreal_ofReal.mul ((measurable_exp.comp ((mb.comp measurable_fst.snd).const_mul
          κ).neg).ennreal_ofReal.mul
        ((ml.comp (measurable_fst.snd.prodMk measurable_snd)).pow_const 2).ennreal_ofReal))
    have e1 : ∀ ζ, ENNReal.ofReal (lr rule g a₀ l (n + 1) w ζ ^ 2 * exp (-(κ * used rule g a₀ b (n + 1) w ζ))) =
        ENNReal.ofReal (lr rule g a₀ l n w ζ ^ 2 * exp (-(κ * used rule g a₀ b n w ζ))) *
          (ENNReal.ofReal (exp (-(κ * b (rule n (w, run rule g a₀ w ζ n))))) *
            ENNReal.ofReal (l (rule n (w, run rule g a₀ w ζ n)) (ζ n) ^ 2)) := fun ζ => by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), lr_succ, used, sum_range_succ, ← used]
      congr 1
      rw [mul_add, neg_add, exp_add]; ring
    simp only [e1]
    refine (le_of_eq e).trans (le_trans (lintegral_mono fun ζ => ?_) ih)
    dsimp only
    have m1 : Measurable fun z => ENNReal.ofReal (l (rule n (w, run rule g a₀ w ζ n)) z ^ 2) :=
      ((ml.comp (measurable_const.prodMk measurable_id)).pow_const 2).ennreal_ofReal
    rw [lintegral_const_mul _ (m1.const_mul _), lintegral_const_mul _ m1]
    refine (mul_le_mul_right ?_ _).trans (le_of_eq (mul_one _))
    refine (mul_le_mul_right (h _) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, neg_add_cancel, exp_zero, ENNReal.ofReal_one]

end RTS.CostSequential
