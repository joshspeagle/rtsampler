import RTS.Cost.AdaptiveRuns.GaussianOracle

/-!
# Equivariant samplers and random centers (paper: `prop:cramer-rao`(ii),(iii), `cor:efficiency`)

Both parts use the same argument. The start (or the center) has a density `p`, and moving it by `u t` while the
center moves by `t e` changes the statistic by exactly `t`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.Oracle

open ShiftedNoise

/-! ### Shifts of a density -/

section Density

variable {V : Type*} [NormedAddCommGroup V] [MeasureSpace V] [BorelSpace V] [SecondCountableTopology V]
  [(volume : Measure V).IsAddRightInvariant] {p : V → ℝ}

/-- The law with density `p`. -/
noncomputable def lawOf (p : V → ℝ) : Measure V := (volume : Measure V).withDensity fun y => ENNReal.ofReal (p y)

/-- `∫ (p(y - u) - p(y))² / p(y) dy`. -/
noncomputable def chi (p : V → ℝ) (u : V) : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal ((p (y - u) - p y) ^ 2 / p y)

/-- The density ratio of the shifted law. -/
noncomputable def ratio (p : V → ℝ) (u y : V) : ℝ := p (y - u) / p y

theorem lintegral_lawOf (mp : Measurable p) {H : V → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ y, H y ∂lawOf p = ∫⁻ y, ENNReal.ofReal (p y) * H y := by
  rw [lawOf, lintegral_withDensity_eq_lintegral_mul _ mp.ennreal_ofReal hH]; rfl

theorem measurable_ratio (mp : Measurable p) (u : V) : Measurable (ratio p u) :=
  (mp.comp (measurable_id.sub_const u)).div mp

theorem shift_start (mp : Measurable p) (p0 : ∀ y, 0 < p y) (u : V) {H : V → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ y, H (y + u) ∂lawOf p = ∫⁻ y, H y * ENNReal.ofReal (ratio p u y) ∂lawOf p := by
  rw [lintegral_lawOf mp (H := fun y => H (y + u)) (hH.comp (measurable_id.add_const u)),
    lintegral_lawOf mp (H := fun y => H y * ENNReal.ofReal (ratio p u y)) (hH.mul (measurable_ratio mp u).ennreal_ofReal)]
  have := lintegral_add_right_eq_self (μ := (volume : Measure V)) (fun y => ENNReal.ofReal (p (y - u)) * H y) u
  simp only [add_sub_cancel_right] at this
  rw [this]
  refine lintegral_congr fun y => ?_
  rw [mul_comm (H y), ← mul_assoc, ← ENNReal.ofReal_mul (p0 y).le, ratio, mul_div_cancel₀ _ (p0 y).ne']

variable [IsProbabilityMeasure (lawOf p)]

theorem ratio_facts (mp : Measurable p) (p0 : ∀ y, 0 < p y) {u : V} (hu : chi p u ≠ ∞) :
    MemLp (ratio p u) 2 (lawOf p) ∧ ∫ y, ratio p u y ∂lawOf p = 1 ∧
      ∫ y, ratio p u y ^ 2 ∂lawOf p - 1 = (chi p u).toReal := by
  have mr := measurable_ratio mp u
  have r0 : ∀ y, 0 ≤ ratio p u y := fun y => (div_pos (p0 _) (p0 _)).le
  have e1 : ∫⁻ y, ENNReal.ofReal (ratio p u y) ∂lawOf p = 1 := by
    have := shift_start mp p0 u (H := fun _ => 1) measurable_const
    simpa using this.symm
  have e2 : ∫⁻ y, ENNReal.ofReal ((ratio p u y - 1) ^ 2) ∂lawOf p = chi p u := by
    rw [lintegral_lawOf mp (by fun_prop), chi]
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.ofReal_mul (p0 y).le, ratio]
    congr 1
    have := (p0 y).ne'
    field_simp
  have L1 : MemLp (fun y => ratio p u y - 1) 2 (lawOf p) := by
    refine (memLp_two_iff_integrable_sq (mr.sub_const 1).aestronglyMeasurable).mpr ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun y => sq_nonneg _), e2]
    exact hu.lt_top
  have L2 : MemLp (ratio p u) 2 (lawOf p) := (L1.add (memLp_const (1:ℝ))).ae_eq (.of_forall fun y => by simp)
  have i1 : ∫ y, ratio p u y ∂lawOf p = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall r0) mr.aestronglyMeasurable, e1, ENNReal.toReal_one]
  refine ⟨L2, i1, ?_⟩
  have i2 : ∫ y, (ratio p u y - 1) ^ 2 ∂lawOf p = (chi p u).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => sq_nonneg _) (by fun_prop), e2]
  rw [← i2]
  have e : ∀ y, (ratio p u y - 1) ^ 2 = ratio p u y ^ 2 - (2 * ratio p u y - 1) := fun y => by ring
  have i3 : Integrable (ratio p u) (lawOf p) := L2.integrable one_le_two
  simp only [e]
  have s := integral_sub L2.integrable_sq ((i3.const_mul 2).sub (integrable_const 1))
  simp only [Pi.sub_apply] at s
  rw [s, integral_sub (i3.const_mul 2) (integrable_const 1), integral_const_mul, i1]
  simp; norm_num

end Density

/-! ### The general argument -/

theorem mean_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {u : α → β}
    (hu : MeasurePreserving u μ ν) {g : β → ℝ} (hg : Measurable g) : ∫ a, g (u a) ∂μ = ∫ b, g b ∂ν := by
  rw [← hu.map_eq, integral_map hu.measurable.aemeasurable hg.aestronglyMeasurable]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {W : Type*} [MeasurableSpace W]

theorem measurable_pair {S : Sampler W E} {σ : ℝ} {C : W → E} (hC : Measurable C) (n : ℕ) :
    Measurable fun ω : W × (ℕ → E) => (ω.1, run S σ (C ω.1) ω.1 ω.2 n) :=
  measurable_fst.prodMk (measurable_run (S := S) (σ := σ) (c := fun ω : W × (ℕ → E) => C ω.1) (w := Prod.fst) (ζ := Prod.snd)
    (hC.comp measurable_fst) measurable_fst n fun j _ => by fun_prop)

theorem measurable_mart {S : Sampler W E} {σ : ℝ} {C : W → E} (hC : Measurable C) {e : E} (he : ‖e‖ = 1) (n : ℕ) (t : ℝ)
    (μ : Measure W) [IsProbabilityMeasure μ] :
    Measurable (mart (fun k (ω : W × (ℕ → E)) => prec S σ (C ω.1) k ω.1 ω.2) (fun k ω => ⟪ω.2 k, e⟫) n t) :=
  ((adaptive (S := S) (σ := σ) (μ := μ) hC he).measurable_mart n t).mono ((filt E W).le n) le_rfl

/-- `shift_run` averaged over the start. The center may depend on the start. -/
theorem shift_joint {S : Sampler W E} {σ : ℝ} (σ0 : 0 < σ) {μ : Measure W} [IsProbabilityMeasure μ] {C : W → E}
    (hC : Measurable C) {e : E} (he : ‖e‖ = 1) (t : ℝ) (n : ℕ) {F : W × (ℕ → E) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω : W × (ℕ → E), F (ω.1, run S σ (C ω.1 + t • e) ω.1 ω.2 n) ∂μ.prod (PN E) =
      ∫⁻ ω : W × (ℕ → E), F (ω.1, run S σ (C ω.1) ω.1 ω.2 n) *
        ENNReal.ofReal (mart (fun k (ω : W × (ℕ → E)) => prec S σ (C ω.1) k ω.1 ω.2) (fun k ω => ⟪ω.2 k, e⟫) n t ω)
          ∂μ.prod (PN E) := by
  have m1 := hF.comp (measurable_pair (S := S) (σ := σ) (hC.add_const (t • e)) n)
  have m2 := (hF.comp (measurable_pair (S := S) (σ := σ) hC n)).mul (measurable_mart (S := S) (σ := σ) hC he n t μ).ennreal_ofReal
  refine (lintegral_prod _ m1.aemeasurable).trans (Eq.trans ?_ (lintegral_prod _ m2.aemeasurable).symm)
  exact lintegral_congr fun w => shift_run σ0 (C w) he t w n (F := fun a => F (w, a))
    (hF.comp (measurable_const.prodMk measurable_id))

variable {V : Type*} [NormedAddCommGroup V] [MeasureSpace V] [BorelSpace V] [SecondCountableTopology V]
  [(volume : Measure V).IsAddRightInvariant] {p : V → ℝ} [IsProbabilityMeasure (lawOf p)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Moving the first coordinate of the start. -/
theorem shift_first (mp : Measurable p) (p0 : ∀ y, 0 < p y) (u : V) {ν : Measure W} [IsProbabilityMeasure ν]
    {Q : Measure (ℕ → E)} [IsProbabilityMeasure Q] {G : (V × W) × (ℕ → E) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω : (V × W) × (ℕ → E), G ((ω.1.1 + u, ω.1.2), ω.2) ∂((lawOf p).prod ν).prod Q =
      ∫⁻ ω : (V × W) × (ℕ → E), G ω * ENNReal.ofReal (ratio p u ω.1.1) ∂((lawOf p).prod ν).prod Q := by
  have mr := (measurable_ratio mp u).ennreal_ofReal
  have g1 : Measurable fun ω : (V × W) × (ℕ → E) => G ((ω.1.1 + u, ω.1.2), ω.2) := hG.comp (by fun_prop)
  have g2 : Measurable fun ω : (V × W) × (ℕ → E) => G ω * ENNReal.ofReal (ratio p u ω.1.1) :=
    hG.mul (mr.comp measurable_fst.fst)
  have k0 : Measurable fun q : V × W => ∫⁻ ζ, G (q, ζ) ∂Q := hG.lintegral_prod_right'
  rw [lintegral_prod _ g1.aemeasurable, lintegral_prod _ g2.aemeasurable]
  have a1 : ∀ q : V × W, ∫⁻ ζ, G (q, ζ) * ENNReal.ofReal (ratio p u q.1) ∂Q =
      (∫⁻ ζ, G (q, ζ) ∂Q) * ENNReal.ofReal (ratio p u q.1) := fun q =>
    lintegral_mul_const _ (hG.comp (measurable_const.prodMk measurable_id))
  simp only [a1]
  have k1 : Measurable fun q : V × W => ∫⁻ ζ, G ((q.1 + u, q.2), ζ) ∂Q :=
    k0.comp (by fun_prop : Measurable fun q : V × W => (q.1 + u, q.2))
  have k2 : Measurable fun q : V × W => (∫⁻ ζ, G (q, ζ) ∂Q) * ENNReal.ofReal (ratio p u q.1) := k0.mul (mr.comp measurable_fst)
  rw [lintegral_prod _ k1.aemeasurable, lintegral_prod _ k2.aemeasurable]
  have a2 : ∀ y : V, ∫⁻ w, (∫⁻ ζ, G ((y, w), ζ) ∂Q) * ENNReal.ofReal (ratio p u y) ∂ν =
      (∫⁻ w, ∫⁻ ζ, G ((y, w), ζ) ∂Q ∂ν) * ENNReal.ofReal (ratio p u y) := fun y =>
    lintegral_mul_const _ (k0.comp (measurable_const.prodMk measurable_id))
  simp only [a2]
  exact shift_start mp p0 u (H := fun y => ∫⁻ w, ∫⁻ ζ, G ((y, w), ζ) ∂Q ∂ν) k0.lintegral_prod_right'

/-- The common part of `prop:cramer-rao`(ii),(iii). -/
theorem gain_bound {S : Sampler (V × W) E} {σ : ℝ} (σ0 : 0 < σ) (mp : Measurable p) (p0 : ∀ y, 0 < p y)
    {ν : Measure W} [IsProbabilityMeasure ν] {C : V × W → E} (hC : Measurable C) {e : E} (he : ‖e‖ = 1) (n : ℕ) {B : ℝ}
    (hB : ∀ w ζ, grads S σ (C w) n w ζ ≤ B) {u : ℝ → V} {I₀ : ℝ} (hI0 : 0 ≤ I₀)
    (hI : Tendsto (fun t : ℝ => chi p (u t) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0) (𝓝 (ENNReal.ofReal I₀)))
    {T : (V × W) × (ℕ → E) → ℝ} (mT : Measurable T)
    (hT : MemLp (fun ω : (V × W) × (ℕ → E) => T (ω.1, run S σ (C ω.1) ω.1 ω.2 n)) 2 (((lawOf p).prod ν).prod (PN E)))
    (gain : ∀ t y w ζ, T ((y + u t, w), run S σ (C (y + u t, w) + t • e) (y + u t, w) ζ n) =
      T ((y, w), run S σ (C (y, w)) (y, w) ζ n) + t) :
    σ ^ 2 ≤ Var[fun ω : (V × W) × (ℕ → E) => T (ω.1, run S σ (C ω.1) ω.1 ω.2 n); ((lawOf p).prod ν).prod (PN E)] *
      (σ ^ 2 * I₀ + ∫ ω : (V × W) × (ℕ → E), grads S σ (C ω.1) n ω.1 ω.2 ∂((lawOf p).prod ν).prod (PN E)) := by
  classical
  have A := adaptive (S := S) (σ := σ) (μ := (lawOf p).prod ν) hC he
  have mr : ∀ t, Measurable (ratio p (u t)) := fun t => measurable_ratio mp _
  have r0 : ∀ t y, 0 ≤ ratio p (u t) y := fun t y => (div_pos (p0 _) (p0 _)).le
  have m0 : Measurable[filt E (V × W) 0] fun ω : (V × W) × (ℕ → E) => ω.1.1 :=
    measurable_fst.comp (@measurable_fst (V × W) (ℕ → E) _ (past E 0))
  have mp1 : MeasurePreserving (fun ω : (V × W) × (ℕ → E) => ω.1.1) (((lawOf p).prod ν).prod (PN E)) (lawOf p) :=
    measurePreserving_fst.comp measurePreserving_fst
  -- small shifts have finite chi-square distance
  have fin : ∀ᶠ t in 𝓝[≠] (0:ℝ), chi p (u t) ≠ ∞ := by
    filter_upwards [hI.eventually (gt_mem_nhds ENNReal.ofReal_lt_top), self_mem_nhdsWithin] with t ht t0 h
    have t0 : t ≠ 0 := t0
    rw [h, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at ht
    exact lt_irrefl _ ht
  let r : ℝ → (V × W) × (ℕ → E) → ℝ := fun t ω => if chi p (u t) ≠ ∞ then ratio p (u t) ω.1.1 else 1
  have R : ∀ t, MemLp (r t) 2 (((lawOf p).prod ν).prod (PN E)) ∧ ∫ ω, r t ω ∂((lawOf p).prod ν).prod (PN E) = 1 ∧
      ∫ ω, r t ω ^ 2 ∂((lawOf p).prod ν).prod (PN E) - 1 = if chi p (u t) ≠ ∞ then (chi p (u t)).toReal else 0 := fun t => by
    by_cases h : chi p (u t) ≠ ∞
    · obtain ⟨h1, h2, h3⟩ := ratio_facts mp p0 h
      simp only [r, if_pos h]
      refine ⟨h1.comp_measurePreserving mp1, ?_, ?_⟩
      · rw [← h2]; exact mean_mp mp1 (mr t)
      · rw [← h3, mean_mp mp1 ((mr t).pow_const 2)]
    · simp only [r, if_neg h]
      exact ⟨memLp_const 1, by simp, by simp⟩
  have key : ∀ t, chi p (u t) ≠ ∞ → ∫ ω : (V × W) × (ℕ → E), T (ω.1, run S σ (C ω.1) ω.1 ω.2 n) * (r t ω *
      mart (fun k (ω : (V × W) × (ℕ → E)) => prec S σ (C ω.1) k ω.1 ω.2) (fun k ω => ⟪ω.2 k, e⟫) n t ω) ∂((lawOf p).prod ν).prod (PN E) =
      ∫ ω : (V × W) × (ℕ → E), T (ω.1, run S σ (C ω.1) ω.1 ω.2 n) ∂((lawOf p).prod ν).prod (PN E) + t := fun t ht => by
    have mM := measurable_mart (S := S) (σ := σ) hC he n t ((lawOf p).prod ν)
    have ms : Measurable fun ω : (V × W) × (ℕ → E) => ((ω.1.1 + u t, ω.1.2), ω.2) := by fun_prop
    have mX := (measurable_pair (S := S) (σ := σ) (hC.add_const (t • e)) n).comp ms
    have := integral_of_lintegral (P := ((lawOf p).prod ν).prod (PN E)) mX (measurable_pair (S := S) (σ := σ) hC n)
      (L := fun ω => ratio p (u t) ω.1.1 *
        mart (fun k (ω : (V × W) × (ℕ → E)) => prec S σ (C ω.1) k ω.1 ω.2) (fun k ω => ⟪ω.2 k, e⟫) n t ω)
      (fun ω => mul_nonneg (r0 _ _) (mart_pos _ _ _).le) (((mr t).comp measurable_fst.fst).mul mM) (fun F hF => ?_) mT
    · simp only [r, if_pos ht]
      rw [← this]
      simp only [Function.comp_def, gain]
      rw [integral_add (hT.integrable one_le_two) (integrable_const t)]
      simp
    · have b1 := shift_first (E := E) (ν := ν) (Q := PN E) mp p0 (u t)
        (hF.comp (measurable_pair (S := S) (σ := σ) (hC.add_const (t • e)) n))
      have b2 := shift_joint (S := S) (μ := (lawOf p).prod ν) σ0 hC he t n
        (F := fun q => F q * ENNReal.ofReal (ratio p (u t) q.1.1)) (hF.mul ((mr t).comp measurable_fst.fst).ennreal_ofReal)
      refine b1.trans (b2.trans (lintegral_congr fun ω => ?_))
      rw [ENNReal.ofReal_mul (r0 _ _), mul_assoc]
  have ce : ∀ ω, cost (fun k (ω : (V × W) × (ℕ → E)) => prec S σ (C ω.1) k ω.1 ω.2) n ω = grads S σ (C ω.1) n ω.1 ω.2 / σ ^ 2 :=
    fun ω => cost_eq σ0 C n ω
  have hc := A.cramer_rao n (B := B / σ ^ 2) (fun ω => (ce ω).le.trans (div_le_div_of_nonneg_right (hB _ _) (by positivity)))
    (r := r) (fun t => ?_) (fun t ω => ?_) (fun t => (R t).1) (fun t => (R t).2.1) (I₀ := I₀) ?_ hT (d := 1) ?_
  · simp only [ce] at hc
    rw [integral_div, ← variance_eq_integral hT.aestronglyMeasurable.aemeasurable, one_pow] at hc
    have s2 : 0 < σ ^ 2 := by positivity
    calc σ ^ 2 = σ ^ 2 * 1 := (mul_one _).symm
      _ ≤ σ ^ 2 * _ := mul_le_mul_of_nonneg_left hc s2.le
      _ = _ := by field_simp
  · by_cases h : chi p (u t) ≠ ∞
    · simp only [r, if_pos h]; exact (mr t).comp m0
    · simp only [r, if_neg h]; exact measurable_const
  · by_cases h : chi p (u t) ≠ ∞
    · simp only [r, if_pos h]; exact r0 _ _
    · simp only [r, if_neg h]; exact zero_le_one
  · have := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hI
    rw [ENNReal.toReal_ofReal hI0] at this
    refine this.congr' ?_
    filter_upwards [fin] with t ht
    rw [(R t).2.2, if_pos ht, Function.comp_apply, ENNReal.toReal_div, ENNReal.toReal_ofReal (sq_nonneg t)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [fin, self_mem_nhdsWithin] with t ht t0
    have t0 : t ≠ 0 := t0
    rw [key t ht, add_sub_cancel_left, div_self t0]

/-! ### Equivariant samplers -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A sampler seen through a map of the start. -/
def Sampler.comap {W' : Type*} [MeasurableSpace W'] (S : Sampler W E) {g : W' → W} (hg : Measurable g) : Sampler W' E where
  query k z := S.query k (g z.1, z.2)
  batch k z := S.batch k (g z.1, z.2)
  mq k := (S.mq k).comp ((hg.comp measurable_fst).prodMk measurable_snd)
  mb k := (S.mb k).comp ((hg.comp measurable_fst).prodMk measurable_snd)
  b0 k z := S.b0 k _

theorem run_comap {W' : Type*} [MeasurableSpace W'] (S : Sampler W E) {g : W' → W} (hg : Measurable g) (σ : ℝ) (c : E) (w : W')
    (ζ : ℕ → E) (n : ℕ) : run (S.comap hg) σ c w ζ n = run S σ c (g w) ζ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, run_succ, ih]; rfl

theorem grads_comap {W' : Type*} [MeasurableSpace W'] (S : Sampler W E) {g : W' → W} (hg : Measurable g) (σ : ℝ) (c : E) (w : W')
    (ζ : ℕ → E) (n : ℕ) : grads (S.comap hg) σ c n w ζ = grads S σ c n (g w) ζ := by
  unfold grads
  refine sum_congr rfl fun k _ => ?_
  rw [run_comap]; rfl

/-- A translation equivariant sampler: batch sizes and the offsets of the queries from the initial state
depend only on the auxiliary randomness and the answers. -/
structure Equi (V E : Type*) [MeasurableSpace V] [MeasurableSpace E] where
  offset : ℕ → V × (ℕ → E) → E
  batch : ℕ → V × (ℕ → E) → ℝ
  mo : ∀ k, Measurable (offset k)
  mb : ∀ k, Measurable (batch k)
  b0 : ∀ k z, 0 ≤ batch k z

/-- The sampler with the initial state `z.1.1`. -/
def Equi.toSampler (S : Equi W E) : Sampler (E × W) E where
  query k z := z.1.1 + S.offset k (z.1.2, z.2)
  batch k z := S.batch k (z.1.2, z.2)
  mq k := (measurable_fst.fst).add ((S.mo k).comp (measurable_fst.snd.prodMk measurable_snd))
  mb k := (S.mb k).comp (measurable_fst.snd.prodMk measurable_snd)
  b0 k z := S.b0 k _

/-- Moving the center and the start together leaves the answers unchanged. -/
theorem Equi.run_shift (S : Equi W E) (σ : ℝ) (c b x : E) (w : W) (ζ : ℕ → E) (n : ℕ) :
    run S.toSampler σ (c + b) (x + b, w) ζ n = run S.toSampler σ c (x, w) ζ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, run_succ, ih]
    congr 1
    change (if S.batch n (w, _) = 0 then (0 : E) else -(x + b + S.offset n (w, _) - (c + b)) + _) =
      if S.batch n (w, _) = 0 then (0 : E) else -(x + S.offset n (w, _) - c) + _
    congr 2; abel_nf

/-- `prop:cramer-rao`(ii): the start is `c + y₀` with `y₀ ~ p₀`, and `x̄` is the mean of the first coordinate over
`N` recorded states with offsets `o j` from the start. -/
theorem cramer_rao_equivariant (S : Equi W E) {σ : ℝ} (σ0 : 0 < σ) {p₀ : E → ℝ} (mp : Measurable p₀) (p0 : ∀ y, 0 < p₀ y)
    [IsProbabilityMeasure (lawOf p₀)] {ν : Measure W} [IsProbabilityMeasure ν] (c : E) {e : E} (he : ‖e‖ = 1) (m : ℕ) {B : ℝ}
    (hB : ∀ w ζ, grads S.toSampler σ c m w ζ ≤ B) {I₀ : ℝ} (hI0 : 0 ≤ I₀)
    (hI : Tendsto (fun t : ℝ => chi p₀ (t • e) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0) (𝓝 (ENNReal.ofReal I₀)))
    {N : ℕ} (N0 : 0 < N) {o : Fin N → W × (ℕ → E) → E} (mo : ∀ j, Measurable (o j)) {xbar : (E × W) × (ℕ → E) → ℝ}
    (hx : ∀ ω, xbar ω = (N : ℝ)⁻¹ * ∑ j, ⟪c + ω.1.1 + o j (ω.1.2, run S.toSampler σ c (c + ω.1.1, ω.1.2) ω.2 m), e⟫)
    (h2 : MemLp xbar 2 (((lawOf p₀).prod ν).prod (PN E))) :
    σ ^ 2 ≤ Var[xbar; ((lawOf p₀).prod ν).prod (PN E)] * (σ ^ 2 * I₀ +
      ∫ ω : (E × W) × (ℕ → E), grads S.toSampler σ c m (c + ω.1.1, ω.1.2) ω.2 ∂((lawOf p₀).prod ν).prod (PN E)) := by
  have hg : Measurable fun q : E × W => (c + q.1, q.2) := by fun_prop
  let T : (E × W) × (ℕ → E) → ℝ := fun q => (N : ℝ)⁻¹ * ∑ j, ⟪c + q.1.1 + o j (q.1.2, q.2), e⟫
  have mT : Measurable T := (Finset.measurable_fun_sum _ fun j _ =>
    ((measurable_const.add measurable_fst.fst).add ((mo j).comp (measurable_fst.snd.prodMk measurable_snd))).inner_const).const_mul _
  have eT : (fun ω : (E × W) × (ℕ → E) => T (ω.1, run (S.toSampler.comap hg) σ c ω.1 ω.2 m)) = xbar := by
    funext ω; rw [hx, run_comap]
  have := gain_bound (S := S.toSampler.comap hg) (C := fun _ => c) (u := fun t => t • e) (T := T) (ν := ν) σ0 mp p0 measurable_const he m
    (B := B) (fun w ζ => by rw [grads_comap]; exact hB _ _) hI0 hI mT (by rw [eT]; exact h2) (fun t y w ζ => by
      rw [run_comap, run_comap]
      have e1 := S.run_shift σ c (t • e) (c + y) w ζ m
      rw [add_assoc] at e1
      simp only [T, e1]
      have e2 : ∀ j, ⟪c + (y + t • e) + o j (w, run S.toSampler σ c (c + y, w) ζ m), e⟫ =
          ⟪c + y + o j (w, run S.toSampler σ c (c + y, w) ζ m), e⟫ + t := fun j => by
        rw [show c + (y + t • e) + o j (w, run S.toSampler σ c (c + y, w) ζ m) =
          c + y + o j (w, run S.toSampler σ c (c + y, w) ζ m) + t • e by abel, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, he]; ring
      simp only [e2]
      have : (N:ℝ) ≠ 0 := by positivity
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp)
  rw [eT] at this
  simpa only [grads_comap] using this

/-- `prop:cramer-rao`(iii): any sampler with a start that does not depend on the center, whose first coordinate `θ`
is drawn from the density `p`. The other coordinates of the center are those of `c₀`. -/
theorem cramer_rao_bayes (S : Sampler W E) {σ : ℝ} (σ0 : 0 < σ) {p : ℝ → ℝ} (mp : Measurable p) (p0 : ∀ y, 0 < p y)
    [IsProbabilityMeasure (lawOf p)] {ν : Measure W} [IsProbabilityMeasure ν] (c₀ : E) {e : E} (he : ‖e‖ = 1) (m : ℕ) {B : ℝ}
    (hB : ∀ c w ζ, grads S σ c m w ζ ≤ B) {Ip : ℝ} (hI0 : 0 ≤ Ip)
    (hI : Tendsto (fun t : ℝ => (∫⁻ y, ENNReal.ofReal ((p (y + t) - p y) ^ 2 / p y)) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0)
      (𝓝 (ENNReal.ofReal Ip))) {T : W × (ℕ → E) → ℝ} (mT : Measurable T)
    (h2 : MemLp (fun ω : (ℝ × W) × (ℕ → E) => T (ω.1.2, run S σ (c₀ + ω.1.1 • e) ω.1.2 ω.2 m) - ω.1.1) 2
      (((lawOf p).prod ν).prod (PN E))) :
    σ ^ 2 ≤ (∫ ω : (ℝ × W) × (ℕ → E), (T (ω.1.2, run S σ (c₀ + ω.1.1 • e) ω.1.2 ω.2 m) - ω.1.1) ^ 2
        ∂((lawOf p).prod ν).prod (PN E)) * (σ ^ 2 * Ip +
      ∫ ω : (ℝ × W) × (ℕ → E), grads S σ (c₀ + ω.1.1 • e) m ω.1.2 ω.2 ∂((lawOf p).prod ν).prod (PN E)) := by
  have hg : Measurable (Prod.snd : ℝ × W → W) := measurable_snd
  have := gain_bound (S := S.comap hg) (C := fun q => c₀ + q.1 • e) (u := fun t => -t)
    (T := fun q => T (q.1.2, q.2) - q.1.1) (ν := ν) σ0 mp p0 (by fun_prop) he m
    (B := B) (fun w ζ => by rw [grads_comap]; exact hB _ _ _) hI0 (by simpa only [chi, sub_neg_eq_add] using hI)
    ((mT.comp (measurable_fst.snd.prodMk measurable_snd)).sub measurable_fst.fst)
    (by simpa only [run_comap] using h2) (fun t y w ζ => by
      simp only [run_comap]
      rw [show c₀ + (y + -t) • e + t • e = c₀ + y • e by module]; ring)
  simp only [grads_comap, run_comap] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [variance_eq_sub h2]
    simp only [Pi.pow_apply]
    linarith [sq_nonneg (∫ ω : (ℝ × W) × (ℕ → E), (T (ω.1.2, run S σ (c₀ + ω.1.1 • e) ω.1.2 ω.2 m) - ω.1.1)
      ∂((lawOf p).prod ν).prod (PN E))]
  · exact add_nonneg (by positivity) (integral_nonneg fun ω => sum_nonneg fun k _ => S.b0 _ _)

/-- `cor:efficiency`: for each number `n` of records the sampler stops after at most `m n` queries. If `n Var(x̄)` tends to
`avar` and the cost per record to `crec`, then the efficiency is at most `(1 + ε) / σ₁²`. -/
theorem efficiency (S : ℕ → Equi W E) {σ : ℝ} (σ0 : 0 < σ) {p₀ : E → ℝ} (mp : Measurable p₀) (p0 : ∀ y, 0 < p₀ y)
    [IsProbabilityMeasure (lawOf p₀)] {ν : Measure W} [IsProbabilityMeasure ν] (c : E) {e : E} (he : ‖e‖ = 1) (m : ℕ → ℕ) {B : ℕ → ℝ}
    (hB : ∀ n w ζ, grads (S n).toSampler σ c (m n) w ζ ≤ B n) {I₀ : ℝ} (hI0 : 0 ≤ I₀)
    (hI : Tendsto (fun t : ℝ => chi p₀ (t • e) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0) (𝓝 (ENNReal.ofReal I₀)))
    {o : ∀ n : ℕ, Fin n → W × (ℕ → E) → E} (mo : ∀ n j, Measurable (o n j)) {xbar : ℕ → (E × W) × (ℕ → E) → ℝ}
    (hx : ∀ n ω, xbar n ω = (n : ℝ)⁻¹ * ∑ j, ⟪c + ω.1.1 + o n j (ω.1.2, run (S n).toSampler σ c (c + ω.1.1, ω.1.2) ω.2 (m n)), e⟫)
    (h2 : ∀ n, MemLp (xbar n) 2 (((lawOf p₀).prod ν).prod (PN E))) {avar crec Vx ε : ℝ}
    (hv : Tendsto (fun n : ℕ => n * Var[xbar n; ((lawOf p₀).prod ν).prod (PN E)]) atTop (𝓝 avar))
    (hN : Tendsto (fun n : ℕ => (∫ ω : (E × W) × (ℕ → E), grads (S n).toSampler σ c (m n) (c + ω.1.1, ω.1.2) ω.2
      ∂((lawOf p₀).prod ν).prod (PN E)) / n) atTop (𝓝 crec)) (hV0 : 0 ≤ Vx) (hV : Vx ≤ 1 + ε) (others : ℝ) :
    Vx / (avar * crec) ≤ (1 + ε) / σ ^ 2 ∧ min (Vx / (avar * crec)) others ≤ (1 + ε) / σ ^ 2 := by
  have h : ∀ others, min (Vx / (avar * crec)) others ≤ (1 + ε) / σ ^ 2 := fun others =>
    RTS.efficiency_le (I₀ := I₀) (by positivity) (fun n hn =>
      cramer_rao_equivariant (S n) σ0 mp p0 c he (m n) (hB n) hI0 hI hn (mo n) (hx n) (h2 n)) hv hN hV0 hV others
  exact ⟨by simpa using h (Vx / (avar * crec)), h others⟩

end RTS.Oracle
