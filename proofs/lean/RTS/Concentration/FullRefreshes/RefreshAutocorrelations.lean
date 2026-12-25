import RTS.Concentration.FullRefreshes.CycleLangevinStatements

/-!
# Autocorrelations at the refreshes (paper: `thm:records`)

`CoordRefreshedMain.langevin_refreshed` identifies the limit of the chain with full refreshes as the stationary Langevin chain
`CoordLangevinCycle.Gc`. For `C_jj = 1` its endpoints are the autoregression of `thm:records`.

* `geometric`: if the chain multiplies `f` by `ρ` on average, then `f` has autocovariances `ρ ^ k` times its second moment.
* `next`: from `x` the next endpoint of coordinate `j` has the law of `C(ϑ) x_j + (1 - C(ϑ)²)^(1/2) ξ`, `ϑ ~ Λ`.
* `records`: the autocovariances of the endpoints of `x_j` and `x_j ^ 2 - 1` in the stationary Langevin chain.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace RTS.CoordRecords

open Langevin CoordPath CoordRefreshLimit CoordBrownian CoordLangevinCycle

section general

variable {S Θ : Type*} [MeasurableSpace S] [MeasurableSpace Θ] {Φ : S × Θ → S} {N : Measure Θ} [IsProbabilityMeasure N]
  {μ : Measure S} [IsProbabilityMeasure μ]

/-- The chain with a marked start. -/
def mark (Φ : S × Θ → S) (q : (S × S) × Θ) : S × S := (q.1.1, Φ (q.1.2, q.2))

theorem run_mark (s s' : S) (ω : ℕ → Θ) (m : ℕ) : run (mark Φ) (s, s') ω m = (s, run Φ s' ω m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change mark Φ (run (mark Φ) (s, s') ω m, ω m) = _
    rw [ih]; rfl

theorem measurable_mark (hΦ : Measurable Φ) : Measurable (mark Φ) :=
  (measurable_fst.comp measurable_fst).prodMk (hΦ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

/-- The noise of step `m` is independent of the start and of the state at time `m`. -/
theorem pair_law (hΦ : Measurable Φ) (m : ℕ) :
    (μ.prod (seqL N)).map (fun p => ((p.1, run Φ p.1 p.2 m), p.2 m)) =
      ((μ.prod (seqL N)).map fun p => (p.1, run Φ p.1 p.2 m)).prod N := by
  have md : Measurable fun s : S => (s, s) := measurable_id.prodMk measurable_id
  haveI : IsProbabilityMeasure (μ.map fun s => (s, s)) :=
    (Measure.isProbabilityMeasure_map_iff md.aemeasurable).mpr inferInstance
  have mm := measurable_mark hΦ
  have l := run_law (N := N) (μ := μ.map fun s => (s, s)) mm m
  have e1 : (μ.map fun s => (s, s)).prod (seqL N) = (μ.prod (seqL N)).map (Prod.map (fun s => (s, s)) id) := by
    rw [← Measure.map_prod_map _ _ md measurable_id, Measure.map_id]
  have m1 : Measurable fun p : (S × S) × (ℕ → Θ) => (run (mark Φ) p.1 p.2 m, p.2 m) :=
    (measurable_run mm m).prodMk ((measurable_pi_apply m).comp measurable_snd)
  rw [e1, Measure.map_map m1 (md.prodMap measurable_id)] at l
  have e2 : (fun p : (S × S) × (ℕ → Θ) => (run (mark Φ) p.1 p.2 m, p.2 m)) ∘ Prod.map (fun s : S => (s, s)) id =
      fun p : S × (ℕ → Θ) => ((p.1, run Φ p.1 p.2 m), p.2 m) := by
    funext p
    change (run (mark Φ) (p.1, p.1) p.2 m, p.2 m) = _
    rw [run_mark]
  rw [e2] at l
  haveI := prob_iter (N := N) (μ := μ.map fun s => (s, s)) mm m
  have m2 : Measurable fun p : S × (ℕ → Θ) => ((p.1, run Φ p.1 p.2 m), p.2 m) :=
    (measurable_fst.prodMk (measurable_run hΦ m)).prodMk ((measurable_pi_apply m).comp measurable_snd)
  have l1 := congrArg (fun ν : Measure ((S × S) × Θ) => ν.map Prod.fst) l
  beta_reduce at l1
  rw [Measure.map_map measurable_fst m2, Measure.map_fst_prod, measure_univ, one_smul] at l1
  rw [l, ← l1]; rfl

/-- **Geometric autocovariances** of a function that one step multiplies by `ρ` on average. -/
theorem geometric (hΦ : Measurable Φ) (hμ : Stat Φ N μ) {F f : S → ℝ} (mF : Measurable F) (hF : MemLp F 2 μ) (mf : Measurable f)
    (hf : MemLp f 2 μ) {ρ : ℝ} (h : ∀ s, ∫ w, f (Φ (s, w)) ∂N = ρ * f s) (k : ℕ) :
    ∫ p, F p.1 * f (run Φ p.1 p.2 k) ∂μ.prod (seqL N) = ρ ^ k * ∫ s, F s * f s ∂μ := by
  have mp0 : MeasurePreserving (Prod.fst : S × (ℕ → Θ) → S) (μ.prod (seqL N)) μ := measurePreserving_fst
  have mpk : ∀ m, MeasurePreserving (fun p : S × (ℕ → Θ) => run Φ p.1 p.2 m) (μ.prod (seqL N)) μ := fun m => by
    have m1 : Measurable fun p : S × (ℕ → Θ) => (run Φ p.1 p.2 m, p.2 m) :=
      (measurable_run hΦ m).prodMk ((measurable_pi_apply m).comp measurable_snd)
    have l := congrArg (fun ν : Measure (S × Θ) => ν.map Prod.fst) (run_law (N := N) (μ := μ) hΦ m)
    beta_reduce at l
    rw [Measure.map_map measurable_fst m1, Stat.iter hμ, Measure.map_fst_prod, measure_univ, one_smul] at l
    exact ⟨measurable_run hΦ m, l⟩
  have I : ∀ m, Integrable (fun p : S × (ℕ → Θ) => F p.1 * f (run Φ p.1 p.2 m)) (μ.prod (seqL N)) := fun m =>
    (hF.comp_measurePreserving mp0).integrable_mul (hf.comp_measurePreserving (mpk m))
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    have := integral_map (μ := μ.prod (seqL N)) (φ := Prod.fst) (f := fun s => F s * f s) measurable_fst.aemeasurable
      (mF.mul mf).aestronglyMeasurable
    rw [mp0.map_eq] at this
    exact this.symm
  | succ k ih =>
    obtain ⟨G, hG⟩ : ∃ G : (S × S) × Θ → ℝ, G = fun q => F q.1.1 * f (Φ (q.1.2, q.2)) := ⟨_, rfl⟩
    have mG : Measurable G := by
      rw [hG]
      exact (mF.comp (measurable_fst.comp measurable_fst)).mul
        (mf.comp (hΦ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have m1 : Measurable fun p : S × (ℕ → Θ) => (p.1, run Φ p.1 p.2 k) := measurable_fst.prodMk (measurable_run hΦ k)
    have m2 : Measurable fun p : S × (ℕ → Θ) => ((p.1, run Φ p.1 p.2 k), p.2 k) :=
      m1.prodMk ((measurable_pi_apply k).comp measurable_snd)
    haveI : IsProbabilityMeasure ((μ.prod (seqL N)).map fun p => (p.1, run Φ p.1 p.2 k)) :=
      (Measure.isProbabilityMeasure_map_iff m1.aemeasurable).mpr inferInstance
    have e : (fun p : S × (ℕ → Θ) => F p.1 * f (run Φ p.1 p.2 (k + 1))) = fun p => G ((p.1, run Φ p.1 p.2 k), p.2 k) := by
      rw [hG]; rfl
    have IG : Integrable G (((μ.prod (seqL N)).map fun p => (p.1, run Φ p.1 p.2 k)).prod N) := by
      rw [← pair_law hΦ k, integrable_map_measure mG.aestronglyMeasurable m2.aemeasurable]
      have := I (k + 1)
      rw [e] at this
      exact this
    rw [e, ← integral_map (φ := fun p : S × (ℕ → Θ) => ((p.1, run Φ p.1 p.2 k), p.2 k)) m2.aemeasurable mG.aestronglyMeasurable,
      pair_law hΦ k, integral_prod _ IG]
    have e2 : ∀ s : S × S, ∫ w, G (s, w) ∂N = ρ * (F s.1 * f s.2) := fun s => by
      rw [hG]
      simp only
      rw [integral_const_mul, h]; ring
    simp only [e2]
    have m3 : Measurable fun s : S × S => F s.1 * f s.2 := (mF.comp measurable_fst).mul (mf.comp measurable_snd)
    rw [integral_const_mul, integral_map m1.aemeasurable m3.aestronglyMeasurable, ih, pow_succ]
    ring

end general

/-! ### The stationary Langevin chain -/

variable {A : Type} [MeasurableSpace A] {Λ : Measure A} [IsProbabilityMeasure Λ] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {r : ℕ} {γ ϑ₀ : ℝ} {c : Fin r → ℝ} {ang : A → ℝ}

/-- The endpoint of coordinate `j` from the position `x`, for a given angle. -/
theorem given (hB : Good B P) (hγ : 0 < γ) {j : Fin r} (hc : c j ^ 2 = 2 * γ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) {f : ℝ → ℝ}
    (mf : Measurable f) : ∫ y, f (sol γ (c j) B ![x, y.1 j] (y.2 j) t 0) ∂(γv r).prod (Measure.pi fun _ : Fin r => P) =
      ∫ ξ, f (C γ t * x + √(1 - C γ t ^ 2) * ξ) ∂gaussianReal 0 1 := by
  rw [← endpoint_from hγ.le hc hB.law (sol_isSolution γ (c j) hB) ht x mf]
  have ms : Measurable fun q : ℝ × Ω => f (sol γ (c j) B ![x, q.1] q.2 t 0) :=
    mf.comp (measurable_pi_iff.mp (meas_sol hB hγ (c j) (t := fun _ : ℝ × Ω => t) (x := fun _ => x) measurable_const
      measurable_const measurable_fst measurable_snd) 0)
  have l1 : (γv r).map (fun y => y j) = gaussianReal 0 1 := (measurePreserving_eval (fun _ : Fin r => gaussianReal 0 1) j).map_eq
  have l2 : (Measure.pi fun _ : Fin r => P).map (fun ω => ω j) = P := (measurePreserving_eval (fun _ : Fin r => P) j).map_eq
  have lj : ((γv r).prod (Measure.pi fun _ : Fin r => P)).map (Prod.map (fun y => y j) fun ω => ω j) =
      (gaussianReal 0 1).prod P := by
    rw [← Measure.map_prod_map _ _ (measurable_pi_apply j) (measurable_pi_apply j), l1, l2]
  have mj : Measurable (Prod.map (fun y : Fin r → ℝ => y j) fun ω : Fin r → Ω => ω j) :=
    (measurable_pi_apply j).prodMap (measurable_pi_apply j)
  have k1 := integral_map (μ := (γv r).prod (Measure.pi fun _ : Fin r => P)) mj.aemeasurable ms.aestronglyMeasurable
  rw [lj] at k1
  refine k1.symm.trans ?_
  -- the same integral with the start law `fresh (dirac x)`
  have mv : Measurable fun v : ℝ => (![x, v] : Fin 2 → ℝ) := measurable_pair.comp measurable_prodMk_left
  have l3 : (fresh (Measure.dirac x)).prod P = ((gaussianReal 0 1).prod P).map
    (Prod.map (fun v : ℝ => (![x, v] : Fin 2 → ℝ)) id) := by
    rw [← Measure.map_prod_map _ _ mv measurable_id, Measure.map_id, fresh, Measure.dirac_prod,
      Measure.map_map measurable_pair measurable_prodMk_left]
    rfl
  have ms2 : Measurable fun p : (Fin 2 → ℝ) × Ω => f (sol γ (c j) B p.1 p.2 t 0) :=
    mf.comp ((measurable_pi_apply (0 : Fin 2)).comp ((measurable_sol hB hγ (c j)).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))))
  rw [l3, integral_map (mv.prodMap measurable_id).aemeasurable ms2.aestronglyMeasurable]
  rfl

theorem measurable_end (hB : Good B P) (hγ : 0 < γ) (ma : Measurable ang) (x : Fin r → ℝ) (j : Fin r) :
    Measurable fun q => Gc γ c B ang (x, q) j :=
  ((measurable_pi_apply j).comp (measurable_Gc (c := c) hB hγ ma)).comp measurable_prodMk_left

/-- **The next endpoint** of coordinate `j` is `C(ϑ) x_j + (1 - C(ϑ)²)^(1/2) ξ` with `ϑ` of law `Λ` and an independent
`ξ ~ N(0, 1)`. -/
theorem next (hB : Good B P) (hγ : 0 < γ) (ma : Measurable ang) (h0 : ∀ a, 0 ≤ ang a) {j : Fin r} (hc : c j ^ 2 = 2 * γ)
    (x : Fin r → ℝ) {f : ℝ → ℝ} (mf : Measurable f) (I : Integrable (fun q => f (Gc γ c B ang (x, q) j)) (inB Λ P r)) :
    ∫ q, f (Gc γ c B ang (x, q) j) ∂inB Λ P r = Schemes.T Λ (fun a => C γ (ang a)) f (x j) := by
  rw [inB] at I ⊢
  rw [integral_prod _ I, Schemes.T]
  refine integral_congr_ae (.of_forall fun a => ?_)
  exact given hB hγ hc (h0 a) (x j) mf

/-- The endpoint from a fixed start has a second moment. -/
theorem end_memLp (hB : Good B P) (hγ : 0 < γ) (ma : Measurable ang) (h0 : 0 < ϑ₀) (ha : ∀ a, ϑ₀ ≤ ang a)
    (hc : ∀ j, c j ^ 2 = 2 * γ) (x : Fin r → ℝ) (j : Fin r) : MemLp (fun q => Gc γ c B ang (x, q) j) 2 (inB Λ P r) := by
  have m := measurable_end (c := c) hB hγ ma x j
  refine (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr ⟨(m.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)]
  have h := Gc_sq (Λ := Λ) (c := c) (T := fun _ : Fin r => 1) (S₀ := 1) hB hγ ma h0 ha le_rfl (fun _ => zero_le_one)
    (fun _ => le_rfl)
    (fun j => by rw [hc, mul_one]) j x
  exact h.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)

/-- **First-order autoregressions**: the mean of the next `x_j` is `E C(ϑ)` times `x_j`, and the mean of the next `x_j ^ 2 - 1`
is `E C(ϑ)²` times `x_j ^ 2 - 1`. -/
theorem autoregression (hB : Good B P) (hγ : 0 < γ) (ma : Measurable ang) (h0 : 0 < ϑ₀) (ha : ∀ a, ϑ₀ ≤ ang a)
    (hc : ∀ j, c j ^ 2 = 2 * γ) (x : Fin r → ℝ) (j : Fin r) :
    ∫ q, Gc γ c B ang (x, q) j ∂inB Λ P r = (∫ a, C γ (ang a) ∂Λ) * x j ∧
      ∫ q, (Gc γ c B ang (x, q) j ^ 2 - 1) ∂inB Λ P r = (∫ a, C γ (ang a) ^ 2 ∂Λ) * (x j ^ 2 - 1) := by
  have h := end_memLp (Λ := Λ) hB hγ ma h0 ha hc x j
  have p0 : ∀ a, 0 ≤ ang a := fun a => h0.le.trans (ha a)
  constructor
  · rw [next hB hγ ma p0 (hc j) x (f := fun y => y) measurable_id (h.integrable (by norm_num)), Schemes.T_id]
  · rw [next hB hγ ma p0 (hc j) x (f := fun y => y ^ 2 - 1) (by fun_prop) (h.integrable_sq.sub (integrable_const _)),
      Schemes.T_sq fun a => C_sq_le hγ.le (p0 a)]

theorem gauss_line : Reference.gauss ℝ 1 = gaussianReal 0 1 := by
  rw [Reference.gauss, stdGaussian_line]
  simp

/-- Second moments of `x_j` and `x_j ^ 2 - 1` under independent standard normal positions. -/
theorem moments (j : Fin r) : MemLp (fun x : Fin r → ℝ => x j) 2 (Measure.pi fun _ : Fin r => Reference.gauss ℝ 1) ∧
    MemLp (fun x : Fin r → ℝ => x j ^ 2 - 1) 2 (Measure.pi fun _ : Fin r => Reference.gauss ℝ 1) := by
  rw [gauss_line]
  have mp := measurePreserving_eval (fun _ : Fin r => gaussianReal 0 1) j
  have h2 : MemLp (fun w : ℝ => w) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)
  have i4 : Integrable (fun w : ℝ => w ^ 4) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal' (μ := 0) (v := 1) (4 : ℕ) (by simp)).integrable_norm_pow (by norm_num)
    refine this.congr (.of_forall fun w => ?_)
    simp only [id, Real.norm_eq_abs]
    exact Even.pow_abs (by decide) w
  have h4 : MemLp (fun w : ℝ => w ^ 2 - 1) 2 (gaussianReal 0 1) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
    have := (i4.sub (h2.integrable_sq.const_mul 2)).add (integrable_const (1 : ℝ))
    refine this.congr (.of_forall fun w => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  exact ⟨h2.comp_measurePreserving mp, h4.comp_measurePreserving mp⟩

/-- **`thm:records`**: in the stationary Langevin chain with full refreshes at the angles `ang a`, `a ~ Λ`, and `C_jj = 1`, the
autocovariances of the endpoints of `x_j` and of `x_j ^ 2` at lag `k` are `(E C(ϑ)) ^ k` and `(E C(ϑ)²) ^ k` times the variance.
-/
theorem records (hB : Good B P) (hγ : 0 < γ) (ma : Measurable ang) (h0 : 0 < ϑ₀) (ha : ∀ a, ϑ₀ ≤ ang a)
    (hc : ∀ j, c j ^ 2 = 2 * γ) (j : Fin r) (k : ℕ) :
    ∫ p, p.1 j * run (Gc γ c B ang) p.1 p.2 k j ∂(Measure.pi fun _ : Fin r => Reference.gauss ℝ 1).prod (seqL (inB Λ P r)) =
      (∫ a, C γ (ang a) ∂Λ) ^ k * ∫ x, x j * x j ∂(Measure.pi fun _ : Fin r => Reference.gauss ℝ 1) ∧
    ∫ p, (p.1 j ^ 2 - 1) * (run (Gc γ c B ang) p.1 p.2 k j ^ 2 - 1)
        ∂(Measure.pi fun _ : Fin r => Reference.gauss ℝ 1).prod (seqL (inB Λ P r)) =
      (∫ a, C γ (ang a) ^ 2 ∂Λ) ^ k * ∫ x, (x j ^ 2 - 1) * (x j ^ 2 - 1) ∂(Measure.pi fun _ : Fin r => Reference.gauss ℝ 1) := by
  have st := stat_one (Λ := Λ) hB hγ ma (fun a => h0.trans_le (ha a)) hc
  have mG := measurable_Gc (c := c) hB hγ ma
  have m1 : Measurable fun x : Fin r → ℝ => x j := measurable_pi_apply j
  have m2 : Measurable fun x : Fin r → ℝ => x j ^ 2 - 1 := (m1.pow_const 2).sub_const 1
  obtain ⟨h1, h2⟩ := moments (r := r) j
  exact ⟨geometric mG st m1 h1 m1 h1 (fun x => (autoregression hB hγ ma h0 ha hc x j).1) k,
    geometric mG st m2 h2 m2 h2 (fun x => (autoregression hB hγ ma h0 ha hc x j).2) k⟩

end RTS.CoordRecords
