import RTS.Concentration.Coordinates.LimitChainBrownian
import RTS.Dynamics.LinearLangevin.LangevinFullRefresh

/-!
# The Langevin equation with full velocity refreshes (paper: `ass:F`, `thm:records`, `prop:temperatures`(iii))

The chain of the positions of `r` coordinates at the refreshes. Between two refreshes every coordinate solves its Langevin
equation from a fresh standard normal velocity, with its own Brownian motion. The coordinates share the angles.

* `exists_unique`: for angles `≥ ϑ₀ > 0` there is exactly one stationary law, and it has finite second moments.
* `stat_pi`: a product law is stationary if its factors are stationary for every angle.
* `stat_one`, `stat_angle`: the stationary law for unit temperature, and the one for a fixed angle.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace RTS.CoordLangevinCycle

open Langevin CoordPath CoordMoment CoordCycleChain CoordRefreshLimit CoordRefreshSecond CoordBrownian CoordAffine

section defs

variable {A : Type} {r m : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- The noise of one trajectory: the control with law `Λ`, fresh standard normal velocities and independent Brownian motions. -/
noncomputable def inB [MeasurableSpace A] (Λ : Measure A) (P : Measure Ω) [IsProbabilityMeasure P] (r : ℕ) :
    Measure (A × ((Fin r → ℝ) × (Fin r → Ω))) := Λ.prod ((γv r).prod (Measure.pi fun _ => P))

instance [MeasurableSpace A] {Λ : Measure A} [IsProbabilityMeasure Λ] {P : Measure Ω} [IsProbabilityMeasure P] :
    IsProbabilityMeasure (inB Λ P r) := by unfold inB; infer_instance

/-- Coordinate `j` at time `t` of the trajectory that starts at the positions `p.1`: the solution of
`x' = v`, `v' = -x - γ v + c_j W_j'` from the fresh velocity. -/
noncomputable def trL (γ : ℝ) (c : Fin r → ℝ) (B : ℝ≥0 → Ω → ℝ) (p : (Fin r → ℝ) × (A × ((Fin r → ℝ) × (Fin r → Ω))))
    (j : Fin r) (t : ℝ) :
    Fin 2 → ℝ := sol γ (c j) B ![p.1 j, p.2.2.1 j] (p.2.2.2 j) t

/-- The positions at the next refresh, after the angle `ang a`. -/
noncomputable def Gc (γ : ℝ) (c : Fin r → ℝ) (B : ℝ≥0 → Ω → ℝ) (ang : A → ℝ)
    (p : (Fin r → ℝ) × (A × ((Fin r → ℝ) × (Fin r → Ω))))
    (j : Fin r) : ℝ := trL γ c B p j (ang p.2.1) 0

/-- The states at the times `τ` after the refresh, stopped at the end of the trajectory. -/
noncomputable def gc (γ : ℝ) (c : Fin r → ℝ) (B : ℝ≥0 → Ω → ℝ) (ang : A → ℝ) (τ : Fin m → ℝ)
    (p : (Fin r → ℝ) × (A × ((Fin r → ℝ) × (Fin r → Ω)))) (j : Fin r) (q : Fin m) : Fin 2 → ℝ :=
  trL γ c B p j (min (τ q) (ang p.2.1))

end defs

variable {A : Type} [MeasurableSpace A] {Λ : Measure A} [IsProbabilityMeasure Λ] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {r m : ℕ} {γ ϑ₀ : ℝ} {c : Fin r → ℝ} {ang : A → ℝ} {τ : Fin m → ℝ}

/-- Measurability of the solution as a function of its start, its path and the time. -/
theorem meas_sol (hB : Good B P) (hγ : 0 < γ) (c : ℝ) {ι : Type*} [MeasurableSpace ι] {t x v : ι → ℝ} {w : ι → Ω}
    (mt : Measurable t)
    (mx : Measurable x) (mv : Measurable v) (mw : Measurable w) : Measurable fun i => sol γ c B ![x i, v i] (w i) (t i) := by
  have m1 : Measurable fun i => ((![x i, v i] : Fin 2 → ℝ), (w i, t i)) := (CoordInput.vec_meas mx mv).prodMk (mw.prodMk mt)
  have := (measurable_sol hB hγ c).comp m1
  exact this

theorem measurable_trL (hB : Good B P) (hγ : 0 < γ) (j : Fin r) {ι : Type*} [MeasurableSpace ι] {t : ι → ℝ} (mt : Measurable t)
    {p : ι → (Fin r → ℝ) × (A × ((Fin r → ℝ) × (Fin r → Ω)))} (mp : Measurable p) : Measurable fun i => trL γ c B (p i) j
      (t i) := by
  have a1 : Measurable fun i => (p i).1 j := (measurable_pi_apply j).comp (measurable_fst.comp mp)
  have a2 : Measurable fun i => (p i).2.2.1 j :=
    (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp mp)))
  have a3 : Measurable fun i => (p i).2.2.2 j :=
    (measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp mp)))
  exact meas_sol hB hγ (c j) mt a1 a2 a3

theorem measurable_Gc (hB : Good B P) (hγ : 0 < γ) (ma : Measurable ang) : Measurable (Gc γ c B ang) :=
    measurable_pi_iff.mpr fun j =>
  (measurable_pi_apply (0 : Fin 2)).comp (measurable_trL hB hγ j (ma.comp (measurable_fst.comp measurable_snd)) measurable_id)

theorem measurable_gc (hB : Good B P) (hγ : 0 < γ) (ma : Measurable ang) : Measurable (gc γ c B ang τ) :=
    measurable_pi_iff.mpr fun j =>
  measurable_pi_iff.mpr fun _ => measurable_trL hB hγ j
    (measurable_const.min (ma.comp (measurable_fst.comp measurable_snd))) measurable_id

theorem trL_sub (z z' : Fin r → ℝ) (t : A × ((Fin r → ℝ) × (Fin r → Ω))) (j : Fin r) {s : ℝ} (hs : 0 ≤ s) (i : Fin 2) :
    trL γ c B (z, t) j s i - trL γ c B (z', t) j s i = flow γ s i 0 * (z j - z' j) := by
  have h := congrFun (sol_sub (B := B) γ (c j) ![z j, t.2.1 j] ![z' j, t.2.1 j] (t.2.2 j) hs) i
  rw [Pi.sub_apply] at h
  rw [trL, trL, h]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The norm of the first row decreases. -/
theorem row_mono (hγ : 0 ≤ γ) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : C γ t ^ 2 + S γ t ^ 2 ≤ C γ s ^ 2 + S γ s ^ 2 := by
  have h1 := one_sub γ s
  have h2 := one_sub γ t
  have c0 : Continuous fun r => S γ r ^ 2 := (continuous_S γ).pow 2
  have h3 := intervalIntegral.integral_add_adjacent_intervals (c0.intervalIntegrable (μ := volume) 0 s)
    (c0.intervalIntegrable s t)
  have h4 : 0 ≤ ∫ r in s..t, S γ r ^ 2 := intervalIntegral.integral_nonneg h fun r _ => sq_nonneg _
  rw [← h3, mul_add] at h2
  have := mul_nonneg (by positivity : 0 ≤ 2 * γ) h4
  linarith

theorem C_le (hγ : 0 ≤ γ) (h0 : 0 < ϑ₀) (ha : ∀ a, ϑ₀ ≤ ang a) (a : A) : C γ (ang a) ^ 2 ≤ C γ ϑ₀ ^ 2 + S γ ϑ₀ ^ 2 := by
  have := row_mono hγ h0.le (ha a)
  linarith [sq_nonneg (S γ (ang a))]

theorem Gc_lip (hγ : 0 ≤ γ) (h0 : 0 < ϑ₀) (ha : ∀ a, ϑ₀ ≤ ang a) (z z' : Fin r → ℝ) (t : A × ((Fin r → ℝ) × (Fin r → Ω))) :
    ‖Gc γ c B ang (z, t) - Gc γ c B ang (z', t)‖ ≤ √(C γ ϑ₀ ^ 2 + S γ ϑ₀ ^ 2) * ‖z - z'‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [Pi.sub_apply, Gc, Gc, trL_sub z z' t j (h0.le.trans (ha _)), norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (Real.abs_le_sqrt (C_le hγ h0 ha _)) (norm_le_pi_norm (z - z') j) (norm_nonneg _) (Real.sqrt_nonneg _)

theorem flow_le (hγ : 0 ≤ γ) {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) : |flow γ t i 0| ≤ 1 := by
  have h := sq_le_one hγ ht
  have : flow γ t i 0 ^ 2 ≤ 1 := by
    fin_cases i
    · change C γ t ^ 2 ≤ 1; linarith [sq_nonneg (S γ t)]
    · change flow γ t 1 0 ^ 2 ≤ 1
      rw [flow_one_zero, neg_sq]; change S γ t ^ 2 ≤ 1; linarith [sq_nonneg (C γ t)]
  exact (sq_le_one_iff_abs_le_one _).mp this

theorem gc_lip (hγ : 0 ≤ γ) (h0 : 0 < ϑ₀) (ha : ∀ a, ϑ₀ ≤ ang a) (hτ : ∀ q, 0 ≤ τ q) (z z' : Fin r → ℝ)
    (t : A × ((Fin r → ℝ) × (Fin r → Ω))) :
    ‖gc γ c B ang τ (z, t) - gc γ c B ang τ (z', t)‖ ≤ 1 * ‖z - z'‖ := by
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun q =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  have t0 : 0 ≤ min (τ q) (ang t.1) := le_min (hτ q) (h0.le.trans (ha _))
  change ‖trL γ c B (z, t) j (min (τ q) (ang t.1)) i - trL γ c B (z', t) j (min (τ q) (ang t.1)) i‖ ≤ _
  rw [trL_sub z z' t j t0, norm_mul, Real.norm_eq_abs]
  calc _ ≤ 1 * ‖z - z'‖ := mul_le_mul (flow_le hγ t0 i) (norm_le_pi_norm (z - z') j) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-! ### One coordinate -/

/-- Mixtures over the control. -/
theorem mix {S S' Θ : Type*} [MeasurableSpace S] [MeasurableSpace S'] [MeasurableSpace Θ] (μ : Measure S)
    [IsProbabilityMeasure μ]
    (Q : Measure Θ) [IsProbabilityMeasure Q] {F : S × (A × Θ) → S'} (mF : Measurable F) {ρ : Measure S'}
    (h : ∀ a, (μ.prod Q).map (fun p => F (p.1, (a, p.2))) = ρ) : (μ.prod (Λ.prod Q)).map F = ρ := by
  refine Measure.ext_of_lintegral _ fun f mf => ?_
  have m1 : Measurable fun p => f (F p) := mf.comp mF
  have m2 : ∀ x, Measurable fun y : A × Θ => f (F (x, y)) := fun x => m1.comp measurable_prodMk_left
  rw [lintegral_map mf mF, lintegral_prod (fun p => f (F p)) m1.aemeasurable]
  have e1 : ∀ x, ∫⁻ y, f (F (x, y)) ∂Λ.prod Q = ∫⁻ a, ∫⁻ θ, f (F (x, (a, θ))) ∂Q ∂Λ := fun x =>
    lintegral_prod (fun y => f (F (x, y))) (m2 x).aemeasurable
  simp only [e1]
  have m3 : Measurable fun q : (S × A) × Θ => f (F (q.1.1, (q.1.2, q.2))) := m1.comp (by fun_prop)
  rw [lintegral_lintegral_swap (f := fun x a => ∫⁻ θ, f (F (x, (a, θ))) ∂Q) m3.lintegral_prod_right'.aemeasurable]
  have e2 : ∀ a, ∫⁻ x, ∫⁻ θ, f (F (x, (a, θ))) ∂Q ∂μ = ∫⁻ y, f y ∂ρ := fun a => by
    have m4 : Measurable fun p : S × Θ => F (p.1, (a, p.2)) := mF.comp (by fun_prop)
    rw [← h a, lintegral_map mf m4, lintegral_prod (fun p : S × Θ => f (F (p.1, (a, p.2)))) (mf.comp m4).aemeasurable]
  simp only [e2, lintegral_const, measure_univ, mul_one]

/-- A map that acts on each component of three independent families. -/
theorem prod_three {X Y W U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W] [MeasurableSpace U]
    (l : Fin r → Measure X)
    [∀ j, IsProbabilityMeasure (l j)] (α : Measure Y) [IsProbabilityMeasure α] (β : Measure W) [IsProbabilityMeasure β]
    {f : Fin r → X × (Y × W) → U} (mf : ∀ j, Measurable (f j)) :
    ((Measure.pi l).prod ((Measure.pi fun _ : Fin r => α).prod (Measure.pi fun _ : Fin r => β))).map
      (fun p j => f j (p.1 j, (p.2.1 j, p.2.2 j))) = Measure.pi fun j => ((l j).prod (α.prod β)).map (f j) := by
  have hA := measurePreserving_arrowProdEquivProdArrow X (Y × W) (Fin r) l (fun _ => α.prod β)
  have hC := measurePreserving_arrowProdEquivProdArrow Y W (Fin r) (fun _ => α) (fun _ => β)
  have mF : Measurable fun (p : (Fin r → X) × ((Fin r → Y) × (Fin r → W))) (j : Fin r) => f j (p.1 j, (p.2.1 j, p.2.2 j)) :=
    measurable_pi_iff.mpr fun j => by
      have m1 : Measurable fun p : (Fin r → X) × ((Fin r → Y) × (Fin r → W)) => (p.1 j, (p.2.1 j, p.2.2 j)) :=
        ((measurable_pi_apply j).comp measurable_fst).prodMk
          (((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)))
      exact (mf j).comp m1
  have e2 : ((Measure.pi l).prod ((Measure.pi fun _ : Fin r => α).prod (Measure.pi fun _ : Fin r => β))) =
      (Measure.pi fun j => (l j).prod (α.prod β)).map
        (Prod.map id (MeasurableEquiv.arrowProdEquivProdArrow Y W (Fin r)) ∘ MeasurableEquiv.arrowProdEquivProdArrow X (Y × W)
          (Fin r)) := by
    rw [← Measure.map_map (measurable_id.prodMap hC.measurable) hA.measurable, hA.map_eq,
      ← Measure.map_prod_map _ _ measurable_id hC.measurable, Measure.map_id, hC.map_eq]
  haveI : ∀ j, IsProbabilityMeasure (((l j).prod (α.prod β)).map (f j)) :=
    fun j => (Measure.isProbabilityMeasure_map_iff (mf j).aemeasurable).mpr inferInstance
  rw [e2, Measure.map_map mF ((measurable_id.prodMap hC.measurable).comp hA.measurable),
    ← Measure.pi_map_pi (μ := fun j => (l j).prod (α.prod β)) (f := f) fun j => (mf j).aemeasurable]
  rfl

/-- The product of the start laws, the fresh velocities and the Brownian motions as a product over the coordinates. -/
theorem prod_law {t : ℝ} (hB : Good B P) (hγ : 0 < γ) (l : Fin r → Measure ℝ) [∀ j, IsProbabilityMeasure (l j)] :
    ((Measure.pi l).prod ((γv r).prod (Measure.pi fun _ => P))).map (fun p j => sol γ (c j) B ![p.1 j, p.2.1 j] (p.2.2 j) t 0) =
      Measure.pi fun j => ((fresh (l j)).prod P).map fun p => sol γ (c j) B p.1 p.2 t 0 := by
  have ms : ∀ j, Measurable fun p : (Fin 2 → ℝ) × Ω => sol γ (c j) B p.1 p.2 t 0 := fun j =>
    (measurable_pi_apply (0 : Fin 2)).comp ((measurable_sol hB hγ (c j)).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  have mf : ∀ j, Measurable fun p : ℝ × (ℝ × Ω) => sol γ (c j) B ![p.1, p.2.1] p.2.2 t 0 := fun j =>
    measurable_pi_iff.mp (meas_sol hB hγ (c j) (t := fun _ : ℝ × (ℝ × Ω) => t) measurable_const measurable_fst
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)) 0
  have e1 : ∀ j, ((fresh (l j)).prod P).map (fun p => sol γ (c j) B p.1 p.2 t 0) =
      ((l j).prod ((gaussianReal 0 1).prod P)).map fun p => sol γ (c j) B ![p.1, p.2.1] p.2.2 t 0 := fun j => by
    have a1 : (fresh (l j)).prod P = (((l j).prod (gaussianReal 0 1)).prod P).map
      (Prod.map (fun q : ℝ × ℝ => ![q.1, q.2]) id) := by
      rw [← Measure.map_prod_map _ _ measurable_pair measurable_id, Measure.map_id]; rfl
    rw [a1, Measure.map_map (ms j) (measurable_pair.prodMap measurable_id), ← Measure.prodAssoc_prod,
      Measure.map_map (mf j) MeasurableEquiv.prodAssoc.measurable]
    rfl
  simp only [e1]
  exact prod_three l (gaussianReal 0 1) P mf

/-- **Product laws.** If the law `l j` is stationary for coordinate `j` at every angle, then the product is stationary. -/
theorem stat_pi (hB : Good B P) (hγ : 0 < γ) (ma : Measurable ang) (l : Fin r → Measure ℝ) [∀ j, IsProbabilityMeasure (l j)]
    (h : ∀ a j, ((fresh (l j)).prod P).map (fun p => sol γ (c j) B p.1 p.2 (ang a) 0) = l j) :
    Stat (Gc γ c B ang) (inB Λ P r) (Measure.pi l) := by
  refine mix (Measure.pi l) ((γv r).prod (Measure.pi fun _ => P)) (measurable_Gc hB hγ ma) fun a => ?_
  refine (prod_law (t := ang a) hB hγ l).trans ?_
  simp only [h]

/-- The mean square of the endpoint from a fixed start. -/
theorem end_sq (hB : Good B P) (hγ : 0 < γ) {c₀ T : ℝ} (hT : 0 ≤ T) (hc : c₀ ^ 2 = 2 * γ * T) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ∫⁻ v, ∫⁻ ω, ENNReal.ofReal ((sol γ c₀ B ![x, v] ω t 0) ^ 2) ∂P ∂gaussianReal 0 1 =
      ENNReal.ofReal ((C γ t * x) ^ 2 + added γ T t) := by
  have h := endpoint hγ.le hT hc hB.law (sol_isSolution γ c₀ hB) ht (Measure.dirac x)
  have ms : Measurable fun p : (Fin 2 → ℝ) × Ω => sol γ c₀ B p.1 p.2 t 0 :=
    (measurable_pi_apply (0 : Fin 2)).comp ((measurable_sol hB hγ c₀).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  have mq : Measurable fun y : ℝ => ENNReal.ofReal (y ^ 2) := by fun_prop
  have k := congrArg (fun μ : Measure ℝ => ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ) h
  beta_reduce at k
  have mg : Measurable fun z : Fin 2 → ℝ => ∫⁻ ω, ENNReal.ofReal ((sol γ c₀ B z ω t 0) ^ 2) ∂P :=
    (mq.comp ms).lintegral_prod_right'
  have mg2 : Measurable fun q : ℝ × ℝ => ∫⁻ ω, ENNReal.ofReal ((sol γ c₀ B ![q.1, q.2] ω t 0) ^ 2) ∂P := mg.comp measurable_pair
  rw [lintegral_map mq ms, lintegral_prod (fun p : (Fin 2 → ℝ) × Ω => ENNReal.ofReal ((sol γ c₀ B p.1 p.2 t 0) ^ 2))
    (mq.comp ms).aemeasurable,
    fresh, lintegral_map mg measurable_pair, Measure.dirac_prod, lintegral_map mg2 measurable_prodMk_left] at k
  refine k.trans ?_
  have ma : Measurable fun p : ℝ × ℝ => C γ t • p.1 + √(added γ T t) • p.2 := by fun_prop
  have mq2 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((C γ t • p.1 + √(added γ T t) • p.2) ^ 2) := mq.comp ma
  rw [Reference.arStep, lintegral_map mq ma, stdGaussian_line, Measure.dirac_prod, lintegral_map mq2 measurable_prodMk_left]
  refine (lintegral_congr fun w => ?_).trans (gauss_sq (C γ t * x) √(added γ T t)) |>.trans ?_
  · simp only [smul_eq_mul]
  · rw [Real.sq_sqrt (added_nonneg hγ.le hT ht)]

/-- The drift inequality for the squares. -/
theorem Gc_sq (hB : Good B P) (hγ : 0 < γ) (ma : Measurable ang) (h0 : 0 < ϑ₀) (ha : ∀ a, ϑ₀ ≤ ang a) {T : Fin r → ℝ} {S₀ : ℝ}
    (S1 : 1 ≤ S₀)
    (hT : ∀ j, 0 ≤ T j) (hS : ∀ j, T j ≤ S₀) (hc : ∀ j, c j ^ 2 = 2 * γ * T j) (j : Fin r) (x : Fin r → ℝ) :
    ∫⁻ t, ENNReal.ofReal ((Gc γ c B ang (x, t) j) ^ 2) ∂inB Λ P r ≤
      ENNReal.ofReal S₀ + ENNReal.ofReal (C γ ϑ₀ ^ 2 + S γ ϑ₀ ^ 2) * ENNReal.ofReal ((x j) ^ 2) := by
  have mG : Measurable fun t => ENNReal.ofReal ((Gc γ c B ang (x, t) j) ^ 2) :=
    ((((measurable_pi_apply j).comp (measurable_Gc (c := c) hB hγ ma)).comp measurable_prodMk_left).pow_const 2).ennreal_ofReal
  rw [inB, lintegral_prod _ mG.aemeasurable]
  refine sup_int fun a => ?_
  have t0 : 0 ≤ ang a := h0.le.trans (ha a)
  have m1 : Measurable fun y : (Fin r → ℝ) × (Fin r → Ω) => ENNReal.ofReal ((Gc γ c B ang (x, a, y) j) ^ 2) :=
    mG.comp measurable_prodMk_left
  have ms : Measurable fun q : ℝ × Ω => ENNReal.ofReal ((sol γ (c j) B ![x j, q.1] q.2 (ang a) 0) ^ 2) := by
    have m2 := measurable_pi_iff.mp (meas_sol hB hγ (c j) (t := fun _ : ℝ × Ω => ang a) (x := fun _ => x j) measurable_const
      measurable_const measurable_fst measurable_snd) 0
    exact (m2.pow_const 2).ennreal_ofReal
  have l1 : (γv r).map (fun y => y j) = gaussianReal 0 1 := (measurePreserving_eval (fun _ : Fin r => gaussianReal 0 1) j).map_eq
  have l2 : (Measure.pi fun _ : Fin r => P).map (fun ω => ω j) = P := (measurePreserving_eval (fun _ : Fin r => P) j).map_eq
  have lj : ((γv r).prod (Measure.pi fun _ : Fin r => P)).map (Prod.map (fun y => y j) fun ω => ω j) =
    (gaussianReal 0 1).prod P := by
    rw [← Measure.map_prod_map _ _ (measurable_pi_apply j) (measurable_pi_apply j), l1, l2]
  have mj : Measurable (Prod.map (fun y : Fin r → ℝ => y j) fun ω : Fin r → Ω => ω j) := (measurable_pi_apply j).prodMap
    (measurable_pi_apply j)
  have e : ∫⁻ y, ENNReal.ofReal ((Gc γ c B ang (x, a, y) j) ^ 2) ∂(γv r).prod (Measure.pi fun _ => P) =
      ∫⁻ v, ∫⁻ ω, ENNReal.ofReal ((sol γ (c j) B ![x j, v] ω (ang a) 0) ^ 2) ∂P ∂gaussianReal 0 1 := by
    rw [← lintegral_prod (fun q : ℝ × Ω => ENNReal.ofReal ((sol γ (c j) B ![x j, q.1] q.2 (ang a) 0) ^ 2)) ms.aemeasurable, ← lj,
      lintegral_map ms mj]
    rfl
  rw [e, end_sq hB hγ (hT j) (hc j) t0 (x j)]
  have a1 := C_le hγ.le h0 ha a
  have a2 := sq_le_one hγ.le t0
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by linarith) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a3 : (C γ (ang a) * x j) ^ 2 ≤ (C γ ϑ₀ ^ 2 + S γ ϑ₀ ^ 2) * x j ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right a1 (sq_nonneg _)
  have a4 : added γ (T j) (ang a) ≤ S₀ := by
    rw [added]
    have b1 := mul_le_mul_of_nonneg_right (hS j) (by linarith : 0 ≤ 1 - C γ (ang a) ^ 2 - S γ (ang a) ^ 2)
    have b2 := le_mul_of_one_le_left (sq_nonneg (S γ (ang a))) S1
    have b3 : 0 ≤ S₀ * C γ (ang a) ^ 2 := by positivity
    nlinarith
  linarith

/-- **Exactly one stationary law** of the positions at the refreshes, for all angles `≥ ϑ₀ > 0` and all temperatures `T j ≥ 0`.
-/
theorem exists_unique (hB : Good B P) (hγ : 0 < γ) (ma : Measurable ang) (h0 : 0 < ϑ₀) (ha : ∀ a, ϑ₀ ≤ ang a) {T : Fin r → ℝ}
    (hT : ∀ j, 0 ≤ T j) (hc : ∀ j, c j ^ 2 = 2 * γ * T j) :
    (∃ ν : Measure (Fin r → ℝ), IsProbabilityMeasure ν ∧ Stat (Gc γ c B ang) (inB Λ P r) ν) ∧
      ∀ ν ν' : Measure (Fin r → ℝ), IsProbabilityMeasure ν → IsProbabilityMeasure ν' → Stat (Gc γ c B ang) (inB Λ P r) ν →
        Stat (Gc γ c B ang) (inB Λ P r) ν' → ν = ν' := by
  have ρ1 := norm_lt hγ h0
  have ρ0 : 0 ≤ C γ ϑ₀ ^ 2 + S γ ϑ₀ ^ 2 := by positivity
  have q1 : √(C γ ϑ₀ ^ 2 + S γ ϑ₀ ^ 2) < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ρ0 ρ1
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = 1 + ∑ j, T j := ⟨_, rfl⟩
  have S1 : 1 ≤ S₀ := by rw [hS₀]; linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hT j]
  have hS : ∀ j, T j ≤ S₀ := fun j => by
    rw [hS₀]; linarith [Finset.single_le_sum (f := T) (fun j _ => hT j) (Finset.mem_univ j)]
  refine ⟨(exists_stat_sq (measurable_Gc hB hγ ma) (Gc_lip hγ.le h0 ha) (by linarith : 0 ≤ S₀) ρ0 ρ1
    fun j x => Gc_sq hB hγ ma h0 ha S1 hT hS hc j x).1, fun ν ν' _ _ h1 h2 => ?_⟩
  exact unique (measurable_Gc hB hγ ma) (Gc_lip hγ.le h0 ha) (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) q1)
    (fun z z' t m => run_lip (Real.sqrt_nonneg _) (Gc_lip hγ.le h0 ha) z z' t m) h1 h2

/-- **Unit temperature**: independent standard normal positions are stationary for every law of the angles. -/
theorem stat_one (hB : Good B P) (hγ : 0 < γ) (ma : Measurable ang) (ha : ∀ a, 0 < ang a) (hc : ∀ j, c j ^ 2 = 2 * γ) :
    Stat (Gc γ c B ang) (inB Λ P r) (Measure.pi fun _ => Reference.gauss ℝ 1) :=
  stat_pi hB hγ ma _ fun a j => (full_refresh_one hγ (hc j) hB.law (sol_isSolution γ (c j) hB) (ha a) _).mpr rfl

/-- **A fixed angle** `ϑ`: independent positions with variances `1 + (T_j - 1) Υ(ϑ)` are stationary. -/
theorem stat_angle (hB : Good B P) (hγ : 0 < γ) {ϑ : ℝ} (hϑ : 0 < ϑ) {T : Fin r → ℝ} (hT : ∀ j, 0 ≤ T j)
    (hc : ∀ j, c j ^ 2 = 2 * γ * T j) :
    Stat (Gc γ c B fun _ : A => ϑ) (inB Λ P r) (Measure.pi fun j => Reference.gauss ℝ √(1 + (T j - 1) * dilution γ ϑ)) :=
  stat_pi hB hγ measurable_const _ fun _ j => (full_refresh hγ (hT j) (hc j) hB.law (sol_isSolution γ (c j) hB) hϑ _).mpr rfl

end RTS.CoordLangevinCycle
