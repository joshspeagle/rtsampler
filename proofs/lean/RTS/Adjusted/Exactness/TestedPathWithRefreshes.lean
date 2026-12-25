import RTS.Adjusted.Exactness.AdjustedKernel
import RTS.Adjusted.Exactness.FullPartialRefresh

/-!
# A path with refreshes inside and one test, as a Markov kernel (paper: `thm:general`(iii), `thm:refresh`(ii))

`tested l` runs the segments of `l` from `(z, 0)`, which gives an end point and the sum `W` of the energy errors. It
moves to the end point with probability `min {1, e^{-W}}` and to `R z` otherwise. The proof draws the running value `w` from
`e^w dw` on `w < 0` at the start. The final value is then negative with probability `min {1, e^{-W}}` (`tail`), and
`Refresh.tested_path_invariant` applies.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped ENNReal

namespace RTS.TestedPath

open ExactChain

variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ] {R : Z → Z}

/-- The segments of the list, in order. -/
noncomputable def runK : List (Kernel (Z × ℝ) (Z × ℝ)) → Kernel (Z × ℝ) (Z × ℝ)
  | [] => Kernel.id
  | κ :: l => runK l ∘ₖ κ

theorem run_eq (l : List (Kernel (Z × ℝ) (Z × ℝ))) {G : Z × ℝ → ℝ≥0∞} (hG : Measurable G) (y : Z × ℝ) :
    run l G y = ∫⁻ y', G y' ∂runK l y := by
  induction l generalizing y with
  | nil => rw [runK, Kernel.id_apply, lintegral_dirac' _ hG]; rfl
  | cons κ l ih =>
    rw [runK, Kernel.lintegral_comp _ _ _ hG]
    exact lintegral_congr fun y' => ih y'

theorem markov_runK (l : List (Kernel (Z × ℝ) (Z × ℝ))) (hl : ∀ κ ∈ l, IsMarkovKernel κ) : IsMarkovKernel (runK l) := by
  induction l with
  | nil => rw [runK]; infer_instance
  | cons κ l ih =>
    have : IsMarkovKernel κ := hl κ (by simp)
    have := ih fun κ' h => hl κ' (by simp [h])
    rw [runK]; infer_instance

/-- A segment is self-dual, and the energy error that it adds does not depend on the running value. -/
structure Segment (ρ : Measure Z) (R : Z → Z) (κ : Kernel (Z × ℝ) (Z × ℝ)) : Prop where
  markov : IsMarkovKernel κ
  dual : SelfDual ρ R κ
  shift : ∀ (z : Z) (w : ℝ) {G : Z × ℝ → ℝ≥0∞}, Measurable G → ∫⁻ y, G y ∂κ (z, w) = ∫⁻ y, G (y.1, w + y.2) ∂κ (z, 0)

theorem measurable_shift (w : ℝ) {G : Z × ℝ → ℝ≥0∞} (hG : Measurable G) : Measurable fun y : Z × ℝ => G (y.1, w + y.2) :=
  hG.comp (measurable_fst.prodMk (measurable_snd.const_add w))

/-- A step of a reversal-paired family with fresh randomness. -/
theorem segment_step {B : Type*} [MeasurableSpace B] {Ξ : Measure B} [IsProbabilityMeasure Ξ] {Ψ : B → Z → Z} {ι : B → B}
    {V : B → Z → ℝ} (h : Paired ρ Ξ Ψ R ι V) : Segment ρ R (batchK Ξ Ψ V) where
  markov := isMarkov_batchK h.measΨ h.measW
  dual := selfDual_batch h
  shift z w G hG := by
    rw [lintegral_batchK h.measΨ h.measW hG, lintegral_batchK h.measΨ h.measW (measurable_shift w hG)]
    simp only [zero_add]

/-- A refresh: `ρ(dz) O(z, dz')` is symmetric and `O(R z, R A) = O(z, A)`. -/
theorem segment_refresh {O : Kernel Z Z} [IsMarkovKernel O] (hRm : Measurable R) (hsym : (ρ ⊗ₘ O).map Prod.swap = ρ ⊗ₘ O)
    (hflip : ∀ z, (O (R z)).map R = O z) : Segment ρ R (refreshK O) where
  markov := by unfold refreshK; infer_instance
  dual := selfDual_refresh hRm hsym hflip
  shift z w G hG := by
    rw [lintegral_refreshK O hG, lintegral_refreshK O (measurable_shift w hG)]
    simp only [add_zero]

theorem run_shift (l : List (Kernel (Z × ℝ) (Z × ℝ))) (hl : ∀ κ ∈ l, Segment ρ R κ) {G : Z × ℝ → ℝ≥0∞} (hG : Measurable G)
    (z : Z) (w : ℝ) : run l G (z, w) = run l (fun y => G (y.1, w + y.2)) (z, 0) := by
  induction l generalizing G z w with
  | nil => simp [run]
  | cons κ l ih =>
    have ih' := fun {G : Z × ℝ → ℝ≥0∞} (hG : Measurable G) (z : Z) (w : ℝ) => ih (fun κ' h => hl κ' (by simp [h])) hG z w
    simp only [run]
    rw [(hl κ (by simp)).shift z w (measurable_run l hG)]
    refine lintegral_congr fun y => ?_
    rw [ih' hG y.1 (w + y.2)]
    have := ih' (measurable_shift w hG) y.1 y.2
    rw [show ((y.1, y.2) : Z × ℝ) = y from rfl] at this
    rw [this]
    congr 1; funext y'; simp only [add_assoc]

/-- The indicator of `w < 0`. -/
noncomputable def neg (w : ℝ) : ℝ≥0∞ := if w < 0 then 1 else 0

theorem measurable_neg : Measurable neg := Measurable.ite measurableSet_Iio measurable_const measurable_const

theorem exp_Iio (c : ℝ) : ∫⁻ w in Set.Iio c, ENNReal.ofReal (exp w) = ENNReal.ofReal (exp c) := by
  rw [setLIntegral_congr Iio_ae_eq_Iic, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_Iic c)
    (.of_forall fun _ => (exp_pos _).le), integral_exp_Iic]

/-- A start with the law `e^w dw` on `w < 0` ends below zero with probability `min {1, e^{-W}}`. -/
theorem tail (W : ℝ) : ∫⁻ w, neg w * neg (w + W) ∂expMeasure = min 1 (ENNReal.ofReal (exp (-W))) := by
  have m : Measurable fun w => neg w * neg (w + W) := measurable_neg.mul (measurable_neg.comp (measurable_id.add_const W))
  unfold expMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_expd m]
  have e : ∀ w : ℝ, ((fun w : ℝ => ENNReal.ofReal (exp w)) * fun w => neg w * neg (w + W)) w =
      (Set.Iio (min 0 (-W))).indicator (fun w => ENNReal.ofReal (exp w)) w := fun w => by
    simp only [Pi.mul_apply, neg, Set.indicator, Set.mem_Iio, lt_min_iff]
    by_cases h1 : w < 0 <;> by_cases h2 : w + W < 0
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, by linarith⟩, mul_one, mul_one]
    · rw [if_pos h1, if_neg h2, if_neg (fun h : w < 0 ∧ w < -W => h2 (by linarith [h.2])), mul_zero, mul_zero]
    · rw [if_neg h1, if_neg (fun h : w < 0 ∧ w < -W => h1 h.1), zero_mul, mul_zero]
    · rw [if_neg h1, if_neg (fun h : w < 0 ∧ w < -W => h1 h.1), zero_mul, mul_zero]
  simp only [e]
  rw [lintegral_indicator measurableSet_Iio, exp_Iio]
  rcases le_total 0 (-W) with h | h
  · rw [min_eq_left h, exp_zero, ENNReal.ofReal_one, min_eq_left]
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_exp h)
  · rw [min_eq_right h, min_eq_right]
    exact ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr h)

theorem tail_compl (W : ℝ) :
    ∫⁻ w, neg w * (if w + W < 0 then 0 else 1) ∂expMeasure = 1 - min 1 (ENNReal.ofReal (exp (-W))) := by
  have m1 : Measurable fun w => neg w * neg (w + W) := measurable_neg.mul (measurable_neg.comp (measurable_id.add_const W))
  refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)) ?_
  rw [← tail W, add_comm, ← lintegral_add_left m1]
  refine (lintegral_congr fun w => ?_).trans lintegral_neg_exp
  by_cases h1 : w < 0 <;> by_cases h2 : w + W < 0 <;> simp [neg, h1, h2]

/-- Run the path, accept its end point with probability `min {1, e^{-W}}`, and move to `R z` otherwise. -/
noncomputable def tested (l : List (Kernel (Z × ℝ) (Z × ℝ))) (hR : Measurable R) : Kernel Z Z :=
  pick (fun p : Z × (Z × ℝ) => min 1 (ENNReal.ofReal (exp (-p.2.2)))) (fun p => p.2.1) (fun p => R p.1) (by fun_prop) (by fun_prop)
    (hR.comp measurable_fst) ∘ₖ (Kernel.id ×ₖ (runK l).comap (fun z => (z, 0)) (by fun_prop))

theorem lintegral_tested (l : List (Kernel (Z × ℝ) (Z × ℝ))) (hl : ∀ κ ∈ l, IsMarkovKernel κ) (hR : Measurable R)
    {g : Z → ℝ≥0∞} (hg : Measurable g) (z : Z) : ∫⁻ z', g z' ∂tested l hR z =
      ∫⁻ y, (min 1 (ENNReal.ofReal (exp (-y.2))) * g y.1 + (1 - min 1 (ENNReal.ofReal (exp (-y.2)))) * g (R z)) ∂runK l (z, 0) := by
  have := markov_runK l hl
  have m : Measurable fun p : Z × (Z × ℝ) => min 1 (ENNReal.ofReal (exp (-p.2.2))) * g p.2.1 +
      (1 - min 1 (ENNReal.ofReal (exp (-p.2.2)))) * g (R p.1) := by
    have h1 : Measurable fun p : Z × (Z × ℝ) => min 1 (ENNReal.ofReal (exp (-p.2.2))) := by fun_prop
    exact (h1.mul (hg.comp (by fun_prop))).add ((measurable_const.sub h1).mul (hg.comp (hR.comp measurable_fst)))
  rw [tested, Kernel.lintegral_comp _ _ _ hg]
  simp only [lintegral_pick _ _ _ hg]
  rw [Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply, lintegral_prod _ m.aemeasurable]
  exact lintegral_dirac' _ m.lintegral_prod_right'

theorem markov_tested (l : List (Kernel (Z × ℝ) (Z × ℝ))) (hl : ∀ κ ∈ l, IsMarkovKernel κ) (hR : Measurable R) :
    IsMarkovKernel (tested l hR) := by
  have := markov_runK l hl
  have := markov_pick (Y := Z × (Z × ℝ)) (a := fun p => min 1 (ENNReal.ofReal (exp (-p.2.2)))) (f := fun p => p.2.1)
    (g := fun p => R p.1) (by fun_prop) (by fun_prop) (hR.comp measurable_fst) fun _ => min_le_left _ _
  unfold tested; infer_instance

/-- `thm:general`(iii): a palindromic sequence of steps and refreshes with one test preserves `ρ`. -/
theorem invariant (hR : ∀ z, R (R z) = z) (hRρ : MeasurePreserving R ρ ρ) {l : List (Kernel (Z × ℝ) (Z × ℝ))}
    (hpal : l.reverse = l) (hl : ∀ κ ∈ l, Segment ρ R κ) : (tested l hRρ.measurable).Invariant ρ := by
  have hM : ∀ κ ∈ l, IsMarkovKernel κ := fun κ h => (hl κ h).markov
  have := markov_runK l hM
  have := markov_tested l hM hRρ.measurable
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [Measure.lintegral_bind (tested l hRρ.measurable).aemeasurable hg.aemeasurable]
  have T := tested_path_invariant hR hRρ hpal (fun κ h => (hl κ h).dual) hM hg
  have n0 := measurable_neg01 (Z := Z)
  have m1 : Measurable fun y : Z × ℝ => neg01 y * g y.1 := n0.mul (hg.comp measurable_fst)
  have m2 : Measurable fun y : Z × ℝ => if y.2 < 0 then (0:ℝ≥0∞) else 1 :=
    Measurable.ite (measurable_snd measurableSet_Iio) measurable_const measurable_const
  have mt : Measurable fun y : Z × ℝ => neg01 y * (run l (fun y => neg01 y * g y.1) y +
      run l (fun y => if y.2 < 0 then 0 else 1) y * g (R y.1)) :=
    n0.mul ((measurable_run l m1).add ((measurable_run l m2).mul (hg.comp (hRρ.measurable.comp measurable_fst))))
  rw [← T, lintegral_prod _ mt.aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [lintegral_tested l hM hRρ.measurable hg]
  have s1 : ∀ w, run l (fun y => neg01 y * g y.1) (z, w) = ∫⁻ y, neg (w + y.2) * g y.1 ∂runK l (z, 0) := fun w => by
    rw [run_shift l hl m1, run_eq l (measurable_shift w m1)]; rfl
  have s2 : ∀ w, run l (fun y => if y.2 < 0 then (0:ℝ≥0∞) else 1) (z, w) = ∫⁻ y, (if w + y.2 < 0 then 0 else 1) ∂runK l (z, 0) :=
    fun w => by rw [run_shift l hl m2, run_eq l (measurable_shift w m2)]
  have q1 : Measurable fun p : ℝ × (Z × ℝ) => neg (p.1 + p.2.2) * g p.2.1 :=
    (measurable_neg.comp (by fun_prop)).mul (hg.comp (by fun_prop))
  have q2 : Measurable fun p : ℝ × (Z × ℝ) => if p.1 + p.2.2 < 0 then (0:ℝ≥0∞) else 1 :=
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const
  have e : ∀ w, neg01 (z, w) * (run l (fun y => neg01 y * g y.1) (z, w) +
      run l (fun y => if y.2 < 0 then (0:ℝ≥0∞) else 1) (z, w) * g (R z)) =
      ∫⁻ y, neg w * (neg (w + y.2) * g y.1 + (if w + y.2 < 0 then 0 else 1) * g (R z)) ∂runK l (z, 0) := fun w => by
    have a1 : Measurable fun y : Z × ℝ => neg (w + y.2) * g y.1 := q1.comp measurable_prodMk_left
    have a2 : Measurable fun y : Z × ℝ => if w + y.2 < 0 then (0:ℝ≥0∞) else 1 := q2.comp (measurable_prodMk_left (x := w))
    have a3 : Measurable fun y : Z × ℝ => neg (w + y.2) * g y.1 + (if w + y.2 < 0 then 0 else 1) * g (R z) :=
      a1.add (a2.mul_const _)
    rw [s1, s2, ← lintegral_mul_const _ a2, ← lintegral_add_left a1, lintegral_const_mul _ a3]; rfl
  simp only [e]
  have mj : Measurable fun p : ℝ × (Z × ℝ) => neg p.1 * (neg (p.1 + p.2.2) * g p.2.1 + (if p.1 + p.2.2 < 0 then 0 else 1) * g (R z)) :=
    (measurable_neg.comp measurable_fst).mul (q1.add (q2.mul_const _))
  rw [lintegral_lintegral_swap mj.aemeasurable]
  refine lintegral_congr fun y => ?_
  have b1 : Measurable fun w => neg w * neg (w + y.2) := measurable_neg.mul (measurable_neg.comp (measurable_id.add_const _))
  have b2 : Measurable fun w => neg w * (if w + y.2 < 0 then (0:ℝ≥0∞) else 1) :=
    measurable_neg.mul (q2.comp (measurable_prodMk_right (y := y)))
  have c : ∀ w, neg w * (neg (w + y.2) * g y.1 + (if w + y.2 < 0 then 0 else 1) * g (R z)) =
      neg w * neg (w + y.2) * g y.1 + neg w * (if w + y.2 < 0 then 0 else 1) * g (R z) := fun w => by ring
  simp only [c]
  rw [lintegral_add_left (b1.mul_const _), lintegral_mul_const _ b1, lintegral_mul_const _ b2, tail, tail_compl]

/-! ### The ray tracer -/

open Sampler Refreshes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {L : E → ℝ} [IsProbabilityMeasure (rho L)]

/-- A refresh of the direction is a segment. -/
theorem segment_lift {O : Kernel (Dir E) (Dir E)} [IsMarkovKernel O] (h : IsRefresh O) :
    Segment (rho L) Sampler.flip (refreshK (lift O)) := by
  have : IsMarkovKernel (lift O) := by unfold lift; infer_instance
  exact segment_refresh (flip_rho (L := L)).measurable (lift_symm h) (lift_flip h)

/-- `thm:refresh`(ii): `n` rounds of refresh, trajectory, refresh with one test after the last round. -/
theorem rounds {B : Type*} [MeasurableSpace B] {Ξ : Measure B} [IsProbabilityMeasure Ξ] {Ψ : B → Phase E → Phase E} {ι : B → B}
    {V : B → Phase E → ℝ} (h : Paired (rho L) Ξ Ψ Sampler.flip ι V) {O : Kernel (Dir E) (Dir E)} [IsMarkovKernel O]
    (hO : IsRefresh O) (n : ℕ) :
    (tested (List.replicate n [refreshK (lift O), batchK Ξ Ψ V, refreshK (lift O)]).flatten
      (flip_rho (L := L)).measurable).Invariant (rho L) := by
  refine invariant flip_flip flip_rho (by simp [List.reverse_flatten]) fun κ hκ => ?_
  simp only [List.mem_flatten, List.mem_replicate] at hκ
  obtain ⟨a, ⟨-, rfl⟩, ha⟩ := hκ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact segment_lift hO
  · exact segment_step h
  · exact segment_lift hO

end RTS.TestedPath
