import RTS.LargeData.GaussianRates.EveryFrictionForm
import RTS.Directional.NoiseLimit.NoiseLimitRule
import RTS.Accuracy.Contraction.OneStationaryLawReached

/-!
# Two copies of the chain on a Gaussian target (paper: `prop:gauss-rate`)

`Gm` is the random map of one step, and `law_eq` says that its kernel gives the laws `NoiseLimit.law`. Two copies use the same batches and the same
refresh vectors. `dd P z` is the second moment of the linear function `z` on the difference of the copies when their joint law is `P`. `pair_step`
says that one step acts on these second moments by `DampCov.Op`, and `pair_pow` that they decrease like `(1 - rg) ^ k` from every joint start.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrPair

open DampCov DampLimit NoiseLimit RandomStep RateTransport RateStationary GsrForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
variable {p : B → ℝ} {K : B → E →L[ℝ] E} {A H J V : E →L[ℝ] E} {n : B → E} {m : E} {h c s q α l : ℝ} {ν : Measure B}

/-- The random map of one step. The randomness is the batch and the refresh vector. -/
noncomputable def Gm (K : B → E →L[ℝ] E) (H : E →L[ℝ] E) (n : B → E) (m : E) (h c s : ℝ) (o : (E × E) × (B × E)) : E × E :=
  stp H m h c s (K o.2.1) (n o.2.1) (o.1, o.2.2)

theorem Gm_meas : Measurable (Gm K H n m h c s) := by
  have : Measurable fun o : B × ((E × E) × E) => Gm K H n m h c s (o.2.1, (o.1, o.2.2)) :=
    measurable_from_prod_countable_right fun b => stp_meas (K b) (n b)
  exact this.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem Gm_cont (o : B × E) : Continuous fun z => Gm K H n m h c s (z, o) := by
  obtain ⟨b, x⟩ := o
  change Continuous fun z => stp H m h c s (K b) (n b) (z, x)
  unfold stp; fun_prop

theorem lint_batch [IsProbabilityMeasure ν] {f : B × E → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ o, f o ∂(ν.prod (stdGaussian E)) = ∑ b, ν {b} * ∫⁻ x, f (b, x) ∂stdGaussian E := by
  rw [lintegral_prod _ mf.aemeasurable, lintegral_fintype]
  exact sum_congr rfl fun b _ => mul_comm _ _

omit [Fintype B] [MeasurableSingletonClass B] in
theorem mass [IsProbabilityMeasure ν] (hν : ∀ b, ν.real {b} = p b) (b : B) : ν {b} = ENNReal.ofReal (p b) := by
  rw [← hν, ofReal_measureReal]

/-- One step of the law of the chain is the kernel of `Gm`. -/
theorem nxt_eq [IsProbabilityMeasure ν] (hν : ∀ b, ν.real {b} = p b) (X : Measure (E × E)) [SFinite X] :
    nxt p K H n m h c s X = rk (ν.prod (stdGaussian E)) (Gm K H n m h c s) ∘ₘ X := by
  refine Measure.ext_of_lintegral _ fun f mf => ?_
  have mG := Gm_meas (K := K) (H := H) (n := n) (m := m) (h := h) (c := c) (s := s)
  rw [nxt, lintegral_finsetSum_measure, lint_comp _ _ mf]
  have k : ∀ z, ∫⁻ y, f y ∂rk (ν.prod (stdGaussian E)) (Gm K H n m h c s) z =
      ∑ b, ν {b} * ∫⁻ x, f (stp H m h c s (K b) (n b) (z, x)) ∂stdGaussian E := fun z => by
    rw [lint_rk mG mf]
    exact lint_batch (f := fun o => f (Gm K H n m h c s (z, o))) (mf.comp (mG.comp measurable_prodMk_left))
  have mb : ∀ b, Measurable fun o : (E × E) × E => f (stp H m h c s (K b) (n b) o) := fun b => mf.comp (stp_meas _ _)
  simp only [k]
  rw [lintegral_finsetSum _ fun b _ => ((mb b).lintegral_prod_right').const_mul _]
  refine sum_congr rfl fun b _ => ?_
  rw [lintegral_smul_measure, lintegral_map mf (stp_meas _ _), lintegral_prod _ (mb b).aemeasurable,
    lintegral_const_mul _ (mb b).lintegral_prod_right', mass hν, smul_eq_mul]

theorem Gm_markov [IsProbabilityMeasure ν] : IsMarkovKernel (rk (ν.prod (stdGaussian E)) (Gm K H n m h c s)) := rk_markov Gm_meas

theorem pow_succ_comp {Z : Type*} [MeasurableSpace Z] (P : Kernel Z Z) (k : ℕ) (X : Measure Z) :
    (P ^ (k + 1) : Kernel Z Z) ∘ₘ X = P ∘ₘ ((P ^ k : Kernel Z Z) ∘ₘ X) := by
  rw [pow_succ']; exact Measure.comp_assoc.symm

/-- The laws of the chain are the powers of the kernel. -/
theorem law_eq [IsProbabilityMeasure ν] (hν : ∀ b, ν.real {b} = p b) (X : Measure (E × E)) [IsProbabilityMeasure X] (k : ℕ) :
    law p K H n m h c s X k = (rk (ν.prod (stdGaussian E)) (Gm K H n m h c s) ^ k : Kernel (E × E) (E × E)) ∘ₘ X := by
  have mk := Gm_markov (K := K) (H := H) (n := n) (m := m) (h := h) (c := c) (s := s) (ν := ν)
  induction k with
  | zero => rw [pow_zero]; exact Measure.id_comp.symm
  | succ k ih =>
    have := pow_markov (rk (ν.prod (stdGaussian E)) (Gm K H n m h c s)) k
    rw [pow_succ_comp, ← ih, law, Function.iterate_succ_apply', ← law, ih, nxt_eq hν]

/-! ### The difference of two copies -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem lin_sub (z a b : E × E) : lin 0 z (a - b) = lin m z a - lin m z b := by
  simp only [lin, Prod.fst_sub, Prod.snd_sub, inner_sub_right, sub_zero]; ring

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
/-- The noise and the refresh vectors cancel in the difference. -/
theorem diff_step (S : Step p K A H J V h c s q) (b : B) (z w w' : E × E) (x : E) :
    lin 0 z (Gm K H n m h c s (w, (b, x)) - Gm K H n m h c s (w', (b, x))) = lin 0 (T H h c (K b) z) (w - w') := by
  rw [lin_sub (m := m), lin_sub (m := m)]
  simp only [Gm]
  rw [lin_step S, lin_step S]; ring

/-- The second moment of the linear function `z` on the difference of two copies with the joint law `P`. -/
noncomputable def dd (P : Measure ((E × E) × (E × E))) (z : E × E) : ℝ≥0∞ := ∫⁻ o, ENNReal.ofReal (lin 0 z (o.1 - o.2) ^ 2) ∂P

theorem dd_meas (z : E × E) : Measurable fun o : (E × E) × (E × E) => ENNReal.ofReal (lin 0 z (o.1 - o.2) ^ 2) :=
  (((lin_meas z).comp (measurable_fst.sub measurable_snd)).pow_const 2).ennreal_ofReal

/-- **One step of two copies.** -/
theorem pair_step [IsProbabilityMeasure ν] (S : Step p K A H J V h c s q) (P : Measure ((E × E) × (E × E))) (z : E × E) :
    dd (rk (ν.prod (stdGaussian E)) (twin (Gm K H n m h c s)) ∘ₘ P) z = ∑ b, ν {b} * dd P (T H h c (K b) z) := by
  have mG := twin_meas (Gm_meas (K := K) (H := H) (n := n) (m := m) (h := h) (c := c) (s := s))
  rw [dd, lint_comp _ _ (dd_meas z)]
  have k : ∀ o, ∫⁻ y, ENNReal.ofReal (lin 0 z (y.1 - y.2) ^ 2) ∂rk (ν.prod (stdGaussian E)) (twin (Gm K H n m h c s)) o =
      ∑ b, ν {b} * ENNReal.ofReal (lin 0 (T H h c (K b) z) (o.1 - o.2) ^ 2) := fun o => by
    rw [lint_rk mG (dd_meas z)]
    refine (lint_batch (f := fun a => ENNReal.ofReal (lin 0 z ((twin (Gm K H n m h c s) (o, a)).1 - (twin (Gm K H n m h c s) (o, a)).2) ^ 2))
      ((dd_meas z).comp (mG.comp measurable_prodMk_left))).trans (sum_congr rfl fun b _ => ?_)
    simp only [twin, diff_step S, lintegral_const, measure_univ, mul_one]
  simp only [k]
  rw [lintegral_finsetSum _ fun b _ => (dd_meas _).const_mul _]
  exact sum_congr rfl fun b _ => lintegral_const_mul _ (dd_meas _)

/-- A bound of the second moments of the difference passes through a step. -/
theorem pair_op [IsProbabilityMeasure ν] (S : Step p K A H J V h c s q) (hν : ∀ b, ν.real {b} = p b) {P : Measure ((E × E) × (E × E))}
    {F : E × E → ℝ} (F0 : ∀ z, 0 ≤ F z) (hF : ∀ z, dd P z ≤ ENNReal.ofReal (F z)) (z : E × E) :
    dd (rk (ν.prod (stdGaussian E)) (twin (Gm K H n m h c s)) ∘ₘ P) z ≤ ENNReal.ofReal (Op p K H h c F z) := by
  rw [pair_step S, Op, ENNReal.ofReal_sum_of_nonneg fun b _ => mul_nonneg (S.p0 b) (F0 _)]
  refine sum_le_sum fun b _ => ?_
  rw [mass hν, ENNReal.ofReal_mul (S.p0 b)]
  gcongr
  exact hF _

/-- **Two copies approach each other at the rate `rg`**, in every direction and from every joint start. -/
theorem pair_pow [IsProbabilityMeasure ν] (D : Dat p K A H J V h c s q α l) (hν : ∀ b, ν.real {b} = p b) {P : Measure ((E × E) × (E × E))}
    {N : ℝ} (N0 : 0 ≤ N) (h0 : ∀ z, dd P z ≤ ENNReal.ofReal (N * Gt A J V h c z)) (k : ℕ) :
    ∀ z, dd ((rk (ν.prod (stdGaussian E)) (twin (Gm K H n m h c s)) ^ k : Kernel ((E × E) × (E × E)) ((E × E) × (E × E))) ∘ₘ P) z ≤
      ENNReal.ofReal (N * (1 - rg h c α l) ^ k * Gt A J V h c z) := by
  have r1 : 0 ≤ 1 - rg h c α l := by linarith [D.rg_mem.2]
  induction k with
  | zero =>
    intro z
    have : (rk (ν.prod (stdGaussian E)) (twin (Gm K H n m h c s)) ^ 0 : Kernel ((E × E) × (E × E)) ((E × E) × (E × E))) ∘ₘ P = P := by
      rw [pow_zero]; exact Measure.id_comp
    rw [this, pow_zero, mul_one]; exact h0 z
  | succ k ih =>
    intro z
    rw [pow_succ_comp]
    have N1 : 0 ≤ N * (1 - rg h c α l) ^ k := mul_nonneg N0 (pow_nonneg r1 k)
    refine (pair_op D.st hν (fun z => mul_nonneg N1 (D.Gt_nonneg z)) ih z).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Op_mul, pow_succ]
    calc _ ≤ N * (1 - rg h c α l) ^ k * ((1 - rg h c α l) * Gt A J V h c z) := mul_le_mul_of_nonneg_left (D.contract z) N1
      _ = _ := by ring

/-- The mean energy of the difference is a bound at the start. -/
theorem pair_start (D : Dat p K A H J V h c s q α l) {P : Measure ((E × E) × (E × E))} {N : ℝ} (N0 : 0 ≤ N)
    (hN : ∫⁻ o, ENNReal.ofReal (⟪H (o.1.1 - o.2.1), o.1.1 - o.2.1⟫ + 5 / 3 * ‖o.1.2 - o.2.2‖ ^ 2) ∂P ≤ ENNReal.ofReal N) (z : E × E) :
    dd P z ≤ ENNReal.ofReal (N * Gt A J V h c z) := by
  have m1 : Measurable fun o : (E × E) × (E × E) => ENNReal.ofReal (⟪H (o.1.1 - o.2.1), o.1.1 - o.2.1⟫ + 5 / 3 * ‖o.1.2 - o.2.2‖ ^ 2) :=
    (by fun_prop : Continuous fun o : (E × E) × (E × E) => ⟪H (o.1.1 - o.2.1), o.1.1 - o.2.1⟫ + 5 / 3 * ‖o.1.2 - o.2.2‖ ^ 2).measurable.ennreal_ofReal
  have g0 := D.Gt_nonneg z
  calc dd P z ≤ ∫⁻ o, ENNReal.ofReal (⟪H (o.1.1 - o.2.1), o.1.1 - o.2.1⟫ + 5 / 3 * ‖o.1.2 - o.2.2‖ ^ 2) *
        ENNReal.ofReal (Gt A J V h c z) ∂P := lintegral_mono fun o => by
        rw [← ENNReal.ofReal_mul' g0]
        refine ENNReal.ofReal_le_ofReal ?_
        have := D.probe z (o.1.1 - o.2.1) (o.1.2 - o.2.2)
        simpa only [lin, Prod.fst_sub, Prod.snd_sub, sub_zero] using this
    _ = (∫⁻ o, ENNReal.ofReal (⟪H (o.1.1 - o.2.1), o.1.1 - o.2.1⟫ + 5 / 3 * ‖o.1.2 - o.2.2‖ ^ 2) ∂P) * ENNReal.ofReal (Gt A J V h c z) :=
        lintegral_mul_const _ m1
    _ ≤ ENNReal.ofReal N * ENNReal.ofReal (Gt A J V h c z) := by gcongr
    _ = _ := (ENNReal.ofReal_mul N0).symm

end RTS.GsrPair
