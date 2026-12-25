import RTS.Langevin.GeneralTargets.LangevinAlongPath
import RTS.Concentration.Coordinates.IndependentCopies
import RTS.Concentration.Coordinates.LimitChainBrownian
import RTS.Cost.Subsampling.BoundAttainedOneDirection
/-!
# Brownian motion in a Euclidean space (paper: `thm:langevin-general`)

`BM W P` says that `W` is a Brownian motion in `E`: continuous paths from zero, and independent normal increments. It exists on some probability
space (`exists_bm`), with independent one-dimensional Brownian motions as its coordinates. The noise of the ray tracer with step `h` consists of
the scaled increments `nz h`, which are independent standard normal vectors (`nz_law`). The comparison with the Langevin equation needs the
second moments of sums of increments (`sum_inc`) and of their integrals over the offset in one step (`int_sq`).
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.GelBm
open CostSequential (draws)
open CoordPath (seqL)
open CoordBrownian (Good)
open WienerIntegral (path)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [MeasurableSpace Ω]

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- **Brownian motion in `E`.** The paths are continuous and start at zero. The increments over consecutive intervals are independent, and the
increment over an interval of length `τ` is `√τ` times a standard normal vector. -/
structure BM (W : Ω → ℝ → E) (P : Measure Ω) : Prop where
  meas : ∀ t, Measurable fun ω => W ω t
  cont : ∀ ω, Continuous (W ω)
  zero : ∀ ω, W ω 0 = 0
  inc : ∀ t : ℕ → ℝ, 0 ≤ t 0 → Monotone t → P.map (fun ω n => W ω (t (n + 1)) - W ω (t n)) =
    (draws (stdGaussian E)).map fun z n => √(t (n + 1) - t n) • z n

theorem draws_even {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν] :
    (draws ν).map (fun z k => z (2 * k)) = draws ν := by
  have i := (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ x => x) fun _ => measurable_id).precomp
    (g := fun k : ℕ => 2 * k) fun a b h => by simpa using h
  have m : ∀ k : ℕ, Measurable fun z : ℕ → S => z (2 * k) := fun k => measurable_pi_apply _
  have k := (iIndepFun_iff_map_fun_eq_infinitePi_map m).mp i
  rw [draws, k]
  congr 1
  funext j
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) (2 * j)).map_eq

/-- **Increments over intervals of the same length `r` that start on a grid** are independent. -/
theorem BM.gaps {W : Ω → ℝ → E} {P : Measure Ω} (H : BM W P) {h r : ℝ} (r0 : 0 ≤ r) (rh : r ≤ h) :
    P.map (fun ω (k : ℕ) => W ω (k * h + r) - W ω (k * h)) = (draws (stdGaussian E)).map fun z k => √r • z k := by
  let t : ℕ → ℝ := fun n => (n / 2 : ℕ) * h + if n % 2 = 1 then r else 0
  have t1 : ∀ k : ℕ, t (2 * k) = k * h := fun k => by simp [t]
  have t2 : ∀ k : ℕ, t (2 * k + 1) = k * h + r := fun k => by
    have a : (2 * k + 1) / 2 = k := by omega
    have b : (2 * k + 1) % 2 = 1 := by omega
    simp [t, a, b]
  have mo : Monotone t := monotone_nat_of_le_succ fun n => by
    obtain ⟨k, rfl | rfl⟩ := n.even_or_odd' 
    · rw [t1, t2]; linarith
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, t1, t2]; push_cast; linarith
  have l := H.inc t (by rw [show 0 = 2 * 0 by rfl, t1]; simp) mo
  have mp : Measurable fun (z : ℕ → E) (k : ℕ) => z (2 * k) := measurable_pi_iff.mpr fun k => measurable_pi_apply _
  have mi : Measurable fun ω n => W ω (t (n + 1)) - W ω (t n) := measurable_pi_iff.mpr fun n => (H.meas _).sub (H.meas _)
  have ms : Measurable fun (z : ℕ → E) n => √(t (n + 1) - t n) • z n :=
    measurable_pi_iff.mpr fun n => (measurable_pi_apply n).const_smul _
  have ms' : Measurable fun (z : ℕ → E) (k : ℕ) => √r • z k := measurable_pi_iff.mpr fun n => (measurable_pi_apply n).const_smul _
  have e : (fun ω (k : ℕ) => W ω (k * h + r) - W ω (k * h)) = (fun (z : ℕ → E) (k : ℕ) => z (2 * k)) ∘ fun ω n => W ω (t (n + 1)) - W ω (t n) := by
    funext ω k; simp only [Function.comp, t1, t2]
  have e2 : (fun (z : ℕ → E) (k : ℕ) => z (2 * k)) ∘ (fun (z : ℕ → E) n => √(t (n + 1) - t n) • z n) =
      (fun (z : ℕ → E) (k : ℕ) => √r • z k) ∘ fun z k => z (2 * k) := by
    funext z k; simp only [Function.comp, t1, t2]; congr 2; ring
  rw [e, ← Measure.map_map mp mi, l, Measure.map_map mp ms, e2, ← Measure.map_map ms' mp, draws_even]

/-- The noise of the ray tracer from the path `w`: the scaled increments over the steps of length `h`. -/
noncomputable def nz (h : ℝ) (w : ℝ → E) (k : ℕ) : E := (√h)⁻¹ • (w (k * h + h) - w (k * h))

/-- **The scaled increments are independent standard normal vectors.** -/
theorem BM.nz_law {W : Ω → ℝ → E} {P : Measure Ω} (H : BM W P) {h : ℝ} (h0 : 0 < h) :
    MeasurePreserving (fun ω => nz h (W ω)) P (draws (stdGaussian E)) := by
  have mi : Measurable fun ω (k : ℕ) => W ω (k * h + h) - W ω (k * h) := measurable_pi_iff.mpr fun n => (H.meas _).sub (H.meas _)
  have ms : ∀ c : ℝ, Measurable fun (z : ℕ → E) (k : ℕ) => c • z k := fun c => measurable_pi_iff.mpr fun n => (measurable_pi_apply n).const_smul _
  have e : (fun ω => nz h (W ω)) = (fun (z : ℕ → E) k => (√h)⁻¹ • z k) ∘ fun ω (k : ℕ) => W ω (k * h + h) - W ω (k * h) := rfl
  refine ⟨by rw [e]; exact (ms _).comp mi, ?_⟩
  have q : √h ≠ 0 := (sqrt_pos.mpr h0).ne'
  have i : (fun (z : ℕ → E) k => (√h)⁻¹ • z k) ∘ (fun (z : ℕ → E) k => √h • z k) = id := by
    funext z k; simp [smul_smul, q]
  rw [e, ← Measure.map_map (ms _) mi, H.gaps h0.le le_rfl, Measure.map_map (ms _) (ms _), i, Measure.map_id]

/-- The second moment of a sum of independent standard normal vectors. -/
theorem draws_sum (k : ℕ) : ∫⁻ z, ENNReal.ofReal (‖∑ j ∈ Finset.range k, z j‖ ^ 2) ∂draws (stdGaussian E) = ENNReal.ofReal (k * dd) := by
  let b := stdOrthonormalBasis ℝ E
  have e : ∀ z : ℕ → E, ‖∑ j ∈ Finset.range k, z j‖ ^ 2 = ∑ i, (∑ j ∈ Finset.range k, ⟪b i, z j⟫) ^ 2 := fun z => by
    rw [← b.sum_sq_inner_right]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_sum]
  have s := fun i => CostSharp.sum_sq (b i) k
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun i _ => (s i).1.integrable_sq) (.of_forall fun z => by positivity),
    integral_finsetSum _ fun i _ => (s i).1.integrable_sq]
  simp only [(s _).2, b.norm_eq_one]
  simp [mul_comm]

/-- **The sum of the increments over `k` intervals of length `r`** has the second moment `k r D`. -/
theorem BM.sum_inc {W : Ω → ℝ → E} {P : Measure Ω} (H : BM W P) {h r : ℝ} (r0 : 0 ≤ r) (rh : r ≤ h) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (‖∑ j ∈ Finset.range k, (W ω (j * h + r) - W ω (j * h))‖ ^ 2) ∂P = ENNReal.ofReal (r * (k * dd)) := by
  have mi : Measurable fun ω (k : ℕ) => W ω (k * h + r) - W ω (k * h) := measurable_pi_iff.mpr fun n => (H.meas _).sub (H.meas _)
  have ms : Measurable fun (z : ℕ → E) (k : ℕ) => √r • z k := measurable_pi_iff.mpr fun n => (measurable_pi_apply n).const_smul _
  have mf : Measurable fun z : ℕ → E => ENNReal.ofReal (‖∑ j ∈ Finset.range k, z j‖ ^ 2) :=
    ((Finset.measurable_sum _ fun j _ => measurable_pi_apply j).norm.pow_const 2).ennreal_ofReal
  have a := lintegral_map mf mi (μ := P)
  rw [H.gaps r0 rh, lintegral_map mf ms] at a
  rw [← a, ENNReal.ofReal_mul r0, ← draws_sum, ← lintegral_const_mul _ mf]
  refine lintegral_congr fun z => ?_
  rw [← Finset.smul_sum, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq_sqrt r0, ENNReal.ofReal_mul r0]

/-- One increment has the second moment `r D`. -/
theorem BM.one_inc {W : Ω → ℝ → E} {P : Measure Ω} (H : BM W P) {h r : ℝ} (r0 : 0 ≤ r) (rh : r ≤ h) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (‖W ω (k * h + r) - W ω (k * h)‖ ^ 2) ∂P = ENNReal.ofReal (r * dd) := by
  have mi : Measurable fun ω (k : ℕ) => W ω (k * h + r) - W ω (k * h) := measurable_pi_iff.mpr fun n => (H.meas _).sub (H.meas _)
  have ms : Measurable fun (z : ℕ → E) (k : ℕ) => √r • z k := measurable_pi_iff.mpr fun n => (measurable_pi_apply n).const_smul _
  have mf : Measurable fun z : ℕ → E => ENNReal.ofReal (‖z k‖ ^ 2) := ((measurable_pi_apply k).norm.pow_const 2).ennreal_ofReal
  have a := lintegral_map mf mi (μ := P)
  rw [H.gaps r0 rh, lintegral_map mf ms] at a
  have o := (measurePreserving_eval_infinitePi (fun _ : ℕ => stdGaussian E) k).lintegral_comp
    (f := fun z : E => ENNReal.ofReal (‖√r • z‖ ^ 2)) (by fun_prop)
  refine a.symm.trans (o.trans ?_)
  rw [ENNReal.ofReal_mul r0]
  have e : ∀ z : E, ENNReal.ofReal (‖√r • z‖ ^ 2) = ENNReal.ofReal r * ENNReal.ofReal (‖z‖ ^ 2) := fun z => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq_sqrt r0, ENNReal.ofReal_mul r0]
  simp only [e]
  rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal GelNoise.hi_norm.1 (.of_forall fun z => by positivity),
    GelNoise.hi_norm.2]

/-- **The square of an integral over one step.** If `F r` has a second moment of at most `C` for every offset `r`, then the integral of `|F r|`
over `[0, h]` has a second moment of at most `h² C`. -/
theorem int_sq {P : Measure Ω} [SFinite P] {F : Ω → ℝ → E} (cF : ∀ ω, Continuous (F ω)) (mF : ∀ r, Measurable fun ω => F ω r) {h C : ℝ}
    (h0 : 0 < h) (hC : ∀ r, 0 ≤ r → r ≤ h → ∫⁻ ω, ENNReal.ofReal (‖F ω r‖ ^ 2) ∂P ≤ ENNReal.ofReal C) :
    ∫⁻ ω, ENNReal.ofReal ((∫ r in (0 : ℝ)..h, ‖F ω r‖) ^ 2) ∂P ≤ ENNReal.ofReal (h ^ 2 * C) := by
  have cs : ∀ ω, (∫ r in (0 : ℝ)..h, ‖F ω r‖) ^ 2 ≤ h * ∫ r in (0 : ℝ)..h, ‖F ω r‖ ^ 2 := fun ω => by
    have c := (cF ω).norm
    set I := ∫ r in (0 : ℝ)..h, ‖F ω r‖
    have p : 0 ≤ ∫ r in (0 : ℝ)..h, (‖F ω r‖ - I / h) ^ 2 := intervalIntegral.integral_nonneg h0.le fun r _ => sq_nonneg _
    have e : ∫ r in (0 : ℝ)..h, (‖F ω r‖ - I / h) ^ 2 = (∫ r in (0 : ℝ)..h, ‖F ω r‖ ^ 2) - I ^ 2 / h := by
      have q : ∀ r, (‖F ω r‖ - I / h) ^ 2 = ‖F ω r‖ ^ 2 - 2 * (I / h) * ‖F ω r‖ + (I / h) ^ 2 := fun r => by ring
      have i2 : IntervalIntegrable (fun r => ‖F ω r‖ ^ 2) volume 0 h := (c.pow 2).intervalIntegrable _ _
      have i1 : IntervalIntegrable (fun r => 2 * (I / h) * ‖F ω r‖) volume 0 h := (continuous_const.mul c).intervalIntegrable _ _
      simp only [q]
      rw [intervalIntegral.integral_add (i2.sub i1) (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_sub i2 i1,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ h0] at p
    linarith
  have j : Measurable (Function.uncurry fun (r : ℝ) (ω : Ω) => ENNReal.ofReal (‖F ω r‖ ^ 2)) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => ENNReal.continuous_ofReal.comp ((cF ω).norm.pow 2))
      fun r => ((mF r).norm.pow_const 2).ennreal_ofReal
  have j' : Measurable (Function.uncurry fun (ω : Ω) (r : ℝ) => ENNReal.ofReal (‖F ω r‖ ^ 2)) := j.comp measurable_swap
  have b : ∀ ω, ENNReal.ofReal ((∫ r in (0 : ℝ)..h, ‖F ω r‖) ^ 2) ≤
      ENNReal.ofReal h * ∫⁻ r in Set.Ioc 0 h, ENNReal.ofReal (‖F ω r‖ ^ 2) := fun ω => by
    refine (ENNReal.ofReal_le_ofReal (cs ω)).trans (le_of_eq ?_)
    have i2 : IntegrableOn (fun r => ‖F ω r‖ ^ 2) (Set.Ioc 0 h) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h0.le).mp (((cF ω).norm.pow 2).intervalIntegrable _ _)
    rw [ENNReal.ofReal_mul h0.le, intervalIntegral.integral_of_le h0.le, ofReal_integral_eq_lintegral_ofReal i2 (.of_forall fun r => sq_nonneg _)]
  refine (lintegral_mono b).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap j'.aemeasurable]
  have u : ∫⁻ r in Set.Ioc 0 h, ∫⁻ ω, ENNReal.ofReal (‖F ω r‖ ^ 2) ∂P ≤ ∫⁻ _ in Set.Ioc 0 h, ENNReal.ofReal C :=
    setLIntegral_mono measurable_const fun r hr => hC r hr.1.le hr.2
  refine (mul_le_mul_right u _).trans (le_of_eq ?_)
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm (ENNReal.ofReal C), ← mul_assoc, ← ENNReal.ofReal_mul h0.le, ← sq,
    ← ENNReal.ofReal_mul (sq_nonneg h)]

/-! ### Existence -/

/-- The increments of a real Brownian motion. -/
theorem real_inc {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {B : ℝ≥0 → Ω₁ → ℝ} (hB : Good B P₁)
    {t : ℕ → ℝ} (t0 : 0 ≤ t 0) (mo : Monotone t) :
    P₁.map (fun ω n => path B ω (t (n + 1)) - path B ω (t n)) = (seqL (gaussianReal 0 1)).map fun z n => √(t (n + 1) - t n) * z n := by
  have tn : ∀ n, 0 ≤ t n := fun n => t0.trans (mo (Nat.zero_le n))
  have mo' : Monotone fun n : ℕ => (t n).toNNReal := fun a b hab => Real.toNNReal_le_toNNReal (mo hab)
  have ind := hB.law.toIsPreBrownianReal.hasIndepIncrements.nat mo'
  have m1 : ∀ n : ℕ, Measurable (B (t (n + 1)).toNNReal - B (t n).toNNReal) := fun n => (hB.meas _).sub (hB.meas _)
  have k := (iIndepFun_iff_map_fun_eq_infinitePi_map m1).mp ind
  refine k.trans ?_
  rw [seqL, infinitePi_map_pi (fun _ => gaussianReal 0 1) (f := fun n (x : ℝ) => √(t (n + 1) - t n) * x) fun _ => by fun_prop]
  congr 1
  funext n
  have l := (hB.law.toIsPreBrownianReal.hasLaw_sub (t (n + 1)).toNNReal (t n).toNNReal).map_eq
  refine l.trans ?_
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  refine NNReal.eq ?_
  have g : 0 ≤ t (n + 1) - t n := sub_nonneg.mpr (mo (Nat.le_succ n))
  change |((t (n + 1)).toNNReal : ℝ) - ((t n).toNNReal : ℝ)| = √(t (n + 1) - t n) ^ 2 * 1
  rw [Real.coe_toNNReal _ (tn _), Real.coe_toNNReal _ (tn _), abs_of_nonneg g, sq_sqrt g, mul_one]

/-- **A Brownian motion in `E` exists.** Its coordinates in an orthonormal basis are independent real Brownian motions. -/
theorem exists_bm : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : Ω → ℝ → E), IsProbabilityMeasure P ∧ BM W P := by
  obtain ⟨Ω₁, i1, P₁, B, p1, hB⟩ := CoordBrownian.exists_good
  let D := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  have mb : ∀ (i : Fin D) t, Measurable fun ω : Fin D → Ω₁ => path B (ω i) t := fun i t => (hB.meas _).comp (measurable_pi_apply i)
  refine ⟨Fin D → Ω₁, inferInstance, Measure.pi fun _ => P₁, fun ω t => ∑ i, path B (ω i) t • b i, inferInstance, ?_, ?_, ?_, ?_⟩
  · exact fun t => Finset.measurable_sum _ fun i _ => (mb i t).smul_const _
  · exact fun ω => continuous_finsetSum _ fun i _ => (hB.path_cont (ω i)).smul continuous_const
  · exact fun ω => by simp [hB.path_zero]
  · intro t t0 mo
    let Δ : Ω₁ → ℕ → ℝ := fun ω n => path B ω (t (n + 1)) - path B ω (t n)
    let σ : (ℕ → ℝ) → ℕ → ℝ := fun z n => √(t (n + 1) - t n) * z n
    let A : (Fin D → ℝ) → E := fun x => ∑ i, x i • b i
    have mΔ : Measurable Δ := measurable_pi_iff.mpr fun n => (hB.meas _).sub (hB.meas _)
    have mσ : Measurable σ := measurable_pi_iff.mpr fun n => (measurable_pi_apply n).const_mul _
    have mA : Measurable A := Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).smul_const _
    have r : P₁.map Δ = (seqL (gaussianReal 0 1)).map σ := real_inc hB t0 mo
    have ms2 : Measurable fun (y : Fin D → ℕ → ℝ) i => σ (y i) := measurable_pi_iff.mpr fun i => mσ.comp (measurable_pi_apply i)
    have a1 : (Measure.pi fun _ : Fin D => P₁).map (fun ω i => Δ (ω i)) =
        (seqL (Measure.pi fun _ : Fin D => gaussianReal 0 1)).map ((fun (y : Fin D → ℕ → ℝ) i => σ (y i)) ∘ fun z i n => z n i) := by
      rw [Measure.pi_map_pi (μ := fun _ => P₁) (f := fun _ => Δ) fun _ => mΔ.aemeasurable, r,
        ← Measure.pi_map_pi (μ := fun _ => seqL (gaussianReal 0 1)) (f := fun _ => σ) fun _ => mσ.aemeasurable, ← CoordInput.swap_law,
        Measure.map_map ms2 CoordInput.measurable_swap]
    have mT : Measurable fun (d : Fin D → ℕ → ℝ) (n : ℕ) => A fun i => d i n :=
      measurable_pi_iff.mpr fun n => mA.comp (measurable_pi_iff.mpr fun i => (measurable_pi_apply n).comp (measurable_pi_apply i))
    have e1 : (fun (ω : Fin D → Ω₁) n => ∑ i, path B (ω i) (t (n + 1)) • b i - ∑ i, path B (ω i) (t n) • b i) =
        (fun (d : Fin D → ℕ → ℝ) (n : ℕ) => A fun i => d i n) ∘ fun ω i => Δ (ω i) := by
      funext ω n; simp only [Function.comp, A, Δ, sub_smul, Finset.sum_sub_distrib]
    have mΔ' : Measurable fun (ω : Fin D → Ω₁) i => Δ (ω i) := measurable_pi_iff.mpr fun i => mΔ.comp (measurable_pi_apply i)
    have g : (seqL (Measure.pi fun _ : Fin D => gaussianReal 0 1)).map (fun z n => A (z n)) = draws (stdGaussian E) := by
      rw [seqL, infinitePi_map_pi (fun _ => Measure.pi fun _ : Fin D => gaussianReal 0 1) (f := fun _ => A) fun _ => mA]
      rfl
    have ms : Measurable fun (z : ℕ → E) n => √(t (n + 1) - t n) • z n :=
      measurable_pi_iff.mpr fun n => (measurable_pi_apply n).const_smul _
    have mg : Measurable fun (z : ℕ → Fin D → ℝ) n => A (z n) := measurable_pi_iff.mpr fun n => mA.comp (measurable_pi_apply n)
    rw [e1, ← Measure.map_map mT mΔ', a1, Measure.map_map mT (ms2.comp CoordInput.measurable_swap), ← g, Measure.map_map ms mg]
    congr 1
    funext z n
    simp only [Function.comp, A, σ, Finset.smul_sum, smul_smul]

end RTS.GelBm
