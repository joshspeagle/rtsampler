import RTS.Optimality.StrongBatchNoise.StrongNoiseOneStep
import RTS.Accuracy.GrowingNoise.ScoresToConditions
import RTS.Accuracy.BiasSize.IndependentDrawsField

/-!
# Batches with a noise of order `h ^ (-1/2)` (paper: `thm:strong-general`)

`big c ξ h` are the errors `(c / √h) ξ i` of the scores of the data points at the step `h`. `Pk_big` says that the chain of the
algorithm with these errors is the chain `StrnExpand.Sk` with the fixed errors `ξ i` at `e = √h`. `iso_batch` derives the covariance
of the mean error of a batch from `∑ w i ξ i ξ iᵀ = I`, and `third_batch`, `third_est` derive the two conditions on third moments
from `∑ w i ξ i ⊗ ξ i ⊗ ξ i = 0`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.StrnBatch

open AlgoTwo BatchVar GrowData StrnExpand ExplNoise ExplThird StepSplitting
open ChainStep (Pk)
open CutSharp (nv Rb pp Kx cutm Ks Rb_scale)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]

/-- The errors of the scores at the step `h`. -/
noncomputable def big (c : ℝ) (ξ : ι → E → E) (h : ℝ) (i : ι) (x : E) : E := (c / √h) • ξ i x

theorem av_smul (a : ℝ) (ζ : ι → E) (β : J → ι) : av (fun i => a • ζ i) β = a • av ζ β := by
  simp only [av, ← smul_sum]; rw [smul_comm]

theorem Zh_smul (a h : ℝ) (ζ : ι → E) (β : J → ι) : Zh (fun i => a • ζ i) h β = Zh ζ (h * a) β := by
  ext e
  rw [Zh_apply, Zh_apply, av_smul]
  simp only [← smul_sub, real_inner_smul_left, smul_smul]
  rw [smul_sum, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_smul, smul_smul]; congr 1; ring

theorem Rb_smul (a h : ℝ) (ζ : ι → E) (β : J → ι) : Rb (fun i => a • ζ i) h β = Rb ζ (h * a) β := by
  unfold Rb; rw [Zh_smul]

theorem nB_big (c : ℝ) (ξ : ι → E → E) (h : ℝ) (b : (J → ι) × (J → ι)) (y : E) :
    nB (big c ξ h) b y = (c / √h) • nB ξ b y := by
  simp only [nB, big, nv, av_smul, ← smul_add]; rw [smul_comm]

theorem KB_big [FiniteDimensional ℝ E] {h : ℝ} (h0 : 0 < h) (κ c : ℝ) (ξ : ι → E → E) :
    KB (J := J) κ (fun _ => big c ξ h) h = KB κ (fun _ => ξ) (c * √h) := by
  have q : √h ^ 2 = h := sq_sqrt h0.le
  have p : 0 < √h := sqrt_pos.mpr h0
  have e : h * (c / √h) = c * √h := by field_simp; rw [q]; ring
  have r : ∀ (a : J → ι) (y : E), h ^ 2 • Rb (fun i => big c ξ h i y) 1 a = (c * √h) ^ 2 • Rb (fun i => ξ i y) 1 a := fun a y => by
    rw [Rb_scale, Rb_scale]; unfold big; rw [Rb_smul, e]
  funext b y
  simp only [KB, Kx, r]

/-- **The chain of the algorithm with strong noise** is the chain with fixed errors in the variable `e = √h`. -/
theorem Pk_big [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (J → ι)] {h : ℝ} (h0 : 0 < h)
    (κ c γ : ℝ) (s : E → E) (ξ : ι → E → E) (ν : Measure ((J → ι) × (J → ι))) :
    Pk s (nB (big c ξ h)) ν (KB κ fun _ => big c ξ h) γ h = Sk s (nB ξ) ν (KB κ fun _ => ξ) c γ √h := by
  have q : √h ^ 2 = h := sq_sqrt h0.le
  have n : nB (J := J) (big c ξ h) = fun b y => (c / √h) • nB ξ b y := by funext b y; exact nB_big c ξ h b y
  have k : kF s (nB (J := J) (big c ξ h)) (KB κ fun _ => big c ξ h) h =
      kF s (fun b y => (c / √h) • nB ξ b y) (fun _ => KB κ (fun _ => ξ) (c * √h)) h := by
    unfold kF; rw [KB_big h0, n]
  unfold Sk
  rw [q]
  unfold Pk SplitStep.kK
  rw [k]

section moments

variable {w : ι → ℝ} {ζ : ι → E}

/-- A symmetric form that vanishes on the diagonal vanishes. -/
theorem polar {B : E → E → ℝ} (add₁ : ∀ a b u, B (a + b) u = B a u + B b u) (sy : ∀ a b, B a b = B b a) (h : ∀ a, B a a = 0)
    (a b : E) : B a b = 0 := by
  have := h (a + b)
  rw [add₁, sy a, sy b, add₁, add₁, h, h, sy b a] at this
  linarith

/-- **The covariance of the mean error of a batch** of `B = 2 |J|` draws is `1 / B` if the errors have the covariance `I`. -/
theorem iso_batch (w1 : ∑ i, w i = 1) (m0 : ∑ i, w i • ζ i = 0) (hN : 2 ≤ Fintype.card J) (iso : ∀ e, ∑ i, w i • ⟪ζ i, e⟫ • ζ i = e)
    (cov : ∀ e : E, ∑ b : (J → ι) × (J → ι), pp (pr w) b • ((1 / 2 : ℝ) • (Rb ζ 1 b.1 + Rb ζ 1 b.2)) e =
      ∑ b : (J → ι) × (J → ι), pp (pr w) b • ⟪nv (av ζ) b, e⟫ • nv (av ζ) b) (e : E) :
    ∑ b : (J → ι) × (J → ι), pp (pr w) b • ⟪nv (av ζ) b, e⟫ • nv (av ζ) b = (1 / (2 * Fintype.card J) : ℝ) • e := by
  rw [← cov]
  refine ext_inner_right ℝ fun u => ?_
  rw [sum_inner]
  simp only [real_inner_smul_left]
  have c : Cv w ζ e = e := by rw [Cv_apply]; exact iso e
  rw [halves_mean w1 m0 hN e u, c]; ring

/-- **The third moments of the mean error** vanish if those of the errors do. -/
theorem third_batch (w1 : ∑ i, w i = 1) (m0 : ∑ i, w i • ζ i = 0) (hN : 1 ≤ Fintype.card J) (t : ∀ e u, tri w ζ e u = 0) (a b d : E) :
    ∑ i : (J → ι) × (J → ι), pp (pr w) i * (⟪nv (av ζ) i, a⟫ * ⟪nv (av ζ) i, b⟫ * ⟪nv (av ζ) i, d⟫) = 0 := by
  refine polar (B := fun a b => ∑ i : (J → ι) × (J → ι), pp (pr w) i * (⟪nv (av ζ) i, a⟫ * ⟪nv (av ζ) i, b⟫ * ⟪nv (av ζ) i, d⟫))
    (fun a b u => ?_) (fun a b => sum_congr rfl fun i _ => by ring) (fun a => ?_) a b
  · rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [inner_add_right]; ring
  · have := batch_three (J := J) w1 m0 hN a d
    rw [t, zero_div] at this
    rw [← this]; exact sum_congr rfl fun i _ => by ring

/-- **The estimate of the covariance and the mean error** are uncorrelated if the third moments of the errors vanish. -/
theorem third_est (w1 : ∑ i, w i = 1) (m0 : ∑ i, w i • ζ i = 0) (hN : 2 ≤ Fintype.card J) (t : ∀ e u, tri w ζ e u = 0) (a b u : E) :
    ∑ i : (J → ι) × (J → ι), pp (pr w) i * (⟪((1 / 2 : ℝ) • (Rb ζ 1 i.1 + Rb ζ 1 i.2)) u, a⟫ * ⟪nv (av ζ) i, b⟫) = 0 := by
  have sy : ∀ (β : J → ι) (x y : E), ⟪Rb ζ 1 β x, y⟫ = ⟪Rb ζ 1 β y, x⟫ := fun β x y => by
    rw [GrowBatch.Rb_sy x y, real_inner_comm]
  refine polar (B := fun u a => ∑ i : (J → ι) × (J → ι), pp (pr w) i *
    (⟪((1 / 2 : ℝ) • (Rb ζ 1 i.1 + Rb ζ 1 i.2)) u, a⟫ * ⟪nv (av ζ) i, b⟫)) (fun a c u => ?_) (fun a c => ?_) (fun a => ?_) u a
  · rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [map_add, inner_add_left]; ring
  · refine sum_congr rfl fun i _ => ?_
    simp only [_root_.smul_apply, _root_.add_apply, real_inner_smul_left, inner_add_left]
    rw [sy i.1 a c, sy i.2 a c]
  · have := halves_three (J := J) w1 m0 hN a b
    rw [t, zero_div] at this
    rw [← this]; exact sum_congr rfl fun i _ => by rw [real_inner_comm a]

end moments

end RTS.StrnBatch
