import RTS.Accuracy.LowFriction.LowFrictionClean
import RTS.Accuracy.Contraction.AlgorithmContracts

/-!
# The batch of the algorithm at low friction (paper: `prop:low-friction`, `alg:directional`)

`bat_algo`: the damping from two halves of the batch satisfies the conditions `Bat`.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ExplLowAlgo

open AlgoTwo BatchVar RateTarget RateEnergy RateKernel RateTransport RateCut RateBatch RateAlgo RateEss RandomStep RefreshExpansion ExplCircle
  ExplStep ExplLow ExplNum ExplClean
open ChainStep (mid)

section batch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E → E}

/-- **The batch of the algorithm.** `Am / 2` is one minus the mean damping. -/
theorem bat_algo (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (hN : 2 ≤ Fintype.card J) {S2 : ℝ}
    (hS : ∀ x e, ⟪Cv w (fun i => ξ i x) e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S0 : 0 ≤ S2) (h : ℝ) :
    Bat (CutSharp.pp (pr (J := J) w)) (fun x => (1 / 2 : ℝ) • Am w ξ J h x) (nb ξ) (Kb ξ h)
      (19 / 32 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) := by
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  have T := fun x => halves (J := J) w0 w1 m0 hN x
  have P := fun x => (half_scale (T x) h).pair (ω := 3 / 2) (by norm_num)
  have F := fun x => Am_mem (J := J) (h := h) w0 w1 m0 hN hS x
  have N0 : (0 : ℝ) < Fintype.card J := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this
  have p0 : ∀ b, 0 ≤ CutSharp.pp (pr w) b := (P 0).p0
  have p1 : ∑ b, CutSharp.pp (pr w) b = 1 := (P 0).p1
  have bar : ∀ x v, ∑ b, CutSharp.pp (pr w) b • Kb (J := J) ξ h b x v = v - ((1 / 2 : ℝ) • Am w ξ J h x) v := fun x v => by
    have k : ∀ b, CutSharp.pp (pr w) b • Kb (J := J) ξ h b x v = CutSharp.pp (pr w) b • v - (1 / 2 : ℝ) • (CutSharp.pp (pr w) b •
        CutSharp.Xm (CutSharp.cutm (3 / 2) (h ^ 2 • CutSharp.Rb (fun i => ξ i x) 1 b.1))
          (CutSharp.cutm (3 / 2) (h ^ 2 • CutSharp.Rb (fun i => ξ i x) 1 b.2)) v) := fun b => by
      change CutSharp.pp (pr w) b • (v - (1 / 2 : ℝ) • CutSharp.Xm (CutSharp.cutm (3 / 2) (h ^ 2 • CutSharp.Rb (fun i => ξ i x) 1 b.1))
        (CutSharp.cutm (3 / 2) (h ^ 2 • CutSharp.Rb (fun i => ξ i x) 1 b.2)) v) = _
      module
    simp only [k]
    rw [sum_sub_distrib, ← sum_smul, p1, one_smul, ← smul_sum, _root_.smul_apply, Am, CutSharp.XM_apply]
  exact
    { p0 := p0
      p1 := p1
      mean := fun x => (T x).noise_mean
      bar := bar
      firm := fun x v => by
        have k : ∀ b, CutSharp.pp (pr w) b * ‖v - Kb (J := J) ξ h b x v‖ ^ 2 ≤
            CutSharp.pp (pr w) b * ‖v‖ ^ 2 - ⟪CutSharp.pp (pr w) b • Kb (J := J) ξ h b x v, v⟫ := fun b => by
          have f : ‖Kb (J := J) ξ h b x v‖ ^ 2 ≤ ⟪Kb (J := J) ξ h b x v, v⟫ := firm_one (P x) (by norm_num) b v
          rw [real_inner_smul_left, ← mul_sub]
          refine mul_le_mul_of_nonneg_left ?_ (p0 b)
          rw [norm_sub_sq_real, real_inner_comm]; linarith
        refine (sum_le_sum fun b _ => k b).trans (le_of_eq ?_)
        rw [sum_sub_distrib, ← sum_mul, p1, one_mul, ← sum_inner, bar, inner_sub_left, real_inner_self_eq_norm_sq]; ring
      sym := fun x a b => by
        rw [_root_.smul_apply, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right, (F x).1]
      pos := fun x v => by
        have := (F x).2.1 v
        rw [_root_.smul_apply, real_inner_smul_left]; positivity
      top := fun x v => by
        have := (F x).2.2 v
        rw [_root_.smul_apply, real_inner_smul_left]; linarith
      α0 := mul_nonneg (by norm_num) (le_min (by positivity) (by norm_num)) }

omit [FiniteDimensional ℝ E] in
/-- The trace of the covariance. -/
theorem trace_le [FiniteDimensional ℝ E] {ζ : ι → E} {S2 : ℝ} (hS : ∀ e, ⟪Cv w ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2) :
    ∑ i, w i * ‖ζ i‖ ^ 2 ≤ Module.finrank ℝ E * S2 := by
  let e := stdOrthonormalBasis ℝ E
  have k : ∀ i, ‖ζ i‖ ^ 2 = ∑ j, ⟪ζ i, e j⟫ ^ 2 := fun i => by
    rw [← e.sum_sq_norm_inner_left (ζ i)]
    exact sum_congr rfl fun j _ => by rw [norm_eq_abs, sq_abs]
  calc ∑ i, w i * ‖ζ i‖ ^ 2 = ∑ j, ⟪Cv w ζ (e j), e j⟫ := by
        simp only [k, mul_sum, Cv_form]
        exact sum_comm
    _ ≤ ∑ j, S2 * ‖e j‖ ^ 2 := sum_le_sum fun j _ => hS (e j)
    _ = _ := by simp [e.orthonormal.1]

end batch

end RTS.ExplLowAlgo
