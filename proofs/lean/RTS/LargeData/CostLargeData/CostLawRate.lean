import RTS.LargeData.CostLargeData.AverageCostRate
import RTS.LargeData.WarmUp.WarmUpSampleCost

/-!
# The cost law with an error of `C / k` for every step (paper: `thm:cost-law`(i))

`chain` applies `BigCostAny.sharpen` to the chain with two halves, for the midpoints and for the recorded positions. `z` bounds
the mean of the cut estimate and `g` bounds `h² H`, with `19/16 z + g ≤ 3`. Since `z = 3/2` is always possible, this covers
every noise and every step with `h² H ≤ 1`. `fast` gives the error `C / k` of the cost (`Fast`) from a limit with the error `C / √k`.
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.AlgoTwo RTS.BatchVar RTS.NoiseLimit RTS.NfxForm RTS.WarmRule RTS.WarmBounds RTS.WarmPower RTS.WarmUp
open RTS.CostHalves (Within)
open RTS.CostLaw (unit)
open RTS.RevTCost (pts Tends fac)
open RTS.CostStep (Data loss stpB)
open RTS.CostLinear (Fin3)
open RTS.DampCov (Gs Step)
open scoped RealInnerProductSpace

namespace RTS.BigCostAnyLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section general

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {R A : Ω → E →L[ℝ] E} {v : Ω → E} {H I C : E →L[ℝ] E} {m : E}
  {h γ t g z r B f β c s : ℝ}

/-- **The chain with two halves.** If the second moment of the sum of `k` points along `u`, divided by `k`, tends to `r` with an
error of `C / √k`, then the second moment is `k r` up to a constant. The points are the midpoints for `mid = true` and the
positions after each step for `mid = false`. -/
theorem chain (T : Half μ R v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h)
    (cs1 : c ^ 2 + s ^ 2 = 1) (c0 : 0 ≤ c) (s0 : s ≠ 0) (z0 : 0 ≤ z) (g0 : 0 < g) (q3 : 19 / 16 * z + g ≤ 3)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) (hz : ∀ e, ⟪Cm μ R (3 / 2) e, e⟫ ≤ z * ‖e‖ ^ 2) (mid : Bool)
    {X : Measure ((E × E) × E)} (hX : Fin3 m X) {u : E} {r C : ℝ}
    (old : ∀ k : ℕ, 0 < k → |(∫ x, ⟪u, x.2⟫ ^ 2 ∂CostHalves.sums mid μ R v (3 / 2) H m h c s X k) / k - r| ≤ C / √k) :
    ∃ C, 0 ≤ C ∧ ∀ k : ℕ, |∫ x, ⟪u, x.2⟫ ^ 2 ∂CostHalves.sums mid μ R v (3 / 2) H m h c s X k - k * r| ≤ C := by
  obtain ⟨q, hq⟩ : ∃ q, q = 19 / 16 * z + g := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have P := T.pair (by norm_num : (0:ℝ) < 3 / 2)
  have C0 := P.A_nonneg
  have pos : 0 < 1 - 3 / 2 / 8 * Gu (3 / 2) q := by
    have d : 0 < 1 - q / 4 := by linarith
    have : (1 + 3 / 2 / 8 : ℝ) ^ 2 / (1 - q / 4) ≤ 361 / 64 := by rw [div_le_iff₀ d]; linarith
    unfold Gu; linarith
  obtain ⟨I, V, S0⟩ := NoiseLimit.mk (p := pp μ) (Zb := fun b : Ω × Ω => Xm (cutm (3 / 2) (R b.1)) (cutm (3 / 2) (R b.2)))
    (Z := XM (pp μ) (fun b => cutm (3 / 2) (R b.1)) fun b => cutm (3 / 2) (R b.2)) (H := H) (h := h) (c := c) (s := s)
    (q := q) P.p0 P.p1 sH posH h0 cs1 (fun e => (XM_apply e).symm) P.sym
    (fun e => by rw [form P]; linarith [C0 e, P.U_nonneg e]) q0
    (fun x => by rw [form P, hq]; linarith [P.U_le x, hz x, hH x]) (by linarith)
  obtain ⟨A, hA⟩ : ∃ A, A = ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • XM (pp μ) (fun b => cutm (3 / 2) (R b.1)) fun b =>
      cutm (3 / 2) (R b.2) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = Ks (fun b : Ω × Ω => cutm (3 / 2) (R b.1)) fun b => cutm (3 / 2) (R b.2) := ⟨_, rfl⟩
  have S1 : Step (pp μ) K A H I V h c s q := by rw [hA, hK]; exact S0
  have S : Data (pp μ) K (fun _ => 0) (nv v) A H I V h c s q := Data.zeroCurv S1 T.noise_mean
  have bal := balance P (by norm_num) (by linarith) q0 (by norm_num : (0:ℝ) ≤ 3 / 2 / 2) P.U_le
  rw [show (3 / 2 / 2 / 4 : ℝ) = 3 / 2 / 8 by norm_num, ← hA, ← hK] at bal
  have l0 : ∀ e, 0 ≤ loss (pp μ) K (fun _ => 0) A I V h e := fun e =>
    (mul_nonneg pos.le (C0 e)).trans ((bal e).1.trans (S.loss_low e))
  have lt := S.lt_refresh l0 s0
  obtain ⟨Γ, g1, g2, ⟨D, D0, hD⟩, -⟩ := S.limit c0 l0 lt
  have lz : ∀ x : E × E, lin m 0 x = 0 := fun x => by simp [lin]
  have c1 : 1 + c ≠ 0 := by positivity
  have ms : ∀ mid b, Measurable (stpB mid H (K b) m h c s (nv v b)) := fun mid b => by
    unfold stpB NoiseLimit.stp; cases mid <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
  simp only [CostHalves.sums, ← hK] at old ⊢
  cases mid
  · exact BigCostAny.sharpen (S.recur (m := m) (o := 0)) DampLimit.Gs_cont DampLimit.Gs_smul (fun z hz => S.toStep.Gs_pos hz)
      (S.le1 l0) lt g1 g2 hD D0 (ms false) (ℓ := fun x => x.1 - m) (by fun_prop) (S.mean_z0 c1 u) (y := (u, 0)) (fun x => by simp [lin])
      (fun z w' => ⟨z - (w', 0), fun x => by simp only [lin, Prod.fst_sub, Prod.snd_sub, sub_zero, inner_sub_left]; ring⟩)
      (fun b x ξ => by simp only [stpB, CostStep.stp, Bool.false_eq_true, if_false, zero_mul, zero_smul, add_zero]) hX old
  · exact BigCostAny.sharpen (S.recur (m := m) (o := 1)) DampLimit.Gs_cont DampLimit.Gs_smul (fun z hz => S.toStep.Gs_pos hz)
      (S.le1 l0) lt g1 g2 hD D0 (ms true) (ℓ := fun _ => 0) (by fun_prop) (S.mean_z0 c1 u) (y := 0) (fun x => by simp [lz])
      (fun z w' => ⟨z, fun x => by simp⟩) (fun b x ξ => by simp only [stpB, CostStep.stp, if_true, one_mul, add_zero]) hX old

theorem refresh (hγ : 0 < γ) (h0 : 0 < h) :
    exp (-γ * h) ^ 2 + √(1 - exp (-2 * γ * h)) ^ 2 = 1 ∧ √(1 - exp (-2 * γ * h)) ≠ 0 := by
  have e : exp (-2 * γ * h) = exp (-γ * h) ^ 2 := by rw [← exp_nat_mul]; push_cast; ring_nf
  have l : exp (-2 * γ * h) < 1 := by rw [exp_lt_one_iff]; nlinarith [mul_pos hγ h0]
  have d : 0 < 1 - exp (-2 * γ * h) := by linarith
  exact ⟨by rw [sq_sqrt d.le, e]; ring, (sqrt_pos.mpr d).ne'⟩

/-- `RevTCost.Tends` with the error `C / k` also for the cost: from every start with finite second moments the bias of the average
of the first `k` points along `u` is at most `C / k`, and `k B` times its mean square error in units of the variance of the
target differs from `κ u` by at most `C / k`. The points are the positions for `mid = false` and the midpoints for
`mid = true`. -/
def Fast (μ : Ω → ℝ) (R : Ω → E →L[ℝ] E) (v : Ω → E) (H I : E →L[ℝ] E) (m : E) (h γ B : ℝ) (κ : Bool → E → ℝ) : Prop :=
  ∀ mid (X : Measure (E × E)), Fin2 m X → ∀ u, u ≠ 0 → ∃ C, 0 ≤ C ∧ ∀ k : ℕ, 0 < k →
    |∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ∂pts mid μ R v H m h γ X k| ≤ C / k ∧
      |k * B * (∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ^ 2 ∂pts mid μ R v H m h γ X k) / ⟪u, I u⟫ - κ mid u| ≤ C / k

/-- **The rate for every step.** A limit of the cost with an error of `C / √k` has an error of `C / k`. -/
theorem fast (T : Half μ R v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (HI : ∀ x, H (I x) = x)
    (h0 : 0 < h) (hγ : 0 < γ) (z0 : 0 ≤ z) (g0 : 0 < g) (q3 : 19 / 16 * z + g ≤ 3)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) (hz : ∀ e, ⟪Cm μ R (3 / 2) e, e⟫ ≤ z * ‖e‖ ^ 2) (B0 : 0 < B)
    {κ : Bool → E → ℝ} (old : Tends μ R v H I m h γ B κ) : Fast μ R v H I m h γ B κ := fun mid X hX u hu => by
  obtain ⟨C, -, hC⟩ := old mid X hX u hu
  obtain ⟨cs1, s0⟩ := refresh hγ h0
  exact BigCostAny.average (CostLaw.posJ posH HI hu) B0
    (fun o => chain T sH posH h0 cs1 (exp_pos _).le s0 z0 g0 q3 hH hz mid (CostRule.start hX) o) hC

end general

end RTS.BigCostAnyLaw
