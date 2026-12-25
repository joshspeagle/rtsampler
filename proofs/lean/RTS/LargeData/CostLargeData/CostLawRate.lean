import RTS.LargeData.CostLargeData.AverageCostRate
import RTS.LargeData.WarmUp.WarmUpSampleCost

/-!
# The cost law with an error of `C / k` for every step (paper: `thm:cost-law`(i) and `thm:warm-up`(iii))

`chain` applies `BigCostAny.sharpen` to the chain with two halves, for the midpoints and for the recorded positions. `z` bounds
the mean of the cut estimate and `g` bounds `h² H`, with `19/16 z + g ≤ 3`. Since `z = 3/2` is always possible, `rate` holds for
every noise and every step with `h² H ≤ 1`. `cost_law` is `CostRule.cost_law` with this error, and `general`, `family` and `main`
are the theorems of `RevTCost` about the step of the warm-up with this error.
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.AlgoTwo RTS.BatchVar RTS.NoiseLimit RTS.NfxForm RTS.WarmRule RTS.WarmBounds RTS.WarmPower RTS.WarmUp
open RTS.CostHalves (Within)
open RTS.CostLaw (unit)
open RTS.RevTCost (pts Tends fac num_half cov_draws event)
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

/-- A step that satisfies the relaxed rule and `h² H ≤ g` has the cost law with the error `C / k`, as in `RevTCost.good`. -/
theorem good (T : ∀ h, Half μ (fun a => h ^ 2 • A a) v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫)
    (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) (t1 : t < 1) (g0 : 0 < g) (q3 : 19 / 16 * (0.4 / (1 - t)) + g ≤ 3)
    (h0 : 0 < h) (rel : Relax μ (fun c => lmax (pool A c)) (fun a => lmax (A a)) t γ h)
    (cur : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) (hf : fac (0.4 / (1 - t)) g (0.41 / (1 - t)) ≤ f)
    (hβ : β ≤ uu (0.4 / (1 - t)) g ^ 2) (B0 : 0 < B) (hC : ∀ e, ⟪C e, e⟫ = B * ∑ b, pp μ b * ⟪e, nv v b⟫ ^ 2) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ κ : Bool → E → ℝ, Fast μ (fun a => h ^ 2 • A a) v H I m h γ B κ ∧
      ∀ mid, Within C H I (4 * B / h ^ 2 * tanh (γ * h / 2)) f β (κ mid)
 := by
  have d : 0 < 1 - t := by linarith
  obtain ⟨I, HI, κ, L, W⟩ := RevTCost.good (m := m) T sH posH hγ t1 g0 q3 h0 rel cur hf hβ B0 hC
  refine ⟨I, HI, κ, fast (T h) sH posH HI h0 hγ (by positivity) g0 q3 cur (fun e => ((T h).below e).trans ?_) B0 L, W⟩
  have a := mul_le_mul_of_nonneg_left ((half_one T).rule_mean le_rfl e) (sq_nonneg h)
  have b : ∑ a, μ a * ⟪(h ^ 2 • A a) e, e⟫ = h ^ 2 * ∑ a, μ a * ⟪A a e, e⟫ := by
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    change μ a * ⟪h ^ 2 • A a e, e⟫ = _
    rw [real_inner_smul_left]; ring
  rw [b]
  refine a.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right rel.1 (sq_nonneg _)

variable {W : Type*} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P] {N : ℕ} [MeasurableSpace (Ω × Ω)]
  [MeasurableSingletonClass (Ω × Ω)] {b : Fin N → W → Ω × Ω} {z : W → E}

/-- **The cost at the step of the warm-up in general form.** `RevTCost.general` with the error `C / k`. -/
theorem general (T : ∀ h, Half μ (fun a => h ^ 2 • A a) v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫)
    (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) (nt : Nontrivial E) (t0 : 0 < t) (t1 : t < 1) {ht : ℝ} (h0 : 0 < ht)
    (hm : ∀ h, 0 < h → (Relax μ (fun c => lmax (pool A c)) (fun a => lmax (A a)) t γ h ↔ h ≤ ht)) {κ : ℝ} (κ1 : 1 < κ)
    (hκ : (ht ^ 2 * ∑ c, pp μ c * lmax (pool A c) = 0.4 / (1 - t) ∧ Spread (pp μ) (fun c => lmax (pool A c)) κ) ∨
      (∑ a, μ a * ex ht (lmax (A a)) = 0.41 * tanh (γ * ht / 2) / (1 - t) ∧ Spread (pp μ) (ex2 (fun a => lmax (A a)) ht) κ))
    (N0 : 0 < N) (D : Draws (pp μ) b P) (hz : HasLaw z (stdGaussian E) P) {K : ℕ} (K1 : 1 ≤ K) (g1 : 1 / 4 ≤ g)
    (q3 : 19 / 16 * (0.4 / (1 - t)) + g ≤ 3) (B0 : 0 < B) (hC : ∀ e, ⟪C e, e⟫ = B * ∑ b, pp μ b * ⟪e, nv v b⟫ ^ 2) :
    P.real {ω | ¬ (0 < pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H K (z ω)) (fun r => b r ω) ∧
      pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H K (z ω)) (fun r => b r ω) ≤ ht ∧
      ∀ h, 0 < h → h ≤ pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H K (z ω)) (fun r => b r ω) →
        ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ κ' : Bool → E → ℝ, Fast μ (fun a => h ^ 2 • A a) v H I m h γ B κ' ∧
          ∀ mid, Within C H I (4 * B / h ^ 2 * tanh (γ * h / 2)) (fac (0.4 / (1 - t)) g (0.41 / (1 - t)))
            (uu (0.4 / (1 - t)) g ^ 2) (κ' mid))} ≤
      exp (-(N * t ^ 2 / (2 * (κ - 1 + t / 3)))) + √((0.16 / g) ^ (2 * K + 2) * Module.finrank ℝ E) := by
  refine le_trans (measureReal_mono fun ω hω => ?_) (event T sH posH hγ nt t0 t1 h0 hm κ1 hκ N0 D hz K1 g1)
  refine fun ⟨a, _, c, d⟩ => hω ⟨a, c, fun h h0 le => ?_⟩
  obtain ⟨rel, cur⟩ := d h h0 le
  exact good T sH posH hγ t1 (by linarith) q3 h0 rel cur le_rfl le_rfl B0 hC

/-- **The warm-up with the variances and the cost, for every pair of independent halves.** `RevTCost.family` with the error
`C / k`. -/
theorem family (T : ∀ h, Half μ (fun a => h ^ 2 • A a) v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫)
    (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) (nt : Nontrivial E)
    {Q : Measure (Ω × Ω)} [IsProbabilityMeasure Q] (hQ : ∀ c, Q.real {c} = pp μ c) {hp : ℝ} (p0 : 0 < hp)
    (p1 : ∀ h, 0 < h → (Relax μ (fun c => lmax (pool A c)) (fun a => lmax (A a)) (1 / 4) γ h ↔ h ≤ hp)) {κ : ℝ} (κ1 : 1 < κ)
    (hκ : hp ^ 2 * ∑ c, pp μ c * lmax (pool A c) = 0.4 / (1 - 1 / 4) ∧ Spread (pp μ) (fun c => lmax (pool A c)) κ ∨
      ∑ a, μ a * ex hp (lmax (A a)) = 0.41 * tanh (γ * hp / 2) / (1 - 1 / 4) ∧ Spread (pp μ) (ex2 (fun a => lmax (A a)) hp) κ)
    (N0 : 0 < N) (B0 : 0 < B) (hC : ∀ e, ⟪C e, e⟫ = B * ∑ b, pp μ b * ⟪e, nv v b⟫ ^ 2) {I : E →L[ℝ] E} (HI : ∀ x, H (I x) = x) :
    (draws N Q E).real {ω | ¬ (0 < pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H 10 ω.2) ω.1 ∧
      (∀ h, 0 < h → (Meas (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H 10 ω.2) ω.1 h ↔
        h ≤ pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H 10 ω.2) ω.1)) ∧
      pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H 10 ω.2) ω.1 ≤ hp ∧
      ∀ h, 0 < h → h ≤ pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H 10 ω.2) ω.1 →
        Keeps m H (chain2 μ (fun a => h ^ 2 • A a) v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h))) 0.716 1.267 1.767 ∧
        ∃ κ' : Bool → E → ℝ, Fast μ (fun a => h ^ 2 • A a) v H I m h γ B κ' ∧
          ∀ mid, Within C H I (4 * B / h ^ 2 * tanh (γ * h / 2)) 1.468 0.513 (κ' mid))} ≤
      exp (-(N / (32 * κ - 29))) + 3.7e-6 * √(Module.finrank ℝ E) := by
  have uniq : ∀ I' : E →L[ℝ] E, (∀ x, H (I' x) = x) → I' = I := fun I' h' => by
    ext x
    by_contra k
    have := posH _ (sub_ne_zero.mpr k)
    rw [map_sub, h', HI, sub_self, inner_zero_left] at this
    exact lt_irrefl _ this
  have k := event (g := 1 / 2) T sH posH hγ nt (by norm_num) (by norm_num) p0 p1 κ1 hκ N0
    (draws_batches (N := N) (E := E) hQ) draws_start (K := 10) (by norm_num) (by norm_num)
  refine le_trans (measureReal_mono fun ω hω => ?_) (k.trans (add_le_add (num_batches κ1 N) (num_start _)))
  refine fun ⟨a, b, c, d⟩ => hω ⟨a, b, c, fun h h0 le => ?_⟩
  obtain ⟨rel, cur⟩ := d h h0 le
  refine ⟨keeps_mono posH WarmBounds.num_half.1 WarmBounds.num_half.2 num_speed
    (WarmUp.good T sH posH hγ (by norm_num) (by norm_num) (by norm_num) h0 rel cur), ?_⟩
  obtain ⟨I', h', κ', L, X⟩ := good (m := m) T sH posH hγ (by norm_num) (by norm_num) (by norm_num) h0 rel cur num_half.2
    num_half.1 B0 hC
  obtain rfl := uniq I' h'
  exact ⟨κ', L, X⟩

end general

/-! ### Halves of independent draws -/

section algorithm

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H I : E →L[ℝ] E} {m : E}
  {h γ : ℝ}

/-- `CostRule.Tends` with the error `C / k` also for the cost: from every start of the position and the velocity with finite
second moments, the bias of the average of the first `k` points along `u` is at most `C / k`, and its cost differs from `κ u` by
at most `C / k`. The points are the positions that the algorithm records for `mid = false`, and the midpoints for
`mid = true`. -/
def Rate (J : Type*) [Fintype J] [DecidableEq J] (w : ι → ℝ) (ξ : ι → E) (H I : E →L[ℝ] E) (m : E) (h γ : ℝ)
    (κ : Bool → E → ℝ) : Prop :=
  ∀ mid (X : Measure (E × E)), Fin2 m X → ∀ u, u ≠ 0 → ∃ C, 0 ≤ C ∧ ∀ k : ℕ, 0 < k →
    |∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ∂CostHalves.law3 mid J w ξ (3 / 2) H m h γ (X.prod (Measure.dirac 0)) k| ≤ C / k ∧
      |CostHalves.cost mid J w ξ (3 / 2) H I m h γ (X.prod (Measure.dirac 0)) u k - κ mid u| ≤ C / k

theorem rate_iff (hN : 2 ≤ Fintype.card J) (κ : Bool → E → ℝ) :
    Fast (pr w) (fun β : J → ι => h ^ 2 • Rb ξ 1 β) (av ξ) H I m h γ (2 * Fintype.card J) κ ↔ Rate J w ξ H I m h γ κ := by
  have e : ∀ mid X k, pts mid (pr w) (fun β : J → ι => h ^ 2 • Rb ξ 1 β) (av ξ) H m h γ X k =
      CostHalves.law3 mid J w ξ (3 / 2) H m h γ (X.prod (Measure.dirac 0)) k := fun mid X k => by
    rw [CostHalves.law3_eq hN, pts, scale]
  unfold Fast Rate CostHalves.cost
  simp only [e]

/-- **The rate of the cost of the algorithm**, for every noise and every step with `h² H ≤ 1`. -/
theorem rate (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (HI : ∀ x, H (I x) = x) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ ‖x‖ ^ 2) {κ : Bool → E → ℝ} (old : CostRule.Tends J w ξ H I m h γ κ) :
    Rate J w ξ H I m h γ κ := by
  have T := WarmUp.halves (J := J) w0 w1 hξ hN h
  have J0 : (0:ℝ) < 2 * Fintype.card J := by
    have : (0:ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
    linarith
  exact (rate_iff hN κ).mp (fast T sH posH HI h0 hγ (z := 3 / 2) (g := 1) (by norm_num) one_pos (by norm_num)
    (fun x => by rw [one_mul]; exact hH x) (Half.top T.p0 T.p1) J0 ((RevTCost.tends_iff hN κ).mpr old))

/-- `rate` for the limit in `CostHalves.algo2_every`. -/
theorem of_limit (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (HI : ∀ x, H (I x) = x) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ ‖x‖ ^ 2) {κ : Bool → E → ℝ} (old : CostHalves.Limit J w ξ H I m h γ κ) :
    Rate J w ξ H I m h γ κ :=
  rate w0 w1 hξ hN sH posH HI h0 hγ hH fun mid X hX u hu => old mid _ (CostRule.start hX) u hu

/-- **`thm:cost-law`.** `CostRule.cost_law` with the error `C / k` for the cost, for the recorded positions and for the midpoints. -/
theorem cost_law (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧
      (∀ h, 0 < h → (∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) → ∃ κ : Bool → E → ℝ, Rate J w ξ H I m h γ κ ∧ ∀ mid,
        Within (Cv w ξ) H I (CostHalves.lam J h γ) (1 + 0.514 * max 1.485 (1 + 0.944 * (HalvesRule.exc J w ξ h / tanh (γ * h / 2)))) 0.264 (κ mid) ∧
        (HalvesRule.Rule J w ξ γ h → Within (Cv w ξ) H I (CostHalves.lam J h γ) 1.361 0.707 (κ mid)) ∧
        ∀ z κ₄ σ, 0 < z → z ≤ 0.4 → h ^ 2 * ∑ b : (J → ι) × (J → ι), pp (pr w) b * HalvesRule.both ξ b ≤ z → 0 ≤ κ₄ → CostRule.Fourth w ξ κ₄ →
          σ = z + StepRule.zeta J κ₄ (2 * z) → σ < 6 →
          Within (Cv w ξ) H I (CostHalves.lam J h γ) (1 + 0.241 * ((1 - σ / 6)⁻¹ * min σ (3 / 2))) 0.707 (κ mid)) ∧
      ∃ h₀ ρ, 0 < h₀ ∧ 0 ≤ ρ ∧ ∀ h, 0 < h → h ≤ h₀ → ∃ κ : Bool → E → ℝ, Rate J w ξ H I m h γ κ ∧
        ∀ mid, Within (Cv w ξ) H I (CostHalves.lam J h γ) (1 + ρ * h ^ 2) 0.707 (κ mid) := by
  obtain ⟨I, HI, main, h₀, ρ, h1, ρ0, small⟩ := CostRule.cost_law (J := J) (m := m) w0 w1 hξ hN sH posH hγ
  refine ⟨I, HI, fun h h0 hH => ?_, min h₀ (1 + ‖H‖)⁻¹, ρ, lt_min h1 (by positivity), ρ0, fun h h0 hh => ?_⟩
  · obtain ⟨κ, L, W⟩ := main h h0 hH
    exact ⟨κ, rate w0 w1 hξ hN sH posH HI h0 hγ (fun x => (hH x).trans (by nlinarith [sq_nonneg ‖x‖])) L, W⟩
  · obtain ⟨κ, L, W⟩ := small h h0 (hh.trans (min_le_left _ _))
    refine ⟨κ, rate w0 w1 hξ hN sH posH HI h0 hγ (fun x => ?_) L, W⟩
    have p : 0 < 1 + ‖H‖ := by positivity
    have a : h * (1 + ‖H‖) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (hh.trans (min_le_right _ _)) p.le
      rwa [inv_mul_cancel₀ p.ne'] at this
    have b : ⟪H x, x⟫ ≤ ‖H‖ * ‖x‖ ^ 2 := by
      calc _ ≤ ‖H x‖ * ‖x‖ := real_inner_le_norm _ _
        _ ≤ ‖H‖ * ‖x‖ * ‖x‖ := by gcongr; exact H.le_opNorm x
        _ = _ := by ring
    have c : h ^ 2 * ‖H‖ ≤ 1 := by nlinarith [mul_nonneg h0.le (norm_nonneg H)]
    calc _ ≤ h ^ 2 * (‖H‖ * ‖x‖ ^ 2) := by gcongr
      _ = h ^ 2 * ‖H‖ * ‖x‖ ^ 2 := by ring
      _ ≤ 1 * ‖x‖ ^ 2 := by gcongr
      _ = _ := one_mul _

/-- **`thm:warm-up` with the cost of an effective sample.** `RevTCost.main` with the error `C / k` for the cost. -/
theorem main [MeasurableSpace ι] [MeasurableSingletonClass ι] {q : Measure ι} [IsProbabilityMeasure q] (w0 : ∀ i, 0 ≤ w i)
    (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J) (hq : ∀ i, q.real {i} = w i)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) (tp : 0 < tr w ξ) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧
    ∃ hmax hp, 0 < hmax ∧ (∀ h, 0 < h → (HalvesRule.Rule J w ξ γ h ↔ h ≤ hmax)) ∧
      0 < hp ∧ (∀ h, 0 < h → (Relax (pr w) (HalvesRule.both (J := J) ξ) (HalvesRule.top ξ) (1 / 4) γ h ↔ h ≤ hp)) ∧
      hp ≤ 4 / 3 * hmax ∧
      (hp ^ 2 * ∑ c, pp (pr w) c * HalvesRule.both (J := J) ξ c = 0.4 / (1 - 1 / 4) ∨
        ∑ β : J → ι, pr w β * ex hp (HalvesRule.top ξ β) = 0.41 * tanh (γ * hp / 2) / (1 - 1 / 4)) ∧
      (∀ κ, 1 < κ →
        (hp ^ 2 * ∑ c, pp (pr w) c * HalvesRule.both (J := J) ξ c = 0.4 / (1 - 1 / 4) ∧
            Spread (pp (pr w)) (HalvesRule.both (J := J) ξ) κ ∨
          ∑ β : J → ι, pr w β * ex hp (HalvesRule.top ξ β) = 0.41 * tanh (γ * hp / 2) / (1 - 1 / 4) ∧
            Spread (pp (pr w)) (ex2 (HalvesRule.top (J := J) ξ) hp) κ) → ∀ N : ℕ, 0 < N →
        (draws N (batch J q) E).real {ω | ¬ (0 < step ξ H γ ω ∧ (∀ h, 0 < h → (Passes ξ H γ ω h ↔ h ≤ step ξ H γ ω)) ∧
          step ξ H γ ω ≤ hp ∧ ∀ h, 0 < h → h ≤ step ξ H γ ω → Keeps m H (HalvesRule.run J w ξ H m h γ) 0.716 1.267 1.767 ∧
            ∃ κ' : Bool → E → ℝ, Rate J w ξ H I m h γ κ' ∧
              ∀ mid, Within (Cv w ξ) H I (CostHalves.lam J h γ) 1.468 0.513 (κ' mid))} ≤
          exp (-(N / (32 * κ - 29))) + 3.7e-6 * √(Module.finrank ℝ E)) ∧
      ∀ κ, Spread (pp (pr w)) (HalvesRule.both (J := J) ξ) κ →
        Spread (pp (pr w)) (ex2 (HalvesRule.top (J := J) ξ) (0.8 * hmax)) κ →
        ∀ Λ, 0 < Λ → (∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) → ∀ N : ℕ, 0 < N →
          (draws N (batch J q) E).real {ω | step ξ H γ ω < min (0.8 * hmax) (0.4 / √Λ)} ≤ 20 * (κ - 1) / N := by
  have nt : Nontrivial E := by
    by_contra k
    rw [not_nontrivial_iff_subsingleton] at k
    have : tr w ξ = 0 := sum_eq_zero fun x _ => by rw [Subsingleton.elim (ξ x) 0]; simp
    exact absurd tp (by rw [this]; exact lt_irrefl _)
  obtain ⟨I, HI, -⟩ := inverse H posH
  obtain ⟨hmax, hp, m0, m1, p0, p1, le, eq, -, low⟩ := WarmUp.main (J := J) (m := m) w0 w1 hξ hN hq sH posH hγ tp
  have J0 : (0:ℝ) < 2 * Fintype.card J := by
    have : (0:ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
    linarith
  refine ⟨I, HI, hmax, hp, m0, m1, p0, p1, le, eq, fun κ κ1 hκ N N0 => ?_, low⟩
  have k := family (m := m) (halves (J := J) w0 w1 hξ hN) sH posH hγ nt (batch_law (J := J) hq) p0 p1 κ1 hκ N0 J0
    (cov_draws w0 w1 hξ hN) HI
  simp only [← run_chain hN, rate_iff hN] at k
  exact k

end algorithm

/-! ### Halves without replacement -/

section finite

open BatchNoReplace

variable {J : Type*} [Fintype J] [DecidableEq J] {D : Type*} [Fintype D] [DecidableEq D] {ξ : D → E} {H : E →L[ℝ] E} {m : E}
  {h γ : ℝ}

/-- **`thm:warm-up` for halves without replacement.** `RevTCost.main_finite` with the error `C / k` for the cost. By
`RevTCost.pts_finite` the limits are about the algorithm. -/
theorem main_finite [MeasurableSpace ((J ↪ D) × (J ↪ D))] [MeasurableSingletonClass ((J ↪ D) × (J ↪ D))]
    {Q : Measure ((J ↪ D) × (J ↪ D))} [IsProbabilityMeasure Q] (hQ : ∀ c, Q.real {c} = pp pu c) (hN : 2 ≤ Fintype.card J)
    (hB : Fintype.card J < Fintype.card D) (hξ : ∑ x, ξ x = 0) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫)
    (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) (tp : 0 < tr (un D) ξ) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧
    ∃ hmax hp, 0 < hmax ∧ (∀ h, 0 < h → (Rule pu (fun β : J ↪ D => Rw ξ 1 β) γ h ↔ h ≤ hmax)) ∧
      0 < hp ∧ (∀ h, 0 < h → (Relax pu (fun c => lmax (pool (fun β : J ↪ D => Rw ξ 1 β) c))
        (fun β : J ↪ D => lmax (Rw ξ 1 β)) (1 / 4) γ h ↔ h ≤ hp)) ∧ hp ≤ 4 / 3 * hmax ∧
      ∀ κ, 1 < κ →
        (hp ^ 2 * ∑ c, pp pu c * lmax (pool (fun β : J ↪ D => Rw ξ 1 β) c) = 0.4 / (1 - 1 / 4) ∧
            Spread (pp pu) (fun c => lmax (pool (fun β : J ↪ D => Rw ξ 1 β) c)) κ ∨
          ∑ β : J ↪ D, pu β * ex hp (lmax (Rw ξ 1 β)) = 0.41 * tanh (γ * hp / 2) / (1 - 1 / 4) ∧
            Spread (pp pu) (ex2 (fun β : J ↪ D => lmax (Rw ξ 1 β)) hp) κ) → ∀ N : ℕ, 0 < N →
        (draws N Q E).real {ω | ¬ (0 < pick (fun c => lmax (pool (fun β : J ↪ D => Rw ξ 1 β) c))
            (fun β : J ↪ D => lmax (Rw ξ 1 β)) γ (est H 10 ω.2) ω.1 ∧
          (∀ h, 0 < h → (Meas (fun c => lmax (pool (fun β : J ↪ D => Rw ξ 1 β) c)) (fun β : J ↪ D => lmax (Rw ξ 1 β)) γ
              (est H 10 ω.2) ω.1 h ↔
            h ≤ pick (fun c => lmax (pool (fun β : J ↪ D => Rw ξ 1 β) c)) (fun β : J ↪ D => lmax (Rw ξ 1 β)) γ
              (est H 10 ω.2) ω.1)) ∧
          pick (fun c => lmax (pool (fun β : J ↪ D => Rw ξ 1 β) c)) (fun β : J ↪ D => lmax (Rw ξ 1 β)) γ
            (est H 10 ω.2) ω.1 ≤ hp ∧
          ∀ h, 0 < h → h ≤ pick (fun c => lmax (pool (fun β : J ↪ D => Rw ξ 1 β) c)) (fun β : J ↪ D => lmax (Rw ξ 1 β)) γ
            (est H 10 ω.2) ω.1 → Keeps m H (BatchNoReplace.law J ξ (3 / 2) H m h γ) 0.716 1.267 1.767 ∧
            ∃ κ' : Bool → E → ℝ, Fast (pu (J := J) (D := D)) (fun β : J ↪ D => h ^ 2 • Rw ξ 1 β) (fun β => av ξ β) H I m h γ
                (2 * Fintype.card J) κ' ∧
              ∀ mid, Within (((Fintype.card D - Fintype.card J) / (Fintype.card D - 1) : ℝ) • Cv (un D) ξ) H I
                (CostHalves.lam J h γ) 1.468 0.513 (κ' mid))} ≤
          exp (-(N / (32 * κ - 29))) + 3.7e-6 * √(Module.finrank ℝ E) := by
  have nt : Nontrivial E := by
    by_contra k
    rw [not_nontrivial_iff_subsingleton] at k
    have : tr (un D) ξ = 0 := sum_eq_zero fun x _ => by rw [Subsingleton.elim (ξ x) 0]; simp
    exact absurd tp (by rw [this]; exact lt_irrefl _)
  have sc : ∀ h : ℝ, (fun β : J ↪ D => Rw ξ h β) = fun β : J ↪ D => h ^ 2 • Rw ξ 1 β := fun h => by
    funext β; exact Rw_scale h _
  have T : ∀ h, Half (pu (J := J) (D := D)) (fun β : J ↪ D => h ^ 2 • Rw ξ 1 β) (fun β => av ξ β) h := fun h => by
    rw [← sc]; exact half hN hB.le hξ h
  have run : ∀ h, chain2 (pu (J := J) (D := D)) (fun β : J ↪ D => h ^ 2 • Rw ξ 1 β) (fun β => av ξ β) (3 / 2) H m h
      (exp (-γ * h)) √(1 - exp (-2 * γ * h)) = BatchNoReplace.law J ξ (3 / 2) H m h γ := fun h => by
    funext X k
    unfold BatchNoReplace.law
    rw [sc]
  obtain ⟨I, HI, -⟩ := inverse H posH
  obtain ⟨hmax, hp, m0, m1, p0, p1, le, -⟩ := WarmUp.main_finite (m := m) hQ hN hB hξ sH posH hγ tp
  have J0 : (0:ℝ) < 2 * Fintype.card J := by
    have : (0:ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
    linarith
  refine ⟨I, HI, hmax, hp, m0, m1, p0, p1, le, fun κ κ1 hκ N N0 => ?_⟩
  have k := family (m := m) T sH posH hγ nt hQ p0 p1 κ1 hκ N0 J0 (RevTCost.cov_finite hN hB.le hξ) HI
  simp only [run] at k
  exact k

end finite

end RTS.BigCostAnyLaw
