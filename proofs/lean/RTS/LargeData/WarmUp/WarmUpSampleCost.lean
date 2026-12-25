import RTS.LargeData.WarmUp.WarmUpTheorem
import RTS.LargeData.WarmUp.WarmUpExample
import RTS.Cost.CostLaw.CostUnderStepRule

/-!
# The cost of an effective sample at the step of the warm-up (paper: `thm:warm-up`(iii))

`law` is the cost law of `thm:cost-law` for any pair of independent halves, with a bound `z` on the mean covariance of the kick
noise, a bound `g` on `h² H` and a bound `r tanh (γ h / 2)` on the mean excess over the cut. The factors are `uu z g ^ 2` for the
refresh in the lower bound and `fac z g r` for the noise of the score in the upper bound. The numbers of `thm:cost-law` under
the step rule belong to `z = 0.4`, `g = 0.16` and `r = 0.41` (`num_rule`), and the numbers `0.513` and `1.468` to the thresholds
times `4/3` and `g = 1/2` (`num_half`). `event` is the event of the warm-up: every step up to the picked one satisfies the
relaxed rule and `h² H ≤ g`. `main` is `thm:warm-up` with the variances and the cost in one event, and `main_finite` is the same
for halves without replacement.
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.AlgoTwo RTS.BatchVar RTS.NoiseLimit RTS.NfxForm RTS.WarmRule RTS.WarmBounds RTS.WarmPower RTS.WarmUp
open RTS.CostHalves (Within)
open RTS.CostLaw (unit)
open scoped RealInnerProductSpace

namespace RTS.RevTCost

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### The factors -/

/-- The factor of the noise of the score in the upper bound. -/
noncomputable def fac (z g r : ℝ) : ℝ := 1 + 3 / 16 * (1 + Gu (3 / 2) (19 / 16 * z + g)) * up z g r

variable {z g r : ℝ}

/-- The factor as it stands in the paper, with `τ = up z g r` and `1 - q / 4 = uu z g`. -/
theorem fac_eq : fac z g r = 1 + 1083 / 4096 * (up z g r / uu z g) := by
  unfold fac Gu
  rw [show 1 - (19 / 16 * z + g) / 4 = uu z g from rfl]
  ring

/-- The factors of `thm:cost-law` under the step rule. -/
theorem num_rule : 0.707 ≤ uu 0.4 0.16 ^ 2 ∧ fac 0.4 0.16 0.41 ≤ 1.361 := by
  have a : up 0.4 0.16 0.41 ≤ 1.146 := num_old.2
  constructor
  · unfold uu; norm_num
  · have b : 3 / 16 * (1 + Gu (3 / 2) (19 / 16 * 0.4 + 0.16)) ≤ 0.315 := by unfold Gu; norm_num
    have c : 0 ≤ 3 / 16 * (1 + Gu (3 / 2) (19 / 16 * 0.4 + 0.16)) := by unfold Gu; norm_num
    have p : 0 ≤ up 0.4 0.16 0.41 := le_max_of_le_right (by positivity)
    unfold fac
    calc _ ≤ 1 + 0.315 * (1.146 : ℝ) := by gcongr
      _ ≤ _ := by norm_num

/-- The factors for thresholds that are missed by the factor `4/3` and `h² H ≤ 1/2`. -/
theorem num_half : 0.513 ≤ uu (0.4 / (1 - 1 / 4)) (1 / 2) ^ 2 ∧
    fac (0.4 / (1 - 1 / 4)) (1 / 2) (0.41 / (1 - 1 / 4)) ≤ 1.468 := by
  have a := WarmBounds.num_half.2
  constructor
  · unfold uu; norm_num
  · have b : 3 / 16 * (1 + Gu (3 / 2) (19 / 16 * (0.4 / (1 - 1 / 4)) + 1 / 2)) ≤ 0.36895 := by unfold Gu; norm_num
    have c : 0 ≤ 3 / 16 * (1 + Gu (3 / 2) (19 / 16 * (0.4 / (1 - 1 / 4)) + 1 / 2)) := by unfold Gu; norm_num
    have p : 0 ≤ up (0.4 / (1 - 1 / 4)) (1 / 2) (0.41 / (1 - 1 / 4)) := le_max_of_le_right (by norm_num; positivity)
    unfold fac
    calc _ ≤ 1 + 0.36895 * (1.267 : ℝ) := by gcongr
      _ ≤ _ := by norm_num

/-! ### The cost law for two halves -/

section general

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {R A : Ω → E →L[ℝ] E} {v : Ω → E} {H C : E →L[ℝ] E} {m : E}
  {h γ t g z r B f β : ℝ}

/-- The law of the state and of the sum of the centered points after `k` steps of the chain with the refresh and the cut `3/2`,
from the start `X` with an empty sum. The points are the midpoints for `mid = true` and the positions after each step for
`mid = false`. -/
noncomputable def pts (mid : Bool) (μ : Ω → ℝ) (R : Ω → E →L[ℝ] E) (v : Ω → E) (H : E →L[ℝ] E) (m : E) (h γ : ℝ)
    (X : Measure (E × E)) (k : ℕ) : Measure ((E × E) × E) :=
  CostHalves.sums mid μ R v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) (X.prod (Measure.dirac 0)) k

/-- `CostRule.Tends` for any pair of halves, where a step uses `B` datum-gradients: from every start with finite second moments
the bias of the average of the first `k` points along `u` is at most `C / k`, and `k B` times its mean square error in units of
the variance of the target tends to `κ u` with an error of at most `C / √k`. -/
def Tends (μ : Ω → ℝ) (R : Ω → E →L[ℝ] E) (v : Ω → E) (H I : E →L[ℝ] E) (m : E) (h γ B : ℝ) (κ : Bool → E → ℝ) : Prop :=
  ∀ mid (X : Measure (E × E)), Fin2 m X → ∀ u, u ≠ 0 → ∃ C, 0 ≤ C ∧ ∀ k : ℕ, 0 < k →
    |∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ∂pts mid μ R v H m h γ X k| ≤ C / k ∧
      |k * B * (∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ^ 2 ∂pts mid μ R v H m h γ X k) / ⟪u, I u⟫ - κ mid u| ≤ C / √k

/-- **The cost law for two halves** with the cut `3/2`, for every size of the noise and of the curvature with
`19/16 z + g ≤ 3`. `C` is the covariance of the mean error of a batch times the number `B` of its datum-gradients. -/
theorem law (T : Half μ R v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (z0 : 0 ≤ z) (g0 : 0 < g) (q3 : 19 / 16 * z + g ≤ 3) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2)
    (hz : ∀ e, ∑ a, μ a * ⟪R a e, e⟫ ≤ z * ‖e‖ ^ 2) {l : Ω → ℝ} (l0 : ∀ a, 0 ≤ l a)
    (hl : ∀ a x, ⟪R a x, x⟫ ≤ (3 / 2 + l a) * ‖x‖ ^ 2) (hr : ∑ a, μ a * l a ≤ r * tanh (γ * h / 2))
    (hf : fac z g r ≤ f) (hβ : β ≤ uu z g ^ 2) (B0 : 0 < B) (hC : ∀ e, ⟪C e, e⟫ = B * ∑ b, pp μ b * ⟪e, nv v b⟫ ^ 2) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ κ : Bool → E → ℝ, Tends μ R v H I m h γ B κ ∧
      ∀ mid, Within C H I (4 * B / h ^ 2 * tanh (γ * h / 2)) f β (κ mid) := by
  have u1 := uu_ge q3
  have u2 := uu_le z0 g0.le
  have dn := den u1
  have u0 : 0 < uu z g := by linarith
  have ue : 1 - (19 / 16 * z + g) / 4 = uu z g := rfl
  obtain ⟨c, hc⟩ : ∃ c, c = exp (-γ * h) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = √(1 - exp (-2 * γ * h)) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; exact exp_pos _
  have c1 : c < 1 := by rw [hc, exp_lt_one_iff]; nlinarith [mul_pos hγ h0]
  have e2 : exp (-2 * γ * h) = c ^ 2 := by rw [hc, ← exp_nat_mul]; push_cast; ring_nf
  have d : 0 < 1 - c ^ 2 := by nlinarith
  have s2 : s ^ 2 = 1 - c ^ 2 := by rw [hs, e2, sq_sqrt d.le]
  have s0 : s ≠ 0 := by rw [hs, e2]; exact (sqrt_pos.mpr d).ne'
  have th : tanh (γ * h / 2) = (1 - c) / (1 + c) := by rw [hc]; exact CostHalves.tanh_half γ h
  have a0 : 1 ≤ (1.1875 - 0.2645 / uu z g)⁻¹ := by
    refine (one_le_inv₀ dn).mpr ?_
    have : 0.2645 / 1 ≤ 0.2645 / uu z g := by gcongr
    norm_num at this ⊢
    linarith
  have a1 : (1.1875 - 0.2645 / uu z g)⁻¹ ≤ up z g r := le_max_left _ _
  have a2 : 1 + r / (4 * uu z g ^ 2) ≤ up z g r := le_max_right _ _
  have L0 : 0 ≤ ∑ a, μ a * l a := sum_nonneg fun a _ => mul_nonneg (T.p0 a) (l0 a)
  obtain ⟨I, HI, k', hk', main⟩ := CostHalves.halves_law (m := m) (ω := 3 / 2) (c := c) (s := s) (a := up z g r) (t := 1)
    (L := ∑ a, μ a * l a) (z := z) (g := g) (q := 19 / 16 * z + g) (ζ := 3 / 4) T (by norm_num) (by norm_num) sH posH h0
    (by rw [s2]; ring) c0.le (Or.inl s0) (fun e => (T.below e).trans (hz e)) hH (by ring) (by positivity) (by linarith)
    (fun e => T.missed l0 hl e) (a0.trans a1) one_pos L0
    (by
      have k : 1.1875 - 0.2645 / uu z g ≤ 1 - 3 / 2 / 8 * Gu (3 / 2) (19 / 16 * z + g) := by
        unfold Gu
        rw [ue]
        have : 1083 / 4096 / uu z g ≤ 0.2645 / uu z g := by gcongr; norm_num
        calc 1.1875 - 0.2645 / uu z g ≤ 19 / 16 - 1083 / 4096 / uu z g := by norm_num at this ⊢; linarith
          _ = _ := by ring
      calc (1 : ℝ) = (1.1875 - 0.2645 / uu z g)⁻¹ * (1.1875 - 0.2645 / uu z g) := (inv_mul_cancel₀ dn.ne').symm
        _ ≤ _ := mul_le_mul a1 k dn.le (by linarith))
    (by
      rw [ue]
      rw [th] at hr
      have p1 : 0 < 1 + c := by linarith
      have d' : 0 ≤ 1 - c := by linarith
      have k1 := mul_le_mul_of_nonneg_right hr p1.le
      have k2 : r * ((1 - c) / (1 + c)) * (1 + c) = r * (1 - c) := by field_simp
      rw [k2] at k1
      refine k1.trans ?_
      have k3 := mul_le_mul_of_nonneg_left (by linarith : r / (4 * uu z g ^ 2) ≤ up z g r - 1)
        (mul_nonneg (by positivity) d' : 0 ≤ 4 * uu z g ^ 2 * (1 - c))
      calc _ = 4 * uu z g ^ 2 * (1 - c) * (r / (4 * uu z g ^ 2)) := by field_simp
        _ ≤ _ := k3)
    (fun e => (CostHalves.spread_cut T (by norm_num) e).trans (le_of_eq (by ring)))
  have lam : B * (2 * s / (h * (1 + c))) ^ 2 = 4 * B / h ^ 2 * tanh (γ * h / 2) := by
    have p1 : 0 < 1 + c := by linarith
    rw [th, div_pow, mul_pow, s2]
    field_simp
    ring
  refine ⟨I, HI, fun mid u => B * k' mid u / ⟪u, I u⟫, fun mid X hX u hu => ?_, fun mid => Within.of sH posH HI fun u hu => ?_⟩
  · have V0 := CostLaw.posJ posH HI hu
    obtain ⟨C', C0, hC'⟩ := main mid (X.prod (Measure.dirac 0)) (CostRule.start hX) u
    refine ⟨C' + 2 * B * C' / ⟪u, I u⟫, by positivity, fun k hk => ?_⟩
    have k0 : (0:ℝ) < k := by exact_mod_cast hk
    obtain ⟨h1, h2⟩ := hC' k
    have el : pts mid μ R v H m h γ X k = CostHalves.sums mid μ R v (3 / 2) H m h c s (X.prod (Measure.dirac 0)) k := by
      rw [pts, hc, hs]
    have x1 : 0 ≤ 2 * B * C' / ⟪u, I u⟫ := by positivity
    constructor
    · have e1 : ∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ∂pts mid μ R v H m h γ X k =
          (k:ℝ)⁻¹ * ∫ x, ⟪u, x.2⟫ ∂CostHalves.sums mid μ R v (3 / 2) H m h c s (X.prod (Measure.dirac 0)) k := by
        rw [el, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [real_inner_smul_right])
      rw [e1, abs_mul, abs_of_pos (inv_pos.mpr k0), ← div_eq_inv_mul]
      gcongr; linarith
    · have e1 : ∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ^ 2 ∂pts mid μ R v H m h γ X k =
          (k:ℝ)⁻¹ ^ 2 * ∫ x, ⟪u, x.2⟫ ^ 2 ∂CostHalves.sums mid μ R v (3 / 2) H m h c s (X.prod (Measure.dirac 0)) k := by
        rw [el, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [real_inner_smul_right]; ring)
      rw [e1]
      refine (CostLinear.to_average V0 B0.le C0 hk h2).trans ?_
      gcongr; linarith
  · have V0 := CostLaw.posJ posH HI hu
    obtain ⟨b1, b2⟩ := hk' mid u
    obtain ⟨N, hN⟩ : ∃ N, N = ∑ b, pp μ b * ⟪I u, nv v b⟫ ^ 2 := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F, F = (2 * s / (h * (1 + c))) ^ 2 * ‖I u‖ ^ 2 := ⟨_, rfl⟩
    have N0 : 0 ≤ N := by rw [hN]; exact sum_nonneg fun b _ => mul_nonneg (mul_nonneg (T.p0 _) (T.p0 _)) (sq_nonneg _)
    have F0 : 0 ≤ F := by rw [hF]; positivity
    have x1 : unit I C u = B * N / ⟪u, I u⟫ := by rw [unit, hC, hN]
    have x2 : 4 * B / h ^ 2 * tanh (γ * h / 2) * unit I (ContinuousLinearMap.id ℝ E) u = B * F / ⟪u, I u⟫ := by
      rw [CostHalves.unit_one, ← lam, hF]; ring
    rw [← hN, ← hF, ue] at b1
    rw [← hN, ← hF] at b2
    rw [mul_assoc β, x1, x2]
    change _ ≤ B * k' mid u / ⟪u, I u⟫ ∧ B * k' mid u / ⟪u, I u⟫ ≤ _
    constructor
    · calc _ = B * (N + β * F) / ⟪u, I u⟫ := by ring
        _ ≤ B * (N + uu z g ^ 2 * F) / ⟪u, I u⟫ := by gcongr
        _ ≤ _ := by gcongr
    · have fe : 1 + up z g r * ((Gu (3 / 2) (19 / 16 * z + g) + 1) / 4 * (3 / 4)) = fac z g r := by unfold fac; ring
      rw [fe] at b2
      calc _ ≤ B * (fac z g r * N + F) / ⟪u, I u⟫ := by gcongr
        _ ≤ B * (f * N + F) / ⟪u, I u⟫ := by gcongr
        _ = _ := by ring

/-- A step that satisfies the relaxed rule and `h² H ≤ g` has the cost law. -/
theorem good (T : ∀ h, Half μ (fun a => h ^ 2 • A a) v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫)
    (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) (t1 : t < 1) (g0 : 0 < g) (q3 : 19 / 16 * (0.4 / (1 - t)) + g ≤ 3)
    (h0 : 0 < h) (rel : Relax μ (fun c => lmax (pool A c)) (fun a => lmax (A a)) t γ h)
    (cur : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) (hf : fac (0.4 / (1 - t)) g (0.41 / (1 - t)) ≤ f)
    (hβ : β ≤ uu (0.4 / (1 - t)) g ^ 2) (B0 : 0 < B) (hC : ∀ e, ⟪C e, e⟫ = B * ∑ b, pp μ b * ⟪e, nv v b⟫ ^ 2) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ κ : Bool → E → ℝ, Tends μ (fun a => h ^ 2 • A a) v H I m h γ B κ ∧
      ∀ mid, Within C H I (4 * B / h ^ 2 * tanh (γ * h / 2)) f β (κ mid) := by
  have d : 0 < 1 - t := by linarith
  have T1 := half_one T
  refine law (T h) sH posH h0 hγ (by positivity) g0 q3 cur (fun e => ?_) (l := fun a => ex h (lmax (A a)))
    (fun a => ex_nonneg _ _) (fun a x => ?_) ?_ hf hβ B0 hC
  · have a := mul_le_mul_of_nonneg_left (T1.rule_mean le_rfl e) (sq_nonneg h)
    have b : ∑ a, μ a * ⟪(h ^ 2 • A a) e, e⟫ = h ^ 2 * ∑ a, μ a * ⟪A a e, e⟫ := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      change μ a * ⟪h ^ 2 • A a e, e⟫ = _
      rw [real_inner_smul_left]; ring
    rw [b]
    refine a.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right rel.1 (sq_nonneg _)
  · have k := mul_le_mul_of_nonneg_left (lmax_le (T1.sym a) x) (sq_nonneg h)
    have l : h ^ 2 * lmax (A a) - 3 / 2 ≤ ex h (lmax (A a)) := le_max_left _ _
    change ⟪h ^ 2 • A a x, x⟫ ≤ _
    rw [real_inner_smul_left]
    refine k.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · refine rel.2.trans (le_of_eq ?_)
    ring

/-! ### The event of the warm-up -/

variable {W : Type*} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P] {N : ℕ} [MeasurableSpace (Ω × Ω)]
  [MeasurableSingletonClass (Ω × Ω)] {b : Fin N → W → Ω × Ω} {z : W → E}

/-- **The event of the warm-up.** Except with the probability in `WarmUp.general` the picked step exists, it is the largest one
that passes the measured rule, it is at most `ht`, and every step up to it satisfies the relaxed rule and `h² H ≤ g`. -/
theorem event (T : ∀ h, Half μ (fun a => h ^ 2 • A a) v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫)
    (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) (nt : Nontrivial E) (t0 : 0 < t) (t1 : t < 1) {ht : ℝ} (h0 : 0 < ht)
    (hm : ∀ h, 0 < h → (Relax μ (fun c => lmax (pool A c)) (fun a => lmax (A a)) t γ h ↔ h ≤ ht)) {κ : ℝ} (κ1 : 1 < κ)
    (hκ : (ht ^ 2 * ∑ c, pp μ c * lmax (pool A c) = 0.4 / (1 - t) ∧ Spread (pp μ) (fun c => lmax (pool A c)) κ) ∨
      (∑ a, μ a * ex ht (lmax (A a)) = 0.41 * tanh (γ * ht / 2) / (1 - t) ∧ Spread (pp μ) (ex2 (fun a => lmax (A a)) ht) κ))
    (N0 : 0 < N) (D : Draws (pp μ) b P) (hz : HasLaw z (stdGaussian E) P) {K : ℕ} (K1 : 1 ≤ K) (g1 : 1 / 4 ≤ g) :
    P.real {ω | ¬ (0 < pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H K (z ω)) (fun r => b r ω) ∧
      (∀ h, 0 < h → (Meas (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H K (z ω)) (fun r => b r ω) h ↔
        h ≤ pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H K (z ω)) fun r => b r ω)) ∧
      pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H K (z ω)) (fun r => b r ω) ≤ ht ∧
      ∀ h, 0 < h → h ≤ pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H K (z ω)) (fun r => b r ω) →
        Relax μ (fun c => lmax (pool A c)) (fun a => lmax (A a)) t γ h ∧ ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2)} ≤
      exp (-(N * t ^ 2 / (2 * (κ - 1 + t / 3)))) + √((0.16 / g) ^ (2 * K + 2) * Module.finrank ℝ E) := by
  have g0 : 0 < g := by linarith
  have T1 := half_one T
  have s0 : ∀ c, 0 ≤ lmax (pool A c) := T1.pool_nonneg
  have l0 : ∀ a, 0 ≤ lmax (A a) := fun a => lmax_nonneg (T1.sym a) (T1.nn a)
  obtain ⟨Λ, e, he, hHe, hΛ⟩ := exists_top sH
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n + 1 := Nat.exists_eq_succ_of_ne_zero Module.finrank_pos.ne'
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (0.16 / g) ^ (2 * K + 2) := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := by rw [hσ]; positivity
  have σ3 : σ ≤ 1 / 3 := by
    have a : 0.16 / g ≤ 0.64 := by rw [div_le_iff₀ g0]; norm_num at g1 ⊢; linarith
    calc σ ≤ 0.64 ^ (2 * K + 2) := by rw [hσ]; exact pow_le_pow_left₀ (by positivity) a _
      _ ≤ 0.64 ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ _ := by norm_num
  have a := overshoot D N0 T1.p1 s0 l0 hγ t0 t1 κ1 h0 hκ fun ω => est H K (z ω)
  have B : P.real {ω | z ω = 0 ∨ ⟪z ω, e⟫ ^ 2 < σ * ‖z ω‖ ^ 2} ≤ √(σ * (n + 1)) := by
    have ms : MeasurableSet {x : E | x = 0 ∨ ⟪x, e⟫ ^ 2 < σ * ‖x‖ ^ 2} := by
      have a : MeasurableSet {x : E | ⟪x, e⟫ ^ 2 < σ * ‖x‖ ^ 2} := measurableSet_lt (by fun_prop) (by fun_prop)
      exact (measurableSet_singleton (0 : E)).union a
    have k := bad_start hn he σ0 σ3
    rw [← hz.map_eq, Measure.map_apply_of_aemeasurable hz.aemeasurable ms] at k
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top k
    rwa [ENNReal.toReal_ofReal (sqrt_nonneg _)] at this
  rw [hn, ← hσ]
  push_cast
  refine le_trans (measureReal_mono fun ω hω => ?_) ((measureReal_union_le _ _).trans (add_le_add a B))
  by_contra k
  rw [Set.mem_union, not_or, Set.mem_setOf_eq, Set.mem_setOf_eq, not_lt, not_or, not_lt] at k
  obtain ⟨k1, z0, k2⟩ := k
  refine hω ?_
  have ρ0 := (est_spec sH posH he hHe hΛ K z0).1
  obtain ⟨p, q⟩ := pick_spec (γ := γ) s0 l0 hγ ρ0 fun r => b r ω
  refine ⟨p, q, k1, fun h hh le => ⟨(hm h hh).mpr (le.trans k1), fun x => ?_⟩⟩
  have c := curvature sH posH he hHe hΛ K z0 g0 hh ((q h hh).mpr le).1 (by rw [← hσ]; exact k2)
  calc _ ≤ h ^ 2 * (Λ * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (hΛ x) (sq_nonneg _)
    _ = h ^ 2 * Λ * ‖x‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c (sq_nonneg _)

/-- **The cost at the step of the warm-up in general form**, for any slack `t`, any number `K` of power steps and any bound `g`
on `h² H`, as in `WarmUp.general`. -/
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
        ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ κ' : Bool → E → ℝ, Tends μ (fun a => h ^ 2 • A a) v H I m h γ B κ' ∧
          ∀ mid, Within C H I (4 * B / h ^ 2 * tanh (γ * h / 2)) (fac (0.4 / (1 - t)) g (0.41 / (1 - t)))
            (uu (0.4 / (1 - t)) g ^ 2) (κ' mid))} ≤
      exp (-(N * t ^ 2 / (2 * (κ - 1 + t / 3)))) + √((0.16 / g) ^ (2 * K + 2) * Module.finrank ℝ E) := by
  refine le_trans (measureReal_mono fun ω hω => ?_) (event T sH posH hγ nt t0 t1 h0 hm κ1 hκ N0 D hz K1 g1)
  refine fun ⟨a, _, c, d⟩ => hω ⟨a, c, fun h h0 le => ?_⟩
  obtain ⟨rel, cur⟩ := d h h0 le
  exact good T sH posH hγ t1 (by linarith) q3 h0 rel cur le_rfl le_rfl B0 hC

/-- **The warm-up with the variances and the cost, for every pair of independent halves** whose estimates grow like `h²`, with
ten steps of power iteration and `t = 1/4`. `hp` is the largest step of the relaxed rule. -/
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
        ∃ κ' : Bool → E → ℝ, Tends μ (fun a => h ^ 2 • A a) v H I m h γ B κ' ∧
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

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The thermometer at the step of the warm-up.** An average of the limits in `Keeps` over unit vectors `u i` with the
probabilities `q i` lies in the same range, for any bounds `lo` and `hi`. -/
theorem reading {Θ : E → ℝ} {lo hi : ℝ} (hΘ : ∀ b, lo * ‖b‖ ^ 2 ≤ Θ b ∧ Θ b ≤ hi * ‖b‖ ^ 2) {K : Type*} [Fintype K] {q : K → ℝ}
    (q0 : ∀ i, 0 ≤ q i) (q1 : ∑ i, q i = 1) {u : K → E} (hu : ∀ i, ‖u i‖ = 1) :
    lo ≤ ∑ i, q i * Θ (u i) ∧ ∑ i, q i * Θ (u i) ≤ hi := by
  have a : ∀ i, lo ≤ Θ (u i) ∧ Θ (u i) ≤ hi := fun i => by simpa [hu i] using hΘ (u i)
  constructor
  · calc lo = ∑ i, q i * lo := by rw [← sum_mul, q1, one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (a i).1 (q0 i)
  · calc _ ≤ ∑ i, q i * hi := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (a i).2 (q0 i)
      _ = _ := by rw [← sum_mul, q1, one_mul]

end general

/-! ### Halves of independent draws -/

section algorithm

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H I : E →L[ℝ] E} {m : E}
  {h γ : ℝ}

/-- For halves of independent draws `Tends` is the statement of `CostRule` about the algorithm. -/
theorem tends_iff (hN : 2 ≤ Fintype.card J) (κ : Bool → E → ℝ) :
    Tends (pr w) (fun β : J → ι => h ^ 2 • Rb ξ 1 β) (av ξ) H I m h γ (2 * Fintype.card J) κ ↔
      CostRule.Tends J w ξ H I m h γ κ := by
  have e : ∀ mid X k, pts mid (pr w) (fun β : J → ι => h ^ 2 • Rb ξ 1 β) (av ξ) H m h γ X k =
      CostHalves.law3 mid J w ξ (3 / 2) H m h γ (X.prod (Measure.dirac 0)) k := fun mid X k => by
    rw [CostHalves.law3_eq hN, pts, scale]
  unfold Tends CostRule.Tends CostHalves.cost
  simp only [e]

/-- The covariance of the score of one datum is `B` times the covariance of the mean error of a batch. -/
theorem cov_draws (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J) (e : E) :
    ⟪Cv w ξ e, e⟫ = 2 * Fintype.card J * ∑ b : (J → ι) × (J → ι), pp (pr w) b * ⟪e, nv (av ξ) b⟫ ^ 2 := by
  have k := (half_batch (J := J) (h := 1) w0 w1 hξ hN).noise_cov e
  rw [half_cov w0 w1 hξ hN, real_inner_smul_left] at k
  simp only [one_mul] at k
  have J0 : (0:ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
  rw [k]
  field_simp

/-- **`thm:warm-up` with the cost of an effective sample.** The setting, `hmax` and `hp` are as in `WarmUp.main`, and `I` is the
covariance of the target. (i) and (iii): except with probability `exp (-N / (32 κ - 29)) + 3.7e-6 √D` the picked step `ĥ` is the
largest one that passes the measured rule, it is at most `hp`, and for every step `h ≤ ĥ` the second moments have the bounds of
`WarmUp.main`, and the cost of an effective sample has a limit `κ' u` from every start that satisfies the bounds of
`thm:cost-law` with `β = 0.513` and `f = 1.468`, along every direction, summed over uncorrelated coordinates, and for the worst
direction. (ii) is the lower bound for `ĥ` of `WarmUp.main`. -/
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
            ∃ κ' : Bool → E → ℝ, CostRule.Tends J w ξ H I m h γ κ' ∧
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
  simp only [← run_chain hN, tends_iff hN] at k
  exact k

end algorithm

/-! ### Halves without replacement -/

section finite

open BatchNoReplace

variable {J : Type*} [Fintype J] [DecidableEq J] {D : Type*} [Fintype D] [DecidableEq D] {ξ : D → E} {H I : E →L[ℝ] E} {m : E}
  {h γ : ℝ}

/-- One step of the algorithm with halves without replacement together with the sum of the centered points, as in
`CostHalves.run2`. -/
noncomputable def run2 (mid : Bool) (ξ : D → E) (H : E →L[ℝ] E) (m : E) (h γ : ℝ) (β : (J ↪ D) × (J ↪ D))
    (x : ((E × E) × E) × E) : (E × E) × E :=
  (algo (1 - Fintype.card J / Fintype.card D) h γ (3 / 2) (fun y j => -H (y - m) + ξ (β.1 j)) (fun y j => -H (y - m) + ξ (β.2 j))
      x.1.1.1 x.1.1.2 x.2,
    x.1.2 + ((if mid then x.1.1.1 + (h / 2) • x.1.1.2 else
      (algo (1 - Fintype.card J / Fintype.card D) h γ (3 / 2) (fun y j => -H (y - m) + ξ (β.1 j))
        (fun y j => -H (y - m) + ξ (β.2 j)) x.1.1.1 x.1.1.2 x.2).1) - m))

/-- For halves without replacement `pts` is the law of the algorithm and of the sum of its points. -/
theorem pts_finite (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (mid : Bool) (X : Measure (E × E)) (k : ℕ) :
    pts mid (pu (J := J) (D := D)) (fun β : J ↪ D => h ^ 2 • Rw ξ 1 β) (fun β => av ξ β) H m h γ X k =
      CostLinear.law (pp pu) (run2 (J := J) mid ξ H m h γ) (X.prod (Measure.dirac 0)) k := by
  have e : run2 (J := J) mid ξ H m h γ = fun b => CostStep.stpB mid H (Ks (fun b : (J ↪ D) × (J ↪ D) => cutm (3 / 2) (Rw ξ h b.1))
      (fun b => cutm (3 / 2) (Rw ξ h b.2)) b) m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) (nv (fun β : J ↪ D => av ξ β) b) := by
    funext β x
    simp only [run2, CostStep.stpB, algo_eq hN hB β]
  have sc : (fun β : J ↪ D => Rw ξ h β) = fun β : J ↪ D => h ^ 2 • Rw ξ 1 β := by funext β; exact Rw_scale h _
  rw [e, pts, ← sc, CostHalves.sums]

/-- `B` times the covariance of the mean error of a batch from two halves without replacement. -/
theorem cov_finite (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card D) (hξ : ∑ x, ξ x = 0) (e : E) :
    ⟪(((Fintype.card D - Fintype.card J) / (Fintype.card D - 1) : ℝ) • Cv (un D) ξ : E →L[ℝ] E) e, e⟫ =
      2 * Fintype.card J * ∑ b : (J ↪ D) × (J ↪ D), pp pu b * ⟪e, nv (fun β : J ↪ D => av ξ β) b⟫ ^ 2 := by
  have k := whole (J := J) (h := 1) hN hB hξ e
  rw [Zc_apply, real_inner_smul_left] at k
  simp only [one_mul] at k
  have J0 : (0:ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
  rw [k]
  change ⟪((Fintype.card D - Fintype.card J) / (Fintype.card D - 1) : ℝ) • Cv (un D) ξ e, e⟫ = _
  rw [real_inner_smul_left]
  field_simp

/-- **`thm:warm-up` with the cost of an effective sample for halves without replacement.** The bounds are the ones of `main`
with `(N - B/2) / (N - 1)` times the covariance of the score of one datum. By `pts_finite` the limits are about the algorithm. -/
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
            ∃ κ' : Bool → E → ℝ, Tends (pu (J := J) (D := D)) (fun β : J ↪ D => h ^ 2 • Rw ξ 1 β) (fun β => av ξ β) H I m h γ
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
  have k := family (m := m) T sH posH hγ nt hQ p0 p1 κ1 hκ N0 J0 (cov_finite hN hB.le hξ) HI
  simp only [run] at k
  exact k

end finite

/-! ### An example -/

section example_plane

open WarmEx

/-- The covariance of an error in `WarmEx.plane` is half the identity along `e₀`. -/
theorem cost_e0 {I : Pl →L[ℝ] Pl} (HI : ∀ x, Hd (I x) = x) :
    unit I (Cv wt err) (e 0) = 1 / 2 ∧ unit I (ContinuousLinearMap.id ℝ Pl) (e 0) = 1 := by
  have a : I (e 0) = e 0 := by
    have k : Hd (e 0) = e 0 := by rw [Hd_apply, e_orth]; simp
    have := CostLaw.invJ Hd_pos HI (e 0)
    rwa [k] at this
  have n : ⟪e 0, e 0⟫ = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, e_norm]; norm_num
  constructor
  · unfold unit
    rw [a, n, Cv_form]
    simp only [wt, err, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_neg_left, e_orth, n]
    norm_num
  · rw [CostHalves.unit_one, a, n, e_norm]; norm_num

/-- **An example for `main`.** In the setting of `WarmEx.plane`, except with probability `10⁻⁴`, for every step up to the picked
one the second moments have the bounds of `thm:warm-up`, and the cost of an effective sample along `e₀` lies between
`1/2 + 0.513 λ` and `0.734 + λ`, where `λ` is the part of the refresh. -/
theorem plane (m : Pl) {γ : ℝ} (hγ : 0 < γ) :
    ∃ I : Pl →L[ℝ] Pl, (∀ x, Hd (I x) = x) ∧
      (draws 1000 (batch (Fin 2) unif) Pl).real {ω | ¬ (0 < step err Hd γ ω ∧ ∀ h, 0 < h → h ≤ step err Hd γ ω →
        Keeps m Hd (HalvesRule.run (Fin 2) wt err Hd m h γ) 0.716 1.267 1.767 ∧
        ∃ κ' : Bool → Pl → ℝ, CostRule.Tends (Fin 2) wt err Hd I m h γ κ' ∧
          ∀ mid, 1 / 2 + 0.513 * CostHalves.lam (Fin 2) h γ ≤ κ' mid (e 0) ∧
            κ' mid (e 0) ≤ 0.734 + CostHalves.lam (Fin 2) h γ)} ≤ 1e-4 := by
  have tp : 0 < tr wt err := by
    simp only [tr, err_norm, wt]
    norm_num
  obtain ⟨I, HI, hmax, hp, -, -, p0, -, -, eq, a, -⟩ := main (J := Fin 2) (m := m) (γ := γ) wt_nonneg wt_sum err_mean (by simp)
    unif_law Hd_sym Hd_pos hγ tp
  refine ⟨I, HI, ?_⟩
  have k := a 4 (by norm_num) (eq.imp (fun e => ⟨e, spread_both⟩) fun e => ⟨e, spread_ex hp⟩) 1000 (by norm_num)
  have ne : e 0 ≠ 0 := by rw [← norm_ne_zero_iff, e_norm]; exact one_ne_zero
  obtain ⟨c1, c2⟩ := cost_e0 HI
  refine le_trans (measureReal_mono fun ω hω => ?_) (k.trans ?_)
  · refine fun ⟨u, _, _, x⟩ => hω ⟨u, fun h h0 le => ?_⟩
    obtain ⟨x1, κ', x2, x3⟩ := x h h0 le
    refine ⟨x1, κ', x2, fun mid => ?_⟩
    have b := (x3 mid).1 (e 0) ne
    rw [c1, c2, mul_one, mul_one] at b
    exact ⟨b.1, b.2.trans (le_of_eq (by norm_num))⟩
  · have d : ((Module.finrank ℝ Pl : ℕ) : ℝ) = 2 := by simp
    have s : √(2:ℝ) ≤ 1.5 := by rw [sqrt_le_left (by norm_num)]; norm_num
    have x : exp (-(((1000 : ℕ) : ℝ) / (32 * 4 - 29))) ≤ 5e-5 := by
      calc _ ≤ exp (-10) := exp_le_exp.mpr (by norm_num)
        _ = (exp 1 ^ 10)⁻¹ := by rw [← exp_nat_mul, ← exp_neg]; norm_num
        _ ≤ ((2.7 : ℝ) ^ 10)⁻¹ := by
            have := exp_one_gt_d9
            gcongr; linarith
        _ ≤ _ := by norm_num
    rw [d]
    calc _ ≤ 5e-5 + 3.7e-6 * (1.5 : ℝ) := by gcongr
      _ ≤ _ := by norm_num

end example_plane

end RTS.RevTCost
