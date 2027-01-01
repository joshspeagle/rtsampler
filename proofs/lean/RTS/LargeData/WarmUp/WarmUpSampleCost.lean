import RTS.LargeData.WarmUp.WarmUpTheorem
import RTS.LargeData.WarmUp.WarmUpExample
import RTS.Cost.CostLaw.CostUnderStepRule

/-!
# The cost of an effective sample for two halves (paper: `thm:warm-up`(iii))

`law` is the cost law of `thm:cost-law` for any pair of independent halves, with a bound `z` on the mean covariance of the kick
noise, a bound `g` on `h² H` and a bound `r tanh (γ h / 2)` on the mean excess over the cut. The factors are `uu z g ^ 2` for the
refresh in the lower bound and `fac z g r` for the noise of the score in the upper bound. `reading` shows that an average over unit
vectors, such as the thermometer, keeps the bounds for the velocities.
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

/-- The limit of the cost for any pair of halves, where a step uses `B` datum-gradients: from every start with finite second moments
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

/-! ### The thermometer -/

variable {W : Type*} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P] {N : ℕ} [MeasurableSpace (Ω × Ω)]
  [MeasurableSingletonClass (Ω × Ω)] {b : Fin N → W → Ω × Ω} {z : W → E}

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

end RTS.RevTCost
