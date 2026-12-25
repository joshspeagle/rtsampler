import RTS.Directional.StepRule.MeasuredStepRule
import RTS.Directional.StepRule.StepRuleInterval

/-!
# The step rule of the algorithm in one statement (paper: `thm:step-rule`)

A batch is two halves of `card J` independent draws from a finite set of scores with errors `ξ i`, mean zero and covariance `Cv w ξ`. `run` is the
law of the algorithm `CutSharp.algo2` itself. `top` and `both` are the largest eigenvalues of the estimate from one half and of the mean of the two
estimates, for the step one. At the step `h` they are `h²` times as large. `exc` is the mean excess of the first one over the cut `3/2`.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open RTS.CutSharp RTS.AlgoTwo RTS.BatchVar RTS.DampCov RTS.DampLimit RTS.NoiseLimit
open scoped RealInnerProductSpace

namespace RTS.HalvesRule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E} {h γ : ℝ}

/-- The largest eigenvalue of the covariance estimate from one half, for the step one. -/
noncomputable def top (ξ : ι → E) (β : J → ι) : ℝ := lmax (Rb ξ 1 β)

/-- The largest eigenvalue of the mean of the two estimates, for the step one. -/
noncomputable def both (ξ : ι → E) (b : (J → ι) × (J → ι)) : ℝ := lmax (pool (fun β : J → ι => Rb ξ 1 β) b)

/-- The mean excess of the largest eigenvalue of a half estimate over the cut. -/
noncomputable def exc (J : Type*) [Fintype J] [DecidableEq J] (w : ι → ℝ) (ξ : ι → E) (h : ℝ) : ℝ :=
  ∑ β : J → ι, pr w β * max (h ^ 2 * top ξ β - 3 / 2) 0

/-- **The step rule.** The largest eigenvalue of the mean estimate averages at most `0.4`, and the mean excess is at most `0.41 tanh (γ h / 2)`. -/
def Rule (J : Type*) [Fintype J] [DecidableEq J] (w : ι → ℝ) (ξ : ι → E) (γ h : ℝ) : Prop :=
  h ^ 2 * ∑ b : (J → ι) × (J → ι), pp (pr w) b * both ξ b ≤ 0.4 ∧ exc J w ξ h ≤ 0.41 * tanh (γ * h / 2)

theorem rule_iff : Rule J w ξ γ h ↔ AlgoRuleStep.Ok (pp (pr w)) (both (J := J) ξ) (pr w) (top (J := J) ξ) γ h := by
  unfold Rule AlgoRuleStep.Ok exc
  rw [mul_sum]
  simp only [mul_left_comm (h ^ 2)]

theorem Rb_sym (h : ℝ) (β : J → ι) (x y : E) : ⟪Rb ξ h β x, y⟫ = ⟪x, Rb ξ h β y⟫ := by
  change ⟪(1 / 2 : ℝ) • Zh ξ h β x, y⟫ = ⟪x, (1 / 2 : ℝ) • Zh ξ h β y⟫
  rw [real_inner_smul_left, real_inner_smul_right, Zh_sym]

omit [FiniteDimensional ℝ E] in
/-- The estimates scale with the square of the step. -/
theorem Rb_scale (h : ℝ) (β : J → ι) (x : E) : Rb ξ h β x = h ^ 2 • Rb ξ 1 β x := by
  change (1 / 2 : ℝ) • Zh ξ h β x = h ^ 2 • (1 / 2 : ℝ) • Zh ξ 1 β x
  rw [Zh_apply, Zh_apply, smul_smul, smul_smul, smul_smul]
  congr 1; ring

theorem half_top (h : ℝ) (β : J → ι) (x : E) : ⟪Rb ξ h β x, x⟫ ≤ h ^ 2 * top ξ β * ‖x‖ ^ 2 := by
  have k := lmax_le (Rb_sym (ξ := ξ) 1 β) x
  rw [Rb_scale, real_inner_smul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left k (sq_nonneg h)

section moments

variable (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
include w0 w1 hξ hN

theorem pool_top (h : ℝ) (b : (J → ι) × (J → ι)) (x : E) :
    ⟪pool (fun β : J → ι => Rb ξ h β) b x, x⟫ ≤ h ^ 2 * both ξ b * ‖x‖ ^ 2 := by
  have k := (half_batch (h := 1) w0 w1 hξ hN).pool_top b x
  rw [pool_form] at k ⊢
  rw [Rb_scale, Rb_scale (β := b.2), real_inner_smul_left, real_inner_smul_left, mul_assoc]
  have := mul_le_mul_of_nonneg_left k (sq_nonneg h)
  refine le_trans (le_of_eq ?_) this
  ring

theorem top_nonneg (β : J → ι) : 0 ≤ top ξ β := lmax_nonneg (Rb_sym 1 β) ((half_batch (h := 1) w0 w1 hξ hN).nn β)

theorem both_nonneg (b : (J → ι) × (J → ι)) : 0 ≤ both ξ b := (half_batch (h := 1) w0 w1 hξ hN).pool_nonneg b

/-- The noise of one datum is not zero, so the first eigenvalue is positive on average. -/
theorem mean_pos (tp : 0 < tr w ξ) : 0 < ∑ b : (J → ι) × (J → ι), pp (pr w) b * both ξ b := by
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, 0 < w i * ‖ξ i‖ ^ 2 := by
    by_contra k
    push_neg at k
    exact absurd (sum_nonpos k) (not_le.mpr tp)
  have wi : 0 < w i := by
    rcases (w0 i).lt_or_eq with k | k
    · exact k
    · rw [← k, zero_mul] at hi; exact absurd hi (lt_irrefl _)
  have ni : 0 < ‖ξ i‖ ^ 2 := by
    by_contra k
    have := mul_nonpos_of_nonneg_of_nonpos wi.le (not_lt.mp k)
    linarith
  have c : 0 < ⟪Cv w ξ (ξ i), ξ i⟫ := by
    rw [Cv_form]
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun x => w x * ⟪ξ x, ξ i⟫ ^ 2) (fun x _ => mul_nonneg (w0 x) (sq_nonneg _)) (mem_univ i))
    rw [real_inner_self_eq_norm_sq]
    positivity
  have a := (half_batch (J := J) (h := 1) w0 w1 hξ hN).rule_mean le_rfl (ξ i)
  rw [half_cov w0 w1 hξ hN, real_inner_smul_left] at a
  have J0 : (0:ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
  have l : 0 < (1:ℝ) ^ 2 / (2 * Fintype.card J) * ⟪Cv w ξ (ξ i), ξ i⟫ := by positivity
  have := l.trans_le a
  exact (pos_iff_pos_of_mul_pos this).mpr ni

end moments

variable [MeasurableSpace E] [BorelSpace E]

/-- One step of the algorithm from the law `X` with a fresh batch and fresh refresh noise. The target is `N(m, H⁻¹)`, and the scores of the batch at
`y` are `-H (y - m) + ξ i`. -/
noncomputable def next (J : Type*) [Fintype J] [DecidableEq J] (w : ι → ℝ) (ξ : ι → E) (H : E →L[ℝ] E) (m : E) (h γ : ℝ)
    (X : Measure (E × E)) : Measure (E × E) :=
  ∑ β : (J → ι) × (J → ι), ENNReal.ofReal (pp (pr w) β) • (X.prod (stdGaussian E)).map fun x =>
    algo2 h γ (3 / 2) (fun y j => -H (y - m) + ξ (β.1 j)) (fun y j => -H (y - m) + ξ (β.2 j)) x.1.1 x.1.2 x.2

/-- The law of `(x, v)` after `k` steps of the algorithm. -/
noncomputable def run (J : Type*) [Fintype J] [DecidableEq J] (w : ι → ℝ) (ξ : ι → E) (H : E →L[ℝ] E) (m : E) (h γ : ℝ)
    (X : Measure (E × E)) (k : ℕ) : Measure (E × E) := (next J w ξ H m h γ)^[k] X

theorem run_eq (hN : 2 ≤ Fintype.card J) (X : Measure (E × E)) (k : ℕ) : run J w ξ H m h γ X k = law2 J w ξ (3 / 2) H m h γ X k := by
  have : next J w ξ H m h γ = nxt (pp (pr w)) (Ks (fun b : (J → ι) × (J → ι) => cutm (3 / 2) (Rb ξ h b.1)) fun b => cutm (3 / 2) (Rb ξ h b.2)) H
      (nv (av ξ)) m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) := by
    funext X
    unfold next nxt
    refine sum_congr rfl fun β _ => ?_
    congr 2
    funext x
    exact algo2_eq hN β _ _ _
  unfold run law2 chain2 law
  rw [this]

theorem fin2_dirac (m : E) : Fin2 m (Measure.dirac (m, (0 : E))) := by
  refine ⟨inferInstance, fun z => ?_⟩
  exact (memLp_const (lin m z (m, 0))).ae_eq (by rw [ae_dirac_eq]; rfl)

/-- **`thm:step-rule`.** (i) For every noise the second moments of the algorithm converge from every start, within the bounds of the third line. (ii) Under
the step rule the bounds are `0.841` and `1.146`. (iii) The steps that satisfy the rule form an interval `(0, h_max]`. -/
theorem step_rule (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧
      (∀ h, 0 < h → (∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) → ∃ S : E → ℝ,
        (∀ X, Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
          |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂run J w ξ H m h γ X k - S y| ≤ C * ρ ^ k * ⟪y, I y⟫) ∧
        (∀ y, 0.514 * ⟪y, I y⟫ ≤ S y ∧ S y ≤ max 1.485 (1 + 0.944 * (exc J w ξ h / tanh (γ * h / 2))) * ⟪y, I y⟫) ∧
        (Rule J w ξ γ h → ∀ y, 0.841 * ⟪y, I y⟫ ≤ S y ∧ S y ≤ 1.146 * ⟪y, I y⟫)) ∧
      (0 < tr w ξ → ∃ hmax, 0 < hmax ∧ ∀ h, 0 < h → (Rule J w ξ γ h ↔ h ≤ hmax)) := by
  obtain ⟨I, hI, -⟩ := inverse H posH
  have uniq : ∀ I' : E →L[ℝ] E, (∀ x, H (I' x) = x) → I' = I := fun I' h' => by
    ext x
    by_contra k
    have := posH _ (sub_ne_zero.mpr k)
    rw [map_sub, h', hI, sub_self, inner_zero_left] at this
    exact lt_irrefl _ this
  refine ⟨I, hI, fun h h0 hH => ?_, fun tp => ?_⟩
  · have th : (1 + exp (-γ * h)) / (1 - exp (-γ * h)) = (tanh (γ * h / 2))⁻¹ := by
      rw [← AlgoRule.tanh_eq, neg_mul, inv_div]
    have ex : ∀ (β : J → ι) (x : E), ⟪Rb ξ h β x, x⟫ ≤ (3 / 2 + max (h ^ 2 * top ξ β - 3 / 2) 0) * ‖x‖ ^ 2 := fun β x =>
      (half_top h β x).trans (by
        have := le_max_left (h ^ 2 * top ξ β - 3 / 2) 0
        gcongr; linarith)
    obtain ⟨I₁, h₁, Γ, b1, l1⟩ := algo2_free (m := m) (J := J) w0 w1 hξ hN sH posH h0 hγ hH
      (l := fun β => max (h ^ 2 * top ξ β - 3 / 2) 0) (fun β => le_max_right _ _) ex
    obtain rfl := uniq I₁ h₁
    refine ⟨fun y => Γ (y, 0), fun X hX => ?_, fun y => ?_, fun hr => ?_⟩
    · obtain ⟨C, ρ, C0, ρ0, ρ1, k⟩ := l1 X hX
      exact ⟨C, ρ, C0, ρ0, ρ1, fun n y => by rw [run_eq hN]; exact k n y⟩
    · refine ⟨(b1 y).1, (b1 y).2.trans (le_of_eq ?_)⟩
      rw [th, ← exc, mul_assoc, ← div_eq_mul_inv]
    · have r1 : ∑ b, pp (pr w) b * (h ^ 2 * both (J := J) ξ b) ≤ 0.4 := (rule_iff.mp hr).1
      obtain ⟨I₂, h₂, Γ', b2, l2⟩ := AlgoRule.rule (m := m) w0 w1 hξ hN sH posH h0 hγ hH (pool_top w0 w1 hξ hN h) (half_top h) r1 hr.2
      obtain rfl := uniq I₂ h₂
      have same : ∀ y, Γ' (y, 0) = Γ (y, 0) := fun y => by
        have lim : ∀ G : ℝ, (∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k : ℕ,
            |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂law2 J w ξ (3 / 2) H m h γ (Measure.dirac (m, 0)) k - G| ≤ C * ρ ^ k * ⟪y, I₂ y⟫) →
            Tendsto (fun k : ℕ => ∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂law2 J w ξ (3 / 2) H m h γ (Measure.dirac (m, 0)) k) atTop (𝓝 G) := by
          rintro G ⟨C, ρ, -, ρ0, ρ1, k⟩
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun _ => norm_nonneg _) k ?_
          have := ((tendsto_pow_atTop_nhds_zero_of_lt_one ρ0.le ρ1).const_mul C).mul_const ⟪y, I₂ y⟫
          simpa using this
        refine tendsto_nhds_unique (lim _ ?_) (lim _ ?_)
        · obtain ⟨C, ρ, C0, ρ0, ρ1, k⟩ := l2 _ (fin2_dirac m)
          exact ⟨C, ρ, C0, ρ0, ρ1, fun n => k n y⟩
        · obtain ⟨C, ρ, C0, ρ0, ρ1, k⟩ := l1 _ (fin2_dirac m)
          exact ⟨C, ρ, C0, ρ0, ρ1, fun n => k n y⟩
      exact fun y => by have := b2 y; rw [same] at this; exact this
  · obtain ⟨hmax, p, k⟩ := AlgoRuleStep.interval (r := pp (pr w)) (μ := both (J := J) ξ) (p := pr w) (lam := top (J := J) ξ)
      (fun b => mul_nonneg (pr_nonneg w0 b.1) (pr_nonneg w0 b.2)) (both_nonneg w0 w1 hξ hN) (pr_nonneg w0) (top_nonneg w0 w1 hξ hN) hγ
      (mean_pos w0 w1 hξ hN tp)
    exact ⟨hmax, p, fun h h0 => rule_iff.trans (k h h0)⟩

end RTS.HalvesRule
