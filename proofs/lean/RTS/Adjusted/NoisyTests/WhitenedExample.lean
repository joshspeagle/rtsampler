import RTS.Adjusted.NoisyTests.WhitenedTests
import RTS.Adjusted.NoisyTests.SequentialExample

/-!
# The bound for whitened targets on two points (paper: `prop:penalty-white`)

The target has mass `1/2` at each of `±(1, …, 1)`, the proposal is `x' = -x`, and the noise has the covariance `σ₁² diag c`
with any weights `cⱼ ≥ 0` that add up to `D`. Every coordinate has variance one. All hypotheses of `WhitePenalty.penalty` and
`WhitePenalty.any_rule` hold, and the bounds become inequalities between explicit numbers.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.WhiteExample

open TestChain AnyProposal TextCleanPenalty ExPenalty EssSharp SeqExample

variable {D : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin D)

/-- The smallest noise level that the noise model allows with batches of size `b`. -/
noncomputable def lev (σ2 b : ℝ) (c : Fin D → ℝ) (z : Eu × Eu) : ℝ≥0 := (√(σ2 / b * len c z)).toNNReal

theorem measurable_lev (σ2 b : ℝ) (c : Fin D → ℝ) : Measurable (lev σ2 b c) := by
  have : Measurable fun z : Eu × Eu => √(σ2 / b * len c z) := by fun_prop
  exact this.real_toNNReal

theorem lev_coe (σ2 b : ℝ) (c : Fin D → ℝ) (z : Eu × Eu) : (lev σ2 b c z : ℝ) = √(σ2 / b * len c z) :=
  Real.coe_toNNReal _ (sqrt_nonneg _)

theorem lev_swap (σ2 b : ℝ) (c : Fin D → ℝ) (z : Eu × Eu) : lev σ2 b c z.swap = lev σ2 b c z := by rw [lev, lev, len_swap]

variable {σ2 b : ℝ} {c : Fin D → ℝ}

theorem lev_sq (σ0 : 0 < σ2) (b0 : 0 < b) (c0 : ∀ j, 0 ≤ c j) (z : Eu × Eu) : σ2 * len c z ≤ (lev σ2 b c z : ℝ) ^ 2 * b := by
  rw [lev_coe, sq_sqrt (mul_nonneg (by positivity) (len_nonneg c0 z))]
  exact le_of_eq (by field_simp)

/-- The proposed move `x' = -x` has the squared length `4D` for all weights. -/
theorem len_pair (cD : ∑ j, c j = D) {x : Eu} (hx : ∀ j, x j ^ 2 = 1) : len c (x, -x) = 4 * D := by
  rw [len, ← cD, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change c j * (-x j - x j) ^ 2 = _
  linear_combination (4 * c j) * hx j

theorem pen_at (σ0 : 0 < σ2) (b0 : 0 < b) (cD : ∑ j, c j = D) {x : Eu} (hx : ∀ j, x j ^ 2 = 1) :
    pen Set.univ (lev σ2 b c) (fun _ => 0) (x, -x) = ENNReal.ofReal (acp D σ2 b) := by
  rw [pen, Set.indicator_univ, accN_zero, acp, lev_coe, len_pair cD hx,
    show σ2 / b * (4 * D) = 2 ^ 2 * (D * σ2 / b) by ring, sqrt_mul (by positivity), sqrt_sq two_pos.le]
  congr 3; ring

/-- **All hypotheses hold together.** The three inequalities are the bound for the squared jump, the bound for the cost of an
effective sample with the penalty test, and the bound for the same test as a rule of `prop:any-rule`. -/
theorem applies (hD : 0 < D) (σ0 : 0 < σ2) (b0 : 0 < b) (c0 : ∀ j, 0 ≤ c j) (cD : ∑ j, c j = D) :
    4 * acp D σ2 b ≤ 4 * b / (D * σ2 + b) ∧ D * σ2 ≤ (1 - acp D σ2 b) / acp D σ2 b * b ∧
      1 / 4 * (D * σ2) ≤ (1 - acp D σ2 b) / acp D σ2 b * b := by
  have a0 := acp_pos (D := D) (σ2 := σ2) (b := b)
  have a1 := acp_lt hD σ0 b0
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have mb : ∫ _, b ∂(two ⊗ₘ (refl : Kernel Eu Eu)) = b := by simp
  have ml := measurable_lev σ2 b c
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    rw [Finset.sum_eq_zero fun j _ => h j] at cD
    exact D0.ne cD
  have hA : Measurable (pen Set.univ (lev σ2 b c) fun _ => (0 : ℝ)) := measurable_pen MeasurableSet.univ ml measurable_const
  obtain ⟨hr, H⟩ := WhitePenalty.penalty (μ := two) (q := (refl : Kernel Eu Eu)) MeasurableSet.univ (fun _ => Iff.rfl) flip ml
    (lev_swap σ2 b c) (B := fun _ => b) measurable_const (fun _ => b0.le) (integrable_const _) σ0 c0 cD (fun j _ => var_coord j)
    (lev_sq σ0 b0 c0)
  have := isMarkov_mh (q := (refl : Kernel Eu Eu)) (hA := hA) (pen_le_one _)
  have p2 := pen_at (x := -e1) σ0 b0 cD fun j => by change (-(e1 : Eu) j) ^ 2 = 1; rw [e1_apply]; norm_num
  rw [neg_neg] at p2
  have J := flip_jump hA (pen_le_one _) a0 a1 (pen_at σ0 b0 cD fun j => by rw [e1_apply]; norm_num) p2 hr
  have C := exists_chain (mh refl _ hA) two
  rw [mb] at H
  obtain ⟨h1, h2⟩ := H i hi fun j _ => ((J _).1.trans (J j).1.symm).le
  rw [(J _).1] at h1
  refine ⟨(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1, h2 C ((J _).2 C), ?_⟩
  -- the same chain as an instance of `any_rule`
  have mv : Measurable fun z : Eu × Eu => lev σ2 b c z ^ 2 := ml.pow_const 2
  have eq : rul (Set.univ : Set (Eu × Eu)) rule (fun z => lev σ2 b c z ^ 2) (fun _ => 0) =
      pen Set.univ (lev σ2 b c) fun _ => 0 := by
    funext z
    rw [rul, pen, Set.indicator_univ, Set.indicator_univ, acc_rule, NNReal.sqrt_sq, ENNReal.ofReal_toReal]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (accN_le_one _ _)
  have eP : mh (refl : Kernel Eu Eu) _ (measurable_rul MeasurableSet.univ measurable_rule mv (measurable_const (a := (0 : ℝ)))) =
      mh refl _ hA := by congr 1
  obtain ⟨-, G⟩ := WhitePenalty.any_rule (μ := two) (q := (refl : Kernel Eu Eu)) MeasurableSet.univ (fun _ => Iff.rfl) flip mv
    (fun z => by rw [lev_swap]) (B := fun _ => b) measurable_const (fun _ => b0.le) (integrable_const _) σ0 c0 cD
    (fun j _ => var_coord j) (fun z => by rw [NNReal.coe_pow]; exact lev_sq σ0 b0 c0 z) measurable_rule
    (fun _ _ => le_min zero_le_one (exp_pos _).le) (fun _ _ => min_le_left _ _) (fun s _ w => rule_balance s w)
  rw [mb, eP] at G
  exact (G i hi fun j _ => ((J _).1.trans (J j).1.symm).le).2 C ((J _).2 C)

end RTS.WhiteExample
