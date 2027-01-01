import RTS.LargeData.WarmUp.WarmUpStep
import RTS.LargeData.WarmUp.WarmUpRuleBounds
import RTS.LargeData.WarmUp.WarmUpCurvature
import RTS.Directional.StepRule.StepRuleStatement
import RTS.Directional.StepRule.BatchesWithoutReplacement

/-!
# The random numbers of the warm-up and the step that it picks (paper: `thm:warm-up`)

The warm-up of `alg:directional` draws `N` batches and a Gaussian start of `K` steps of power iteration, and picks the largest
step `ĥ` with `ĥ ≤ 0.4 / √ρ`, `ĥ² ⟨λ̄⟩ ≤ 0.4` and `⟨max (ĥ² λ - 3/2) 0⟩ ≤ 0.41 tanh (γ ĥ / 2)`. Here `ρ` is the estimate of
the curvature from the power iteration (`WarmPower.est`), and `⟨⟩` is the average over the batches that were drawn. `draws`
is the law of these random numbers, and `step` is `ĥ` for the algorithm with ten steps of power iteration. `good` says that a
step with the relaxed rule and `h² H ≤ g` keeps the second moments of the position between `lo` and `up` times `H⁻¹`, and the
second moments of the velocity in a similar range.
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.AlgoTwo RTS.BatchVar RTS.NoiseLimit RTS.NfxForm RTS.WarmRule RTS.WarmBounds RTS.WarmPower
open scoped RealInnerProductSpace

namespace RTS.WarmUp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section general

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {A : Ω → E →L[ℝ] E} {v : Ω → E} {H : E →L[ℝ] E} {m : E} {γ t g : ℝ}

theorem half_one (T : ∀ h, Half μ (fun a => h ^ 2 • A a) v h) : Half μ A v 1 := by
  have := T 1
  simp only [one_pow, one_smul] at this
  exact this

/-- A step that satisfies the relaxed rule and `h² H ≤ g` keeps the second moments in the bounds. -/
theorem good (T : ∀ h, Half μ (fun a => h ^ 2 • A a) v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫)
    (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) (t1 : t < 1) (g0 : 0 < g) (q3 : 19 / 16 * (0.4 / (1 - t)) + g ≤ 3) {h : ℝ}
    (h0 : 0 < h) (rel : Relax μ (fun c => lmax (pool A c)) (fun a => lmax (A a)) t γ h)
    (cur : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) :
    Keeps m H (chain2 μ (fun a => h ^ 2 • A a) v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)))
      (lo (0.4 / (1 - t)) g) (up (0.4 / (1 - t)) g (0.41 / (1 - t)))
      (up (0.4 / (1 - t)) g (0.41 / (1 - t)) / uu (0.4 / (1 - t)) g) := by
  have d : 0 < 1 - t := by linarith
  have T1 := half_one T
  refine keeps (T h) sH posH h0 hγ (by positivity) g0 q3 cur (fun e => ?_) (l := fun a => ex h (lmax (A a)))
    (fun a => ex_nonneg _ _) (fun a x => ?_) ?_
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

variable {W : Type*} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P] {N : ℕ} [MeasurableSpace (Ω × Ω)]
  [MeasurableSingletonClass (Ω × Ω)] {b : Fin N → W → Ω × Ω} {z : W → E}

/-! ### The random numbers of the warm-up -/

/-- The law of the random numbers of the warm-up, `N` independent batches with the law `Q` and a standard Gaussian start of
the power iteration. -/
noncomputable def draws {B : Type*} [MeasurableSpace B] (N : ℕ) (Q : Measure B) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] : Measure ((Fin N → B) × E) :=
  (Measure.pi fun _ : Fin N => Q).prod (stdGaussian E)

section space

variable {B : Type*} [MeasurableSpace B] {Q : Measure B} [IsProbabilityMeasure Q] {p : B → ℝ}

instance : IsProbabilityMeasure (draws N Q E) := by unfold draws; infer_instance

/-- The first component of `draws` consists of independent batches. -/
theorem draws_batches [MeasurableSingletonClass B] (hQ : ∀ c, Q.real {c} = p c) :
    Draws p (fun (r : Fin N) (ω : (Fin N → B) × E) => ω.1 r) (draws N Q E) := by
  have e : ∀ r, (draws N Q E).map (fun ω => ω.1 r) = Q := fun r => by
    have a : (draws N Q E).map Prod.fst = Measure.pi fun _ : Fin N => Q := by unfold draws; rw [Measure.map_fst_prod]; simp
    have b : (fun ω : (Fin N → B) × E => ω.1 r) = (fun x => x r) ∘ Prod.fst := rfl
    rw [b, ← Measure.map_map (measurable_pi_apply r) measurable_fst, a]
    exact (measurePreserving_eval (fun _ : Fin N => Q) r).map_eq
  have me : ∀ r : Fin N, Measurable fun ω : (Fin N → B) × E => ω.1 r := fun r => (measurable_pi_apply r).comp measurable_fst
  refine ⟨?_, me, fun r c => ?_⟩
  · refine (iIndepFun_iff_map_fun_eq_pi_map fun r => (me r).aemeasurable).mpr ?_
    simp only [e]
    unfold draws
    change Measure.map Prod.fst _ = _
    rw [Measure.map_fst_prod]; simp
  · have k := map_measureReal_apply (μ := draws N Q E) (me r) (measurableSet_singleton c)
    rw [e r, hQ c] at k
    exact k.symm

theorem draws_start : HasLaw (fun ω : (Fin N → B) × E => ω.2) (stdGaussian E) (draws N Q E) := by
  refine ⟨measurable_snd.aemeasurable, ?_⟩
  unfold draws
  change Measure.map Prod.snd _ = _
  rw [Measure.map_snd_prod]; simp

end space

/-! ### The numbers -/

/-- The number of batches for `t = 1/4`. -/
theorem num_batches {κ : ℝ} (κ1 : 1 < κ) (N : ℕ) :
    exp (-(N * (1 / 4) ^ 2 / (2 * (κ - 1 + 1 / 4 / 3)))) ≤ exp (-(N / (32 * κ - 29))) := by
  refine exp_le_exp.mpr (neg_le_neg ?_)
  have e : (N : ℝ) * (1 / 4) ^ 2 / (2 * (κ - 1 + 1 / 4 / 3)) = N / (32 * κ - 88 / 3) := by
    have a : 2 * (κ - 1 + 1 / 4 / 3) = (32 * κ - 88 / 3) / 16 := by ring
    rw [a]; field_simp; norm_num
  rw [e]
  have : 0 < 32 * κ - 88 / 3 := by linarith
  gcongr
  linarith

/-- Ten steps of power iteration give `h² H ≤ 1/2` except with this probability. -/
theorem num_start (n : ℕ) : √((0.16 / (1 / 2)) ^ (2 * 10 + 2) * (n : ℝ)) ≤ 3.7e-6 * √n := by
  rw [sqrt_mul (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
  rw [sqrt_le_left (by norm_num)]
  norm_num

end general

section algorithm

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E} {γ : ℝ}

/-- **The step that the warm-up of the algorithm picks**, as a function of its batches `ω.1` and of the start `ω.2` of ten
steps of power iteration. -/
noncomputable def step {N : ℕ} (ξ : ι → E) (H : E →L[ℝ] E) (γ : ℝ) (ω : (Fin N → (J → ι) × (J → ι)) × E) : ℝ :=
  pick (HalvesRule.both ξ) (HalvesRule.top ξ) γ (est H 10 ω.2) ω.1

theorem scale (h : ℝ) : (fun β : J → ι => Rb ξ h β) = fun β : J → ι => h ^ 2 • Rb ξ 1 β := by
  funext β; ext x; exact HalvesRule.Rb_scale h β x

theorem halves (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J) (h : ℝ) :
    Half (pr w) (fun β : J → ι => h ^ 2 • Rb ξ 1 β) (av ξ) h := by
  rw [← scale]; exact half_batch w0 w1 hξ hN

theorem run_chain (hN : 2 ≤ Fintype.card J) (h : ℝ) : HalvesRule.run J w ξ H m h γ =
    chain2 (pr w) (fun β : J → ι => h ^ 2 • Rb ξ 1 β) (av ξ) (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) := by
  funext X k
  rw [HalvesRule.run_eq hN]
  unfold law2
  rw [scale]

end algorithm

end RTS.WarmUp
