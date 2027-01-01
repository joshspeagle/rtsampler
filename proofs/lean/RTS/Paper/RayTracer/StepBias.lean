import RTS.Paper.RayTracer.Algorithm
import RTS.Concentration.UnequalScales.BiasOfTheSteps

/-!
# The bias of the steps for unequal curvatures (`prop:f-unequal-steps`, a statement of the Online Supplement)

The paper uses this statement in Section 8, for the third limit on the step size in (30). The Online Supplement:

> **Proposition (Bias of the steps for unequal curvatures).** Let the target be Gaussian with mean zero and independent coordinates, which belong to finitely many
> groups. The coordinates of group `j` have variance `1/ω_j²`, and their fraction tends to `p_j > 0` as `D → ∞`, where `∑_j p_j = 1`. The ray tracer starts in
> equilibrium. It makes the steps (4) with scores `s(y) + σ ζ`, `ζ ~ N(0, I)`, and every step ends with the partial refresh (6). The frictions
> `γ_n = σ² h/2 ≥ 0` and `γ_r ≥ 0` are fixed, and `γ = γ_n + γ_r` is positive. Let `w = γ_n/γ`, let `G = ∑_j p_j ω_j²`, and let `ω²` be the largest of the
> `ω_j²`. There are positive numbers `h₀`, `C` and `c`, which depend only on the `ω_j`, the `p_j` and the two frictions, such that the following holds for all
> `h ≤ h₀`.
>
> (i) For every `n ≥ 0` the variance of a coordinate of group `j` after `n` steps has a limit `A_j(n, h)` as `D → ∞`.
>
> (ii) There are numbers `A_j(h)` with `|A_j(n, h) - A_j(h)| ≤ C h e^{-c n h}` for all `n ≥ 0`.
>
> (iii) These numbers satisfy
> `ω_j² A_j(h) = 1 + σ²h²/12 - σ⁴h⁴/720 + h² (G/12 - ω_j²/4 + (w/4)(ω_j² - G)) + r_j`, `|r_j| ≤ C h³`.
>
> (iv) Apart from the terms with `σ`, the variance changes by at most the fraction `¼ ω² h²` to leading order, that is
> `|ω_j² A_j(h) - 1 - σ²h²/12 + σ⁴h⁴/720| ≤ ω² h²/4 + C h³`.

**Where to look.** `groupedNormal ω grp` is the function `L` of the target, and `unequal_steps` is the proposition. The other definitions are those of
`Algorithm.lean`.

**Notation.** The coordinate `i` belongs to the group `grp i`. `A'` is `A_j(h)`, and `M` is any upper bound of the `ω_j²`, for example `ω²`.

**Differences from the text.** The sequence of dimensions may be any sequence that tends to infinity. The proof is the theorem `UnequalScales.bias_of_steps` of
the archive, which repeats the definitions, and they agree with those of the paper by definition, except for `path`, which is a recursion (`path_unequal`).

**The conditions can hold.** `UnequalScales.two_groups` is an example in which all hypotheses hold.
-/

open Filter Topology MeasureTheory ProbabilityTheory Real

namespace RTS.Paper.RayTracer

/-- **The function `L` of the target**, `L(x) = ∑_i ω_i² x_i²/2`, where `ω_i = ω (grp i)` belongs to the group of the coordinate `i`. -/
noncomputable def groupedNormal {ι : Type*} {D : ℕ} (ω : ι → ℝ) (grp : Fin D → ι) (x : EuclideanSpace ℝ (Fin D)) : ℝ := ∑ i, ω (grp i) ^ 2 * x i ^ 2 / 2

theorem path_unequal {S Ω : Type*} (F : S → Ω → S) (z : S) (ω : ℕ → Ω) (k : ℕ) : UnequalScales.path F z ω k = path F z ω k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [UnequalScales.path, path, ih]

/-- **The bias of the steps for unequal curvatures** (`prop:f-unequal-steps` of the Online Supplement). -/
theorem unequal_steps {ι : Type*} [Fintype ι] [DecidableEq ι] {ω p : ι → ℝ} (hω : ∀ j, 0 < ω j) (hp : ∀ j, 0 < p j) (sp : ∑ j, p j = 1) {γn γr : ℝ}
    (hn : 0 ≤ γn) (hr : 0 ≤ γr) (hγ : 0 < γn + γr) {G w M : ℝ} (hG : G = ∑ j, p j * ω j ^ 2) (hw : w = γn / (γn + γr)) (hM : ∀ j, ω j ^ 2 ≤ M) :
    ∃ h₀ C c : ℝ, 0 < h₀ ∧ 0 < C ∧ 0 < c ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ σ, 0 ≤ σ → σ ^ 2 = 2 * γn / h → ∃ (A : ℕ → ι → ℝ) (A' : ι → ℝ),
      (∀ (D : ℕ → ℕ) (grp : ∀ k, Fin (D k) → ι), Tendsto D atTop atTop →
        (∀ j, Tendsto (fun k => ((Finset.univ.filter fun i => grp k i = j).card : ℝ) / D k) atTop (𝓝 (p j))) →
        ∀ (n : ℕ) (j : ι) (i : ∀ k, Fin (D k)), (∀ k, grp k (i k) = j) →
          Tendsto (fun k => Var[fun q => (path (pass h γr (noisy (score (groupedNormal ω (grp k))) σ)) q.1 q.2 n).1 (i k);
            runLaw (equilibrium (groupedNormal ω (grp k))) (normalDraws (EuclideanSpace ℝ (Fin (D k))))]) atTop (𝓝 (A n j))) ∧
      (∀ (n : ℕ) (j : ι), |A n j - A' j| ≤ C * h * exp (-(c * n * h))) ∧
      (∀ j, |ω j ^ 2 * A' j - (1 + σ ^ 2 * h ^ 2 / 12 - σ ^ 4 * h ^ 4 / 720 + h ^ 2 * (G / 12 - ω j ^ 2 / 4 + w / 4 * (ω j ^ 2 - G)))| ≤ C * h ^ 3) ∧
      ∀ j, |ω j ^ 2 * A' j - (1 + σ ^ 2 * h ^ 2 / 12 - σ ^ 4 * h ^ 4 / 720)| ≤ M * h ^ 2 / 4 + C * h ^ 3 := by
  obtain ⟨h₀, C, c, a1, a2, a3, main⟩ := UnequalScales.bias_of_steps hω hp sp hn hr hγ hG hw hM
  refine ⟨h₀, C, c, a1, a2, a3, fun h h0 hh σ σ0 hσ => ?_⟩
  obtain ⟨A, A', lim, rest⟩ := main h h0 hh σ σ0 hσ
  refine ⟨A, A', fun D grp hD hf n j i hi => ?_, rest⟩
  have t := lim D grp hD hf n j i hi
  simp only [path_unequal] at t
  exact t

end RTS.Paper.RayTracer
