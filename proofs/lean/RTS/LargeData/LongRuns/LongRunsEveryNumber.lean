import RTS.LargeData.LongRuns.GuardedChainEveryNumber
import RTS.LargeData.DataSets.DataToComparison
import RTS.LargeData.Window.WindowDefs

/-!
# The algorithm with a safeguard, for every number of steps (paper: `prop:long-runs`)

The safeguard returns the chain to the point `q₀`, with velocity zero, when the next midpoint is farther than `r'` from `q₀`. Then there is no upper limit for the number of steps.

* `low_data`, `near_step`: the assumptions on the data set give those on the matrix, and near the mode the algorithm is the chain of the comparison;
* `safe`: one step of the algorithm with the safeguard;
* `Close`, `Ever`: the conclusion of the theorem `BigLongEver.always`;
* `ever_of`: the facts about the stationary law of the reference chain come from the window theorem;
* `ever_cov`: other bounds for its covariance.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigLongAll

open BigDefs GrowRuns BigWin BigLongRun BigLongGuard
open RateTransport (Cpl)
open ChainStep (mid)
open NoiseLimit (Fin2)
open GsrMain (Pg)
open BigDataCmp BigLongPos
open RefreshExpansion (ca cs)
open RateAlgo (nb Kb)

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type w} [Fintype J] {ι : Type u} [Fintype ι]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The matrix `N H` and the step satisfy the lower bounds that the drift inequality uses. -/
theorem low_data {g : ι → E → E} {m : E} {H : E →L[ℝ] E} {κ l ς r β₀ N h e : ℝ} (D : Data g m H κ l ς r) (β0 : 0 < β₀) (n0 : 0 < N) (h0 : β₀ ≤ N * h) (e2 : e ^ 2 = N⁻¹) :
    Low (N • H) h e β₀ (β₀ * l) := by
  have l0 := D.l0
  refine ⟨β0, by positivity, ?_, fun x y => ?_, fun x => ?_⟩
  · rw [e2, ← div_eq_mul_inv, div_le_iff₀ n0]; linarith
  · change ⟪N • H x, y⟫ = ⟪x, N • H y⟫
    rw [real_inner_smul_left, real_inner_smul_right, D.symm]
  · change _ ≤ h * ⟪N • H x, x⟫
    rw [real_inner_smul_left]
    have k := D.low x
    have k' : 0 ≤ l * ‖x‖ ^ 2 := by positivity
    calc β₀ * l * ‖x‖ ^ 2 = β₀ * (l * ‖x‖ ^ 2) := by ring
      _ ≤ (N * h) * ⟪H x, x⟫ := mul_le_mul h0 k k' (β0.le.trans h0)
      _ = _ := by ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- If the midpoint is within `ρ` of the mode, one step of the algorithm is one step of the chain with the gradients at the projection on the ball of radius `ρ`. -/
theorem near_step [DecidableEq J] (hN : 2 ≤ Fintype.card J) {g : ι → E → E} {m : E} {ρ h γ : ℝ} (ρ0 : 0 < ρ) {z : E × E} (hz : ‖mid h z - m‖ ≤ ρ) (w : ((J → ι) × (J → ι)) × E) :
    alg g h γ z w = F1 (score (near g m ρ)) (nb (err (near g m ρ))) (Kb (err (near g m ρ)) h) h (ca γ h) (cs γ h) z w := by
  rw [← alg_F1 hN]
  exact move_congr (fun i => by simp only [near_eq ρ0 i hz]) w

/-- **One step of the algorithm with the safeguard** of radius `r'` around `q₀`. The midpoint of a step from the state `(x, v)` is `x + (h / 2) v`. If the midpoint of this step or that of
the next step is farther than `r'` from `q₀`, the state after the step is the point `q₀` with velocity zero. -/
noncomputable def safe (g : ι → E → E) (h γ : ℝ) (q₀ : E) (r' : ℝ) : E × E → ((J → ι) × (J → ι)) × E → E × E := gd (ball h q₀ r') (q₀, 0) (alg g h γ)

/-- The laws `a` and `b` have a coupling in which the distance of the positions is less than `ε N ^ (-1/2)`, except with probability `ε`. -/
def Close (N ε : ℝ) (a b : Measure (E × E)) : Prop := ∃ Q ∈ Cpl a b, Q.real {o | ε ≤ √N * ‖o.1.1 - o.2.1‖} ≤ ε

variable [MeasurableSpace (J → ι)]

/-- **Closeness to the stationary law at all times**, for the algorithm with the safeguard. The reference chain has exactly one stationary law `μs`. Its mean is `m`, and its covariance
lies between `a'` and `a` times `(N H)⁻¹`. If the start has fourth moments of at most `C₀`, the law of the state after `k` steps is close to `μs` for every `k ≥ T₀ N`. For every other
start this holds from some number of steps on. The algorithm with the safeguard has exactly one stationary law `μ₁`, and it is close to `μs`. -/
def Ever (g : ι → E → E) (m : E) (H : E →L[ℝ] E) (q₀ : E) (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν] (h γ r' C₀ a' a ε T₀ : ℝ) : Prop :=
  ∃ μs μ₁ : Measure (E × E), Fin2 m μs ∧ Pg ν (fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) m h γ ∘ₘ μs = μs ∧
    (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Pg ν (fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) m h γ ∘ₘ μ' = μ' → μ' = μs) ∧
    (∀ y, ∫ o, ⟪y, o.1⟫ ∂μs = ⟪y, m⟫) ∧
    (∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∀ y, a' * ⟪y, I y⟫ ≤ Fintype.card ι * ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ∧
      Fintype.card ι * ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ≤ a * ⟪y, I y⟫) ∧
    (∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ],
      (∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ → ∀ k : ℕ, T₀ * Fintype.card ι ≤ k →
        Close (Fintype.card ι) ε ((paths μ ν).map fun o => run (safe g h γ q₀ r') o.1 o.2 k) μs) ∧
      (∃ k₀ : ℕ, ∀ k, k₀ ≤ k → Close (Fintype.card ι) ε ((paths μ ν).map fun o => run (safe g h γ q₀ r') o.1 o.2 k) μs)) ∧
    IsProbabilityMeasure μ₁ ∧ (paths μ₁ ν).map (fun o => run (safe g h γ q₀ r') o.1 o.2 1) = μ₁ ∧
    (∀ μ : Measure (E × E), IsProbabilityMeasure μ → (paths μ ν).map (fun o => run (safe g h γ q₀ r') o.1 o.2 1) = μ → μ = μ₁) ∧
    Close (Fintype.card ι) ε μ₁ μs

/-- The facts about the stationary law of the reference chain come from the window theorem. -/
theorem ever_of {g : ι → E → E} {m q₀ : E} {H : E →L[ℝ] E} {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
    {h γ r' C₀ a' a ε₁ T₁ T₂ ε T₀ : ℝ} {μ₀ μs μ₁ : Measure (E × E)} (W : Win g m H q₀ ν h γ μ₀ a' a ε₁ T₁ T₂) (p : IsProbabilityMeasure μs)
    (inv : Pg ν (fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) m h γ ∘ₘ μs = μs) (cl : ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ],
      (∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ → ∀ k : ℕ, T₀ * Fintype.card ι ≤ k →
        Close (Fintype.card ι) ε ((paths μ ν).map fun o => run (safe g h γ q₀ r') o.1 o.2 k) μs) ∧
      (∃ k₀ : ℕ, ∀ k, k₀ ≤ k → Close (Fintype.card ι) ε ((paths μ ν).map fun o => run (safe g h γ q₀ r') o.1 o.2 k) μs))
    (st : IsProbabilityMeasure μ₁ ∧ (paths μ₁ ν).map (fun o => run (safe g h γ q₀ r') o.1 o.2 1) = μ₁ ∧
      (∀ μ : Measure (E × E), IsProbabilityMeasure μ → (paths μ ν).map (fun o => run (safe g h γ q₀ r') o.1 o.2 1) = μ → μ = μ₁) ∧ Close (Fintype.card ι) ε μ₁ μs) :
    Ever g m H q₀ ν h γ r' C₀ a' a ε T₀ := by
  obtain ⟨μ', f2, inv', uni, mean, cov, -⟩ := W
  have e := uni μs p inv
  rw [e] at cl st
  exact ⟨μ', μ₁, f2, inv', uni, mean, cov, cl, st⟩

/-- Other bounds of the covariance of the stationary law may replace those in `Ever`. -/
theorem ever_cov {g : ι → E → E} {m q₀ : E} {H : E →L[ℝ] E} {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] {h γ r' C₀ a' a b' b ε T₀ : ℝ}
    (W : Ever g m H q₀ ν h γ r' C₀ a' a ε T₀) (cov : ∀ μs : Measure (E × E), Fin2 m μs → Pg ν (fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) m h γ ∘ₘ μs = μs →
      ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∀ y, b' * ⟪y, I y⟫ ≤ Fintype.card ι * ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ∧
        Fintype.card ι * ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ≤ b * ⟪y, I y⟫) : Ever g m H q₀ ν h γ r' C₀ b' b ε T₀ := by
  obtain ⟨μs, μ₁, f2, inv, uni, mean, -, rest⟩ := W
  exact ⟨μs, μ₁, f2, inv, uni, mean, cov μs f2 inv, rest⟩

end RTS.BigLongAll
