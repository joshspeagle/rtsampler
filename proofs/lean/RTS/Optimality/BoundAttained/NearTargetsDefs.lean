import RTS.Optimality.PositionCovariance.PositionCovStatements
import RTS.Optimality.LowerBound.TiltedMeans

/-!
# The algorithm at all targets near a given one: definitions (paper: `thm:optimal`)

The score of the target `π_t ∝ exp (-U - t ψ)` is `s - t p` with `s = -∇U` and `p = ∇ψ`. The statements are uniform in `|t| ≤ 1`.
* `next`: one step from `z = (x, v)` with the step `h = e ^ 2`, when the kick changes the velocity by `r₁`, and by `r₂` after the refresh.
* `kern`: its kernel, for kicks that depend on a random `w` with the law `P`.
* `KickM`: what the proof uses about the kicks: pathwise bounds for their size and their first three moments.
* `En`: what the proof uses about the energy `V`: it is comparable to `1 + |z|²`, and it decreases along the drift for every friction matrix `G y`.
* `Hp`: the change of the generator with `t`.
* `KitP`: the conditions of `StrnMean.Kit`, uniform in `|t| ≤ 1`, with the generator `G + t Hp`.

The modules `LamKit*`, `LamLocal`, `LamUp` treat averages under `KitP`. The modules `LamTame`, `LamStep*`, `LamEn*`, `LamDrift*`, `LamGo` derive `KitP` from
`KickM`. The modules `LamNorm*` prove `KickM` for the algorithm with normal errors, and `LamMeth*`, `LamMain` treat the algorithm as a method that asks an oracle.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.LamDefs

open StepExpansion GrowWeight ExplGrad CutSharp
open ChainStep (mid)
open AlgoTwo (avg)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **One step** of size `h = e ^ 2` from `z = (x, v)`: a drift to the midpoint, the kick `r₁`, and the second drift. The velocity at the end is `v + r₂`, where
`r₂` contains the kick and the refresh. -/
noncomputable def next (e : ℝ) (z : E × E) (r₁ r₂ : E) : E × E := (mid (e ^ 2) z + (e ^ 2 / 2) • (z.2 + r₁), z.2 + r₂)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The kernel of one step** with the random kicks `r₁ z w`, `r₂ z w`, where `w` has the law `P`. -/
noncomputable def kern {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] (e : ℝ) (r₁ r₂ : E × E → Ω → E) : Kernel (E × E) (E × E) :=
  (Kernel.id ×ₖ Kernel.const (E × E) P).map fun p => next e p.1 (r₁ p.1 p.2) (r₂ p.1 p.2)

theorem next_meas {Ω : Type*} [MeasurableSpace Ω] {e : ℝ} {r₁ r₂ : E × E → Ω → E} (m₁ : Measurable fun p : (E × E) × Ω => r₁ p.1 p.2)
    (m₂ : Measurable fun p : (E × E) × Ω => r₂ p.1 p.2) : Measurable fun p : (E × E) × Ω => next e p.1 (r₁ p.1 p.2) (r₂ p.1 p.2) := by
  unfold next mid; fun_prop

/-- The kernel from a state `z` is the law of the next state. -/
theorem kern_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] {e : ℝ} {r₁ r₂ : E × E → Ω → E}
    (m₁ : Measurable fun p : (E × E) × Ω => r₁ p.1 p.2) (m₂ : Measurable fun p : (E × E) × Ω => r₂ p.1 p.2) (z : E × E) :
    kern P e r₁ r₂ z = P.map fun w => next e z (r₁ z w) (r₂ z w) := by
  have m := next_meas (e := e) m₁ m₂
  ext A hA
  rw [kern, Kernel.map_apply' _ m _ hA, Kernel.id_prod_apply' _ _ (m hA), Kernel.const_apply]
  exact (Measure.map_apply (m.comp measurable_prodMk_left) hA).symm

theorem kern_markov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {e : ℝ} {r₁ r₂ : E × E → Ω → E}
    (m₁ : Measurable fun p : (E × E) × Ω => r₁ p.1 p.2) (m₂ : Measurable fun p : (E × E) × Ω => r₂ p.1 p.2) :
    IsMarkovKernel (kern P e r₁ r₂) := by
  unfold kern
  exact Kernel.IsMarkovKernel.map _ (next_meas m₁ m₂)

/-- **The kicks of one step.** The score is `s - t p`, the friction matrix of the limit is `G`, and `y = mid (e ^ 2) z` is the midpoint of the step. `q w` measures
the size of the random numbers. All bounds are uniform in `|t| ≤ 1`, `0 < e ≤ e₀` and `z`. The third moments vanish up to `O(e⁴)`. The bounds `size` are
used for the moments, and the bounds `cap` for the exponential moments: the damping never exceeds a multiple of the velocity. -/
structure KickM {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (q : Ω → ℝ) (r₁ r₂ : ℝ → ℝ → E × E → Ω → E) (s p : E → E) (G : E → E →L[ℝ] E)
    (e₀ R l : ℝ) : Prop where
  prob : IsProbabilityMeasure P
  e0 : 0 < e₀
  e1 : e₀ ≤ 1
  R0 : 0 ≤ R
  l0 : 0 < l
  m₁ : ∀ t e, Measurable fun p : (E × E) × Ω => r₁ t e p.1 p.2
  m₂ : ∀ t e, Measurable fun p : (E × E) × Ω => r₂ t e p.1 p.2
  mq : Measurable q
  qn : ∀ w, 0 ≤ q w
  expq : ∫⁻ w, ENNReal.ofReal (exp (l * q w ^ 2)) ∂P < ⊤
  size₁ : ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₀ → ∀ z w, ‖r₁ t e z w‖ ≤ R * (e * q w + e ^ 2 * (1 + q w ^ 2) * √(1 + ‖z‖ ^ 2))
  size₂ : ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₀ → ∀ z w, ‖r₂ t e z w‖ ≤ R * (e * q w + e ^ 2 * (1 + q w ^ 2) * √(1 + ‖z‖ ^ 2))
  cap₁ : ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₀ → ∀ z w, ‖r₁ t e z w‖ ≤ R * (e * q w + √(1 + ‖z‖ ^ 2))
  cap₂ : ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₀ → ∀ z w, ‖r₂ t e z w‖ ≤ R * (e * q w + √(1 + ‖z‖ ^ 2))
  mean₁ : ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₀ → ∀ z, ‖∫ w, r₁ t e z w ∂P‖ ≤ R * e ^ 2 * √(1 + ‖z‖ ^ 2)
  mean₂ : ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₀ → ∀ z,
    ‖∫ w, r₂ t e z w ∂P - e ^ 2 • (s (mid (e ^ 2) z) - t • p (mid (e ^ 2) z) - G (mid (e ^ 2) z) z.2)‖ ≤ R * e ^ 4 * √(1 + ‖z‖ ^ 2)
  sq : ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₀ → ∀ z a b,
    |∫ w, ⟪r₂ t e z w, a⟫ * ⟪r₂ t e z w, b⟫ ∂P - 2 * e ^ 2 * ⟪a, G (mid (e ^ 2) z) b⟫| ≤ R * e ^ 4 * (1 + ‖z‖ ^ 2) * (‖a‖ * ‖b‖)
  cube : ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₀ → ∀ z a b c,
    |∫ w, ⟪r₂ t e z w, a⟫ * ⟪r₂ t e z w, b⟫ * ⟪r₂ t e z w, c⟫ ∂P| ≤ R * e ^ 4 * √(1 + ‖z‖ ^ 2) ^ 3 * (‖a‖ * ‖b‖ * ‖c‖)

/-- **The energy.** It is comparable to `1 + |z|²`, its second derivatives are bounded, and it decreases along the drift at infinity. The dissipation inequality
holds for the friction matrix `G y` and the shift `p y` at every point `y`, because the step evaluates them at the midpoint. -/
structure En (V : E × E → ℝ) (s p : E → E) (G : E → E →L[ℝ] E) (c₀ C₀ : ℝ) : Prop where
  c0 : 0 < c₀
  smooth : ContDiff ℝ ∞ V
  V0 : ∀ z, 0 ≤ V z
  low : ∀ z, ‖z‖ ^ 2 ≤ C₀ * (1 + V z)
  top : ∀ z, V z ≤ C₀ * (1 + ‖z‖ ^ 2)
  grad : ∀ z, ‖fderiv ℝ V z‖ ≤ C₀ * √(1 + ‖z‖ ^ 2)
  second : ∀ z d, |V (z + d) - V z - fderiv ℝ V z d| ≤ C₀ * ‖d‖ ^ 2
  diss : ∀ t : ℝ, |t| ≤ 1 → ∀ z y, fderiv ℝ V z (z.2, s z.1 - t • p y - G y z.2) ≤ -c₀ * V z + C₀

/-- The change of the generator when the score is `s - t p`: the derivative of `φ` in the velocity along `-p`. -/
noncomputable def Hp (p : E → E) (φ : E × E → ℝ) (z : E × E) : ℝ := -⟪p z.1, gv φ z⟫

/-- **What the proof of the averages uses about the kernels `k t e`** for the step `h = e ^ 2` at the target with the score `s - t p`, uniformly in `|t| ≤ 1`: the
expansion `1 + e² (G + t Hp) + O(e ^ (2 + j))` on test functions, solutions of the Poisson equation of `G`, and the contraction of the weight. -/
structure KitP (V : E × E → ℝ) (ρ : Measure (E × E)) (k : ℝ → ℝ → Kernel (E × E) (E × E)) (G : (E × E → ℝ) → E × E → ℝ) (p : E → E)
    (e₀ : ℝ) (j : ℕ) : Prop where
  e0 : 0 < e₀
  e1 : e₀ ≤ 1
  hj : j ≤ 2
  V0 : ∀ z, 0 ≤ V z
  cV : Continuous V
  bp : BD p
  markov : ∀ t e, IsMarkovKernel (k t e)
  tame : ∀ θ, 0 < θ → ∃ η A, 0 < η ∧ 0 ≤ A ∧ ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₀ → ∀ z,
    ∫⁻ y, ENNReal.ofReal (exp (η * V y)) ∂k t e z ≤ ENNReal.ofReal (A * exp (θ * V z))
  tG : ∀ φ, Test V {0} φ → Test V {0} (G φ)
  tH : ∀ φ, Test V {0} φ → Test V {0} (Hp p φ)
  ex : ∀ φ, Test V {0} φ → ∀ θ, 0 < θ → ∃ A, 0 ≤ A ∧ ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₀ → ∀ z,
    |act (k t e) φ z - (φ z + e ^ 2 * (G φ z + t * Hp p φ z))| ≤ A * e ^ (2 + j) * exp (θ * V z)
  solv : ∀ g, Test V {0} g → ∃ χ, Test V {0} χ ∧ ∀ z, G χ z = g z - ∫ y, g y ∂ρ
  drift : ∃ θ₀, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ → ∃ e₁, 0 < e₁ ∧ e₁ ≤ 1 ∧ ∃ c₁, 0 < c₁ ∧ ∃ D, 0 ≤ D ∧ ∀ t, |t| ≤ 1 →
    ∀ e, 0 < e → e ≤ e₁ → ∀ z, ∫⁻ y, ENNReal.ofReal (wt θ (e ^ 2) (V y)) ∂k t e z ≤
      ENNReal.ofReal ((1 - c₁ * e ^ 2) * wt θ (e ^ 2) (V z) + D * e ^ 2)

variable {J : Type*} [Fintype J]

/-- The answers of one half of a batch at `y`, when the target has the score `s - t p` and the errors of single data are `σ A(y) w_j`. -/
noncomputable def half (s p : E → E) (A : E → E →L[ℝ] E) (σ t : ℝ) (w : J → E) (y : E) (j : J) : E := s y - t • p y + σ • A y (w j)

/-- The kick of the algorithm with normal errors for the step `h = e ^ 2`. The errors of single data have the size `c / e`. -/
noncomputable def gk₁ (κ c : ℝ) (s p : E → E) (A : E → E →L[ℝ] E) (t e : ℝ) (z : E × E) (w : ((J → E) × (J → E)) × E) : E :=
  damp2 (e ^ 2) κ (half s p A (c / e) t w.1.1 (mid (e ^ 2) z)) (half s p A (c / e) t w.1.2 (mid (e ^ 2) z)) z.2 +
    (e ^ 2 / 2) • (avg (half s p A (c / e) t w.1.1 (mid (e ^ 2) z)) + avg (half s p A (c / e) t w.1.2 (mid (e ^ 2) z))) - z.2

/-- The kick together with the refresh at the rate `γ`. -/
noncomputable def gk₂ (γ κ c : ℝ) (s p : E → E) (A : E → E →L[ℝ] E) (t e : ℝ) (z : E × E) (w : ((J → E) × (J → E)) × E) : E :=
  exp (-γ * e ^ 2) • (z.2 + gk₁ κ c s p A t e z w) + √(1 - exp (-2 * γ * e ^ 2)) • w.2 - z.2

/-- **One step of the algorithm with normal errors.** The random numbers are the errors `w.1` of the two halves and the refresh `w.2`. -/
noncomputable def gmove (h γ κ σ : ℝ) (s p : E → E) (A : E → E →L[ℝ] E) (t : ℝ) (z : E × E) (w : ((J → E) × (J → E)) × E) : E × E :=
  algo2 h γ κ (fun y => half s p A σ t w.1.1 y) (fun y => half s p A σ t w.1.2 y) z.1 z.2 w.2

/-- The step is `next` with the kicks `gk₁`, `gk₂`. -/
theorem gmove_eq (γ κ c : ℝ) (s p : E → E) (A : E → E →L[ℝ] E) (t e : ℝ) (z : E × E) (w : ((J → E) × (J → E)) × E) :
    gmove (e ^ 2) γ κ (c / e) s p A t z w = next e z (gk₁ κ c s p A t e z w) (gk₂ γ κ c s p A t e z w) := by
  refine Prod.ext ?_ ?_
  · simp only [gmove, algo2, next, gk₁, mid, add_sub_cancel]
  · simp only [gmove, algo2, next, gk₂, gk₁, mid, add_sub_cancel]

/-- The law of the random numbers of one step: independent standard Gaussian vectors. -/
noncomputable def noise (J E : Type*) [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] : Measure (((J → E) × (J → E)) × E) :=
  ((Measure.pi fun _ : J => stdGaussian E).prod (Measure.pi fun _ : J => stdGaussian E)).prod (stdGaussian E)

instance : IsProbabilityMeasure (noise J E) := by unfold noise; infer_instance

/-- **A run of the algorithm with normal errors** at the target with the score `s - t p`. The errors of single data have the size `σ`, which is `√(2 B γn / h)`
in the theorem. In step `k` the random numbers `u k` are independent of the past. -/
structure RunG {Ω : Type*} {m0 : MeasurableSpace Ω} (Q : Measure Ω) (ℱ : Filtration ℕ m0) (h γ κ σ : ℝ) (s p : E → E) (A : E → E →L[ℝ] E) (t : ℝ)
    (p₀ : Measure (E × E)) (u : ℕ → Ω → ((J → E) × (J → E)) × E) (z : ℕ → Ω → E × E) : Prop where
  start_meas : Measurable[ℱ 0] (z 0)
  start : Q.map (z 0) = p₀
  meas : ∀ k, Measurable[ℱ (k + 1)] (u k)
  law : ∀ k, Q.map (u k) = noise J E
  fresh : ∀ k, Indep (MeasurableSpace.comap (u k) inferInstance) (ℱ k) Q
  step : ∀ k o, z (k + 1) o = gmove h γ κ σ s p A t (z k o) (u k o)

end RTS.LamDefs
