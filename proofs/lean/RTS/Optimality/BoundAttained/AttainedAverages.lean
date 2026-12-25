import RTS.Optimality.BoundAttained.AttainedUpperBound

/-!
# Averages of the algorithm with normal errors at every friction (paper: `thm:optimal`)

`LamUp.upper` gives the mean squared error of an average with the best constant, for a large friction `γn` of the noise. The size of this friction depends on
the function. `rate` holds for every friction `γn > 0` and every function of the class, with a constant that is not explicit. `LamMain` uses it to show that
the questions of the algorithm follow the target. So the friction in the final theorem depends on `f` and on the accuracy, and it is the same for all
directions `ψ`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.LamMainRate

open StepExpansion ExplGrad HypoBoch DuoMatrix InfoValue OptField LamDefs CutSharp LamUp
open GrowExpand (Nz)
open OverDeriv (Cx)
open MinibatchInstances (test_swap)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] {U f ψ : E → ℝ} {s : E → E} {S P A : E → E →L[ℝ] E} {g₀ Λ κ γn : ℝ}

/-- **The mean squared error of an average is of the order `1 / m` at every friction** `γn > 0`, where `m = n h / (2 γn)`, uniformly in the targets `π_t` with
`|t| ≤ c / √m`, for a small step `h`, a long time `n h` and a small `n h³`. -/
theorem rate (T : Target U s) (C : Cov S P g₀ Λ) (bA : BD A) (hA : ∀ x a, A x (adjoint (A x) a) = S x a) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (hf : Cx f) {q : ℕ} {A₀ : ℝ} (hp : ∀ x, |f x| ≤ A₀ * (1 + ‖x‖ ^ 2) ^ q) (γ0 : 0 < γn) (hψ : CS ψ) {c : ℝ} (c0 : 0 ≤ c)
    (p₀ : Measure (E × E)) [IsProbabilityMeasure p₀] (hp₀ : ∃ θ, 0 < θ ∧ ∫⁻ z, ENNReal.ofReal (exp (θ * ‖z‖ ^ 2)) ∂p₀ < ⊤) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ n : ℕ, 0 < n → 1 ≤ δ * (n * h) → n * h * h ^ 2 ≤ δ →
      ∀ t : ℝ, |t| ≤ c / √(n * h / (2 * γn)) →
      ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (u : ℕ → Ω → ((J → E) × (J → E)) × E)
        (z : ℕ → Ω → E × E), RunG Q ℱ h 0 κ (√(2 * (2 * Fintype.card J) * γn / h)) s (gradient ψ) A t p₀ u z →
        MemLp (fun o => (∑ i ∈ range n, f (z (i + 1) o).1) / n) 2 Q ∧
        n * h / (2 * γn) * ∫ o, ((∑ i ∈ range n, f (z (i + 1) o).1) / n - ∫ y, f y ∂volume.tilted fun x => -(U x + t * ψ x)) ^ 2 ∂Q ≤ D := by
  obtain ⟨V, d, d0, q1, q2, e₁, K⟩ := fits (J := J) T C bA hA κ0 hN γ0 hψ
  obtain ⟨φ, tφ, eφ⟩ := K.solv _ (test_swap d0 q2 (test_cx hf))
  rw [mean_fst T.prd f] at eφ
  have tφ' : Test (Nz : E × E → ℝ) {0} φ := test_swap d0 q1 tφ
  have po : ∀ x b, 0 ≤ ⟪b, (γn • S x) b⟫ := fun x b => by
    rw [show (γn • S x) b = γn • S x b from rfl, inner_smul_right]
    exact mul_nonneg γ0.le ((by have := C.g0; positivity : (0 : ℝ) ≤ g₀ * ‖b‖ ^ 2).trans (C.lo x b))
  obtain ⟨δ, δ0, M⟩ := LamUpCore.core.{w} T hf hp hψ (C.bS.smul γn) po d0 q1 q2 K tφ' eφ hp₀ (by positivity : 0 < 2 * γn) c0 one_pos
  refine ⟨_, ?_, δ, δ0, fun h h0 hh n hn c1 c2 t ht {Ω m0} Q _ ℱ u z R => M h h0 hh n hn c1 c2 t ht Q ℱ z (run_chain T bA hψ h0 R)⟩
  have : 0 ≤ ∫ z, ⟪gv φ z, (γn • S z.1) (gv φ z)⟫ ∂(volume.tilted fun x => -U x).prod (stdGaussian E) := integral_nonneg fun z => po z.1 _
  positivity

end RTS.LamMainRate
