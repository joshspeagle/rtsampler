import RTS.Optimality.BoundAttained.AttainedUpperCore
import RTS.Optimality.BoundAttained.NormalErrorRuns
import RTS.Optimality.BoundAttained.RandomKickConditions
import RTS.Optimality.BoundAttained.NormalErrorKicks

/-!
# The upper bound for the algorithm with normal errors (paper: `thm:optimal`)

The algorithm uses batches of `2 |J|` data in two halves, the errors of single data are normal with the covariance `2 (2 |J|) γn / h · Σ(x)`, and there is no
refresh. Then the friction matrix of the limit is `γn Σ(x)`.
* `fits`: the kernels of the algorithm have the properties `LamDefs.KitP` with the generator for the friction matrix `γn Σ(x)`.
* `upper`: with `m = n h / (2 γn)` the mean squared error of the average of `f` along a run at the target `π_t ∝ exp (-U - t ψ)` is at most
  `(val U f Σ⁻¹ + ε) / m` for `γn ≥ Γ(ε)`, uniformly in `|t| ≤ c / √m`, for a small step `h`, a long time `n h` and a small `n h³`.
* `speed`: the speed along the runs has bounded means.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.LamUp

open StepExpansion ExplGrad HypoBoch DuoMatrix InfoValue OptField LamDefs CutSharp
open GrowExpand (Nz)
open OverDeriv (Cx)
open MinibatchInstances (test_swap)
open ReversibleChain (Chain)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] {U f ψ : E → ℝ} {s p : E → E} {S P A : E → E →L[ℝ] E} {g₀ Λ κ γn : ℝ} {p₀ : Measure (E × E)}

/-- The kernels of the algorithm with the step `h = e ^ 2` and without refresh, at the targets with the score `s - t p`. -/
noncomputable def algK (J : Type*) [Fintype J] (κ γn : ℝ) (s p : E → E) (A : E → E →L[ℝ] E) (t e : ℝ) : Kernel (E × E) (E × E) :=
  kern (noise J E) e (gk₁ κ (√(2 * (2 * Fintype.card J) * γn)) s p A t e) (gk₂ 0 κ (√(2 * (2 * Fintype.card J) * γn)) s p A t e)

/-- The kernels have the properties `KitP` for the friction matrix `G`, with an energy that is comparable to `1 + |z|²`. -/
def Fits (U : E → ℝ) (s p : E → E) (G : E → E →L[ℝ] E) (k : ℝ → ℝ → Kernel (E × E) (E × E)) : Prop :=
  ∃ V : E × E → ℝ, ∃ d : ℝ, 0 < d ∧ (∀ z, V z ≤ d * (1 + ‖z‖ ^ 2)) ∧ (∀ z, ‖z‖ ^ 2 ≤ d * (1 + V z)) ∧ ∃ e₁ : ℝ,
    KitP V ((volume.tilted fun x => -U x).prod (stdGaussian E)) k (genM s G) p e₁ 2

/-- **The kernels of the algorithm have the properties** `KitP` with the friction matrix `γn Σ(x)`. -/
theorem fits (T : Target U s) (C : Cov S P g₀ Λ) (bA : BD A) (hA : ∀ x a, A x (adjoint (A x) a) = S x a) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (γ0 : 0 < γn) (hψ : CS ψ) :
    Fits U s (gradient ψ) (fun x => γn • S x) (algK J κ γn s (gradient ψ) A) := by
  obtain ⟨S', hs⟩ := T.force
  have bp : BD (gradient ψ) := bd_compact (contDiff_gradient hψ.1) (HasCompactSupport.intro hψ.2 fun x hx => gradient_off hx)
  obtain ⟨q, e₀, R, l, K⟩ := LamNorm.kicks (J := J) le_rfl γ0 κ0 hN hs bp bA hA
  rw [show (fun x => (0 : ℝ) • ContinuousLinearMap.id ℝ E + γn • S x) = fun x => γn • S x from funext fun x => by rw [zero_smul, zero_add]] at K
  have fe : ∀ x a, (γn • S x) a = γn • S x a := fun x a => rfl
  exact LamGo.kit T bp (C.bS.smul γn) (fun x a b => by rw [fe, fe, inner_smul_left, inner_smul_right, C.sym, real_inner_comm]; rfl)
    (mul_pos γ0 C.g0) (fun x b => by rw [fe, inner_smul_right, mul_assoc]; exact mul_le_mul_of_nonneg_left (C.lo x b) γ0.le) K

/-- A run of the algorithm is a Markov chain with these kernels. -/
theorem run_chain (T : Target U s) (bA : BD A) (hψ : CS ψ) {h t : ℝ} (h0 : 0 < h) {Ω : Type w} {m0 : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {ℱ : Filtration ℕ m0} {u : ℕ → Ω → ((J → E) × (J → E)) × E} {z : ℕ → Ω → E × E}
    (R : RunG Q ℱ h 0 κ (√(2 * (2 * Fintype.card J) * γn / h)) s (gradient ψ) A t p₀ u z) :
    Chain Q ℱ (algK J κ γn s (gradient ψ) A t (√h)) p₀ z := by
  obtain ⟨S', hs⟩ := T.force
  refine LamRun.chain (u := u) (sqrt_pos.mpr h0) ?_ hs.smooth.continuous (contDiff_gradient hψ.1).continuous bA.1.continuous
  rw [sq_sqrt h0.le, ← sqrt_div' _ h0.le]
  exact R

/-- **The upper bound.** Let `m = n h / (2 γn)`. For the friction `γn ≥ Γ(ε)`, a small step `h`, a long time `n h` and a small `n h³` the average of
`f` along a run at the target `π_t ∝ exp (-U - t ψ)` with `|t| ≤ c / √m` estimates `E_{π_t} f` with a mean squared error of at most `(val U f Σ⁻¹ + ε) / m`. The
start law is any law with an exponential moment of `|z|²`. -/
theorem upper (T : Target U s) (C : Cov S P g₀ Λ) (bA : BD A) (hA : ∀ x a, A x (adjoint (A x) a) = S x a) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (hf : Cx f) {q : ℕ} {A₀ : ℝ} (hp : ∀ x, |f x| ≤ A₀ * (1 + ‖x‖ ^ 2) ^ q) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ Γ : ℝ, 0 < Γ ∧ ∀ γn : ℝ, Γ ≤ γn → ∀ ψ : E → ℝ, CS ψ → ∀ (p₀ : Measure (E × E)) [IsProbabilityMeasure p₀],
      (∃ θ, 0 < θ ∧ ∫⁻ z, ENNReal.ofReal (exp (θ * ‖z‖ ^ 2)) ∂p₀ < ⊤) → ∀ c : ℝ, 0 ≤ c → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ n : ℕ, 0 < n →
      1 ≤ δ * (n * h) → n * h * h ^ 2 ≤ δ → ∀ t : ℝ, |t| ≤ c / √(n * h / (2 * γn)) →
      ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (u : ℕ → Ω → ((J → E) × (J → E)) × E)
        (z : ℕ → Ω → E × E), RunG Q ℱ h 0 κ (√(2 * (2 * Fintype.card J) * γn / h)) s (gradient ψ) A t p₀ u z →
        MemLp (fun o => (∑ i ∈ range n, f (z (i + 1) o).1) / n) 2 Q ∧
        n * h / (2 * γn) * ∫ o, ((∑ i ∈ range n, f (z (i + 1) o).1) / n - ∫ y, f y ∂volume.tilted fun x => -(U x + t * ψ x)) ^ 2 ∂Q ≤
          val U f P + ε := by
  obtain ⟨Γ, Γ0, H⟩ := LamUpCore.high T C hf (half_pos ε0)
  refine ⟨Γ, Γ0, fun γn hγ ψ hψ p₀ _ hp₀ c c0 => ?_⟩
  have G0 : 0 < γn := Γ0.trans_le hγ
  obtain ⟨V, d, d0, q1, q2, e₁, K⟩ := fits (J := J) T C bA hA κ0 hN G0 hψ
  obtain ⟨φ, tφ, eφ⟩ := K.solv _ (test_swap d0 q2 (test_cx hf))
  rw [mean_fst T.prd f] at eφ
  have tφ' : Test (Nz : E × E → ℝ) {0} φ := test_swap d0 q1 tφ
  have lead := H γn hγ φ tφ' eφ
  have po : ∀ x b, 0 ≤ ⟪b, (γn • S x) b⟫ := fun x b => by
    rw [show (γn • S x) b = γn • S x b from rfl, inner_smul_right]
    exact mul_nonneg G0.le ((by have := C.g0; positivity : (0 : ℝ) ≤ g₀ * ‖b‖ ^ 2).trans (C.lo x b))
  obtain ⟨δ, δ0, M⟩ := LamUpCore.core.{w} T hf hp hψ (C.bS.smul γn) po d0 q1 q2 K tφ' eφ hp₀ (by positivity : 0 < 2 * γn) c0 (half_pos ε0)
  refine ⟨δ, δ0, fun h h0 hh n hn c1 c2 t ht {Ω m0} Q _ ℱ u z R => ?_⟩
  obtain ⟨L, b⟩ := M h h0 hh n hn c1 c2 t ht Q ℱ z (run_chain T bA hψ h0 R)
  refine ⟨L, b.trans ?_⟩
  have e : ∀ z : E × E, ⟪gv φ z, (γn • S z.1) (gv φ z)⟫ = γn * ⟪gv φ z, S z.1 (gv φ z)⟫ := fun z => by
    rw [show (γn • S z.1) (gv φ z) = γn • S z.1 (gv φ z) from rfl, inner_smul_right]
  simp only [e, integral_const_mul]
  rw [← mul_assoc, mul_div_cancel_left₀ _ (by positivity : (2 * γn) ≠ 0)]
  linarith

/-- **The speed along the runs** has bounded means, for a small step, uniformly in the time, in `|t| ≤ 1` and in the step. -/
theorem speed (T : Target U s) (C : Cov S P g₀ Λ) (bA : BD A) (hA : ∀ x a, A x (adjoint (A x) a) = S x a) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) {γn : ℝ} (γ0 : 0 < γn) {ψ : E → ℝ} (hψ : CS ψ) (p₀ : Measure (E × E)) [IsProbabilityMeasure p₀]
    (hp₀ : ∃ θ, 0 < θ ∧ ∫⁻ z, ENNReal.ofReal (exp (θ * ‖z‖ ^ 2)) ∂p₀ < ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ t : ℝ, |t| ≤ 1 →
      ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (u : ℕ → Ω → ((J → E) × (J → E)) × E)
        (z : ℕ → Ω → E × E), RunG Q ℱ h 0 κ (√(2 * (2 * Fintype.card J) * γn / h)) s (gradient ψ) A t p₀ u z →
        ∀ i, Integrable (fun o => ‖(z i o).2‖) Q ∧ ∫ o, ‖(z i o).2‖ ∂Q ≤ C₁ := by
  obtain ⟨V, d, d0, q1, q2, e₁, K⟩ := fits (J := J) T C bA hA κ0 hN γ0 hψ
  obtain ⟨δ, δ0, C₁, C0, M⟩ := LamUpCore.speed.{w} d0 q1 q2 K hp₀
  exact ⟨δ, δ0, C₁, C0, fun h h0 hh t ht {Ω m0} Q _ ℱ u z R => M h h0 hh t ht Q ℱ z (run_chain T bA hψ h0 R)⟩

end RTS.LamUp
