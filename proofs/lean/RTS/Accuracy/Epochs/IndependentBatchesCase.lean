import RTS.Accuracy.Epochs.RandomOrderBias
import RTS.Accuracy.Epochs.ShuffledDampingExample

/-!
# Independent batches are epochs of one step (paper: `thm:epochs`)

An epoch of one step with a random batch is a step of the mini-batch chain of `thm:minibatch` (`epoch_one`). So the general theorem
`EpoMain.epochs` also covers independent batches. `independent` is the case without damping. There the bias is of order `h`, and
its coefficient is `-½ E (Σ v)·∇ᵥφ` with the covariance `Σ` of the errors of a batch. For the standard normal target it is a
heating (`independent_gauss`). With shuffled epochs this term is absent (`EpoCases.undamped`).
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.EpoOne

open StepExpansion ChainGenerator ChainStep StepSplitting SplitStep KineticRefresh RefreshExpansion RandomStep StepBias StationaryLaw
  EpoStep EpoWord EpoLaw EpoCoeff EpoBias EpoMain EpoCases EpoRand EpoEx
open CutSharp (BD)
open NfxBias (One)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {n : β → E → E} {Γ : Set E} {N : E × E → ℝ}
  {pr : Measure E} {s : E → E} {γ : ℝ} {ν : Measure β} [IsProbabilityMeasure ν]

/-- The weights of the law of a batch. -/
theorem wt_real : Wt fun b => ν.real {b} := by
  refine ⟨fun b => measureReal_nonneg, ?_⟩
  rw [sum_measureReal_singleton, coe_univ, probReal_univ]

/-- **An epoch of one step** is a step of the chain with independent batches. -/
theorem epoch_one {Kh : ℝ → β → E → E →L[ℝ] E} {h : ℝ} (mk : Measurable (kF s n Kh h)) :
    epoch s n Kh γ (fun b => ν.real {b}) (fun b => [b]) h = Pk s n ν Kh γ h := by
  refine Kernel.ext_fun fun z f mf => ?_
  have m1 : Measurable fun z => ∫⁻ y, f y ∂refresh E γ h z := mf.lintegral_kernel
  have m2 : Measurable fun z => ∫⁻ y, (∫⁻ y, f y ∂refresh E γ h y) ∂drK E h z := m1.lintegral_kernel
  have g : ∀ (μ : Measure β) [IsProbabilityMeasure μ], ∫⁻ y, f y ∂Pk s n μ Kh γ h z =
      ∫⁻ b, (∫⁻ y, (∫⁻ y, f y ∂refresh E γ h y) ∂drK E h (kF s n Kh h ((mid h z, z.2), b))) ∂μ := fun μ _ => by
    rw [Pk, Kernel.lintegral_comp _ _ _ mf, Kernel.lintegral_comp _ _ _ m1, Kernel.lintegral_comp _ _ _ m2,
      lint_drK h m2.lintegral_kernel, kK, lint_rk mk m2]
  rw [epoch, lint_mx, g ν, lintegral_fintype]
  refine sum_congr rfl fun b _ => ?_
  rw [wk, wk, Kernel.id_comp, g (dirac b), lintegral_dirac, mul_comm, ofReal_measureReal]

/-- **Independent batches without damping.** For every small step size the chain has exactly one stationary law, and the mean of
`f(x)` under it is `E f + h c + O(h²)`, where `c = -½ E (Σ v)·∇ᵥφ` with the covariance `Σ(x)` of the errors of a batch. -/
theorem independent (G : Target N Γ pr s γ) (hn : ∀ b, BD (n b)) (pn : ∀ b, ∀ g ∈ Γ, ∀ x, n b (x + g) = n b x)
    (zero : ∀ x, ∑ b, ν.real {b} • n b x = 0) :
    ∃ h₁, 0 < h₁ ∧ (∀ h, 0 < h → h ≤ h₁ → One Γ (Pk s n ν (fun _ _ _ => 1) γ h)) ∧
      ∀ f : E → ℝ, Test N Γ (fun z : E × E => f z.1) →
        (∃ φ, Test N Γ φ ∧ ∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂pr) ∧
        ∀ φ, Test N Γ φ → (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂pr) →
          ∃ b, Order12 Γ pr (Pk s n ν (fun _ _ _ => 1) γ) h₁ f
            (-(1 / 2) * ∫ z, fderiv ℝ φ z (0, ∑ b, ν.real {b} • ⟪n b z.1, z.2⟫ • n b z.1) ∂pr.prod (stdGaussian E)) b := by
  obtain ⟨M, B⟩ := bat_free hn pn
  obtain ⟨V, Cv, Kh', h₀', R', Q, H, P, -, -⟩ := facts G B
  have i : Continuous fun x : E => ((x, 0) : E × E) := by fun_prop
  have mk : ∀ h, Measurable (kF s n (fun _ _ _ => (1 : E →L[ℝ] E)) h) := fun h => GrowKernel.kF_meas
    ⟨(H.scs.1.continuous.comp i).measurable, fun b => ((H.scn b).1.continuous.comp i).measurable, fun _ => measurable_snd⟩
  have e : epoch s n (fun _ _ _ => 1) γ (fun b => ν.real {b}) (fun b => [b]) = Pk s n ν (fun _ _ _ => 1) γ :=
    funext fun h => epoch_one (mk h)
  obtain ⟨h₁, h10, O, F⟩ := epochs (w := fun b : β => [b]) G B wt_real one_pos (fun _ => rfl) fun x => by
    simpa [nS] using zero x
  rw [e] at O F
  refine ⟨h₁, h10, O, fun f hf => ⟨(F f hf).1, fun φ t k => ?_⟩⟩
  obtain ⟨⟨v, tv, cv⟩, F⟩ := (F f hf).2 φ t k
  have c : cool pr 1 (fun b => ν.real {b}) (fun b : β => [b]) n (fun _ _ => 0) φ =
      -(1 / 2) * ∫ z, fderiv ℝ φ z (0, ∑ b, ν.real {b} • ⟪n b z.1, z.2⟫ • n b z.1) ∂pr.prod (stdGaussian E) := by
    have g : ∀ x v, gap (fun b => ν.real {b}) (fun b : β => [b]) n (fun _ _ => 0) x v =
        ∑ b, ν.real {b} • ⟪n b x, v⟫ • n b x := fun x v => by simp [gap, nS, sS]
    simp only [cool, g, Nat.cast_one, mul_one]
  have := F v tv cv
  rw [c] at this
  exact ⟨_, this⟩

/-- **Independent batches heat** the standard normal target, for errors that do not depend on the position. The coefficient of `h`
for `⟪e, x⟫²` is the variance of the error of a batch along `e`, divided by `2γ`. -/
theorem independent_gauss {ξ : β → E} (γ0 : 0 < γ) (z : ∑ b, ν.real {b} • ξ b = 0) (e : E) :
    ∃ h₁ b, 0 < h₁ ∧ (∀ h, 0 < h → h ≤ h₁ → One {0} (Pk (fun x : E => -x) (fun b _ => ξ b) ν (fun _ _ _ => 1) γ h)) ∧
      ∫ x, ⟪e, x⟫ ^ 2 ∂stdGaussian E = ‖e‖ ^ 2 ∧
      Order12 {0} (stdGaussian E) (Pk (fun x : E => -x) (fun b _ => ξ b) ν (fun _ _ _ => 1) γ) h₁ (fun x => ⟪e, x⟫ ^ 2)
        (1 / (2 * γ) * ∑ b, ν.real {b} * ⟪ξ b, e⟫ ^ 2) b := by
  have g2 : ∫ x : E, ⟪e, x⟫ ^ 2 ∂stdGaussian E = ‖e‖ ^ 2 := by
    rw [← SphereMoments.gauss_sq e]
    exact integral_congr_ae (.of_forall fun x => by beta_reduce; rw [real_inner_comm])
  obtain ⟨h₁, h10, O, F⟩ := independent (n := fun b (_ : E) => ξ b) (ν := ν) (target_gauss (E := E) γ0) (fun b => BD.const (ξ b))
    (fun _ _ _ _ => rfl) fun _ => z
  obtain ⟨b, k⟩ := (F (fun x => ⟪e, x⟫ ^ 2) (sq_test e)).2 _ (sol_test γ e) fun y => by rw [sol_gen γ0, g2]
  refine ⟨h₁, b, h10, O, g2, ?_⟩
  convert k using 1
  let M : E →L[ℝ] E := ∑ b, ν.real {b} • (innerSL ℝ (ξ b)).smulRight (ξ b)
  have a : ∀ v, M v = ∑ b, ν.real {b} • ⟪ξ b, v⟫ • ξ b := fun v => by
    simp only [M, _root_.sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have q := cool_gauss γ e M
  simp only [a] at q
  rw [neg_mul, q, sum_inner]
  simp only [inner_smul_left, conj_trivial]
  rw [neg_mul, neg_neg]
  exact congrArg _ (sum_congr rfl fun b _ => by ring)

end RTS.EpoOne
