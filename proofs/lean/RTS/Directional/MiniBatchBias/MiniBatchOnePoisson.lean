import RTS.Directional.MiniBatchBias.LogisticRegressionBias
import RTS.Directional.MiniBatchBias.FullGradientCase

/-!
# One solution of the Poisson equation for both chains (paper: `thm:minibatch`)

`Statement` is the theorem of the paper in one piece. For every small step the mini-batch chain and the full-gradient chain have
one stationary law each, the Poisson equation `gen φ = f - E f` has a solution, the full-gradient chain has a bias coefficient
`b₀`, and for EVERY solution `φ` one has `b₀ = -E T₀ φ` and the coefficient of the mini-batch chain is `b₀ - E (noise term) φ`.
`space` and `torus` prove it for a target on the whole space and on a torus, `algo2` for the algorithm with two halves and a cut,
`bounded_scores` and `logistic` for Bayesian models with bounded scores and for logistic regression.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.NfxBias

section core

open StepLyap ChainLyap ChainStep StepSplitting SplitStep KineticRefresh StepExpansion StepBias ChainDecay ChainBounds
  ChainPoisson ChainGenerator Schedules StationaryLaw TargetLaw BiasFormula MinibatchBias DerivNorm MinibatchTheorem
  MinibatchInstances
open CutSharp (BatchP small small_eq small_pK noiseP)

section every

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V : E × E → ℝ} {Γ : Set E} {Cv γ κ K θ₀ : ℝ} {n₀ : ℕ}
  {Sb : ℕ → ℝ} {s : E → E} {pr : Measure E}
variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {n : β → E → E}
  {S : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν] {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R : ℝ}

/-- The bias expansion for every solution `φ` of the Poisson equation (`MinibatchBias.minibatch_bias` picks one). -/
theorem bias_every (Y : Sys s Sb γ V κ K θ₀ Cv n₀ Γ) (P : Prd V Γ s pr) (H : Noise V Γ s n S ν Kh h₀ R)
    (hh : h₀ ≤ 1) {θ : ℝ} (hθ : 0 < θ) {B : ℝ} (hB : 0 ≤ B) {g φ : E × E → ℝ} (hg : Test V Γ g) (t : Test V Γ φ)
    (e : ∀ z, gen s γ φ z = g z - ∫ y, g y ∂pr.prod (stdGaussian E)) :
    ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ →
      Stat Γ (Qk s n ν Kh γ h) μ → ∫⁻ z, ENNReal.ofReal (exp (θ * V z)) ∂μ ≤ ENNReal.ofReal B →
      |∫ z, g z ∂μ - (∫ z, g z ∂pr.prod (stdGaussian E) +
        h ^ 2 * (-∫ z, T0 s γ φ z ∂pr.prod (stdGaussian E) -
          ∫ z, noiseTerm s n S ν φ z ∂pr.prod (stdGaussian E)))| ≤ C * h ^ 3 := by
  have Q := quad_of_sys Y
  obtain ⟨mk, ex⟩ := Qk_expands Q Y.fric hh H
  have ex' := expands_congr ex fun φ hφ => (step_coeffs (γ := γ) Q H ⟨φ, hφ⟩).1
  have hρ : Ref V Γ s γ (pr.prod (stdGaussian E)) :=
    ⟨by have := P.prob; infer_instance, P.int, fun φ hφ => int_gen Q P H hφ γ⟩
  obtain ⟨C, C0, hC⟩ := bias Y hρ hh ex' (fun φ hφ => second_mean Q P H γ hφ) hθ hB hg t e
  refine ⟨C, C0, fun h h0 h1 μ hμ hs hm => ?_⟩
  have := hC h h0 h1 μ hμ hs hm
  rw [third_mean Q P H γ t] at this
  refine le_trans (le_of_eq ?_) this
  congr 1
  simp only [T0]; ring

end every

section state

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {β : Type*} [Fintype β] [MeasurableSpace β]

/-- The kernel `k` has exactly one stationary law, as a law of functions with the periods `Γ`. -/
def One (Γ : Set E) (k : Kernel (E × E) (E × E)) : Prop :=
  (∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧ Stat Γ k μ) ∧
    ∀ μ μ' : Measure (E × E), IsProbabilityMeasure μ → IsProbabilityMeasure μ' → Stat Γ k μ → Stat Γ k μ' →
      ∀ f : E × E → ℝ≥0∞, Measurable f → InvE Γ f → ∫⁻ z, f z ∂μ = ∫⁻ z, f z ∂μ'

/-- The stationary mean of `f(x)` under the kernel `k h` is `E f + h² b + O(h³)` for `h ≤ h₁`. -/
def Order2 (Γ : Set E) (pr : Measure E) (k : ℝ → Kernel (E × E) (E × E)) (h₁ : ℝ) (f : E → ℝ) (b : ℝ) : Prop :=
  ∃ D, 0 ≤ D ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (k h) μ →
    Integrable (fun z => f z.1) μ ∧ |∫ z, f z.1 ∂μ - (∫ x, f x ∂pr + h ^ 2 * b)| ≤ D * h ^ 3

/-- The full-gradient chain: one batch without noise and without damping. -/
noncomputable def fullG (s : E → E) (γ h : ℝ) : Kernel (E × E) (E × E) :=
  Pk s (fun (_ : Unit) (_ : E) => (0 : E)) (dirac ()) (fun _ _ _ => 1) γ h

/-- **The statement of the theorem**, with one function `φ` for the mini-batch chain and the full-gradient chain. `N` measures
growth. The last part says which terms vanish for noise without third moments. -/
def Statement (N : E × E → ℝ) (Γ : Set E) (pr : Measure E) (s : E → E) (n : β → E → E) (Sh : β → E → E →L[ℝ] E)
    (ν : Measure β) (Kh : ℝ → β → E → E →L[ℝ] E) (γ : ℝ) : Prop :=
  ∃ h₁, 0 < h₁ ∧ (∀ h, 0 < h → h ≤ h₁ → One Γ (Pk s n ν Kh γ h) ∧ One Γ (fullG s γ h)) ∧
    ∀ f : E → ℝ, Test N Γ (fun z : E × E => f z.1) →
      (∃ φ, Test N Γ φ ∧ ∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂pr) ∧
      ∃ b₀, Order2 Γ pr (fullG s γ) h₁ f b₀ ∧
        ∀ φ, Test N Γ φ → (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂pr) →
          b₀ = -∫ z, T0 s γ φ z ∂pr.prod (stdGaussian E) ∧
          Order2 Γ pr (Pk s n ν Kh γ) h₁ f (b₀ - ∫ z, noiseTerm s n Sh ν φ z ∂pr.prod (stdGaussian E)) ∧
          ((∀ x a b c : E, ∑ i, ν.real {i} * (⟪n i x, a⟫ * ⟪n i x, b⟫ * ⟪n i x, c⟫) = 0) →
            (∀ x a b w : E, ∑ i, ν.real {i} * (⟪Sh i x w, a⟫ * ⟪n i x, b⟫) = 0) →
            ∀ z, noiseTerm s n Sh ν φ z = 1 / 4 * fderiv ℝ φ z (0, ∑ i, ν.real {i} • Sh i z.1 (s z.1)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem Order2.mono [InnerProductSpace ℝ E] {Γ : Set E} {pr : Measure E} {k : ℝ → Kernel (E × E) (E × E)} {h₁ h₂ : ℝ}
    {f : E → ℝ} {b : ℝ} (H : Order2 Γ pr k h₁ f b) (h : h₂ ≤ h₁) : Order2 Γ pr k h₂ f b := by
  obtain ⟨D, D0, hD⟩ := H
  exact ⟨D, D0, fun t t0 t1 => hD t t0 (t1.trans h)⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The chain determines its coefficient. -/
theorem Order2.unique {Γ : Set E} {pr : Measure E} {k : ℝ → Kernel (E × E) (E × E)} {h₁ : ℝ} (h10 : 0 < h₁) {f : E → ℝ}
    {b b' : ℝ} (ex : ∀ h, 0 < h → h ≤ h₁ → ∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧ Stat Γ (k h) μ)
    (H : Order2 Γ pr k h₁ f b) (H' : Order2 Γ pr k h₁ f b') : b = b' := by
  obtain ⟨D, D0, hD⟩ := H
  obtain ⟨D', D0', hD'⟩ := H'
  have key : ∀ h, 0 < h → h ≤ h₁ → |b - b'| ≤ (D + D') * h := fun h h0 h1 => by
    obtain ⟨μ, hμ, sμ⟩ := ex h h0 h1
    have a1 := (hD h h0 h1 μ hμ sμ).2
    have a2 := (hD' h h0 h1 μ hμ sμ).2
    have a3 : h ^ 2 * |b - b'| ≤ (D + D') * h ^ 3 := by
      rw [← abs_of_pos (show 0 < h ^ 2 by positivity), ← abs_mul]
      calc |h ^ 2 * (b - b')| = |(∫ z, f z.1 ∂μ - (∫ x, f x ∂pr + h ^ 2 * b')) -
            (∫ z, f z.1 ∂μ - (∫ x, f x ∂pr + h ^ 2 * b))| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
        _ ≤ _ := by linarith
    have a4 : h ^ 2 * |b - b'| ≤ h ^ 2 * ((D + D') * h) := by linarith [show (D + D') * h ^ 3 = h ^ 2 * ((D + D') * h) by ring]
    exact le_of_mul_le_mul_left a4 (by positivity)
  by_contra hne
  have d0 : 0 < |b - b'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have p : 0 < D + D' + 1 := by linarith
  have k := key (min h₁ (|b - b'| / (2 * (D + D' + 1)))) (lt_min h10 (by positivity)) (min_le_left _ _)
  have k2 : (D + D') * min h₁ (|b - b'| / (2 * (D + D' + 1))) ≤ |b - b'| / 2 := by
    calc _ ≤ (D + D' + 1) * (|b - b'| / (2 * (D + D' + 1))) :=
          mul_le_mul (by linarith) (min_le_right _ _) (le_min h10.le (by positivity)) p.le
      _ = _ := by field_simp
  linarith

end state

section main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {β : Type*} [Fintype β] [MeasurableSpace β] {Γ : Set E} {n : β → E → E} {Sh : β → E → E →L[ℝ] E} {ν : Measure β}
  {Kh : ℝ → β → E → E →L[ℝ] E} {M : ℕ → ℝ} {h₀ R γ : ℝ}

/-- The full gradient satisfies the conditions on the batch. -/
theorem batch0 (Γ : Set E) : BatchP Γ (fun (_ : Unit) (_ : E) => (0 : E)) (fun _ _ => 0) (dirac ())
    (fun _ _ _ => 1) (fun _ => 0) 1 0 := by
  have B := FullGradient.batch Γ
  exact ⟨B.h0, B.R0, B.sn, B.sS, B.dn, B.dS, B.pn, B.pS, fun h _ _ => B.pK h, B.mean, B.cov, B.damp, fun h _ _ => B.lipK h⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSingletonClass β] {r : E → E}
  {m : Measure E} {U : E → ℝ} {s g : E → E} {W : E → ℝ} {S : ℕ → ℝ} {a κ K L C : ℝ} [IsProbabilityMeasure ν]

/-- The bias of the chain with the damping `small h₀ Kh`, for every solution of the Poisson equation. -/
theorem everyS (T : Space Γ r m U s g W S γ a κ K L C) (B : BatchP Γ n Sh ν Kh M h₀ R) :
    ∃ h₁, 0 < h₁ ∧ (∀ h, 0 < h → h ≤ h₁ → One Γ (Pk s n ν (small h₀ Kh) γ h)) ∧
      ∀ f : E → ℝ, Test (Vq a W) Γ (fun z : E × E => f z.1) → ∀ φ, Test (Vq a W) Γ φ →
        (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂m.tilted fun x => -U x) →
        Order2 Γ (m.tilted fun x => -U x) (Pk s n ν (small h₀ Kh) γ) h₁ f
          (-∫ z, T0 s γ φ z ∂(m.tilted fun x => -U x).prod (stdGaussian E) -
              ∫ z, noiseTerm s n Sh ν φ z ∂(m.tilted fun x => -U x).prod (stdGaussian E)) ∧
          ((∀ x a b c : E, ∑ i, ν.real {i} * (⟪n i x, a⟫ * ⟪n i x, b⟫ * ⟪n i x, c⟫) = 0) →
            (∀ x a b w : E, ∑ i, ν.real {i} * (⟪Sh i x w, a⟫ * ⟪n i x, b⟫) = 0) →
            ∀ z, noiseTerm s n Sh ν φ z = 1 / 4 * fderiv ℝ φ z (0, ∑ i, ν.real {i} • Sh i z.1 (s z.1))) := by
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
  obtain ⟨R', l, N, Li, hl⟩ := noiseP T B
  have hh : 0 < min h₀ 1 := lt_min B.h0 one_pos
  obtain ⟨h₁, θ, A, h10, h11, θ0, A0, F⟩ := law T.conf N hh (min_le_right _ _) Li hl (small_pK B) T.pV T.recur T.red
  obtain ⟨θ', θ'0, iV⟩ := T.iV
  have P : Prd (Vq a W) Γ s (m.tilted fun x => -U x) :=
    prd (quad_of_sys Y) T.base T.smooth T.grad T.pU T.iU (scs T) θ'0 iV
  have pp := P.prob
  have mV := (Vq_cont T.conf).measurable
  refine ⟨h₁, h10, fun h h0 h1 => ⟨(F h h0 h1).1, (F h h0 h1).2.1⟩, fun f hf φ t e =>
    ⟨?_, fun h3 h2 z => noiseTerm_symm N (Vq_nonneg T.conf) t.1 z (h3 z.1) (h2 z.1)⟩⟩
  have mf : Measurable f := by
    have := hf.1.1.continuous.measurable.comp (measurable_prodMk_right (y := (0 : E)))
    exact this
  have ef : ∫ z : E × E, f z.1 ∂(m.tilted fun x => -U x).prod (stdGaussian E) = ∫ x, f x ∂m.tilted fun x => -U x := by
    rw [integral_fun_fst (μ := m.tilted fun x => -U x) (ν := stdGaussian E) f]; simp
  rw [← ef] at e
  obtain ⟨D, D0, hD⟩ := bias_every Y P N (min_le_right _ _) θ0 A0 hf t e
  rw [ef] at hD
  refine ⟨D, D0, fun h h0 h1 μ hμ sμ => ?_⟩
  obtain ⟨bμ, μ', hμ', sμ', bμ', eq⟩ := (F h h0 h1).2.2 μ hμ sμ
  have i1 : Integrable (fun z : E × E => f z.1) μ := slow_int (mf.comp measurable_fst) mV hf.1.slow' θ0
    ENNReal.ofReal_ne_top bμ
  have i2 : Integrable (fun z : E × E => f z.1) μ' := slow_int (mf.comp measurable_fst) mV hf.1.slow' θ0
    ENNReal.ofReal_ne_top bμ'
  have pf : ∀ g ∈ Γ, ∀ x, f (x + g) = f x := fun g hg x => by simpa using hf.2 g hg (x, 0)
  have : ∫ z, f z.1 ∂μ = ∫ z, f z.1 ∂μ' := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part i1, integral_eq_lintegral_pos_part_sub_lintegral_neg_part i2]
    rw [eq (fun x => ENNReal.ofReal (f x)) (by fun_prop) fun g hg x => by simp only [pf g hg x],
      eq (fun x => ENNReal.ofReal (-f x)) (by fun_prop) fun g hg x => by simp only [pf g hg x]]
  refine ⟨i1, ?_⟩
  rw [this]
  exact hD h h0 (h1.trans h11) μ' hμ' sμ' bμ'

/-- **The bias for every solution of the Poisson equation**, for a target as in `Good`. -/
theorem every {N : E × E → ℝ} (G : Good N Γ r m U s γ) (B : BatchP Γ n Sh ν Kh M h₀ R) :
    ∃ h₁, 0 < h₁ ∧ (∀ h, 0 < h → h ≤ h₁ → One Γ (Pk s n ν Kh γ h)) ∧
      ∀ f : E → ℝ, Test N Γ (fun z : E × E => f z.1) → ∀ φ, Test N Γ φ →
        (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂m.tilted fun x => -U x) →
        Order2 Γ (m.tilted fun x => -U x) (Pk s n ν Kh γ) h₁ f
          (-∫ z, T0 s γ φ z ∂(m.tilted fun x => -U x).prod (stdGaussian E) -
              ∫ z, noiseTerm s n Sh ν φ z ∂(m.tilted fun x => -U x).prod (stdGaussian E)) ∧
          ((∀ x a b c : E, ∑ i, ν.real {i} * (⟪n i x, a⟫ * ⟪n i x, b⟫ * ⟪n i x, c⟫) = 0) →
            (∀ x a b w : E, ∑ i, ν.real {i} * (⟪Sh i x w, a⟫ * ⟪n i x, b⟫) = 0) →
            ∀ z, noiseTerm s n Sh ν φ z = 1 / 4 * fderiv ℝ φ z (0, ∑ i, ν.real {i} • Sh i z.1 (s z.1))) := by
  obtain ⟨g, W, S, a, κ, K, L, C, c, T, hc, q1, q2⟩ := G
  obtain ⟨h₁, h10, F1, F2⟩ := everyS T B
  have e : ∀ h, 0 < h → h ≤ min h₁ h₀ → Pk s n ν (small h₀ Kh) γ h = Pk s n ν Kh γ h := fun h k1 k2 => by
    have : kF s n (small h₀ Kh) h = kF s n Kh h := by unfold kF; rw [small_eq k1 (k2.trans (min_le_right _ _))]
    unfold Pk kK; rw [this]
  refine ⟨min h₁ h₀, lt_min h10 B.h0, fun h k1 k2 => ?_, fun f hf φ t q => ?_⟩
  · have := F1 h k1 (k2.trans (min_le_left _ _))
    rwa [e h k1 k2] at this
  · obtain ⟨⟨D, D0, hD⟩, v⟩ := F2 f (test_swap hc q2 hf) φ (test_swap hc q2 t) q
    refine ⟨⟨D, D0, fun h k1 k2 => ?_⟩, v⟩
    have := hD h k1 (k2.trans (min_le_left _ _))
    rwa [e h k1 k2] at this

/-- **The theorem** for a target as in `Good`. -/
theorem statement {N : E × E → ℝ} (G : Good N Γ r m U s γ) (B : BatchP Γ n Sh ν Kh M h₀ R) :
    Statement N Γ (m.tilted fun x => -U x) s n Sh ν Kh γ := by
  have pp : IsProbabilityMeasure (m.tilted fun x => -U x) := by
    obtain ⟨g', W, S, a, κ, K, L, C, c, T, -, -, -⟩ := G
    obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
    obtain ⟨θ, θ0, iV⟩ := T.iV
    exact (prd (quad_of_sys Y) T.base T.smooth T.grad T.pU T.iU (scs T) θ0 iV).prob
  obtain ⟨h₁, h10, A1, A2⟩ := every G B
  obtain ⟨h₂, h20, B1, B2⟩ := every G (batch0 Γ)
  have h0 : 0 < min h₁ h₂ := lt_min h10 h20
  refine ⟨min h₁ h₂, h0, fun h k1 k2 => ⟨A1 h k1 (k2.trans (min_le_left _ _)), B1 h k1 (k2.trans (min_le_right _ _))⟩,
    fun f hf => ?_⟩
  -- the coefficient of the full-gradient chain for every solution
  have full : ∀ φ, Test N Γ φ → (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂m.tilted fun x => -U x) →
      Order2 Γ (m.tilted fun x => -U x) (fullG s γ) (min h₁ h₂) f
        (-∫ z, T0 s γ φ z ∂(m.tilted fun x => -U x).prod (stdGaussian E)) := fun φ t q => by
    have := (B2 f hf φ t q).1
    simp only [FullGradient.noiseTerm_zero, integral_zero, sub_zero] at this
    exact this.mono (min_le_right _ _)
  obtain ⟨φ₀, t₀, q₀⟩ := G.solvable _ hf
  have ef : ∫ z : E × E, f z.1 ∂(m.tilted fun x => -U x).prod (stdGaussian E) = ∫ x, f x ∂m.tilted fun x => -U x := by
    rw [integral_fun_fst (μ := m.tilted fun x => -U x) (ν := stdGaussian E) f]; simp
  rw [ef] at q₀
  refine ⟨⟨φ₀, t₀, q₀⟩, _, full φ₀ t₀ q₀, fun φ t q => ?_⟩
  have u := Order2.unique h0 (fun h k1 k2 => (B1 h k1 (k2.trans (min_le_right _ _))).1) (full φ₀ t₀ q₀) (full φ t q)
  obtain ⟨o, v⟩ := A2 f hf φ t q
  refine ⟨u, ?_, v⟩
  rw [u]
  exact o.mono (min_le_left _ _)

/-- **The mini-batch bias on the whole space**, with one `φ` for both chains. -/
theorem space (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫)
    (hs : Force s S) {α ζ : ℝ} (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ)
    (B : BatchP ({0} : Set E) n Sh ν Kh M h₀ R) :
    Statement (fun z : E × E => ‖z‖ ^ 2) {0} (volume.tilted fun x => -U x) s n Sh ν Kh γ := by
  obtain ⟨c, G⟩ := good_space hγ hU gr hs α0 inw
  have := statement G B
  rwa [tilt_const] at this

/-- **The mini-batch bias on a torus**, with one `φ` for both chains. -/
theorem torus {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U) (hs : ContDiff ℝ ∞ s)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (pU : ∀ g ∈ lat b, ∀ x, U (x + g) = U x) (B : BatchP (lat b) n Sh ν Kh M h₀ R) :
    Statement (fun z : E × E => ‖z.2‖ ^ 2) (lat b) ((volume.restrict (ZSpan.fundamentalDomain b)).tilted fun x => -U x) s n
      Sh ν Kh γ :=
  statement (good_torus b hγ hU hs gr pU) B

end main

end core

/-! ### The algorithm, bounded scores and logistic regression -/

section final

open CutSharp AlgoTwo BatchVar ChainBounds
open LogisticBias (err)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]

/-- **The bias of the algorithm on the whole space**, with one `φ` for the algorithm and the full-gradient chain. `ξ i x` is the
error of the `i`-th score at `x` and `κ` the cut. By `CutSharp.algo2_step` the chain is the algorithm. -/
theorem algo2 {w : ι → ℝ} {ξ : ι → E → E} {U : E → ℝ} {s : E → E} {S : ℕ → ℝ} {γ α ζ κ : ℝ} (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫)
    (hs : Force s S) (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J)
    (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, w i • ξ i x = 0)
    [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))}
    [IsProbabilityMeasure ν] (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    Statement (fun z : E × E => ‖z‖ ^ 2) {0} (volume.tilted fun x => -U x) s (fun b x => nv (av fun i => ξ i x) b)
      (fun (b : (J → ι) × (J → ι)) x => (1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2)) ν
      (Kx κ fun a x => Rb (fun i => ξ i x) 1 a) γ := by
  obtain ⟨M, h₀, R, B⟩ := batch_ok (Γ := ({0} : Set E)) (S := fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a)
      (v := fun a x => av (fun i => ξ i x) a)
    (fun x => half_batch (h := 1) w0 w1 (m0 x) hN) κ0 (fun a => bd_av hξ a) (fun a => bd_Rb hξ a)
    (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero])
        (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) hν
  exact space hγ hU gr hs α0 inw B

/-- **Bounded per-datum scores and a Gaussian prior**, with one `φ` for the algorithm and the full-gradient chain. -/
theorem bounded_scores [Nonempty ι] {l : ι → E → ℝ} {r : ι → E → E} (hl : ∀ i, ContDiff ℝ ∞ (l i)) (hr : ∀ i, BD (r i))
    (gr : ∀ i x w, fderiv ℝ (l i) x w = -⟪r i x, w⟫) {lam γ κ : ℝ} (l0 : 0 < lam) (hγ : 0 < γ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J)
    [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] :
    ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧
      (∀ b, ν.real {b} = pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b) ∧
      Statement (fun z : E × E => ‖z‖ ^ 2) {0} (volume.tilted fun x => -(∑ i, l i x + lam / 2 * ‖x‖ ^ 2))
        (LogisticBias.full r lam)
        (fun b x => nv (av fun i => err r i x) b)
        (fun (b : (J → ι) × (J → ι)) x => (1 / 2 : ℝ) • (Rb (fun i => err r i x) 1 b.1 + Rb (fun i => err r i x) 1 b.2)) ν
        (Kx κ fun a x => Rb (fun i => err r i x) 1 a) γ := by
  have N0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have w0 : ∀ _ : ι, 0 ≤ (Fintype.card ι : ℝ)⁻¹ := fun _ => by positivity
  have w1 : ∑ _ : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by simp [N0]
  have bP : BD fun x => ∑ i, r i x := BD.sum fun i _ => hr i
  have bξ : ∀ i, BD (err r i) := fun i => ((hr i).smul _).sub bP
  obtain ⟨S, hS⟩ := LogisticBias.force bP lam
  obtain ⟨ζ, hζ⟩ := LogisticBias.inward bP l0
  have pp0 : ∀ b : (J → ι) × (J → ι), 0 ≤ pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b := fun b =>
    mul_nonneg (prod_nonneg fun j _ => w0 (b.1 j)) (prod_nonneg fun j _ => w0 (b.2 j))
  have pr1 : ∑ β : J → ι, pr (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) β = 1 := pr_sum w1
  have pp1 : ∑ b : (J → ι) × (J → ι), pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b = 1 := by
    simp only [pp, Fintype.sum_prod_type, ← mul_sum, pr1, mul_one]
  obtain ⟨ν, hν, h⟩ := law_batch pp0 pp1
  refine ⟨ν, hν, h, ?_⟩
  refine algo2 (U := fun x => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) hγ ?_ ?_ hS (half_pos l0) hζ κ0 hN w0 w1 bξ (fun x => ?_) h
  · exact (ContDiff.sum fun i _ => hl i).add (contDiff_const.mul (contDiff_norm_sq ℝ))
  · intro x w
    have a : HasFDerivAt (fun x => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) (∑ i, fderiv ℝ (l i) x + (lam / 2) • (2 • innerSL ℝ x)) x :=
      (HasFDerivAt.fun_sum fun i _ => ((hl i).differentiable (by simp) x).hasFDerivAt).add
        ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (lam / 2))
    rw [a.fderiv]
    simp only [add_apply, _root_.sum_apply, Finset.sum_apply, gr, smul_apply, innerSL_apply_apply, LogisticBias.full,
      inner_sub_left,
      sum_inner, inner_smul_left]
    simp only [sum_neg_distrib, smul_eq_mul, nsmul_eq_mul, conj_trivial]
    push_cast; ring
  · simp only [err, ← smul_sum, smul_sub, sum_sub_distrib, sum_const, card_univ]
    rw [smul_smul, inv_mul_cancel₀ N0, one_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ N0, one_smul, sub_self]

/-- **Logistic regression with a Gaussian prior**, with one `φ` for the algorithm and the full-gradient chain. By
`LogisticBias.logistic_step` the chain is the algorithm with the batch estimates of the full score. -/
theorem logistic [Nonempty ι] (a : ι → E) (y : ι → ℝ) {lam γ κ : ℝ} (l0 : 0 < lam) (hγ : 0 < γ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J)
    [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] :
    ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧
      (∀ b, ν.real {b} = pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b) ∧
      Statement (fun z : E × E => ‖z‖ ^ 2) {0}
        (volume.tilted fun x => -(∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2))
        (LogisticBias.full (fun i => LogisticBias.score (a i) (y i)) lam)
        (fun b x => nv (av fun i => err (fun i => LogisticBias.score (a i) (y i)) i x) b)
        (fun (b : (J → ι) × (J → ι)) x => (1 / 2 : ℝ) • (Rb (fun i => err (fun i => LogisticBias.score (a i) (y i)) i x) 1 b.1 +
          Rb (fun i => err (fun i => LogisticBias.score (a i) (y i)) i x) 1 b.2)) ν
        (Kx κ fun b x => Rb (fun i => err (fun i => LogisticBias.score (a i) (y i)) i x) 1 b) γ :=
  bounded_scores (l := fun i => LogisticBias.loss (a i) (y i)) (fun i => LogisticBias.loss_smooth _ _)
    (fun i => LogisticBias.score_bd _ _) (fun i => LogisticBias.loss_grad _ _) l0 hγ κ0 hN

end final

end RTS.NfxBias
