import RTS.Directional.MiniBatchBias.LogisticRegressionBias

/-!
# One solution of the Poisson equation for both chains (paper: `thm:minibatch`)

`Statement` is the theorem of the paper in one piece. For every small step the mini-batch chain and the full-gradient chain have
one stationary law each, the Poisson equation `gen φ = f - E f` has a solution, the full-gradient chain has a bias coefficient
`b₀`, and for EVERY solution `φ` one has `b₀ = -E T₀ φ` and the coefficient of the mini-batch chain is `b₀ - E (noise term) φ`.
`space` proves it for a target on the whole space, `algo2` for the algorithm with two halves and a cut. In the full-gradient chain
one batch has no noise and no damping (`batch0`, `noiseTerm_zero`).
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.NfxBias

section core

open StepLyap ChainLyap ChainStep StepSplitting SplitStep KineticRefresh StepExpansion StepBias ChainDecay ChainBounds
  ChainPoisson ChainGenerator Schedules StationaryLaw TargetLaw BiasFormula MinibatchBias DerivNorm MinibatchTheorem
  MinibatchInstances
open CutSharp (BatchP small small_eq)

section state

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {β : Type*} [Fintype β] [MeasurableSpace β]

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
    (fun _ _ _ => 1) (fun _ => 0) 1 0 where
  h0 := one_pos
  R0 := le_rfl
  sn := fun _ => contDiff_const
  sS := fun _ => contDiff_const
  dn := fun _ k x => by simp [show (fun _ : E => (0 : E)) = 0 from rfl]
  dS := fun _ k x => by simp [show (fun _ : E => (0 : E →L[ℝ] E)) = 0 from rfl]
  pn := fun _ _ _ _ => rfl
  pS := fun _ _ _ _ => rfl
  pK := fun _ _ _ _ _ _ _ => rfl
  mean := fun _ => by simp
  cov := fun _ _ => by simp
  damp := fun h _ _ _ _ => by simp
  lipK := fun h _ _ _ x y => by simp

theorem noiseTerm_zero (s : E → E) (φ : E × E → ℝ) (z : E × E) :
    noiseTerm s (fun (_ : Unit) (_ : E) => (0 : E)) (fun _ _ => 0) (dirac ()) φ z = 0 := by
  have z0 : ∀ ψ : E × E → ℝ, along (BiasTerm.nf (fun (_ : Unit) (_ : E) => (0 : E)) ()) ψ = fun _ => 0 := fun ψ => by
    funext y
    simp only [along, BiasTerm.nf]
    exact map_zero _
  have e : ((0 : E), (0 : E)) = 0 := rfl
  simp [noiseTerm, z0, e]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSingletonClass β] {r : E → E}
  {m : Measure E} {U : E → ℝ} {s g : E → E} {W : E → ℝ} {S : ℕ → ℝ} {a κ K L C : ℝ} [IsProbabilityMeasure ν]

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
    simp only [noiseTerm_zero, integral_zero, sub_zero] at this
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

end main

end core

/-! ### The algorithm -/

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
  obtain ⟨M, h₀, R, B⟩ := algo2_batch ({0} : Set E) κ0 hN w0 w1 hξ m0
    (fun i g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) hν
  exact space hγ hU gr hs α0 inw B

end final

end RTS.NfxBias
