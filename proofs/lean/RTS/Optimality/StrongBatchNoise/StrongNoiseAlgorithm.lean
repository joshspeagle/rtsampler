import RTS.Optimality.StrongBatchNoise.StrongNoiseAverages
import RTS.Optimality.StrongBatchNoise.StrongNoiseBatches
import RTS.Accuracy.ErrorOfAverages.AlgorithmAverages

/-!
# Averages of Algorithm 2 with score noise of order `h ^ (-1/2)` (paper: `thm:strong-general`)

At the step `h` the score computed from the data point `i` is `s x + loud J γn ξ h i x`, where the error is `√(2 B γn / h) ξ i x` with
the batch size `B = 2 |J|` and `∑ w i ξ i ξ iᵀ = I`. The noise of the batches then acts as the friction `γn`, and the limit has the
friction `γ = γr + γn` with the refresh friction `γr ≥ 0`. `StrongRun` is the statement for stationary laws and for runs, and `algo` is
the theorem.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.StrnAlgo

open StepExpansion StepBias ChainStep StepSplitting ChainGenerator ChainBounds MinibatchBias MinibatchTheorem MinibatchInstances
  ExplGrad TavgAlgo CutSharp BatchVar GrowData GrowKernel GrowRuns GrowBatch GrowScores StrnBatch StrnSpace
open ExplThird (tri)
open ReversibleChain (Chain)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]

variable (J) in
/-- **The errors of the scores** at the step `h`: their size is `√(2 B γn / h)` with the batch size `B = 2 |J|`. -/
noncomputable def loud (γn : ℝ) (ξ : ι → E → E) (h : ℝ) (i : ι) (x : E) : E := √(2 * (2 * Fintype.card J) * γn / h) • ξ i x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq J] [Fintype ι] [MeasurableSpace (J → ι)] in
theorem loud_eq {γn : ℝ} (g : 0 < γn) (ξ : ι → E → E) (h : ℝ) :
    loud J γn ξ h = big √(2 * (2 * Fintype.card J) * γn) ξ h := by
  funext i x; rw [loud, big, sqrt_div (by positivity)]

/-- **The statement for the algorithm.** `f` is a test function of the position with polynomial growth, `φ` a solution of the Poisson
equation of the Langevin dynamics with the friction `γr + γn`, and `j` is the order of the error in powers of `√h`. -/
def StrongRun (ν : Measure ((J → ι) × (J → ι))) (κ γr γn : ℝ) (s : E → E) (ξ : ι → E → E) (pr : Measure E) (j : ℕ) : Prop :=
  ∀ f : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1) →
    ∀ (p : ℕ) (A : ℝ), (∀ x, |f x| ≤ A * (1 + ‖x‖ ^ 2) ^ p) →
    (∃ φ, Test (fun z : E × E => ‖z‖ ^ 2) {0} φ ∧ ∀ z, gen s (γr + γn) φ z = f z.1 - ∫ x, f x ∂pr) ∧
    ∀ φ, Test (fun z : E × E => ‖z‖ ^ 2) {0} φ → (∀ z, gen s (γr + γn) φ z = f z.1 - ∫ x, f x ∂pr) → ∀ θ, 0 < θ →
      ∃ h₂, 0 < h₂ ∧ h₂ ≤ 1 ∧ ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ →
      (∀ μ : Measure (E × E), IsProbabilityMeasure μ →
        Stat {0} (Pk s (nB (J := J) (loud J γn ξ h)) ν (KB κ fun _ => loud J γn ξ h) γr h) μ →
        Integrable (fun z => f z.1) μ ∧ |∫ z, f z.1 ∂μ - ∫ x, f x ∂pr| ≤ C * √h ^ j) ∧
      ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (z₀ : E × E)
        (u : ℕ → Ω → ((J → ι) × (J → ι)) × E) (z : ℕ → Ω → E × E),
        Run Q ℱ (fun i y => s y + loud J γn ξ h i y) ν h γr κ (dirac z₀) u z → ∀ k : ℕ, 0 < k →
        MemLp (fun o => (∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂pr) 2 Q ∧
        √(∫ o, ((∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂pr) ^ 2 ∂Q) ≤
          √(2 * (γr + γn) * (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) / (k * h)) +
            C * exp (θ * ‖z₀‖ ^ 2) * (1 / (k * h) + √h ^ j)

variable {s : E → E} {ξ : ι → E → E}

omit [MeasurableSpace (J → ι)] in
/-- One step is measurable for continuous scores. -/
theorem msr_cont {ζ : ι → E → E} (hs : Continuous s) (hζ : ∀ i, Continuous (ζ i)) (κ h : ℝ) :
    Msr s (nB (J := J) ζ) (KB κ (fun _ => ζ) h) where
  s := hs.measurable
  n := fun b => by
    have a : ∀ a : J → ι, Continuous fun y => av (fun i => ζ i y) a := fun a =>
      (continuous_finsetSum _ fun j _ => hζ (a j)).const_smul _
    exact (((a b.1).add (a b.2)).const_smul (1 / 2 : ℝ)).measurable
  K := fun b => by
    have c : Continuous (KB κ (fun _ => ζ) h b) := Kx_cont (fun a => Rb_cont hζ a) fun a y => Rb_sy
    exact ((c.comp continuous_fst).clm_apply continuous_snd).measurable

variable [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
  {κ γr γn : ℝ} {j : ℕ}

omit [IsProbabilityMeasure ν] [MeasurableSingletonClass ((J → ι) × (J → ι))] in
/-- **The batch** of two halves of independent draws from the errors `ξ i` satisfies the conditions of the bias theorem, and its mean
error has the covariance `I / B` with `B = 2 |J|`. -/
theorem batch {w : ι → ℝ} (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i))
    (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (iso : ∀ x e, ∑ i, w i • ⟪ξ i x, e⟫ • ξ i x = e) (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    ∃ M h₀ R, BatchP ({0} : Set E) (nB (J := J) ξ) (SB ξ) ν (KB κ fun _ => ξ) M h₀ R ∧
      ∀ x e, ∑ b, ν.real {b} • ⟪nB (J := J) ξ b x, e⟫ • nB ξ b x = (1 / (2 * Fintype.card J) : ℝ) • e := by
  obtain ⟨M, h₀, R, B⟩ := batch_ok (Γ := ({0} : Set E)) (S := fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a)
      (v := fun a x => av (fun i => ξ i x) a)
    (fun x => half_batch (h := 1) w0 w1 (m0 x) hN) κ0 (fun a => bd_av hξ a) (fun a => bd_Rb hξ a)
    (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero])
        (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) hν
  refine ⟨M, h₀, R, B, fun x e => ?_⟩
  simp only [hν]
  refine iso_batch w1 (m0 x) hN (iso x) (fun e => ?_) e
  have := B.cov x e
  simp only [hν] at this
  exact this

/-- **The theorem for the algorithm** on the whole space, with the hypotheses of `NfxBias.algo2` and the covariance `I` of the errors
`ξ i x` at every `x`. The refresh friction may be zero. The order is `j = 1`, and `j = 2` if the third moments vanish. -/
theorem algo {w : ι → ℝ} {U : E → ℝ} {S : ℕ → ℝ} {α ζ : ℝ} (g1 : 0 ≤ γr) (g2 : 0 < γn) (hU : ContDiff ℝ ∞ U)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, w i • ξ i x = 0)
    (iso : ∀ x e, ∑ i, w i • ⟪ξ i x, e⟫ • ξ i x = e) (hν : ∀ b, ν.real {b} = pp (pr w) b)
    (hj : j = 1 ∨ j = 2 ∧ ∀ x e u, tri w (fun i => ξ i x) e u = 0) :
    StrongRun.{w} (J := J) ν κ γr γn s ξ (volume.tilted fun x => -U x) j := by
  obtain ⟨M, h₀, R, B, ib⟩ := batch (J := J) κ0 hN w0 w1 hξ m0 iso hν
  have N0 : (0 : ℝ) < Fintype.card J := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this
  obtain ⟨c, hc⟩ : ∃ c, c = √(2 * (2 * Fintype.card J) * γn) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have c2 : c ^ 2 * (1 / (2 * Fintype.card J)) / 2 = γn := by rw [hc, sq_sqrt (by positivity)]; field_simp
  have O : Order (nB (J := J) ξ) (SB ξ) ν j := by
    rcases hj with h | ⟨h, t⟩
    · exact .inl h
    · refine .inr ⟨h, fun x a b d => ?_, fun x a b e => ?_⟩
      · simp only [hν]; exact third_batch w1 (m0 x) (by omega) (t x) a b d
      · simp only [hν]; exact third_est w1 (m0 x) hN (t x) a b e
  obtain ⟨d, G⟩ := good_space (γ := γr + c ^ 2 * (1 / (2 * Fintype.card J)) / 2) (by rw [c2]; positivity) hU gr hs α0 inw
  have T := StrnSpace.strong.{w} (fun z => by positivity) G B ib (by positivity) g1 c0 O
  rw [tilt_const, c2] at T
  intro f hf p A hA
  have A0 : 0 ≤ A := by have := (abs_nonneg _).trans (hA 0); simpa using this
  obtain ⟨T1, T2⟩ := T f hf p A fun z => (hA z.1).trans (by gcongr; exact pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le z) 2)
  refine ⟨T1, fun φ t e θ θ0 => ?_⟩
  obtain ⟨e₂, e20, e21, C, C0, H⟩ := T2 φ t e θ θ0
  refine ⟨e₂ ^ 2, by positivity, pow_le_one₀ e20.le e21, C, C0, fun h k0 k1 => ?_⟩
  have s0 : 0 < √h := sqrt_pos.mpr k0
  have s1 : √h ≤ e₂ := by rw [← sqrt_sq e20.le]; exact sqrt_le_sqrt k1
  have q : √h ^ 2 = h := sq_sqrt k0.le
  obtain ⟨H1, H2⟩ := H √h s0 s1
  have ek : Pk s (nB (J := J) (loud J γn ξ h)) ν (KB κ fun _ => loud J γn ξ h) γr h = StrnExpand.Sk s (nB ξ) ν (KB κ fun _ => ξ) c γr √h := by
    rw [loud_eq g2, ← hc, Pk_big k0]
  refine ⟨fun μ hμ sμ => H1 μ hμ (ek ▸ sμ), fun {Ω m0} Q _ ℱ z₀ u z hR k hk => ?_⟩
  have cl : ∀ i, Continuous (loud J γn ξ h i) := fun i => (hξ i).1.continuous.const_smul _
  have ch := hR.chain hN (msr_cont hs.smooth.continuous cl κ h)
  rw [ek] at ch
  have := H2 Q ℱ z (dirac z₀) ch (exp (θ * ‖z₀‖ ^ 2)) (one_le_exp (by positivity))
    (le_of_eq (by rw [lintegral_dirac' _ (by fun_prop)])) k hk
  rwa [q] at this

end RTS.StrnAlgo
