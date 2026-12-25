import RTS.Optimality.PositionCovariance.PositionCovAverages
import RTS.Optimality.StrongBatchNoise.StrongNoiseAlgorithm

/-!
# Algorithm 2 when the covariance of the score errors depends on the position (paper: `thm:strong-general`)

At the step `h` the score computed from the data point `i` is `s x + loud J γn ξ h i x`, where the error is `√(2 B γn / h) ξ i x` with the
batch size `B = 2 |J|`. The covariance `Σ(x) = ∑ w i ξ i(x) ξ i(x)ᵀ` (`cov`) may depend on the position and on the direction. The noise of the
batches acts as the friction matrix `γn Σ(x)`, and the limit has the friction matrix `G = γr + γn Σ` (`fric`), which is assumed to be uniformly
positive. `StrongRunM` is the statement for stationary laws and for runs, and `algo` is the theorem. The Poisson equation for `G` is the
hypothesis `FricDefs.Solv`. `CovaMain` proves it and states the theorem without it.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.CovaAlgo

open StepExpansion StepBias ChainStep StepSplitting ChainGenerator ChainBounds MinibatchBias MinibatchTheorem MinibatchInstances
  ExplGrad TavgAlgo CutSharp BatchVar GrowData GrowKernel GrowRuns GrowBatch GrowScores StrnBatch StrnSpace StrnAlgo DuoMatrix
  CovaStep CovaKit
open ExplThird (tri halves_mean)
open ReversibleChain (Chain)
open FricDefs (Solv)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]

/-- **The covariance `Σ(x)`** of the errors `ξ i x` with the probabilities `w i`. -/
noncomputable def cov (w : ι → ℝ) (ξ : ι → E → E) (x : E) : E →L[ℝ] E := BatchVar.Cv w fun i => ξ i x

/-- **The friction matrix** `γr + γn Σ(x)`. -/
noncomputable def fric (w : ι → ℝ) (ξ : ι → E → E) (γr γn : ℝ) (x : E) : E →L[ℝ] E :=
  γr • ContinuousLinearMap.id ℝ E + γn • cov w ξ x

theorem cov_apply (w : ι → ℝ) (ξ : ι → E → E) (x a : E) : cov w ξ x a = ∑ i, w i • ⟪ξ i x, a⟫ • ξ i x := Cv_apply _

theorem fric_apply (w : ι → ℝ) (ξ : ι → E → E) (γr γn : ℝ) (x a : E) :
    fric w ξ γr γn x a = γr • a + γn • ∑ i, w i • ⟪ξ i x, a⟫ • ξ i x := by simp [fric, cov_apply]

/-- The quadratic form of the covariance. -/
theorem cov_quad (w : ι → ℝ) (ξ : ι → E → E) (x a : E) : ⟪a, cov w ξ x a⟫ = ∑ i, w i * ⟪ξ i x, a⟫ ^ 2 := by
  rw [cov_apply, inner_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, inner_smul_right, real_inner_comm a (ξ i x)]; ring

/-- With a refresh friction `γr` the friction matrix is at least `γr`, for all errors. -/
theorem low_refresh {w : ι → ℝ} {ξ : ι → E → E} {γr γn : ℝ} (w0 : ∀ i, 0 ≤ w i) (g2 : 0 ≤ γn) (x a : E) :
    γr * ‖a‖ ^ 2 ≤ ⟪a, fric w ξ γr γn x a⟫ := by
  have e : fric w ξ γr γn x a = γr • a + γn • cov w ξ x a := by rw [fric_apply, cov_apply]
  rw [e, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, cov_quad]
  have : 0 ≤ ∑ i, w i * ⟪ξ i x, a⟫ ^ 2 := sum_nonneg fun i _ => mul_nonneg (w0 i) (sq_nonneg _)
  nlinarith [mul_nonneg g2 this]

/-- The covariance is symmetric. -/
theorem cov_symm (w : ι → ℝ) (ξ : ι → E → E) (x a b : E) : ⟪a, cov w ξ x b⟫ = ⟪b, cov w ξ x a⟫ := by
  rw [cov_apply, cov_apply, inner_sum, inner_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [inner_smul_right]
  rw [real_inner_comm a (ξ i x), real_inner_comm b (ξ i x)]; ring

/-- The covariance is smooth and bounded with all derivatives if the errors are. -/
theorem bd_cov {w : ι → ℝ} {ξ : ι → E → E} (hξ : ∀ i, BD (ξ i)) : BD (cov w ξ) := by
  have q : ∀ i, BD fun x => (innerSL ℝ (ξ i x)).smulRight (ξ i x) := fun i =>
    ((hξ i).clm (innerSL ℝ)).bil (hξ i) (StrongDual.smulRightL ℝ E E)
  exact BD.sum fun i _ => (q i).smul (w i)

omit [DecidableEq J] in
/-- **The covariance of the mean error of a batch** of `B = 2 |J|` draws is `Σ / B`. -/
theorem cov_batch [DecidableEq J] {w : ι → ℝ} {ζ : ι → E} (w1 : ∑ i, w i = 1) (m0 : ∑ i, w i • ζ i = 0) (hN : 2 ≤ Fintype.card J)
    (cv : ∀ e : E, ∑ b : (J → ι) × (J → ι), pp (pr w) b • ((1 / 2 : ℝ) • (Rb ζ 1 b.1 + Rb ζ 1 b.2)) e =
      ∑ b : (J → ι) × (J → ι), pp (pr w) b • ⟪CutSharp.nv (av ζ) b, e⟫ • CutSharp.nv (av ζ) b) (e : E) :
    ∑ b : (J → ι) × (J → ι), pp (pr w) b • ⟪CutSharp.nv (av ζ) b, e⟫ • CutSharp.nv (av ζ) b =
      (1 / (2 * Fintype.card J) : ℝ) • BatchVar.Cv w ζ e := by
  rw [← cv]
  refine ext_inner_right ℝ fun u => ?_
  rw [sum_inner]
  simp only [real_inner_smul_left]
  rw [halves_mean w1 m0 hN e u]; ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (J → ι)]

/-- **The statement for the algorithm** with the friction matrix `G`. `f` is a test function of the position with polynomial growth, `φ` a
solution of the Poisson equation `genM s G φ = f - ∫ f`, and `j` is the order of the error in powers of `√h`. -/
def StrongRunM (ν : Measure ((J → ι) × (J → ι))) (κ γr γn : ℝ) (s : E → E) (ξ : ι → E → E) (G : E → E →L[ℝ] E) (pr : Measure E)
    (j : ℕ) : Prop :=
  ∀ f : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1) →
    ∀ (p : ℕ) (A : ℝ), (∀ x, |f x| ≤ A * (1 + ‖x‖ ^ 2) ^ p) →
    (∃ φ, Test (fun z : E × E => ‖z‖ ^ 2) {0} φ ∧ ∀ z, genM s G φ z = f z.1 - ∫ x, f x ∂pr) ∧
    ∀ φ, Test (fun z : E × E => ‖z‖ ^ 2) {0} φ → (∀ z, genM s G φ z = f z.1 - ∫ x, f x ∂pr) → ∀ θ, 0 < θ →
      ∃ h₂, 0 < h₂ ∧ h₂ ≤ 1 ∧ ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ →
      (∀ μ : Measure (E × E), IsProbabilityMeasure μ →
        Stat {0} (Pk s (nB (J := J) (loud J γn ξ h)) ν (KB κ fun _ => loud J γn ξ h) γr h) μ →
        Integrable (fun z => f z.1) μ ∧ |∫ z, f z.1 ∂μ - ∫ x, f x ∂pr| ≤ C * √h ^ j) ∧
      ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (z₀ : E × E)
        (u : ℕ → Ω → ((J → ι) × (J → ι)) × E) (z : ℕ → Ω → E × E),
        Run Q ℱ (fun i y => s y + loud J γn ξ h i y) ν h γr κ (dirac z₀) u z → ∀ k : ℕ, 0 < k →
        MemLp (fun o => (∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂pr) 2 Q ∧
        √(∫ o, ((∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂pr) ^ 2 ∂Q) ≤
          √(2 * (∫ z, ⟪gv φ z, G z.1 (gv φ z)⟫ ∂pr.prod (stdGaussian E)) / (k * h)) +
            C * exp (θ * ‖z₀‖ ^ 2) * (1 / (k * h) + √h ^ j)

variable {s : E → E} {ξ : ι → E → E} [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))}
  [IsProbabilityMeasure ν] {κ γr γn : ℝ} {j : ℕ}

omit [IsProbabilityMeasure ν] [MeasurableSingletonClass ((J → ι) × (J → ι))] in
/-- **The batch** of two halves of independent draws from the errors `ξ i` satisfies the conditions of the bias theorem, and its mean
error has the covariance `Σ(x) / B` with `B = 2 |J|`. -/
theorem batch {w : ι → ℝ} (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i))
    (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    ∃ M h₀ R, BatchP ({0} : Set E) (nB (J := J) ξ) (SB ξ) ν (KB κ fun _ => ξ) M h₀ R ∧
      ∀ x e, ∑ b, ν.real {b} • ⟪nB (J := J) ξ b x, e⟫ • nB ξ b x = ((1 / (2 * Fintype.card J) : ℝ) • cov w ξ x) e := by
  obtain ⟨M, h₀, R, B⟩ := batch_ok (Γ := ({0} : Set E)) (S := fun (a : J → ι) x => Rb (fun i => ξ i x) 1 a)
      (v := fun a x => av (fun i => ξ i x) a)
    (fun x => half_batch (h := 1) w0 w1 (m0 x) hN) κ0 (fun a => bd_av hξ a) (fun a => bd_Rb hξ a)
    (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero])
        (fun a g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) hν
  refine ⟨M, h₀, R, B, fun x e => ?_⟩
  simp only [hν]
  refine cov_batch w1 (m0 x) hN (fun e => ?_) e
  have := B.cov x e
  simp only [hν] at this
  exact this

/-- The number `c = √(2 B γn)` and the friction matrix of the chain. -/
theorem frc_eq (hN : 0 < Fintype.card J) (g2 : 0 < γn) (w : ι → ℝ) (ξ : ι → E → E) (γr : ℝ) :
    frc γr √(2 * (2 * Fintype.card J) * γn) (fun x => (1 / (2 * Fintype.card J) : ℝ) • cov w ξ x) = fric w ξ γr γn := by
  have N0 : (0 : ℝ) < Fintype.card J := by exact_mod_cast hN
  funext x
  rw [frc, fric, sq_sqrt (by positivity), smul_smul]
  congr 2
  field_simp

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (J → ι)] [DecidableEq J] [FiniteDimensional ℝ E] in
/-- A bound for the covariance of the mean error. -/
theorem cov_le (w : ι → ℝ) (hξ : ∀ i, BD (ξ i)) (b : ℝ) : ∃ Am, ∀ x, ‖b • cov w ξ x‖ ≤ Am := by
  obtain ⟨C, C0, hC⟩ := (bd_cov (w := w) hξ).bound
  refine ⟨|b| * C, fun x => ?_⟩
  rw [norm_smul, Real.norm_eq_abs]; gcongr; exact hC x

omit [IsProbabilityMeasure ν] [MeasurableSpace E] [BorelSpace E] in
/-- The order of the error. -/
theorem order {w : ι → ℝ} (hN : 2 ≤ Fintype.card J) (w1 : ∑ i, w i = 1) (m0 : ∀ x, ∑ i, w i • ξ i x = 0)
    (hν : ∀ b, ν.real {b} = pp (pr w) b) (hj : j = 1 ∨ j = 2 ∧ ∀ x e u, tri w (fun i => ξ i x) e u = 0) :
    Order (nB (J := J) ξ) (SB ξ) ν j := by
  rcases hj with h | ⟨h, t⟩
  · exact .inl h
  · refine .inr ⟨h, fun x a b d => ?_, fun x a b e => ?_⟩
    · simp only [hν]; exact third_batch w1 (m0 x) (by omega) (t x) a b d
    · simp only [hν]; exact third_est w1 (m0 x) hN (t x) a b e

/-- **The theorem for the algorithm** on the whole space, with the hypotheses of `StrnAlgo.algo`. In place of the covariance `I`, the friction
matrix `G(x) = γr + γn Σ(x)` is uniformly positive, and its Poisson equation has solutions of slow growth (`hS`). The refresh friction may be zero.
The order is `j = 1`, and `j = 2` if the third moments of the errors vanish. -/
theorem algo {w : ι → ℝ} {U : E → ℝ} {S : ℕ → ℝ} {α ζ g₀ : ℝ} (g1 : 0 ≤ γr) (g2 : 0 < γn) (hU : ContDiff ℝ ∞ U)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, w i • ξ i x = 0)
    (g0 : 0 < g₀) (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, fric w ξ γr γn x a⟫) (hν : ∀ b, ν.real {b} = pp (pr w) b)
    (hS : Solv s (fric w ξ γr γn) (volume.tilted fun x => -U x))
    (hj : j = 1 ∨ j = 2 ∧ ∀ x e u, tri w (fun i => ξ i x) e u = 0) :
    StrongRunM.{w} (J := J) ν κ γr γn s ξ (fric w ξ γr γn) (volume.tilted fun x => -U x) j := by
  obtain ⟨M, h₀, R, B, ib⟩ := batch (J := J) (κ := κ) κ0 hN w0 w1 hξ m0 hν
  have N0 : (0 : ℝ) < Fintype.card J := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this
  have fe := frc_eq (J := J) (by omega) g2 w ξ γr
  obtain ⟨c, hc⟩ : ∃ c, c = √(2 * (2 * Fintype.card J) * γn) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  rw [← hc] at fe
  obtain ⟨Am, hA⟩ := cov_le w hξ (1 / (2 * Fintype.card J) : ℝ)
  have T := CovaKit.strong.{w} hU gr hs α0 inw B ib hA g0 (by rw [fe]; exact lo) (by rw [fe]; exact hS) g1 c0
    (order hN w1 m0 hν hj)
  rw [fe] at T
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

end RTS.CovaAlgo
