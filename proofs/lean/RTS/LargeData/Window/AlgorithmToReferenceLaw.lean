import RTS.LargeData.Window.WindowDefs
import RTS.LargeData.Window.JoinCouplings
import RTS.LargeData.Window.ReferenceApproachesLaw
import RTS.LargeData.DataSets.DataToComparison

/-!
# The algorithm samples the stationary law of the reference chain (paper: `thm:large-data`)

`BigWin.rate` follows from two statements: the algorithm stays close to the reference chain for `T N` steps (`BigAlgo.path`), and the reference chain is close to its stationary law after `C log (1 / ε) N` steps
(`BigWinRef.ref_rate`). The first one is a coupling of the two runs by the same random numbers, the second one is a coupling of the reference run with the stationary law. `BigWinGlue.glue_far` joins them.

* `alg_meas`, `ref_meas`: one step is a measurable function of the state and of the random numbers.
* `ref_law`: the law of the reference run is a power of the kernel of `prop:gauss-rate`.
* `join`: the coupling of the algorithm with the stationary law.
* `win_of`: the conclusion `Win` from these two statements.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigWinOf

open BigDefs GrowRuns BigWin BigWinGlue BigWinRef BigWinRate BigDataBall BigDataCmp RandomStep
open ChainStep (mid)
open BatchVar (pr)
open CutSharp (pp)
open RateTransport (Cpl cpl_prob)
open NoiseLimit (Fin2)
open GsrMain (Pg)
open RateBatch (av_cont Rb_cont Kx_cont)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
variable {g : ι → E → E} {m q₀ : E} {H : E →L[ℝ] E} {κ l ς r h γ : ℝ}

/-- One step of the algorithm is a measurable function of the state and of the random numbers. -/
theorem alg_meas (hN : 2 ≤ Fintype.card J) (card0 : 0 < Fintype.card ι) (cg : ∀ i, Continuous (g i)) :
    Measurable fun q : (E × E) × (((J → ι) × (J → ι)) × E) => alg g h γ q.1 q.2 := by
  have cξ : ∀ i, Continuous (err g i) := err_cont cg
  have T : ∀ x, CutSharp.Half (pr (unif ι)) (fun β : J → ι => CutSharp.Rb (fun i => err g i x) 1 β) (BatchVar.av fun i => err g i x) 1 := fun x =>
    CutSharp.half_batch unif_nonneg (unif_sum card0) (err_mean card0 g x) hN
  rw [alg_F1 hN]
  exact RateKernel.Fs_meas (score_cont cg) (fun b => ((av_cont cξ b.1).add (av_cont cξ b.2)).const_smul (1 / 2 : ℝ))
    fun b => Kx_cont T (by norm_num) (fun a => Rb_cont cξ a) h b

/-- One step of the reference chain is a measurable function of the state and of the random numbers. -/
theorem ref_meas (hN : 2 ≤ Fintype.card J) : Measurable fun q : (E × E) × (((J → ι) × (J → ι)) × E) => ref g H m q₀ h γ q.1 q.2 := by
  rw [ref_F0 hN]
  exact RateKernel.Fs_meas ((((Fintype.card ι : ℝ) • H).continuous.comp (continuous_id.sub continuous_const)).neg) (fun _ => continuous_const) fun _ => continuous_const

variable {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] {μ : Measure (E × E)} [IsProbabilityMeasure μ]

/-- The law of the reference run is a power of the kernel of `prop:gauss-rate`. -/
theorem ref_law (hN : 2 ≤ Fintype.card J) (k : ℕ) : (paths μ ν).map (fun o => run (ref g H m q₀ h γ) o.1 o.2 k) =
    (Pg ν (fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) m h γ ^ k : Kernel _ _) ∘ₘ μ := law_run (ref_meas hN) μ k

/-- **The coupling of the algorithm with the stationary law**, from the distance of the two runs and from a coupling of the reference run with the stationary law. -/
theorem join (hN : 2 ≤ Fintype.card J) (card0 : 0 < Fintype.card ι) (cg : ∀ i, Continuous (g i)) {μs : Measure (E × E)} {ε N : ℝ} {k : ℕ}
    (h1 : (paths μ ν).real {o | ε / 2 ≤ √N * ‖(run (alg g h γ) o.1 o.2 k).1 - (run (ref g H m q₀ h γ) o.1 o.2 k).1‖} ≤ ε / 2)
    (h2 : ∃ Q ∈ Cpl μs ((Pg ν (fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) m h γ ^ k : Kernel _ _) ∘ₘ μ), Q.real {o | ε / 2 ≤ √N * ‖o.1.1 - o.2.1‖} ≤ ε / 2) :
    ∃ Q ∈ Cpl ((paths μ ν).map fun o => run (alg g h γ) o.1 o.2 k) μs, Q.real {o | ε ≤ √N * ‖o.1.1 - o.2.1‖} ≤ ε := by
  have ma := alg_meas (h := h) (γ := γ) hN card0 cg
  have mr := ref_meas (g := g) (H := H) (m := m) (q₀ := q₀) (h := h) (γ := γ) hN
  have ms : ∀ t : ℝ, MeasurableSet {o : (E × E) × (E × E) | t ≤ √N * ‖o.1.1 - o.2.1‖} := fun t =>
    measurableSet_le measurable_const (by fun_prop)
  obtain ⟨Q, hQ, far⟩ := h2
  rw [← ref_law hN] at hQ
  have pP : IsProbabilityMeasure ((paths μ ν).map fun o => run (alg g h γ) o.1 o.2 k) :=
    (isProbabilityMeasure_map_iff (GelRun.run_joint ma k).aemeasurable).mpr (by unfold paths; infer_instance)
  have mp : Measurable fun o : (E × E) × (ℕ → ((J → ι) × (J → ι)) × E) => (run (alg g h γ) o.1 o.2 k, run (ref g H m q₀ h γ) o.1 o.2 k) :=
    (GelRun.run_joint ma k).prodMk (GelRun.run_joint mr k)
  obtain ⟨R, hR, b⟩ := glue_far (runs_cpl ma mr μ k) (cpl_swap hQ) (ms ε) (ms (ε / 2)) (ms (ε / 2)) (fun x y z hx => by
    by_contra hh
    rw [not_or] at hh
    have a1 : √N * ‖x.1 - y.1‖ < ε / 2 := not_le.mp hh.1
    have a2 : √N * ‖y.1 - z.1‖ < ε / 2 := not_le.mp hh.2
    have a3 : ε ≤ √N * ‖x.1 - z.1‖ := hx
    have a4 : √N * ‖x.1 - z.1‖ ≤ √N * (‖x.1 - y.1‖ + ‖y.1 - z.1‖) := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (sqrt_nonneg N)
    linarith)
  refine ⟨R, hR, b.trans ?_⟩
  have e1 : ((μ.prod (CostSequential.draws (ν.prod (stdGaussian E)))).map fun o => (run (alg g h γ) o.1 o.2 k, run (ref g H m q₀ h γ) o.1 o.2 k)).real
      {o | ε / 2 ≤ √N * ‖o.1.1 - o.2.1‖} = (paths μ ν).real {o | ε / 2 ≤ √N * ‖(run (alg g h γ) o.1 o.2 k).1 - (run (ref g H m q₀ h γ) o.1 o.2 k).1‖} :=
    map_measureReal_apply mp (ms _)
  have e2 : (Q.map Prod.swap).real {o | ε / 2 ≤ √N * ‖o.1.1 - o.2.1‖} = Q.real {o | ε / 2 ≤ √N * ‖o.1.1 - o.2.1‖} := by
    rw [map_measureReal_apply measurable_swap (ms _)]
    congr 1
    ext o
    change ε / 2 ≤ √N * ‖o.2.1 - o.1.1‖ ↔ _
    rw [norm_sub_rev]; rfl
  rw [e1, e2]; linarith

/-- A stationary law of the reference chain that the algorithm approaches, together with bounds of its covariance, is the conclusion `Win`. -/
theorem win_of (hN : 2 ≤ Fintype.card J) (D : Data g m H κ l ς r) (card0 : 0 < Fintype.card ι) {ε T₀ T a' a : ℝ} {μs : Measure (E × E)} (f2 : Fin2 m μs)
    (inv : Pg ν (fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) m h γ ∘ₘ μs = μs)
    (uni : ∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Pg ν (fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) m h γ ∘ₘ μ' = μ' → μ' = μs)
    (mean : ∀ y, ∫ o, ⟪y, o.1⟫ ∂μs = ⟪y, m⟫)
    (cov : ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∀ y, a' * ⟪y, I y⟫ ≤ Fintype.card ι * ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ∧
      Fintype.card ι * ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ≤ a * ⟪y, I y⟫)
    (cpl : ∀ k : ℕ, T₀ * Fintype.card ι ≤ k → ∃ Q ∈ Cpl μs ((Pg ν (fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) m h γ ^ k : Kernel _ _) ∘ₘ μ),
      Q.real {o | ε / 2 ≤ √(Fintype.card ι) * ‖o.1.1 - o.2.1‖} ≤ ε / 2)
    (close : ∀ k : ℕ, k ≤ T * Fintype.card ι → (paths μ ν).real {o | ε / 2 ≤ √(Fintype.card ι) *
      ‖(run (alg g h γ) o.1 o.2 k).1 - (run (ref g H m q₀ h γ) o.1 o.2 k).1‖} ≤ ε / 2) : Win g m H q₀ ν h γ μ a' a ε T₀ T :=
  ⟨μs, f2, inv, uni, mean, cov, fun k k0 k1 => join hN card0 D.cg (close k k1) (cpl k k0)⟩

end RTS.BigWinOf
