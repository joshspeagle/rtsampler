import RTS.Basics.LinearChains.StationaryChainLimits

/-!
# The limit theorem for observables of stationary chains (paper: `thm:limit`(i))

`limit` is the abstract statement. It is applied to the every-step chain and to the endpoints of refreshed trajectories.
-/

open MeasureTheory Measure Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace RTS.CoordWeak

open CoordProb CoordPath

section one
variable {S Ω F : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace F] {Φ : S × Ω → S} {N : Measure Ω}
    {μ : Measure S}
  [IsProbabilityMeasure N] [IsProbabilityMeasure μ]

/-- The first `n + 1` values of an observable along the chain. -/
def path (Φ : S × Ω → S) (a : S → F) (n : ℕ) (p : S × (ℕ → Ω)) (j : Fin (n + 1)) : F := a (run Φ p.1 p.2 j)

theorem measurable_path (hΦ : Measurable Φ) {a : S → F} (ma : Measurable a) (n : ℕ) : Measurable (path Φ a n) :=
  measurable_pi_iff.mpr fun j => ma.comp (measurable_run hΦ j)

/-- The joint law of the values at the times `0, …, n`. -/
noncomputable def fdd (hΦ : Measurable Φ) {a : S → F} (ma : Measurable a) (N : Measure Ω) (μ : Measure S)
    [IsProbabilityMeasure N] [IsProbabilityMeasure μ] (n : ℕ) : ProbabilityMeasure (Fin (n + 1) → F) :=
  ⟨(μ.prod (seqL N)).map (path Φ a n), (Measure.isProbabilityMeasure_map_iff
    (measurable_path hΦ ma n).aemeasurable).mpr inferInstance⟩

/-- Under a stationary law the joint law does not change with time. -/
theorem shift (hΦ : Measurable Φ) (hμ : Stat Φ N μ) {a : S → F} (ma : Measurable a) (n m : ℕ) {f : (Fin (n + 1) → F) → ℝ}
    (mf : Measurable f) : ∫ p, f (fun j => a (run Φ p.1 p.2 (m + j))) ∂μ.prod (seqL N) = ∫ p, f (path Φ a n p) ∂μ.prod
      (seqL N) := by
  have h : (μ.prod (seqL N)).map ((adv Φ)^[m]) = μ.prod (seqL N) := by rw [iter_law hΦ, hμ.iter]
  conv_rhs => rw [← h]
  refine Eq.trans ?_ (integral_map (f := fun q => f (path Φ a n q)) ((measurable_adv hΦ).iterate m).aemeasurable
    (mf.comp (measurable_path hΦ ma n)).aestronglyMeasurable).symm
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [adv_iter, run_add]
  rfl

end one

variable {ι : Type*} {l : Filter ι} {S Ω : ι → Type*} [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (Ω i)]
  {Φ : ∀ i, S i × Ω i → S i} {N : ∀ i, Measure (Ω i)} {μ : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (N i)]
  [∀ i, IsProbabilityMeasure (μ i)] {F Θ : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F] [MeasurableSpace Θ] {a : ∀ i, S i → F} {θ : ∀ i, Ω i → Θ} {G : F × Θ → F} {Λ : ℝ}
  {κ : Measure Θ} [IsProbabilityMeasure κ] {ν : Measure F} [IsProbabilityMeasure ν]

/-- The law of the inputs of the limit chain along the noise sequence. -/
theorem input_law {Ω : Type*} [MeasurableSpace Ω] {N : Measure Ω} [IsProbabilityMeasure N] {θ : Ω → Θ} (mθ : Measurable θ)
    (hθ : N.map θ = κ) : (seqL N).map (fun ω n => θ (ω n)) = seqL κ := by
  haveI : IsProbabilityMeasure (N.map θ) := (Measure.isProbabilityMeasure_map_iff mθ.aemeasurable).mpr inferInstance
  rw [seqL, Measure.infinitePi_map_pi (fun _ => N) (f := fun _ => θ) fun _ => mθ, seqL]
  congr 1; funext n; exact hθ

/-- **The limit theorem.** -/
theorem limit [l.IsCountablyGenerated] (hΦ : ∀ i, Measurable (Φ i)) (hμ : ∀ i, Stat (Φ i) (N i) (μ i)) (mG : Measurable G)
    (hG : ∀ z z' t, ‖G (z, t) - G (z', t)‖ ≤ Λ * ‖z - z'‖) (ma : ∀ i, Measurable (a i)) (mθ : ∀ i, Measurable (θ i))
    (hθ : ∀ i, (N i).map (θ i) = κ)
    (one : Small l (fun i => (μ i).prod (N i)) fun i p => a i (Φ i p) - G (a i p.1, θ i p.2))
    (ta : Tight l μ a) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (forget : ∀ z z' t m, ‖run G z t m - run G z' t m‖ ≤ r m * ‖z - z'‖) (hν : Stat G κ ν) (n : ℕ) :
    Tendsto (fun i => fdd (hΦ i) (ma i) (N i) (μ i) n) l (𝓝 (fdd mG measurable_id κ ν n)) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  have mf : Measurable f := hL.continuous.measurable
  have hB : ∀ x, |f x| ≤ |f 0| + C := fun x => by
    have := hC x 0; rw [Real.dist_eq] at this
    linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]
  have hL' : ∀ x y, |f x - f y| ≤ (L : ℝ) * ‖x - y‖ := fun x y => by
    have := hL.dist_le_mul x y; rwa [Real.dist_eq, dist_eq_norm] at this
  -- both integrals on the path spaces
  have e1 : ∀ i, ∫ ω, f ω ∂(fdd (hΦ i) (ma i) (N i) (μ i) n : Measure (Fin (n + 1) → F)) =
      ∫ p, f (path (Φ i) (a i) n p) ∂(μ i).prod (seqL (N i)) := fun i =>
    integral_map (measurable_path (hΦ i) (ma i) n).aemeasurable mf.aestronglyMeasurable
  have e2 : ∫ ω, f ω ∂(fdd mG measurable_id κ ν n : Measure (Fin (n + 1) → F)) =
      ∫ p, f (path G id n p) ∂ν.prod (seqL κ) :=
    integral_map (measurable_path mG measurable_id n).aemeasurable mf.aestronglyMeasurable
  simp only [e1, e2]
  -- the limit chain from the start of the actual chain
  let W : ℕ → F → (ℕ → Θ) → Fin (n + 1) → F := fun m z t j => run G z t (m + j)
  have mW : ∀ m, Measurable fun q : F × (ℕ → Θ) => W m q.1 q.2 := fun m =>
    measurable_pi_iff.mpr fun j => measurable_run mG (m + j)
  have lam : ∀ i, IsProbabilityMeasure ((μ i).map (a i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (ma i).aemeasurable).mpr inferInstance
  have mT : ∀ i, Measurable (Prod.map (a i) fun (ω : ℕ → Ω i) n => θ i (ω n)) := fun i =>
    (ma i).prodMap (measurable_pi_iff.mpr fun n => (mθ i).comp (measurable_pi_apply n))
  have hT : ∀ i, ((μ i).prod (seqL (N i))).map (Prod.map (a i) fun (ω : ℕ → Ω i) n => θ i (ω n)) =
      ((μ i).map (a i)).prod (seqL κ) := fun i => by
    have m2 : Measurable fun (ω : ℕ → Ω i) n => θ i (ω n) := measurable_pi_iff.mpr fun n => (mθ i).comp (measurable_pi_apply n)
    rw [← Measure.map_prod_map _ _ (ma i) m2, input_law (mθ i) (hθ i)]
  -- step A: at a fixed delay `m` the two chains agree in probability
  have A : ∀ m, Tendsto (fun i => ∫ p, f (path (Φ i) (a i) n p) ∂(μ i).prod (seqL (N i)) -
      ∫ q, f (W m q.1 q.2) ∂((μ i).map (a i)).prod (seqL κ)) l (𝓝 0) := fun m => by
    have s : Small l (fun i => (μ i).prod (seqL (N i))) fun i p =>
        (fun j : Fin (n + 1) => a i (run (Φ i) p.1 p.2 (m + j))) - W m (a i p.1) (fun n => θ i (p.2 n)) := by
      refine small_pi fun j => ?_
      refine couple hΦ hG (b := fun i p => a i p.1) (by simpa using CoordProb.small_zero) (m + j) fun k _ => ?_
      have e : (fun i => ((law (Φ i) (N i))^[k] (μ i)).prod (N i)) = fun i => (μ i).prod (N i) := by
        funext i; rw [(hμ i).iter]
      rw [e]; exact one
    have d := int_diff s (fun i => measurable_pi_iff.mpr fun j => (ma i).comp (measurable_run (hΦ i) (m + j)))
      (fun i => (mW m).comp (mT i)) hB L.coe_nonneg hL' mf
    refine d.congr fun i => ?_
    rw [shift (hΦ i) (hμ i) (ma i) n m mf, ← hT i]
    congr 1
    exact (integral_map (f := fun q : F × (ℕ → Θ) => f (W m q.1 q.2)) (mT i).aemeasurable
      (mf.comp (mW m)).aestronglyMeasurable).symm
  -- step B: the limit chain forgets its start
  have Bs : Tendsto (fun q : ℕ × ι => ∫ z, f (W q.1 z.1 z.2) ∂((μ q.2).map (a q.2)).prod (seqL κ) -
      ∫ p, f (path G id n p) ∂ν.prod (seqL κ)) (atTop ×ˢ l) (𝓝 0) := by
    let P : ℕ × ι → Measure ((F × F) × (ℕ → Θ)) := fun q => (((μ q.2).map (a q.2)).prod ν).prod (seqL κ)
    have t1 : Tight (atTop ×ˢ l) P fun _ q => q.1.1 := by
      intro ε hε
      obtain ⟨M, M0, hM⟩ := ta ε hε
      refine ⟨M, M0, (tendsto_snd.eventually hM).mono fun q hq => ?_⟩
      have m1 : MeasurableSet {z : F | M ≤ ‖z‖} := measurableSet_le measurable_const measurable_norm
      have : P q {w | M ≤ ‖w.1.1‖} = ((μ q.2).map (a q.2)) {z | M ≤ ‖z‖} := by
        have e : {w : (F × F) × (ℕ → Θ) | M ≤ ‖w.1.1‖} = ({z : F | M ≤ ‖z‖} ×ˢ Set.univ) ×ˢ Set.univ := by ext; simp
        rw [e, Measure.prod_prod, Measure.prod_prod]; simp
      rw [this, Measure.map_apply (ma q.2) m1]; exact hq
    have t2 : Tight (atTop ×ˢ l) P fun _ q => q.1.2 := by
      intro ε hε
      obtain ⟨M, M0, hM⟩ := tight_one ν (X := fun z : F => z) measurable_norm hε
      refine ⟨M, M0, .of_forall fun q => ?_⟩
      have : P q {w | M ≤ ‖w.1.2‖} = ν {z | M ≤ ‖z‖} := by
        have e : {w : (F × F) × (ℕ → Θ) | M ≤ ‖w.1.2‖} = (Set.univ ×ˢ {z : F | M ≤ ‖z‖}) ×ˢ Set.univ := by ext; simp
        rw [e, Measure.prod_prod, Measure.prod_prod]; simp
      rw [this]; exact hM
    have rs : Tendsto (fun m : ℕ => ∑ j : Fin (n + 1), |r (m + j)|) atTop (𝓝 0) := by
      have : Tendsto (fun m : ℕ => ∑ j : Fin (n + 1), |r (m + j)|) atTop (𝓝 (∑ _j : Fin (n + 1), |(0 : ℝ)|)) :=
        tendsto_finsetSum _ fun j _ => (hr.comp (tendsto_add_atTop_nat (j : ℕ))).abs
      simpa using this
    have s : Small (atTop ×ˢ l) P fun q w => W q.1 w.1.1 w.2 - W q.1 w.1.2 w.2 := by
      have k := (small_det (P := P) (rs.comp tendsto_fst)).mul (Z := fun q w => ‖W q.1 w.1.1 w.2 - W q.1 w.1.2 w.2‖)
        (t1.sub t2) (.of_forall fun q w => ?_)
      · exact small_norm.mp k
      rw [norm_norm, Function.comp_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
      refine (forget _ _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j : Fin (n + 1) => |r (q.1 + j)|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ j))
    have m1 : Measurable fun w : (F × F) × (ℕ → Θ) => (w.1.1, w.2) := by fun_prop
    have m2 : Measurable fun w : (F × F) × (ℕ → Θ) => (w.1.2, w.2) := by fun_prop
    have d := int_diff s (fun q => (mW q.1).comp m1) (fun q => (mW q.1).comp m2) hB L.coe_nonneg hL' mf
    refine d.congr fun q => ?_
    have p1 : (P q).map (fun w => (w.1.1, w.2)) = ((μ q.2).map (a q.2)).prod (seqL κ) := by
      have e : (fun w : (F × F) × (ℕ → Θ) => (w.1.1, w.2)) = Prod.map Prod.fst id := rfl
      rw [e, ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id, Measure.map_fst_prod]; simp
    have p2 : (P q).map (fun w => (w.1.2, w.2)) = ν.prod (seqL κ) := by
      have e : (fun w : (F × F) × (ℕ → Θ) => (w.1.2, w.2)) = Prod.map Prod.snd id := rfl
      rw [e, ← Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_id, Measure.map_snd_prod]; simp
    rw [← shift mG hν measurable_id n q.1 mf, ← p1, ← p2]
    congr 1
    · exact (integral_map (f := fun q' : F × (ℕ → Θ) => f (W q.1 q'.1 q'.2)) m1.aemeasurable
        (mf.comp (mW q.1)).aestronglyMeasurable).symm
    · exact (integral_map (f := fun q' : F × (ℕ → Θ) => f (W q.1 q'.1 q'.2)) m2.aemeasurable
        (mf.comp (mW q.1)).aestronglyMeasurable).symm
  -- conclusion
  rw [Metric.tendsto_nhds]
  intro ε hε
  have B1 := ((Metric.tendsto_nhds.mp Bs) (ε / 2) (by positivity)).curry
  obtain ⟨m, hm⟩ := B1.exists
  filter_upwards [hm, (Metric.tendsto_nhds.mp (A m)) (ε / 2) (by positivity)] with i h1 h2
  rw [Real.dist_0_eq_abs] at h1 h2
  rw [Real.dist_eq]
  have := abs_add_le (∫ p, f (path (Φ i) (a i) n p) ∂(μ i).prod (seqL (N i)) - ∫ q, f (W m q.1 q.2) ∂((μ i).map (a i)).prod
    (seqL κ))
    (∫ q, f (W m q.1 q.2) ∂((μ i).map (a i)).prod (seqL κ) - ∫ p, f (path G id n p) ∂ν.prod (seqL κ))
  rw [sub_add_sub_cancel] at this
  linarith

end RTS.CoordWeak
