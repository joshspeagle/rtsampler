import RTS.HighDim.ExactGradients.LinearProcesses
import RTS.HighDim.ExactGradients.CorrelationLimits
import RTS.Dynamics.LinearLangevin.LinearChainCorrelations
import RTS.Dynamics.GaussianEnergy.HmcEnergyLimit

/-!
# Scalar autoregressions with normal noise (paper: `thm:limit-chain`(iii), `thm:unadjusted`)

The autoregression `z' = ρ z + w` with the noise `N(0, b)` has the stationary law `N(0, V)` if `ρ² V + b = V` (`gl_stat`).
`lag_corr`: if a scalar observable of stationary chains converges, as a process, to this autoregression, and its eighth moments are
bounded, then its autocorrelation at lag `n` tends to `ρ^n`, and the autocorrelation of its square tends to `ρ^{2n}`.
-/

open MeasureTheory Measure ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace RTS.RadiusPair

open CoordProb CoordPath CoordWeak RadiusProcess RadiusCorr
open Langevin (corr)

/-- Multiplication by `ρ`. -/
noncomputable def mulL (ρ : ℝ) : ℝ →L[ℝ] ℝ := ρ • ContinuousLinearMap.id ℝ ℝ

theorem mulL_apply (ρ x : ℝ) : mulL ρ x = ρ * x := by simp [mulL]

theorem mulL_adj (ρ x : ℝ) : (mulL ρ).adjoint x = ρ * x := by
  have h := ContinuousLinearMap.adjoint_inner_left (mulL ρ) 1 x
  simp only [mulL_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, one_mul, mul_one] at h
  linarith

theorem mulL_iter (ρ : ℝ) (m : ℕ) (u : ℝ) : ((mulL ρ).adjoint)^[m] u = ρ ^ m * u := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, mulL_adj]; ring

theorem mulL_stable {ρ : ℝ} (h : |ρ| < 1) (u : ℝ) : Tendsto (fun m => ((mulL ρ).adjoint)^[m] u) atTop (𝓝 0) := by
  simp only [mulL_iter]
  have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h).mul_const u
  rwa [zero_mul] at this

/-- The normal law with mean zero and variance `v`. -/
noncomputable def gl (v : ℝ) : Measure ℝ := gaussianReal 0 v.toNNReal

instance (v : ℝ) : IsProbabilityMeasure (gl v) := by unfold gl; infer_instance

theorem gl_cf {v : ℝ} (hv : 0 ≤ v) (u : ℝ) : charFun (gl v) u = Complex.exp ((-(v * u ^ 2) / 2 : ℝ)) := by
  rw [gl, charFun_gaussianReal]
  congr 1
  have : ((v.toNNReal : ℝ) : ℂ) = v := by rw [Real.coe_toNNReal v hv]
  push_cast
  rw [this]; ring

theorem gl_eq {v : ℝ} (hv : 0 ≤ v) : gl v = (gaussianReal 0 1).map fun x => √v * x := by
  rw [gl, gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp [Real.sq_sqrt hv, hv]

theorem gl_stat {ρ V b : ℝ} (hV : 0 ≤ V) (hb : 0 ≤ b) (h : ρ ^ 2 * V + b = V) : Stat (G (mulL ρ)) (gl b) (gl V) := by
  refine stat_of_cf _ fun u => ?_
  rw [mulL_adj, gl_cf hb, gl_cf hV, gl_cf hV, ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_add]
  congr 1
  linear_combination (-(u ^ 2) / 2) * h

theorem ch_real (u z : ℝ) : ch u z = Complex.exp (((u * z : ℝ) : ℂ) * Complex.I) := by
  rw [ch]; congr 2

/-- The characteristic function at lag `n`, given the start. -/
theorem cond_cf {ρ V b : ℝ} (hb : 0 ≤ b) (h : ρ ^ 2 * V + b = V) (u : ℝ) (n : ℕ) (s : ℝ) :
    ∫ ω, ch u (run (G (mulL ρ)) s ω n) ∂seqL (gl b) = Complex.exp ((-(V * (1 - (ρ ^ n) ^ 2) * u ^ 2) / 2 : ℝ)) * ch (ρ ^ n * u)
        s := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    have mr : Measurable fun ω : ℕ → ℝ => run (G (mulL ρ)) s ω (n + 1) :=
      (measurable_run (G_meas _) (n + 1)).comp (measurable_prodMk_left (x := s))
    have m : Measurable fun ω : ℕ → ℝ => ch u (run (G (mulL ρ)) s ω (n + 1)) := (ch_cont u).measurable.comp mr
    have h1 : ∫ ω, ch u (run (G (mulL ρ)) s ω (n + 1)) ∂seqL (gl b) =
        ∫ q, ch u (run (G (mulL ρ)) s (cons q) (n + 1)) ∂(gl b).prod (seqL (gl b)) := by
      conv_lhs => rw [← cons_law (N := gl b)]
      exact integral_map measurable_cons.aemeasurable m.aestronglyMeasurable
    have I : Integrable (fun q : ℝ × (ℕ → ℝ) => ch u (run (G (mulL ρ)) s (cons q) (n + 1))) ((gl b).prod (seqL (gl b))) :=
      bdd_int (m.comp measurable_cons) (C := 1) fun q => (ch_norm _ _).le
    rw [h1, integral_prod _ I]
    simp only [run_cons, ih, G, ch_add, integral_const_mul]
    rw [← cf_eq, gl_cf hb, mulL_apply]
    have e1 : ch (ρ ^ n * u) (ρ * s) = ch (ρ ^ (n + 1) * u) s := by rw [ch_real, ch_real]; congr 3; ring
    have e2 : Complex.exp ((-(V * (1 - (ρ ^ (n + 1)) ^ 2) * u ^ 2) / 2 : ℝ)) =
        Complex.exp ((-(V * (1 - (ρ ^ n) ^ 2) * u ^ 2) / 2 : ℝ)) * Complex.exp ((-(b * (ρ ^ n * u) ^ 2) / 2 : ℝ)) := by
      rw [← Complex.exp_add, ← Complex.ofReal_add]
      congr 2
      linear_combination ((ρ ^ n * u) ^ 2 / 2) * h
    rw [e1, e2]; ring

/-- The joint characteristic function of the stationary limit chain at two times. -/
theorem pair_cf {ρ V b : ℝ} (hV : 0 ≤ V) (hb : 0 ≤ b) (h : ρ ^ 2 * V + b = V) (n : ℕ) (u v : ℝ) :
    ∫ p, Complex.exp (((u * p.1 + v * run (G (mulL ρ)) p.1 p.2 n : ℝ) : ℂ) * Complex.I) ∂(gl V).prod (seqL (gl b)) =
      Complex.exp ((-(V * (u * u + 2 * (u * v * ρ ^ n) + v * v)) / 2 : ℝ)) := by
  have e : ∀ p : ℝ × (ℕ → ℝ), Complex.exp (((u * p.1 + v * run (G (mulL ρ)) p.1 p.2 n : ℝ) : ℂ) * Complex.I) =
      ch u p.1 * ch v (run (G (mulL ρ)) p.1 p.2 n) := fun p => by
    rw [ch_real, ch_real, ← Complex.exp_add]; push_cast; ring_nf
  have m : Measurable fun p : ℝ × (ℕ → ℝ) => ch u p.1 * ch v (run (G (mulL ρ)) p.1 p.2 n) :=
    ((ch_cont u).measurable.comp measurable_fst).mul ((ch_cont v).measurable.comp (measurable_run (G_meas _) n))
  simp only [e]
  rw [integral_prod _ (bdd_int m (C := 1) fun p => by rw [norm_mul, ch_norm, ch_norm, one_mul])]
  simp only [integral_const_mul, cond_cf hb h]
  have e2 : ∀ x : ℝ, ch u x * (Complex.exp ((-(V * (1 - (ρ ^ n) ^ 2) * v ^ 2) / 2 : ℝ)) * ch (ρ ^ n * v) x) =
      Complex.exp ((-(V * (1 - (ρ ^ n) ^ 2) * v ^ 2) / 2 : ℝ)) * ch (u + ρ ^ n * v) x := fun x => by rw [ch_add']; ring
  simp only [e2, integral_const_mul]
  rw [← cf_eq, gl_cf hV, ← Complex.exp_add, ← Complex.ofReal_add]
  congr 2
  ring

/-- The autocorrelations of the stationary limit chain and of its square. -/
theorem limit_corr {ρ V b : ℝ} (hV : 0 < V) (hb : 0 ≤ b) (h : ρ ^ 2 * V + b = V) (n : ℕ) :
    corr ((gl V).prod (seqL (gl b))) (fun p => p.1) (fun p => run (G (mulL ρ)) p.1 p.2 n) = ρ ^ n ∧
      corr ((gl V).prod (seqL (gl b))) (fun p => p.1 ^ 2) (fun p => run (G (mulL ρ)) p.1 p.2 n ^ 2) = (ρ ^ n) ^ 2 := by
  have r1 : ρ ^ 2 ≤ 1 := by
    by_contra hc
    rw [not_le] at hc
    nlinarith
  have r2 : (ρ ^ n) ^ 2 ≤ 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_one₀ (sq_nonneg _) r1
  exact LinChainCorr.corr_of_cf measurable_fst.aemeasurable (measurable_run (G_meas _) n).aemeasurable hV r2
      (pair_cf hV.le hb h n)

/-! ### Moments of the normal law -/

theorem gl_moments {V : ℝ} (hV : 0 ≤ V) : ∫ x, x ∂gl V = 0 ∧ ∫ x, x ^ 2 ∂gl V = V ∧ ∫ x, x ^ 4 ∂gl V = 3 * V ^ 2 := by
  obtain ⟨m1, m2, -, m4⟩ := HMCLimit.moments
  have m : Measurable fun x : ℝ => √V * x := by fun_prop
  rw [gl_eq hV]
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_map m.aemeasurable (by fun_prop), integral_const_mul, m1, mul_zero]
  · rw [integral_map m.aemeasurable (by fun_prop)]
    simp only [mul_pow]
    rw [integral_const_mul, m2, Real.sq_sqrt hV, mul_one]
  · rw [integral_map m.aemeasurable (by fun_prop)]
    simp only [mul_pow]
    rw [integral_const_mul, m4]
    have : √V ^ 4 = (√V ^ 2) ^ 2 := by ring
    rw [this, Real.sq_sqrt hV]; ring

theorem gl_eighth {V : ℝ} (hV : 0 ≤ V) : ∃ B : ℝ, 0 ≤ B ∧ ∫⁻ x, ENNReal.ofReal (x ^ 8) ∂gl V ≤ ENNReal.ofReal B := by
  have m : Measurable fun x : ℝ => √V * x := by fun_prop
  have I := HMCLimit.integrable_pow 8
  refine ⟨√V ^ 8 * ∫ x, x ^ 8 ∂gaussianReal 0 1, by positivity, ?_⟩
  rw [gl_eq hV, lintegral_map (by fun_prop) m]
  simp only [mul_pow]
  rw [← ofReal_integral_eq_lintegral_ofReal (I.const_mul _) (.of_forall fun x => by positivity), integral_const_mul]

/-! ### The law at a fixed time -/

variable {S Ω : ℕ → Type*} [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (Ω i)] {Φ : ∀ i, S i × Ω i → S i}
    {N : ∀ i, Measure (Ω i)}
  {μ : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (N i)] [∀ i, IsProbabilityMeasure (μ i)] {a : ∀ i, S i → ℝ}

/-- The state at a fixed time has the stationary law. -/
theorem run_marg {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {Φ : S × Ω → S} {N : Measure Ω} {μ : Measure S}
    [IsProbabilityMeasure N] [IsProbabilityMeasure μ] (hΦ : Measurable Φ) (st : Stat Φ N μ) (n : ℕ) :
    (μ.prod (seqL N)).map (fun p => run Φ p.1 p.2 n) = μ := by
  have h := run_law (N := N) (μ := μ) hΦ n
  rw [st.iter] at h
  have m : Measurable fun p : S × (ℕ → Ω) => (run Φ p.1 p.2 n, p.2 n) :=
    (measurable_run hΦ n).prodMk ((measurable_pi_apply n).comp measurable_snd)
  have e : (fun p : S × (ℕ → Ω) => run Φ p.1 p.2 n) = Prod.fst ∘ fun p : S × (ℕ → Ω) => (run Φ p.1 p.2 n, p.2 n) := rfl
  rw [e, ← Measure.map_map measurable_fst m, h, Measure.map_fst_prod, measure_univ, one_smul]

/-- The joint law at two times is an image of the law of the path. -/
theorem fdd_pair {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {Φ : S × Ω → S} {N : Measure Ω} {μ : Measure S}
    [IsProbabilityMeasure N] [IsProbabilityMeasure μ] {a : S → ℝ} (hΦ : Measurable Φ) (ma : Measurable a) (n : ℕ) {f : ℝ → ℝ}
    (hf : Continuous f) :
    (fdd hΦ ma N μ n).map (fun z : Fin (n + 1) → ℝ => (f (z 0), f (z (Fin.last n)))) =
      pairL (μ.prod (seqL N)) (fun p => f (a p.1)) fun p => f (a (run Φ p.1 p.2 n)) := by
  have cg : Continuous fun z : Fin (n + 1) → ℝ => (f (z 0), f (z (Fin.last n))) := by fun_prop
  refine ProbabilityMeasure.toMeasure_injective ?_
  exact Measure.map_map cg.measurable (measurable_path hΦ ma n)

/-- The joint law at two times converges. -/
theorem pair_lim {ρ b V : ℝ} (hΦ : ∀ i, Measurable (Φ i)) (hμ : ∀ i, Stat (Φ i) (N i) (μ i)) (ma : ∀ i, Measurable (a i))
    (one : One Φ N μ a (mulL ρ) (gl b)) (start : ∀ u, Tendsto (fun i => ∫ s, ch u (a i s) ∂μ i) atTop (𝓝 (charFun (gl V) u)))
        (n : ℕ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun i => pairL ((μ i).prod (seqL (N i))) (fun p => f (a i p.1)) fun p => f (a i (run (Φ i) p.1 p.2 n))) atTop
      (𝓝 (pairL ((gl V).prod (seqL (gl b))) (fun p => f p.1) fun p => f (run (G (mulL ρ)) p.1 p.2 n))) := by
  have h := process (ν := gl V) hΦ hμ ma one start n
  have cg : Continuous fun z : Fin (n + 1) → ℝ => (f (z 0), f (z (Fin.last n))) := by fun_prop
  have k := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h cg
  rw [fdd_pair (G_meas (mulL ρ)) measurable_id n hf] at k
  refine k.congr fun i => ?_
  exact fdd_pair (hΦ i) (ma i) n hf

/-- The marginal laws of a pair at two times. -/
theorem pair_marg {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {Φ : S × Ω → S} {N : Measure Ω} {μ : Measure S}
    [IsProbabilityMeasure N] [IsProbabilityMeasure μ] (hΦ : Measurable Φ) (st : Stat Φ N μ) (n : ℕ) {g : S → ℝ}
        (mg : Measurable g) :
    ((pairL (μ.prod (seqL N)) (fun p => g p.1) fun p => g (run Φ p.1 p.2 n) : ProbabilityMeasure (ℝ × ℝ)) : Measure
        (ℝ × ℝ)).map Prod.fst
        = μ.map g ∧
    ((pairL (μ.prod (seqL N)) (fun p => g p.1) fun p => g (run Φ p.1 p.2 n) : ProbabilityMeasure (ℝ × ℝ)) : Measure
        (ℝ × ℝ)).map Prod.snd
        = μ.map g := by
  have m1 : Measurable fun p : S × (ℕ → Ω) => g p.1 := mg.comp measurable_fst
  have mr := measurable_run hΦ n
  have m2 : Measurable fun p : S × (ℕ → Ω) => g (run Φ p.1 p.2 n) := mg.comp mr
  have m : Measurable fun p : S × (ℕ → Ω) => (g p.1, g (run Φ p.1 p.2 n)) := m1.prodMk m2
  constructor
  · have e : (Prod.fst ∘ fun p : S × (ℕ → Ω) => (g p.1, g (run Φ p.1 p.2 n))) = g ∘ Prod.fst := rfl
    change ((μ.prod (seqL N)).map fun p => (g p.1, g (run Φ p.1 p.2 n))).map Prod.fst = _
    rw [Measure.map_map measurable_fst m, e, ← Measure.map_map mg measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  · have e : (Prod.snd ∘ fun p : S × (ℕ → Ω) => (g p.1, g (run Φ p.1 p.2 n))) = g ∘ fun p => run Φ p.1 p.2 n := rfl
    change ((μ.prod (seqL N)).map fun p => (g p.1, g (run Φ p.1 p.2 n))).map Prod.snd = _
    rw [Measure.map_map measurable_snd m, e, ← Measure.map_map mg mr, run_marg hΦ st n]

theorem pair_lint {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q] {X Y : Ξ → ℝ} (mX : Measurable X)
    (mY : Measurable Y) {q : ℝ → ℝ≥0∞} (mq : Measurable q) :
    ∫⁻ ω, q (X ω) ∂Q = ∫⁻ y, q y ∂((pairL Q X Y : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)).map Prod.fst ∧
      ∫⁻ ω, q (Y ω) ∂Q = ∫⁻ y, q y ∂((pairL Q X Y : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)).map Prod.snd := by
  rw [lintegral_map mq measurable_fst, lintegral_map mq measurable_snd]
  exact ⟨(lintegral_map (f := fun z : ℝ × ℝ => q z.1) (mq.comp measurable_fst) (mX.prodMk mY)).symm,
    (lintegral_map (f := fun z : ℝ × ℝ => q z.2) (mq.comp measurable_snd) (mX.prodMk mY)).symm⟩

/-- The limit of the autocorrelation of a function of the observable. -/
theorem lag_fun {ρ b V : ℝ} (hΦ : ∀ i, Measurable (Φ i)) (hμ : ∀ i, Stat (Φ i) (N i) (μ i)) (ma : ∀ i, Measurable (a i))
    (one : One Φ N μ a (mulL ρ) (gl b)) (start : ∀ u, Tendsto (fun i => ∫ s, ch u (a i s) ∂μ i) atTop (𝓝 (charFun (gl V) u)))
    (hV : 0 < V) (hb : 0 ≤ b) (h : ρ ^ 2 * V + b = V) {B : ℝ}
    (mom : ∀ᶠ i in atTop, ∫⁻ s, ENNReal.ofReal (a i s ^ 8) ∂μ i ≤ ENNReal.ofReal B) (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (f4 : ∀ x, f x ^ 4 ≤ 1 + x ^ 8) (var : 0 < ∫ x, f x ^ 2 ∂gl V - (∫ x, f x ∂gl V) ^ 2) :
    Tendsto (fun i => corr ((μ i).prod (seqL (N i))) (fun p => f (a i p.1)) fun p => f (a i (run (Φ i) p.1 p.2 n))) atTop
      (𝓝 (corr ((gl V).prod (seqL (gl b))) (fun p => f p.1) fun p => f (run (G (mulL ρ)) p.1 p.2 n))) := by
  obtain ⟨B8, B80, h8⟩ := gl_eighth hV.le
  obtain ⟨C, hC⟩ : ∃ C, C = max (max B B8) 0 := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; exact le_max_right _ _
  have bB : B ≤ C := by rw [hC]; exact (le_max_left _ _).trans (le_max_left _ _)
  have b8 : B8 ≤ C := by rw [hC]; exact (le_max_right _ _).trans (le_max_left _ _)
  have mf := hf.measurable
  -- fourth moments of a function of the observable
  have four : ∀ (P : Measure ℝ) [IsProbabilityMeasure P], ∫⁻ x, ENNReal.ofReal (x ^ 8) ∂P ≤ ENNReal.ofReal C →
      ∫⁻ y, ENNReal.ofReal (y ^ 4) ∂(P.map f) ≤ ENNReal.ofReal (1 + C) := by
    intro P _ hP
    rw [lintegral_map (by fun_prop) mf]
    calc ∫⁻ x, ENNReal.ofReal (f x ^ 4) ∂P ≤ ∫⁻ x, (1 + ENNReal.ofReal (x ^ 8)) ∂P := lintegral_mono fun x => by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
          exact ENNReal.ofReal_le_ofReal (f4 x)
      _ = 1 + ∫⁻ x, ENNReal.ofReal (x ^ 8) ∂P := by rw [lintegral_add_left measurable_const]; simp
      _ ≤ _ := by rw [ENNReal.ofReal_add zero_le_one C0, ENNReal.ofReal_one]; gcongr
  have st0 : Stat (G (mulL ρ)) (gl b) (gl V) := gl_stat hV.le hb h
  -- the marginal laws
  have mg : ∀ i, Measurable fun s => f (a i s) := fun i => mf.comp (ma i)
  have eL : ∀ i, (μ i).map (fun s => f (a i s)) = ((μ i).map (a i)).map f := fun i => (Measure.map_map mf (ma i)).symm
  have mom4 : ∀ᶠ i in atTop, ∫⁻ y, ENNReal.ofReal (y ^ 4) ∂((μ i).map fun s => f (a i s)) ≤ ENNReal.ofReal (1 + C) :=
      mom.mono fun i hi => by
    rw [eL]
    haveI : IsProbabilityMeasure ((μ i).map (a i)) := (Measure.isProbabilityMeasure_map_iff (ma i).aemeasurable).mpr
        inferInstance
    refine four _ ?_
    rw [lintegral_map (by fun_prop) (ma i)]
    exact hi.trans (ENNReal.ofReal_le_ofReal bB)
  have q : Measurable fun y : ℝ => ENNReal.ofReal (y ^ 4) := by fun_prop
  -- the limit law
  obtain ⟨p1, p2⟩ := pair_marg (G_meas (mulL ρ)) st0 n mf
  have lim := pair_lim hΦ hμ ma one start n hf
  have m2 : ∀ i, Measurable fun p : S i × (ℕ → Ω i) => f (a i p.1) := fun i => (mg i).comp measurable_fst
  have m3 : ∀ i, Measurable fun p : S i × (ℕ → Ω i) => f (a i (run (Φ i) p.1 p.2 n)) :=
      fun i => (mg i).comp (measurable_run (hΦ i) n)
  have hX : ∀ᶠ i in atTop, ∫⁻ p, ENNReal.ofReal (f (a i p.1) ^ 4) ∂(μ i).prod (seqL (N i)) ≤ ENNReal.ofReal (1 + C) :=
    mom4.mono fun i hi => by rw [(pair_lint (m2 i) (m3 i) q).1, (pair_marg (hΦ i) (hμ i) n (mg i)).1]; exact hi
  have hY : ∀ᶠ i in atTop, ∫⁻ p, ENNReal.ofReal (f (a i (run (Φ i) p.1 p.2 n)) ^ 4) ∂(μ i).prod (seqL (N i)) ≤
      ENNReal.ofReal (1 + C) :=
    mom4.mono fun i hi => by rw [(pair_lint (m2 i) (m3 i) q).2, (pair_marg (hΦ i) (hμ i) n (mg i)).2]; exact hi
  have h0 := four (gl V) (h8.trans (ENNReal.ofReal_le_ofReal b8))
  have i1 : ∀ {g : ℝ → ℝ}, Continuous g → ∫ y, g y ∂((gl V).map f) = ∫ x, g (f x) ∂gl V := fun {g} cg =>
    integral_map mf.aemeasurable cg.measurable.aestronglyMeasurable
  have fin := corr_lim m2 m3 lim hX hY
    (by rw [← p1, lintegral_map q measurable_fst] at h0; exact h0)
    (by rw [← p2, lintegral_map q measurable_snd] at h0; exact h0)
    (by
      have j1 := i1 (g := fun y => y ^ 2) (by fun_prop)
      have j2 := i1 (g := fun y => y) continuous_id
      rw [← p1, integral_map measurable_fst.aemeasurable (by fun_prop)] at j1 j2
      rw [j1, j2]; exact var)
    (by
      have j1 := i1 (g := fun y => y ^ 2) (by fun_prop)
      have j2 := i1 (g := fun y => y) continuous_id
      rw [← p2, integral_map measurable_snd.aemeasurable (by fun_prop)] at j1 j2
      rw [j1, j2]; exact var)
  have e := corr_map (Q := (gl V).prod (seqL (gl b))) (X := fun p => f p.1) (Y := fun p => f (run (G (mulL ρ)) p.1 p.2 n))
    (mf.comp measurable_fst) (mf.comp (measurable_run (G_meas _) n))
  rw [← e]
  exact fin

/-- **The limit of the autocorrelations** of the observable and of its square. -/
theorem lag_corr {ρ b V : ℝ} (hΦ : ∀ i, Measurable (Φ i)) (hμ : ∀ i, Stat (Φ i) (N i) (μ i)) (ma : ∀ i, Measurable (a i))
    (one : One Φ N μ a (mulL ρ) (gl b)) (start : ∀ u, Tendsto (fun i => ∫ s, ch u (a i s) ∂μ i) atTop (𝓝 (charFun (gl V) u)))
    (hV : 0 < V) (hb : 0 ≤ b) (h : ρ ^ 2 * V + b = V) {B : ℝ}
    (mom : ∀ᶠ i in atTop, ∫⁻ s, ENNReal.ofReal (a i s ^ 8) ∂μ i ≤ ENNReal.ofReal B) (n : ℕ) :
    Tendsto (fun i => corr ((μ i).prod (seqL (N i))) (fun p => a i p.1) fun p => a i (run (Φ i) p.1 p.2 n)) atTop (𝓝 (ρ ^ n)) ∧
    Tendsto (fun i => corr ((μ i).prod (seqL (N i))) (fun p => a i p.1 ^ 2) fun p => a i (run (Φ i) p.1 p.2 n) ^ 2) atTop
      (𝓝 ((ρ ^ n) ^ 2)) := by
  obtain ⟨m1, m2, m4⟩ := gl_moments hV.le
  obtain ⟨c1, c2⟩ := limit_corr hV hb h n
  constructor
  · rw [← c1]
    refine lag_fun hΦ hμ ma one start hV hb h mom n (f := fun x => x) continuous_id (fun x => ?_) ?_
    · nlinarith [sq_nonneg (x ^ 4 - 1), sq_nonneg (x ^ 4)]
    · rw [m1, m2]; simpa using hV
  · rw [← c2]
    refine lag_fun hΦ hμ ma one start hV hb h mom n (f := fun x => x ^ 2) (by fun_prop) (fun x => ?_) ?_
    · have : (x ^ 2) ^ 4 = x ^ 8 := by ring
      rw [this]; linarith
    · have e : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun x => by ring
      simp only [e]
      rw [m2, m4]; nlinarith [pow_pos hV 2]

end RTS.RadiusPair
