import RTS.Directional.Harris.HarrisExplicitRate
import RTS.Concentration.Coordinates.MeansFromFixedState

/-!
# Observables of a chain that are Markov chains (paper: `thm:observable-times`(i))

The chain is `s_{n+1} = Φ(s_n, ω_n)` with independent `ω_n` of law `N`. If the law of the next value of an observable `a` depends on
the state only through `a` (`Lump`), then `a` is a Markov chain with a kernel `ker`, and the law of its value after `k` steps from the
state `s` is the `k`-th power of the kernel at `a s` (`ker_run`). A drift condition for a weight that is a function of `a` and a common
part of the laws after `n₀` steps give geometric ergodicity for functions of `a`, with constants that do not depend on the state space
(`ergodic`).
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RTS.ObsLump

open CoordPath IatPath BiasHarris

variable {S Ω Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace Y]

/-- The law of the next value of the observable `a` depends on the state only through `a`. The map `sec` chooses a state. -/
structure Lump (Φ : S × Ω → S) (N : Measure Ω) (a : S → Y) (sec : Y → S) : Prop where
  mΦ : Measurable Φ
  ma : Measurable a
  ms : Measurable sec
  eq : ∀ s, a (sec (a s)) = a s
  law : ∀ s s', a s = a s' → ∀ f : Y → ℝ≥0∞, Measurable f → ∫⁻ ω, f (a (Φ (s, ω))) ∂N = ∫⁻ ω, f (a (Φ (s', ω))) ∂N

variable {Φ : S × Ω → S} {N : Measure Ω} [IsProbabilityMeasure N] {a : S → Y} {sec : Y → S}

theorem Lump.m1 (H : Lump Φ N a sec) (s : S) : Measurable fun ω => a (Φ (s, ω)) :=
  H.ma.comp (H.mΦ.comp measurable_prodMk_left)

/-- The transition kernel of the observable. -/
noncomputable def ker (H : Lump Φ N a sec) : Kernel Y Y where
  toFun y := N.map fun ω => a (Φ (sec y, ω))
  measurable' := by
    have m : Measurable fun p : Y × Ω => a (Φ (sec p.1, p.2)) :=
      H.ma.comp (H.mΦ.comp ((H.ms.comp measurable_fst).prodMk measurable_snd))
    refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
    have e : ∀ y, N.map (fun ω => a (Φ (sec y, ω))) t = ∫⁻ ω, t.indicator 1 (a (Φ (sec y, ω))) ∂N := fun y => by
      rw [← lintegral_indicator_one ht, lintegral_map (measurable_one.indicator ht) (H.m1 _)]
    simp only [e]
    exact ((measurable_one.indicator ht).comp m).lintegral_prod_right'

instance (H : Lump Φ N a sec) : IsMarkovKernel (ker H) :=
  ⟨fun y => (Measure.isProbabilityMeasure_map_iff (H.m1 (sec y)).aemeasurable).mpr inferInstance⟩

theorem ker_lint (H : Lump Φ N a sec) (s : S) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂ker H (a s) = Op Φ N (fun s => f (a s)) s := by
  change ∫⁻ y, f y ∂N.map (fun ω => a (Φ (sec (a s), ω))) = _
  rw [lintegral_map hf (H.m1 _)]
  exact H.law _ _ (H.eq s) f hf

/-- The mean over one step from any value. -/
theorem ker_sec (H : Lump Φ N a sec) (y : Y) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y', f y' ∂ker H y = Op Φ N (fun s => f (a s)) (sec y) := by
  change ∫⁻ y, f y ∂N.map (fun ω => a (Φ (sec y, ω))) = _
  rw [lintegral_map hf (H.m1 _)]; rfl

/-- **The observable is a Markov chain.** -/
theorem ker_run (H : Lump Φ N a sec) (k : ℕ) (s : S) : (ker H ^ k) (a s) = (seqL N).map fun ω => a (run Φ s ω k) := by
  induction k with
  | zero =>
    have h : (ker H ^ 0) (a s) = dirac (a s) := Kernel.id_apply _
    have e : (fun ω : ℕ → Ω => a (run Φ s ω 0)) = fun _ => a s := rfl
    rw [h, e, Measure.map_const, measure_univ, one_smul]
  | succ k ih =>
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have mr : ∀ k, Measurable fun ω : ℕ → Ω => a (run Φ s ω k) := fun k => H.ma.comp (measurable_from H.mΦ s k)
    rw [pow_apply', Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable, ih,
      lintegral_map (hf.lintegral_kernel) (mr k), lintegral_map hf (mr (k + 1))]
    have ls : ∫⁻ ω, f (a (run Φ s ω (k + 1))) ∂seqL N = ∫⁻ ω, Op Φ N (fun s => f (a s)) (run Φ s ω k) ∂seqL N :=
      lint_step H.mΦ s (hf.comp H.ma) k
    rw [ls]
    exact lintegral_congr fun ω => ker_lint H _ hf

/-- From the second step on the start enters through its value only, also for a value that no state has. -/
theorem ker_run_sec (H : Lump Φ N a sec) (k : ℕ) (y : Y) :
    (ker H ^ (k + 1)) y = (seqL N).map fun ω => a (run Φ (sec y) ω (k + 1)) := by
  have e : ker H y = ker H (a (sec y)) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [ker_lint H _ hf, ker_sec H _ hf]
  rw [BiasHarris.pow_apply, e, ← BiasHarris.pow_apply, ker_run]

theorem stat_ker (H : Lump Φ N a sec) {μ : Measure S} [IsProbabilityMeasure μ] (hμ : Stat Φ N μ) : ker H ∘ₘ μ.map a = μ.map a := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have l1 : ∫⁻ s, f (a s) ∂μ = ∫⁻ s, Op Φ N (fun s => f (a s)) s ∂μ := hμ.lint H.mΦ (hf.comp H.ma)
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable, lintegral_map (hf.lintegral_kernel) H.ma, lintegral_map hf H.ma,
    l1]
  exact lintegral_congr fun s => ker_lint H s hf

/-- **Geometric ergodicity of an observable**, with constants that depend on `lam`, `K`, `ε`, `n₀` and `R` only. -/
theorem ergodic [Nonempty Y] {lam K R ε : ℝ} (l0 : 0 ≤ lam) (l1 : lam < 1) (K0 : 0 < K) (ε0 : 0 < ε) {n₀ : ℕ} (hn : 1 ≤ n₀)
    (hR : 4 * (K / (1 - lam)) / (1 - lam) + 1 ≤ R) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω] {Φ : S × Ω → S} {N : Measure Ω}
      [IsProbabilityMeasure N] {a : S → Y} {sec : Y → S}, Lump Φ N a sec → ∀ W : S → ℝ, Measurable W → (∀ s, 1 ≤ W s) →
      (∀ s, W (sec (a s)) = W s) → (∀ s, ∫⁻ ω, ENNReal.ofReal (W (Φ (s, ω))) ∂N ≤ ENNReal.ofReal (lam * W s + K)) →
      (∃ η : Measure Y, ENNReal.ofReal ε ≤ η Set.univ ∧ ∀ s, W s ≤ R → η ≤ (seqL N).map fun ω => a (run Φ s ω n₀)) →
      (∀ μ μ' : Measure S, IsProbabilityMeasure μ → IsProbabilityMeasure μ' → Stat Φ N μ → Stat Φ N μ' → μ.map a = μ'.map a) ∧
      ∀ μ : Measure S, IsProbabilityMeasure μ → Stat Φ N μ → ∫⁻ s, ENNReal.ofReal (W s) ∂μ ≤ ENNReal.ofReal (K / (1 - lam)) ∧
        ∀ f : Y → ℝ, Measurable f → (∀ s, |f (a s)| ≤ W s) → ∀ k s,
          |∫ ω, f (a (run Φ s ω k)) ∂seqL N - ∫ s, f (a s) ∂μ| ≤ C * ρ ^ k * W s := by
  obtain ⟨C, ρ, C0, ρ0, ρ1, main⟩ := BiasHarris.ergodic (X := Y) l0 l1 K0 ε0 hn hR
  refine ⟨C, ρ, C0, ρ0, ρ1, ?_⟩
  intro S Ω _ _ Φ N _ a sec H W mW W1 Wa dr ⟨η, hη, small⟩
  have D : Drift (ker H) (fun y => W (sec y)) lam K := by
    refine ⟨mW.comp H.ms, fun y => W1 _, l0, l1, K0, fun y => ?_⟩
    have mV : Measurable fun y => ENNReal.ofReal (W (sec y)) := (mW.comp H.ms).ennreal_ofReal
    rw [ker_sec H y mV]
    refine le_trans (le_of_eq ?_) (dr (sec y))
    exact lintegral_congr fun ω => by simp only [Wa]
  obtain ⟨m, hm, sm, um, -, em⟩ := main (ker H) (fun y => W (sec y)) D ⟨η, hη, fun y hy => by
    obtain ⟨j, rfl⟩ : ∃ j, n₀ = j + 1 := ⟨n₀ - 1, by omega⟩
    rw [ker_run_sec]
    exact small _ hy⟩
  have push : ∀ μ : Measure S, IsProbabilityMeasure μ → Stat Φ N μ → μ.map a = m := fun μ _ hμ =>
    um _ ((Measure.isProbabilityMeasure_map_iff H.ma.aemeasurable).mpr inferInstance) (stat_ker H hμ)
  refine ⟨fun μ μ' p p' h h' => (push μ p h).trans (push μ' p' h').symm, fun μ hp hμ => ⟨?_, fun f mf hf k s => ?_⟩⟩
  · haveI : IsProbabilityMeasure (μ.map a) := (Measure.isProbabilityMeasure_map_iff H.ma.aemeasurable).mpr inferInstance
    have := D.moment (stat_ker H hμ)
    have mV : Measurable fun y => ENNReal.ofReal (W (sec y)) := (mW.comp H.ms).ennreal_ofReal
    rw [lintegral_map mV H.ma] at this
    refine le_trans (le_of_eq ?_) this
    exact lintegral_congr fun s => by simp only [Wa]
  · have mg : Measurable fun y => f (a (sec y)) := mf.comp (H.ma.comp H.ms)
    have := em (fun y => f (a (sec y))) mg (fun y => hf (sec y)) k (a s)
    have mr : Measurable fun ω : ℕ → Ω => a (run Φ s ω k) := H.ma.comp (measurable_from H.mΦ s k)
    rw [ker_run, ← push μ hp hμ, integral_map mr.aemeasurable mg.aestronglyMeasurable,
      integral_map H.ma.aemeasurable mg.aestronglyMeasurable] at this
    simpa only [H.eq, Wa] using this

/-- **Covariances** of functions of the observable that are bounded by the weight. -/
theorem cov_bound (hΦ : Measurable Φ) (ma : Measurable a) {W : S → ℝ} (mW : Measurable W) (W1 : ∀ s, 1 ≤ W s) {μ : Measure S}
    [IsProbabilityMeasure μ] (hμ : Stat Φ N μ) {B : ℝ} (hB : ∫⁻ s, ENNReal.ofReal (W s ^ 2) ∂μ ≤ ENNReal.ofReal B) {f g : Y → ℝ}
    (mf : Measurable f) (mg : Measurable g) (hf : ∀ s, |f (a s)| ≤ W s) (hg : ∀ s, |g (a s)| ≤ W s) {k : ℕ} {c : ℝ} (c0 : 0 ≤ c)
    (H : ∀ s, |∫ ω, g (a (run Φ s ω k)) ∂seqL N - ∫ s, g (a s) ∂μ| ≤ c * W s) (i : ℕ) :
    |cov[fun p : S × (ℕ → Ω) => f (a (run Φ p.1 p.2 i)), fun p => g (a (run Φ p.1 p.2 (i + k))); μ.prod (seqL N)]| ≤ c * |B| := by
  have W0 : ∀ s, 0 ≤ W s := fun s => zero_le_one.trans (W1 s)
  have mfa : Measurable fun s => f (a s) := mf.comp ma
  have mga : Measurable fun s => g (a s) := mg.comp ma
  have iW : Integrable (fun s => W s ^ 2) μ := ⟨(mW.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun s => sq_nonneg _)).mpr (hB.trans_lt ENNReal.ofReal_lt_top)⟩
  have vW : ∫ s, W s ^ 2 ∂μ ≤ |B| := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun s => sq_nonneg _) (mW.pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (abs_nonneg B) (hB.trans (ENNReal.ofReal_le_ofReal (le_abs_self B)))
  have mL : ∀ {q : S → ℝ}, Measurable q → (∀ s, |q s| ≤ W s) → MemLp q 2 μ := fun {q} mq hq => by
    rw [memLp_two_iff_integrable_sq mq.aestronglyMeasurable]
    refine iW.mono' (mq.pow_const 2).aestronglyMeasurable (.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (q s)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hq s) 2
  have one : ∀ {q : S → ℝ}, Measurable q → (∀ s, |q s| ≤ W s) → ∀ j, MemLp (fun p : S × (ℕ → Ω) => q (run Φ p.1 p.2 j)) 2
      (μ.prod (seqL N)) := fun {q} mq hq j => by
    have mr : Measurable fun p : S × (ℕ → Ω) => q (run Φ p.1 p.2 j) := mq.comp (measurable_run hΦ j)
    rw [memLp_two_iff_integrable_sq mr.aestronglyMeasurable]
    exact stat_integrable hΦ hμ (mq.pow_const 2).stronglyMeasurable
      ((memLp_two_iff_integrable_sq mq.aestronglyMeasurable).mp (mL mq hq)) j
  have F := one mfa hf
  have G := one mga hg
  have m2 : StronglyMeasurable fun q : S × S => f (a q.1) * g (a q.2) :=
    ((mfa.comp measurable_fst).mul (mga.comp measurable_snd)).stronglyMeasurable
  have e1 := stat_pair (N := N) hΦ hμ m2 i k
  have e2 := stat_one (N := N) hΦ hμ mfa.stronglyMeasurable i
  have e3 := stat_one (N := N) hΦ hμ mga.stronglyMeasurable (i + k)
  have ip : Integrable (fun p : S × (ℕ → Ω) => f (a p.1) * g (a (run Φ p.1 p.2 k))) (μ.prod (seqL N)) := (F 0).integrable_mul (G k)
  have ifa : Integrable (fun s => f (a s)) μ := (mL mfa hf).integrable (by norm_num)
  have e4 : ∫ p, f (a p.1) * g (a (run Φ p.1 p.2 k)) ∂μ.prod (seqL N) = ∫ s, f (a s) * ∫ ω, g (a (run Φ s ω k)) ∂seqL N ∂μ := by
    rw [integral_prod _ ip]
    exact integral_congr_ae (.of_forall fun s => integral_const_mul (f (a s)) fun ω => g (a (run Φ s ω k)))
  have ig : Integrable (fun s => f (a s) * ∫ ω, g (a (run Φ s ω k)) ∂seqL N) μ :=
    ip.integral_prod_left.congr (.of_forall fun s => integral_const_mul (f (a s)) fun ω => g (a (run Φ s ω k)))
  rw [covariance_eq_sub (F i) (G (i + k))]
  simp only [Pi.mul_apply]
  rw [e1, e2, e3, e4, ← integral_mul_const, ← integral_sub ig (ifa.mul_const _)]
  have b : ∀ s, ‖f (a s) * ∫ ω, g (a (run Φ s ω k)) ∂seqL N - f (a s) * ∫ s, g (a s) ∂μ‖ ≤ c * W s ^ 2 := fun s => by
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ W s * (c * W s) := mul_le_mul (hf s) (H s) (abs_nonneg _) (W0 s)
      _ = _ := by ring
  refine (norm_integral_le_of_norm_le (iW.const_mul c) (.of_forall b)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left vW c0

end RTS.ObsLump
