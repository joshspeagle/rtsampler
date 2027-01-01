import RTS.Paper.RayTracer.RefreshUnique
import RTS.Paper.RayTracer.Times
import RTS.Concentration.GeneralCovariance.CycleMomentsUniform
import RTS.Concentration.LimitMap.UniformDirectionCosine
import RTS.Langevin.SquareTimes.ObservableAutocorrelationTimes

/-!
# Autocorrelations at the full refreshes (`thm:s-refreshes`(ii), a statement of the Online Supplement)

The Online Supplement, for `π = N(0, I)`, standard normal errors, `σ² = 2γ_n/h`, and `D → ∞` and then `h → 0`:

> (ii) Let `γ_r = 0` and `ϑ > 0`, and let the direction be replaced by an independent uniform one after every `⌊ϑ/h⌋` steps. Let `𝒞` solve
> `𝒞'' + γ_n 𝒞' + 𝒞 = 0`, `𝒞(0) = 1`, `𝒞'(0) = 0`. Under stationary distributions […] The autocorrelations of `x₁` and `x₁²` at lag `j` converge to
> `𝒞(ϑ)^j` and `𝒞(ϑ)^{2j}`.

**Where to look.** `refresh_correlations` is the last sentence. `autocorrelation` is defined in `Times.lean`, and Algorithm 1 with its stationary
distributions in `Algorithm.lean`. One step of the chain is here a trajectory of `⌊ϑ/h⌋` steps that starts with a full refresh,
`trajectory true h 0 ŝ ⌊ϑ/h⌋₊`, and `x₁` is `⟪e, x⟫` with a vector `e` of length one.

**Steps of the proof.**
1. For every `h` and every `D ≥ 2` the positions at the refreshes have at most one stationary distribution (`RefreshUnique.unique`). Hence it is invariant
   under rotations.
2. Hence `x₁ = |x| w₁` with an independent uniform direction `w`, and `E |x₁|^p ≤ C_p E (|x|²/D)^{p/2}` (`coordinate_moment`). The archive bounds all moments of
   `|x|²/D` uniformly in `h` and `D` (`StepUCycle.refreshed`), so the eighth moments of `x₁` are bounded (`moment_bound`).
3. The values of `x₁` at two refreshes converge in distribution, for `D → ∞` (`refreshed_high`) and then `h → 0`
   (`CoordRefreshedMain.langevin_refreshed`). With the bounded moments the correlations of `x₁` and of `x₁²` converge too.
4. The limit is the stationary autoregression, whose autocorrelations are `𝒞(ϑ)^j` and `𝒞(ϑ)^{2j}` (`limit_corr`).

**Differences from the text.**
* "`D → ∞` and then `h → 0`" is written out with `ε`, a largest step `h₁` and a smallest dimension `D₁`.
* The equation for `𝒞` is written as a system for `𝒞` and `𝒞'`.
* The theorem also says that there are stationary distributions, and its limits are uniform over all stationary distributions and all coordinates.

**The conditions can hold.** They are conditions on numbers and the equation for `𝒞`, which is solved by the function `Langevin.C γ_n` of the archive
(`Langevin.hasDerivAt_C`, `Langevin.hasDerivAt_S`). The theorem gives the stationary distributions.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace RTS.Paper.RayTracer

open Sampler
open CoordPath (seqL cons)
open CoordCycleChain (cycK cycN)
open CoordRecord (recLaw)
open CoordBrownian (Good)
open CoordLangevinCycle (Gc gc inB)
open RadiusCorr (pairL)

/-! ### Correlations of a stationary chain -/

section Chains

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {Φ : S × Ω → S} {N : Measure Ω} [IsProbabilityMeasure N] {μ : Measure S}
  [IsProbabilityMeasure μ]

/-- Under a stationary distribution the correlation of two states depends on the lag only. -/
theorem corr_shift (mΦ : Measurable Φ) (st : CoordPath.Stat Φ N μ) {g : S → ℝ} (mg : Measurable g) (k : ℕ) :
    Langevin.corr (μ.prod (seqL N)) (fun p => g (CoordPath.run Φ p.1 p.2 1)) (fun p => g (CoordPath.run Φ p.1 p.2 (k + 1))) =
      Langevin.corr (μ.prod (seqL N)) (fun p => g p.1) fun p => g (CoordPath.run Φ p.1 p.2 k) := by
  have ms := IatPath.measurable_pair mΦ 1
  have m1 : Measurable fun p : S × (ℕ → Ω) => (g p.1, g (CoordPath.run Φ p.1 p.2 k)) :=
    (mg.comp measurable_fst).prodMk (mg.comp (CoordPath.measurable_run mΦ k))
  have m2 : Measurable fun p : S × (ℕ → Ω) => (g (CoordPath.run Φ p.1 p.2 1), g (CoordPath.run Φ p.1 p.2 (k + 1))) :=
    (mg.comp (CoordPath.measurable_run mΦ 1)).prodMk (mg.comp (CoordPath.measurable_run mΦ (k + 1)))
  have e : (fun p : S × (ℕ → Ω) => (g (CoordPath.run Φ p.1 p.2 1), g (CoordPath.run Φ p.1 p.2 (k + 1)))) =
      (fun p : S × (ℕ → Ω) => (g p.1, g (CoordPath.run Φ p.1 p.2 k))) ∘ fun p => (CoordPath.run Φ p.1 p.2 1, IatPath.shift 1 p.2) := by
    funext p
    simp only [Function.comp]
    rw [Nat.add_comm k 1, CoordPath.run_add]
    rfl
  have law : (μ.prod (seqL N)).map (fun p : S × (ℕ → Ω) => (g (CoordPath.run Φ p.1 p.2 1), g (CoordPath.run Φ p.1 p.2 (k + 1)))) =
      (μ.prod (seqL N)).map fun p : S × (ℕ → Ω) => (g p.1, g (CoordPath.run Φ p.1 p.2 k)) := by
    rw [e, ← Measure.map_map m1 ms, IatPath.stat_shift mΦ st 1]
  exact Langevin.corr_map (X := fun p : S × (ℕ → Ω) => g (CoordPath.run Φ p.1 p.2 1)) (Y := fun p : S × (ℕ → Ω) => g (CoordPath.run Φ p.1 p.2 (k + 1)))
    (X' := fun p : S × (ℕ → Ω) => g p.1) (Y' := fun p : S × (ℕ → Ω) => g (CoordPath.run Φ p.1 p.2 k)) m2.aemeasurable m1.aemeasurable law
    (f := fun x => x) measurable_id

/-- The variance of a function of a state does not depend on the time. -/
theorem var_run (mΦ : Measurable Φ) (st : CoordPath.Stat Φ N μ) {g : S → ℝ} (mg : Measurable g) (m : ℕ) :
    Var[fun p => g (CoordPath.run Φ p.1 p.2 m); μ.prod (seqL N)] = Var[g; μ] := by
  conv_rhs => rw [← RadiusPair.run_marg (N := N) mΦ st m]
  rw [variance_map mg.aemeasurable (CoordPath.measurable_run mΦ m).aemeasurable]
  rfl

/-- A constant does not change a correlation. -/
theorem corr_sub_const {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q] {X Y : Ξ → ℝ} (hX : Integrable X Q) (hY : Integrable Y Q)
    (a : ℝ) : Langevin.corr Q (fun p => X p - a) (fun p => Y p - a) = Langevin.corr Q X Y := by
  rw [Langevin.corr, Langevin.corr, covariance_sub_const_left hX, covariance_sub_const_right hY, variance_sub_const hX.aestronglyMeasurable,
    variance_sub_const hY.aestronglyMeasurable]

/-- **Geometric autocorrelations.** If one step multiplies the distance of `g` from its mean `a` by `r` on average, then the autocorrelation at the lag `k`
is `r^k`. -/
theorem corr_geometric (mΦ : Measurable Φ) (st : CoordPath.Stat Φ N μ) {g : S → ℝ} (mg : Measurable g) (hg : MemLp g 2 μ) {a r : ℝ}
    (H : ∀ s, ∫ w, (g (Φ (s, w)) - a) ∂N = r * (g s - a)) (z : ∫ s, g s ∂μ = a) (v : Var[g; μ] ≠ 0) (k : ℕ) :
    Langevin.corr (μ.prod (seqL N)) (fun p => g p.1) (fun p => g (CoordPath.run Φ p.1 p.2 k)) = r ^ k := by
  have mr := fun m => CoordPath.measurable_run mΦ m
  have l := fun m => RadiusPair.run_marg (N := N) mΦ st m
  obtain ⟨f, hf⟩ : ∃ f : S → ℝ, f = fun s => g s - a := ⟨_, rfl⟩
  have mf : Measurable f := by rw [hf]; exact mg.sub_const a
  have f2 : MemLp f 2 μ := by rw [hf]; exact hg.sub (memLp_const a)
  have zf : ∫ s, f s ∂μ = 0 := by
    rw [hf, integral_sub (hg.integrable (by norm_num)) (integrable_const a), z, integral_const, probReal_univ, one_smul, sub_self]
  have vf : Var[f; μ] = Var[g; μ] := by rw [hf]; exact variance_sub_const mg.aestronglyMeasurable a
  have L : ∀ m, MemLp (fun p : S × (ℕ → Ω) => f (CoordPath.run Φ p.1 p.2 m)) 2 (μ.prod (seqL N)) := fun m => by
    have b := f2
    rw [← l m] at b
    exact (memLp_map_measure_iff mf.aestronglyMeasurable (mr m).aemeasurable).mp b
  have I : ∀ m, ∫ p, f (CoordPath.run Φ p.1 p.2 m) ∂μ.prod (seqL N) = 0 := fun m => by
    rw [← zf]
    conv_rhs => rw [← l m]
    rw [integral_map (mr m).aemeasurable mf.aestronglyMeasurable]
  have L0 : MemLp (fun p : S × (ℕ → Ω) => f p.1) 2 (μ.prod (seqL N)) := L 0
  have I0 : ∫ p, f p.1 ∂μ.prod (seqL N) = 0 := I 0
  have V0 : Var[fun p => f p.1; μ.prod (seqL N)] = Var[f; μ] := var_run mΦ st mf 0
  have c : ∫ p, f p.1 * f (CoordPath.run Φ p.1 p.2 k) ∂μ.prod (seqL N) = r ^ k * Var[f; μ] := by
    rw [CoordRecords.geometric mΦ st mf f2 mf f2 (fun s => by rw [hf]; exact H s) k, variance_eq_sub f2, zf]
    congr 1
    rw [zero_pow two_ne_zero, sub_zero]
    exact integral_congr_ae (.of_forall fun s => (pow_two (f s)).symm)
  have k1 : Langevin.corr (μ.prod (seqL N)) (fun p => f p.1) (fun p => f (CoordPath.run Φ p.1 p.2 k)) = r ^ k := by
    have cv : cov[fun p => f p.1, fun p => f (CoordPath.run Φ p.1 p.2 k); μ.prod (seqL N)] = r ^ k * Var[f; μ] := by
      rw [covariance_eq_sub L0 (L k), I0, zero_mul, sub_zero]
      exact c
    rw [Langevin.corr, cv, V0, var_run mΦ st mf k, Real.sqrt_mul_self (variance_nonneg _ _), vf, mul_div_assoc, div_self v, mul_one]
  have G : ∀ m, Integrable (fun p : S × (ℕ → Ω) => g (CoordPath.run Φ p.1 p.2 m)) (μ.prod (seqL N)) := fun m => by
    have b := hg.integrable (by norm_num)
    rw [← l m] at b
    exact (integrable_map_measure mg.aestronglyMeasurable (mr m).aemeasurable).mp b
  rw [← k1, hf]
  exact (corr_sub_const (G 0) (G k) a).symm

/-- The autocorrelation of `Times.lean` in the notation of the archive, between the times `1` and `k + 1`. -/
theorem autocorrelation_run {F : S → Ω → S} (mF : Measurable fun p : S × Ω => F p.1 p.2) (st : Stationary F N μ) {g : S → ℝ} (mg : Measurable g) (k : ℕ) :
    autocorrelation F N μ g k = Langevin.corr (runLaw μ N) (fun q => g (path F q.1 q.2 1)) fun q => g (path F q.1 q.2 (k + 1)) := by
  have s : CoordPath.Stat (fun p : S × Ω => F p.1 p.2) N μ := st.step
  have h := corr_shift mF s mg k
  simp only [path_run]
  refine Eq.trans ?_ h.symm
  simp only [autocorrelation, path_run]
  rfl

end Chains

/-! ### The limit of the chain -/

section Limit

/-- **The equation of the oscillator has one solution**, which is the function of the archive. -/
theorem oscillator_unique {γ : ℝ} (hγ : 0 ≤ γ) {c c' : ℝ → ℝ} (h1 : ∀ t, HasDerivAt c (c' t) t) (h2 : ∀ t, HasDerivAt c' (-γ * c' t - c t) t)
    (c0 : c 0 = 1) (c0' : c' 0 = 0) {t : ℝ} (ht : 0 ≤ t) : c t = Langevin.C γ t := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ → ℝ, d = fun t => c t - Langevin.C γ t := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d' : ℝ → ℝ, d' = fun t => c' t + Langevin.S γ t := ⟨_, rfl⟩
  have D1 : ∀ t, HasDerivAt d (d' t) t := fun t => by
    rw [hd, hd']; exact ((h1 t).sub (Langevin.hasDerivAt_C γ t)).congr_deriv (by ring)
  have D2 : ∀ t, HasDerivAt d' (-γ * d' t - d t) t := fun t => by
    rw [hd, hd']; exact ((h2 t).add (Langevin.hasDerivAt_S γ t)).congr_deriv (by ring)
  have D3 : ∀ t, HasDerivAt (fun t => d t ^ 2 + d' t ^ 2) (-(2 * γ * d' t ^ 2)) t := fun t =>
    (((D1 t).pow 2).add ((D2 t).pow 2)).congr_deriv (by ring)
  have m := antitone_of_hasDerivAt_nonpos D3 fun t => by
    have : 0 ≤ 2 * γ * d' t ^ 2 := by positivity
    simpa using this
  have k := m ht
  have e0 : d 0 = 0 := by rw [hd]; simp [c0, Langevin.C_zero]
  have e0' : d' 0 = 0 := by rw [hd']; simp [c0', Langevin.S_zero]
  simp only [e0, e0'] at k
  have z : d t = 0 := by nlinarith [sq_nonneg (d t), sq_nonneg (d' t)]
  rw [hd] at z
  exact sub_eq_zero.mp z

variable {γ ϑ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {c : Fin 1 → ℝ}

/-- One standard normal coordinate. -/
theorem coordinate_law : HasLaw (fun x : Fin 1 → ℝ => x 0) (gaussianReal 0 1) (Measure.pi fun _ : Fin 1 => Reference.gauss ℝ 1) := by
  rw [CoordRecords.gauss_line]
  exact (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).hasLaw

/-- **The autocorrelations of the limit process** at the refreshes. -/
theorem limit_corr (hB : Good B P) (hγ : 0 < γ) (h0 : 0 < ϑ) (hc : c 0 ^ 2 = 2 * γ) (j : ℕ) :
    Langevin.corr ((Measure.pi fun _ : Fin 1 => Reference.gauss ℝ 1).prod (seqL (inB (Measure.dirac ()) P 1)))
        (fun p => CoordPath.run (Gc γ c B fun _ : Unit => ϑ) p.1 p.2 1 0) (fun p => CoordPath.run (Gc γ c B fun _ : Unit => ϑ) p.1 p.2 (j + 1) 0) =
      Langevin.C γ ϑ ^ j ∧
    Langevin.corr ((Measure.pi fun _ : Fin 1 => Reference.gauss ℝ 1).prod (seqL (inB (Measure.dirac ()) P 1)))
        (fun p => CoordPath.run (Gc γ c B fun _ : Unit => ϑ) p.1 p.2 1 0 ^ 2) (fun p => CoordPath.run (Gc γ c B fun _ : Unit => ϑ) p.1 p.2 (j + 1) 0 ^ 2) =
      Langevin.C γ ϑ ^ (2 * j) ∧
    Var[fun p => CoordPath.run (Gc γ c B fun _ : Unit => ϑ) p.1 p.2 1 0;
      (Measure.pi fun _ : Fin 1 => Reference.gauss ℝ 1).prod (seqL (inB (Measure.dirac ()) P 1))] ≠ 0 ∧
    Var[fun p => CoordPath.run (Gc γ c B fun _ : Unit => ϑ) p.1 p.2 1 0 ^ 2;
      (Measure.pi fun _ : Fin 1 => Reference.gauss ℝ 1).prod (seqL (inB (Measure.dirac ()) P 1))] ≠ 0 := by
  have hc' : ∀ i : Fin 1, c i ^ 2 = 2 * γ := fun i => by rw [Subsingleton.elim i 0]; exact hc
  have mG := CoordLangevinCycle.measurable_Gc (c := c) (ang := fun _ : Unit => ϑ) hB hγ measurable_const
  have st := CoordLangevinCycle.stat_one (Λ := Measure.dirac ()) (r := 1) (c := c) (ang := fun _ : Unit => ϑ) hB hγ measurable_const (fun _ => h0) hc'
  have hl := coordinate_law
  have m1 : Measurable fun x : Fin 1 → ℝ => x 0 := measurable_pi_apply 0
  have m2 : Measurable fun x : Fin 1 → ℝ => x 0 ^ 2 := m1.pow_const 2
  have l1 : MemLp (fun x : Fin 1 → ℝ => x 0) 2 (Measure.pi fun _ : Fin 1 => Reference.gauss ℝ 1) := (CoordRecords.moments (r := 1) 0).1
  have l2 := EnergyLaw.memLp_sq hl
  have v1 : Var[fun x : Fin 1 → ℝ => x 0; Measure.pi fun _ : Fin 1 => Reference.gauss ℝ 1] ≠ 0 := by
    rw [hl.variance_eq, variance_id_gaussianReal]; simp
  have v2 : Var[fun x : Fin 1 → ℝ => x 0 ^ 2; Measure.pi fun _ : Fin 1 => Reference.gauss ℝ 1] ≠ 0 := by
    rw [EnergyLaw.var_sq hl]; norm_num
  have a := fun x => CoordRecords.autoregression (Λ := Measure.dirac ()) (c := c) (ang := fun _ : Unit => ϑ) hB hγ measurable_const h0 (fun _ => le_rfl) hc' x 0
  simp only [integral_const, probReal_univ, one_smul] at a
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [corr_shift mG st m1 j]
    refine corr_geometric mG st m1 l1 (a := 0) (fun s => ?_) ?_ v1 j
    · simp only [sub_zero]; exact (a s).1
    · rw [hl.integral_eq, integral_id_gaussianReal]
  · rw [corr_shift mG st m2 j, pow_mul]
    exact corr_geometric mG st m2 l2 (a := 1) (fun s => (a s).2) (EnergyLaw.mean_sq hl) v2 j
  · rw [var_run mG st m1 1]; exact v1
  · rw [var_run mG st m2 1]; exact v2

end Limit

/-! ### The moments of a coordinate -/

section Moments

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The moments of a coordinate** under a distribution that is invariant under rotations. The position `X = x/√D` is in the units of the archive, and the
constant is the square root of the moment of order `2p` of `N(0, 1)`. -/
theorem coordinate_moment (hD : 2 ≤ Module.finrank ℝ E) {μ : Measure E} [IsProbabilityMeasure μ] (inv : ∀ g : E ≃ₗᵢ[ℝ] E, μ.map g = μ) {e : E} (he : ‖e‖ = 1)
    (p : ℕ) : ∫⁻ X, ENNReal.ofReal (|√(dim E) * ⟪e, X⟫| ^ p) ∂μ ≤ ∫⁻ X, ENNReal.ofReal (√(RadiusCos.mN p) * ‖X‖ ^ p) ∂μ := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have d0 : 0 < √(dim E) := root_pos hD
  have dd : √(dim E) ^ 2 = Module.finrank ℝ E := Real.sq_sqrt (Nat.cast_nonneg _)
  have mf : ∀ u : E, Measurable fun X : E => ENNReal.ofReal (|√(dim E) * ⟪u, X⟫| ^ p) := fun u => by fun_prop
  -- all directions give the same number
  have same : ∀ u : Dir E, ∫⁻ X, ENNReal.ofReal (|√(dim E) * ⟪(u : E), X⟫| ^ p) ∂μ = ∫⁻ X, ENNReal.ofReal (|√(dim E) * ⟪e, X⟫| ^ p) ∂μ := fun u => by
    obtain ⟨g, hg, -⟩ := TextNoiseSym.exists_refl (a := e) (b := (u : E)) (by rw [he, mem_sphere_zero_iff_norm.mp u.2])
    conv_lhs => rw [← inv g]
    rw [lintegral_map (mf u) g.continuous.measurable]
    refine lintegral_congr fun X => ?_
    rw [← hg, g.inner_map_map]
  have sw : Measurable fun q : Dir E × E => ENNReal.ofReal (|√(dim E) * ⟪(q.1 : E), q.2⟫| ^ p) := by fun_prop
  -- the mean over a uniform direction
  have one : ∀ X : E, ∫⁻ u : Dir E, ENNReal.ofReal (|√(dim E) * ⟪(u : E), X⟫| ^ p) ∂unif E ≤ ENNReal.ofReal (√(RadiusCos.mN p) * ‖X‖ ^ p) := fun X => by
    have c := RadiusCos.cos_abs X p d0 dd
    calc ∫⁻ u : Dir E, ENNReal.ofReal (|√(dim E) * ⟪(u : E), X⟫| ^ p) ∂unif E
        = ENNReal.ofReal (√(dim E) ^ p) * ∫⁻ u : Dir E, ENNReal.ofReal (|⟪(u : E), X⟫| ^ p) ∂unif E := by
          rw [← lintegral_const_mul _ (by fun_prop)]
          refine lintegral_congr fun u => ?_
          rw [abs_mul, mul_pow, abs_of_pos d0, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (√(dim E) ^ p) * ENNReal.ofReal (√(RadiusCos.mN p) * (‖X‖ * (1 / √(dim E))) ^ p) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have : √(dim E) ^ p * (1 / √(dim E)) ^ p = 1 := by rw [← mul_pow, mul_one_div_cancel d0.ne', one_pow]
          rw [mul_pow]
          linear_combination √(RadiusCos.mN p) * ‖X‖ ^ p * this
  calc ∫⁻ X, ENNReal.ofReal (|√(dim E) * ⟪e, X⟫| ^ p) ∂μ = ∫⁻ u : Dir E, ∫⁻ X, ENNReal.ofReal (|√(dim E) * ⟪(u : E), X⟫| ^ p) ∂μ ∂unif E := by
        simp only [same, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ X, ∫⁻ u : Dir E, ENNReal.ofReal (|√(dim E) * ⟪(u : E), X⟫| ^ p) ∂unif E ∂μ := lintegral_lintegral_swap sw.aemeasurable
    _ ≤ _ := lintegral_mono one

/-- The eighth power in terms of the distance of the square from one. -/
theorem eighth_le (r : ℝ) : r ^ 8 ≤ 8 * (1 + |r ^ 2 - 1| ^ 4) := by
  obtain ⟨t, ht⟩ : ∃ t, t = |r ^ 2 - 1| := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; exact abs_nonneg _
  have a : r ^ 2 ≤ 1 + t := by rw [ht]; linarith [le_abs_self (r ^ 2 - 1)]
  have b : r ^ 8 ≤ (1 + t) ^ 4 := by
    have := pow_le_pow_left₀ (sq_nonneg r) a 4
    calc r ^ 8 = (r ^ 2) ^ 4 := by ring
      _ ≤ _ := this
  have c : 0 ≤ (t - 1) ^ 2 * (7 * t ^ 2 + 10 * t + 7) := by positivity
  rw [← ht]
  nlinarith [c, b]

/-- **The moments of `x₁` at the refreshes**: those of the order eight are bounded uniformly in the step and in the dimension. There are also stationary
distributions. -/
theorem moment_bound {γn ϑ : ℝ} (gn : 0 < γn) (t0 : 0 < ϑ) : ∃ (h₀ : ℝ) (D₀ : ℕ) (C : ℝ), 0 < h₀ ∧ 0 ≤ C ∧ ∀ h σ : ℝ, 0 < h → h ≤ h₀ → 0 < σ →
    noiseFriction σ h = γn → ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E →
        (∃ μ, StationaryLaw (trajectory true h 0 (noisy (fun y => -y) σ) ⌊ϑ / h⌋₊) (trajectoryDraws E) μ) ∧
        ∀ μ, StationaryLaw (trajectory true h 0 (noisy (fun y => -y) σ) ⌊ϑ / h⌋₊) (trajectoryDraws E) μ → ∀ e : E, ‖e‖ = 1 →
          ∫⁻ z, ENNReal.ofReal (⟪e, z.1⟫ ^ 8) ∂μ ≤ ENNReal.ofReal C := by
  obtain ⟨h₀, C₀, Rs, h00, h01, -, -, H⟩ := StepUCycle.refreshed gn (half_pos t0)
  obtain ⟨D₀, ex, mom⟩ := H 1
  obtain ⟨C, C0, M⟩ := mom 4 (by norm_num)
  refine ⟨min h₀ (ϑ / 2), max 16 ⌈D₀⌉₊, √(RadiusCos.mN 8) * 8 * (1 + C * 16), lt_min h00 (half_pos t0), by positivity,
    fun h σ h0 hh s0 hf E _ _ _ _ _ hD => ?_⟩
  have D16 : 16 ≤ Module.finrank ℝ E := (le_max_left _ _).trans hD
  have D2 : 2 ≤ Module.finrank ℝ E := le_trans (by norm_num) D16
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have d0 : 0 < √(dim E) := root_pos D2
  have dd : √(dim E) ^ 2 = dim E := Real.sq_sqrt (Nat.cast_nonneg _)
  have big : D₀ ≤ √(dim E) ^ 2 := by rw [dd]; exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hD)
  have p : StepDrift.Par E h σ 0 √(dim E) (dim E / (dim E - 1)) 0 := by
    simpa using par_of (E := E) D16 h0 s0 (γr := 0) le_rfl (T := 0) (by ring)
  have ka : ∀ _ : Unit, ϑ / 2 ≤ (⌊ϑ / h⌋₊ : ℝ) * h := fun _ => CoordRefreshedMain.steps_lower h0 (hh.trans (min_le_right _ _)) le_rfl
  have hh0 : h ≤ h₀ := hh.trans (min_le_left _ _)
  refine ⟨?_, fun μ hμ e he => ?_⟩
  · obtain ⟨ν, _, st⟩ := ex E 1 h σ √(dim E) (dim E / (dim E - 1)) p (sq_of_friction hf) CoordNoise.nrm_one hh0 big Unit (fun _ => ⌊ϑ / h⌋₊) ka (Measure.dirac ())
    exact exists_stationary D2 h0 σ _ st
  · have := hμ.prob
    have pν : IsProbabilityMeasure (μ.map (unitPosition (E := E))) := (Measure.isProbabilityMeasure_map_iff unitPosition_meas.aemeasurable).mpr inferInstance
    have st := positions_stationary D2 h0 σ ⌊ϑ / h⌋₊ hμ.toStationary
    -- a trajectory has at least one step, so the distribution of the positions is invariant under rotations
    obtain ⟨k, hk⟩ : ∃ k, ⌊ϑ / h⌋₊ = k + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun z => ?_
      have := ka ()
      rw [z, Nat.cast_zero, zero_mul] at this
      linarith
    have D1 : (1 : ℝ) < dim E := by exact_mod_cast (by omega : 1 < Module.finrank ℝ E)
    have τ0 : dim E / (dim E - 1) * h * (σ / √(dim E)) ≠ 0 := by
      have : 0 < dim E - 1 := by linarith
      have : 0 < dim E := by linarith
      positivity
    have inv : ∀ g : E ≃ₗᵢ[ℝ] E, (μ.map (unitPosition (E := E))).map g = μ.map unitPosition :=
      fun g => RefreshUnique.rotation_invariant D2 h0 τ0 k (by rw [← hk]; exact st) g
    -- the moments of the squared radius
    have m := (M E 1 h σ √(dim E) (dim E / (dim E - 1)) p (sq_of_friction hf) CoordNoise.nrm_one hh0 big Unit (fun _ => ⌊ϑ / h⌋₊) ka (Measure.dirac ()) _ pν st).1.2
    have d1 : 1 / √(dim E) ≤ 1 := by rw [div_le_one d0]; exact Real.one_le_sqrt.mpr D1.le
    have s2 : h + 1 / √(dim E) ≤ 2 := by linarith [hh0.trans h01]
    have e4 : ∀ x : ℝ, x ^ (4 : ℝ) = x ^ (4 : ℕ) := fun x => by exact_mod_cast Real.rpow_natCast x 4
    simp only [e4] at m
    have m' : ∫⁻ X, ENNReal.ofReal (|‖X‖ ^ 2 - 1| ^ 4) ∂μ.map (unitPosition (E := E)) ≤ ENNReal.ofReal (C * 16) := by
      refine m.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ C0))
      have := pow_le_pow_left₀ (by positivity) s2 4
      linarith
    have f8 : ∀ X : E, ENNReal.ofReal (√(RadiusCos.mN 8) * ‖X‖ ^ 8) ≤ ENNReal.ofReal (√(RadiusCos.mN 8) * 8) * (1 + ENNReal.ofReal (|‖X‖ ^ 2 - 1| ^ 4)) := fun X => by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_left (eighth_le ‖X‖) (Real.sqrt_nonneg (RadiusCos.mN 8))
      linarith
    calc ∫⁻ z, ENNReal.ofReal (⟪e, z.1⟫ ^ 8) ∂μ = ∫⁻ X, ENNReal.ofReal (|√(dim E) * ⟪e, X⟫| ^ 8) ∂μ.map (unitPosition (E := E)) := by
          rw [lintegral_map (by fun_prop) unitPosition_meas]
          refine lintegral_congr fun z => ?_
          rw [unitPosition, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ d0.ne', one_mul, Even.pow_abs (by decide)]
      _ ≤ ∫⁻ X, ENNReal.ofReal (√(RadiusCos.mN 8) * ‖X‖ ^ 8) ∂μ.map (unitPosition (E := E)) := coordinate_moment D2 inv he 8
      _ ≤ ∫⁻ X, ENNReal.ofReal (√(RadiusCos.mN 8) * 8) * (1 + ENNReal.ofReal (|‖X‖ ^ 2 - 1| ^ 4)) ∂μ.map (unitPosition (E := E)) := lintegral_mono f8
      _ = ENNReal.ofReal (√(RadiusCos.mN 8) * 8) * (1 + ∫⁻ X, ENNReal.ofReal (|‖X‖ ^ 2 - 1| ^ 4) ∂μ.map (unitPosition (E := E))) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (√(RadiusCos.mN 8) * 8) * (1 + ENNReal.ofReal (C * 16)) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul (by positivity)]

end Moments

/-! ### The two limits -/

section Limits

/-- The first and the last of the values. -/
def firstLast {j : ℕ} (y : Fin (j + 1) → ℝ) : ℝ × ℝ := (y 0, y (Fin.last j))

theorem firstLast_cont {j : ℕ} : Continuous (firstLast (j := j)) := by unfold firstLast; fun_prop

/-- **A diagonal sequence** for two limits, one after the other. -/
theorem diagonal {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] {a : ℕ → ℕ → X} {b : ℕ → X} {x : X}
    (h1 : ∀ n, Tendsto (a n) atTop (𝓝 (b n))) (h2 : Tendsto b atTop (𝓝 x)) : ∃ i : ℕ → ℕ, Tendsto (fun n => a n (i n)) atTop (𝓝 x) := by
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  have h : ∀ n : ℕ, ∃ i, dist (b n) (a n i) < 1 / ((n : ℝ) + 1) := fun n =>
    ((Metric.tendsto_nhds.mp (h1 n) _ Nat.one_div_pos_of_nat).exists).imp fun i hi => by rwa [dist_comm]
  choose i hi using h
  exact ⟨i, h2.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (hi n).le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩

/-- **The limit `D → ∞` at a fixed step** for the values of `x₁` at two refreshes. -/
theorem pair_high {h σ : ℝ} (h0 : 0 < h) (s0 : 0 < σ) (K : ℕ) {j : ℕ} {ρ : ProbabilityMeasure (Fin (j + 1) → (Fin 1 → ℝ) × (Fin 1 → Fin 0 → Fin 2 → ℝ))}
    (H : CoordRefreshHigh.HighDimR h σ (fun _ : Unit => K) (Measure.dirac ()) (fun _ : Fin 1 => 1) (Fin.elim0 : Fin 0 → ℕ) j ρ) {E : ℕ → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)]
    [∀ i, BorelSpace (E i)] {e : ∀ i, E i} (he : ∀ i, ‖e i‖ = 1) {μ : ∀ i, Measure (State (E i))} [∀ i, IsProbabilityMeasure (μ i)]
    (hE : Tendsto (fun i => Module.finrank ℝ (E i)) atTop atTop)
    (st : ∀ i, StationaryLaw (trajectory true h 0 (noisy (fun y => -y) σ) K) (trajectoryDraws (E i)) (μ i)) :
    Tendsto (fun i => pairL (runLaw (μ i) (trajectoryDraws (E i))) (fun q => ⟪e i, (path (trajectory true h 0 (noisy (fun y => -y) σ) K) q.1 q.2 1).1⟫)
      fun q => ⟪e i, (path (trajectory true h 0 (noisy (fun y => -y) σ) K) q.1 q.2 (j + 1)).1⟫) atTop (𝓝 ((ρ.map endValues).map firstLast)) := by
  have t := ((refreshed_high h0 s0 K H he hE st).continuous_comp firstLast_cont).tendsto
  refine (t.congr fun i => Subtype.ext ?_).trans_eq (congrArg 𝓝 (Subtype.ext ?_))
  · rfl
  · rfl

/-- The squares of two values that converge in distribution. -/
theorem pair_sq {Ξ : ℕ → Type*} [∀ i, MeasurableSpace (Ξ i)] {Q : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (Q i)] {Ξ₀ : Type*} [MeasurableSpace Ξ₀]
    {Q₀ : Measure Ξ₀} [IsProbabilityMeasure Q₀] {X Y : ∀ i, Ξ i → ℝ} (mX : ∀ i, Measurable (X i)) (mY : ∀ i, Measurable (Y i)) {X₀ Y₀ : Ξ₀ → ℝ}
    (mX₀ : Measurable X₀) (mY₀ : Measurable Y₀) (T : Tendsto (fun i => pairL (Q i) (X i) (Y i)) atTop (𝓝 (pairL Q₀ X₀ Y₀))) :
    Tendsto (fun i => pairL (Q i) (fun ω => X i ω ^ 2) fun ω => Y i ω ^ 2) atTop (𝓝 (pairL Q₀ (fun ω => X₀ ω ^ 2) fun ω => Y₀ ω ^ 2)) := by
  have cs : Continuous fun z : ℝ × ℝ => (z.1 ^ 2, z.2 ^ 2) := by fun_prop
  refine ((ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ T cs).congr fun i => Subtype.ext ?_).trans_eq (congrArg 𝓝 (Subtype.ext ?_))
  · exact Measure.map_map cs.measurable ((mX i).prodMk (mY i))
  · exact Measure.map_map cs.measurable (mX₀.prodMk mY₀)

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {N : Measure Ω} [IsProbabilityMeasure N] {μ : Measure S} [IsProbabilityMeasure μ] {F : S → Ω → S}

theorem lintegral_path (mF : Measurable fun p : S × Ω => F p.1 p.2) (st : Stationary F N μ) {f : S → ℝ≥0∞} (mf : Measurable f) (m : ℕ) :
    ∫⁻ q, f (path F q.1 q.2 m) ∂runLaw μ N = ∫⁻ z, f z ∂μ := by
  have s : CoordPath.Stat (fun p : S × Ω => F p.1 p.2) N μ := st.step
  conv_rhs => rw [← RadiusPair.run_marg (N := N) mF s m]
  rw [lintegral_map mf (CoordPath.measurable_run mF m)]
  simp only [path_run]
  rfl

theorem var_path (mF : Measurable fun p : S × Ω => F p.1 p.2) (st : Stationary F N μ) {g : S → ℝ} (mg : Measurable g) (m : ℕ) :
    Var[fun q => g (path F q.1 q.2 m); runLaw μ N] = Var[g; μ] := by
  have s : CoordPath.Stat (fun p : S × Ω => F p.1 p.2) N μ := st.step
  simp only [path_run]
  exact var_run mF s mg m

end Limits

/-! ### The theorem -/

/-- **Autocorrelations at the full refreshes** (`thm:s-refreshes`(ii) of the Online Supplement, last sentence). -/
theorem refresh_correlations {γn ϑ : ℝ} (gn : 0 < γn) (t0 : 0 < ϑ)
    -- Let `𝒞` solve `𝒞'' + γ_n 𝒞' + 𝒞 = 0` with `𝒞(0) = 1` and `𝒞'(0) = 0`.
    {c c' : ℝ → ℝ} (h1 : ∀ t, HasDerivAt c (c' t) t) (h2 : ∀ t, HasDerivAt c' (-γn * c' t - c t) t) (c0 : c 0 = 1) (c0' : c' 0 = 0)
    -- For every lag `j` and every `ε > 0`, every small step `h` and every large dimension
    (j : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h σ : ℝ, 0 < h → h ≤ h₁ → 0 < σ → noiseFriction σ h = γn → ∃ D₁ : ℕ,
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E], D₁ ≤ Module.finrank ℝ E →
        -- there are stationary distributions of the chain with a full refresh after every `⌊ϑ/h⌋` steps,
        (∃ μ, StationaryLaw (trajectory true h 0 (noisy (fun y => -y) σ) ⌊ϑ / h⌋₊) (trajectoryDraws E) μ) ∧
        -- and under each of them the autocorrelations of `x₁` and `x₁²` at the lag `j` are close to `𝒞(ϑ)^j` and `𝒞(ϑ)^{2j}`.
        ∀ μ, StationaryLaw (trajectory true h 0 (noisy (fun y => -y) σ) ⌊ϑ / h⌋₊) (trajectoryDraws E) μ → ∀ e : E, ‖e‖ = 1 →
          |autocorrelation (trajectory true h 0 (noisy (fun y => -y) σ) ⌊ϑ / h⌋₊) (trajectoryDraws E) μ (fun z => ⟪e, z.1⟫) j - c ϑ ^ j| ≤ ε ∧
          |autocorrelation (trajectory true h 0 (noisy (fun y => -y) σ) ⌊ϑ / h⌋₊) (trajectoryDraws E) μ (fun z => ⟪e, z.1⟫ ^ 2) j - c ϑ ^ (2 * j)| ≤ ε := by
  rw [oscillator_unique gn.le h1 h2 c0 c0' t0.le]
  obtain ⟨h₀, D₀, C, h00, C0, M⟩ := moment_bound gn t0
  obtain ⟨Ω, _, P, B, _, hB⟩ := CoordBrownian.exists_good
  obtain ⟨hL, hL0, L⟩ := CoordRefreshedMain.langevin_refreshed gn t0 le_rfl
  -- otherwise there are steps `h n → 0` and for each of them chains of increasing dimension that violate the claim
  by_contra hc
  push Not at hc
  have pos : ∀ n : ℕ, 0 < min (min h₀ hL) (1 / ((n : ℝ) + 1)) := fun n => lt_min (lt_min h00 hL0) Nat.one_div_pos_of_nat
  choose h σ hp hh s0 hf bad using fun n : ℕ => hc _ (pos n)
  have le0 : ∀ n, h n ≤ h₀ := fun n => (hh n).trans ((min_le_left _ _).trans (min_le_left _ _))
  have leL : ∀ n, h n ≤ hL := fun n => (hh n).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hl : Tendsto h atTop (𝓝 0) :=
    squeeze_zero (fun n => (hp n).le) (fun n => (hh n).trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
  have bad' : ∀ n i : ℕ, ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : FiniteDimensional ℝ E) (_ : MeasurableSpace E)
      (_ : BorelSpace E), D₀ ≤ Module.finrank ℝ E ∧ i ≤ Module.finrank ℝ E ∧
        ∃ μ, StationaryLaw (trajectory true (h n) 0 (noisy (fun y => -y) (σ n)) ⌊ϑ / h n⌋₊) (trajectoryDraws E) μ ∧ ∃ e : E, ‖e‖ = 1 ∧
          (|autocorrelation (trajectory true (h n) 0 (noisy (fun y => -y) (σ n)) ⌊ϑ / h n⌋₊) (trajectoryDraws E) μ (fun z => ⟪e, z.1⟫) j -
              Langevin.C γn ϑ ^ j| ≤ ε →
            ε < |autocorrelation (trajectory true (h n) 0 (noisy (fun y => -y) (σ n)) ⌊ϑ / h n⌋₊) (trajectoryDraws E) μ (fun z => ⟪e, z.1⟫ ^ 2) j -
              Langevin.C γn ϑ ^ (2 * j)|) := fun n i => by
    obtain ⟨E, i1, i2, i3, i4, i5, hD, H⟩ := bad n (max D₀ i)
    exact ⟨E, i1, i2, i3, i4, i5, (le_max_left _ _).trans hD, (le_max_right _ _).trans hD,
      H (M (h n) (σ n) (hp n) (le0 n) (s0 n) (hf n) E ((le_max_left _ _).trans hD)).1⟩
  choose E i1 i2 i3 i4 i5 hD hi μ st e he big using bad'
  have pr : ∀ n i, IsProbabilityMeasure (μ n i) := fun n i => (st n i).prob
  -- the two limits
  have hc1 : ∀ _ : Fin 1, (√(2 * γn) * (1 : ℝ)) ^ 2 = 2 * γn := fun _ => by rw [mul_one]; exact Real.sq_sqrt (by positivity)
  obtain ⟨ν, _, -, uν, L⟩ := L h σ hp leL hl s0 (fun n => sq_of_friction (hf n)) Unit (fun _ => ϑ) measurable_const (fun _ => le_rfl) (fun _ => le_rfl)
    (Measure.dirac ()) 1 (fun _ => 1) Ω P B hB
  have eν : Measure.pi (fun _ : Fin 1 => Reference.gauss ℝ 1) = ν :=
    uν _ inferInstance (CoordLangevinCycle.stat_one hB gn measurable_const (fun _ => t0) hc1)
  subst eν
  obtain ⟨ρ, ρ1, ρ2⟩ := L 0 (Fin.elim0 : Fin 0 → ℝ) (fun q => q.elim0) j
  have mG := CoordLangevinCycle.measurable_Gc (c := fun _ : Fin 1 => √(2 * γn) * (1 : ℝ)) (ang := fun _ : Unit => ϑ) hB gn measurable_const
  have mg := CoordLangevinCycle.measurable_gc (c := fun _ : Fin 1 => √(2 * γn) * (1 : ℝ)) (ang := fun _ : Unit => ϑ) (τ := (Fin.elim0 : Fin 0 → ℝ)) hB gn
    measurable_const
  have mr := CoordRecord.measurable_rec mG measurable_id mg j
  have T0 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ρ2 endValues_cont)
    firstLast_cont
  have T1 : Tendsto (fun n => ((ρ n).map endValues).map firstLast) atTop
      (𝓝 (pairL ((Measure.pi fun _ : Fin 1 => Reference.gauss ℝ 1).prod (seqL (inB (Measure.dirac ()) P 1)))
        (fun p => CoordPath.run (Gc γn (fun _ : Fin 1 => √(2 * γn) * (1 : ℝ)) B fun _ : Unit => ϑ) p.1 p.2 1 0)
        fun p => CoordPath.run (Gc γn (fun _ : Fin 1 => √(2 * γn) * (1 : ℝ)) B fun _ : Unit => ϑ) p.1 p.2 (j + 1) 0)) := by
    refine T0.trans_eq (congrArg 𝓝 (Subtype.ext ?_))
    exact (Measure.map_map firstLast_cont.measurable endValues_cont.measurable).trans
      (Measure.map_map (firstLast_cont.measurable.comp endValues_cont.measurable) mr)
  obtain ⟨i, T⟩ := diagonal (fun n => by
    have H := ρ1 n
    rw [show (fun q : Fin 0 => ⌊(Fin.elim0 : Fin 0 → ℝ) q / h n⌋₊) = (Fin.elim0 : Fin 0 → ℕ) from funext fun q => q.elim0] at H
    exact pair_high (hp n) (s0 n) _ H (he n) (tendsto_atTop_mono (hi n) tendsto_id) (st n)) T1
  -- the moments
  have mF := fun n => trajectory_meas true (h n) 0 (noisy_meas (s := fun y : E n (i n) => -y) measurable_neg (σ n)) ⌊ϑ / h n⌋₊
  have mx : ∀ n, Measurable fun z : State (E n (i n)) => ⟪e n (i n), z.1⟫ := fun n => by fun_prop
  have mx2 : ∀ n, Measurable fun z : State (E n (i n)) => ⟪e n (i n), z.1⟫ ^ 2 := fun n => (mx n).pow_const 2
  have mP := fun n m => path_meas (mF n) m
  have mX := fun n m => (mx n).comp (mP n m)
  have mX₀ := fun m => (measurable_pi_apply (0 : Fin 1)).comp (CoordPath.measurable_run mG m)
  have b8 := fun n => (M (h n) (σ n) (hp n) (le0 n) (s0 n) (hf n) (E n (i n)) (hD n (i n))).2 (μ n (i n)) (st n (i n)) (e n (i n)) (he n (i n))
  have q4 : ∀ n m, ∫⁻ q, ENNReal.ofReal (⟪e n (i n), (path (trajectory true (h n) 0 (noisy (fun y => -y) (σ n)) ⌊ϑ / h n⌋₊) q.1 q.2 m).1⟫ ^ 4)
      ∂runLaw (μ n (i n)) (trajectoryDraws (E n (i n))) ≤ ENNReal.ofReal (1 + C) := fun n m => by
    rw [lintegral_path (mF n) (st n (i n)).toStationary (f := fun z => ENNReal.ofReal (⟪e n (i n), z.1⟫ ^ 4)) (by fun_prop) m]
    calc ∫⁻ z, ENNReal.ofReal (⟪e n (i n), z.1⟫ ^ 4) ∂μ n (i n) ≤ ∫⁻ z, (1 + ENNReal.ofReal (⟪e n (i n), z.1⟫ ^ 8)) ∂μ n (i n) := lintegral_mono fun z => by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [sq_nonneg (⟪e n (i n), z.1⟫ ^ 4 - 1), sq_nonneg (⟪e n (i n), z.1⟫ ^ 4)]
      _ ≤ 1 + ENNReal.ofReal C := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
          gcongr
          exact b8 n
      _ = _ := by rw [ENNReal.ofReal_add zero_le_one C0, ENNReal.ofReal_one]
  have q8 : ∀ n m, ∫⁻ q, ENNReal.ofReal ((⟪e n (i n), (path (trajectory true (h n) 0 (noisy (fun y => -y) (σ n)) ⌊ϑ / h n⌋₊) q.1 q.2 m).1⟫ ^ 2) ^ 4)
      ∂runLaw (μ n (i n)) (trajectoryDraws (E n (i n))) ≤ ENNReal.ofReal (1 + C) := fun n m => by
    rw [lintegral_path (mF n) (st n (i n)).toStationary (f := fun z => ENNReal.ofReal ((⟪e n (i n), z.1⟫ ^ 2) ^ 4)) (by fun_prop) m]
    simp only [← pow_mul]
    exact (b8 n).trans (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨l1, l2, v1, v2⟩ := limit_corr (c := fun _ : Fin 1 => √(2 * γn) * (1 : ℝ)) hB gn t0 (hc1 0) j
  have B0 : 0 ≤ 1 + C := by linarith
  -- the limits of the correlations
  have lim1 := (ObsTimes.limits (fun n => mX n 1) (fun n => mX n (j + 1)) (mX₀ 1) (mX₀ (j + 1)) T B0 (.of_forall fun n => q4 n 1)
    (.of_forall fun n => q4 n (j + 1)) (.of_forall fun n =>
      (var_path (mF n) (st n (i n)).toStationary (mx n) 1).trans (var_path (mF n) (st n (i n)).toStationary (mx n) (j + 1)).symm) v1).1
  have lim2 := (ObsTimes.limits (fun n => (mX n 1).pow_const 2) (fun n => (mX n (j + 1)).pow_const 2) ((mX₀ 1).pow_const 2) ((mX₀ (j + 1)).pow_const 2)
    (pair_sq (fun n => mX n 1) (fun n => mX n (j + 1)) (mX₀ 1) (mX₀ (j + 1)) T) B0 (.of_forall fun n => q8 n 1)
    (.of_forall fun n => q8 n (j + 1)) (.of_forall fun n =>
      (var_path (mF n) (st n (i n)).toStationary (mx2 n) 1).trans (var_path (mF n) (st n (i n)).toStationary (mx2 n) (j + 1)).symm) v2).1
  have lim1 := lim1.trans_eq (congrArg 𝓝 l1)
  have lim2 := lim2.trans_eq (congrArg 𝓝 l2)
  obtain ⟨n, a1, a2⟩ := ((Metric.tendsto_nhds.mp lim1 ε hε).and (Metric.tendsto_nhds.mp lim2 ε hε)).exists
  have r1 := autocorrelation_run (mF n) (st n (i n)).toStationary (mx n) j
  have r2 := autocorrelation_run (mF n) (st n (i n)).toStationary (mx2 n) j
  have b := big n (i n)
  rw [r1, r2] at b
  rw [Real.dist_eq] at a1 a2
  exact absurd (b a1.le) (not_lt.mpr a2.le)

end RTS.Paper.RayTracer
