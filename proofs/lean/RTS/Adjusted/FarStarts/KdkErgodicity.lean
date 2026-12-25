import RTS.Adjusted.FarStarts.KdkErgodicCases
import RTS.Adjusted.FarStarts.FarRandomLists
import RTS.Bias.RandomLength.MixedSchemeBias
import RTS.Bias.RandomLength.RandomLengthTempering
import RTS.Bias.RandomLength.UniformIntegerLengths
import RTS.Bias.EveryLength.UniformErgodicEveryLength

/-!
# The adjusted chain with DKD and KDK steps (paper: `prop:kdk-ergodic`)

The chain is the one of `prop:far-start` (`FarMix.posR`, see `link`). The list of the steps, `true` for DKD and `false` for KDK,
is random and has a law that does not change when the list is reversed. Given the number of steps, the first step is KDK with
probability at least `p > 0`. The target is regular and `D ≥ 2`.

* `any_len`, `every`: geometric ergodicity for `K ≥ K₀`, with constants that do not depend on `K`, if the laws of the length
  converge to a law other than the point mass at zero. `fixed`: the case of exactly `K` steps, for every length `S > 0`.
* `short`: if all lists have `K` steps and start with KDK, every `K ≥ 1` is allowed for `S ≤ S₀`.
* `radial_kdk`: the same for `K` KDK steps on radial targets in dimension `D ≥ 3`, for every `S > 0`.
* `dkd_fails`: with DKD steps only, the chain is not geometrically ergodic on any of these targets, at any step size.

Examples: `kdk_fixed`, `short_kdk`, `gauss_kdk` (`K` KDK steps), `coin_fixed`, `gauss_coin` (independent draws of the steps),
`logistic_fixed` (logistic regression with a Gaussian prior), and random numbers of KDK steps: `kdk_vary`, `kdk_uniform` (uniform
between `1` and `K`), `kdk_window`, `logistic_window` (in a window around a mean number).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.KergMain

open Sampler FlowSteps ShadowThm ShadowDensity BiasAbstract BiasTame BiasDrift BiasKernel BiasMain BiasGauss GaussianStart
  MixtWord
  MixtBias KergRev KergCase

/-- DKD and KDK. The class of the steps that start with a kick consists of KDK. -/
theorem fam_dk : Fam dk {false} (1 / 2) where
  pos c := by cases c <;> simp only [dk, if_true, Bool.false_eq_true, if_false]; exacts [pos_KDK, pos_DKD]
  sum c := by cases c <;> simp only [dk, if_true, Bool.false_eq_true, if_false]; exacts [KDK_sums.1, DKD_sums.1]
  sumk c := by cases c <;> simp only [dk, if_true, Bool.false_eq_true, if_false]; exacts [KDK_sums.2, DKD_sums.2]
  rev c := by cases c <;> rfl
  b0 := by norm_num
  kick c hc := by
    rw [mem_singleton_iff] at hc
    subst hc
    exact ⟨1 / 2, [.drift 1, .kick (1 / 2)], le_rfl, rfl⟩

/-- The list starts with a KDK step. -/
def Kf (v : List Bool) : Prop := ∃ W : List Bool, v = false :: W

theorem fst_dk (v : List Bool) : Fst {false} v ↔ Kf v :=
  ⟨fun ⟨j, hj, w', e⟩ => ⟨w', by rw [e, mem_singleton_iff.mp hj]⟩, fun ⟨W, e⟩ => ⟨false, rfl, W, e⟩⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] {L : E → ℝ} {m b M Γ γ : ℝ}

section link

theorem wd_mw (t : ℝ) (v : List Bool) : FarRun.wd t v = (mw dk t v).map fun s => (s, ()) := by
  induction v with
  | nil => rfl
  | cons c v ih =>
    rw [mw_cons, List.map_append, ← ih]
    have e : FarRun.wd t (c :: v) = FarRun.sb t c ++ FarRun.wd t v := by simp [FarRun.wd]
    rw [e]
    congr 1
    cases c
    · simp only [FarRun.sb, dk, Bool.false_eq_true, if_false]; rw [KDK_scale]
    · simp only [FarRun.sb, dk, if_true]; rw [DKD_scale]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem fd_fld (s : E → E) : FarRun.fd s = fun _ : Unit => fld s := by
  funext _ x; simp only [FarRun.fd, fld, one_div]

variable {ι : Type} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] (P : Measure ι) [IsProbabilityMeasure P]

/-- **The chain is the adjusted chain of `prop:far-start`** with the sub-moves of the random list. -/
theorem link (h : Tame L m b M Γ γ) (ms : Measurable (scr L)) (mL : Measurable L) (l : ι → List Bool) (t : ℝ) :
    Ka h P (fun i => mw dk t (l i)) = FarMix.posR ms mL P l t := by
  ext1 x
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have e1 : ∀ (i : ι) (u : Dir E), (Sampler.run (FarRun.fd (scr L)) (FarRun.wd t (l i)) (x, u)).1 =
      wF L (fun i => mw dk t (l i)) (x, (u, i)) := fun i u => by rw [wd_mw, fd_fld]; rfl
  have e2 : ∀ (i : ι) (u : Dir E), FarRate.ac L (scr L) t (l i) (x, u) = acc (wW L fun i => mw dk t (l i)) (x, (u, i)) :=
    fun i u => by
    rw [FarRate.ac, wd_mw, fd_fld, ENNReal.ofReal_min, ENNReal.ofReal_one]; rfl
  have m1 : Measurable fun q : Dir E × ι => acc (wW L fun i => mw dk t (l i)) (x, q) * f (wF L (fun i => mw dk t (l i)) (x, q)) +
      (1 - acc (wW L fun i => mw dk t (l i)) (x, q)) * f x := by
    have mA := measurable_acc (meas_w h fun i => mw dk t (l i)).2
    exact ((mA.mul (hf.comp (meas_w h fun i => mw dk t (l i)).1)).add ((measurable_const.sub mA).mul (hf.comp
      measurable_fst))).comp
      measurable_prodMk_left
  rw [lint_Ka h hf, FarMix.posR, ExactChain.lintegral_draw _ _ _ hf]
  simp only [e1, e2]
  rw [← lintegral_prod_swap]
  rfl

end link

section thms

/-- The conditions on the random list of steps: at most `K` steps, a law that does not change when the list is reversed, and
given the number of steps the first one is KDK with probability at least `p`. -/
structure Steps {ι : Type} [MeasurableSpace ι] (K : ℕ) (p : ℝ) (P : Measure ι) (l : ι → List Bool) (σ : ι → ι) : Prop where
  rnd : Rnd K P l σ
  kdk : ∀ k, 1 ≤ k → ENNReal.ofReal p * P {i | (l i).length = k} ≤ P {i | (l i).length = k ∧ Kf (l i)}

/-- **`prop:kdk-ergodic`(ii), short trajectories, regular target.** If all lists start with a KDK step, every number `K ≥ 1` of
steps is allowed. The bound `S₀` depends on the target only. -/
theorem short (h : Tame L m b M Γ γ) (ms : Measurable (scr L)) (mL : Measurable L) (hD : 2 ≤ Module.finrank ℝ E) :
    ∃ S₀ : ℝ, 0 < S₀ ∧ ∀ S lam : ℝ, 0 < S → S ≤ S₀ → 0 < lam → ∃ C ρ M' : ℝ, ∀ K : ℕ, 1 ≤ K → ∀ (ι : Type)
      [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] (P : Measure ι) [IsProbabilityMeasure P] (l : ι → List Bool)
        (σ : ι → ι), Rnd K P l σ → (∀ i, (l i).length = K) → (∀ i, Kf (l i)) →
          Erg (FarMix.posR ms mL P l (S / K)) (wt lam) C ρ M' (pos L) := by
  obtain ⟨S₀, S0', H⟩ := case_short h hD
  refine ⟨S₀, S0', fun S lam S0 hS l0 => ?_⟩
  obtain ⟨h₀, C, ρ, M', h00, H⟩ := H S lam (1 / 2) 1 S0 hS l0 (by norm_num) one_pos
  refine ⟨C, ρ, M', fun K K1 ι _ _ _ P _ l σ hl hK hh => ?_⟩
  have fst : ∀ i, Fst {false} (l i) := fun i => (fst_dk _).mpr (hh i)
  rw [← link P h ms mL l]
  refine H Bool dk {false} fam_dk K K1 ι P l σ hl hK ?_ (.inr fst)
  rw [eq_univ_of_forall (s := {i | Fst {false} (l i)}) fst, measure_univ, ENNReal.ofReal_one]

/-- **`prop:kdk-ergodic`(ii), radial targets, `K` KDK steps**: every length and every number of steps, with common constants. -/
theorem radial_kdk (hrot : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) (h : Tame L m b M Γ γ) (ms : Measurable (scr L))
    (mL : Measurable L)
    (hD : 3 ≤ Module.finrank ℝ E) {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) : ∃ C ρ M' : ℝ, ∀ K : ℕ, 1 ≤ K →
      Erg (FarMix.posR ms mL (dirac ()) (fun _ : Unit => List.replicate K false) (S / K)) (wt lam) C ρ M' (pos L) := by
  obtain ⟨C, ρ, M', H⟩ := radial_all hrot h hD (show (0 : ℝ) < 1 / 2 by norm_num) S0 l0
  refine ⟨C, ρ, M', fun K K1 => ?_⟩
  have := H Bool dk {false} fam_dk (List.replicate K false) ((fst_dk _).mpr ⟨List.replicate (K - 1) false, by
    rw [← List.replicate_succ]; congr 1; omega⟩) List.reverse_replicate
  rw [List.length_replicate] at this
  rw [← link _ h ms mL]
  exact this

/-- The probability that the length lies in an interval and the first step is KDK. -/
theorem Steps.first_len {ι : Type} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] {P : Measure ι} {K : ℕ} {p : ℝ}
    (p0 : 0 < p) {l : ι → List Bool} {σ : ι → ι} (hl : Steps K p P l σ) {q : ℕ → ℝ} (q0 : ∀ k, 0 ≤ q k)
    (hlen : ∀ k, k ≤ K → P {i | (l i).length = k} = ENNReal.ofReal (q k)) {t a b' g : ℝ} (a0 : 0 < a)
    (hg : g ≤ ∑ k ∈ ZigErg.wd t a b' K, q k) :
    ENNReal.ofReal (p * g) ≤ P {i | a ≤ (l i).length * t ∧ Fst {false} (l i)} := by
  obtain ⟨F, hF⟩ : ∃ F, F = ZigErg.wd t a b' K := ⟨_, rfl⟩
  rw [← hF] at hg
  have pos : ∀ k ∈ F, 1 ≤ k := fun k hk => by
    rw [hF] at hk
    have := (Finset.mem_filter.mp hk).2.1
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [Nat.cast_zero, zero_mul] at this; exact absurd this (not_le.mpr a0)
    · exact h
  have le : ∀ k ∈ F, k ≤ K := fun k hk => by
    rw [hF] at hk
    exact Finset.mem_range_succ_iff.mp (Finset.mem_filter.mp hk).1
  calc ENNReal.ofReal (p * g) ≤ ENNReal.ofReal p * ENNReal.ofReal (∑ k ∈ F, q k) := by
        rw [ENNReal.ofReal_mul p0.le]
        exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hg)
    _ = ∑ k ∈ F, ENNReal.ofReal p * P {i | (l i).length = k} := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => q0 k, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk => by rw [hlen k (le k hk)]
    _ ≤ ∑ k ∈ F, P ({i | Kf (l i)} ∩ (fun i => (l i).length) ⁻¹' {k}) := Finset.sum_le_sum fun k hk =>
        (hl.kdk k (pos k hk)).trans (measure_mono fun i hi => ⟨hi.2, hi.1⟩)
    _ = P ({i | Kf (l i)} ∩ (fun i => (l i).length) ⁻¹' ↑F) := by
        have := sum_measure_preimage_singleton (μ := P.restrict {i | Kf (l i)}) F (f := fun i => (l i).length) fun k _ =>
          (Set.to_countable _).measurableSet
        rw [Measure.restrict_apply (Set.to_countable _).measurableSet, inter_comm] at this
        rw [← this]
        exact Finset.sum_congr rfl fun k _ => by rw [Measure.restrict_apply (Set.to_countable _).measurableSet, inter_comm]
    _ ≤ _ := measure_mono fun i hi => by
        have h2 : (l i).length ∈ F := Finset.mem_coe.mp hi.2
        rw [hF] at h2
        exact ⟨(Finset.mem_filter.mp h2).2.1, (fst_dk _).mpr hi.1⟩

/-- **`prop:kdk-ergodic`(i): every trajectory length**, a regular target, `D ≥ 2`, and lists of DKD and KDK steps whose lengths
have a limit law with a point `T > 0` in its support. -/
theorem any_len (h : Tame L m b M Γ γ) (ms : Measurable (scr L)) (mL : Measurable L) (hD : 2 ≤ Module.finrank ℝ E) {S lam p : ℝ}
    (S0 : 0 < S) (l0 : 0 < lam) (p0 : 0 < p) {pr : ℕ → ℕ → ℝ} {ν : Measure ℝ} (H : ZigErg.Law S pr ν) {T : ℝ} (Ts : T ∈ ν.support)
    (T0 : 0 < T) : ∃ (K₀ : ℕ) (C ρ M' : ℝ), 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K → ∀ (ι : Type) [MeasurableSpace ι] [Countable ι]
        [MeasurableSingletonClass ι] (P : Measure ι) [IsProbabilityMeasure P] (l : ι → List Bool) (σ : ι → ι), Steps K p P l σ →
          (∀ k, k ≤ K → P {i | (l i).length = k} = ENNReal.ofReal (pr K k)) →
            Erg (FarMix.posR ms mL P l (S / K)) (wt lam) C ρ M' (pos L) := by
  obtain ⟨g, g0, -, -, K₁, k1, W⟩ := H.near Ts (show 0 < T / 2 by positivity)
  obtain ⟨K₀, C, ρ, M', k0, B⟩ := case_any h hD fam_dk S0 l0 (mul_pos p0 g0) (show 0 < T - T / 2 by linarith) H Ts T0
  refine ⟨max K₀ K₁, C, ρ, M', k0.trans (le_max_left _ _), fun K hK ι _ _ _ P _ l σ hl hlen => ?_⟩
  have hK1 : K₁ ≤ K := (le_max_right _ _).trans hK
  rw [← link P h ms mL l]
  exact B K ((le_max_left _ _).trans hK) ι P l σ hl.rnd hlen
    (hl.first_len p0 (H.wts K (k1.trans hK1)).nn hlen (by linarith) (W K hK1))

/-- A law on `[0, S]` other than the point mass at zero has a point `T > 0` in its support. -/
theorem pos_of_ne {S : ℝ} {pr : ℕ → ℕ → ℝ} {ν : Measure ℝ} (H : ZigErg.Law S pr ν) (hν : ν ≠ dirac 0) :
    ∃ T ∈ ν.support, 0 < T := by
  haveI := H.prob
  by_contra hn
  push Not at hn
  refine hν ?_
  have z : (fun t : ℝ => t) =ᵐ[ν] fun _ => 0 := by
    filter_upwards [H.supp, support_mem_ae] with t h1 h2
    exact le_antisymm (hn t h2) h1.1
  calc ν = ν.map (fun t => t) := Measure.map_id'.symm
    _ = ν.map (fun _ => 0) := Measure.map_congr z
    _ = dirac 0 := by rw [Measure.map_const, measure_univ, one_smul]

/-- **`prop:kdk-ergodic`(i)** in the form of the paper: the laws of the length converge to any law on `[0, S]` other than the
point mass at zero. -/
theorem every (h : Tame L m b M Γ γ) (ms : Measurable (scr L)) (mL : Measurable L) (hD : 2 ≤ Module.finrank ℝ E) {S lam p : ℝ}
    (S0 : 0 < S) (l0 : 0 < lam) (p0 : 0 < p) {pr : ℕ → ℕ → ℝ} {ν : Measure ℝ} (H : ZigErg.Law S pr ν) (hν : ν ≠ dirac 0) :
      ∃ (K₀ : ℕ) (C ρ M' : ℝ), 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K → ∀ (ι : Type) [MeasurableSpace ι] [Countable ι]
        [MeasurableSingletonClass ι] (P : Measure ι) [IsProbabilityMeasure P] (l : ι → List Bool) (σ : ι → ι), Steps K p P l σ →
          (∀ k, k ≤ K → P {i | (l i).length = k} = ENNReal.ofReal (pr K k)) →
            Erg (FarMix.posR ms mL P l (S / K)) (wt lam) C ρ M' (pos L) := by
  obtain ⟨T, Ts, T0⟩ := pos_of_ne H hν
  exact any_len h ms mL hD S0 l0 p0 H Ts T0

/-- **A fixed number `K` of steps, every length `S > 0`, every regular target in dimension `D ≥ 2`.** -/
theorem fixed (h : Tame L m b M Γ γ) (ms : Measurable (scr L)) (mL : Measurable L) (hD : 2 ≤ Module.finrank ℝ E) {S lam p : ℝ}
    (S0 : 0 < S) (l0 : 0 < lam) (p0 : 0 < p) : ∃ (K₀ : ℕ) (C ρ M' : ℝ), 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K → ∀ (ι : Type)
      [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] (P : Measure ι) [IsProbabilityMeasure P] (l : ι → List Bool)
        (σ : ι → ι), Steps K p P l σ → (∀ i, (l i).length = K) →
          Erg (FarMix.posR ms mL P l (S / K)) (wt lam) C ρ M' (pos L) := by
  obtain ⟨K₀, C, ρ, M', k0, B⟩ := any_len h ms mL hD S0 l0 p0 (ClasUErg.law_fix S0) (ClasUErg.supp_fix S) S0
  refine ⟨K₀, C, ρ, M', k0, fun K hK ι _ _ _ P _ l σ hl hlen => B K hK ι P l σ hl fun k _ => ?_⟩
  unfold ClasUErg.fixp
  by_cases hk : k = K
  · rw [if_pos hk, ENNReal.ofReal_one, hk]
    simp only [hlen, setOf_true, measure_univ]
  · rw [if_neg hk, ENNReal.ofReal_zero]
    have e : {i | (l i).length = k} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i hi => hk (hi.symm.trans (hlen i))
    rw [e, measure_empty]

/-- **The same targets with DKD steps**: the adjusted chain with a fixed or a random number of DKD steps, at least one, is not
geometrically ergodic at any step size `t`. This is `prop:far-start`(iii) for a regular target. -/
theorem dkd_fails (h : Tame L m b M Γ γ) (ms : Measurable (scr L)) (mL : Measurable L) (hD : 2 ≤ Module.finrank ℝ E) {t : ℝ}
    (t0 : 0 < t) {ι : Type} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] (P : Measure ι)
    [IsProbabilityMeasure P] {n : ι → ℕ} {k : ℕ} (hn : ∀ i, n i ≤ k) :
    ¬∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∃ C : E → ℝ, ∀ᵐ x ∂pos L, ∀ (j : ℕ) (A : Set E), MeasurableSet A →
      |((FarMix.posR ms mL P (fun i => List.replicate (n i + 1) true) t ^ j) x).real A - (pos L).real A| ≤ C x * ρ ^ j := by
  have gr : ∀ x, HasFDerivAt L (-(innerSL ℝ (scr L x))) x := fun x => by
    have := (h.score.grad x).hasFDerivAt
    rwa [map_neg] at this
  have m0 := h.m0
  have M0 := h.M0
  have hs : Tendsto (fun x => ‖scr L x‖) (cocompact E) atTop := by
    have nt := tendsto_norm_cocompact_atTop (E := E)
    refine tendsto_atTop_mono' _ ?_ (nt.const_mul_atTop (show 0 < 3 / 4 * m by positivity))
    filter_upwards [nt.eventually_ge_atTop 1, nt.eventually_ge_atTop (4 * b / m), nt.eventually_ge_atTop (‖scr L 0‖ / M)] with
      x r1 r2 r3
    exact (BiasDrift.far h r1 ((div_le_iff₀ m0).mp r2) ((div_le_iff₀ M0).mp r3) (show 0 < m / (4 * M) by positivity) le_rfl).1
  exact FarMix.jitter ms mL P gr h.lip M0.le t0 hs hD hn

end thms

/-! ### Examples -/

section examples

theorem score_L0 : Measurable (scr (L0 : E → ℝ)) := tame_L0.contScr.continuous.measurable

/-- A single list: the chain of `prop:far-start` for a fixed list of steps. -/
theorem posR_unit (h : Tame L m b M Γ γ) (ms : Measurable (scr L)) (mL : Measurable L) (hD : 2 ≤ Module.finrank ℝ E)
    (v : List Bool)
    (t : ℝ) : FarMix.posR ms mL (dirac ()) (fun _ : Unit => v) t = FarChain.posK ms mL t v := by
  ext x A hA
  rw [FarMix.posR_apply ms mL _ _ hD x hA, lintegral_dirac]

/-- **`K` KDK steps on the standard normal target in dimension `D ≥ 3`**: geometrically ergodic for every length `S > 0` and
every number `K ≥ 1` of steps, with constants that do not depend on `K`. -/
theorem gauss_kdk (hD : 3 ≤ Module.finrank ℝ E) {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) : ∃ C ρ M' : ℝ, ∀ K : ℕ, 1 ≤ K →
    Erg (FarChain.posK (score_L0 (E := E)) measurable_L0 (S / K) (List.replicate K false)) (wt lam) C ρ M' (stdGaussian E) := by
  obtain ⟨C, ρ, M', H⟩ := radial_kdk (L := (L0 : E → ℝ)) rot_L0 tame_L0 score_L0 measurable_L0 hD S0 l0
  refine ⟨C, ρ, M', fun K K1 => ?_⟩
  have := H K K1
  rwa [posR_unit tame_L0 score_L0 measurable_L0 (by omega), pos_L0] at this

/-- Independent draws of the `K` steps: DKD with probability `q` and KDK with probability `1 - q`. -/
theorem steps_coin {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) {K : ℕ} (K1 : 1 ≤ K) :
    Steps K (1 - q) (Measure.pi fun _ : Fin K => coin q) List.ofFn fun ω => ω ∘ Fin.rev := by
  haveI := coin_prob q0 q1
  refine ⟨⟨fun ω => (List.length_ofFn).le, ofFn_rev, fun ω => ?_, iid_rev K _⟩, fun k _ => ?_⟩
  · funext i; simp
  · by_cases hk : k = K
    · subst hk
      have e1 : {ω : Fin k → Bool | (List.ofFn ω).length = k ∧ Kf (List.ofFn ω)} =
          (Function.eval (⟨0, K1⟩ : Fin k) : (Fin k → Bool) → Bool) ⁻¹' ({false} : Set Bool) := by
        ext ω
        obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
        simp only [mem_setOf_eq, List.length_ofFn, true_and, Kf, List.ofFn_succ, List.cons.injEq, exists_eq_right', mem_preimage,
          Function.eval, mem_singleton_iff, List.length_cons]
        rfl
      have c : (coin q) {false} = ENNReal.ofReal (1 - q) := by simp [coin]
      rw [e1, (measurePreserving_eval (fun _ : Fin k => coin q) _).measure_preimage (measurableSet_singleton
        _).nullMeasurableSet, c]
      exact mul_le_of_le_one_right' prob_le_one
    · have e1 : {ω : Fin K → Bool | (List.ofFn ω).length = k} = ∅ := by
        ext ω; simp only [mem_setOf_eq, List.length_ofFn, mem_empty_iff_false, iff_false]; exact fun e => hk e.symm
      rw [e1, measure_empty, mul_zero]; exact zero_le

/-- A single list of `K` KDK steps. -/
theorem steps_kdk {K : ℕ} (K1 : 1 ≤ K) : Steps K 1 (dirac ()) (fun _ : Unit => List.replicate K false) id where
  rnd := ⟨fun _ => (List.length_replicate).le, fun _ => List.reverse_replicate.symm, fun _ => rfl, MeasurePreserving.id _⟩
  kdk k _ := by
    rw [ENNReal.ofReal_one, one_mul]
    exact measure_mono fun i hi => ⟨hi, List.replicate (K - 1) false, by rw [← List.replicate_succ]; congr 1; omega⟩

/-- **`K` KDK steps, short trajectories, regular target**: every number `K ≥ 1` of steps, with common constants. -/
theorem short_kdk (h : Tame L m b M Γ γ) (ms : Measurable (scr L)) (mL : Measurable L) (hD : 2 ≤ Module.finrank ℝ E) :
    ∃ S₀ : ℝ, 0 < S₀ ∧ ∀ S lam : ℝ, 0 < S → S ≤ S₀ → 0 < lam → ∃ C ρ M' : ℝ, ∀ K : ℕ, 1 ≤ K →
      Erg (FarChain.posK ms mL (S / K) (List.replicate K false)) (wt lam) C ρ M' (pos L) := by
  obtain ⟨S₀, S0', H⟩ := short h ms mL hD
  refine ⟨S₀, S0', fun S lam S0 hS l0 => ?_⟩
  obtain ⟨C, ρ, M', H⟩ := H S lam S0 hS l0
  refine ⟨C, ρ, M', fun K K1 => ?_⟩
  rw [← posR_unit h ms mL hD]
  exact H K K1 Unit _ _ id (steps_kdk K1).rnd (fun _ => List.length_replicate) fun _ => ⟨List.replicate (K - 1) false, by
    rw [← List.replicate_succ]; congr 1; omega⟩

/-- **`K` KDK steps, regular target**, every length `S > 0`. -/
theorem kdk_fixed (h : Tame L m b M Γ γ) (ms : Measurable (scr L)) (mL : Measurable L) (hD : 2 ≤ Module.finrank ℝ E) {S lam : ℝ}
    (S0 : 0 < S) (l0 : 0 < lam) : ∃ (K₀ : ℕ) (C ρ M' : ℝ), 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      Erg (FarChain.posK ms mL (S / K) (List.replicate K false)) (wt lam) C ρ M' (pos L) := by
  obtain ⟨K₀, C, ρ, M', k0, B⟩ := fixed h ms mL hD S0 l0 one_pos
  refine ⟨K₀, C, ρ, M', k0, fun K hK => ?_⟩
  rw [← posR_unit h ms mL hD]
  exact B K hK Unit _ _ id (steps_kdk (k0.trans hK)) fun _ => List.length_replicate

/-- **RDKD, regular target**, every length `S > 0`: every step is DKD with probability `q < 1` and KDK with probability `1 - q`,
independently. -/
theorem coin_fixed (h : Tame L m b M Γ γ) (ms : Measurable (scr L)) (mL : Measurable L) (hD : 2 ≤ Module.finrank ℝ E)
    {S lam q : ℝ} (S0 : 0 < S) (l0 : 0 < lam) (q0 : 0 ≤ q) (q1 : q < 1) : ∃ (K₀ : ℕ) (C ρ M' : ℝ), 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      Erg (FarMix.posR ms mL (Measure.pi fun _ : Fin K => coin q) List.ofFn (S / K)) (wt lam) C ρ M' (pos L) := by
  obtain ⟨K₀, C, ρ, M', k0, B⟩ := fixed h ms mL hD S0 l0 (show 0 < 1 - q by linarith)
  haveI := coin_prob q0 q1.le
  exact ⟨K₀, C, ρ, M', k0, fun K hK => B K hK (Fin K → Bool) _ _ _ (steps_coin q0 q1.le (k0.trans hK)) fun ω => List.length_ofFn⟩

/-- **RDKD on the standard normal target in dimension `D ≥ 2`**, every length `S > 0`. -/
theorem gauss_coin (hD : 2 ≤ Module.finrank ℝ E) {S lam q : ℝ} (S0 : 0 < S) (l0 : 0 < lam) (q0 : 0 ≤ q) (q1 : q < 1) :
    ∃ (K₀ : ℕ) (C ρ M' : ℝ), 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K → Erg (FarMix.posR (score_L0 (E := E)) measurable_L0
      (Measure.pi fun _ : Fin K => coin q) List.ofFn (S / K)) (wt lam) C ρ M' (stdGaussian E) := by
  have := coin_fixed (L := (L0 : E → ℝ)) tame_L0 score_L0 measurable_L0 hD S0 l0 q0 q1
  rwa [pos_L0] at this

/-- **Logistic regression with a Gaussian prior**, `K` KDK steps, every length `S > 0`. -/
theorem logistic_fixed (hD : 2 ≤ Module.finrank ℝ E) {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (lm0 : 0 < lm)
    (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) {κ : Type*} [Fintype κ] (v : κ → E) :
    ∃ L : E → ℝ, (∃ C₀ : ℝ, ∀ x, L x = ⟪x, A x⟫ / 2 + ∑ i, log (1 + exp ⟪v i, x⟫) + C₀) ∧ IsProbabilityMeasure (pos L) ∧
      ∃ (ms : Measurable (scr L)) (mL : Measurable L), ∀ S lam : ℝ, 0 < S → 0 < lam → ∃ (K₀ : ℕ) (C ρ M' : ℝ), 1 ≤ K₀ ∧
        ∀ K : ℕ, K₀ ≤ K → Erg (FarChain.posK ms mL (S / K) (List.replicate K false)) (wt lam) C ρ M' (pos L) := by
  obtain ⟨C₀, m, b, M, Γ, γ, h⟩ := GapMix.logistic sA lm0 hA v
  exact ⟨_, ⟨C₀, fun x => by simp only [add_zero]⟩, h.prob, h.contScr.continuous.measurable, h.smooth.continuous.measurable,
    fun S lam S0 l0 => kdk_fixed h _ _ hD S0 l0⟩

/-- The law of the number of steps, `k ≤ K` steps with the probability `p k`. -/
noncomputable def num (p : ℕ → ℝ) (K : ℕ) : Measure (Fin (K + 1)) := ∑ k : Fin (K + 1), ENNReal.ofReal (p k) • dirac k

theorem num_apply {p : ℕ → ℝ} {K : ℕ} (A : Set (Fin (K + 1))) : num p K A =
    ∑ k : Fin (K + 1), ENNReal.ofReal (p k) * A.indicator 1 k := by
  rw [num, Measure.finsetSum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [Measure.smul_apply, dirac_apply, smul_eq_mul]

/-- If the support of the limit law is infinite, it contains a positive length. -/
theorem pos_supp {S : ℝ} {pr : ℕ → ℕ → ℝ} {ν : Measure ℝ} (H : ZigErg.Law S pr ν) (inf : ν.support.Infinite) :
    ∃ T ∈ ν.support, 0 < T := by
  obtain ⟨t₂, t₁, -, s1, t20, t21, -⟩ := ZigErg.two_points H inf one_pos
  exact ⟨t₁, s1, by linarith⟩

/-- **A random number of KDK steps, regular target, every bound `S` of the length.** The laws of the length converge to a law
with a point `T > 0` in its support. -/
theorem kdk_vary (h : Tame L m b M Γ γ) (ms : Measurable (scr L)) (mL : Measurable L) (hD : 2 ≤ Module.finrank ℝ E) {S lam : ℝ}
    (S0 : 0 < S) (l0 : 0 < lam) {pr : ℕ → ℕ → ℝ} {ν : Measure ℝ} (H : ZigErg.Law S pr ν) {T : ℝ} (Ts : T ∈ ν.support)
    (T0 : 0 < T) : ∃ (K₀ : ℕ) (C ρ M' : ℝ), 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      Erg (FarMix.posR ms mL (num (pr K) K) (fun k => List.replicate k false) (S / K)) (wt lam) C ρ M' (pos L) := by
  obtain ⟨K₀, C, ρ, M', k0, B⟩ := any_len h ms mL hD S0 l0 one_pos H Ts T0
  refine ⟨K₀, C, ρ, M', k0, fun K hK => ?_⟩
  have W := H.wts K (k0.trans hK)
  haveI : IsProbabilityMeasure (num (pr K) K) := ⟨by
    rw [num_apply]
    simp only [indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => W.nn _, Fin.sum_univ_eq_sum_range, W.one, ENNReal.ofReal_one]⟩
  refine B K hK (Fin (K + 1)) _ _ id ⟨⟨fun k => ?_, fun k => List.reverse_replicate.symm, fun _ => rfl, MeasurePreserving.id _⟩,
    fun k k1 => ?_⟩ fun k hk => ?_
  · rw [List.length_replicate]; exact Nat.lt_succ_iff.mp k.2
  · rw [ENNReal.ofReal_one, one_mul]
    refine measure_mono fun i hi => ⟨hi, List.replicate (k - 1) false, ?_⟩
    rw [mem_setOf_eq, List.length_replicate] at hi
    rw [← List.replicate_succ, hi]; congr 1; omega
  · rw [num_apply, Finset.sum_eq_single (⟨k, Nat.lt_succ_iff.mpr hk⟩ : Fin (K + 1))]
    · rw [indicator_of_mem (by simp), Pi.one_apply, mul_one]
    · intro j _ hj
      rw [indicator_of_notMem, mul_zero]
      simp only [mem_setOf_eq, List.length_replicate]
      exact fun e => hj (Fin.ext e)
    · exact fun hne => absurd (Finset.mem_univ _) hne

/-- **A uniform number of KDK steps** between `1` and `K`, on the regular target of `KergMain.kdk_vary`. -/
theorem kdk_uniform (h : Tame L m b M Γ γ) (ms : Measurable (scr L)) (mL : Measurable L) (hD : 2 ≤ Module.finrank ℝ E) {S lam : ℝ}
    (S0 : 0 < S) (l0 : 0 < lam) : ∃ (K₀ : ℕ) (C ρ M' : ℝ), 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      Erg (FarMix.posR ms mL (num (VaryTemper.uni K) K) (fun k => List.replicate k false) (S / K)) (wt lam) C ρ M' (pos L) := by
  have H : ZigErg.Law S _ _ := .of_len (VaryTemper.len_uni S0)
  obtain ⟨T, Ts, T0⟩ := pos_supp H (ZigTemper.short_inf (VaryTemper.len_uni S0).short)
  exact kdk_vary h ms mL hD S0 l0 H Ts T0

/-- **A random number of KDK steps in a window around a mean number of steps**, with the half-width `w` and rounded ends as in
the experiments. The target is regular, and the length is arbitrary. -/
theorem kdk_window (h : Tame L m b M Γ γ) (ms : Measurable (scr L)) (mL : Measurable L) (hD : 2 ≤ Module.finrank ℝ E)
    {S lam w : ℝ}
    (S0 : 0 < S) (l0 : 0 < lam) (w0 : 0 < w) (w1 : w ≤ 1) : ∃ (K₀ : ℕ) (C ρ M' : ℝ), 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      Erg (FarMix.posR ms mL (num (ZigRound.ui (ZigRound.loK w (K / 2)) (ZigRound.hiK w (K / 2))) K) (fun k =>
        List.replicate k false)
        (S / K)) (wt lam) C ρ M' (pos L) := by
  obtain ⟨e1, e2, e3, e4⟩ := ZigRound.win_ends w0 w1
  have H := ZigRound.law_ends S0 e1 e2 e3 e4 (by linarith)
  haveI := H.prob
  obtain ⟨T, Ts, T0⟩ := pos_supp H ZigRound.seg_inf
  exact kdk_vary h ms mL hD S0 l0 H Ts T0

/-- **Logistic regression with a Gaussian prior**, a random number of KDK steps in the window of `±75%`, every length `S > 0`. -/
theorem logistic_window (hD : 2 ≤ Module.finrank ℝ E) {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (lm0 : 0 < lm)
    (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) {κ : Type*} [Fintype κ] (v : κ → E) :
    ∃ L : E → ℝ, (∃ C₀ : ℝ, ∀ x, L x = ⟪x, A x⟫ / 2 + ∑ i, log (1 + exp ⟪v i, x⟫) + C₀) ∧ IsProbabilityMeasure (pos L) ∧
      ∃ (ms : Measurable (scr L)) (mL : Measurable L), ∀ S lam : ℝ, 0 < S → 0 < lam → ∃ (K₀ : ℕ) (C ρ M' : ℝ), 1 ≤ K₀ ∧
        ∀ K : ℕ, K₀ ≤ K → Erg (FarMix.posR ms mL (num (ZigRound.ui (ZigRound.loK (3 / 4) (K / 2)) (ZigRound.hiK (3 / 4)
          (K / 2))) K)
          (fun k => List.replicate k false) (S / K)) (wt lam) C ρ M' (pos L) := by
  obtain ⟨C₀, m, b, M, Γ, γ, h⟩ := GapMix.logistic sA lm0 hA v
  exact ⟨_, ⟨C₀, fun x => by simp only [add_zero]⟩, h.prob, h.contScr.continuous.measurable, h.smooth.continuous.measurable,
    fun S lam S0 l0 => kdk_window h _ _ hD S0 l0 (by norm_num) (by norm_num)⟩

end examples

end RTS.KergMain
