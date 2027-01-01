import RTS.Accuracy.GrowingNoise.SlowGrowthNoise
import RTS.Directional.MiniBatchBias.LogisticRegressionBias
import RTS.Cost.Subsampling.SequentialSubsampling

/-!
# Runs of the algorithm with small batches (paper: `thm:growth`)

The bias theorem needs a condition on the noise far out. This module compares the algorithm, without any condition, with a second
chain whose noise is turned off at distances above `h ^ (-3/4)`. The second chain has all properties of the bias theorem for
every batch size. If both chains use the same random numbers, their runs agree for a number of steps that is exponentially large
in `1 / h`.

* `differ`: two chains that agree outside a set, which the second chain visits rarely;
* `runs`: the algorithm and the second chain;
* `regression_runs`: the linear regression.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.GrowRuns

open CostSequential (past past_mono measurable_draw next)

/-- The law of the random numbers of a run: independent draws from `ρ`. -/
local notation "draws" => CostSequential.draws

universe u v

/-! ### Two chains with the same random numbers -/

section chains

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- The state after `k` steps of the chain with the step `F`, started at `z`. Step `k + 1` uses the random numbers `u k`. -/
def run (F : Z → W → Z) (z : Z) (u : ℕ → W) : ℕ → Z
  | 0 => z
  | k + 1 => F (run F z u k) (u k)

omit [MeasurableSpace Z] [MeasurableSpace W] in
/-- Two runs agree as long as the second one stays in the set where the steps agree. -/
theorem run_same {F F' : Z → W → Z} {bad : Set Z} (same : ∀ z, z ∉ bad → ∀ w, F z w = F' z w) (z : Z) (u : ℕ → W) (n : ℕ)
    (h : ∀ k < n, run F' z u k ∉ bad) : run F z u n = run F' z u n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run]; rw [ih fun k hk => h k (by omega), same _ (h n (by omega))]

/-- The state after `k` steps depends on the first `k` random numbers. -/
theorem run_meas {F : Z → W → Z} (mF : Measurable fun q : Z × W => F q.1 q.2) (z : Z) (k : ℕ) :
    Measurable[past W k] fun u => run F z u k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have a : Measurable[past W (k + 1)] fun u => run F z u k := ih.mono (past_mono (Nat.le_succ k)) le_rfl
    exact mF.comp (a.prodMk (measurable_draw (Nat.lt_succ_self k)))

variable {ρ : Measure W} [IsProbabilityMeasure ρ]

/-- **The mean of a Lyapunov function along a run.** -/
theorem run_mean {F : Z → W → Z} (mF : Measurable fun q : Z × W => F q.1 q.2) {G : Z → ℝ} (mG : Measurable G) (G0 : ∀ z, 0 ≤ G z)
    {a d : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (d0 : 0 ≤ d)
    (dr : ∀ z, ∫⁻ w, ENNReal.ofReal (G (F z w)) ∂ρ ≤ ENNReal.ofReal ((1 - a) * G z + d)) (z : Z) (k : ℕ) :
    ∫⁻ u, ENNReal.ofReal (G (run F z u k)) ∂draws ρ ≤ ENNReal.ofReal (G z + d / a) := by
  have p : 0 ≤ d / a := by positivity
  have a2 : 0 ≤ 1 - a := by linarith
  have g := G0 z
  induction k with
  | zero =>
    simp only [run, lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  | succ k ih =>
    have m : Measurable fun q : Z × W => ENNReal.ofReal (G (F q.1 q.2)) := (mG.comp mF).ennreal_ofReal
    calc ∫⁻ u, ENNReal.ofReal (G (run F z u (k + 1))) ∂draws ρ
        = ∫⁻ u, ∫⁻ w, ENNReal.ofReal (G (F (run F z u k) w)) ∂ρ ∂draws ρ := next (run_meas mF z k) m
      _ ≤ ∫⁻ u, (ENNReal.ofReal (1 - a) * ENNReal.ofReal (G (run F z u k)) + ENNReal.ofReal d) ∂draws ρ :=
          lintegral_mono fun u => (dr _).trans (by
            rw [← ENNReal.ofReal_mul a2, ← ENNReal.ofReal_add (mul_nonneg a2 (G0 _)) d0])
      _ = ENNReal.ofReal (1 - a) * ∫⁻ u, ENNReal.ofReal (G (run F z u k)) ∂draws ρ + ENNReal.ofReal d := by
          have mk : Measurable fun u : ℕ → W => ENNReal.ofReal (G (run F z u k)) :=
            (mG.comp ((run_meas mF z k).mono (CostSequential.past_le k) le_rfl)).ennreal_ofReal
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ mk, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (1 - a) * ENNReal.ofReal (G z + d / a) + ENNReal.ofReal d := by gcongr
      _ = ENNReal.ofReal ((1 - a) * (G z + d / a) + d) := by
          rw [← ENNReal.ofReal_mul a2, ← ENNReal.ofReal_add (mul_nonneg a2 (by linarith)) d0]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          have : a * (d / a) = d := by field_simp
          nlinarith [mul_nonneg a0.le g])

/-- **Two runs with the same random numbers differ rarely.** The steps `F` and `F'` agree outside the set `bad`, and the
Lyapunov function `G` of the second chain is at least `M` on this set. -/
theorem differ {F F' : Z → W → Z} (mF : Measurable fun q : Z × W => F' q.1 q.2) {bad : Set Z}
    (same : ∀ z, z ∉ bad → ∀ w, F z w = F' z w) {G : Z → ℝ} (mG : Measurable G) (G0 : ∀ z, 0 ≤ G z) {a d M : ℝ} (a0 : 0 < a)
    (a1 : a ≤ 1) (d0 : 0 ≤ d) (dr : ∀ z, ∫⁻ w, ENNReal.ofReal (G (F' z w)) ∂ρ ≤ ENNReal.ofReal ((1 - a) * G z + d)) (M0 : 0 < M)
    (hM : ∀ z ∈ bad, M ≤ G z) (z : Z) (n : ℕ) :
    (draws ρ).real {u | ∃ k ≤ n, run F z u k ≠ run F' z u k} ≤ n * ((G z + d / a) / M) := by
  have p : 0 ≤ (G z + d / a) / M := by have := G0 z; positivity
  have one : ∀ k, draws ρ {u | run F' z u k ∈ bad} ≤ ENNReal.ofReal ((G z + d / a) / M) := fun k => by
    have mk : Measurable fun u : ℕ → W => ENNReal.ofReal (G (run F' z u k)) :=
      (mG.comp ((run_meas mF z k).mono (CostSequential.past_le k) le_rfl)).ennreal_ofReal
    calc _ ≤ draws ρ {u | ENNReal.ofReal M ≤ ENNReal.ofReal (G (run F' z u k))} :=
          measure_mono fun u hu => ENNReal.ofReal_le_ofReal (hM _ hu)
      _ ≤ (∫⁻ u, ENNReal.ofReal (G (run F' z u k)) ∂draws ρ) / ENNReal.ofReal M :=
          meas_ge_le_lintegral_div mk.aemeasurable (by simpa using M0) ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (G z + d / a) / ENNReal.ofReal M := by gcongr; exact run_mean mF mG G0 a0 a1 d0 dr z k
      _ = _ := (ENNReal.ofReal_div_of_pos M0).symm
  have sub : {u | ∃ k ≤ n, run F z u k ≠ run F' z u k} ⊆ ⋃ k ∈ range n, {u | run F' z u k ∈ bad} := by
    rintro u ⟨k, hk, ne⟩
    by_contra no
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_range, not_exists] at no
    exact ne (run_same same z u k fun j hj => no j (by omega))
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc draws ρ {u | ∃ k ≤ n, run F z u k ≠ run F' z u k} ≤ ∑ k ∈ range n, draws ρ {u | run F' z u k ∈ bad} :=
        (measure_mono sub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _k ∈ range n, ENNReal.ofReal ((G z + d / a) / M) := sum_le_sum fun k _ => one k
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

end chains

/-! ### The algorithm and a second chain without noise far out -/

section algorithm

open CutSharp GrowBatch GrowData GrowMain GrowKernel GrowWeight GrowExpand ChainBounds StepExpansion MinibatchTheorem
  MinibatchInstances
open BatchVar (pr)
open ChainStep (mid Pk)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type u} [Fintype J] {ι : Type v}

/-- **One step of the algorithm** as a function of the state `z = (x, v)` and of the random numbers `w`, which are the two halves
of the batch and the refresh. The score computed from the data point `i` is `g i`. -/
noncomputable def move (h γ κ : ℝ) (g : ι → E → E) (z : E × E) (w : ((J → ι) × (J → ι)) × E) : E × E :=
  algo2 h γ κ (fun y j => g (w.1.1 j) y) (fun y j => g (w.1.2 j) y) z.1 z.2 w.2

omit [MeasurableSpace E] [BorelSpace E] in
/-- The step uses the scores at the midpoint only. -/
theorem move_congr {h γ κ : ℝ} {g g' : ι → E → E} {z : E × E} (e : ∀ i, g i (mid h z) = g' i (mid h z))
    (w : ((J → ι) × (J → ι)) × E) : move h γ κ g z w = move h γ κ g' z w := by
  have e' : ∀ i, g i (z.1 + (h / 2) • z.2) = g' i (z.1 + (h / 2) • z.2) := e
  simp only [move, algo2, e']

variable [Fintype ι] [MeasurableSpace (J → ι)] [DecidableEq J] [MeasurableSingletonClass ((J → ι) × (J → ι))]

omit [Fintype J] [Fintype ι] [DecidableEq J] [MeasurableSingletonClass ((J → ι) × (J → ι))] in
/-- The transition kernel of the bias theorem is the law of one step. -/
theorem trans_move [Fintype J] (h γ κ : ℝ) (g : ι → E → E) (ν : Measure ((J → ι) × (J → ι))) (z : E × E) :
    GrowMain.trans h γ κ g ν z = (ν.prod (stdGaussian E)).map (move h γ κ g z) := rfl

theorem move_meas (hN : 2 ≤ Fintype.card J) {h γ κ : ℝ} {s : E → E} {ξ : ℝ → ι → E → E}
    (M : Msr s (nB (J := J) (ξ h)) (KB κ ξ h)) :
    Measurable fun q : (E × E) × (((J → ι) × (J → ι)) × E) => move h γ κ (fun i y => s y + ξ h i y) q.1 q.2 := by
  have ne : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have e : ∀ q : (E × E) × (((J → ι) × (J → ι)) × E), move h γ κ (fun i y => s y + ξ h i y) q.1 q.2 =
      KineticRefresh.mv (ChainStep.GG s (nB (ξ h)) (KB κ ξ) h q.2.1 q.1) (RefreshExpansion.ca γ h) (RefreshExpansion.cs γ h)
        q.2.2 := fun q => by
    rw [move, algo2_step (κ := κ) (ξ := ξ h) hN s h γ q.2.1 q.1.1 q.1.2 q.2.2,
      GG_congr (n := nB (ξ h)) (K := KB κ ξ) (K' := Kx κ fun a x => Rb (fun i => ξ h i x) 1 a) (by unfold KB; rfl) q.2.1 q.1]
    unfold nB; rfl
  have m : Measurable fun p : ((J → ι) × (J → ι)) × ((E × E) × E) =>
      KineticRefresh.mv (ChainStep.GG s (nB (ξ h)) (KB κ ξ) h p.1 p.2.1) (RefreshExpansion.ca γ h) (RefreshExpansion.cs γ h)
        p.2.2 := by
    refine measurable_from_prod_countable_right fun b => ?_
    have a : Measurable fun p : (E × E) × E => ChainStep.GG s (nB (ξ h)) (KB κ ξ) h b p.1 := (GG_meas M b).comp measurable_fst
    exact a.fst.prodMk ((a.snd.const_smul _).add (measurable_snd.const_smul _))
  simp only [e]
  exact m.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

/-! ### The noise of the second chain -/

/-- The factor of the noise of the second chain. It is one for `1 + |y| ≤ h ^ (-3/4)`. -/
noncomputable def fac (h : ℝ) (y : E) : ℝ := min 1 (h ^ (-(3 / 4) : ℝ) / (1 + ‖y‖))

/-- The scores of the second chain: the errors `g i - s₀` are multiplied by `fac`. -/
noncomputable def tame (s₀ : E → E) (g : ι → E → E) (h : ℝ) (i : ι) (y : E) : E := s₀ y + fac h y • (g i y - s₀ y)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fac_nonneg {h : ℝ} (h0 : 0 ≤ h) (y : E) : 0 ≤ fac h y := by unfold fac; positivity

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fac_le (h : ℝ) (y : E) : fac h y ≤ 1 := min_le_left _ _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fac_cut (h : ℝ) (y : E) : fac h y * (1 + ‖y‖) ≤ h ^ (-(3 / 4) : ℝ) := by
  have p : 0 < 1 + ‖y‖ := by positivity
  rw [← le_div_iff₀ p]; exact min_le_right _ _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fac_one {h : ℝ} {y : E} (hy : 1 + ‖y‖ ≤ h ^ (-(3 / 4) : ℝ)) : fac h y = 1 :=
  min_eq_left ((one_le_div (by positivity)).mpr hy)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fac_cont (h : ℝ) : Continuous fun y : E => fac h y :=
  continuous_const.min (continuous_const.div (continuous_const.add continuous_norm) fun y =>
    (by positivity : (0 : ℝ) < 1 + ‖y‖).ne')

theorem min_lip {ℓ a b : ℝ} (l0 : 0 ≤ ℓ) (a1 : 1 ≤ a) (ab : a ≤ b) : |min 1 (ℓ / a) - min 1 (ℓ / b)| ≤ b - a := by
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have mono : min 1 (ℓ / b) ≤ min 1 (ℓ / a) := min_le_min le_rfl (by gcongr)
  rw [abs_of_nonneg (by linarith)]
  rcases le_total b ℓ with k | k
  · rw [min_eq_left ((one_le_div a0).mpr (ab.trans k)), min_eq_left ((one_le_div b0).mpr k)]; linarith
  · rw [min_eq_right ((div_le_one b0).mpr k)]
    obtain ⟨m, hm⟩ : ∃ m, m = min 1 (ℓ / a) := ⟨_, rfl⟩
    have m1 : m ≤ 1 := by rw [hm]; exact min_le_left _ _
    have m2 : m * a ≤ ℓ := by rw [← le_div_iff₀ a0, hm]; exact min_le_right _ _
    rw [← hm, _root_.sub_le_iff_le_add, ← _root_.sub_le_iff_le_add', le_div_iff₀ b0]
    nlinarith [mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr (a1.trans ab)), mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr m1)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fac_lip {h : ℝ} (h0 : 0 ≤ h) (y y' : E) : |fac h y - fac h y'| ≤ ‖y - y'‖ := by
  have l0 : 0 ≤ h ^ (-(3 / 4) : ℝ) := by positivity
  have n := abs_norm_sub_norm_le y y'
  rcases le_total ‖y‖ ‖y'‖ with k | k
  · refine (min_lip l0 (by linarith [norm_nonneg y]) (by linarith)).trans ?_
    rw [abs_sub_comm] at n; exact (by linarith [le_abs_self (‖y'‖ - ‖y‖)])
  · rw [abs_sub_comm]
    refine (min_lip l0 (by linarith [norm_nonneg y']) (by linarith)).trans ?_
    linarith [le_abs_self (‖y‖ - ‖y'‖)]

/-- The length `h ^ (-3/4)` for small steps. -/
theorem length {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    h ^ 2 * (h ^ (-(3 / 4) : ℝ)) ^ 2 = √h ∧ 1 / h ≤ (h ^ (-(3 / 4) : ℝ)) ^ 2 ∧ √h * (h ^ (-(3 / 4) : ℝ)) ^ 2 = 1 / h := by
  have e : (h ^ (-(3 / 4) : ℝ)) ^ 2 = h ^ (-(3 / 2) : ℝ) := by
    rw [← rpow_natCast, ← rpow_mul h0.le]; norm_num
  have a : √h * h ^ (-(3 / 2) : ℝ) = 1 / h := by
    rw [sqrt_eq_rpow, ← rpow_add h0]; norm_num [rpow_neg_one]
  refine ⟨?_, ?_, by rw [e, a]⟩
  · rw [e, sqrt_eq_rpow, ← rpow_natCast, ← rpow_add h0]; norm_num
  · rw [e, ← a]
    have : √h ≤ 1 := Real.sqrt_le_one.mpr h1
    have p : 0 ≤ h ^ (-(3 / 2) : ℝ) := by positivity
    nlinarith

/-! ### The theorem -/

variable {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
variable {κ α ζ γ : ℝ} {w : ι → ℝ} {U₀ : E → ℝ} {s₀ : E → E} {g : ι → E → E} {S₀ : ℕ → ℝ} {Sg : ι → ℕ → ℝ}

/-- **The algorithm with batches of any size, over exponentially many steps.** The scores `g i` of the data points are smooth
with bounded derivatives, and their weighted mean is the score `s₀` of the target. The second chain is the algorithm with the
scores `tame s₀ g h`, whose noise is multiplied by `min 1 (h ^ (-3/4) / (1 + |y|))`. It has all properties of the bias theorem,
with the noise and the covariance estimate of the algorithm. From the same start `z` and with the same random numbers the first
`n` steps of the two chains agree up to a probability of at most `C n exp (-q / h)`. The number `C` depends on a bound for the
start, and `q` does not. -/
theorem runs (κ0 : 0 < κ) (κ1 : κ + κ ^ 2 / 16 < 2) (hγ : 0 < γ) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1)
    (hU : ContDiff ℝ ∞ U₀) (gr : ∀ x w, fderiv ℝ U₀ x w = -⟪s₀ x, w⟫) (hs : Force s₀ S₀) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s₀ x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (hg : ∀ i, Force (g i) (Sg i)) (mean : ∀ y, ∑ i, w i • g i y = s₀ y)
    (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    GrowTheorem.Bias (fun h => trans h γ κ (tame s₀ g h) ν) (volume.tilted fun x => -U₀ x) s₀ (nB fun i y => g i y - s₀ y)
        (SB fun i y => g i y - s₀ y) ν γ ∧
      ∃ q h₁ : ℝ, 0 < q ∧ 0 < h₁ ∧ ∀ r : ℝ, ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ z : E × E, ‖z‖ ≤ r → ∀ n : ℕ,
        (draws (ν.prod (stdGaussian E))).real
          {u | ∃ k ≤ n, run (move h γ κ g) z u k ≠ run (move h γ κ (tame s₀ g h)) z u k} ≤ C * n * exp (-(q / h)) := by
  have z0 : 0 ≤ ζ := by simpa using inw 0
  have M0 : 0 ≤ S₀ 1 := (norm_nonneg _).trans (hs.bound 1 le_rfl 0)
  have F := fun i => force_sub (hg i) hs
  obtain ⟨Cn, Cn0, hCn⟩ : ∃ C, 0 ≤ C ∧ ∀ i y, ‖g i y - s₀ y‖ ≤ C * (1 + ‖y‖) :=
    unif (P := fun i C => ∀ y, ‖g i y - s₀ y‖ ≤ C * (1 + ‖y‖)) (fun _ c c' hc h y => (h y).trans (by gcongr))
      fun i => ⟨‖g i 0 - s₀ 0‖ + (Sg i 1 + S₀ 1), by
        have := (norm_nonneg _).trans ((hg i).bound 1 le_rfl 0)
        positivity, fun y => force_grow (F i) y⟩
  obtain ⟨l, l0, hl⟩ : ∃ C, 0 ≤ C ∧ ∀ i y y', ‖(g i y - s₀ y) - (g i y' - s₀ y')‖ ≤ C * ‖y - y'‖ :=
    unif (P := fun i C => ∀ y y', ‖(g i y - s₀ y) - (g i y' - s₀ y')‖ ≤ C * ‖y - y'‖)
        (fun _ c c' hc h y y' => (h y y').trans (by gcongr))
      fun i => ⟨Sg i 1 + S₀ 1, by
        have := (norm_nonneg _).trans ((hg i).bound 1 le_rfl 0)
        positivity, fun y y' => lip_of (F i).smooth ((F i).bound 1 le_rfl) y y'⟩
  obtain ⟨c, CU, CU0, hc⟩ := pot hU gr hs α0 inw
  have m0 : ∀ y, ∑ i, w i • (g i y - s₀ y) = 0 := fun y => by
    simp only [smul_sub, sum_sub_distrib, mean]; rw [← sum_smul, w1, one_smul, sub_self]
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ → ι → E → E, ξ = fun h i y => fac h y • (g i y - s₀ y) := ⟨_, rfl⟩
  have ht : ∀ h, tame s₀ g h = fun i y => s₀ y + ξ h i y := fun h => by rw [hξ]; rfl
  have nξ : ∀ h, 0 < h → ∀ i y, ‖ξ h i y‖ ≤ fac h y * (Cn * (1 + ‖y‖)) := fun h h0 i y => by
    rw [hξ, norm_smul, norm_of_nonneg (fac_nonneg h0.le y)]
    exact mul_le_mul_of_nonneg_left (hCn i y) (fac_nonneg h0.le y)
  have H : Scores w (fun _ y => U₀ y + c) (fun _ => s₀) ξ s₀ (fun i y => g i y - s₀ y) 1 (1 / 2) α ζ (S₀ 1)
      (3 / 8 * α) CU (‖s₀ 0‖ + S₀ 1) Cn :=
    { cont := fun _ _ _ => hU.continuous.add continuous_const
      cs := fun _ => hs.smooth.continuous
      cx := fun h i => by rw [hξ]; exact (fac_cont h).smul (F i).smooth.continuous
      lo := fun _ _ _ y => (hc y).1
      up := fun _ _ _ y => (hc y).2
      desc := fun _ _ _ y d => by
        have := descent hU gr M0 (lip_of hs.smooth (hs.bound 1 le_rfl)) y d
        rw [real_inner_comm]; linarith
      inw := fun _ _ _ => inw
      mean := fun h _ _ y => by
        simp only [hξ, smul_comm (w _) (fac h y)]; rw [← smul_sum, m0, smul_zero]
      gs := fun _ _ _ => force_grow hs
      gx := fun h h0 _ i y => (nξ h h0 i y).trans
        (mul_le_of_le_one_left (by positivity) (fac_le h y))
      lip := fun ρ => ⟨Cn * (1 + |ρ|) + l + S₀ 1, by positivity, fun h h0 _ y y' hy _ =>
        ⟨(lip_of hs.smooth (hs.bound 1 le_rfl) y y').trans (by
          have : 0 ≤ Cn * (1 + |ρ|) + l := by positivity
          gcongr; linarith), fun i => by
          have e : ξ h i y - ξ h i y' = (fac h y - fac h y') • (g i y - s₀ y) +
              fac h y' • ((g i y - s₀ y) - (g i y' - s₀ y')) := by rw [hξ]; module
          have a1 : ‖g i y - s₀ y‖ ≤ Cn * (1 + |ρ|) := (hCn i y).trans (by
            have := hy.trans (le_abs_self ρ)
            gcongr)
          rw [e]
          calc _ ≤ |fac h y - fac h y'| * ‖g i y - s₀ y‖ + fac h y' * ‖(g i y - s₀ y) - (g i y' - s₀ y')‖ := by
                refine (norm_add_le _ _).trans (le_of_eq ?_)
                rw [norm_smul, norm_smul, norm_eq_abs, norm_of_nonneg (fac_nonneg h0.le y')]
            _ ≤ ‖y - y'‖ * (Cn * (1 + |ρ|)) + 1 * (l * ‖y - y'‖) := by
                gcongr
                · exact fac_lip h0.le y y'
                · exact fac_le h y'
                · exact hl i y y'
            _ ≤ _ := by nlinarith [mul_nonneg M0 (norm_nonneg (y - y'))]⟩⟩
      eqs := fun h h0 h1 y hy => ⟨rfl, fun i => by
        have k : fac h y = 1 := fac_one (abs_le_of_sq_le_sq' (by
          have a : (1 + ‖y‖) ^ 2 ≤ 1 / h := by
            rw [le_div_iff₀ h0]
            nlinarith [mul_nonneg h0.le (sq_nonneg (‖y‖ - 1))]
          exact a.trans (length h0 h1).2.1) (by positivity)).2
        rw [hξ]; simp only [k, one_smul]⟩ }
  -- the noise of the second chain is small on the scale of the step
  have small : ∀ ρ₀ : ℝ, 0 < ρ₀ → ∀ h, 0 < h → h ≤ min 1 ((ρ₀ / (Cn ^ 2 + 1)) ^ 2) → ∀ y : E,
      h ^ 2 * (1 / (2 * Fintype.card J) * ∑ i, w i * ‖ξ h i y‖ ^ 2) ≤ ρ₀ * (1 + h ^ 2 * ‖y‖ ^ 2) := fun ρ₀ ρ0 h h0 hh y => by
    have h1 : h ≤ 1 := hh.trans (min_le_left _ _)
    have h2 : √h ≤ ρ₀ / (Cn ^ 2 + 1) := by
      rw [sqrt_le_left (by positivity)]; exact hh.trans (min_le_right _ _)
    have h3 : √h * (Cn ^ 2 + 1) ≤ ρ₀ := (le_div_iff₀ (by positivity)).mp h2
    have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
    have b : 1 / (2 * (Fintype.card J : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have a : ∑ i, w i * ‖ξ h i y‖ ^ 2 ≤ Cn ^ 2 * (h ^ (-(3 / 4) : ℝ)) ^ 2 := by
      calc _ ≤ ∑ i, w i * (Cn ^ 2 * (h ^ (-(3 / 4) : ℝ)) ^ 2) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
              rw [← mul_pow]
              gcongr
              calc _ ≤ fac h y * (Cn * (1 + ‖y‖)) := nξ h h0 i y
                _ = Cn * (fac h y * (1 + ‖y‖)) := by ring
                _ ≤ _ := by gcongr; exact fac_cut h y) (w0 i)
        _ = _ := by rw [← sum_mul, w1, one_mul]
    have a0 : 0 ≤ ∑ i, w i * ‖ξ h i y‖ ^ 2 := sum_nonneg fun i _ => mul_nonneg (w0 i) (sq_nonneg _)
    calc _ ≤ h ^ 2 * (1 * (Cn ^ 2 * (h ^ (-(3 / 4) : ℝ)) ^ 2)) := by gcongr
      _ = Cn ^ 2 * (h ^ 2 * (h ^ (-(3 / 4) : ℝ)) ^ 2) := by ring
      _ = Cn ^ 2 * √h := by rw [(length h0 h1).1]
      _ ≤ ρ₀ * 1 := by nlinarith [sqrt_nonneg h]
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  have δ0 : 0 < 1 - (κ + κ ^ 2 / 16) / 2 := by linarith
  have δ1 : 1 - (κ + κ ^ 2 / 16) / 2 < 1 := by have : 0 < κ + κ ^ 2 / 16 := by positivity
                                               linarith
  have cU0 : 0 < 3 / 8 * α := by positivity
  have Cs0 : 0 ≤ ‖s₀ 0‖ + S₀ 1 := by positivity
  refine ⟨?_, ?_⟩
  · -- the second chain has the properties of the bias theorem
    obtain ⟨ρ₀, ρ0, L⟩ := batch.{u, v} (E := E) (Cn := Cn) κ0 κ1 α0 M0 cU0 Cn0 hγ
    obtain ⟨h₀, eh⟩ : ∃ h₀, h₀ = min 1 ((ρ₀ / (Cn ^ 2 + 1)) ^ 2) := ⟨_, rfl⟩
    have h00 : 0 < h₀ := by rw [eh]; positivity
    have h01 : h₀ ≤ 1 := by rw [eh]; exact min_le_left _ _
    have := L w ν hN w0 w1 hν _ _ ξ s₀ _ h₀ (1 / 2) ζ CU (‖s₀ 0‖ + S₀ 1) h00 one_half_pos z0 CU0 Cs0 (H.mono h01 le_rfl)
      (fun h h0 hh y => small ρ₀ ρ0 h h0 (hh.trans (le_of_eq eh)) y) U₀ S₀ _ hU gr hs F
    simp only [ht]
    exact this
  · -- the two runs
    obtain ⟨ε, ε0, ε1, εc, ρ₀, ρ0, L⟩ := drift_z.{max u v} (E := E) (CY := (1 + κ / 16) / 2 * Cn ^ 2) δ0 δ1 α0 M0 cU0
      (by positivity) hγ
    obtain ⟨θ, θ0, h₁, h10, h11, c₁, c10, D, D0, L⟩ := L ζ CU Cn z0 CU0 Cn0
    obtain ⟨h₀, eh⟩ : ∃ h₀, h₀ = min 1 ((ρ₀ / (Cn ^ 2 + 1)) ^ 2) := ⟨_, rfl⟩
    have h00 : 0 < h₀ := by rw [eh]; positivity
    have h01 : h₀ ≤ 1 := by rw [eh]; exact min_le_left _ _
    have Fa := fam (J := J) (ν := ν) (H.mono h01 le_rfl) h00 κ0 κ1 Cs0 Cn0 hN w0 w1 hν
      fun h h0 hh y => small ρ₀ ρ0 h h0 (hh.trans (le_of_eq eh)) y
    refine ⟨θ / 2, min (min h₁ h₀) (min (1 / c₁) (min (1 / 4) ((3 / 8 * α / 4) ^ 2))), by positivity, by positivity,
      fun r => ⟨exp (θ * ((2 * CU + 2) * (1 + (2 * r) ^ 2 + r ^ 2))) + D / c₁, by positivity, fun h h0 hh z hz n => ?_⟩⟩
    obtain ⟨⟨k1, k2⟩, k3, k4, k5⟩ : (h ≤ h₁ ∧ h ≤ h₀) ∧ h ≤ 1 / c₁ ∧ h ≤ 1 / 4 ∧ h ≤ (3 / 8 * α / 4) ^ 2 := by
      simpa only [le_min_iff] using hh
    have h1 : h ≤ 1 := k1.trans h11
    have M := Fa.msr h h0 k2
    have mo := Fa.mod h h0 k2
    have cU : Continuous fun y => U₀ y + c := hU.continuous.add continuous_const
    have mv : Measurable fun q : (E × E) × (((J → ι) × (J → ι)) × E) => move h γ κ (tame s₀ g h) q.1 q.2 := by
      rw [ht]; exact move_meas hN M
    have mG : Measurable fun z : E × E => wt θ h (Vz (fun y => U₀ y + c) ε h z) := (wt_meas θ h).comp (Vz_meas cU h0.le)
    have V0 : ∀ z : E × E, 0 ≤ Vz (fun y => U₀ y + c) ε h z := fun z =>
      le_trans (by positivity) (En_lo h0.le ε0.le εc mo.lo (mid h z) z.2)
    have dr : ∀ z : E × E, ∫⁻ w, ENNReal.ofReal (wt θ h (Vz (fun y => U₀ y + c) ε h (move h γ κ (tame s₀ g h) z w)))
        ∂ν.prod (stdGaussian E) ≤ ENNReal.ofReal ((1 - c₁ * h) * wt θ h (Vz (fun y => U₀ y + c) ε h z) + D * h) := fun z => by
      have a := L ν h h0 k1 _ _ _ _ cU M mo γ (by linarith) le_rfl z
      have mz : Measurable (move h γ κ (tame s₀ g h) z) := mv.comp (measurable_const.prodMk measurable_id)
      rw [← lint_P M γ mG.ennreal_ofReal, ← trans_eq hN M, ← ht, trans_move, lintegral_map mG.ennreal_ofReal mz] at a
      exact a
    have big : ∀ z ∈ {z : E × E | h ^ (-(3 / 4) : ℝ) < 1 + ‖mid h z‖}, exp (θ / 2 / h) ≤
        wt θ h (Vz (fun y => U₀ y + c) ε h z) := fun z hz => by
      have hz : h ^ (-(3 / 4) : ℝ) < 1 + ‖mid h z‖ := hz
      obtain ⟨ℓ, eℓ⟩ : ∃ ℓ, ℓ = h ^ (-(3 / 4) : ℝ) := ⟨_, rfl⟩
      obtain ⟨-, l2, l3⟩ := length h0 h1
      rw [← eℓ] at hz l2 l3
      have l0 : 0 ≤ ℓ := by rw [eℓ]; positivity
      have l4 : 2 ≤ ℓ := by
        have : 4 ≤ 1 / h := by rw [le_div_iff₀ h0]; linarith
        nlinarith
      have y1 : (ℓ / 2) ^ 2 ≤ ‖mid h z‖ ^ 2 := by gcongr; linarith
      have s1 : √h ≤ 3 / 8 * α / 4 := by rw [sqrt_le_left (by positivity)]; exact k5
      have v1 : 1 / h ≤ Vz (fun y => U₀ y + c) ε h z := by
        have := En_lo h0.le ε0.le εc mo.lo (mid h z) z.2
        have v2 : √h * ℓ ^ 2 ≤ 3 / 8 * α / 4 * ℓ ^ 2 := by gcongr
        have v3 : 3 / 8 * α * (ℓ / 2) ^ 2 ≤ 3 / 8 * α * ‖mid h z‖ ^ 2 := by gcongr
        unfold Vz
        nlinarith [sq_nonneg ‖z.2‖]
      refine le_trans (le_of_eq ?_) (exp_le_wt h0 θ0.le (V0 z))
      rw [min_eq_right v1]; ring_nf
    have st : wt θ h (Vz (fun y => U₀ y + c) ε h z) ≤ exp (θ * ((2 * CU + 2) * (1 + (2 * r) ^ 2 + r ^ 2))) := by
      have r0 : 0 ≤ r := (norm_nonneg _).trans hz
      have n1 : ‖z.1‖ ≤ r := (norm_fst_le z).trans hz
      have n2 : ‖z.2‖ ≤ r := (norm_snd_le z).trans hz
      have n3 : ‖mid h z‖ ≤ 2 * r := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_of_nonneg (by positivity)]
        nlinarith [norm_nonneg z.2]
      refine (wt_le_exp h0 θ0.le (V0 z)).trans ?_
      gcongr
      exact (En_up h0.le ε0.le ε1 mo.up CU0 _ _).trans (by gcongr)
    have a0 : 0 < c₁ * h := by positivity
    have a1 : c₁ * h ≤ 1 := by rw [le_div_iff₀ c10] at k3; linarith
    refine (differ (ρ := ν.prod (stdGaussian E)) mv (bad := {z : E × E | h ^ (-(3 / 4) : ℝ) < 1 + ‖mid h z‖})
      (fun z hz w => move_congr (fun i => ?_) w) mG (fun z => (wt_pos h0 (V0 z)).le) a0 a1 (by positivity) dr (exp_pos _) big z
        n).trans ?_
    · have e : fac h (mid h z) = 1 := fac_one (not_lt.mp hz)
      rw [tame, e, one_smul, add_sub_cancel]
    · have e : D * h / (c₁ * h) = D / c₁ := by field_simp
      rw [e, exp_neg, div_eq_mul_inv]
      calc _ ≤ (n : ℝ) * ((exp (θ * ((2 * CU + 2) * (1 + (2 * r) ^ 2 + r ^ 2))) + D / c₁) * (exp (θ / 2 / h))⁻¹) := by gcongr
        _ = _ := by ring

end algorithm

/-! ### Generalized linear models and linear regression -/

section regression

open CutSharp GrowBatch GrowData GrowMain GrowGlm GrowGlmBias GrowRegression MinibatchTheorem
open BatchVar (pr)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Generalized linear models, batches of any size, without a clip.** -/
theorem glm_runs {J : Type u} [Fintype J] [DecidableEq J] {ι : Type v} [Fintype ι] [MeasurableSpace (J → ι)]
    [MeasurableSingletonClass ((J → ι) × (J → ι))] {a : ι → E} {ψ : ι → ℝ → ℝ} {w c : ι → ℝ} {M : ι → ℕ → ℝ} {Up : E → ℝ}
    {sp : E → E} {Sp : ℕ → ℝ} {α ζ κ γ : ℝ} (G : Glm a ψ w c M Up sp Sp α ζ) (κ0 : 0 < κ) (κ1 : κ + κ ^ 2 / 16 < 2) (hγ : 0 < γ)
    (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν] (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    GrowTheorem.Bias (fun h => trans h γ κ (tame (tar a ψ sp) (sco a ψ w sp) h) ν) (volume.tilted fun x => -pot a ψ Up x)
        (tar a ψ sp) (nB fun i y => sco a ψ w sp i y - tar a ψ sp y) (SB fun i y => sco a ψ w sp i y - tar a ψ sp y) ν γ ∧
      ∃ q h₁ : ℝ, 0 < q ∧ 0 < h₁ ∧ ∀ r : ℝ, ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ z : E × E, ‖z‖ ≤ r → ∀ n : ℕ,
        (draws (ν.prod (stdGaussian E))).real
          {u | ∃ k ≤ n, run (move h γ κ (sco a ψ w sp)) z u k ≠
            run (move h γ κ (tame (tar a ψ sp) (sco a ψ w sp) h)) z u k} ≤ C * n * exp (-(q / h)) := by
  obtain ⟨S₀, F₀⟩ := tar_force G
  choose S₁ F₁ using sco_force G
  exact runs κ0 κ1 hγ (fun i => (G.w0 i).le) G.w1 (pot_smooth G) (pot_grad G) F₀ (half_pos G.α0) (tar_inw G) F₁ (sco_mean G)
    hN hν

/-- **Bayesian linear regression with batches of any size, without a clip.** The algorithm uses two halves of `B ≥ 2` uniform
draws and the cut `3/2`. -/
theorem regression_runs {N : ℕ} [NeZero N] {P : E →L[ℝ] E} {m₀ : E} {a : Fin N → E} {t : Fin N → ℝ} {σ : ℝ} {B : ℕ} (hB : 2 ≤ B)
    (sP : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) (pP : ∀ x, x ≠ 0 → 0 < ⟪P x, x⟫) (σ0 : 0 < σ) {γ : ℝ} (hγ : 0 < γ) :
    GrowTheorem.Bias (fun h => trans h γ (3 / 2) (tame (score P m₀ a t σ) (one P m₀ a t σ) h) (GrowRegression.draws B N))
        (volume.tilted fun x => -nlp P m₀ a t σ x) (score P m₀ a t σ) (nB (noise P m₀ a t σ)) (SB (noise P m₀ a t σ))
        (GrowRegression.draws B N) γ ∧
      ∃ q h₁ : ℝ, 0 < q ∧ 0 < h₁ ∧ ∀ r : ℝ, ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ z : E × E, ‖z‖ ≤ r → ∀ n : ℕ,
        (draws ((GrowRegression.draws B N).prod (stdGaussian E))).real
          {u | ∃ k ≤ n, run (move h γ (3 / 2) (one P m₀ a t σ)) z u k ≠
            run (move h γ (3 / 2) (tame (score P m₀ a t σ) (one P m₀ a t σ) h)) z u k} ≤ C * n * exp (-(q / h)) := by
  obtain ⟨α, ζ, G⟩ := glm (a := a) (t := t) (m₀ := m₀) sP pP σ0
  have h := glm_runs (J := Fin B) (κ := 3 / 2) G (by norm_num) (by norm_num) hγ (GrowRegression.draws B N)
    (by rwa [Fintype.card_fin]) (draws_eq B)
  simp only [sco_eq, tar_eq, pot_eq] at h
  exact h

end regression

end RTS.GrowRuns
