import RTS.Models.ModelAlgorithm.CheckedDrift
import RTS.Models.ModelAlgorithm.ModelDataScores
import RTS.Accuracy.GrowingNoise.SmallBatchRuns

/-!
# The algorithm with and without the check, with the same random numbers (paper: `thm:models`)

`checked` is the step of the algorithm with a check: a state with `M(x) + |v|² > l h` is first replaced by a fixed state, and then the
step of the algorithm is made. `trans2` identifies its law with the kernel `MdlRunChain.Pr`. `same` compares runs with and without the
check that use the same batches and refresh vectors: they differ with a probability below every power of `h`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MdlRunSame

open MdlDefs BatchVar CutSharp GrowData GrowKernel GrowRuns ChainStep KineticRefresh MdlRunLevel MdlRunReset MdlRunRegion MdlRunChain
  MdlRunWeight MdlRunDrift MdlRunFall MdlRunBatch

/-- The law of the random numbers of a run: independent draws from `ρ`. -/
local notation "draws" => CostSequential.draws

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : Type*} [Fintype J] {ι : Type*} {L M : E → ℝ} {F : E → E} {w : ι → ℝ} {g : ι → E → E} {κ γ : ℝ}
  {l : ℝ → ℝ} {z₀ : E × E}

/-- **One step of the algorithm with a check.** A state with `M(x) + |v|² > l h` is first replaced by `z₀`. Then the step of the
algorithm is made with the random numbers `u`, which are the two halves of the batch and the refresh vector. -/
noncomputable def checked (M : E → ℝ) (l : ℝ → ℝ) (z₀ : E × E) (h γ κ : ℝ) (g : ι → E → E) (z : E × E)
    (u : ((J → ι) × (J → ι)) × E) : E × E := move h γ κ g (restart (Nm M) (l h) z₀ z) u

/-- Below the level the check does nothing. -/
theorem checked_eq {h : ℝ} {z : E × E} (hz : Nm M z ≤ l h) (u : ((J → ι) × (J → ι)) × E) :
    checked M l z₀ h γ κ g z u = move h γ κ g z u := by rw [checked, restart_in hz]

variable [Fintype ι] [DecidableEq J] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (J → ι)]
  [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]

omit [DecidableEq J] in
theorem move_meas' (P : Split L F w g) (hN : 2 ≤ Fintype.card J) (h γ κ : ℝ) :
    Measurable fun q : (E × E) × (((J → ι) × (J → ι)) × E) => move h γ κ g q.1 q.2 := by
  classical
  have := move_meas (γ := γ) (ξ := fun _ => er w g) hN (msr (κ := κ) P h)
  rwa [ms_er] at this

omit [DecidableEq J] in
theorem checked_meas (P : Split L F w g) (cM : Continuous M) (hN : 2 ≤ Fintype.card J) (l : ℝ → ℝ) (z₀ : E × E) (h γ κ : ℝ) :
    Measurable fun q : (E × E) × (((J → ι) × (J → ι)) × E) => checked M l z₀ h γ κ g q.1 q.2 :=
  (move_meas' P hN h γ κ).comp
    (((restart_meas (vel_Nm' cM).measurable (l h) z₀).comp measurable_fst).prodMk measurable_snd)

omit [DecidableEq J] in
theorem checked_meas' (P : Split L F w g) (cM : Continuous M) (hN : 2 ≤ Fintype.card J) (l : ℝ → ℝ) (z₀ : E × E) (h γ κ : ℝ)
    (z : E × E) : Measurable fun u : ((J → ι) × (J → ι)) × E => checked M l z₀ h γ κ g z u := by
  have m : Measurable fun u : ((J → ι) × (J → ι)) × E => (z, u) := measurable_const.prodMk measurable_id
  have := (checked_meas P cM hN l z₀ h γ κ).comp m
  exact this

/-- **The kernel of the algorithm with the check** is the law of `checked`. -/
theorem trans2 (P : Split L F w g) (cM : Continuous M) (hN : 2 ≤ Fintype.card J) (l : ℝ → ℝ) (z₀ : E × E) (h γ κ : ℝ) (z : E × E) :
    Pr (ms w g) (nB (J := J) (er w g)) ν (KB κ fun _ => er w g) cM l z₀ γ h z =
      (ν.prod (stdGaussian E)).map (checked M l z₀ h γ κ g z) := by
  have e := congrFun (GrowMain.trans_eq (ν := ν) (γ := γ) (ξ := fun _ => er w g) hN (msr (κ := κ) P h))
    (restart (Nm M) (l h) z₀ z)
  rw [ms_er, trans_move] at e
  change _ = (ν.prod (stdGaussian E)).map (move h γ κ g (restart (Nm M) (l h) z₀ z))
  rw [e, Pr, Kernel.comp_apply, Mr_apply]
  exact (Kernel.comp_apply _ _ _).symm

/-- **The check acts rarely.** The runs with and without the check start at `z` and use the same random numbers. For every power `q`
and every `θ > 0`, the first `n` steps differ with probability at most `C n h^q e^{θ (L(x) + |v|²)}`. -/
theorem same (P : Split L F w g) (U : Gauge L M) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (κ0 : 0 < κ) {ℓ C₀ α a ε h₀ : ℝ}
    (W : Wgt L F γ ℓ C₀ α a) (g0 : 0 < γ) (e1 : ε ≤ 1 / 100) (e2 : ε * Big E γ ℓ α a ≤ 1)
    (X : Lev L M F (ms w g) (nB (J := J) (er w g)) (SB (er w g)) (KB κ fun _ => er w g) (fun x => ∑ i, ‖er w g i x‖ ^ 2) l z₀ ε h₀)
    (q : ℕ) {θ : ℝ} (θ0 : 0 < θ) : ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ (z : E × E) (n : ℕ),
      (draws (ν.prod (stdGaussian E))).real
        {u | ∃ k ≤ n, run (move h γ κ g) z u k ≠ run (checked M l z₀ h γ κ g) z u k} ≤ C * n * h ^ q * exp (θ * Nm L z) := by
  have D := data P U hN hν κ0
  have cL := P.model.smooth.continuous
  obtain ⟨t, t0, t1, t2⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 32 ∧ 2 * t ≤ θ :=
    ⟨min (1 / 32) (θ / 2), by positivity, min_le_left _ _, by linarith [min_le_right (1 / 32) (θ / 2)]⟩
  obtain ⟨K, K0, dr⟩ := drift D W g0 e1 e2 X t0 t1
  obtain ⟨C, C0, fr⟩ := out D X.top q (θ := t / 4) (by positivity)
  have p1 : 0 < C + 1 := by linarith
  have p2 : 0 ≤ K / t := by positivity
  refine ⟨(1 + K / t) * (C + 1), by positivity, fun h h0 h1 z n => ?_⟩
  have hq : 0 < h ^ q := pow_pos h0 q
  have h2 := h1.trans X.h1
  have two := fun z => W.two P.model.one z
  have N0 := MdlCutLaw.Nm_nonneg P.model.one
  have r := differ (ρ := ν.prod (stdGaussian E)) (F := move h γ κ g) (F' := checked M l z₀ h γ κ g)
    (checked_meas P U.smooth.continuous hN l z₀ h γ κ) (bad := {z | l h < Nm M z}) (fun z hz u => (checked_eq (not_lt.mp hz) u).symm) (G := fun z => exp (t * Vh L F a z))
    (((W.cont cL).measurable.const_mul t).exp) (fun z => (exp_pos _).le) (a := t * h) (d := K * h) (M := 1 / ((C + 1) * h ^ q))
    (by positivity) (by nlinarith) (by positivity) (fun z => ?_) (by positivity) (fun z hz => ?_) z n
  · refine r.trans ?_
    have e : K * h / (t * h) = K / t := by field_simp
    rw [e, div_div_eq_mul_div, div_one]
    have g1 : exp (t * Vh L F a z) ≤ exp (θ * Nm L z) := by
      refine exp_le_exp.mpr ?_
      calc _ ≤ t * (2 * Nm L z) := mul_le_mul_of_nonneg_left (two z).2 t0.le
        _ = 2 * t * Nm L z := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right t2 (N0 z)
    have g2 : 1 ≤ exp (θ * Nm L z) := one_le_exp (mul_nonneg θ0.le (N0 z))
    calc (n : ℝ) * ((exp (t * Vh L F a z) + K / t) * ((C + 1) * h ^ q))
        ≤ n * ((exp (θ * Nm L z) + K / t * exp (θ * Nm L z)) * ((C + 1) * h ^ q)) := by
          gcongr; exact le_mul_of_one_le_right p2 g2
      _ = _ := by ring
  · have m : Measurable fun y : E × E => ENNReal.ofReal (exp (t * Vh L F a y)) :=
      (((W.cont cL).measurable.const_mul t).exp).ennreal_ofReal
    have mv := checked_meas' P U.smooth.continuous hN l z₀ h γ κ z
    have := dr h h0 h1 z
    rw [trans2 P U.smooth.continuous hN, lintegral_map m mv] at this
    exact this
  · have a1 := fr h h0 h2 z hz
    have a2 : exp (t / 4 * Nm L z) ≤ exp (t * Vh L F a z) := by
      refine exp_le_exp.mpr ?_
      calc _ = t * (Nm L z / 4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (two z).1 t0.le
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) ≤ C * h ^ q * exp (t / 4 * Nm L z) := a1
      _ ≤ (C + 1) * h ^ q * exp (t * Vh L F a z) := by gcongr; linarith
      _ = _ := by ring

end RTS.MdlRunSame
