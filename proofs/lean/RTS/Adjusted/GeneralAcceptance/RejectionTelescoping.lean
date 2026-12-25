import RTS.Adjusted.GeneralAcceptance.AcceptanceDefs
import RTS.Adjusted.GeneralAcceptance.RejectionOverSegments

/-!
# A trajectory is rejected at most `K` times as often as one step
(paper: `thm:acceptance`, Step 1 of the proof, and `cor:acceptance-warm`(i))

The sampler of `AccDefs` uses exact gradients. Its stationary law `stat U` is `rho U` of the module `Sampler`, divided by `∫ e^{-U}` (`stat_eq`), or
`rho` of the potential `U + log ∫ e^{-U}` (`stat_rho`). So all results for `rho` apply to it. With exact gradients the batch is a single point, and a
trajectory of `K` DKD steps is a reversal-paired family (`paired`), which is the hypothesis of the exactness theorem.

* `steps`: the rejection rate of `K` steps is at most `K` times the rejection rate of one step, in the stationary law.
* `refreshed`: the same bound holds for a trajectory with refreshes of the direction anywhere between its steps and one test at its end.

Both follow from the level crossing in `AccTelePath`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.AccTele

open Sampler GelScore AccDefs AccTelePath TestedPath Refreshes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : E → ℝ} {s : E → E} {M : ℝ}

/-! ### The stationary law -/

/-- The stationary law is `rho U` divided by `∫ e^{-U}`. -/
theorem stat_eq (U : E → ℝ) : stat U = ENNReal.ofReal (∫ x, exp (-U x))⁻¹ • rho U := by
  have h : law U = ENNReal.ofReal (∫ x, exp (-U x))⁻¹ • (volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-U x)) := by
    rw [law, Measure.tilted, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext x
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul' (exp_pos _).le]
    congr 1; rw [div_eq_inv_mul]
  rw [stat, h, Measure.prod_smul_left]; rfl

theorem norm_pos (T : Tar U s M) : 0 < ∫ x, exp (-U x) := integral_exp_pos T.int

/-- The stationary law is `rho` for the potential with the constant that normalizes it. -/
theorem stat_rho (T : Tar U s M) : stat U = rho fun x => U x + log (∫ x, exp (-U x)) := by
  have Z0 := norm_pos T
  rw [stat, rho, law, Measure.tilted]
  congr 2; funext x
  rw [neg_add, exp_add, exp_neg (log _), exp_log Z0, div_eq_mul_inv]

theorem prob (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) : IsProbabilityMeasure (stat U) := by
  haveI := T.prob
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  unfold stat; infer_instance

/-- A constant in the potential does not change the energy error. -/
theorem energy_add_const {B : Type*} (g : B → E → E) (l : List (Sub × B)) (c : ℝ) (z : Phase E) :
    energy (fun x => U x + c) g l z = energy U g l z := by unfold energy; ring

theorem measurable_fld (T : Tar U s M) : Measurable fun p : E × Unit => fld s p.2 p.1 := by
  have := T.cont.measurable
  unfold fld; fun_prop

theorem measurable_en (T : Tar U s M) (h : ℝ) (K : ℕ) : Measurable (Sampler.run (fld s) (traj h K)) ∧ Measurable (en U s h K) := by
  obtain ⟨a, b⟩ := measurable_run' (measurable_fld T) (traj h K)
  have mU := T.contU.measurable
  exact ⟨a, by unfold en energy; fun_prop⟩

/-- **A trajectory with exact gradients is a reversal-paired family**, with a single point as the batch. So `thm:exactness` applies to it. -/
theorem paired (T : Tar U s M) (h : ℝ) (K : ℕ) :
    Paired (stat U) (dirac ()) (fun _ => Sampler.run (fld s) (traj h K)) Sampler.flip id fun _ => en U s h K := by
  obtain ⟨m1, m2⟩ := measurable_en T h K
  have rv : (traj h K).reverse = traj h K := (moves_rev (T := DKD h) rfl fun _ : Fin K => ()).symm
  have hr : ∀ z, Sampler.run (fld s) (traj h K) (Sampler.flip (Sampler.run (fld s) (traj h K) z)) = Sampler.flip z := fun z => by
    have := run_reverse (fld s) (traj h K) z
    rwa [rv] at this
  have ht : ∀ z, tot (fld s) (traj h K) (Sampler.flip (Sampler.run (fld s) (traj h K) z)) = -tot (fld s) (traj h K) z := fun z => by
    have := tot_reverse (fld s) (traj h K) z
    rwa [rv] at this
  rw [stat_rho T]
  exact
  { measΨ := m1.comp measurable_fst
    measW := m2.comp measurable_fst
    flip := flip_flip
    flipρ := flip_rho
    ι_invol := fun _ => rfl
    ιΞ := MeasurePreserving.id _
    pair := fun _ z => hr z
    odd := fun _ z => by
      simp only [en, energy, hr, ht]; simp only [Sampler.flip]; ring
    cov := fun _ f hf => by
      have := lintegral_energy (measurable_fld T) (T.contU.measurable.add_const (log (∫ x, exp (-U x)))) (traj h K) hf
      simp only [energy_add_const] at this
      exact this }

/-! ### The acceptance rate -/

theorem integrable_test (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (K : ℕ) :
    Integrable (fun z => min 1 (exp (-en U s h K z))) (stat U) := by
  haveI := prob T hD
  have m := (measurable_en T h K).2
  refine Integrable.of_bound (C := 1) (by fun_prop) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (exp_pos _).le)]
  exact min_le_left _ _

theorem pacc_le_one (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (K : ℕ) : pacc U s h K ≤ 1 := by
  haveI := prob T hD
  have := integral_mono (integrable_test T hD h K) (integrable_const (1 : ℝ)) fun z => min_le_left _ _
  simpa [pacc] using this

/-- The rejection rate as an integral of nonnegative extended reals. -/
theorem lintegral_reject (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (K : ℕ) :
    ∫⁻ z, (1 - acc (en U s h K) z) ∂stat U = ENNReal.ofReal (1 - pacc U s h K) := by
  haveI := prob T hD
  have i := integrable_test T hD h K
  have e : 1 - pacc U s h K = ∫ z, (1 - min 1 (exp (-en U s h K z))) ∂stat U := by
    rw [integral_sub (integrable_const _) i]; simp [pacc]
  have i1 : Integrable (fun z => 1 - min 1 (exp (-en U s h K z))) (stat U) := (integrable_const _).sub i
  rw [e, ofReal_integral_eq_lintegral_ofReal i1 (.of_forall fun z => sub_nonneg.mpr (min_le_left _ _))]
  refine lintegral_congr fun z => ?_
  rw [acc, ENNReal.ofReal_sub _ (le_min zero_le_one (exp_pos _).le), ENNReal.ofReal_one, ENNReal.ofReal_min, ENNReal.ofReal_one]

/-! ### Trajectories as segments of a tested path -/

/-- `K` DKD steps as one segment of a tested path. -/
noncomputable def seg (U : E → ℝ) (s : E → E) (h : ℝ) (K : ℕ) : Kernel (Phase E × ℝ) (Phase E × ℝ) :=
  batchK (dirac ()) (fun _ => Sampler.run (fld s) (traj h K)) fun _ => en U s h K

theorem segment (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (K : ℕ) : Segment (stat U) Sampler.flip (seg U s h K) :=
  haveI := prob T hD
  segment_step (paired T h K)

theorem lintegral_seg (T : Tar U s M) (h : ℝ) (K : ℕ) {G : Phase E × ℝ → ℝ≥0∞} (hG : Measurable G) (y : Phase E × ℝ) :
    ∫⁻ y', G y' ∂seg U s h K y = G (Sampler.run (fld s) (traj h K) y.1, y.2 + en U s h K y.1) := by
  have P := paired T h K
  rw [seg, lintegral_batchK P.measΨ P.measW hG]
  simp

/-- The rejection rate of a trajectory, tested at its end, is one minus its acceptance rate. -/
theorem rej_seg (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (K : ℕ) :
    rej (stat U) [seg U s h K] = ENNReal.ofReal (1 - pacc U s h K) := by
  rw [rej_single, ← lintegral_reject T hD h K]
  refine lintegral_congr fun z => ?_
  rw [lintegral_seg T h K measurable_test]
  simp only [zero_add, acc]

theorem en_succ (h : ℝ) (K : ℕ) (z : Phase E) :
    Sampler.run (fld s) (traj h (K + 1)) z = Sampler.run (fld s) (traj h K) (Sampler.run (fld s) (traj h 1) z) ∧
      en U s h (K + 1) z = en U s h 1 z + en U s h K (Sampler.run (fld s) (traj h 1) z) := by
  have e : traj h (K + 1) = traj h 1 ++ traj h K := by simp [traj, moves, List.ofFn_succ]
  constructor
  · rw [e, Sampler.run_append]
  · simp only [en, energy, e, Sampler.run_append, tot_append]; ring

/-- **The rejection rate of `K` steps is at most `K` times the rejection rate of one step**, for the target `e^{-U}` with a Lipschitz score, in the
stationary law and at every step size. -/
theorem steps (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (K : ℕ) : 1 - pacc U s h K ≤ K * (1 - pacc U s h 1) := by
  haveI := prob T hD
  have key : rej (stat U) [seg U s h K] ≤ K * rej (stat U) [seg U s h 1] := by
    induction K with
    | zero =>
      rw [rej_seg T hD]
      have : pacc U s h 0 = 1 := by simp [pacc, en, energy, traj, moves, Sampler.run, tot]
      simp [this]
    | succ K ih =>
      have e : rej (stat U) [seg U s h (K + 1)] = rej (stat U) [seg U s h 1, seg U s h K] := by
        unfold rej
        refine lintegral_congr fun z => ?_
        rw [← run_eq _ measurable_test, ← run_eq _ measurable_test]
        simp only [RTS.run]
        rw [lintegral_seg T h _ measurable_test, lintegral_seg T h _ (measurable_test.lintegral_kernel), lintegral_seg T h _ measurable_test]
        simp only [(en_succ (U := U) (s := s) h K z).2, add_assoc]
      rw [e]
      refine (rej_cons (segment T hD h 1) fun κ hκ => ?_).trans ?_
      · rw [List.mem_singleton.mp hκ]; exact segment T hD h K
      · push_cast; rw [add_mul, one_mul, add_comm]; gcongr
  have p : 0 ≤ 1 - pacc U s h 1 := sub_nonneg.mpr (pacc_le_one T hD h 1)
  rw [rej_seg T hD, rej_seg T hD, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)] at key
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg K) p)).mp key

/-! ### Refreshes between the steps -/

/-- The segments of a trajectory with refreshes. `none` stands for one DKD step of arc `h`, and `some O` for a refresh of the direction by `O`. -/
noncomputable def part (U : E → ℝ) (s : E → E) (h : ℝ) : Option (Kernel (Dir E) (Dir E)) → Kernel (Phase E × ℝ) (Phase E × ℝ)
  | none => seg U s h 1
  | some O => refreshK (lift O)

theorem segment_part (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) {w : List (Option (Kernel (Dir E) (Dir E)))}
    (hw : ∀ O, some O ∈ w → IsMarkovKernel O ∧ IsRefresh O) : ∀ κ ∈ w.map (part U s h), Segment (stat U) Sampler.flip κ := fun κ hκ => by
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hκ
  cases o with
  | none => exact segment T hD h 1
  | some O =>
    obtain ⟨m, r⟩ := hw O ho
    have st := stat_rho T
    haveI : IsProbabilityMeasure (rho fun x => U x + log (∫ x, exp (-U x))) := st ▸ prob T hD
    rw [st]
    exact segment_lift r

/-- **Refreshes between the steps do not change the bound.** A path of `K` DKD steps with refreshes of the direction anywhere between them, tested once at
its end as in `thm:refresh`(ii), is rejected at most `K` times as often as a single step, for a start with the stationary law. -/
theorem refreshed (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) {w : List (Option (Kernel (Dir E) (Dir E)))}
    (hw : ∀ O, some O ∈ w → IsMarkovKernel O ∧ IsRefresh O) :
    rej (stat U) (w.map (part U s h)) ≤ (w.countP Option.isNone : ℕ) * ENNReal.ofReal (1 - pacc U s h 1) := by
  haveI := prob T hD
  refine (rej_le (segment_part T hD h hw)).trans (le_of_eq ?_)
  induction w with
  | nil => simp
  | cons o w ih =>
    have ih' := ih fun O hO => hw O (by simp [hO])
    rw [List.map_cons, List.map_cons, List.sum_cons, ih']
    cases o with
    | none =>
      change rej (stat U) [seg U s h 1] + _ = _
      rw [rej_seg T hD]; simp [add_mul, add_comm]
    | some O =>
      obtain ⟨m, -⟩ := hw O (by simp)
      haveI : IsMarkovKernel (lift O) := by unfold lift; infer_instance
      change rej (stat U) [refreshK (lift O)] + _ = _
      rw [rej_refresh]; simp

end RTS.AccTele
