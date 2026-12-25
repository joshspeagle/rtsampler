import RTS.Adjusted.GeneralAcceptance.RejectionTelescoping
import RTS.Bias.Shadow.RayTracerFlows
import RTS.Dynamics.GaussianEnergy.KdkEnergyError

/-!
# One DKD step seen from its midpoint
(paper: `thm:acceptance`, Step 2 of the proof)

A DKD step of arc `h = 2 r` from `(x, u)` has the midpoint `y = x + r u`, where its kick acts. Let `w` be the direction after half of the kick. The
start is then `x = y + r K_r(-w)` with `u = -K_r(-w)`, and the end is `x' = y + r K_r(w)` with `u' = K_r(w)`, where `K_r` is the kick of arc `r` at `y`.
The energy error is `av w - av (-w)` for the function `av` of `AccDefs`, which contains the potential at the end and the Jacobian of half of the kick.

* `energy_odd`: the energy error is `av w - av (-w)`.
* `midpoint`: the change of variables from `(x, u)` to `(y, w)`.
* `mid`: the law of the midpoint in the stationary law.
* `one`: the rejection rate of one step is the asymmetry of `exp (-av U s r y w)` under `w ↦ -w`, integrated over `y` and `w`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.AccMid

open Sampler GelScore AccDefs AccTele
open ShadowDensity (KK_neg_left KK_neg_cancel ZK_neg_cancel)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Two halves of a kick -/

/-- The normalizer after a flip of the direction and of the field. -/
theorem ZK_neg (V : E) (w : Dir E) : ZK V (-w) = ZK (-V) w := by simp [ZK, Z, inner_neg_left, inner_neg_right]

theorem KK_neg (V : E) (w : Dir E) : KK V (-w) = -KK (-V) w := by rw [KK_neg_left, neg_neg]

/-- If `w` is the direction after half of a kick, then the kick starts at `K_{-V} w` and ends at `K_V w`, and the normalizers of the two halves
multiply. -/
theorem halves (V : E) (w : Dir E) : KK (V + V) (KK (-V) w) = KK V w ∧ ZK (V + V) (KK (-V) w) * ZK (-V) w = ZK V w := by
  have a : KK V (KK (-V) w) = w := by simpa using KK_neg_cancel (-V) w
  have b : ZK V (KK (-V) w) = (ZK (-V) w)⁻¹ := by simpa using ZK_neg_cancel (-V) w
  refine ⟨by rw [← LargeKdk.KK_two, a], ?_⟩
  rw [LargeKdk.ZK_two, a, b, mul_assoc, inv_mul_cancel₀ (ZK_pos _ _).ne', mul_one]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {U : E → ℝ} {s : E → E} {M : ℝ}

/-! ### The change of variables -/

/-- **From the start `(x, u)` to the midpoint `y = x + r u` and the direction `w` after half of the kick**, for any measurable field `V` at the
midpoint. The start has the direction `K_{-V(y)} w`. -/
theorem midpoint {V : E → E} (mV : Measurable V) (r : ℝ) {F : Phase E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F (z.1 + r • (z.2 : E), z.2) ∂(volume.prod (unif E)) =
      ∫⁻ y, ∫⁻ w, F (y, KK (-V y) w) * ENNReal.ofReal (exp (-(cod E * log (ZK (-V y) w)))) ∂unif E := by
  have m : Measurable fun z : Phase E => F (z.1 + r • (z.2 : E), z.2) := hF.comp (by fun_prop)
  rw [lintegral_prod_symm' _ m]
  have t : ∀ u : Dir E, ∫⁻ x, F (x + r • (u : E), u) = ∫⁻ y, F (y, u) := fun u =>
    lintegral_add_right_eq_self (μ := (volume : Measure E)) (fun x => F (x, u)) (r • (u : E))
  simp only [t]
  rw [← lintegral_prod_symm' _ hF, lintegral_prod _ hF.aemeasurable]
  exact lintegral_congr fun y => (lintegral_KK (-V y) (hF.comp measurable_prodMk_left)).symm

/-- The direction after a kick with the field at the position, and its normalizer, are measurable. -/
theorem measurable_kick (T : Tar U s M) (r : ℝ) : (Measurable fun p : Phase E => KK (r • fld s () p.1) p.2) ∧
    Measurable fun p : Phase E => ZK (r • fld s () p.1) p.2 := by
  have ms := T.cont.measurable
  have mf : Measurable fun p : Phase E => (r • fld s () p.1, p.2) := by unfold fld; fun_prop
  have a := (measurable_KK (E := E)).comp mf
  have b := (measurable_ZK (E := E)).comp mf
  simp only [Function.comp_def] at a b
  exact ⟨a, b⟩

theorem measurable_av (T : Tar U s M) (r : ℝ) : Measurable fun p : Phase E => av U s r p.1 p.2 := by
  have mU := T.contU.measurable
  obtain ⟨a, b⟩ := measurable_kick T r
  have a' : Measurable fun p : Phase E => (KK (r • fld s () p.1) p.2 : E) := measurable_subtype_coe.comp a
  have c : Measurable fun p : Phase E => U (p.1 + r • (KK (r • fld s () p.1) p.2 : E)) := mU.comp (measurable_fst.add (a'.const_smul r))
  exact c.add (b.log.const_mul _)

theorem measurable_av_dir (T : Tar U s M) (r : ℝ) (y : E) : Measurable fun w : Dir E => av U s r y w := by
  have := (measurable_av T r).comp (measurable_prodMk_left (x := y))
  simpa only [Function.comp_def] using this

/-- The weight of the start `(x, u)` in the variables `(y, w)` is `exp (-av (-w))`. -/
theorem weight_start (r : ℝ) (y : E) (w : Dir E) :
    exp (-U (y - r • (KK (-(r • fld s () y)) w : E))) * exp (-(cod E * log (ZK (-(r • fld s () y)) w))) = exp (-av U s r y (-w)) := by
  rw [← exp_add, av, kk, KK_neg, ZK_neg]
  congr 1
  have e : y + r • ((-KK (-(r • fld s () y)) w : Dir E) : E) = y - r • (KK (-(r • fld s () y)) w : E) := by
    rw [show ((-KK (-(r • fld s () y)) w : Dir E) : E) = -(KK (-(r • fld s () y)) w : E) from rfl, smul_neg, sub_eq_add_neg]
  rw [e]; ring

/-- **The energy error of one step.** With the midpoint `y = x + (h/2) u` of a step from `(x, u)` and the direction `w` after half of its kick, the energy
error is `av w - av (-w)`, an odd function of `w`. -/
theorem energy_odd (h : ℝ) (z : Phase E) {y : E} (hy : y = z.1 + (h / 2) • (z.2 : E)) {w : Dir E} (hw : w = KK ((h / 2) • fld s () y) z.2) :
    en U s h 1 z = av U s (h / 2) y w - av U s (h / 2) y (-w) := by
  have V : h • fld s () y = (h / 2) • fld s () y + (h / 2) • fld s () y := by rw [← add_smul, add_halves]
  have u : KK (-((h / 2) • fld s () y)) w = z.2 := by rw [hw, KK_neg_cancel]
  obtain ⟨a, b⟩ := halves ((h / 2) • fld s () y) w
  rw [u, ← V] at a b
  have x : y - (h / 2) • (z.2 : E) = z.1 := by rw [hy, add_sub_cancel_right]
  have start := weight_start (U := U) (s := s) (h / 2) y w
  rw [u, x, ← exp_add] at start
  have e := exp_injective start
  have l : log (ZK (h • fld s () y) z.2) + log (ZK (-((h / 2) • fld s () y)) w) = log (ZK ((h / 2) • fld s () y) w) := by
    rw [← b, log_mul (ZK_pos _ _).ne' (ZK_pos _ _).ne']
  have t : en U s h 1 z = U (y + (h / 2) • (KK (h • fld s () y) z.2 : E)) - U z.1 + cod E * log (ZK (h • fld s () y) z.2) := by
    simp [en, energy, traj, moves, DKD, Sampler.run, act, tot, lz, hy]
  rw [t, a, av, kk, ← l]
  linear_combination e

/-- **The law of the midpoint** `x + r u` in the stationary law, for every `r`. -/
theorem mid (T : Tar U s M) (_hD : 2 ≤ Module.finrank ℝ E) (r : ℝ) {G : E → ℝ≥0∞} (mG : Measurable G) :
    ENNReal.ofReal (∫ x, exp (-U x))⁻¹ * ∫⁻ y, G y * ∫⁻ w, ENNReal.ofReal (exp (-av U s r y w)) ∂unif E = ∫⁻ z, G (z.1 + r • (z.2 : E)) ∂stat U := by
  have mU := T.contU.measurable
  have ms := T.cont.measurable
  have mz : Measurable fun z : Phase E => G (z.1 + r • (z.2 : E)) := mG.comp (by fun_prop)
  rw [stat_eq, lintegral_smul_measure, lintegral_rho mU mz, smul_eq_mul]
  congr 1
  have mF : Measurable fun p : Phase E => ENNReal.ofReal (exp (-U (p.1 - r • (p.2 : E)))) * G p.1 := by fun_prop
  have h := midpoint (V := fun y => r • fld s () y) (by unfold fld; fun_prop) r mF
  simp only [add_sub_cancel_right] at h
  rw [h]
  refine lintegral_congr fun y => ?_
  have m1 : Measurable fun w : Dir E => ENNReal.ofReal (exp (-av U s r y w)) := (measurable_av_dir T r y).neg.exp.ennreal_ofReal
  have m2 : Measurable fun w : Dir E => ENNReal.ofReal (exp (-av U s r y (-w))) := m1.comp unif_neg.measurable
  rw [← unif_neg.lintegral_comp m1, ← lintegral_const_mul _ m2]
  refine lintegral_congr fun w => ?_
  rw [← weight_start (U := U) (s := s) r y w, ENNReal.ofReal_mul (exp_pos _).le]
  ring

/-! ### The rejection rate of one step -/

/-- The mean of `|1 - e^{-W}|` is twice the rejection rate, because `E e^{-W} = 1`. -/
theorem two_reject (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (K : ℕ) :
    ∫⁻ z, ENNReal.ofReal |1 - exp (-en U s h K z)| ∂stat U = 2 * ENNReal.ofReal (1 - pacc U s h K) := by
  haveI := prob T hD
  have me := (measurable_en T h K).2
  have one : ∫⁻ z, ENNReal.ofReal (exp (-en U s h K z)) ∂stat U = 1 := by
    simpa using (paired T h K).cov () (fun _ => 1) measurable_const
  have ma := measurable_acc me
  have p : ∀ z, ENNReal.ofReal |1 - exp (-en U s h K z)| + 1 = 2 * (1 - acc (en U s h K) z) + ENNReal.ofReal (exp (-en U s h K z)) := fun z => by
    have q : (1 : ℝ≥0∞) - acc (en U s h K) z = ENNReal.ofReal (1 - min 1 (exp (-en U s h K z))) := by
      rw [acc, ENNReal.ofReal_sub _ (le_min zero_le_one (exp_pos _).le), ENNReal.ofReal_one, ENNReal.ofReal_min, ENNReal.ofReal_one]
    have e0 := (exp_pos (-en U s h K z)).le
    have m1 : 0 ≤ 1 - min 1 (exp (-en U s h K z)) := sub_nonneg.mpr (min_le_left _ _)
    have o : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    have t : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
    rw [q, o, t, ← ENNReal.ofReal_add (abs_nonneg _) zero_le_one, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) e0]
    congr 1
    rcases le_total 1 (exp (-en U s h K z)) with g | g
    · rw [min_eq_left g, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right g, abs_of_nonneg (by linarith)]; ring
  have i := lintegral_congr (μ := stat U) p
  have m2 : Measurable fun z => 2 * (1 - acc (en U s h K) z) := by fun_prop
  have m3 : Measurable fun z => 1 - acc (en U s h K) z := by fun_prop
  rw [lintegral_add_right _ measurable_const, lintegral_add_left m2, one, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ m3,
    lintegral_reject T hD h K] at i
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp i

/-- **One step at its midpoint.** The rejection rate of a DKD step in the stationary law is the asymmetry of `exp (-av)` under a flip of the direction
at the midpoint. -/
theorem one (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) : ENNReal.ofReal (1 - pacc U s h 1) =
    ENNReal.ofReal (2 * ∫ x, exp (-U x))⁻¹ * ∫⁻ y, ∫⁻ w, ENNReal.ofReal |exp (-av U s (h / 2) y w) - exp (-av U s (h / 2) y (-w))| ∂unif E := by
  have mU := T.contU.measurable
  have ms := T.cont.measurable
  have me := (measurable_en T h 1).2
  have Z0 := norm_pos T
  have k := two_reject T hD h 1
  have m1 : Measurable fun z => ENNReal.ofReal |1 - exp (-en U s h 1 z)| := by fun_prop
  rw [stat_eq, lintegral_smul_measure, lintegral_rho mU m1, smul_eq_mul] at k
  -- the integrand in terms of the midpoint and the direction at the start
  obtain ⟨F, hF⟩ : ∃ F : Phase E → ℝ≥0∞, F = fun p => ENNReal.ofReal |exp (-U (p.1 - (h / 2) • (p.2 : E))) -
      exp (-(U (p.1 + (h / 2) • (KK (h • fld s () p.1) p.2 : E)) + cod E * log (ZK (h • fld s () p.1) p.2)))| := ⟨_, rfl⟩
  obtain ⟨mK, mZ⟩ := measurable_kick T h
  have mF : Measurable F := by rw [hF]; fun_prop
  have start : ∀ z : Phase E, ENNReal.ofReal (exp (-U z.1)) * ENNReal.ofReal |1 - exp (-en U s h 1 z)| = F (z.1 + (h / 2) • (z.2 : E), z.2) := fun z => by
    have e : en U s h 1 z = U (z.1 + (h / 2) • (z.2 : E) + (h / 2) • (KK (h • fld s () (z.1 + (h / 2) • (z.2 : E))) z.2 : E)) - U z.1 +
        cod E * log (ZK (h • fld s () (z.1 + (h / 2) • (z.2 : E))) z.2) := by
      simp [en, energy, traj, moves, DKD, Sampler.run, act, tot, lz]
    rw [← ENNReal.ofReal_mul (exp_pos _).le, hF]
    simp only [add_sub_cancel_right]
    congr 1
    rw [← abs_of_pos (exp_pos (-U z.1)), ← abs_mul, abs_of_pos (exp_pos (-U z.1)), mul_sub, mul_one, ← exp_add, e]
    congr 3; ring
  have V : ∀ y, h • fld s () y = (h / 2) • fld s () y + (h / 2) • fld s () y := fun y => by rw [← add_smul, add_halves]
  -- the integrand in terms of the midpoint and the direction after half of the kick
  have half : ∀ (y : E) (w : Dir E), F (y, KK (-((h / 2) • fld s () y)) w) * ENNReal.ofReal (exp (-(cod E * log (ZK (-((h / 2) • fld s () y)) w)))) =
      ENNReal.ofReal |exp (-av U s (h / 2) y w) - exp (-av U s (h / 2) y (-w))| := fun y w => by
    obtain ⟨a, b⟩ := halves ((h / 2) • fld s () y) w
    have p1 := ZK_pos ((h / 2) • fld s () y + (h / 2) • fld s () y) (KK (-((h / 2) • fld s () y)) w)
    have p2 := ZK_pos (-((h / 2) • fld s () y)) w
    rw [hF, ← ENNReal.ofReal_mul (abs_nonneg _)]
    simp only
    rw [V y, a]
    congr 1
    conv_lhs => rw [← abs_of_pos (exp_pos (-(cod E * log (ZK (-((h / 2) • fld s () y)) w))))]
    rw [← abs_mul, sub_mul, weight_start, abs_sub_comm, ← exp_add]
    congr 3
    rw [av, kk, ← b, log_mul p1.ne' p2.ne']; ring
  have c := midpoint (V := fun y => (h / 2) • fld s () y) (by unfold fld; fun_prop) (h / 2) mF
  simp only [half] at c
  simp only [start] at k
  rw [c] at k
  have two : ENNReal.ofReal (2 * ∫ x, exp (-U x))⁻¹ * 2 = ENNReal.ofReal (∫ x, exp (-U x))⁻¹ := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  have t0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  rw [← ENNReal.mul_right_inj t0 ENNReal.ofNat_ne_top, ← k, ← two]; ring

end RTS.AccMid
