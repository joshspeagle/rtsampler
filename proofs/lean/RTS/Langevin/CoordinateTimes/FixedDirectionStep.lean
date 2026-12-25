import RTS.Concentration.Coordinates.CoordinateSecondMoments
import RTS.Concentration.Coordinates.MeansFromFixedState

/-!
# One step of a fixed direction (paper: `thm:chain-times`)

For a unit vector `w` the pair `(w·x/√D, w·u)` makes the step of the limit linear chain up to small errors while `(|x|²/D,
x·u/√D)` is close to the fixed point `(R_σ, 0)`. `near_step` is the resulting inequality for the mean of an adapted norm of
the pair. It holds at every state, with an indicator for the states that are not close to the fixed point. `follow` compares
the chain from a bounded start with the orbit of the limit map, and `settle` is the uniform convergence of these orbits.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix
open scoped RealInnerProductSpace ENNReal Nat

set_option linter.unusedSectionVars false

namespace RTS.IatNear

open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift CoordNoise CoordPath CoordDrift CoordConcentration
  LimitLinear CoordStable CoordStep CoordMoment AdaptedDistance LimitMap IatPath

/-- The step of the chain of `thm:concentration` as a map of the state and the noise. The state is `(x/√D, u)`. -/
noncomputable def Φ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h σ d κ ν : ℝ)
    (p : (E × Dir E) × (E × E)) : E × Dir E := step h σ d κ ν p.1 p.2

section one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {h σ T d κ ν : ℝ}

theorem measurable_Φ : Measurable (Φ (E := E) h σ d κ ν) := measurable_step

theorem Φ_one : Φ (E := E) h σ d κ ν = stepK h σ d κ ν (1 : E →L[ℝ] E) := rfl

theorem stat_iff (μ : Measure (E × Dir E)) : Stat (Φ h σ d κ ν) (NL E) μ ↔ Stationary h σ d κ ν μ := Iff.rfl

theorem Op_PP {f : E × Dir E → ℝ≥0∞} (hf : Measurable f) : Op (Φ h σ d κ ν) (NL E) f = PP h σ d κ ν f := by
  funext s
  exact Op_stepK (K := (1 : E →L[ℝ] E)) hf s

/-- The radius along the chain, for every value of the noise. -/
theorem run_radius (h0 : 0 < h) (s : E × Dir E) (ω : ℕ → E × E) (j : ℕ) :
    ‖(run (Φ h σ d κ ν) s ω j).1‖ ≤ ‖s.1‖ + j * h := by
  induction j with
  | zero => change ‖s.1‖ ≤ _; simp
  | succ j ih =>
    have := (step_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 (run (Φ h σ d κ ν) s ω j) (ω j)).1
    change ‖(step h σ d κ ν (run (Φ h σ d κ ν) s ω j) (ω j)).1‖ ≤ _
    push_cast
    linarith

end one

variable {h σ T R : ℝ}

set_option maxHeartbeats 1000000 in
/-- **One step of a fixed direction.** `V` is an adapted norm of the limit linear chain. -/
theorem near_step (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (hR : 0 < R) (fix : Fl h σ T (R, 0) = (R, 0)) :
    ∃ (V : (Fin 2 → ℝ) → ℝ) (C r C' η D₀ : ℝ), Continuous V ∧ (∀ z, ‖z‖ ≤ V z) ∧ (∀ z, V z ≤ C * ‖z‖) ∧ 0 < C ∧ 0 ≤ r ∧ r < 1 ∧
      0 ≤ C' ∧ 0 < η ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ η →
      ∀ w : E, ‖w‖ = 1 → ∀ s : E × Dir E,
        Op (Φ h σ d κ ν) (NL E) (fun s => ENNReal.ofReal (V (co d w s) / d)) s ≤
          ENNReal.ofReal r * ENNReal.ofReal (V (co d w s) / d) + ENNReal.ofReal (C' * (1 + ‖s.1‖)) *
            (ENNReal.ofReal (1 / d) + {s : E × Dir E | η ≤ dist (obs s) (R, 0)}.indicator 1 s) := by
  obtain ⟨V, r₀, C, r0, r1, C0, Vc, V1, V2, V3, V4⟩ := adapted (stable h0 hR hσ hT fix)
  obtain ⟨n, hn⟩ : ∃ n, n = CoordStable.rate (N h σ T R 1) 1 := ⟨_, rfl⟩
  have n0 : 0 ≤ n := by rw [hn]; exact CoordStable.rate_nonneg _ _
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (1 - r₀) / (2 * C) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; exact div_pos (by linarith) (by positivity)
  have rε : r₀ + C * ε < 1 := by rw [hε]; field_simp; linarith
  obtain ⟨η, η0, D1, Hn⟩ := near h0 hσ hT hR ε0
  obtain ⟨C2, C20, Hb⟩ := bad_le (h := h) (σ := σ) (T := T) η0 1 1
  obtain ⟨C3, hC3⟩ : ∃ C3, C3 = 24 * (2 * exp (4 * 1) + 2 * exp (4 * 1)) := ⟨_, rfl⟩
  have C30 : 0 ≤ C3 := by rw [hC3]; positivity
  refine ⟨V, C, r₀ + C * ε, C * (n + ε) * (1 + C3) + C * (1 + h) * (1 + C2), η, max D1 (4 * 1), Vc, V1, V2, C0,
    by positivity, rε,
    by positivity, η0, ?_⟩
  intro E _ _ _ _ _ d κ ν P hd hν w hw s
  have hd1 := (le_max_left _ _).trans hd
  have hd2 := (le_max_right _ _).trans hd
  have d0 : 0 < d := by linarith [P.d4]
  have V0 : ∀ z, 0 ≤ V z := fun z => (norm_nonneg z).trans (V1 z)
  let bad : Set (E × E) := {ω | ¬ Good h σ d κ R η (1 : E →L[ℝ] E) (s, ω)}
  have pt : ∀ ω : E × E, ENNReal.ofReal (V (co d w (Φ h σ d κ ν (s, ω))) / d) ≤
      ENNReal.ofReal ((r₀ + C * ε) * (V (co d w s) / d)) + (ENNReal.ofReal (C * (n + ε) / d) *
        (1 + ENNReal.ofReal (‖inp (1 : E →L[ℝ] E) w ω‖ ^ 4)) +
        bad.indicator (fun _ => ENNReal.ofReal (C * (1 + h) * (1 + ‖s.1‖))) ω) := fun ω => by
    have i0 := norm_nonneg (inp (1 : E →L[ℝ] E) w ω)
    by_cases G : ω ∈ bad
    · refine le_add_left (le_add_left ?_)
      rw [Set.indicator_of_mem G]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ d0]
      have a := co_norm d0.le hw (Φ h σ d κ ν (s, ω))
      have b : ‖(Φ h σ d κ ν (s, ω)).1‖ ≤ ‖s.1‖ + h := (step_radius h0 s ω).1
      have e : 1 + ‖(Φ h σ d κ ν (s, ω)).1‖ ≤ (1 + h) * (1 + ‖s.1‖) := by nlinarith [norm_nonneg s.1]
      calc _ ≤ C * (d * (1 + ‖(Φ h σ d κ ν (s, ω)).1‖)) := (V2 _).trans (mul_le_mul_of_nonneg_left a C0.le)
        _ ≤ C * (d * ((1 + h) * (1 + ‖s.1‖))) := by gcongr
        _ = _ := by ring
    · rw [Set.indicator_of_notMem G, add_zero, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (mul_nonneg (by positivity) (div_nonneg (V0 _) d0.le))
          (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have g : ‖co d w (Φ h σ d κ ν (s, ω)) - lin h σ (c0 h σ T R) (co d w s) (inp (1 : E →L[ℝ] E) w ω)‖ ≤
          ε * (‖co d w s‖ + ‖inp (1 : E →L[ℝ] E) w ω‖) := Hn E d κ ν 1 P hd1 hν (s, ω) (not_not.mp G) w
      obtain ⟨f, hf⟩ : ∃ f, f = co d w (Φ h σ d κ ν (s, ω)) - 
        lin h σ (c0 h σ T R) (co d w s) (inp (1 : E →L[ℝ] E) w ω) := ⟨_, rfl⟩
      rw [← hf] at g
      have e1 : co d w (Φ h σ d κ ν (s, ω)) = M h σ T R *ᵥ co d w s + (N h σ T R 1 *ᵥ inp (1 : E →L[ℝ] E) w ω + f) := by
        rw [hf, lin_eq]; abel
      have k1 : V (co d w (Φ h σ d κ ν (s, ω))) ≤ r₀ * V (co d w s) + (C * (n * ‖inp (1 : E →L[ℝ] E) w ω‖) + C * ‖f‖) := by
        rw [e1]
        refine (V3 _ _).trans (add_le_add (V4 _) ((V3 _ _).trans (add_le_add ((V2 _).trans ?_) (V2 _))))
        exact mul_le_mul_of_nonneg_left (by rw [hn]; exact mulVec_le' _ _) C0.le
      have k2 : C * ‖f‖ ≤ C * (ε * (V (co d w s) + ‖inp (1 : E →L[ℝ] E) w ω‖)) := by
        refine mul_le_mul_of_nonneg_left (g.trans (mul_le_mul_of_nonneg_left ?_ ε0.le)) C0.le
        linarith [V1 (co d w s)]
      have k3 : ‖inp (1 : E →L[ℝ] E) w ω‖ ≤ 1 + ‖inp (1 : E →L[ℝ] E) w ω‖ ^ 4 := by
        nlinarith [sq_nonneg (‖inp (1 : E →L[ℝ] E) w ω‖ ^ 2 - 1), sq_nonneg (‖inp (1 : E →L[ℝ] E) w ω‖ - 1),
          sq_nonneg ‖inp (1 : E →L[ℝ] E) w ω‖]
      have k4 : V (co d w (Φ h σ d κ ν (s, ω))) ≤ (r₀ + C * ε) * V (co d w s) + C * (n + ε) * ‖inp (1 : E →L[ℝ] E) w ω‖ := by
        refine (k1.trans (add_le_add_right (add_le_add_right k2 _) _)).trans (le_of_eq ?_); ring
      calc _ ≤ ((r₀ + C * ε) * V (co d w s) + C * (n + ε) * (1 + ‖inp (1 : E →L[ℝ] E) w ω‖ ^ 4)) / d := by
            refine div_le_div_of_nonneg_right (k4.trans (add_le_add_right ?_ _)) d0.le
            exact mul_le_mul_of_nonneg_left k3 (by positivity)
        _ = _ := by ring
  have mw : Measurable fun ω : E × E => ENNReal.ofReal (‖inp (1 : E →L[ℝ] E) w ω‖ ^ 4) :=
    (measurable_inp.norm.pow_const 4).ennreal_ofReal
  have pb : NL E bad ≤ {s : E × Dir E | η ≤ dist (obs s) (R, 0)}.indicator 1 s + ENNReal.ofReal (C2 * (1 / d) ^ 1) := by
    have b := Hb E d κ ν 1 P nrm_one hd2 R (dirac s) inferInstance
    have mo : MeasurableSet {s : E × Dir E | η ≤ dist (obs s) (R, 0)} :=
      measurableSet_le measurable_const (measurable_obs.dist measurable_const)
    rw [Measure.dirac_apply' _ mo, Measure.dirac_prod] at b
    refine le_trans ?_ b
    exact Measure.le_map_apply (μ := NL E) (f := Prod.mk s) measurable_prodMk_left.aemeasurable
      {q | ¬ Good h σ d κ R η (1 : E →L[ℝ] E) q}
  have i1 := inp_moment (e := w) (nrm_one (E := E)) hw
  rw [← hC3] at i1
  obtain ⟨I, hI⟩ : ∃ I, I = {s : E × Dir E | η ≤ dist (obs s) (R, 0)}.indicator (1 : E × Dir E → ℝ≥0∞) s := ⟨_, rfl⟩
  rw [← hI] at pb ⊢
  have x0 := norm_nonneg s.1
  have m2 : Measurable fun ω : E × E => 1 + ENNReal.ofReal (‖inp (1 : E →L[ℝ] E) w ω‖ ^ 4) := measurable_const.add mw
  have m1 : Measurable fun ω : E × E => ENNReal.ofReal (C * (n + ε) / d) *
      (1 + ENNReal.ofReal (‖inp (1 : E →L[ℝ] E) w ω‖ ^ 4)) := m2.const_mul _
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal ((r₀ + C * ε) * (V (co d w s) / d)) + (ENNReal.ofReal (C * (n + ε) / d) *
        (1 + ENNReal.ofReal (‖inp (1 : E →L[ℝ] E) w ω‖ ^ 4)) +
        bad.indicator (fun _ => ENNReal.ofReal (C * (1 + h) * (1 + ‖s.1‖))) ω)) ∂NL E := lintegral_mono pt
    _ ≤ ENNReal.ofReal ((r₀ + C * ε) * (V (co d w s) / d)) + (ENNReal.ofReal (C * (n + ε) / d) * (1 + ENNReal.ofReal C3) +
        ENNReal.ofReal (C * (1 + h) * (1 + ‖s.1‖)) * (I + ENNReal.ofReal (C2 * (1 / d) ^ 1))) := by
      rw [lintegral_add_left measurable_const, lintegral_add_left m1, lintegral_const_mul _ m2,
        lintegral_add_left measurable_const, lintegral_const, lintegral_const, measure_univ, mul_one, mul_one]
      gcongr
      exact (lintegral_indicator_const_le _ _).trans (mul_le_mul_right pb _)
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ r₀ + C * ε)]
      refine add_le_add_right ?_ _
      have a1 : ENNReal.ofReal (C * (n + ε) / d) * (1 + ENNReal.ofReal C3) ≤
          ENNReal.ofReal (C * (n + ε) * (1 + C3) * (1 + ‖s.1‖)) * ENNReal.ofReal (1 / d) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one C30, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show C * (n + ε) / d * (1 + C3) = C * (n + ε) * (1 + C3) * 1 * (1 / d) by ring]
        gcongr; linarith
      have a2 : ENNReal.ofReal (C2 * (1 / d) ^ 1) = ENNReal.ofReal C2 * ENNReal.ofReal (1 / d) := by
        rw [pow_one, ENNReal.ofReal_mul C20]
      have a3 : I + ENNReal.ofReal C2 * ENNReal.ofReal (1 / d) ≤ ENNReal.ofReal (1 + C2) * (ENNReal.ofReal (1 / d) + I) := by
        rw [ENNReal.ofReal_add zero_le_one C20, ENNReal.ofReal_one, add_mul, one_mul, mul_add]
        calc I + ENNReal.ofReal C2 * ENNReal.ofReal (1 / d) ≤ (ENNReal.ofReal (1 / d) + I) +
              ENNReal.ofReal C2 * ENNReal.ofReal (1 / d) := by gcongr; exact le_add_self
          _ ≤ _ := by gcongr; exact le_self_add
      have a4 : (C * (n + ε) * (1 + C3) + C * (1 + h) * (1 + C2)) * (1 + ‖s.1‖) = C * (n + ε) * (1 + C3) * (1 + ‖s.1‖) +
          C * (1 + h) * (1 + ‖s.1‖) * (1 + C2) := by ring
      rw [a2, a4, ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
      refine add_le_add (a1.trans (mul_le_mul_right le_self_add _)) ?_
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C * (1 + h) * (1 + ‖s.1‖)), mul_assoc (ENNReal.ofReal _)]
      exact mul_le_mul_right a3 _

/-! ### The chain from a bounded start -/

/-- The hypothesis on the limit map: on every bounded set some iterate halves the distance to `(R, 0)`. -/
def Half (h σ T R : ℝ) : Prop :=
  ∀ M, ∃ n, n ≠ 0 ∧ ∀ z ∈ XM M, dist ((Fl h σ T)^[n] z) (R, 0) ≤ 2⁻¹ * dist z (R, 0)

/-- **The orbits of the limit map from a bounded set converge uniformly.** -/
theorem settle (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (hR : 0 < R) (fix : Fl h σ T (R, 0) = (R, 0)) (H : Half h σ T R)
    (M : ℝ) {η : ℝ} (hη : 0 < η) : ∃ J, ∀ j, J ≤ j → ∀ z ∈ XM M, dist ((Fl h σ T)^[j] z) (R, 0) ≤ η := by
  obtain ⟨B, hB⟩ : ∃ B, B = |M| + R + 1 := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  have dB : ∀ z ∈ XM M, dist z (R, 0) ≤ B := fun z hz => by
    obtain ⟨z1, z2⟩ := hz
    have a := le_abs_self M
    have b : 0 ≤ z.1 := (sq_nonneg _).trans z1
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, hB]
    refine max_le (abs_le.mpr ⟨by linarith [abs_nonneg M], by linarith⟩) (abs_le.mpr ⟨?_, ?_⟩) <;>
      nlinarith [sq_nonneg (z.2 - 1), sq_nonneg (z.2 + 1)]
  obtain ⟨n, hn, Hn⟩ := H (R + B)
  -- multiples of `n`
  have mul : ∀ k : ℕ, ∀ z ∈ XM M, (Fl h σ T)^[n * k] z ∈ XM (R + B) ∧ dist ((Fl h σ T)^[n * k] z) (R, 0) ≤ (2⁻¹) ^ k * B := by
    intro k z hz
    have mem : ∀ j, ((Fl h σ T)^[j] z).2 ^ 2 ≤ ((Fl h σ T)^[j] z).1 := fun j => (iter_mem h0 hσ hT hz.1 j).1
    have q : ∀ j, dist ((Fl h σ T)^[j] z) (R, 0) ≤ B → (Fl h σ T)^[j] z ∈ XM (R + B) := fun j hj => by
      refine ⟨mem j, ?_⟩
      rw [Prod.dist_eq] at hj
      have := (le_max_left _ _).trans hj
      rw [Real.dist_eq] at this
      linarith [le_abs_self (((Fl h σ T)^[j] z).1 - R)]
    induction k with
    | zero =>
      have := dB z hz
      exact ⟨q 0 this, by simpa using this⟩
    | succ k ih =>
      have e : (Fl h σ T)^[n * (k + 1)] z = (Fl h σ T)^[n] ((Fl h σ T)^[n * k] z) := by
        rw [← Function.iterate_add_apply]; congr 1; ring
      have d1 : dist ((Fl h σ T)^[n * (k + 1)] z) (R, 0) ≤ (2⁻¹) ^ (k + 1) * B := by
        rw [e]
        refine (Hn _ ih.1).trans ((mul_le_mul_of_nonneg_left ih.2 (by norm_num)).trans_eq ?_)
        ring
      refine ⟨q _ (d1.trans ?_), d1⟩
      have : (2⁻¹ : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
  -- the remaining steps
  have Lip : ∀ i : ℕ, ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ XM (R + B), dist ((Fl h σ T)^[i] z) (R, 0) ≤ L * dist z (R, 0) := fun i => by
    obtain ⟨L, HL⟩ := iter_lip h0 hσ hT i (R + B)
    have c : ((R, 0) : ℝ × ℝ) ∈ XM (R + B) := ⟨by simpa using hR.le, by simpa using B0.le⟩
    refine ⟨L, L.2, fun z hz => ?_⟩
    have := HL.dist_le_mul z hz _ c
    rwa [Function.iterate_fixed fix i] at this
  choose L L0 HL using Lip
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Finset.range n, L i + 1 := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => L0 i) one_pos
  have LS : ∀ i < n, L i ≤ S := fun i hi => by
    rw [hS]; have := Finset.single_le_sum (fun i _ => L0 i) (Finset.mem_range.mpr hi); linarith
  obtain ⟨k₀, hk⟩ := exists_pow_lt_of_lt_one (show 0 < η / (S * B) by positivity) (show (2⁻¹ : ℝ) < 1 by norm_num)
  refine ⟨n * k₀, fun j hj z hz => ?_⟩
  have np : 0 < n := Nat.pos_of_ne_zero hn
  obtain ⟨m1, m2⟩ := mul (j / n) z hz
  have e : (Fl h σ T)^[j] z = (Fl h σ T)^[j % n] ((Fl h σ T)^[n * (j / n)] z) := by
    rw [← Function.iterate_add_apply, Nat.mod_add_div]
  have le : k₀ ≤ j / n := (Nat.le_div_iff_mul_le np).mpr (by rwa [mul_comm])
  have p1 : (2⁻¹ : ℝ) ^ (j / n) ≤ 2⁻¹ ^ k₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) le
  rw [e]
  refine (HL _ _ m1).trans ?_
  calc L (j % n) * dist ((Fl h σ T)^[n * (j / n)] z) (R, 0) ≤ S * (2⁻¹ ^ k₀ * B) := by
        refine mul_le_mul (LS _ (Nat.mod_lt _ np)) (m2.trans (mul_le_mul_of_nonneg_right p1 B0.le)) dist_nonneg S0.le
    _ = 2⁻¹ ^ k₀ * (S * B) := by ring
    _ ≤ η / (S * B) * (S * B) := mul_le_mul_of_nonneg_right hk.le (by positivity)
    _ = η := by field_simp

/-- **The chain follows the orbit of the limit map** for a fixed number of steps, uniformly in bounded starts. -/
theorem follow (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) {M : ℝ} (hM : 0 ≤ M) (J : ℕ) : ∃ A, 0 ≤ A ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ),
    Par E h σ T d κ ν → ∀ s : E × Dir E, ‖s.1‖ ≤ M → ∀ j ≤ J,
      ∫⁻ ω, ENNReal.ofReal (dist (obs (run (Φ h σ d κ ν) s ω j)) ((Fl h σ T)^[j] (obs s))) ∂seqL (NL E) ≤
        ENNReal.ofReal (A * (1 / d + |ν ^ 2 * d ^ 2 - T|)) := by
  obtain ⟨M', hM'⟩ : ∃ M', M' = M + J * h := ⟨_, rfl⟩
  have M0 : 0 ≤ M' := by rw [hM']; positivity
  obtain ⟨C, C0, HC⟩ := planar_close (T := T) h0 hσ hT M0
  obtain ⟨L, HL⟩ := iter_lip (T := T) h0 hσ hT 1 (M' ^ 2)
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = (C + 2 * ((M' + h) ^ 2 + (M' + h))) * (T + 1) * Concentration.KN 1 := ⟨_, rfl⟩
  have C10 : 0 ≤ C1 := by rw [hC1]; have := Concentration.KN_nonneg 1; positivity
  have main : ∀ K ≤ J, ∃ A, 0 ≤ A ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ),
    Par E h σ T d κ ν → ∀ s : E × Dir E, ‖s.1‖ ≤ M → ∀ j ≤ K,
      ∫⁻ ω, ENNReal.ofReal (dist (obs (run (Φ h σ d κ ν) s ω j)) ((Fl h σ T)^[j] (obs s))) ∂seqL (NL E) ≤
        ENNReal.ofReal (A * (1 / d + |ν ^ 2 * d ^ 2 - T|)) := by
    intro K
    induction K with
    | zero =>
      refine fun _ => ⟨0, le_rfl, fun E _ _ _ _ _ d κ ν _ s _ j hj => ?_⟩
      obtain rfl := Nat.le_zero.mp hj
      change ∫⁻ _, ENNReal.ofReal (dist (obs s) (obs s)) ∂_ ≤ _
      simp
    | succ K ih =>
      intro hK
      obtain ⟨A, A0, HA⟩ := ih (by omega)
      refine ⟨A + (C1 + L * A), by positivity, fun E _ _ _ _ _ d κ ν P s hs j hj => ?_⟩
      obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / d + |ν ^ 2 * d ^ 2 - T| := ⟨_, rfl⟩
      have d0 : 0 < d := by linarith [P.d4]
      have δ0 : 0 ≤ δ := by rw [hδ]; positivity
      have HA' := HA E d κ ν P s hs
      rw [← hδ] at HA' ⊢
      rcases Nat.lt_or_ge j (K + 1) with h1 | h1
      · refine (HA' j (by omega)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ δ0))
        have : 0 ≤ C1 + L * A := by positivity
        linarith
      obtain rfl : j = K + 1 := by omega
      have ih' := HA' K le_rfl
      obtain ⟨z, hz⟩ : ∃ z, z = (Fl h σ T)^[K] (obs s) := ⟨_, rfl⟩
      rw [← hz] at ih'
      have e : (Fl h σ T)^[K + 1] (obs s) = Fl h σ T z := by rw [Function.iterate_succ_apply', hz]
      have rad : ∀ ω, ‖(run (Φ h σ d κ ν) s ω K).1‖ ≤ M' := fun ω => by
        refine (run_radius h0 s ω K).trans ?_
        have : (K : ℝ) * h ≤ J * h := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K ≤ J)) h0.le
        rw [hM']; linarith
      have zm : z ∈ XM (M' ^ 2) := by
        obtain ⟨a, b⟩ := iter_mem h0 hσ hT (obs_le s) K
        rw [← hz] at a b
        refine ⟨a, ?_⟩
        have c : √(obs s).1 = ‖s.1‖ := sqrt_sq (norm_nonneg _)
        rw [c] at b
        have : (K : ℝ) * h ≤ J * h := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K ≤ J)) h0.le
        have b' : √z.1 ≤ M' := by rw [hM']; linarith
        exact (sqrt_le_left M0).mp b'
      have mf : Measurable fun s' : E × Dir E => ENNReal.ofReal (dist (obs s') (Fl h σ T z)) :=
        (measurable_obs.dist measurable_const).ennreal_ofReal
      rw [e, lint_step (N := NL E) measurable_Φ s mf K, Op_PP mf]
      have pt : ∀ s' : E × Dir E, ‖s'.1‖ ≤ M' → PP h σ d κ ν (fun s' => ENNReal.ofReal (dist (obs s') (Fl h σ T z))) s' ≤
          ENNReal.ofReal (C1 * δ) + ENNReal.ofReal L * ENNReal.ofReal (dist (obs s') z) := fun s' hs' => by
        have om := Concentration.one_step_moment P M0 C0 HC 1 s' hs'
        simp only [pow_one] at om
        have l := HL.dist_le_mul (obs s') ⟨obs_le s', pow_le_pow_left₀ (norm_nonneg _) hs' 2⟩ z zm
        rw [Function.iterate_one] at l
        have tr : ∀ s'' : E × Dir E, ENNReal.ofReal (dist (obs s'') (Fl h σ T z)) ≤
            ENNReal.ofReal L * ENNReal.ofReal (dist (obs s') z) + 1 * ENNReal.ofReal (dist (obs s'') (Fl h σ T (obs s'))) :=
          fun s'' => by
            rw [one_mul, ← ENNReal.ofReal_mul L.coe_nonneg, ← ENNReal.ofReal_add (by positivity) dist_nonneg]
            refine ENNReal.ofReal_le_ofReal ((dist_triangle _ (Fl h σ T (obs s')) _).trans ?_)
            linarith
        refine (PP_mono (fun s'' => tr s'') s').trans ?_
        rw [ConcentrationRate.PP_affine _ ENNReal.one_ne_top, one_mul, add_comm]
        refine add_le_add_left (om.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))) _
        rw [hC1, hδ]; ring
      have mz : Measurable fun ω : ℕ → E × E => ENNReal.ofReal (dist (obs (run (Φ h σ d κ ν) s ω K)) z) :=
        ((measurable_obs.comp (measurable_from measurable_Φ s K)).dist measurable_const).ennreal_ofReal
      refine (lintegral_mono fun ω => pt _ (rad ω)).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ mz]
      refine (add_le_add_right (mul_le_mul_right ih' _) _).trans ?_
      rw [← ENNReal.ofReal_mul L.coe_nonneg, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 0 ≤ A * δ := by positivity
      calc C1 * δ + L * (A * δ) ≤ A * δ + (C1 * δ + L * (A * δ)) := by linarith
        _ = _ := by ring
  exact main J le_rfl

end RTS.IatNear
