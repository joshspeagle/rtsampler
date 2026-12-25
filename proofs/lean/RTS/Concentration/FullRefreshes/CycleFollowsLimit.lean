import RTS.Concentration.FullRefreshes.CycleOneCoordinate

/-!
# A coordinate follows the limit chain in mean square along a trajectory (paper: `ass:F`, `thm:limit`(i))

`compare`: during the first `j` steps after a refresh the coordinate `(√D x·e, √D u·e)` and the linear chain with the same start
and the same noise differ in mean square by at most `δ` times one plus the second moment of the start, for `D ≥ D₀(j, δ)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.CoordRefreshStep

open Sampler NoisyStep StepMoments StepDrift CoordNoise CoordPath CoordDrift CoordConcentration LimitLinear CoordStable CoordStep
  CoordMoment CoordChain

section general
variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {Φ : S × Ω → S} {N : Measure Ω} {μ : Measure S}
    [IsProbabilityMeasure N]
  [IsProbabilityMeasure μ]

theorem run_int₂ (hΦ : Measurable Φ) {f : S × Ω → ℝ≥0∞} (hf : Measurable f) (m : ℕ) :
    ∫⁻ p, f (run Φ p.1 p.2 m, p.2 m) ∂μ.prod (seqL N) = ∫⁻ q, f q ∂((law Φ N)^[m] μ).prod N := by
  have m1 : Measurable fun p : S × (ℕ → Ω) => (run Φ p.1 p.2 m, p.2 m) :=
    (measurable_run hΦ m).prodMk ((measurable_pi_apply m).comp measurable_snd)
  rw [← run_law hΦ m, lintegral_map hf m1]

theorem run_int (hΦ : Measurable Φ) {f : S → ℝ≥0∞} (hf : Measurable f) (m : ℕ) :
    ∫⁻ p, f (run Φ p.1 p.2 m) ∂μ.prod (seqL N) = ∫⁻ s, f s ∂(law Φ N)^[m] μ := by
  have := prob_iter (N := N) (μ := μ) hΦ m
  rw [run_int₂ hΦ (f := fun q => f q.1) (hf.comp measurable_fst) m]
  exact int_fstS _ N hf

theorem noise_int {f : Ω → ℝ≥0∞} (hf : Measurable f) (m : ℕ) : ∫⁻ p, f (p.2 m) ∂μ.prod (seqL N) = ∫⁻ ω, f ω ∂N := by
  have e1 : (seqL N).map (fun ω : ℕ → Ω => ω m) = N := Measure.infinitePi_map_eval (fun _ : ℕ => N) m
  have e2 : (μ.prod (seqL N)).map Prod.snd = seqL N := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  rw [← lintegral_map (f := fun ω : ℕ → Ω => f (ω m)) (hf.comp (measurable_pi_apply m)) measurable_snd, e2,
    ← lintegral_map (f := f) hf (measurable_pi_apply m), e1]

end general

theorem sq_add_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]

section one
variable {h σ R c : ℝ}

/-- One step for every law of the state with the required moments. -/
theorem er_step (h0 : 0 < h) (hσ : 0 < σ) (hR : 0 < R) (c : ℝ) {B C₆ : ℝ} (B0 : 0 ≤ B) (C60 : 0 ≤ C₆) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (d κ : ℝ) (K : E →L[ℝ] E), Par E h σ 0 d κ 0 → Nrm K c → D₀ ≤ d → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ →
        ∫⁻ s, ENNReal.ofReal ((1 + ‖s.1‖) ^ 4) ∂μ ≤ ENNReal.ofReal B →
        ∫⁻ s, ENNReal.ofReal (dist (obs s) (R, 0) ^ 6) ∂μ ≤ ENNReal.ofReal (C₆ * (1 / d) ^ 6) → ∀ e : E, ‖e‖ = 1 →
          ∫⁻ q, ENNReal.ofReal (er h σ 0 R d κ 0 K e q ^ 2) ∂μ.prod (NL E) ≤
            ENNReal.ofReal ε * ∫⁻ s, ENNReal.ofReal (‖co d e s‖ ^ 2) ∂μ + ENNReal.ofReal ε := by
  obtain ⟨η, η0, H⟩ := err_L2 h0 hσ (le_refl (0 : ℝ)) hR c B0 hε
  obtain ⟨D₀, H⟩ := H (C₆ * (2 / η) ^ 6) (by positivity)
  refine ⟨D₀, ?_⟩
  intro E _ _ _ _ _ d κ K P hK hd μ _ hB hC e he
  refine H E d κ 0 K P hK hd (by simp [η0.le]) μ inferInstance hB ?_ e he
  refine prob_of_excess (f := fun s => dist (obs s) (R, 0)) (ε := 0) (measurable_obs.dist measurable_const) C60
    (by linarith [P.d4]) η0
    (by rw [mul_zero]; positivity) 6 ?_
  simpa only [mul_zero, sub_zero, max_eq_left (dist_nonneg (α := ℝ × ℝ))] using hC

end one

section traj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Moments of the radius and concentration of the scalars at the steps `j ≤ J` of a trajectory that starts from the law `ρ`. -/
structure Near (h σ R B C₆ d κ : ℝ) (K : E →L[ℝ] E) (J : ℕ) (ρ : Measure (E × Dir E)) : Prop where
  mom : ∀ j ≤ J, ∫⁻ s, ENNReal.ofReal ((1 + ‖s.1‖) ^ 4) ∂((law (stepK h σ d κ 0 K) (NL E))^[j] ρ) ≤ ENNReal.ofReal B
  dev : ∀ j ≤ J, ∫⁻ s, ENNReal.ofReal (dist (obs s) (R, 0) ^ 6) ∂((law (stepK h σ d κ 0 K) (NL E))^[j] ρ) ≤
    ENNReal.ofReal (C₆ * (1 / d) ^ 6)

theorem Near.le {h σ R B C₆ d κ : ℝ} {K : E →L[ℝ] E} {J J' : ℕ} {ρ : Measure (E × Dir E)} (H : Near h σ R B C₆ d κ K J ρ)
    (hJ : J' ≤ J) :
    Near h σ R B C₆ d κ K J' ρ := ⟨fun j hj => H.mom j (hj.trans hJ), fun j hj => H.dev j (hj.trans hJ)⟩

/-- The linear chain with the noise of the trajectory, from the start `z₀`. -/
noncomputable def lc (h σ R : ℝ) (K : E →L[ℝ] E) (e : E) (z₀ : E × Dir E → Fin 2 → ℝ) (p : (E × Dir E) × (ℕ → E × E)) (j : ℕ) :
    Fin 2 → ℝ := run (nx h σ 0 R 1) (z₀ p.1) (fun n => inp K e (p.2 n)) j

variable {h σ R d κ : ℝ} {K : E →L[ℝ] E} {e : E} {z₀ : E × Dir E → Fin 2 → ℝ}

theorem lc_succ (p : (E × Dir E) × (ℕ → E × E)) (j : ℕ) :
    lc h σ R K e z₀ p (j + 1) = M h σ 0 R *ᵥ lc h σ R K e z₀ p j + N h σ 0 R 1 *ᵥ inp K e (p.2 j) := next_eq _ _ _ _ _ _ _

theorem measurable_lc (hz : Measurable z₀) (j : ℕ) : Measurable fun p => lc h σ R K e z₀ p j := by
  have m : Measurable fun p : (E × Dir E) × (ℕ → E × E) => (z₀ p.1, fun n => inp K e (p.2 n)) :=
    (hz.comp measurable_fst).prodMk (measurable_pi_iff.mpr fun n => measurable_inp.comp
      ((measurable_pi_apply n).comp measurable_snd))
  exact (measurable_run (Φ := nx h σ 0 R 1) measurable_nx j).comp m

/-- The squared error of one more step. -/
theorem err_succ (p : (E × Dir E) × (ℕ → E × E)) (j : ℕ) :
    ‖co d e (run (stepK h σ d κ 0 K) p.1 p.2 (j + 1)) - lc h σ R K e (co d e) p (j + 1)‖ ^ 2 ≤
      2 * er h σ 0 R d κ 0 K e (run (stepK h σ d κ 0 K) p.1 p.2 j, p.2 j) ^ 2 + 2 * CoordStable.rate (M h σ 0 R) 1 ^ 2 *
        ‖co d e (run (stepK h σ d κ 0 K) p.1 p.2 j) - lc h σ R K e (co d e) p j‖ ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = run (stepK h σ d κ 0 K) p.1 p.2 j := ⟨_, rfl⟩
  have e1 : run (stepK h σ d κ 0 K) p.1 p.2 (j + 1) = stepK h σ d κ 0 K (s, p.2 j) := by rw [hs]; rfl
  rw [e1, lc_succ, ← hs]
  have e2 : co d e (stepK h σ d κ 0 K (s, p.2 j)) - (M h σ 0 R *ᵥ lc h σ R K e (co d e) p j + N h σ 0 R 1 *ᵥ inp K e (p.2 j)) =
      (co d e (stepK h σ d κ 0 K (s, p.2 j)) - lin h σ (c0 h σ 0 R) (co d e s) (inp K e (p.2 j))) +
        M h σ 0 R *ᵥ (co d e s - lc h σ R K e (co d e) p j) := by
    rw [lin_eq, Matrix.mulVec_sub]; abel
  rw [e2]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add_right (mulVec_le' _ _) _)) 2).trans ?_
  refine (sq_add_le _ _).trans (le_of_eq ?_)
  rw [er, mul_pow]; ring

theorem lc_sq_succ (p : (E × Dir E) × (ℕ → E × E)) (j : ℕ) : ‖lc h σ R K e z₀ p (j + 1)‖ ^ 2 ≤
    2 * CoordStable.rate (M h σ 0 R) 1 ^ 2 * ‖lc h σ R K e z₀ p j‖ ^ 2 +
      2 * CoordStable.rate (N h σ 0 R 1) 1 ^ 2 * (1 + ‖inp K e (p.2 j)‖ ^ 4) := by
  rw [lc_succ]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add (mulVec_le' _ _) (mulVec_le' _ _))) 2).trans ?_
  refine (sq_add_le _ _).trans ?_
  have a : ‖inp K e (p.2 j)‖ ^ 2 ≤ 1 + ‖inp K e (p.2 j)‖ ^ 4 := by
    nlinarith [sq_nonneg (‖inp K e (p.2 j)‖ ^ 2 - 1), sq_nonneg ‖inp K e (p.2 j)‖]
  have b := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 2 * CoordStable.rate (N h σ 0 R 1) 1 ^ 2)
  rw [mul_pow, mul_pow]; linarith

end traj

/-- Second moments of the linear chain. -/
theorem lc_moment (h σ R c : ℝ) (j : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K : E →L[ℝ] E), Nrm K c → ∀ (ρ : Measure (E × Dir E)) [IsProbabilityMeasure ρ] (e : E),
      ‖e‖ = 1 →
      ∀ z₀ : E × Dir E → Fin 2 → ℝ, Measurable z₀ →
        ∫⁻ p, ENNReal.ofReal (‖lc h σ R K e z₀ p j‖ ^ 2) ∂ρ.prod (seqL (NL E)) ≤
          ENNReal.ofReal C * (1 + ∫⁻ s, ENNReal.ofReal (‖z₀ s‖ ^ 2) ∂ρ) := by
  obtain ⟨C3, hC3⟩ : ∃ C3, C3 = 24 * (2 * exp (4 * c) + 2 * exp (4 * 1)) := ⟨_, rfl⟩
  have C30 : 0 ≤ C3 := by rw [hC3]; positivity
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * CoordStable.rate (M h σ 0 R) 1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * CoordStable.rate (N h σ 0 R 1) 1 ^ 2 := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have t0 : 0 ≤ t := by rw [ht]; positivity
  induction j with
  | zero =>
    refine ⟨1, zero_le_one, ?_⟩
    intro E _ _ _ _ _ K hK ρ _ e he z₀ hz
    have e1 : ∀ p : (E × Dir E) × (ℕ → E × E), lc h σ R K e z₀ p 0 = z₀ p.1 := fun p => rfl
    simp only [e1]
    rw [ENNReal.ofReal_one, one_mul, int_fstS ρ (seqL (NL E)) (f := fun s => ENNReal.ofReal (‖z₀ s‖ ^ 2)) (by fun_prop)]
    exact le_add_self
  | succ j ih =>
    obtain ⟨C, C0, H⟩ := ih
    refine ⟨r * C + t * (1 + C3), by positivity, ?_⟩
    intro E _ _ _ _ _ K hK ρ _ e he z₀ hz
    obtain ⟨J, hJ⟩ : ∃ J, J = ∫⁻ s, ENNReal.ofReal (‖z₀ s‖ ^ 2) ∂ρ := ⟨_, rfl⟩
    have b := H E K hK ρ e he z₀ hz
    rw [← hJ] at b ⊢
    have pt : ∀ p : (E × Dir E) × (ℕ → E × E), ENNReal.ofReal (‖lc h σ R K e z₀ p (j + 1)‖ ^ 2) ≤
        ENNReal.ofReal r * ENNReal.ofReal (‖lc h σ R K e z₀ p j‖ ^ 2) +
          ENNReal.ofReal t * (1 + ENNReal.ofReal (‖inp K e (p.2 j)‖ ^ 4)) := fun p => by
      have k := lc_sq_succ (h := h) (σ := σ) (R := R) (K := K) (e := e) (z₀ := z₀) p j
      rw [← hr, ← ht] at k
      refine (ENNReal.ofReal_le_ofReal k).trans_eq ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul r0, ENNReal.ofReal_mul t0,
        ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
    refine (lintegral_mono pt).trans ?_
    have m1 : Measurable fun p : (E × Dir E) × (ℕ → E × E) => ENNReal.ofReal r * ENNReal.ofReal (‖lc h σ R K e z₀ p j‖ ^ 2) :=
      (((measurable_lc hz j).norm.pow_const 2).ennreal_ofReal).const_mul _
    have mw : Measurable fun ω : E × E => ENNReal.ofReal (‖inp K e ω‖ ^ 4) := (measurable_inp.norm.pow_const 4).ennreal_ofReal
    rw [lintegral_add_left m1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, noise_int mw j]
    have i2 : ∫⁻ ω, ENNReal.ofReal (‖inp K e ω‖ ^ 4) ∂NL E ≤ ENNReal.ofReal C3 := by rw [hC3]; exact inp_moment hK he
    have o : (1 : ℝ≥0∞) ≤ 1 + J := le_self_add
    calc _ ≤ ENNReal.ofReal r * (ENNReal.ofReal C * (1 + J)) + ENNReal.ofReal t * (1 + ENNReal.ofReal C3) * (1 + J) := by
          refine add_le_add (mul_le_mul_right b _) ((mul_le_mul_right (add_le_add_right i2 _) _).trans ?_)
          exact le_mul_of_one_le_right' o
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul r0, ENNReal.ofReal_mul t0,
            ENNReal.ofReal_add zero_le_one C30, ENNReal.ofReal_one]
          ring

/-- **The coordinate follows the linear chain** in mean square for `j` steps after a refresh. -/
theorem compare {h σ R : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (hR : 0 < R) (c : ℝ) {B C₆ : ℝ} (B0 : 0 ≤ B) (C60 : 0 ≤ C₆) (j : ℕ) :
    ∀ δ : ℝ, 0 < δ → ∃ D₀, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (d κ : ℝ) (K : E →L[ℝ] E), Par E h σ 0 d κ 0 → Nrm K c → D₀ ≤ d →
      ∀ (ρ : Measure (E × Dir E)) [IsProbabilityMeasure ρ], Near h σ R B C₆ d κ K j ρ → ∀ e : E, ‖e‖ = 1 →
        ∫⁻ p, ENNReal.ofReal (‖co d e (run (stepK h σ d κ 0 K) p.1 p.2 j) - lc h σ R K e (co d e) p j‖ ^ 2) ∂ρ.prod
          (seqL (NL E)) ≤
          ENNReal.ofReal δ * (1 + ∫⁻ s, ENNReal.ofReal (‖co d e s‖ ^ 2) ∂ρ) := by
  induction j with
  | zero =>
    intro δ hδ
    refine ⟨0, ?_⟩
    intro E _ _ _ _ _ d κ K P hK hd ρ _ hN e he
    have e1 : ∀ p : (E × Dir E) × (ℕ → E × E), co d e (run (stepK h σ d κ 0 K) p.1 p.2 0) - lc h σ R K e (co d e) p 0 = 0 :=
      fun p => sub_self _
    simp only [e1]
    simp
  | succ j ih =>
    intro δ hδ
    obtain ⟨r, hr⟩ : ∃ r, r = CoordStable.rate (M h σ 0 R) 1 ^ 2 := ⟨_, rfl⟩
    have r0 : 0 ≤ r := by rw [hr]; positivity
    obtain ⟨Cz, Cz0, HZ⟩ := lc_moment h σ R c j
    obtain ⟨ε, hε⟩ : ∃ ε, ε = δ / (4 * (3 + 2 * Cz)) := ⟨_, rfl⟩
    have ε0 : 0 < ε := by rw [hε]; positivity
    obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = min 1 (δ / (4 * (r + 1))) := ⟨_, rfl⟩
    have δ0 : 0 < δ' := by rw [hδ']; exact lt_min one_pos (by positivity)
    have δ1 : δ' ≤ 1 := by rw [hδ']; exact min_le_left _ _
    have δ2 : 4 * (r + 1) * δ' ≤ δ := by
      have : δ' ≤ δ / (4 * (r + 1)) := by rw [hδ']; exact min_le_right _ _
      rwa [le_div_iff₀' (by positivity)] at this
    obtain ⟨D1, H1⟩ := ih δ' δ0
    obtain ⟨D2, H2⟩ := er_step h0 hσ hR c B0 C60 ε0
    refine ⟨max D1 D2, ?_⟩
    intro E _ _ _ _ _ d κ K P hK hd ρ _ hN e he
    obtain ⟨J, hJ⟩ : ∃ J, J = ∫⁻ s, ENNReal.ofReal (‖co d e s‖ ^ 2) ∂ρ := ⟨_, rfl⟩
    have a1 := H1 E d κ K P hK ((le_max_left _ _).trans hd) ρ (hN.le (Nat.le_succ j)) e he
    have z1 := HZ E K hK ρ e he (co d e) measurable_co
    rw [← hJ] at a1 z1 ⊢
    have mΦ : Measurable (stepK h σ d κ 0 K) := measurable_stepK
    have mc : Measurable fun s : E × Dir E => ENNReal.ofReal (‖co d e s‖ ^ 2) := (measurable_co.norm.pow_const 2).ennreal_ofReal
    have mD : Measurable fun p : (E × Dir E) × (ℕ → E × E) =>
        ENNReal.ofReal (‖co d e (run (stepK h σ d κ 0 K) p.1 p.2 j) - lc h σ R K e (co d e) p j‖ ^ 2) :=
      (((measurable_co.comp (measurable_run mΦ j)).sub (measurable_lc measurable_co j)).norm.pow_const 2).ennreal_ofReal
    have me : Measurable fun q : (E × Dir E) × (E × E) => ENNReal.ofReal (er h σ 0 R d κ 0 K e q ^ 2) :=
      (measurable_er.pow_const 2).ennreal_ofReal
    have := prob_iter (N := NL E) (μ := ρ) mΦ j
    have b1 := H2 E d κ K P hK ((le_max_right _ _).trans hd) ((law (stepK h σ d κ 0 K) (NL E))^[j] ρ) inferInstance
      (hN.mom j (Nat.le_succ j)) (hN.dev j (Nat.le_succ j)) e he
    -- second moment at time `j`
    have s1 : ∫⁻ s, ENNReal.ofReal (‖co d e s‖ ^ 2) ∂((law (stepK h σ d κ 0 K) (NL E))^[j] ρ) ≤ ENNReal.ofReal (2 + 2 * Cz) *
      (1 + J) := by
      rw [← run_int mΦ mc j]
      have pt : ∀ p : (E × Dir E) × (ℕ → E × E), ENNReal.ofReal (‖co d e (run (stepK h σ d κ 0 K) p.1 p.2 j)‖ ^ 2) ≤
          ENNReal.ofReal 2 * ENNReal.ofReal (‖co d e (run (stepK h σ d κ 0 K) p.1 p.2 j) - lc h σ R K e (co d e) p j‖ ^ 2) +
            ENNReal.ofReal 2 * ENNReal.ofReal (‖lc h σ R K e (co d e) p j‖ ^ 2) := fun p => by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_add_le _ _))
        have := norm_add_le (co d e (run (stepK h σ d κ 0 K) p.1 p.2 j) - lc h σ R K e (co d e) p j) (lc h σ R K e (co d e) p j)
        rwa [sub_add_cancel] at this
      refine (lintegral_mono pt).trans ?_
      rw [lintegral_add_left (mD.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (add_le_add (mul_le_mul_right a1 _) (mul_le_mul_right z1 _)).trans ?_
      rw [← mul_assoc, ← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
    have pt : ∀ p : (E × Dir E) × (ℕ → E × E),
        ENNReal.ofReal (‖co d e (run (stepK h σ d κ 0 K) p.1 p.2 (j + 1)) - lc h σ R K e (co d e) p (j + 1)‖ ^ 2) ≤
          ENNReal.ofReal 2 * ENNReal.ofReal (er h σ 0 R d κ 0 K e (run (stepK h σ d κ 0 K) p.1 p.2 j, p.2 j) ^ 2) +
            ENNReal.ofReal (2 * r) * ENNReal.ofReal (‖co d e (run (stepK h σ d κ 0 K) p.1 p.2 j) - lc h σ R K e
              (co d e) p j‖ ^ 2) :=
      fun p => by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity), hr]
        exact ENNReal.ofReal_le_ofReal (err_succ p j)
    refine (lintegral_mono pt).trans ?_
    rw [lintegral_add_right _ (mD.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      run_int₂ mΦ me j]
    have o : (1 : ℝ≥0∞) ≤ 1 + J := le_self_add
    have b2 : ∫⁻ q, ENNReal.ofReal (er h σ 0 R d κ 0 K e q ^ 2) ∂((law (stepK h σ d κ 0 K) (NL E))^[j] ρ).prod (NL E) ≤
        ENNReal.ofReal (ε * (3 + 2 * Cz)) * (1 + J) := by
      refine b1.trans ((add_le_add (mul_le_mul_right s1 _) (le_mul_of_one_le_right' o)).trans_eq ?_)
      rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul ε0.le, ← ENNReal.ofReal_add (by positivity) ε0.le]
      congr 2; ring
    refine (add_le_add (mul_le_mul_right b2 _) (mul_le_mul_right a1 _)).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have x1 : ε * (3 + 2 * Cz) = δ / 4 := by rw [hε]; field_simp
    rw [x1]; nlinarith

end RTS.CoordRefreshStep
