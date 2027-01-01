import RTS.LargeData.AllTimes.ReferenceNearLangevinAllTimes
import RTS.LargeData.AllTimes.LongLangevinAverages
import RTS.Langevin.GeneralTargets.PartialRefreshLangevin
/-!
# The ray tracer follows the Langevin equation for a long time (paper: `thm:long-langevin`)

`lang_of` is part (i) of the theorem for numbers `k` with the inequality for one step. For `h ≤ hr` it combines the two comparisons with the
reference chain, `LngMain.long_of` for the ray tracer and `LngSde.sde_dst` for the Langevin equation. For `h > hr` the bound is at least one.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
universe u

namespace RTS.LngLang
open Sampler GelScore GelRef GelRay GelRun GelOde GelBm GelLang NearFlow LngDefs LngTwo LngClose LngMain LngSde
open GelMain (start start_meas)
open GelPrRay (rayP refP rayP_meas refP_meas)
open GelPrLang (nz2 nz_comb run_refP BM2)
open CostSequential (draws)
open GrowRuns (run)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {s : E → E} {U : E → ℝ} {m M γ h c₁ c₂ : ℝ} {k : LngDefs.Num}
local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- The constant of `lang_of`. -/
noncomputable def cW (k : LngDefs.Num) (m M γ : ℝ) : ℝ := 2 * cA k M + 4 * cE m M γ k.ε k.b + 1 / hr m M γ k.ε ^ 2

theorem cE_nonneg (T : CTar U s m M) (g0 : 0 < γ) (ok : k.Ok m M γ) : 0 ≤ cE m M γ k.ε k.b := by
  obtain ⟨b0, -, rt0, -, K0, -⟩ := nums T g0 ok.hb ok.ε0 ok.ε1
  have := lt_min b0 one_pos
  unfold cE; positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The triangle inequality for the truncated distance. -/
theorem min_tri (D0 : 0 < dd) (z : Phase E) (r y : E × E) : min 1 (gap z y) ≤ 2 * min 1 (gap z r) + 4 / dd * ‖y - r‖ ^ 2 := by
  have a := gap_tri D0 z r y
  have b : 0 ≤ 4 / dd * ‖y - r‖ ^ 2 := by positivity
  rcases le_total 1 (gap z r) with c | c
  · rw [min_eq_left c]; linarith [min_le_left 1 (gap z y)]
  · rw [min_eq_right c]; exact (min_le_right _ _).trans a

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W₁ W₂ : Ω → ℝ → E}

/-- **The ray tracer and the Langevin equation for a long time.** This is the statement for numbers `k` with the inequality for one step. -/
theorem lang_of (T : CTar U s m M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 < γ) (ok : k.Ok m M γ) (st : k.Step.{u} m M γ) (h0 : 0 < h) (h1 : h ≤ 1)
    (hc : 0 ≤ c₁) (hs : c₁ ^ 2 + c₂ ^ 2 = 1) (H : BM2 W₁ W₂ P) {κ : ℝ≥0∞} {μ : Measure (Phase E)} [SFinite μ]
    (hμ : μ ≤ κ • (law U).prod (unif E)) {y : Phase E × E → Ω → ℝ → E × E}
    (hy : ∀ q ω, Sol s γ √(2 * γ) (fun t => c₁ • W₁ ω t + c₂ • W₂ ω t) (fun t => (y q ω t).1) (fun t => (y q ω t).2) ∧ y q ω 0 = start q)
    {p : ℕ} (p1 : 1 ≤ p) (n : ℕ) :
    ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (min 1 (gap (run (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd))) q.1 (nz2 h (W₁ ω) (W₂ ω)) n)
        (y q ω (n * h)))) ∂P ∂μ.prod (stdGaussian E) ≤
      κ * ENNReal.ofReal (cW k m M γ * (1 / dd + h ^ 2) + 2 * cB k M p * (n * h) * (1 / dd + h ^ 2) ^ p) := by
  haveI := T.prob
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have M0 := T.M0
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have g := good ok T.m0 T.M0 g0
  have a0 := cA_nonneg g M0.le
  have bp := cB_nonneg g M0.le p
  have e0 := cE_nonneg T g0 ok
  obtain ⟨-, -, r0, -⟩ := consts T.m0 T.mM ok.ε0 ok.ε1
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 / dd + h ^ 2 := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  have hZ2 : h ^ 2 ≤ Z := by rw [hZ]; have : 0 ≤ 1 / dd := by positivity
                             linarith
  have hr0 : 0 ≤ 1 / hr m M γ k.ε ^ 2 := by positivity
  by_cases hh : h ≤ hr m M γ k.ε
  · obtain ⟨R, hR⟩ : ∃ R, R = rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd)) := ⟨_, rfl⟩
    have mR : Measurable fun q : Phase E × (E × E) => R q.1 q.2 := by rw [hR]; exact rayP_meas T.cont
    have a1 := long_of T hD g0 ok st h0 h1 hc hs hμ p1 n
    rw [← hR, ← hZ] at a1
    rw [← hR, ← hZ]
    obtain ⟨F, hF⟩ : ∃ F : Phase E × E → Ω → ℝ≥0∞, F = fun q ω =>
      ENNReal.ofReal (min 1 (gap (run R q.1 (nz2 h (W₁ ω) (W₂ ω)) n) (y q ω (n * h)))) := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G : Phase E × E → (ℕ → E × E) → ℝ≥0∞, G = fun q ω =>
      ENNReal.ofReal (min 1 (gap (run R q.1 ω n) (run (refP s γ h c₁ c₂) (start q) ω n))) := ⟨_, rfl⟩
    obtain ⟨K, hK⟩ : ∃ K : Phase E × E → Ω → ℝ≥0∞, K = fun q ω =>
      ENNReal.ofReal (‖y q ω (n * h) - run (ref s γ h) (start q) (nz h fun t => c₁ • W₁ ω t + c₂ • W₂ ω t) n‖ ^ 2) := ⟨_, rfl⟩
    have a2 : ∫⁻ q, ∫⁻ ω, K q ω ∂P ∂μ.prod (stdGaussian E) ≤ κ * ENNReal.ofReal (cE m M γ k.ε k.b * (h ^ 2 * dd)) := by
      rw [hK]; exact sde_dst T (by omega) g0 (H.comb hs) ok.hb ok.ε0 ok.ε1 ok.ref h0 hh start_meas (start_dens T.toTar (by omega) hμ) hy n
    have mG : Measurable fun p : (Phase E × E) × (ℕ → E × E) => G p.1 p.2 := by
      have a := (run_joint mR n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd :
        Measurable fun p : (Phase E × E) × (ℕ → E × E) => (p.1.1, p.2))
      have b := (run_joint (refP_meas (γ := γ) (h := h) (c₁ := c₁) (c₂ := c₂) T.toTar.fld) n).comp
        ((start_meas.comp measurable_fst).prodMk measurable_snd : Measurable fun p : (Phase E × E) × (ℕ → E × E) => (start p.1, p.2))
      have c := gap_meas.comp (a.prodMk b)
      rw [hG]; exact (measurable_const.min c).ennreal_ofReal
    have pt : ∀ q ω, F q ω ≤ ENNReal.ofReal 2 * G q (nz2 h (W₁ ω) (W₂ ω)) + ENNReal.ofReal (4 / dd) * K q ω := fun q ω => by
      rw [hF, hG, hK]
      simp only [run_refP, nz_comb]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (le_min zero_le_one (gap_nonneg _ _))) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (min_tri D0 _ _ _)
    have r := two_int (ρ := μ.prod (stdGaussian E)) (H.nz_law h0) mG ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top pt
    rw [hG] at r
    have f := r.trans (add_le_add (mul_le_mul_right a1 _) (mul_le_mul_right a2 _))
    rw [hF] at f
    refine f.trans ?_
    have X0 : 0 ≤ cA k M * Z + cB k M p * (n * h) * Z ^ p := by positivity
    rw [mul_left_comm, mul_left_comm (ENNReal.ofReal (4 / dd)), ← mul_add, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) κ
    have e : 4 / dd * (cE m M γ k.ε k.b * (h ^ 2 * dd)) = 4 * cE m M γ k.ε k.b * h ^ 2 := by field_simp
    rw [e, cW]
    have j1 := mul_le_mul_of_nonneg_left hZ2 (by positivity : 0 ≤ 4 * cE m M γ k.ε k.b)
    have j2 := mul_nonneg hr0 Z0
    linarith
  · rw [not_le] at hh
    rw [← hZ]
    have one : 1 ≤ cW k m M γ * Z + 2 * cB k M p * (n * h) * Z ^ p := by
      have a : 1 ≤ 1 / hr m M γ k.ε ^ 2 * h ^ 2 := by
        rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
        exact pow_le_pow_left₀ r0.le hh.le 2
      have b := mul_le_mul_of_nonneg_left hZ2 hr0
      have c : 0 ≤ 2 * cB k M p * (n * h) * Z ^ p := by positivity
      have d : 0 ≤ (2 * cA k M + 4 * cE m M γ k.ε k.b) * Z := by positivity
      rw [cW]; linarith
    have tot : (μ.prod (stdGaussian E)) Set.univ ≤ κ := by
      rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := stdGaussian E), mul_one]
      have := hμ Set.univ
      rwa [Measure.smul_apply, measure_univ (μ := (law U).prod (unif E)), smul_eq_mul, mul_one] at this
    calc _ ≤ ∫⁻ _, ∫⁻ _, 1 ∂P ∂μ.prod (stdGaussian E) := lintegral_mono fun q => lintegral_mono fun ω => by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ = (μ.prod (stdGaussian E)) Set.univ := by simp
      _ ≤ κ * 1 := by rw [mul_one]; exact tot
      _ ≤ _ := by
          refine mul_le_mul_right ?_ κ
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal one

end RTS.LngLang
