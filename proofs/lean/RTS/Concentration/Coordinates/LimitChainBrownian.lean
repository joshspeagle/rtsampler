import RTS.Concentration.Coordinates.LimitChainPathwise
import RTS.Basics.LinearChains.BrownianMotionExists
import RTS.Concentration.Coordinates.LimitChainToLangevin

/-!
# The Langevin equation as a limit of the linear chain (paper: `ass:F`)

* `Good`: a Brownian motion whose path is continuous and starts at zero for every `ω`, with `exists_good`.
* `sol`: the solution of the Langevin equation, with `sol_solves` (for every `ω`) and `measurable_sol`.
* `inc_law`: scaled increments are independent standard normal variables.
* `chain_tends`: the linear chain driven by these increments converges to the solution, for every `ω`.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace RTS.CoordBrownian

open Langevin CoordPath CoordMoment LimitLinear CoordStable CoordRefreshTraj WienerIntegral

/-- A Brownian motion with measurable coordinates whose paths are continuous and start at zero. -/
structure Good {Ω : Type*} [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  law : IsBrownianReal B P
  meas : ∀ t, Measurable (B t)
  cont : ∀ ω, Continuous (B · ω)
  zero : ∀ ω, B 0 ω = 0

theorem exists_good : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P ∧
    Good B P := by
  obtain ⟨Ω, _, P, B, hP, hB, cB, mB⟩ := BrownianExists.exists_brownian_continuous
  refine ⟨Ω, _, P, fun t ω => B t ω - B 0 ω, hP, ⟨⟨hB.toIsPreBrownianReal.congr fun t => ?_, .of_forall fun ω => ?_⟩, fun t =>
    ?_,
    fun ω => ?_, fun ω => sub_self _⟩⟩
  · filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h
    rw [h, sub_zero]
  · exact (cB ω).sub continuous_const
  · exact (mB t).sub (mB 0)
  · exact (cB ω).sub continuous_const

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

theorem Good.path_cont (hB : Good B P) (ω : Ω) : Continuous (path B ω) := (hB.cont ω).comp continuous_real_toNNReal

theorem Good.path_zero (hB : Good B P) (ω : Ω) : path B ω 0 = 0 := by simp [path, hB.zero]

/-! ### The solution -/

/-- The solution from `z` along the path number `ω`, `E(t) z` plus the integral against the path. -/
noncomputable def sol (γ c : ℝ) (B : ℝ≥0 → Ω → ℝ) (z : Fin 2 → ℝ) (ω : Ω) (t : ℝ) : Fin 2 → ℝ := fun i =>
  (flow γ (max t 0) *ᵥ z) i + noise γ c B (max t 0) i ω

/-- **`sol` solves the Langevin equation** along every path. -/
theorem sol_solves (γ c : ℝ) (hB : Good B P) (z : Fin 2 → ℝ) (ω : Ω) :
    Solves γ c (path B ω) (fun t => sol γ c B z ω t 0) (fun t => sol γ c B z ω t 1) ∧ sol γ c B z ω 0 = z := by
  obtain ⟨x, v, hY, x0, v0⟩ := exists_solution γ c (hB.path_cont ω) (hB.path_zero ω) (z 0) (z 1)
  have e : ∀ t i, sol γ c B z ω t i = ![x (max t 0), v (max t 0)] i := fun t i => by
    rw [represent γ hY (hB.path_cont ω) (hB.path_zero ω) (le_max_right t 0) i, x0, v0, sol, noise, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  have ex : (fun t => sol γ c B z ω t 0) = fun t => x (max t 0) := funext fun t => e t 0
  have ev : (fun t => sol γ c B z ω t 1) = fun t => v (max t 0) := funext fun t => e t 1
  have cm : Continuous fun t : ℝ => max t 0 := continuous_id.max continuous_const
  rw [ex, ev]
  refine ⟨⟨hY.cx.comp cm, hY.cv.comp cm, fun t ht => ?_, fun t ht => ?_⟩, ?_⟩
  · rw [max_eq_left ht, max_self, hY.hx t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht] at hs
    rw [max_eq_left hs.1]
  · rw [max_eq_left ht, max_self, hY.hv t ht]
    congr 2
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht] at hs
    rw [max_eq_left hs.1]
  · funext i
    rw [e, max_self, x0, v0]
    fin_cases i <;> rfl

theorem sol_isSolution (γ c : ℝ) (hB : Good B P) : IsSolution γ c B P (sol γ c B) := .of_forall fun ω z => sol_solves γ c hB z ω

/-- The solution depends linearly on its start. -/
theorem sol_sub (γ c : ℝ) (z z' : Fin 2 → ℝ) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    sol γ c B z ω t - sol γ c B z' ω t = flow γ t *ᵥ (z - z') := by
  funext i
  rw [Pi.sub_apply, Matrix.mulVec_sub, Pi.sub_apply, sol, sol, max_eq_left ht]; ring

/-! ### Increments as inputs of the chain -/

/-- The increment number `n` of the path over a step `h`, divided by `√h`. -/
noncomputable def inc (h : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (n : ℕ) : ℝ := (path B ω (((n + 1 : ℕ) : ℝ) * h) - path B ω (n * h)) / √h

theorem measurable_inc (hB : Good B P) (h : ℝ) : Measurable (inc h B) :=
  measurable_pi_iff.mpr fun n => ((hB.meas _).sub (hB.meas _)).div_const _

/-- **Scaled increments are independent standard normal variables.** -/
theorem inc_law [IsProbabilityMeasure P] (hB : Good B P) {h : ℝ} (hh : 0 < h) : P.map (inc h B) = seqL (gaussianReal 0 1) := by
  have mo : Monotone fun n : ℕ => ((n : ℝ) * h).toNNReal := fun a b hab =>
    Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hh.le)
  have ind := hB.law.toIsPreBrownianReal.hasIndepIncrements.nat mo
  have ind2 := ind.comp (fun _ x => x / √h) fun _ => by fun_prop
  have e : (fun (i : ℕ) => (fun x : ℝ => x / √h) ∘ fun ω => B (((i + 1 : ℕ) : ℝ) * h).toNNReal ω - B ((i : ℝ) * h).toNNReal ω) =
      fun i ω => inc h B ω i := rfl
  rw [e] at ind2
  have m1 : ∀ i, Measurable fun ω => inc h B ω i := fun i => (measurable_pi_apply i).comp (measurable_inc hB h)
  have k := (iIndepFun_iff_map_fun_eq_infinitePi_map m1).mp ind2
  have e2 : (fun ω i => inc h B ω i) = inc h B := rfl
  rw [e2] at k
  rw [k, seqL]
  congr 1
  funext i
  have l := (hB.law.toIsPreBrownianReal.hasLaw_sub (((i + 1 : ℕ) : ℝ) * h).toNNReal ((i : ℝ) * h).toNNReal).map_eq
  have d : nnDist (((i + 1 : ℕ) : ℝ) * h).toNNReal.val ((i : ℝ) * h).toNNReal.val = h.toNNReal := by
    refine NNReal.eq ?_
    change |((((i + 1 : ℕ) : ℝ) * h).toNNReal : ℝ) - (((i : ℝ) * h).toNNReal : ℝ)| = (h.toNNReal : ℝ)
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal h hh.le]
    push_cast
    rw [show ((i : ℝ) + 1) * h - i * h = h by ring, abs_of_pos hh]
  rw [d] at l
  have e3 : (fun ω => inc h B ω i) = (fun x => (√h)⁻¹ * x) ∘ (B (((i + 1 : ℕ) : ℝ) * h).toNNReal - B
    ((i : ℝ) * h).toNNReal) := by
    funext ω
    change _ / √h = (√h)⁻¹ * (B _ ω - B _ ω)
    rw [div_eq_inv_mul]; rfl
  rw [e3, ← Measure.map_map (by fun_prop) ((hB.meas _).sub (hB.meas _)), l, gaussianReal_map_const_mul, mul_zero]
  congr 1
  refine NNReal.eq ?_
  change ((√h)⁻¹) ^ 2 * (h.toNNReal : ℝ) = 1
  rw [Real.coe_toNNReal h hh.le, inv_pow, Real.sq_sqrt hh.le, inv_mul_cancel₀ hh.ne']

/-! ### Convergence of the chain -/

section limit

variable {γn : ℝ} {h σ R : ℕ → ℝ}

/-- **The chain converges to the solution** at every time, for every start and every path. -/
theorem chain_tends (hB : Good B P) (H : LimitLinear.Regime γn 0 h σ (fun _ => 0) R) (s : ℝ) (z : Fin 2 → ℝ) (ω : Ω) {t : ℝ}
    (ht : 0 ≤ t) : Tendsto (fun j => run (n0 (h j) (σ j) (R j) s) z (inc (h j) B ω) ⌊t / h j⌋₊) atTop
      (𝓝 (sol γn (√(2 * γn) * s) B z ω t)) := by
  obtain ⟨hY, z0⟩ := sol_solves γn (√(2 * γn) * s) hB z ω
  have ml := matrix_limit H
  rw [add_zero] at ml
  obtain ⟨-, l2, -, -⟩ := limits H
  have e1 : (![sol γn (√(2 * γn) * s) B z ω t 0, sol γn (√(2 * γn) * s) B z ω t 1] : Fin 2 → ℝ) = sol γn
    (√(2 * γn) * s) B z ω t := by
    funext i; fin_cases i <;> rfl
  rw [← e1]
  refine CoordPathwise.pathwise (hB.path_cont ω) (hB.path_zero ω) hY H.h_pos H.h_lim ml
    (g := fun j => (bv (h j) (σ j) (R j) / h j * √(2 * γn) * s) • ![h j / 2, 1]) ?_
    (z := fun j n => run (n0 (h j) (σ j) (R j) s) z (inc (h j) B ω) n) ?_ (fun j n => ?_) ht
      (LinChainFdd.floor_time H.h_pos H.h_lim ht)
  · have a : Tendsto (fun j => bv (h j) (σ j) (R j) / h j * √(2 * γn) * s) atTop (𝓝 (√(2 * γn) * s)) := by
      have := (l2.mul_const √(2 * γn)).mul_const s
      rwa [one_mul] at this
    have b : Tendsto (fun j => (![h j / 2, 1] : Fin 2 → ℝ)) atTop (𝓝 ![0, 1]) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      fin_cases i
      · simpa using H.h_lim.div_const 2
      · exact tendsto_const_nhds
    have := a.smul b
    have e : (√(2 * γn) * s) • (![0, 1] : Fin 2 → ℝ) = ![0, √(2 * γn) * s] := by funext i; fin_cases i <;> simp
    rwa [e] at this
  · refine tendsto_const_nhds.congr fun j => ?_
    funext i
    have := congrFun z0 i
    fin_cases i
    · exact this
    · exact this
  · have hj := H.h_pos j
    change n0 (h j) (σ j) (R j) s (run (n0 (h j) (σ j) (R j) s) z (inc (h j) B ω) n, inc (h j) B ω n) = _
    rw [n0_eq]
    congr 1
    have sq : σ j = √(2 * γn) / √(h j) := by
      rw [← Real.sqrt_div (by rw [← H.noise j]; positivity), ← H.noise j, mul_div_assoc, div_self hj.ne', mul_one,
        Real.sqrt_sq (H.s_pos j).le]
    have hs : √(h j) * √(h j) = h j := Real.mul_self_sqrt hj.le
    have hs0 : √(h j) ≠ 0 := (Real.sqrt_pos.mpr hj).ne'
    obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = path B ω (((n + 1 : ℕ) : ℝ) * h j) - path B ω (n * h j) := ⟨_, rfl⟩
    rw [inc, ← hΔ]
    have key : bv (h j) (σ j) (R j) * σ j * (s * (Δ / √(h j))) = Δ * (bv (h j) (σ j) (R j) / h j * √(2 * γn) * s) := by
      obtain ⟨β, hβ⟩ : ∃ β, β = bv (h j) (σ j) (R j) := ⟨_, rfl⟩
      obtain ⟨r, hr⟩ : ∃ r, r = √(h j) := ⟨_, rfl⟩
      rw [← hr] at sq hs hs0
      rw [← hβ, ← hr, sq, ← hs]
      field_simp
    funext i
    fin_cases i
    · simp only [N, rf_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [Fin.zero_eta, Fin.isValue, Matrix.of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
        mul_zero, add_zero,
        Pi.smul_apply, smul_eq_mul, mul_one]
      linear_combination h j / 2 * key
    · simp only [N, rf_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [Fin.mk_one, Fin.isValue, Matrix.of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one, mul_zero,
        add_zero,
        Pi.smul_apply, smul_eq_mul, mul_one, one_mul]
      linear_combination key

/-- The solution is measurable in the start, the path and the time together. -/
theorem measurable_sol (hB : Good B P) (hγ : 0 < γn) (c : ℝ) :
    Measurable fun p : (Fin 2 → ℝ) × (Ω × ℝ) => sol γn c B p.1 p.2.1 p.2.2 := by
  obtain ⟨h0, h00, H⟩ := LangevinLimit.exists_regime hγ le_rfl
  have hl : Tendsto (fun j : ℕ => h0 / ((j : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul h0
    rw [mul_zero] at this
    exact this.congr fun j => by rw [mul_one_div]
  obtain ⟨σ, T, R, G, -⟩ := H (fun j => h0 / ((j : ℝ) + 1)) (fun j => by positivity)
    (fun j => div_le_self h00.le (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])) hl
  have G' : LimitLinear.Regime γn 0 (fun j => h0 / (j + 1)) σ (fun _ => 0) R :=
    ⟨G.h_pos, G.h_lim, G.s_pos, G.noise, fun _ => le_rfl, RefreshFactor.Near.tendsto G.h_pos G.h_lim fun j => .of_eq (by norm_num), G.R_pos, G.R_lim⟩
  have g0 : 0 < √(2 * γn) := Real.sqrt_pos.mpr (by positivity)
  have ec : √(2 * γn) * (c / √(2 * γn)) = c := mul_div_cancel₀ _ g0.ne'
  refine measurable_of_tendsto_metrizable (f := fun (j : ℕ) (p : (Fin 2 → ℝ) × (Ω × ℝ)) =>
    run (n0 (h0 / (j + 1)) (σ j) (R j) (c / √(2 * γn))) p.1 (inc (h0 / (j + 1)) B p.2.1) ⌊max p.2.2 0 / (h0 / (j + 1))⌋₊)
      (fun j => ?_) ?_
  · have m1 : Measurable fun q : ℕ × ((Fin 2 → ℝ) × (ℕ → ℝ)) => run (n0 (h0 / (j + 1)) (σ j) (R j)
      (c / √(2 * γn))) q.2.1 q.2.2 q.1 :=
      measurable_from_prod_countable_right fun n => measurable_run measurable_n0 n
    have m2 := measurable_inc hB (h0 / (j + 1))
    have m3 : Measurable fun p : (Fin 2 → ℝ) × (Ω × ℝ) =>
        (⌊max p.2.2 0 / (h0 / ((j : ℝ) + 1))⌋₊, (p.1, inc (h0 / ((j : ℝ) + 1)) B p.2.1)) :=
      (Nat.measurable_floor.comp (((measurable_snd.comp measurable_snd).max measurable_const).div_const _)).prodMk
        (measurable_fst.prodMk (m2.comp (measurable_fst.comp measurable_snd)))
    exact m1.comp m3
  · refine tendsto_pi_nhds.mpr fun p => ?_
    have := chain_tends hB G' (c / √(2 * γn)) p.1 p.2.1 (le_max_right p.2.2 0)
    rw [ec] at this
    have e : sol γn c B p.1 p.2.1 (max p.2.2 0) = sol γn c B p.1 p.2.1 p.2.2 := by
      funext i; rw [sol, sol, max_eq_left (le_max_right p.2.2 0)]
    rwa [e] at this

end limit

end RTS.CoordBrownian
