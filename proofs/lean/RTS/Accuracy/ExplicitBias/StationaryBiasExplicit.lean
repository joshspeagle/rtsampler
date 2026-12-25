import RTS.Accuracy.ExplicitBias.StepAgainstTarget

/-!
# From one step to the stationary law (paper: `thm:explicit-bias`)

`bias` joins the local error of `NearStep.one_step` with a contraction. `G` is a cost on pairs of states that contracts by the factor `q`
for two copies with the same randomness. It bounds the distance of the positions, and it is bounded by the distances of the midpoints and of
the velocities. The difference of the means under the stationary law and under the target is then at most the local error divided by `1 - q`.
All settings of the paper are instances with different costs.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.NearBias

open RateTarget RatePair RateEnergy RateKernel RateTransport RateEss RandomStep NearAvg NearStep
open ChainStep (mid)

section cost

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Z × Ω → Z} {f : Z → ℝ} {B : ℝ}

/-- A coupling with a small mean cost bounds the difference of two means. -/
theorem cpl1 {a b : Measure Z} [IsProbabilityMeasure a] {Q : Measure (Z × Z)} (h : Q ∈ Cpl a b) (mf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) {g : Z × Z → ℝ} (hg : ∀ p : Z × Z, |f p.1 - f p.2| ≤ g p) {R : ℝ} (R0 : 0 ≤ R)
    (hR : ∫⁻ p, ENNReal.ofReal (g p) ∂Q ≤ ENNReal.ofReal R) : |∫ y, f y ∂a - ∫ y, f y ∂b| ≤ R := by
  have pQ := cpl_prob h
  have m1 : Measurable fun p : Z × Z => f p.1 := mf.comp measurable_fst
  have m2 : Measurable fun p : Z × Z => f p.2 := mf.comp measurable_snd
  have e1 : ∫ y, f y ∂a = ∫ p, f p.1 ∂Q := by rw [← h.1, integral_map measurable_fst.aemeasurable mf.aestronglyMeasurable]
  have e2 : ∫ y, f y ∂b = ∫ p, f p.2 ∂Q := by rw [← h.2, integral_map measurable_snd.aemeasurable mf.aestronglyMeasurable]
  rw [e1, e2, ← integral_sub (NearTele.int_bdd m1 fun p => hB p.1) (NearTele.int_bdd m2 fun p => hB p.2), ← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal R0 (le_trans (lintegral_mono fun p => ?_) hR))
  exact ENNReal.ofReal_le_ofReal (hg p)

/-- **The test functions become flatter.** -/
theorem up_lip1 (hF : Measurable F) {g : Z × Z → ℝ} (mg : Measurable g) (g0 : ∀ p, 0 ≤ g p) {q : ℝ} (q0 : 0 ≤ q)
    (hG : ∀ p, ∫⁻ r, ENNReal.ofReal (g r) ∂rk μ (twin F) p ≤ ENNReal.ofReal q * ENNReal.ofReal (g p))
    (mf : Measurable f) (hB : ∀ z, |f z| ≤ B) (hf : ∀ p : Z × Z, |f p.1 - f p.2| ≤ g p) (k : ℕ) (z w : Z) :
    |up (rk μ F) f k z - up (rk μ F) f k w| ≤ q ^ k * g (z, w) := by
  have mk : IsMarkovKernel (rk μ F) := rk_markov hF
  have mk2 : IsMarkovKernel (rk μ (twin F)) := rk_markov (twin_meas hF)
  have p1 := pow_markov (rk μ F) k
  have p2 := pow_markov (rk μ (twin F)) k
  have hQ : (rk μ (twin F) ^ k : Kernel (Z × Z) (Z × Z)) (z, w) ∈ Cpl ((rk μ F ^ k : Kernel Z Z) z) ((rk μ F ^ k : Kernel Z Z) w) := by
    constructor
    · refine Measure.ext_of_lintegral _ fun u mu => ?_
      rw [lintegral_map mu measurable_fst]; exact marg_fst hF mu k (z, w)
    · refine Measure.ext_of_lintegral _ fun u mu => ?_
      rw [lintegral_map mu measurable_snd]; exact marg_snd hF mu k (z, w)
  refine cpl1 hQ mf hB hf (mul_nonneg (by positivity) (g0 _)) ?_
  have c := cost_pow (μ := μ) (F := F) mg.ennreal_ofReal hG k (z, w)
  rwa [ENNReal.ofReal_mul (pow_nonneg q0 k), ENNReal.ofReal_pow q0]

/-- Convergence of the test functions to the mean under the stationary law. -/
theorem up_lim1 {P : Kernel Z Z} {μs : Measure Z} [IsProbabilityMeasure μs] (mf : Measurable f) (hB : ∀ z, |f z| ≤ B) {g : Z × Z → ℝ}
    (hf : ∀ p : Z × Z, |f p.1 - f p.2| ≤ g p) {ρ : ℝ} (ρ0 : 0 ≤ ρ) (ρ1 : ρ < 1) (z : Z) {C : ℝ} (C0 : 0 ≤ C)
    (con : ∀ k : ℕ, ∃ Q ∈ Cpl μs ((P ^ k : Kernel Z Z) z), ∫⁻ p, ENNReal.ofReal (g p) ∂Q ≤ ENNReal.ofReal (ρ ^ k * C)) :
    Tendsto (fun n => up P f n z) atTop (𝓝 (∫ y, f y ∂μs)) := by
  have h : ∀ k, |up P f k z - ∫ y, f y ∂μs| ≤ ρ ^ k * C := fun k => by
    obtain ⟨Q, hQ, b⟩ := con k
    rw [abs_sub_comm]
    exact cpl1 hQ mf hB hf (mul_nonneg (pow_nonneg ρ0 k) C0) b
  have t : Tendsto (fun k : ℕ => ρ ^ k * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ρ0 ρ1).mul_const C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => by rw [Real.norm_eq_abs]; exact h k) t

/-- From a mean square to a mean. -/
theorem lint_root {κ : Measure Z} [IsProbabilityMeasure κ] {g : Z → ℝ} (mg : Measurable g) (g0 : ∀ x, 0 ≤ g x) {A : ℝ} (A0 : 0 ≤ A)
    (h : ∫⁻ x, ENNReal.ofReal (g x) ∂κ ≤ ENNReal.ofReal A) : ∫⁻ x, ENNReal.ofReal √(g x) ∂κ ≤ ENNReal.ofReal √A := by
  have := RateMixing.lint_sqrt κ mg (measurable_const (a := (1 : ℝ))) g0 A0 h (B := 1) (by simp)
  simpa using this

end cost

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {ν : Measure β} [IsProbabilityMeasure ν]
variable {n : β → E → E} {K : β → E → E →L[ℝ] E} {pr : Measure E}
variable {U : E → ℝ} {s : E → E} {Ds : E → E →L[ℝ] E} {m M M₃ h c σ k ϑ Lx Lv η L ℓ ε₁ : ℝ} {x₀ : E}

theorem del_mul (t D : ℝ) : del M M₃ h η L ℓ D (Lx * t) (Lv * t) = del M M₃ h η L ℓ D Lx Lv * t := by unfold del; ring

theorem del_nonneg {D : ℝ} (M0 : 0 ≤ M) (M30 : 0 ≤ M₃) (h0 : 0 ≤ h) (η0 : 0 ≤ η) (L0 : 0 ≤ L) (ℓ0 : 0 ≤ ℓ) (D0 : 0 ≤ D) (x0 : 0 ≤ Lx) (v0 : 0 ≤ Lv) :
    0 ≤ del M M₃ h η L ℓ D Lx Lv := by unfold del; positivity

/-- A law with a mean square distance has a mean distance. -/
theorem int_fst {μs : Measure (E × E)} [IsProbabilityMeasure μs] {R : ℝ} (hR : ∫⁻ q, ENNReal.ofReal (‖q.1 - x₀‖ ^ 2) ∂μs ≤ ENNReal.ofReal R) :
    Integrable (fun q : E × E => ‖q.1‖) μs := by
  have c1 : Continuous fun q : E × E => ‖q.1 - x₀‖ := by fun_prop
  have i2 : Integrable (fun q : E × E => ‖q.1 - x₀‖ ^ 2) μs :=
    ⟨(c1.pow 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).mpr (hR.trans_lt ENNReal.ofReal_lt_top)⟩
  have i1 : Integrable (fun q : E × E => ‖x₀‖ + 1 + ‖q.1 - x₀‖ ^ 2) μs := (integrable_const _).add i2
  refine i1.mono' (by fun_prop : Continuous fun q : E × E => ‖q.1‖).aestronglyMeasurable (.of_forall fun q => ?_)
  rw [norm_norm]
  have : ‖q.1‖ ≤ ‖x₀‖ + ‖q.1 - x₀‖ := by
    calc _ = ‖x₀ + (q.1 - x₀)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  nlinarith [sq_nonneg (‖q.1 - x₀‖ - 1)]

/-- **The bias from a contraction.** `f` is an observable of the position with Lipschitz constant one. -/
theorem bias (Q : Pot U s Ds m M M₃ x₀) (hp : pr = volume.tilted fun x => -U x) (N : Btc (fun b => ν.real {b}) n K h η L ℓ)
    (h0 : 0 ≤ h) (hM : M * h ^ 2 ≤ 1 / 2) (hη : h * η ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1) (hσ : σ ^ 2 = 1 - c ^ 2) (k0 : 0 ≤ k) (k1 : k ≤ 5 / 8)
    (θ0 : 0 ≤ ϑ) (θ1 : 32 * ϑ ≤ 1) (D1 : (1 : ℝ) ≤ Module.finrank ℝ E) (ε0 : 0 ≤ ε₁) (hε : ∀ b x, ϑ * ‖h • n b x‖ ^ 2 ≤ ε₁)
    (x0 : 0 ≤ Lx) (v0 : 0 ≤ Lv) {G : (E × E) × (E × E) → ℝ} (mG : Measurable G) {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1)
    (con : ∀ p, ∫⁻ r, ENNReal.ofReal (G r) ∂rk (ν.prod (stdGaussian E)) (twin (Fs s n K h c σ)) p ≤ ENNReal.ofReal q * ENNReal.ofReal (G p))
    (hi : ∀ p, G p ≤ (Lx * ‖mid h p.1 - mid h p.2‖ + Lv * ‖p.1.2 - p.2.2‖) * exp (ϑ / 2 * En U k h p.2))
    (lo : ∀ p, ‖p.1.1 - p.2.1‖ ≤ G p) {μs : Measure (E × E)} [IsProbabilityMeasure μs]
    (lim : ∀ z, ∃ ρ C : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ C ∧ ∀ j : ℕ, ∃ R ∈ Cpl μs ((rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ^ j :
      Kernel (E × E) (E × E)) z), ∫⁻ p, ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂R ≤ ENNReal.ofReal (ρ ^ j * C))
    (i1 : Integrable (fun z => ‖z.1‖) μs) {f : E → ℝ} (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) :
    |∫ z, f z.1 ∂μs - ∫ x, f x ∂pr| ≤
      exp (12 * ϑ * Module.finrank ℝ E + 2 * ε₁) * del M M₃ h η L ℓ (Module.finrank ℝ E) Lx Lv / (1 - q) := by
  haveI := NearMom.prob Q.T Q.zero Q.gr hp
  have mF := Fs_meas (h := h) (c := c) (σ := σ) Q.T.cont N.cn N.cK
  haveI : IsMarkovKernel (rk (ν.prod (stdGaussian E)) (Fs s n K h c σ)) := rk_markov mF
  have G0 : ∀ p, 0 ≤ G p := fun p => (norm_nonneg _).trans (lo p)
  have d0 := del_nonneg (M₃ := M₃) (Lx := Lx) (Lv := Lv) (D := Module.finrank ℝ E) Q.T.M0.le Q.M30 h0 N.η0 N.L0 N.ℓ0 (by linarith) x0 v0
  -- bounded observables
  have bd : ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) → ∀ B, (∀ x, |f x| ≤ B) → |∫ z, f z.1 ∂μs - ∫ x, f x ∂pr| ≤
      exp (12 * ϑ * Module.finrank ℝ E + 2 * ε₁) * del M M₃ h η L ℓ (Module.finrank ℝ E) Lx Lv / (1 - q) := fun f hf B hB => by
    have cf : Continuous f := cont_loc fun w => ⟨1, fun z => by rw [one_mul]; exact hf z w⟩
    have mf : Measurable fun z : E × E => f z.1 := (cf.comp continuous_fst).measurable
    have lp : ∀ p : (E × E) × (E × E), |f p.1.1 - f p.2.1| ≤ G p := fun p => (hf _ _).trans (lo p)
    have T : ∀ j, Tf U k h ϑ (Lx * q ^ j) (Lv * q ^ j) B (up (rk (ν.prod (stdGaussian E)) (Fs s n K h c σ)) (fun z : E × E => f z.1) j) := fun j =>
      { bd := NearTele.up_bdd (fun z : E × E => hB z.1) j
        x0 := by positivity
        v0 := by positivity
        lip := fun z w => by
          refine (up_lip1 mF mG G0 q0 con mf (fun z => hB z.1) lp j z w).trans ?_
          refine (mul_le_mul_of_nonneg_left (hi (z, w)) (pow_nonneg q0 j)).trans (le_of_eq (by ring)) }
    have l : ∀ z, Tendsto (fun j => up (rk (ν.prod (stdGaussian E)) (Fs s n K h c σ)) (fun z : E × E => f z.1) j z) atTop (𝓝 (∫ z, f z.1 ∂μs)) := fun z => by
      obtain ⟨ρ, C, ρ0, ρ1, C0, b⟩ := lim z
      exact up_lim1 (g := fun p : (E × E) × (E × E) => ‖p.1.1 - p.2.1‖) mf (fun z => hB z.1) (fun p => hf _ _) ρ0 ρ1 z C0 b
    have t := NearTele.tele (a := pr.prod (stdGaussian E)) (f := fun z : E × E => f z.1) mf (fun z => hB z.1) l q0 q1
      (ε := exp (12 * ϑ * Module.finrank ℝ E + 2 * ε₁) * del M M₃ h η L ℓ (Module.finrank ℝ E) Lx Lv) (by positivity) fun j => by
        refine (one_step Q hp N (T j) h0 hM hη c0 c1 hσ k0 k1 θ0 θ1 D1 ε0 hε).trans (le_of_eq ?_)
        rw [del_mul]; ring
    have e : ∫ z : E × E, f z.1 ∂pr.prod (stdGaussian E) = ∫ x, f x ∂pr :=
      (NearMom.fst_int (NearTele.int_bdd cf.measurable hB)).2
    rwa [e] at t
  -- observables without a bound
  haveI : IsProbabilityMeasure (μs.map Prod.fst) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have mp : ∀ {f : E → ℝ}, Continuous f → ∫ x, f x ∂μs.map Prod.fst = ∫ z, f z.1 ∂μs := fun cf =>
    integral_map measurable_fst.aemeasurable cf.aestronglyMeasurable
  have cL : ∀ {f : E → ℝ}, (∀ x y, |f x - f y| ≤ ‖x - y‖) → Continuous f := fun hf => cont_loc fun w => ⟨1, fun z => by rw [one_mul]; exact hf z w⟩
  have ia : Integrable (fun x : E => ‖x‖) (μs.map Prod.fst) :=
    (integrable_map_measure continuous_norm.aestronglyMeasurable measurable_fst.aemeasurable).mpr i1
  have ib : Integrable (fun x : E => ‖x‖) pr := NearMom.int_poly Q.T Q.zero Q.gr hp (f := fun x => ‖x‖) (by fun_prop) (B := 1 + ‖x₀‖) (k := 1) fun x => by
    rw [abs_of_nonneg (norm_nonneg _), pow_one]
    have a : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
      calc _ = ‖x₀ + (x - x₀)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    nlinarith [norm_nonneg x₀, norm_nonneg (x - x₀), mul_nonneg (norm_nonneg x₀) (norm_nonneg (x - x₀))]
  have r := NearTele.unbdd ia ib (fun f hf B hB => by rw [mp (cL hf)]; exact bd f hf B hB) hf
  rwa [mp (cL hf)] at r

end RTS.NearBias
