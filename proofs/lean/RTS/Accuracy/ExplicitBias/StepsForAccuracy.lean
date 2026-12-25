import RTS.Accuracy.ExplicitBias.ExplicitBiasLowFriction

/-!
# The number of steps for a given accuracy (paper: `thm:explicit-bias`)

`acc` joins a bound of the bias with a coupling that converges at a geometric rate. `steps`, `steps_gen`, `steps_low` and `steps_low_gen` are the
four settings of the bias bounds `NearAdd.additive`, `NearWtd.general`, `NearLow.low` and `NearLow.low_gen`. Each step uses the gradients of one
batch, so the number of datum-gradients is the batch size times the number of steps.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.NearSteps

open AlgoTwo BatchVar RateTarget RateTransport RateBatch RateAlgo RateGeneral RandomStep RefreshExpansion ExplCircle ExplStep ExplLow ExplNum ExplLowAlgo
  ExplLowFull NearAvg NearStep NearBias NearAdd

section general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **A coupling bounds the difference of the means** of an observable of the position with Lipschitz constant one. -/
theorem reach {a b : Measure (E × E)} [IsProbabilityMeasure a] [IsProbabilityMeasure b] {Q : Measure ((E × E) × (E × E))} (hQ : Q ∈ Cpl a b)
    {R : ℝ} (R0 : 0 ≤ R) (one : ∫⁻ p, ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂Q ≤ ENNReal.ofReal R) (ia : Integrable (fun z => ‖z.1‖) a) {f : E → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) : |∫ q, f q.1 ∂a - ∫ q, f q.1 ∂b| ≤ R := by
  have pQ : IsProbabilityMeasure Q := cpl_prob hQ
  have cL : ∀ {f : E → ℝ}, (∀ x y, |f x - f y| ≤ ‖x - y‖) → Continuous f := fun hf => cont_loc fun w => ⟨1, fun z => by rw [one_mul]; exact hf z w⟩
  -- the second law has a mean distance
  have ib : Integrable (fun z : E × E => ‖z.1‖) b := by
    have c1 : Continuous fun z : E × E => ‖z.1‖ := by fun_prop
    rw [← hQ.2, integrable_map_measure c1.aestronglyMeasurable measurable_snd.aemeasurable]
    rw [← hQ.1, integrable_map_measure c1.aestronglyMeasurable measurable_fst.aemeasurable] at ia
    have c2 : Continuous fun p : (E × E) × (E × E) => ‖p.1.1 - p.2.1‖ := by fun_prop
    have i2 : Integrable (fun p : (E × E) × (E × E) => ‖p.1.1 - p.2.1‖) Q :=
      ⟨c2.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => norm_nonneg _)).mpr (one.trans_lt ENNReal.ofReal_lt_top)⟩
    have i3 : Integrable (fun p : (E × E) × (E × E) => ‖p.1.1‖ + ‖p.1.1 - p.2.1‖) Q := ia.add i2
    refine i3.mono' (by fun_prop : Continuous fun p : (E × E) × (E × E) => ‖p.2.1‖).aestronglyMeasurable (.of_forall fun p => ?_)
    change ‖‖p.2.1‖‖ ≤ _
    rw [norm_norm]
    calc ‖p.2.1‖ = ‖p.1.1 - (p.1.1 - p.2.1)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have p1 : IsProbabilityMeasure (a.map Prod.fst) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have p2 : IsProbabilityMeasure (b.map Prod.fst) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have mp : ∀ (c : Measure (E × E)) {f : E → ℝ}, Continuous f → ∫ x, f x ∂c.map Prod.fst = ∫ z, f z.1 ∂c := fun c _ cf =>
    integral_map measurable_fst.aemeasurable cf.aestronglyMeasurable
  have r := NearTele.unbdd (a := a.map Prod.fst) (b := b.map Prod.fst)
    ((integrable_map_measure continuous_norm.aestronglyMeasurable measurable_fst.aemeasurable).mpr ia)
    ((integrable_map_measure continuous_norm.aestronglyMeasurable measurable_fst.aemeasurable).mpr ib) (R := R)
    (fun f hf B hB => by
      rw [mp a (cL hf), mp b (cL hf)]
      exact cpl1 (f := fun z : E × E => f z.1) (g := fun p => ‖p.1.1 - p.2.1‖) hQ ((cL hf).comp continuous_fst).measurable (fun z => hB z.1)
        (fun p => hf _ _) R0 one) hf
  rwa [mp a (cL hf), mp b (cL hf)] at r

/-- From the mean square of the distance to its mean. The factor `1 - ρ` of the square becomes `exp (- r)` with `2 r ≤ ρ`. -/
theorem sq_con {a b : Measure (E × E)} [IsProbabilityMeasure a] {Q : Measure ((E × E) × (E × E))} (hQ : Q ∈ Cpl a b) {ρ r C : ℝ} (ρ1 : ρ ≤ 1)
    (hr : 2 * r ≤ ρ) (C0 : 0 ≤ C) {k : ℕ} (hb : ∫⁻ p, ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2) ∂Q ≤ ENNReal.ofReal ((1 - ρ) ^ k * C)) :
    ∫⁻ p, ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂Q ≤ ENNReal.ofReal (exp (-r) ^ k * √C) := by
  have pQ : IsProbabilityMeasure Q := cpl_prob hQ
  have mg : Measurable fun p : (E × E) × (E × E) => ‖p.1.1 - p.2.1‖ ^ 2 := by fun_prop
  have q0 : 0 ≤ (1 - ρ) ^ k := pow_nonneg (by linarith) k
  have one := lint_root mg (fun _ => sq_nonneg _) (mul_nonneg q0 C0) hb
  simp only [Real.sqrt_sq (norm_nonneg _)] at one
  refine one.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.sqrt_mul q0]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩) (Real.sqrt_nonneg _)
  have e : (exp (-r) ^ k) ^ 2 = exp (-(2 * r)) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul, sq, ← Real.exp_add]; congr 2; ring
  rw [e]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(2 * r))]) k

/-- **The accuracy after `k` steps.** The bias of the stationary law `μs` is at most `ε / 2`, and the chain can be coupled with `μs` such that
the mean distance of the positions is at most `C exp (- r k)`. -/
theorem acc {P : Kernel (E × E) (E × E)} [IsMarkovKernel P] {μs : Measure (E × E)} [IsProbabilityMeasure μs] {pr : Measure E} {z : E × E}
    {r C ε : ℝ} (r0 : 0 < r) (C0 : 0 ≤ C) (ε0 : 0 < ε)
    (con : ∀ k : ℕ, ∃ Q ∈ Cpl μs ((P ^ k) z), ∫⁻ p, ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂Q ≤ ENNReal.ofReal (exp (-r) ^ k * C))
    (ia : Integrable (fun z => ‖z.1‖) μs)
    (bi : ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) → |∫ q, f q.1 ∂μs - ∫ x, f x ∂pr| ≤ ε / 2) {k : ℕ}
    (hk : 1 / r * log (2 * C / ε) ≤ k) {f : E → ℝ} (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) :
    |∫ q, f q.1 ∂(P ^ k) z - ∫ x, f x ∂pr| ≤ ε := by
  have pk := RateTransport.pow_markov P k
  obtain ⟨Q, hQ, b⟩ := con k
  have a := reach hQ (by positivity) b ia hf
  have q1 : exp (-r) ^ k = exp (-(r * k)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have sm : exp (-r) ^ k * C ≤ ε / 2 := by
    rw [q1]
    rcases C0.eq_or_lt with e | C1
    · rw [← e, mul_zero]; positivity
    have p0 : 0 < 2 * C / ε := by positivity
    have l : log (2 * C / ε) ≤ r * k := by
      calc _ = r * (1 / r * log (2 * C / ε)) := by field_simp
        _ ≤ _ := by gcongr
    calc _ ≤ exp (-log (2 * C / ε)) * C := by gcongr
      _ = _ := by rw [Real.exp_neg, Real.exp_log p0]; field_simp
  have a3 := bi f hf
  rw [abs_sub_comm] at a
  have t := abs_add_le (∫ q, f q.1 ∂(P ^ k) z - ∫ q, f q.1 ∂μs) (∫ q, f q.1 ∂μs - ∫ x, f x ∂pr)
  rw [sub_add_sub_cancel] at t
  linarith

end general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} [MeasurableSpace (J → ι)]
  [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
variable {U : E → ℝ} {s : E → E} {Ds : E → E →L[ℝ] E} {m M M₃ h γ η : ℝ} {x₀ : E}

omit [Nontrivial E] in
/-- One step of the algorithm is a Markov kernel. -/
theorem markov {ξ : ι → E → E} (cs' : Continuous s) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∀ x, ∑ i, w i • ξ i x = 0)
    (cont : ∀ i, Continuous (ξ i)) (hN : 2 ≤ Fintype.card J) : IsMarkovKernel (Pa ν s ξ h γ) := by
  rw [Pa, step_eq hN]
  exact rk_markov (RateKernel.Fs_meas (h := h) (c := ca γ h) (σ := cs γ h) cs'
    (fun b => ((av_cont cont b.1).add (av_cont cont b.2)).const_smul (1 / 2 : ℝ))
    fun b => Kx_cont (halves (J := J) w0 w1 m0 hN) (by norm_num) (fun a => Rb_cont cont a) h b)

/-- **The number of steps for errors that do not depend on the position.** Let the bias of the stationary law be at most `ε / 2`, for instance
by `NearAdd.additive` or `NearAdd.exact`. After `(16 γ / (h m)) log (2 C / ε)` steps the mean of every function of the position with Lipschitz
constant one is within `ε` of its mean under the target. Here `C²` is the constant of `RateAlgo.mixing_additive`, which depends on the start. -/
theorem steps {ζ : ι → E} (Q : Pot U s Ds m M M₃ x₀) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∑ i, w i • ζ i = 0) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = CutSharp.pp (BatchVar.pr w) b) (h0 : 0 < h) (γ0 : 0 < γ) (geo : 25 * (h ^ 2 * M) ≤ (1 - exp (-γ * h)) ^ 2)
    {S2 z V : ℝ} (hS : ∀ e, ⟪Cv w ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S0 : 0 ≤ S2) (hz : z = min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2))
    (hV : V = (∑ i, w i * ‖ζ i‖ ^ 2) / (2 * Fintype.card J)) (n1 : h * S2 / (2 * Fintype.card J) ≤ γ)
    {μs : Measure (E × E)} [IsProbabilityMeasure μs] (inv : Pa ν s (fun i _ => ζ i) h γ ∘ₘ μs = μs) {ε : ℝ} (ε0 : 0 < ε)
    (bi : ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) → |∫ q, f q.1 ∂μs - ∫ x, f x ∂volume.tilted fun x => -U x| ≤ ε / 2) (x v : E) {k : ℕ}
    (hk : 16 * γ / (h * m) * log (2 * √(20 / (3 * (1 - exp (-γ * h))) * Cs h γ m z V (Module.finrank ℝ E) x₀ x v) / ε) ≤ k)
    {f : E → ℝ} (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) :
    |∫ q, f q.1 ∂(Pa ν s (fun i _ => ζ i) h γ ^ k) (x, v) - ∫ x, f x ∂volume.tilted fun x => -U x| ≤ ε := by
  obtain ⟨c0, c1⟩ := ca_lt γ0 h0
  have e1 : exp (-γ * h) = ca γ h := rfl
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have mp := Q.T.m0
  have g0 : 0 < 1 - ca γ h := by linarith
  have z0 : 0 ≤ z := by rw [hz]; exact le_min (by positivity) (by norm_num)
  have z2 : z ≤ γ * h := by
    rw [hz]; refine (min_le_left _ _).trans ?_
    calc _ = h * (h * S2 / (2 * Fintype.card J)) := by ring
      _ ≤ h * γ := by gcongr
      _ = _ := by ring
  have V0 : 0 ≤ V := by rw [hV]; exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (w0 i) (sq_nonneg _)) (by positivity)
  obtain ⟨μ', p', inv', uni, mom, con⟩ := mixing_additive (ν := ν) (ζ := ζ) Q.T Q.zero w0 w1 m0 hN hν h0 γ0 geo hS hz S0 hV
  obtain rfl := uni μs inferInstance inv
  have mk : IsMarkovKernel (Pa ν s (fun i _ => ζ i) h γ) := markov Q.T.cont w0 w1 (fun _ => m0) (fun _ => continuous_const) hN
  obtain ⟨C, hC⟩ : ∃ C, C = 20 / (3 * (1 - exp (-γ * h))) * Cs h γ m z V (Module.finrank ℝ E) x₀ x v := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC, e1]; unfold Cs; rw [e1]; positivity
  rw [← hC] at hk
  have w0' : 0 < γ * h := mul_pos γ0 h0
  have r2 : rho h γ m z ≤ 1 := by
    rw [e1] at geo
    have a := one_sub_ca γ h
    have a1 : h ^ 2 * m ≤ h ^ 2 * M := by have := Q.T.mM; gcongr
    have a2 : (1 - ca γ h) ^ 2 ≤ (γ * h) ^ 2 := pow_le_pow_left₀ g0.le a 2
    have M2 : 25 * (h ^ 2 * m) ≤ 1 := by nlinarith
    unfold rho
    rw [div_le_one (by positivity)]
    have p : 0 ≤ h ^ 2 * m := by positivity
    have : (h ^ 2 * m) ^ 2 ≤ (γ * h) ^ 2 := by nlinarith
    have := (abs_le_of_sq_le_sq' this w0'.le).2
    linarith
  have r3 : 2 * (h * m / (16 * γ)) ≤ rho h γ m z := by
    unfold rho
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 5 * (γ * h + 19 / 32 * z) ≤ 8 * (γ * h) := by linarith
    calc _ ≤ 2 * (h * m) * (8 * (γ * h)) := by gcongr
      _ = _ := by ring
  refine acc (r := h * m / (16 * γ)) (by positivity) (Real.sqrt_nonneg C) ε0 (fun k => ?_) (int_fst mom) bi (by rwa [one_div_div]) hf
  obtain ⟨T, hT, b⟩ := con x v k
  rw [← hC] at b
  exact ⟨T, hT, sq_con hT r2 r3 C0 b⟩

/-- **The number of steps for errors that depend on the position.** The bias of the stationary law is at most `ε / 2`, for instance by
`NearWtd.general`, and `C` is the constant of `RateGeneral.mixing_general`, which depends on the start. -/
theorem steps_gen {ξ : ι → E → E} (Q : Pot U s Ds m M M₃ x₀) {Bn ℓd S2 V C : ℝ} (H : Err w ξ Bn ℓd S2) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = CutSharp.pp (BatchVar.pr w) b) (h0 : 0 < h) (γ0 : 0 < γ)
    (Sm : Small h γ m M Bn ℓd S2 (Fintype.card J) (Module.finrank ℝ E)) (hV : V = (∑ i, w i * ‖ξ i x₀‖ ^ 2) / (2 * Fintype.card J))
    {μs : Measure (E × E)} [IsProbabilityMeasure μs] (inv : Pa ν s ξ h γ ∘ₘ μs = μs) {ε : ℝ} (ε0 : 0 < ε)
    (bi : ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) → |∫ q, f q.1 ∂μs - ∫ x, f x ∂volume.tilted fun x => -U x| ≤ ε / 2) (x v : E)
    (hC : C = √(20 / (3 * (1 - exp (-γ * h))) * Cs h γ m 0 V (Module.finrank ℝ E) x₀ x v *
      exp ((U (x + (h / 2) • v) + ‖v‖ ^ 2) / (360 * Module.finrank ℝ E)))) {k : ℕ}
    (hk : 16 * γ / (h * m) * log (2 * C / ε) ≤ k) {f : E → ℝ} (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) :
    |∫ q, f q.1 ∂(Pa ν s ξ h γ ^ k) (x, v) - ∫ x, f x ∂volume.tilted fun x => -U x| ≤ ε := by
  have mp := Q.T.m0
  obtain ⟨μ', p', inv', uni, mom, con⟩ := mixing_general (ν := ν) Q.T Q.zero Q.gr Q.pos H hN hν h0 γ0 Sm hV
  obtain rfl := uni μs inferInstance inv
  have mk : IsMarkovKernel (Pa ν s ξ h γ) := markov Q.T.cont H.w0 H.w1 H.mean H.cont hN
  have C0 : 0 ≤ C := by rw [hC]; exact Real.sqrt_nonneg _
  refine acc (r := h * m / (16 * γ)) (by positivity) C0 ε0 (fun k => ?_) (int_fst mom) bi (by rwa [one_div_div]) hf
  obtain ⟨T, hT, b⟩ := con x v k
  rw [← hC] at b
  refine ⟨T, hT, b.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr ?_) k) C0))⟩
  rw [neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 < h * m * γ := by positivity
  linarith

/-- **The number of steps at lower frictions for errors that do not depend on the position.** The bias of the stationary law is at most
`ε / 2`, for instance by `NearLow.low`, and `C²` is the constant of `ExplLowAlgo.low_add`, which depends on the start. -/
theorem steps_low {ζ : ι → E} (Q : Pot U s Ds m M M₃ x₀) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∑ i, w i • ζ i = 0)
    (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (BatchVar.pr w) b) (h0 : 0 < h) (γ0 : 0 < γ) (G0 : 0 < gap γ h m M)
    (hg : γ * h ≤ 1) (hM : 2 * M * h ≤ γ) {S2 : ℝ} (hS : ∀ e, ⟪Cv w ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S0 : 0 ≤ S2)
    (hz : h ^ 2 * S2 / (2 * Fintype.card J) ≤ rat γ h m M) {μs : Measure (E × E)} [IsProbabilityMeasure μs]
    (inv : Pa ν s (fun i _ => ζ i) h γ ∘ₘ μs = μs) {ε : ℝ} (ε0 : 0 < ε)
    (bi : ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) → |∫ q, f q.1 ∂μs - ∫ x, f x ∂volume.tilted fun x => -U x| ≤ ε / 2) (x v : E) {k : ℕ}
    (hk : 16 / (3 * rat γ h m M) * log (2 * √(108 / Wt γ m M * (γ * h * Module.finrank ℝ E / rat γ h m M +
      3 * Wt γ m M * ‖x + (h / 2) • v - x₀‖ ^ 2 + ‖v‖ ^ 2)) / ε) ≤ k) {f : E → ℝ} (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) :
    |∫ q, f q.1 ∂(Pa ν s (fun i _ => ζ i) h γ ^ k) (x, v) - ∫ x, f x ∂volume.tilted fun x => -U x| ≤ ε := by
  obtain ⟨ρ0, ρ1⟩ := cir_rate γ0 h0 Q.T.m0 Q.T.mM G0
  have ρ2 : rat γ h m M ≤ 1 := by have := Real.tanh_lt_one (γ * h / 2); linarith [ρ1.1]
  have W0 := Wt_pos (γ := γ) Q.T.m0 Q.T.mM
  obtain ⟨μ', p', inv', uni, mom, con, -⟩ := low_add (ν := ν) (ζ := ζ) Q.T Q.zero w0 w1 m0 hN hν h0 γ0 G0 hg hM hS S0 hz
  obtain rfl := uni μs inferInstance inv
  have mk : IsMarkovKernel (Pa ν s (fun i _ => ζ i) h γ) := markov Q.T.cont w0 w1 (fun _ => m0) (fun _ => continuous_const) hN
  refine acc (r := 3 * rat γ h m M / 16) (by positivity) (Real.sqrt_nonneg _) ε0 (fun k => ?_) (int_fst mom) bi (by rwa [one_div_div]) hf
  obtain ⟨T, hT, b⟩ := con x v k
  exact ⟨T, hT, sq_con hT ρ2 (by linarith) (by positivity) b⟩

/-- **The number of steps at lower frictions for errors that depend on the position.** The bias of the stationary law is at most `ε / 2`, for
instance by `NearLow.low_gen`, and `C` is the constant of `ExplLowFull.low_gen`, which depends on the start. -/
theorem steps_low_gen {ξ : ι → E → E} (Q : Pot U s Ds m M M₃ x₀) {Bn ℓd S2 C : ℝ} (H : Err w ξ Bn ℓd S2) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = CutSharp.pp (BatchVar.pr w) b) (h0 : 0 < h) (γ0 : 0 < γ)
    (Sm : SmallL h γ m M Bn ℓd S2 (Fintype.card J) (Module.finrank ℝ E)) {μs : Measure (E × E)} [IsProbabilityMeasure μs]
    (inv : Pa ν s ξ h γ ∘ₘ μs = μs) {ε : ℝ} (ε0 : 0 < ε)
    (bi : ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) → |∫ q, f q.1 ∂μs - ∫ x, f x ∂volume.tilted fun x => -U x| ≤ ε / 2) (x v : E)
    (hC : C = √(108 / Wt γ m M * (γ * h * Module.finrank ℝ E / rat γ h m M + 3 * Wt γ m M * ‖x + (h / 2) • v - x₀‖ ^ 2 + ‖v‖ ^ 2) *
      exp ((U (x + (h / 2) • v) + ‖v‖ ^ 2) / (36 * Module.finrank ℝ E)))) {k : ℕ} (hk : 16 / (3 * rat γ h m M) * log (2 * C / ε) ≤ k)
    {f : E → ℝ} (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) :
    |∫ q, f q.1 ∂(Pa ν s ξ h γ ^ k) (x, v) - ∫ x, f x ∂volume.tilted fun x => -U x| ≤ ε := by
  obtain ⟨ρ0, ρ1⟩ := cir_rate γ0 h0 Q.T.m0 Q.T.mM Sm.gap0
  obtain ⟨μ', p', inv', uni, mom, con⟩ := ExplLowFull.low_gen (ν := ν) Q.T Q.zero Q.gr Q.pos H hN hν h0 γ0 Sm
  obtain rfl := uni μs inferInstance inv
  have mk : IsMarkovKernel (Pa ν s ξ h γ) := markov Q.T.cont H.w0 H.w1 H.mean H.cont hN
  have C0 : 0 ≤ C := by rw [hC]; exact Real.sqrt_nonneg _
  refine acc (r := 3 * rat γ h m M / 16) (by positivity) C0 ε0 (fun k => ?_) (int_fst mom) bi (by rwa [one_div_div]) hf
  obtain ⟨T, hT, b⟩ := con x v k
  rw [← hC] at b
  refine ⟨T, hT, b.trans (le_of_eq ?_)⟩
  congr 4; ring

end RTS.NearSteps
