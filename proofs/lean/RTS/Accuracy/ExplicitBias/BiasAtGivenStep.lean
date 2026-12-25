import RTS.Accuracy.ExplicitBias.StepsForAccuracy
import RTS.Accuracy.ExplicitBias.ExplicitBiasSharp

/-!
# Speed of convergence and bias at a given step, under the printed conditions

This file belongs to the second online appendix of the paper on mini-batches, `thm:f-speed` and `thm:f-bias`. The theorems of the archive (`RateAlgo.mixing_additive`,
`RateGeneral.mixing_general`, `NearAdd.additive`, `NearWtd.general`, `NearSteps.steps`, `NearSteps.steps_gen`) state their conditions in a form that is convenient for the
proofs. Here the hypotheses and the constants are those of the text.

* `StrongLoss`: `L` is twice continuously differentiable, its Hessian is between `lam` and `Lam` everywhere, and `m` is its minimizer. `StrongLoss.pot` derives the hypotheses
  of the archive.
* `NoiseStep`: the conditions `eq:e-step` and `eq:e-noise` on the step. `NoiseStep.small` derives `RateGeneral.Small`, and `all_small_steps` shows that every small step
  satisfies them.
* `speed_constant`, `speed`: the two parts of `thm:f-speed`.
* `bias_constant`, `bias`, `accuracy_constant`, `accuracy`, `order`: the parts of `thm:f-bias`, where the first two parts have two cases.

A batch has `B = 2 card J` draws. The weight of the datum `i` in a draw is `w i`, which is `1 / N` for uniform draws from `N` data. The score of the posterior is `-∇L`, and the
estimate from the datum `i` has the error `ξ i`.
-/

open Finset Real MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace RTS.BiasAtGivenStep

open AlgoTwo BatchVar RateTarget RateTransport RateBatch RateAlgo RateGeneral RandomStep RefreshExpansion NearAvg NearStep NearBias NearAdd

/-! ### The posterior -/

section posterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Hessian of `L` at `x`, as a linear map. -/
noncomputable def hess (L : E → ℝ) (x : E) : E →L[ℝ] E := fderiv ℝ (gradient L) x

/-- The Riesz map of a real space, as a linear isometry. -/
noncomputable def dualIso : StrongDual ℝ E ≃ₗᵢ[ℝ] E where
  toFun := (toDual ℝ E).symm
  invFun := toDual ℝ E
  left_inv x := by simp
  right_inv x := by simp
  map_add' := map_add _
  map_smul' c x := by simp
  norm_map' x := (toDual ℝ E).symm.norm_map x

theorem dualIso_inner (φ : StrongDual ℝ E) (v : E) : ⟪dualIso φ, v⟫ = φ v := toDual_symm_apply

theorem gradient_eq (L : E → ℝ) : gradient L = dualIso ∘ fderiv ℝ L := rfl

variable {L : E → ℝ}

theorem hess_apply (x u : E) : hess L x u = dualIso (fderiv ℝ (fderiv ℝ L) x u) := by
  rw [hess, gradient_eq, LinearIsometryEquiv.comp_fderiv]; rfl

theorem gradient_deriv (h : ContDiff ℝ 2 L) (x : E) : HasFDerivAt (gradient L) (hess L x) x := by
  have a : Differentiable ℝ (fderiv ℝ L) := (h.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have b : Differentiable ℝ (gradient L) := by rw [gradient_eq]; exact dualIso.differentiable.comp a
  exact (b x).hasFDerivAt

/-- The Hessian is symmetric. -/
theorem hess_symm (h : ContDiff ℝ 2 L) (x u v : E) : ⟪hess L x u, v⟫ = ⟪u, hess L x v⟫ := by
  rw [hess_apply, hess_apply, dualIso_inner, real_inner_comm, dualIso_inner]
  exact (h.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)).eq u v

/-- **The function `L` of the section.** It is twice continuously differentiable, `lam ≤ ∇²L(x) ≤ Lam` holds at every `x` in the order of symmetric matrices, and `m` is its
minimizer. -/
structure StrongLoss (L : E → ℝ) (m : E) (lam Lam : ℝ) : Prop where
  lam_pos : 0 < lam
  le : lam ≤ Lam
  smooth : ContDiff ℝ 2 L
  lower : ∀ x u, lam * ‖u‖ ^ 2 ≤ ⟪hess L x u, u⟫
  upper : ∀ x u, ⟪hess L x u, u⟫ ≤ Lam * ‖u‖ ^ 2
  minimum : ∀ x, L m ≤ L x

namespace StrongLoss

variable {m : E} {lam Lam Lam₃ : ℝ}

theorem Lam_pos (P : StrongLoss L m lam Lam) : 0 < Lam := P.lam_pos.trans_le P.le

theorem tgt (P : StrongLoss L m lam Lam) : Tgt (fun x => -gradient L x) lam Lam :=
  tgt_of_hessian P.lam_pos P.le (fun x => (gradient_deriv P.smooth x).neg) (fun x u v => hess_symm P.smooth x u v) P.lower P.upper

theorem mode (P : StrongLoss L m lam Lam) : gradient L m = 0 := by
  have : IsLocalMin L m := Filter.Eventually.of_forall P.minimum
  rw [gradient, this.fderiv_eq_zero, map_zero]

/-- The function `L - L(m)` has the gradient `-s`, where `s = -∇L` is the score. -/
theorem grad (P : StrongLoss L m lam Lam) (x : E) : HasGradientAt (fun x => L x - L m) (-(-gradient L x)) x := by
  have a : HasGradientAt L (gradient L x) x := (P.smooth.differentiable (by norm_num) x).hasGradientAt
  rw [neg_neg, hasGradientAt_iff_hasFDerivAt]
  exact (hasGradientAt_iff_hasFDerivAt.mp a).sub_const _

theorem above (P : StrongLoss L m lam Lam) (x : E) : 0 ≤ L x - L m := sub_nonneg.mpr (P.minimum x)

/-- **The hypotheses of the archive on the target**, if the Hessian has the Lipschitz constant `Lam₃`. -/
theorem pot [FiniteDimensional ℝ E] [Nontrivial E] (P : StrongLoss L m lam Lam)
    (third : ∀ x y u, ‖hess L x u - hess L y u‖ ≤ Lam₃ * ‖x - y‖ * ‖u‖) :
    Pot (fun x => L x - L m) (fun x => -gradient L x) (fun x => -hess L x) lam Lam Lam₃ m where
  T := P.tgt
  zero := by rw [P.mode, neg_zero]
  U0 := sub_self _
  gr := P.grad
  hs x := (gradient_deriv P.smooth x).neg
  M30 := by
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    have a := (norm_nonneg _).trans (third u 0 u)
    have b : 0 < ‖u‖ := norm_pos_iff.mpr hu
    rw [sub_zero, mul_assoc] at a
    exact nonneg_of_mul_nonneg_left a (by positivity)
  h3 x y := by
    have M30 : 0 ≤ Lam₃ := by
      obtain ⟨u, hu⟩ := exists_ne (0 : E)
      have a := (norm_nonneg _).trans (third u 0 u)
      have b : 0 < ‖u‖ := norm_pos_iff.mpr hu
      rw [sub_zero, mul_assoc] at a
      exact nonneg_of_mul_nonneg_left a (by positivity)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have e : (-hess L x - -hess L y) u = -(hess L x u - hess L y u) := by simp only [sub_apply, neg_apply]; abel
    rw [e, norm_neg]; exact third x y u

end StrongLoss

/-- The posterior, with a density proportional to `e^{-L}`. -/
noncomputable def posterior [MeasurableSpace E] (μ : Measure E) (L : E → ℝ) : Measure E := μ.tilted fun x => -L x

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- A constant that is subtracted from `L` does not change the posterior. -/
theorem posterior_sub [MeasurableSpace E] (μ : Measure E) (L : E → ℝ) (c : ℝ) : (μ.tilted fun x => -(L x - c)) = posterior μ L := by
  have e : ∀ x, exp (-(L x - c)) = exp c * exp (-L x) := fun x => by rw [← exp_add]; congr 1; ring
  have c0 : exp c ≠ 0 := (exp_pos _).ne'
  unfold posterior Measure.tilted
  congr 1
  funext x
  simp only [e, integral_const_mul]
  rw [mul_div_mul_left _ _ c0]

end posterior

/-! ### The conditions on the step -/

/-- **The conditions `eq:e-step` and `eq:e-noise`** for errors with the bound `e`, the Lipschitz constant `ℓ` in mean square and a covariance matrix of at most `β`. The batch has
`B` draws, the dimension is `D`, and `c = e^{-γh}`. -/
structure NoiseStep (h γ lam Lam e ℓ β B D : ℝ) : Prop where
  step : 5 * h * √Lam ≤ 1 - exp (-γ * h)
  noise : 46 * h ^ 2 * β ^ 2 ≤ B ^ 2 * lam
  change : 72 * h * ℓ ^ 2 ≤ B * lam * √Lam
  friction : 4 * h ^ 2 * e ^ 2 * ℓ ^ 2 * (1452 * e ^ 2 / Lam + 10890 * D) ≤ (B - 2) ^ 2 * lam ^ 2

/-- The condition `5 h √Λ ≤ 1 - c` in the form of the archive. -/
theorem square_step {h γ Lam : ℝ} (h0 : 0 < h) (L0 : 0 < Lam) (hh : 5 * h * √Lam ≤ 1 - exp (-γ * h)) : 25 * (h ^ 2 * Lam) ≤ (1 - exp (-γ * h)) ^ 2 := by
  calc 25 * (h ^ 2 * Lam) = (5 * h * √Lam) ^ 2 := by rw [mul_pow, Real.sq_sqrt L0.le]; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hh 2

/-- **The printed conditions give those of the proof.** Each condition of `RateGeneral.Small` follows from one printed condition and from `5 h √Λ ≤ 1 - c`. -/
theorem NoiseStep.small {h γ lam Lam e ℓ β N D : ℝ} (C : NoiseStep h γ lam Lam e ℓ β (2 * N) D) (h0 : 0 < h) (l0 : 0 < lam) (L0 : 0 < Lam) (N2 : 2 ≤ N) :
    Small h γ lam Lam e ℓ β N D := by
  have r0 : 0 < √Lam := Real.sqrt_pos.mpr L0
  have n1 : 0 < N - 1 := by linarith
  have N0 : 0 < N := by linarith
  have g0 : 0 < 1 - exp (-γ * h) := lt_of_lt_of_le (by positivity) C.step
  have geo := square_step h0 L0 C.step
  refine ⟨geo, ?_, ?_, ?_⟩
  · calc _ = h ^ 2 * (46 * h ^ 2 * β ^ 2) / (2 * N) ^ 2 := by field_simp
      _ ≤ h ^ 2 * ((2 * N) ^ 2 * lam) / (2 * N) ^ 2 := by have := C.noise; gcongr
      _ = _ := by field_simp
  · calc _ = 5 * h * (72 * h * ℓ ^ 2) / (2 * N) := by field_simp; ring
      _ ≤ 5 * h * (2 * N * lam * √Lam) / (2 * N) := by have := C.change; gcongr
      _ = lam * (5 * h * √Lam) := by field_simp
      _ ≤ _ := by have := C.step; gcongr
  · have a : 36300 * h ^ 2 * e ^ 2 / (1 - exp (-γ * h)) ^ 2 ≤ 1452 * e ^ 2 / Lam := by
      rw [div_le_div_iff₀ (by positivity) L0]
      have := mul_le_mul_of_nonneg_left geo (by positivity : 0 ≤ 1452 * e ^ 2)
      linarith
    have b := C.friction
    calc _ ≤ (h * (e * ℓ / (N - 1))) ^ 2 * (1452 * e ^ 2 / Lam + 10890 * D) := by gcongr
      _ = 4 * h ^ 2 * e ^ 2 * ℓ ^ 2 * (1452 * e ^ 2 / Lam + 10890 * D) / (2 * N - 2) ^ 2 := by
          have : 2 * N - 2 ≠ 0 := by linarith
          field_simp; ring
      _ ≤ (2 * N - 2) ^ 2 * lam ^ 2 / (2 * N - 2) ^ 2 := by gcongr
      _ = _ := by
          have : 2 * N - 2 ≠ 0 := by linarith
          field_simp

/-- **Every small step satisfies the conditions**, if the friction is larger than `5 √Λ`. -/
theorem all_small_steps {γ lam Lam : ℝ} (l0 : 0 < lam) (L0 : 0 < Lam) (hγ : 5 * √Lam < γ) (e ℓ β : ℝ) {B D : ℝ} (B2 : 2 < B) :
    ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ → NoiseStep h γ lam Lam e ℓ β B D := by
  have r0 : 0 < √Lam := Real.sqrt_pos.mpr L0
  have γ0 : 0 < γ := lt_trans (by positivity) hγ
  have small : ∀ {f : ℝ → ℝ} {c : ℝ}, Continuous f → f 0 < c → ∀ᶠ h in nhds (0 : ℝ), f h < c := fun cf hf => cf.continuousAt.eventually_lt continuousAt_const hf
  have a1 : 0 < 1 / (5 * √Lam) - 1 / γ := by rw [sub_pos]; exact one_div_lt_one_div_of_lt (by positivity) hγ
  have e1 := small (f := fun h => h) continuous_id a1
  have e2 := small (f := fun h => 46 * h ^ 2 * β ^ 2) (c := B ^ 2 * lam) (by fun_prop) (by
    have : 0 < B := by linarith
    norm_num
    positivity)
  have e3 := small (f := fun h => 72 * h * ℓ ^ 2) (c := B * lam * √Lam) (by fun_prop) (by
    have : 0 < B := by linarith
    norm_num
    positivity)
  have e4 := small (f := fun h => 4 * h ^ 2 * e ^ 2 * ℓ ^ 2 * (1452 * e ^ 2 / Lam + 10890 * D)) (c := (B - 2) ^ 2 * lam ^ 2) (by fun_prop) (by
    have : 0 < B - 2 := by linarith
    have : 0 < (B - 2) ^ 2 * lam ^ 2 := by positivity
    simpa using this)
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.mp ((e1.and e2).and (e3.and e4))
  refine ⟨δ / 2, by positivity, fun h h0 hh => ?_⟩
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hδ (y := h) (by rw [Real.dist_eq, sub_zero, abs_of_pos h0]; linarith)
  refine ⟨?_, b2.le, b3.le, b4.le⟩
  -- `1 - e^{-x} ≥ x / (1 + x)`
  have k1 : h * γ * (5 * √Lam) ≤ γ - 5 * √Lam := by
    have := b1.le
    rw [div_sub_div _ _ (by positivity) γ0.ne', le_div_iff₀ (by positivity)] at this
    linarith
  have k2 : exp (-γ * h) ≤ 1 / (1 + γ * h) := by
    rw [neg_mul, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (γ * h)])
  have k3 : 5 * h * √Lam ≤ 1 - 1 / (1 + γ * h) := by
    rw [show 1 - 1 / (1 + γ * h) = γ * h / (1 + γ * h) by field_simp; ring, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ### The theorems -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} [MeasurableSpace (J → ι)]
  [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
variable {L : E → ℝ} {m : E} {lam Lam Lam₃ h γ σ : ℝ}

/-- **`thm:f-speed`(i).** The errors `ζ i` do not depend on the position, and `S2` bounds the eigenvalues of their covariance matrix. The chain has exactly one stationary law `μs`.
For every start `(x, v)` with the midpoint `y` and every `k` the position after `k` steps can be coupled with a position from `μs` so that the mean square of their distance is at
most the printed bound. The mean square of the error of one datum is `tr`, and `D` is the dimension. -/
theorem speed_constant {ζ : ι → E} (P : StrongLoss L m lam Lam) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∑ i, w i • ζ i = 0) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (h0 : 0 < h) (γ0 : 0 < γ) (step : 5 * h * √Lam ≤ 1 - exp (-γ * h)) {S2 z δ ϱ tr B D Dbar : ℝ}
    (hS : ∀ e, ⟪Cv w ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S0 : 0 ≤ S2) (hB : B = 2 * Fintype.card J) (hD : D = Module.finrank ℝ E) (ht : tr = ∑ i, w i * ‖ζ i‖ ^ 2)
    (hz : z = min (h ^ 2 / B * S2) (3 / 2)) (hδ : δ = γ * h + 19 / 32 * z) (hϱ : ϱ = h ^ 2 * lam / (5 * δ))
    (hDb : Dbar = 11 * D + 72 * h ^ 2 * tr / (B * (1 - exp (-γ * h)))) :
    ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ Pa ν (fun x => -gradient L x) (fun i _ => ζ i) h γ ∘ₘ μs = μs ∧
      (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Pa ν (fun x => -gradient L x) (fun i _ => ζ i) h γ ∘ₘ μ' = μ' → μ' = μs) ∧
      ∀ (x v y : E), y = x + (h / 2) • v → ∀ k : ℕ, ∃ Q ∈ Cpl μs ((Pa ν (fun x => -gradient L x) (fun i _ => ζ i) h γ ^ k) (x, v)),
        ∫⁻ p, ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2) ∂Q ≤ ENNReal.ofReal ((1 - ϱ) ^ k * (20 / (3 * (1 - exp (-γ * h)))) *
          (5 * δ / lam * Dbar + 9 / 8 * δ * ‖y - m‖ ^ 2 + 12 * h ^ 2 / (1 - exp (-γ * h)) * ‖v‖ ^ 2)) := by
  have N0 : (0 : ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
  have g0 : 0 < 1 - exp (-γ * h) := lt_of_lt_of_le (by have := Real.sqrt_pos.mpr P.Lam_pos; positivity) step
  obtain ⟨μs, p, inv, uni, -, con⟩ := mixing_additive (ν := ν) (z := z) (V := tr / (2 * Fintype.card J)) P.tgt (x₀ := m) (by rw [P.mode, neg_zero]) w0 w1 m0 hN hν
    h0 γ0 (square_step h0 P.Lam_pos step) hS (by rw [hz, hB]; congr 1; ring) S0 (by rw [ht])
  refine ⟨μs, p, inv, uni, fun x v y hy k => ?_⟩
  obtain ⟨Q, hQ, b⟩ := con x v k
  refine ⟨Q, hQ, b.trans (le_of_eq ?_)⟩
  have a : 72 * h ^ 2 * (tr / (2 * Fintype.card J)) / (1 - exp (-γ * h)) = 72 * h ^ 2 * tr / (2 * Fintype.card J * (1 - exp (-γ * h))) := by field_simp
  rw [hϱ, hδ, hy, hDb, hB, hD, rho, Cs, a]
  congr 1
  ring

/-- **`thm:f-speed`(ii).** The errors are bounded and Lipschitz in mean square, and the step satisfies `eq:e-step` and `eq:e-noise`. The chain has exactly one stationary law `μs`.
For every start there is `C₀` such that for every `k` the position after `k` steps can be coupled with a position from `μs` so that their mean distance is at most
`C₀ exp (- 3 h λ k / (40 γ))`. -/
theorem speed {ξ : ι → E → E} {e ℓ β : ℝ} (P : StrongLoss L m lam Lam) (H : Err w ξ e ℓ β) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (h0 : 0 < h) (γ0 : 0 < γ)
    (C : NoiseStep h γ lam Lam e ℓ β (2 * Fintype.card J) (Module.finrank ℝ E)) :
    ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ Pa ν (fun x => -gradient L x) ξ h γ ∘ₘ μs = μs ∧
      (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Pa ν (fun x => -gradient L x) ξ h γ ∘ₘ μ' = μ' → μ' = μs) ∧
      ∀ x v : E, ∃ C₀ > 0, ∀ k : ℕ, ∃ Q ∈ Cpl μs ((Pa ν (fun x => -gradient L x) ξ h γ ^ k) (x, v)),
        ∫⁻ p, ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂Q ≤ ENNReal.ofReal (C₀ * exp (-(3 * h * lam / (40 * γ)) * k)) := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  obtain ⟨μs, p, inv, uni, -, con⟩ := mixing_general (ν := ν) P.tgt (x₀ := m) (by rw [P.mode, neg_zero]) P.grad P.above H hN hν h0 γ0
    (C.small h0 P.lam_pos P.Lam_pos N2) rfl
  refine ⟨μs, p, inv, uni, fun x v => ⟨√(20 / (3 * (1 - exp (-γ * h))) * Cs h γ lam 0 ((∑ i, w i * ‖ξ i m‖ ^ 2) / (2 * Fintype.card J)) (Module.finrank ℝ E) m x v *
    exp ((L (x + (h / 2) • v) - L m + ‖v‖ ^ 2) / (360 * Module.finrank ℝ E))) + 1, by positivity, fun k => ?_⟩⟩
  obtain ⟨Q, hQ, b⟩ := con x v k
  refine ⟨Q, hQ, b.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [← Real.exp_natCast_mul, mul_comm (k : ℝ), mul_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one' ℝ)) (exp_pos _).le

/-- **The constant `C_*`** of `eq:e-const`. -/
noncomputable def Cstar (γ Lam Lam₃ σ ℓ B D : ℝ) : ℝ :=
  10 * γ * Lam * √D + 36 * Lam₃ * D + (54 * σ ^ 2 + 15 * ℓ / √B) * √(Lam * D) + 1260 * σ ^ 3

/-- **`thm:f-bias`(i), errors that do not depend on the position.** Here `ℓ = 0`. -/
theorem bias_constant {ζ : ι → E} (P : StrongLoss L m lam Lam) (third : ∀ x y u, ‖hess L x u - hess L y u‖ ≤ Lam₃ * ‖x - y‖ * ‖u‖) (w0 : ∀ i, 0 ≤ w i)
    (w1 : ∑ i, w i = 1) (m0 : ∑ i, w i • ζ i = 0) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (h0 : 0 < h) (γ0 : 0 < γ)
    (step : 5 * h * √Lam ≤ 1 - exp (-γ * h)) {S2 B : ℝ} (hB : B = 2 * Fintype.card J) (hS : ∀ e, ⟪Cv w ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S0 : 0 ≤ S2) (n1 : h * S2 ≤ γ * B)
    (σ0 : 0 ≤ σ) (hσ : h * σ ≤ 1) (four : ∑ i, w i * ‖ζ i‖ ^ 4 ≤ (B - 2) ^ 2 * σ ^ 4) {μs : Measure (E × E)} [IsProbabilityMeasure μs]
    (inv : Pa ν (fun x => -gradient L x) (fun i _ => ζ i) h γ ∘ₘ μs = μs) {f : E → ℝ} (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) :
    |∫ q, f q.1 ∂μs - ∫ x, f x ∂posterior volume L| ≤ h ^ 2 * Cstar γ Lam Lam₃ σ 0 B (Module.finrank ℝ E) / lam := by
  have N0 : (0 : ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
  have b := additive (P.pot third) w0 w1 m0 hN hν h0 γ0 (square_step h0 P.Lam_pos step) hS S0
    (by rw [div_le_iff₀ (by positivity), ← hB]; exact n1) σ0 (four.trans (le_of_eq (by rw [hB]; ring))) hσ inv hf
  rw [posterior_sub] at b
  refine b.trans (le_of_eq ?_)
  unfold Cstar; ring

/-- **`thm:f-bias`(i), errors that depend on the position.** The conditions are those of `speed`. -/
theorem bias {ξ : ι → E → E} {e ℓ β B : ℝ} (P : StrongLoss L m lam Lam) (third : ∀ x y u, ‖hess L x u - hess L y u‖ ≤ Lam₃ * ‖x - y‖ * ‖u‖) (H : Err w ξ e ℓ β)
    (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (h0 : 0 < h) (γ0 : 0 < γ) (hB : B = 2 * Fintype.card J)
    (C : NoiseStep h γ lam Lam e ℓ β B (Module.finrank ℝ E)) (σ0 : 0 ≤ σ) (hσ : h * σ ≤ 1) (four : ∀ x, ∑ i, w i * ‖ξ i x‖ ^ 4 ≤ (B - 2) ^ 2 * σ ^ 4)
    {μs : Measure (E × E)} [IsProbabilityMeasure μs] (inv : Pa ν (fun x => -gradient L x) ξ h γ ∘ₘ μs = μs) {f : E → ℝ} (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) :
    |∫ q, f q.1 ∂μs - ∫ x, f x ∂posterior volume L| ≤ h ^ 2 * Cstar γ Lam Lam₃ σ ℓ B (Module.finrank ℝ E) / lam := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have l0 := P.lam_pos
  have L0 := P.Lam_pos
  have Q := P.pot third
  subst hB
  have b := NearWtd.general Q H hN hν h0 γ0 (C.small h0 l0 L0 N2) σ0
    (fun x => (four x).trans (le_of_eq (by ring))) hσ inv hf
  rw [posterior_sub] at b
  refine b.trans ?_
  rw [mul_div_right_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; exact Nat.cast_nonneg _
  rw [← hD]
  have t1 : 0 ≤ γ * Lam * √D := by positivity
  have t2 : 0 ≤ Lam₃ * D := mul_nonneg Q.M30 D0
  have t3 : 0 ≤ σ ^ 2 * √(Lam * D) := by positivity
  have t4 : 0 ≤ σ ^ 3 := by positivity
  have e1 : Cstar γ Lam Lam₃ σ ℓ (2 * Fintype.card J) D = 10 * (γ * Lam * √D) + 36 * (Lam₃ * D) + 54 * (σ ^ 2 * √(Lam * D)) +
      15 * (ℓ / √(2 * Fintype.card J) * √(Lam * D)) + 1260 * σ ^ 3 := by unfold Cstar; ring
  rw [e1]
  linarith

/-- **`thm:f-bias`(ii), errors that do not depend on the position.** -/
theorem accuracy_constant {ζ : ι → E} (P : StrongLoss L m lam Lam) (third : ∀ x y u, ‖hess L x u - hess L y u‖ ≤ Lam₃ * ‖x - y‖ * ‖u‖) (w0 : ∀ i, 0 ≤ w i)
    (w1 : ∑ i, w i = 1) (m0 : ∑ i, w i • ζ i = 0) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (h0 : 0 < h) (γ0 : 0 < γ)
    (step : 5 * h * √Lam ≤ 1 - exp (-γ * h)) {S2 B : ℝ} (hB : B = 2 * Fintype.card J) (hS : ∀ e, ⟪Cv w ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S0 : 0 ≤ S2) (n1 : h * S2 ≤ γ * B)
    (σ0 : 0 ≤ σ) (hσ : h * σ ≤ 1) (four : ∑ i, w i * ‖ζ i‖ ^ 4 ≤ (B - 2) ^ 2 * σ ^ 4) {ε : ℝ} (ε0 : 0 < ε)
    (hε : h ^ 2 * Cstar γ Lam Lam₃ σ 0 B (Module.finrank ℝ E) ≤ 1 / 2 * ε * lam) (x v : E) :
    ∃ C₁ > 0, ∀ k : ℕ, 16 * γ / (h * lam) * log (2 * C₁ / ε) ≤ k → ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) →
      |∫ q, f q.1 ∂(Pa ν (fun x => -gradient L x) (fun i _ => ζ i) h γ ^ k) (x, v) - ∫ x, f x ∂posterior volume L| ≤ ε := by
  have N0 : (0 : ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
  have l0 := P.lam_pos
  have Q := P.pot third
  have geo := square_step h0 P.Lam_pos step
  have g0 : 0 < 1 - exp (-γ * h) := lt_of_lt_of_le (by have := Real.sqrt_pos.mpr P.Lam_pos; positivity) step
  have D1 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  obtain ⟨μs, pμ, inv, -⟩ := speed_constant (ν := ν) P w0 w1 m0 hN hν h0 γ0 step hS S0 rfl rfl rfl rfl rfl rfl rfl
  have n1' : h * S2 / (2 * Fintype.card J) ≤ γ := by rw [div_le_iff₀ (by positivity), ← hB]; exact n1
  have V0 : 0 ≤ (∑ i, w i * ‖ζ i‖ ^ 2) / (2 * Fintype.card J) := div_nonneg (sum_nonneg fun i _ => mul_nonneg (w0 i) (sq_nonneg _)) (by positivity)
  have z0 : 0 ≤ min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2) := le_min (by positivity) (by norm_num)
  refine ⟨√(20 / (3 * (1 - exp (-γ * h))) * Cs h γ lam (min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) ((∑ i, w i * ‖ζ i‖ ^ 2) / (2 * Fintype.card J))
    (Module.finrank ℝ E) m x v), Real.sqrt_pos.mpr (by unfold Cs; positivity), fun k hk f hf => ?_⟩
  have := NearSteps.steps Q w0 w1 m0 hN hν h0 γ0 geo hS S0 rfl rfl n1' inv ε0 (fun f hf => by
    have b := bias_constant P third w0 w1 m0 hN hν h0 γ0 step hB hS S0 n1 σ0 hσ four inv hf
    rw [posterior_sub]
    refine b.trans ?_
    rw [div_le_iff₀ l0]; linarith) x v hk hf
  rwa [posterior_sub] at this

/-- **`thm:f-bias`(ii), errors that depend on the position.** -/
theorem accuracy {ξ : ι → E → E} {e ℓ β B : ℝ} (P : StrongLoss L m lam Lam) (third : ∀ x y u, ‖hess L x u - hess L y u‖ ≤ Lam₃ * ‖x - y‖ * ‖u‖) (H : Err w ξ e ℓ β)
    (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (h0 : 0 < h) (γ0 : 0 < γ) (hB : B = 2 * Fintype.card J)
    (C : NoiseStep h γ lam Lam e ℓ β B (Module.finrank ℝ E)) (σ0 : 0 ≤ σ) (hσ : h * σ ≤ 1) (four : ∀ x, ∑ i, w i * ‖ξ i x‖ ^ 4 ≤ (B - 2) ^ 2 * σ ^ 4)
    {ε : ℝ} (ε0 : 0 < ε) (hε : h ^ 2 * Cstar γ Lam Lam₃ σ ℓ B (Module.finrank ℝ E) ≤ 1 / 2 * ε * lam) (x v : E) :
    ∃ C₁ > 0, ∀ k : ℕ, 16 * γ / (h * lam) * log (2 * C₁ / ε) ≤ k → ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) →
      |∫ q, f q.1 ∂(Pa ν (fun x => -gradient L x) ξ h γ ^ k) (x, v) - ∫ x, f x ∂posterior volume L| ≤ ε := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have N0 : (0 : ℝ) < Fintype.card J := by linarith
  have l0 := P.lam_pos
  have Q := P.pot third
  subst hB
  have Sm := C.small h0 l0 P.Lam_pos N2
  have g0 : 0 < 1 - exp (-γ * h) := lt_of_lt_of_le (by have := Real.sqrt_pos.mpr P.Lam_pos; positivity) C.step
  have D1 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  obtain ⟨μs, pμ, inv, -⟩ := speed (ν := ν) P H hN hν h0 γ0 C
  have V0 : 0 ≤ (∑ i, w i * ‖ξ i m‖ ^ 2) / (2 * Fintype.card J) := div_nonneg (sum_nonneg fun i _ => mul_nonneg (H.w0 i) (sq_nonneg _)) (by positivity)
  refine ⟨√(20 / (3 * (1 - exp (-γ * h))) * Cs h γ lam 0 ((∑ i, w i * ‖ξ i m‖ ^ 2) / (2 * Fintype.card J)) (Module.finrank ℝ E) m x v *
    exp ((L (x + (h / 2) • v) - L m + ‖v‖ ^ 2) / (360 * Module.finrank ℝ E))), ?_, fun k hk f hf => ?_⟩
  rotate_left
  · have := NearSteps.steps_gen Q H hN hν h0 γ0 Sm rfl inv ε0 (fun f hf => by
      have b := bias P third H hN hν h0 γ0 rfl C σ0 hσ four inv hf
      rw [posterior_sub]
      refine b.trans ?_
      rw [div_le_iff₀ l0]; linarith) x v rfl hk hf
    rwa [posterior_sub] at this
  · exact Real.sqrt_pos.mpr (mul_pos (mul_pos (by positivity) (by unfold Cs; positivity)) (exp_pos _))

/-- **`thm:f-bias`(iii).** Let `L x = lam / 2 |x|²`, and let the gradients be exact. Under a stationary law the position has the normal law with mean zero and the variance
`1 / lam - h² / 4` in every direction, and the bias of `f x = |x|` is at least `h² √(lam D) / 14` in absolute value. -/
theorem order (l0 : 0 < lam) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (h0 : 0 < h)
    (γ0 : 0 < γ) (step : 5 * h * √lam ≤ 1 - exp (-γ * h)) {μs : Measure (E × E)} [IsProbabilityMeasure μs]
    (st : Pa ν (fun x => -(lam • x)) (fun (_ : ι) _ => (0 : E)) h γ ∘ₘ μs = μs) :
    0 < 1 / lam - h ^ 2 / 4 ∧ μs.map Prod.fst = (volume : Measure E).tilted (fun x => -(‖x‖ ^ 2 / (2 * (1 / lam - h ^ 2 / 4)))) ∧
      1 / 14 * (h ^ 2 * √(lam * Module.finrank ℝ E)) ≤ |∫ q, ‖q.1‖ ∂μs - ∫ x : E, ‖x‖ ∂posterior volume fun x => lam / 2 * ‖x‖ ^ 2| := by
  have geo := square_step h0 l0 step
  have c1 : (1 - exp (-γ * h)) ^ 2 ≤ 1 := by
    have a := exp_pos (-γ * h)
    have b : exp (-γ * h) ≤ 1 := by rw [exp_le_one_iff]; nlinarith
    exact pow_le_one₀ (by linarith) (by linarith)
  have q : lam * h ^ 2 / 4 < 1 := by nlinarith
  have g : 0 < 1 / lam - h ^ 2 / 4 := by rw [sub_pos, lt_div_iff₀ l0]; linarith
  refine ⟨g, ?_, ?_⟩
  · rw [NearSharp.law_eq l0 w0 w1 hN hν h0 γ0 geo st]
    have : IsProbabilityMeasure ((volume : Measure E).tilted fun x : E => -(lam / (1 - lam * h ^ 2 / 4) * ‖x‖ ^ 2 / 2)) := by
      have a0 : 0 < lam / (1 - lam * h ^ 2 / 4) := div_pos l0 (by linarith)
      have e : lam / (1 - lam * h ^ 2 / 4) * (1 - lam * h ^ 2 / 4) = lam := div_mul_cancel₀ _ (by linarith)
      exact (NearSharp.inv (ν := ν) hN h0 γ0 a0 e rfl).1
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    congr 1
    funext x
    have n1 : 1 - lam * h ^ 2 / 4 ≠ 0 := by linarith
    have n2 : 1 / lam - h ^ 2 / 4 ≠ 0 := g.ne'
    have e : 1 / lam - h ^ 2 / 4 = (1 - lam * h ^ 2 / 4) / lam := by field_simp
    rw [e]
    field_simp
  · have e : (posterior volume fun x : E => lam / 2 * ‖x‖ ^ 2) = volume.tilted fun x => -(lam * ‖x‖ ^ 2 / 2) := by
      unfold posterior; congr 1; funext x; ring
    rw [e]
    exact NearSharp.sharp l0 w0 w1 hN hν h0 γ0 geo st

end RTS.BiasAtGivenStep
