import RTS.Dynamics.ProductTargets.ProductSquaredJump
import RTS.Dynamics.GaussianEnergy.EnergyErrorLaw
import RTS.Dynamics.GaussianEnergy.OptimalAcceptance

/-!
# Acceptance and efficiency on product targets (paper: `thm:product`)

`product_target`: the theorem for the sampler itself, started in its stationary law. `best_acceptance`: where `G > 0`, the
squared jump per gradient is largest at the acceptance rate `2 Φ(-w/2)`, with `w` the root of `Φ(-w/2) = w Φ'(w/2)`.
-/

open Real MeasureTheory Measure ProbabilityTheory Filter Topology

namespace RTS.ProductTarget

open Sampler ScoreMoments PairLaw PairMeans CoordLimit MartsLimit SamplerRun ProductStart Fluctuation ProductLimit ProductJump

variable {L : ℝ → ℝ} {M : ℝ}

/-- The assumptions of `thm:product` in the form used by the proof. -/
theorem pot (hL : ContDiff ℝ 4 L) (hb : ∀ k, 2 ≤ k → k ≤ 4 → ∀ x, |iteratedDeriv k L x| ≤ M)
    (hl : ∀ x y, |iteratedDeriv 4 L x - iteratedDeriv 4 L y| ≤ M * |x - y|) (int : Integrable fun x => exp (-L x)) :
    Pot L (fun x => -deriv L x) (fun x => -iteratedDeriv 2 L x) (fun x => -iteratedDeriv 3 L x) (fun x => -iteratedDeriv 4 L x)
      (max M 1) := by
  have d : ∀ k : ℕ, k < 4 → ∀ x, HasDerivAt (iteratedDeriv k L) (iteratedDeriv (k + 1) L x) x := fun k hk x => by
    have := (hL.differentiable_iteratedDeriv k (by exact_mod_cast hk)) x
    rw [iteratedDeriv_succ]; exact this.hasDerivAt
  have lm := le_max_left M 1
  refine ⟨le_max_right _ _, fun x => ?_, fun x => ?_, fun x => (d 2 (by norm_num) x).neg, fun x => (d 3 (by norm_num) x).neg,
    fun x => ?_, fun x => ?_, fun x => ?_, fun x y => ?_, int⟩
  · have := d 0 (by norm_num) x
    rw [iteratedDeriv_zero, zero_add, iteratedDeriv_one] at this
    rwa [neg_neg]
  · have := (d 1 (by norm_num) x).neg
    rw [iteratedDeriv_one] at this; exact this
  · rw [abs_neg]; exact (hb 2 le_rfl (by norm_num) x).trans lm
  · rw [abs_neg]; exact (hb 3 (by norm_num) (by norm_num) x).trans lm
  · rw [abs_neg]; exact (hb 4 (by norm_num) le_rfl x).trans lm
  · rw [show -iteratedDeriv 4 L x - -iteratedDeriv 4 L y = -(iteratedDeriv 4 L x - iteratedDeriv 4 L y) by ring, abs_neg]
    exact (hl x y).trans (by gcongr)

/-- The stationary law of the sampler on the product target in dimension `n + 1`. -/
noncomputable abbrev rh (L : ℝ → ℝ) (n : ℕ) : Measure (Phase (Sp n)) := rho (LD L (lz1 L))

/-- The Metropolis acceptance probability. -/
noncomputable def ac (L s : ℝ → ℝ) (ℓ ϑ : ℝ) (n : ℕ) (z : Phase (Sp n)) : ℝ := min 1 (exp (-W L s ℓ ϑ n z))

/-- The expected squared jump of a coordinate per gradient, averaged over the coordinates. -/
noncomputable def esj (L s : ℝ → ℝ) (ℓ ϑ : ℝ) (n : ℕ) : ℝ :=
  (∫ z, jp s (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) (Kn ℓ ϑ n) z * ac L s ℓ ϑ n z ∂rh L n) / Kn ℓ ϑ n

theorem Kn_lim {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) :
    Tendsto (fun n => (Kn ℓ ϑ n : ℝ) / ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) atTop (𝓝 (ϑ / ℓ)) := by
  have a : Tendsto (fun n => (Kn ℓ ϑ n : ℝ) * hp ℓ n - ϑ) atTop (𝓝 0) := by
    have := (hp_lim ℓ).div_const 2
    rw [zero_div] at this
    refine squeeze_zero_norm (fun n => ?_) this
    exact Trajectory.floor_steps (hp_pos hℓ n) hϑ
  have b := (a.add_const ϑ).div_const ℓ
  rw [zero_add] at b
  refine b.congr fun n => ?_
  have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [sub_add_cancel, hp, rpow_neg D0.le]
  field_simp

set_option maxHeartbeats 1600000 in
theorem product {s s1 s2 s3 : ℝ → ℝ} (P : Pot L s s1 s2 s3 M) {ϑ : ℝ} (hϑ : 0 < ϑ) : ∃ G J : ℝ, 0 ≤ G ∧ 0 ≤ J ∧
    ∀ ℓ : ℝ, 0 < ℓ → ∀ v : NNReal, (v : ℝ) = ℓ ^ 4 * G →
      (∀ φ : BoundedContinuousFunction ℝ ℝ, Tendsto (fun n => ∫ z, φ (W L s ℓ ϑ n z) ∂rh L n) atTop
        (𝓝 (∫ w, φ w ∂gaussianReal (v / 2) v))) ∧
      Tendsto (fun n => ∫ z, ac L s ℓ ϑ n z ∂rh L n) atTop (𝓝 (2 * Tuning.Phi (-√(ℓ ^ 4 * G) / 2))) ∧
      Tendsto (fun n => (Kn ℓ ϑ n : ℝ) / ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) atTop (𝓝 (ϑ / ℓ)) ∧
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 / 4 : ℝ) * esj L s ℓ ϑ n) atTop
        (𝓝 (J * (2 * Tuning.Phi (-√(ℓ ^ 4 * G) / 2)) / (ϑ / ℓ))) := by
  obtain ⟨f, p, C, C0, mf, hf, hV⟩ := V_lim P hϑ.le
  obtain ⟨g, Cg, Cg0, mg, hg, hd⟩ := disp_lim P hϑ.le
  refine ⟨Var[f; mu L], ∫ z, g z ^ 2 ∂mu L, variance_nonneg _ _, integral_nonneg fun z => sq_nonneg _, fun ℓ hℓ v hv => ?_⟩
  have pr := prob P
  let Pr : Measure (ℕ → LeapMap.Z) := Measure.infinitePi fun _ => mu L
  let Y : ℕ → (ℕ → LeapMap.Z) → LeapMap.Z := fun i ω => ω i
  have hY : ∀ i, HasLaw (Y i) (mu L) Pr := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval_infinitePi _ i).map_eq⟩
  have hi : iIndepFun Y Pr := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
    change Pr.map id = _
    rw [Measure.map_id]
    change Measure.infinitePi (fun _ => mu L) = _
    congr 1; funext i; exact (hY i).map_eq.symm
  have hph := ph_law P hY hi
  have mW := W_meas P ℓ ϑ
  have T := W_law hY hi P hϑ C0 mf hf hV hℓ hv
  have mac : ∀ n, Measurable (ac L s ℓ ϑ n) := fun n => by have := mW n; unfold ac; fun_prop
  have ac0 : ∀ n z, 0 ≤ ac L s ℓ ϑ n z := fun n z => le_min zero_le_one (exp_pos _).le
  have ac1 : ∀ n z, |ac L s ℓ ϑ n z| ≤ 1 := fun n z => by rw [abs_of_nonneg (ac0 n z)]; exact min_le_left _ _
  -- the energy error
  have R1 : ∀ φ : BoundedContinuousFunction ℝ ℝ, Tendsto (fun n => ∫ z, φ (W L s ℓ ϑ n z) ∂rh L n) atTop
      (𝓝 (∫ w, φ w ∂gaussianReal (v / 2) v)) := fun φ => by
    have := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ T.forall_aemeasurable aemeasurable_id).mp T φ
    exact this.congr fun n => ((hph n).integral_comp (f := fun z => φ (W L s ℓ ϑ n z))
      (φ.continuous.measurable.comp (mW n)).aestronglyMeasurable)
  -- the acceptance rate
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = NNReal.sqrt v := ⟨_, rfl⟩
  have σ2 : σ ^ 2 = v := by rw [hσ]; exact NNReal.sq_sqrt v
  have σe : (σ : ℝ) = √(ℓ ^ 4 * Var[f; mu L]) := by rw [← hv, ← σ2]; push_cast; exact (sqrt_sq σ.2).symm
  have T' : TendstoInDistribution (fun n ω => W L s ℓ ϑ n (ph (X Y n ω))) atTop (id : ℝ → ℝ) (fun _ => Pr)
      (gaussianReal ((σ : ℝ) ^ 2 / 2) (σ ^ 2)) := by
    have : (σ : ℝ) ^ 2 = v := by rw [← σ2]; push_cast; rfl
    rw [this, σ2]; exact T
  have A := EnergyLaw.acceptance_tendsto T'
  have A2 : Tendsto (fun n => ∫ ω, ac L s ℓ ϑ n (ph (X Y n ω)) ∂Pr) atTop (𝓝 (2 * Tuning.Phi (-√(ℓ ^ 4 * Var[f; mu L]) / 2))) := by
    have B := (ENNReal.tendsto_toReal (by finiteness)).comp A
    rw [ENNReal.toReal_mul, σe] at B
    rw [Tuning.Phi, cdf_eq_real]
    refine B.congr fun n => ?_
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω => ac0 n _)
      ((mac n).comp_aemeasurable (hph n).aemeasurable).aestronglyMeasurable]
    rfl
  have R2 := A2.congr fun n => ((hph n).integral_comp (mac n).aestronglyMeasurable)
  refine ⟨R1, R2, Kn_lim hℓ hϑ, ?_⟩
  -- the squared jump
  have mj : ∀ n, Measurable (jp s (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) (Kn ℓ ϑ n) : Phase (Sp n) → ℝ) := fun n => jp_meas P _ _ n
  have Q := prod_lim (Pr := Pr) (Y := fun n ω => jp s (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) (Kn ℓ ϑ n) (ph (X Y n ω)))
    (a := fun n ω => ac L s ℓ ϑ n (ph (X Y n ω))) (B := (ϑ + 1) ^ 2)
    (fun n => (mj n).comp_aemeasurable (hph n).aemeasurable) (fun n => (mac n).comp_aemeasurable (hph n).aemeasurable)
    ((jp_bound hℓ hϑ).mono fun n h ω => h _) (fun n ω => ac1 n _) (jump_measure hY hi P hϑ Cg0 mg hg hd hℓ) A2
  have Q2 := Q.congr fun n => ((hph n).integral_comp (f := fun z => jp s (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) (Kn ℓ ϑ n) z * ac L s ℓ ϑ n z)
    ((mj n).mul (mac n)).aestronglyMeasurable)
  refine (Q2.div (Kn_lim hℓ hϑ) (by positivity)).congr fun n => ?_
  have D0 : (0 : ℝ) < ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by positivity
  simp only [esj, Pi.div_apply]
  rw [div_div_eq_mul_div, mul_comm (∫ z, _ ∂_), mul_div_assoc]

/-- **Acceptance on product targets**, for the sampler started in its stationary law, `h_⊥ = ℓ D^{-1/4}` and
`K = ⌊ϑ/h_⊥ + 1/2⌋`. `G` and `J` depend on `L` and `ϑ` only. -/
theorem product_target (hL : ContDiff ℝ 4 L) (hb : ∀ k, 2 ≤ k → k ≤ 4 → ∀ x, |iteratedDeriv k L x| ≤ M)
    (hl : ∀ x y, |iteratedDeriv 4 L x - iteratedDeriv 4 L y| ≤ M * |x - y|) (int : Integrable fun x => exp (-L x))
    {ϑ : ℝ} (hϑ : 0 < ϑ) : ∃ G J : ℝ, 0 ≤ G ∧ 0 ≤ J ∧ ∀ ℓ : ℝ, 0 < ℓ → ∀ v : NNReal, (v : ℝ) = ℓ ^ 4 * G →
      (∀ φ : BoundedContinuousFunction ℝ ℝ, Tendsto (fun n => ∫ z, φ (W L (fun x => -deriv L x) ℓ ϑ n z) ∂rh L n) atTop
        (𝓝 (∫ w, φ w ∂gaussianReal (v / 2) v))) ∧
      Tendsto (fun n => ∫ z, ac L (fun x => -deriv L x) ℓ ϑ n z ∂rh L n) atTop (𝓝 (2 * Tuning.Phi (-√(ℓ ^ 4 * G) / 2))) ∧
      Tendsto (fun n => (Kn ℓ ϑ n : ℝ) / ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) atTop (𝓝 (ϑ / ℓ)) ∧
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 / 4 : ℝ) * esj L (fun x => -deriv L x) ℓ ϑ n) atTop
        (𝓝 (J * (2 * Tuning.Phi (-√(ℓ ^ 4 * G) / 2)) / (ϑ / ℓ))) :=
  product (pot hL hb hl int) hϑ

/-- The limit efficiency is largest at one acceptance rate, for every `G > 0` and `ϑ`; the maximizer is unique if `J > 0`. -/
theorem best_acceptance : ∃ w, 0 < w ∧ Tuning.Phi (-w / 2) = w * Tuning.phi (w / 2) ∧
    ∀ G J ϑ : ℝ, 0 < G → 0 ≤ J → 0 < ϑ → ∃ ℓs, 0 < ℓs ∧ √(ℓs ^ 4 * G) = w ∧ ∀ ℓ, 0 < ℓ →
      J * (2 * Tuning.Phi (-√(ℓ ^ 4 * G) / 2)) / (ϑ / ℓ) ≤ J * (2 * Tuning.Phi (-√(ℓs ^ 4 * G) / 2)) / (ϑ / ℓs) ∧
      (0 < J → ℓ ≠ ℓs → J * (2 * Tuning.Phi (-√(ℓ ^ 4 * G) / 2)) / (ϑ / ℓ) < J * (2 * Tuning.Phi (-√(ℓs ^ 4 * G) / 2)) / (ϑ / ℓs)) := by
  obtain ⟨w, w0, hw, H⟩ := Tuning.optimal_tuning
  refine ⟨w, w0, hw, fun G J ϑ hG hJ hϑ => ?_⟩
  obtain ⟨ℓs, hs⟩ : ∃ x, x = √√(w ^ 2 / G) := ⟨_, rfl⟩
  have s0 : 0 < ℓs := by rw [hs]; positivity
  have s4 : ℓs ^ 4 = w ^ 2 / G := by
    rw [hs, show ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 from fun x => by ring, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  have hc : cos π < 1 := by rw [cos_pi]; norm_num
  have e : ∀ ℓ : ℝ, 0 < ℓ → J * (2 * Tuning.Phi (-√(ℓ ^ 4 * G) / 2)) / (ϑ / ℓ) = J * (π / (4 * ϑ)) * Tuning.eff G π ℓ := fun ℓ h => by
    have := pi_pos
    rw [Tuning.eff, cos_pi]; field_simp; ring
  have eqs := (H G π ℓs hG pi_pos hc s0).2.mpr s4
  refine ⟨ℓs, s0, by rw [s4, div_mul_cancel₀ _ hG.ne', sqrt_sq w0.le], fun ℓ h => ?_⟩
  rw [e ℓ h, e ℓs s0, eqs]
  obtain ⟨a, b⟩ := H G π ℓ hG pi_pos hc h
  have := pi_pos
  refine ⟨by gcongr, fun J0 hne => ?_⟩
  have ne : Tuning.eff G π ℓ ≠ 2 * (2 * Tuning.Phi (-w / 2)) * √w * (1 - cos π) / (π * √√G) := fun q => hne (by
    have := b.mp q
    rw [← s4] at this
    exact (pow_left_inj₀ h.le s0.le (by norm_num)).mp this)
  exact mul_lt_mul_of_pos_left (lt_of_le_of_ne a ne) (by positivity)

end RTS.ProductTarget
