import RTS.Concentration.GeneralCovariance.CycleMomentsUniform
import RTS.Concentration.GeneralCovariance.CovMeans
import RTS.Concentration.UniformStep.UniformConcentration

/-!
# The joint limit `D → ∞`, `h → 0` for noise with a general covariance and for full refreshes (`cor:joint`, `ass:C`)

The bounds of `StepUMain.moments` and `StepUCycle.refreshed` have constants that do not depend on the step `h`. So for
`D ≥ h⁻²` the distance to the unit orbit `(1, 0)` is `O(h)` in `L^p` (`jointK`, `refreshed_joint`), and along every sequence
with `h → 0` and `D → ∞` it tends to zero in `L^p` (`joint_limitK`, `refreshed_limit`). `mid_lp` gives the same bounds for
the scalars at the midpoints of the steps, and `dev_le` is Markov's inequality for a fixed deviation. -/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.StepUJoint

open Sampler NoisyStep StepMoments StepDrift DstarState DstarJoint CoordDrift CoordPath CoordCycleChain
open CoordNoise (Nrm)

/-! ### Elementary bounds -/

theorem joint_aux {h d C p : ℝ} (h0 : 0 < h) (d0 : 0 < d) (C0 : 0 ≤ C) (hp : 0 < p) (hD : 1 / h ^ 2 ≤ d ^ 2) :
    C * (h + 1 / d) ^ p ≤ C * 2 ^ p * h ^ p := by
  have a : 1 / d ≤ h := by
    rw [div_le_iff₀ (by positivity)] at hD
    rw [div_le_iff₀ d0]
    by_contra c
    have c1 : (h * d) ^ 2 < 1 := by
      have : 0 < h * d := by positivity
      nlinarith [not_le.mp c]
    nlinarith
  rw [mul_assoc, ← mul_rpow (by norm_num) h0.le]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (by linarith) hp.le) C0

theorem lim_aux {h d : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (hd : Tendsto d atTop atTop) (C : ℝ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n => ENNReal.ofReal (C * (h n + 1 / d n) ^ p)) atTop (𝓝 0) := by
  have a : Tendsto (fun n => h n + 1 / d n) atTop (𝓝 0) := by
    simpa using hh.add (tendsto_const_nhds.div_atTop hd (a := (1 : ℝ)))
  have b := (a.rpow_const (.inr hp.le) (p := p)).const_mul C
  rw [zero_rpow hp.ne', mul_zero] at b
  have l2 := ENNReal.tendsto_ofReal b
  rwa [ENNReal.ofReal_zero] at l2

/-- Markov's inequality for a fixed deviation. -/
theorem dev_le {S : Type*} [MeasurableSpace S] {μ : Measure S} {f : S → ℝ} (mf : Measurable f) (f0 : ∀ s, 0 ≤ f s)
    {p x η : ℝ} (hp : 0 < p) (hη : 0 < η) (H : ∫⁻ s, ENNReal.ofReal (f s ^ p) ∂μ ≤ ENNReal.ofReal x) :
    μ {s | η ≤ f s} ≤ ENNReal.ofReal (x / η ^ p) := by
  have e0 : 0 < η ^ p := rpow_pos_of_pos hη p
  have m := mul_meas_ge_le_lintegral₀ (μ := μ) ((mf.pow_const p).ennreal_ofReal.aemeasurable) (ENNReal.ofReal (η ^ p))
  have sub : {s | η ≤ f s} ⊆ {s | ENNReal.ofReal (η ^ p) ≤ ENNReal.ofReal (f s ^ p)} := fun s hs =>
    ENNReal.ofReal_le_ofReal (rpow_le_rpow hη.le hs hp.le)
  have k := (mul_le_mul_right (measure_mono sub (μ := μ)) (ENNReal.ofReal (η ^ p))).trans (m.trans H)
  rw [ENNReal.ofReal_div_of_pos e0, ENNReal.le_div_iff_mul_le (.inl (by simpa using e0)) (.inl ENNReal.ofReal_ne_top), mul_comm]
  exact k

section mid
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scalars at the midpoint of a step are at most twice as far from `(r + h²/4, h/2)` as the scalars at its start from
`(r, 0)`. -/
theorem mid_rad {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (r : ℝ) (s : E × Dir E) :
    √(((CoordConcentration.mobs h s).1 - (r + h ^ 2 / 4)) ^ 2 + ((CoordConcentration.mobs h s).2 - h / 2) ^ 2) ≤
      2 * rad r (obs s) := by
  have e1 : (CoordConcentration.mobs h s).1 = (obs s).1 + h * (obs s).2 + h ^ 2 / 4 := by
    rw [CoordConcentration.mobs, StepNoise.norm_mid_sq, LyapunovStep.rr]
  have e2 : (CoordConcentration.mobs h s).2 = (obs s).2 + h / 2 := by
    rw [CoordConcentration.mobs, mid, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, unit_dir]; simp [obs]
  refine sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (rad_nonneg _ _), ?_⟩
  rw [e1, e2, mul_pow, rad_sq]
  generalize obs s = z
  nlinarith [sq_nonneg ((z.1 - r) - h * z.2), mul_nonneg h0 h0, mul_le_one₀ h1 h0 h1, sq_nonneg (z.1 - r), sq_nonneg z.2,
    mul_le_mul_of_nonneg_right (mul_le_one₀ h1 h0 h1) (sq_nonneg z.2)]

/-- An `L^p` bound at the start of a step gives one at its midpoint. -/
theorem mid_lp [MeasurableSpace E] {μ : Measure (E × Dir E)} {h r p x : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hp : 0 < p) (x0 : 0 ≤ x)
    (H : ∫⁻ s, ENNReal.ofReal (rad r (obs s) ^ p) ∂μ ≤ ENNReal.ofReal x) :
    ∫⁻ s, ENNReal.ofReal (√(((CoordConcentration.mobs h s).1 - (r + h ^ 2 / 4)) ^ 2 +
      ((CoordConcentration.mobs h s).2 - h / 2) ^ 2) ^ p) ∂μ ≤ ENNReal.ofReal (2 ^ p * x) := by
  have two : (0 : ℝ) ≤ 2 ^ p := by positivity
  calc _ ≤ ∫⁻ s, ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (rad r (obs s) ^ p) ∂μ := by
        refine lintegral_mono fun s => ?_
        rw [← ENNReal.ofReal_mul two, ← mul_rpow (by norm_num) (rad_nonneg _ _)]
        exact ENNReal.ofReal_le_ofReal (rpow_le_rpow (sqrt_nonneg _) (mid_rad h0 h1 r s) hp.le)
    _ = ENNReal.ofReal (2 ^ p) * ∫⁻ s, ENNReal.ofReal (rad r (obs s) ^ p) ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 ^ p) * ENNReal.ofReal x := by gcongr
    _ = _ := (ENNReal.ofReal_mul two).symm

end mid

/-! ### Without full refreshes -/

/-- **`cor:joint` for noise `K ζ`.** For `D ≥ D₀` and `D ≥ h⁻²` the distance to the unit orbit is `O(h)` in `L^p`. -/
theorem jointK {γn Γ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) : ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ c : ℝ, ∃ D₀ : ℝ,
    ∀ p : ℝ, 0 < p → ∃ C, 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Nrm K c → h ≤ h₀ →
      max D₀ (1 / h ^ 2) ≤ d ^ 2 → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stat (stepK h σ d κ ν K) (NL E) μ →
        ∫⁻ s, ENNReal.ofReal (rad 1 (obs s) ^ p) ∂μ ≤ ENNReal.ofReal (C * h ^ p) := by
  obtain ⟨h₀, C₀, Rs, h00, h01, -, -, H⟩ := StepUMain.moments hγ hΓ
  refine ⟨h₀, h00, h01, fun c => ?_⟩
  obtain ⟨D₀, -, H⟩ := H c
  refine ⟨D₀, fun p hp => ?_⟩
  obtain ⟨C, C0, H⟩ := H p hp
  refine ⟨C * 2 ^ p, by positivity, ?_⟩
  intro E _ _ _ _ _ K h σ d κ ν P hK hh hD μ hμ St
  exact (H E K h σ d κ ν P hK hh ((le_max_left _ _).trans hD) μ hμ St).2.trans
    (ENNReal.ofReal_le_ofReal (joint_aux P.par.h0 P.dpos C0 hp ((le_max_right _ _).trans hD)))

/-- **The joint limit for noise `K ζ`**, along every sequence with `h → 0`, `D → ∞` and `|K|² ≤ c`. -/
theorem joint_limitK {γn Γ c : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℝ (E n)] [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
    {K : ∀ n, E n →L[ℝ] E n} {h σ d κ ν : ℕ → ℝ} (P : ∀ n, Reg (E n) γn Γ (h n) (σ n) (d n) (κ n) (ν n))
    (hK : ∀ n, Nrm (K n) c) (hh : Tendsto h atTop (𝓝 0)) (hd : Tendsto d atTop atTop) {μ : ∀ n, Measure (E n × Dir (E n))}
    (S : ∀ n, IsProbabilityMeasure (μ n) ∧ Stat (stepK (h n) (σ n) (d n) (κ n) (ν n) (K n)) (NL (E n)) (μ n)) {p : ℝ}
    (hp : 0 < p) : Tendsto (fun n => ∫⁻ s, ENNReal.ofReal (rad 1 (obs s) ^ p) ∂μ n) atTop (𝓝 0) := by
  obtain ⟨h₀, C₀, Rs, h00, h01, -, -, H⟩ := StepUMain.moments hγ hΓ
  obtain ⟨D₀, -, H⟩ := H c
  obtain ⟨C, C0, H⟩ := H p hp
  have d2 : Tendsto (fun n => d n ^ 2) atTop atTop := (tendsto_pow_atTop (by norm_num)).comp hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (lim_aux hh hd C hp) (.of_forall fun _ => zero_le) ?_
  filter_upwards [hh.eventually (gt_mem_nhds h00), d2.eventually_ge_atTop D₀] with n a b
  exact (H (E n) (K n) _ _ _ _ _ (P n) (hK n) a.le b (μ n) (S n).1 (S n).2).2

/-! ### With full refreshes -/

/-- **`cor:joint` for full refreshes.** For `D ≥ D₀` and `D ≥ h⁻²` the ends of the trajectories and the scalars at every step
after a refresh are within `O(h)` of the unit orbit in `L^p`. -/
theorem refreshed_joint {γn a : ℝ} (hγ : 0 < γn) (ha : 0 < a) : ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ c : ℝ, ∃ D₀ : ℝ,
    ∀ p : ℝ, 0 < p → ∃ C, 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (K : E →L[ℝ] E) (h σ d κ : ℝ), Par E h σ 0 d κ 0 → σ ^ 2 * h = 2 * γn → Nrm K c →
      h ≤ h₀ → max D₀ (1 / h ^ 2) ≤ d ^ 2 → ∀ (A : Type) [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
      (k : A → ℕ), (∀ i, a ≤ k i * h) → ∀ (Λ : Measure A) [IsProbabilityMeasure Λ] (μ : Measure E), IsProbabilityMeasure μ →
      Stat (cycK h σ d κ K k) (cycN Λ E) μ →
        ∫⁻ X, ENNReal.ofReal (|‖X‖ ^ 2 - 1| ^ p) ∂μ ≤ ENNReal.ofReal (C * h ^ p) ∧
        ∀ j : ℕ, ∫⁻ s, ENNReal.ofReal (rad 1 (obs s) ^ p) ∂((law (stepK h σ d κ 0 K) (NL E))^[j] (μ.prod (unif E))) ≤
          ENNReal.ofReal (C * h ^ p) := by
  obtain ⟨h₀, C₀, Rs, h00, h01, -, -, H⟩ := StepUCycle.refreshed hγ ha
  refine ⟨h₀, h00, h01, fun c => ?_⟩
  obtain ⟨D₀, -, H⟩ := H c
  refine ⟨D₀, fun p hp => ?_⟩
  obtain ⟨C, C0, H⟩ := H p hp
  refine ⟨C * 2 ^ p, by positivity, ?_⟩
  intro E _ _ _ _ _ K h σ d κ P hs hK hh hD A _ _ _ k hk Λ _ μ hμ St
  have R : Reg E γn 0 h σ d κ 0 := ⟨by simpa using P, hs, by simp⟩
  have key := ENNReal.ofReal_le_ofReal (joint_aux P.h0 R.dpos C0 hp ((le_max_right _ _).trans hD))
  obtain ⟨H1, H2⟩ := H E K h σ d κ P hs hK hh ((le_max_left _ _).trans hD) A k hk Λ μ hμ St
  exact ⟨H1.2.trans key, fun j => (H2 j).2.trans key⟩

/-- **The joint limit with full refreshes**, along every sequence with `h → 0`, `D → ∞` and `|K|² ≤ c`. The laws of the
number of steps may change along the sequence as long as the orbital times are at least `a`, and so may the step `j` at which
the scalars are observed. -/
theorem refreshed_limit {γn a c : ℝ} (hγ : 0 < γn) (ha : 0 < a) (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℝ (E n)] [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
    {K : ∀ n, E n →L[ℝ] E n} {h σ d κ : ℕ → ℝ} (P : ∀ n, Par (E n) (h n) (σ n) 0 (d n) (κ n) 0)
    (hs : ∀ n, σ n ^ 2 * h n = 2 * γn) (hK : ∀ n, Nrm (K n) c) (hh : Tendsto h atTop (𝓝 0)) (hd : Tendsto d atTop atTop)
    (A : ℕ → Type) [∀ n, Countable (A n)] [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSingletonClass (A n)]
    {k : ∀ n, A n → ℕ} (hk : ∀ n i, a ≤ k n i * h n) {Λ : ∀ n, Measure (A n)} [∀ n, IsProbabilityMeasure (Λ n)]
    {μ : ∀ n, Measure (E n)} (S : ∀ n, IsProbabilityMeasure (μ n) ∧
      Stat (cycK (h n) (σ n) (d n) (κ n) (K n) (k n)) (cycN (Λ n) (E n)) (μ n)) (j : ℕ → ℕ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n => ∫⁻ X, ENNReal.ofReal (|‖X‖ ^ 2 - 1| ^ p) ∂μ n) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫⁻ s, ENNReal.ofReal (rad 1 (obs s) ^ p)
      ∂((law (stepK (h n) (σ n) (d n) (κ n) 0 (K n)) (NL (E n)))^[j n] ((μ n).prod (unif (E n))))) atTop (𝓝 0) := by
  obtain ⟨h₀, C₀, Rs, h00, h01, -, -, H⟩ := StepUCycle.refreshed hγ ha
  obtain ⟨D₀, -, H⟩ := H c
  obtain ⟨C, C0, H⟩ := H p hp
  have d2 : Tendsto (fun n => d n ^ 2) atTop atTop := (tendsto_pow_atTop (by norm_num)).comp hd
  have ev : ∀ᶠ n in atTop, h n ≤ h₀ ∧ D₀ ≤ d n ^ 2 := by
    filter_upwards [hh.eventually (gt_mem_nhds h00), d2.eventually_ge_atTop D₀] with n a b using ⟨a.le, b⟩
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (lim_aux hh hd C hp) (.of_forall fun _ => zero_le) ?_
    filter_upwards [ev] with n b
    exact (H (E n) (K n) _ _ _ _ (P n) (hs n) (hK n) b.1 b.2 (A n) (k n) (hk n) (Λ n) (μ n) (S n).1 (S n).2).1.2
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (lim_aux hh hd C hp) (.of_forall fun _ => zero_le) ?_
    filter_upwards [ev] with n b
    exact ((H (E n) (K n) _ _ _ _ (P n) (hs n) (hK n) b.1 b.2 (A n) (k n) (hk n) (Λ n) (μ n) (S n).1 (S n).2).2 (j n)).2

end RTS.StepUJoint
