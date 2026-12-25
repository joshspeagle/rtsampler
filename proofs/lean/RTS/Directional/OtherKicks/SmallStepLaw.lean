import RTS.Accuracy.LowFriction.SquaredDistanceMixing
import RTS.Basics.LinearChains.StationaryChainLimits
import RTS.Directional.OtherKicks.SmallStepEnergy

/-!
# Exactly one stationary law at small steps (paper on the thermostat: `sec:relation`, online appendix: `sec:s-skewed`)

The target is `N(m, H⁻¹)`, and `flow H γ` is the linear dynamics with friction, `x' = v` and `v' = -γ v - H x`. One step of a sampler moves the
difference `w` of two states that use the same draws to `w + h flow w`, up to a vector of length `K (h² + φ) |w|`. The number `φ ≤ 1` depends on
the draws, and its mean is of the order `h²`.

* `energy_mean`: for small steps a step lowers the mean energy of the difference by the factor `1 - δ h / 6`.
* `one_law`: **for all small steps the sampler has exactly one stationary law, and its second moments are finite.**
-/

open MeasureTheory Measure ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.OtherKicks

open CoordPath (Stat)
open RandomStep (rk rk_apply lint_rk)
open RateTransport (twin twin_meas)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : E →L[ℝ] E} {γ δ a : ℝ}

/-- An upper bound for a mean in terms of an integrable upper bound of the integrand. -/
theorem lint_le {Ω : Type*} [MeasurableSpace Ω] {N : Measure Ω} {f U : Ω → ℝ} {R : ℝ} (f0 : ∀ ω, 0 ≤ f ω) (le : ∀ ω, f ω ≤ U ω)
    (iU : Integrable U N) (hR : ∫ ω, U ω ∂N ≤ R) : ∫⁻ ω, ENNReal.ofReal (f ω) ∂N ≤ ENNReal.ofReal R :=
  (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (le ω)).trans (by
    rw [← ofReal_integral_eq_lintegral_ofReal iU (.of_forall fun ω => (f0 ω).trans (le ω))]
    exact ENNReal.ofReal_le_ofReal hR)

/-- The kernel of a random map acts on laws as the map acts on independent states and draws. -/
theorem rk_comp {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {N : Measure Ω} [IsProbabilityMeasure N] {F : Z × Ω → Z}
    (mF : Measurable F) (μ : Measure Z) [SFinite μ] : rk N F ∘ₘ μ = (μ.prod N).map F := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.map_apply mF hs, Measure.prod_apply (mF hs)]
  refine lintegral_congr fun z => ?_
  have m : Measurable fun o => F (z, o) := mF.comp measurable_prodMk_left
  rw [rk_apply mF, Measure.map_apply m hs]
  rfl

section chain

variable {Ω : Type*} [MeasurableSpace Ω] {N : Measure Ω} [IsProbabilityMeasure N]

/-- **The mean energy after a small step.** -/
theorem energy_mean (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (a0 : 0 < a) (a1 : a ≤ 1) (coer : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (δ0 : 0 < δ) (δa : δ ≤ a)
    (hγ : 0 ≤ γ) (δγ : δ * (2 * a + γ ^ 2) ≤ 2 * a * γ) {φ : ℝ → Ω → ℝ} {K h₀ : ℝ} (hh : 0 < h₀) (K0 : 0 ≤ K)
    (φ01 : ∀ h ω, 0 ≤ φ h ω ∧ φ h ω ≤ 1) (iφ : ∀ h, Integrable (φ h) N) (mφ : ∀ h, 0 < h → h ≤ h₀ → ∫ ω, φ h ω ∂N ≤ K * h ^ 2) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ h₁ ≤ h₀ ∧ h₁ * δ ≤ 6 ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ w : E × E, ∃ U : Ω → ℝ, Integrable U N ∧
      ∫ ω, U ω ∂N ≤ (1 - δ / 6 * h) * energy H δ w ∧
      ∀ ω e, ‖e - (w + h • flow H γ w)‖ ≤ K * (h ^ 2 + φ h ω) * ‖w‖ → energy H δ e ≤ U ω := by
  obtain ⟨C, hC⟩ : ∃ C, C = ‖H‖ + 1 + δ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 1 + γ + ‖H‖ := ⟨_, rfl⟩
  have C0 : 0 < C := by rw [hC]; positivity
  have g0 : 0 < g := by rw [hg]; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = C * ((2 + 4 * K) * K * (1 + K) + 2 * g ^ 2) * (2 / a) := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; positivity
  refine ⟨min h₀ (min 1 (δ / (6 * L))), by positivity, min_le_left _ _, ?_, fun h h0 hh₁ w => ?_⟩
  · have b : min h₀ (min 1 (δ / (6 * L))) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have := mul_le_mul_of_nonneg_right b δ0.le
    linarith
  have b0 : h ≤ h₀ := hh₁.trans (min_le_left _ _)
  have b1 : h ≤ 1 := hh₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have b2 : h * (6 * L) ≤ δ := by
    have := hh₁.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨V, hV⟩ : ∃ V, V = energy H δ w := ⟨_, rfl⟩
  have low : a / 2 * ‖w‖ ^ 2 ≤ V := by rw [hV]; exact energy_low a0 a1 coer δ0.le δa w
  have h2 : h ^ 2 ≤ 1 := by nlinarith
  refine ⟨fun ω => ((1 - δ / 3 * h) * V + C * ((2 + 4 * K) * K * h ^ 2 + 2 * (h * g) ^ 2) * ‖w‖ ^ 2) + C * ((2 + 4 * K) * K) * ‖w‖ ^ 2 * φ h ω,
    (integrable_const _).add ((iφ h).const_mul _), ?_, fun ω e he => ?_⟩
  · rw [integral_add (integrable_const _) ((iφ h).const_mul _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    rw [← hV]
    have W : ‖w‖ ^ 2 ≤ 2 / a * V := by rw [div_mul_eq_mul_div, le_div_iff₀ a0]; linarith
    have s1 : C * ((2 + 4 * K) * K) * ‖w‖ ^ 2 * ∫ ω, φ h ω ∂N ≤ C * ((2 + 4 * K) * K) * ‖w‖ ^ 2 * (K * h ^ 2) :=
      mul_le_mul_of_nonneg_left (mφ h h0 b0) (by positivity)
    have s2 : C * ((2 + 4 * K) * K * (1 + K) + 2 * g ^ 2) * h ^ 2 * ‖w‖ ^ 2 ≤
        C * ((2 + 4 * K) * K * (1 + K) + 2 * g ^ 2) * h ^ 2 * (2 / a * V) := mul_le_mul_of_nonneg_left W (by positivity)
    have s3 : C * ((2 + 4 * K) * K * (1 + K) + 2 * g ^ 2) * h ^ 2 * (2 / a * V) = L * h * (h * V) := by rw [hL]; ring
    have V0 : 0 ≤ V := (by positivity : (0 : ℝ) ≤ a / 2 * ‖w‖ ^ 2).trans low
    have s4 : L * h * (h * V) ≤ δ / 6 * (h * V) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [s3] at s2
    have s5 : C * ((2 + 4 * K) * K * h ^ 2 + 2 * (h * g) ^ 2) * ‖w‖ ^ 2 + C * ((2 + 4 * K) * K) * ‖w‖ ^ 2 * (K * h ^ 2) =
        C * ((2 + 4 * K) * K * (1 + K) + 2 * g ^ 2) * h ^ 2 * ‖w‖ ^ 2 := by ring
    linarith
  · obtain ⟨p0, p1⟩ := φ01 h ω
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = K * (h ^ 2 + φ h ω) := ⟨_, rfl⟩
    rw [← hρ] at he
    have ρ0 : 0 ≤ ρ := by rw [hρ]; positivity
    have ρ1 : ρ ≤ 2 * K := by rw [hρ]; nlinarith
    have s := energy_step a0 a1 coer δ0.le δa sym hγ δγ h0.le ρ0 he
    rw [← hC, ← hg, ← hV] at s
    have t : 2 * ρ + 2 * ρ ^ 2 ≤ (2 + 4 * K) * ρ := by nlinarith
    have t' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t C0.le) (sq_nonneg ‖w‖)
    refine s.trans ?_
    have r : C * ((2 + 4 * K) * ρ) * ‖w‖ ^ 2 = C * ((2 + 4 * K) * K * h ^ 2) * ‖w‖ ^ 2 + C * ((2 + 4 * K) * K) * ‖w‖ ^ 2 * φ h ω := by rw [hρ]; ring
    rw [r] at t'
    linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Exactly one stationary law at small steps.** The matrix `H` is symmetric and positive definite, and `γ > 0`. The difference `w` of two states that
use the same draws `ω` moves to `w + h flow w` up to a vector of length `K (h² + φ h ω) |w|`, where `0 ≤ φ ≤ 1` has a mean of at most `K h²`. A step from
one state `z₀` has finite second moments. Then for all small `h` there is exactly one stationary law, and its second moments are finite. -/
theorem one_law (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (a0 : 0 < a) (coer : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (hγ : 0 < γ) {φ : ℝ → Ω → ℝ} {K h₀ : ℝ}
    (hh : 0 < h₀) (K0 : 0 ≤ K) (φ01 : ∀ h ω, 0 ≤ φ h ω ∧ φ h ω ≤ 1) (iφ : ∀ h, Integrable (φ h) N)
    (mφ : ∀ h, 0 < h → h ≤ h₀ → ∫ ω, φ h ω ∂N ≤ K * h ^ 2) {Φ : ℝ → (E × E) × Ω → E × E} (mΦ : ∀ h, 0 < h → h ≤ h₀ → Measurable (Φ h))
    (near : ∀ h, 0 < h → h ≤ h₀ → ∀ z z' ω,
      ‖Φ h (z, ω) - Φ h (z', ω) - ((z - z') + h • flow H γ (z - z'))‖ ≤ K * (h ^ 2 + φ h ω) * ‖z - z'‖)
    (z₀ : E × E) (noise : ∀ h, 0 < h → h ≤ h₀ → MemLp (fun ω => Φ h (z₀, ω)) 2 N) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ → ∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧ Stat (Φ h) N μ ∧ MemLp (fun z => z) 2 μ ∧
      ∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Stat (Φ h) N μ' → μ' = μ := by
  obtain ⟨b, b0, b1, coer'⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ x, b * ‖x‖ ^ 2 ≤ ⟪H x, x⟫ :=
    ⟨min a 1, by positivity, min_le_right _ _, fun x => (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (coer x)⟩
  obtain ⟨δ, δ0, δb, δγ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ b ∧ δ * (2 * b + γ ^ 2) ≤ 2 * b * γ := by
    refine ⟨min b (2 * b * γ / (2 * b + γ ^ 2)), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ 2 * b * γ / (2 * b + γ ^ 2) * (2 * b + γ ^ 2) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = _ := by field_simp
  obtain ⟨h₁, p1, p2, p3, step⟩ := energy_mean (N := N) sym b0 b1 coer' δ0 δb hγ.le δγ hh K0 φ01 iφ mφ
  refine ⟨h₁, p1, fun h h0 hh₁ => ?_⟩
  have h₀' := hh₁.trans p2
  have low : ∀ w : E × E, b / 2 * ‖w‖ ^ 2 ≤ energy H δ w := energy_low b0 b1 coer' δ0.le δb
  have V0 : ∀ w : E × E, 0 ≤ energy H δ w := fun w => (by positivity : (0 : ℝ) ≤ b / 2 * ‖w‖ ^ 2).trans (low w)
  have cV : Continuous (energy H δ : E × E → ℝ) := by unfold energy; fun_prop
  have sq : ExplMix.Sq (energy H δ : E × E → ℝ) (2 / b) := {
    cV := cV
    V0 := V0
    two := fun u w => by
      have y := energy_young sym V0 one_pos u (-w)
      have n : energy H δ (-w) = energy H δ w := by simp [energy]
      rw [n, ← sub_eq_add_neg] at y
      linarith
    A0 := by positivity
    low := fun w => by rw [div_mul_eq_mul_div, le_div_iff₀ b0]; linarith [low w] }
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = δ / 12 * h := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θ1 : θ ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hh₁ δ0.le
    rw [hθ]; linarith
  have eθ : 1 - δ / 6 * h = 1 - 2 * θ := by rw [hθ]; ring
  have cont : ∀ ω, Continuous fun z => Φ h (z, ω) := fun ω => by
    refine LipschitzWith.continuous (K := ⟨1 + h * (1 + γ + ‖H‖) + K * (h ^ 2 + φ h ω), by have := (φ01 h ω).1; positivity⟩)
      (LipschitzWith.of_dist_le_mul fun z z' => ?_)
    rw [dist_eq_norm, dist_eq_norm]
    have n := near h h0 h₀' z z' ω
    have f := mul_le_mul_of_nonneg_left (flow_norm_le (H := H) hγ.le (z - z')) h0.le
    calc ‖Φ h (z, ω) - Φ h (z', ω)‖ = ‖(Φ h (z, ω) - Φ h (z', ω) - ((z - z') + h • flow H γ (z - z'))) + ((z - z') + h • flow H γ (z - z'))‖ := by
          rw [sub_add_cancel]
      _ ≤ K * (h ^ 2 + φ h ω) * ‖z - z'‖ + (‖z - z'‖ + ‖h • flow H γ (z - z')‖) := (norm_add_le _ _).trans (add_le_add n (norm_add_le _ _))
      _ ≤ K * (h ^ 2 + φ h ω) * ‖z - z'‖ + (‖z - z'‖ + h * ((1 + γ + ‖H‖) * ‖z - z'‖)) := by
          rw [norm_smul, Real.norm_of_nonneg h0.le]; linarith
      _ = (1 + h * (1 + γ + ‖H‖) + K * (h ^ 2 + φ h ω)) * ‖z - z'‖ := by ring
  obtain ⟨C, hC⟩ : ∃ C, C = ‖H‖ + 1 + δ := ⟨_, rfl⟩
  have C0 : 0 < C := by rw [hC]; positivity
  have i2 : Integrable (fun ω => ‖Φ h (z₀, ω) - z₀‖ ^ 2) N := by
    have m : MemLp (fun ω => Φ h (z₀, ω) - z₀) 2 N := (noise h h0 h₀').sub (memLp_const z₀)
    exact m.integrable_norm_pow two_ne_zero
  have D0 : 0 ≤ (1 + 1 / θ) * (C * ∫ ω, ‖Φ h (z₀, ω) - z₀‖ ^ 2 ∂N) := by
    have : 0 ≤ ∫ ω, ‖Φ h (z₀, ω) - z₀‖ ^ 2 ∂N := integral_nonneg fun _ => sq_nonneg _
    positivity
  have mV1 : Measurable fun w : E × E => ENNReal.ofReal (energy H δ (w - z₀)) :=
    (cV.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  have mV2 : Measurable fun q : (E × E) × (E × E) => ENNReal.ofReal (energy H δ (q.1 - q.2)) :=
    (cV.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal
  -- the mean energy of the distance from `z₀`
  have dr : ∀ z, ∫⁻ w, ENNReal.ofReal (energy H δ (w - z₀)) ∂rk N (Φ h) z ≤
      ENNReal.ofReal ((1 - θ) * energy H δ (z - z₀) + (1 + 1 / θ) * (C * ∫ ω, ‖Φ h (z₀, ω) - z₀‖ ^ 2 ∂N)) := fun z => by
    rw [lint_rk (mΦ h h0 h₀') mV1]
    obtain ⟨U, iU, mU, hU⟩ := step h h0 hh₁ (z - z₀)
    refine lint_le (fun ω => V0 _) (U := fun ω => (1 + θ) * U ω + (1 + 1 / θ) * (C * ‖Φ h (z₀, ω) - z₀‖ ^ 2)) (fun ω => ?_)
      ((iU.const_mul _).add ((i2.const_mul _).const_mul _)) ?_
    · have e : Φ h (z, ω) - z₀ = (Φ h (z, ω) - Φ h (z₀, ω)) + (Φ h (z₀, ω) - z₀) := by abel
      rw [e]
      refine (energy_young sym V0 θ0 _ _).trans (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_left (hU ω _ (near h h0 h₀' z z₀ ω)) (by positivity)
      · exact mul_le_mul_of_nonneg_left ((energy_le δ0.le _).trans_eq (by rw [hC])) (by positivity)
    · rw [integral_add (iU.const_mul _) ((i2.const_mul _).const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
      rw [eθ] at mU
      have v := V0 (z - z₀)
      have := mul_le_mul_of_nonneg_left mU (by positivity : 0 ≤ 1 + θ)
      have q : (1 + θ) * ((1 - 2 * θ) * energy H δ (z - z₀)) ≤ (1 - θ) * energy H δ (z - z₀) := by nlinarith [mul_nonneg (sq_nonneg θ) v]
      linarith
  -- the mean energy of the distance of two copies
  have G2 : ∀ p : (E × E) × (E × E), ∫⁻ q, ENNReal.ofReal (energy H δ (q.1 - q.2)) ∂rk N (twin (Φ h)) p ≤
      ENNReal.ofReal (1 - θ) * ENNReal.ofReal (energy H δ (p.1 - p.2)) := fun p => by
    rw [lint_rk (twin_meas (mΦ h h0 h₀')) mV2, ← ENNReal.ofReal_mul (by linarith)]
    obtain ⟨U, iU, mU, hU⟩ := step h h0 hh₁ (p.1 - p.2)
    refine lint_le (fun ω => V0 _) (fun ω => hU ω _ (near h h0 h₀' p.1 p.2 ω)) iU (mU.trans ?_)
    rw [eθ]
    exact mul_le_mul_of_nonneg_right (by linarith) (V0 _)
  obtain ⟨μ, pμ, inv, mom, uni, -⟩ := ExplMix.mix (μ := N) sq (mΦ h h0 h₀') cont (r := 1 - θ) (by linarith) (by linarith) D0 dr G2
  refine ⟨μ, pμ, (rk_comp (mΦ h h0 h₀') μ).symm.trans inv, ?_, fun μ' p' st => uni μ' p' ((rk_comp (mΦ h h0 h₀') μ').trans st)⟩
  have c : Continuous fun w : E × E => w - z₀ := continuous_id.sub continuous_const
  have m : MemLp (fun w : E × E => w - z₀) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).mpr ?_
    have iV : Integrable (fun w : E × E => energy H δ (w - z₀)) μ :=
      ⟨(cV.comp c).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun w => V0 _)).mpr (mom.trans_lt ENNReal.ofReal_lt_top)⟩
    refine (iV.const_mul (2 / b)).mono' (c.norm.pow 2).aestronglyMeasurable (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq.low _
  exact (m.add (memLp_const z₀)).ae_eq (.of_forall fun w => sub_add_cancel w z₀)

end chain

end RTS.OtherKicks
