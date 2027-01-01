import RTS.Adjusted.OffShell.FollowLimitUntilRejection

/-!
# The chain follows the limit map until it is rejected (paper: `prop:off-shell`(v))

`κ(r) = β̄ (r² - m(θ))` is the limit of `W/h²` from `|x| = r √D`, and `√(Rt r θ)` is the limit of the end radius. `shell E r ε` is the set of
the positions `y` with `||y|/√D - r| ≤ ε`.

* `follow`: from `|x| ≈ r √D` with `κ(r) < 0` one iteration ends at `|x| ≈ √(Rt r θ) √D` with probability close to one.
* `rest`: from `|x| ≈ r √D` with `κ(r) > 0` and large `h` the chain stays where it is for `n` iterations.
* `path`: the chain follows `r ↦ √(Rt r θ)` up to the first radius with `κ > 0` and stays there.
* `mode_path`: the same for the chain from the mode, whose first iteration ends at `|x| = K h`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShelPath

open Sampler FlowSteps ShadowThm ShadowDensity ShadowGauss MixtWord MixtLimit ShelPlane ShelLim ShelFlow ShelSign ShelRand ShelList ShelChain ShelNext
open GaussianStart (L0)

variable {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] (P : Measure J) [IsProbabilityMeasure P]
  {l : J → List Sub}

/-- The positions at a distance of about `r √D`. -/
def shell (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r ε : ℝ) : Set E :=
  {y : E | |‖y‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ ε}

theorem meas_shell (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (r ε : ℝ) :
    MeasurableSet (shell E r ε) :=
  measurableSet_le ((measurable_norm.div_const _).sub_const _).abs measurable_const

theorem shell_mono {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r a b : ℝ} {x : E} (h : x ∈ shell E r a) (ab : a ≤ b) :
    x ∈ shell E r b := le_trans (show |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ a from h) ab

/-- **One accepted trajectory.** -/
theorem follow (hl : ∀ j, Comp (l j)) {r θ : ℝ} (θ0 : 0 < θ) (hκ : bbar P l * (r ^ 2 - ShelFlow.mt r θ) < 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (x : E) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        x ∈ shell E r d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          1 - ENNReal.ofReal ε ≤ pos l K (Measure.pi fun _ : Fin K => P) h x (shell E √(Rt r θ) ε) := by
  obtain ⟨d₁, d1, D₁, hD₁, H₁⟩ := high P hl θ0 hκ (half_pos ε0)
  obtain ⟨d₂, d2, D₂, hD₂, H₂⟩ := end_norm hl r θ0 (half_pos ε0)
  refine ⟨min d₁ d₂, lt_min d1 d2, max D₁ D₂, hD₁.trans (le_max_left _ _), ?_⟩
  intro E _ _ _ _ _ hD K x h h0 h1 hx hK
  have hD2 : 2 ≤ Module.finrank ℝ E := (hD₁.trans (le_max_left _ _)).trans hD
  haveI := FarRate.nontriv hD2
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : Measure (Fin K → J), Ξ = Measure.pi fun _ : Fin K => P := ⟨_, rfl⟩
  haveI : IsProbabilityMeasure Ξ := by rw [hΞ]; infer_instance
  have a := H₁ E ((le_max_left _ _).trans hD) K x h h0 (h1.trans (min_le_left _ _)) (shell_mono hx (min_le_left _ _)) (hK.trans (min_le_left _ _))
  have b := fun ω => H₂ E ((le_max_right _ _).trans hD) K ω x h h0 (h1.trans (min_le_right _ _)) (shell_mono hx (min_le_right _ _))
    (hK.trans (min_le_right _ _))
  rw [← hΞ] at a ⊢
  have mS := meas_shell E √(Rt r θ) ε
  have mf : Measurable fun q : Dir E × (Fin K → J) => fin l K h (x, q) := (meas_fin l K h).comp measurable_prodMk_left
  have ma : Measurable fun q : Dir E × (Fin K → J) => ac l K h (x, q) := (meas_ac l K h).comp measurable_prodMk_left
  have mB : MeasurableSet {q : Dir E × (Fin K → J) | fin l K h (x, q) ∉ shell E √(Rt r θ) ε} := mf mS.compl
  -- the trajectories that end elsewhere
  have c : ((unif E).prod Ξ) {q | fin l K h (x, q) ∉ shell E √(Rt r θ) ε} ≤ ENNReal.ofReal (ε / 2) := by
    rw [Measure.prod_apply_symm mB]
    calc _ ≤ ∫⁻ _ω, ENNReal.ofReal (ε / 2) ∂Ξ := lintegral_mono fun ω => by
          refine le_trans (measure_mono fun u hu => ?_) (b ω)
          have hu' : ¬ |‖fin l K h (x, (u, ω))‖ / √(Module.finrank ℝ E : ℝ) - √(Rt r θ)| ≤ ε := hu
          rw [not_le] at hu'
          exact lt_trans (half_lt_self ε0) hu'
      _ = ENNReal.ofReal (ε / 2) := by rw [lintegral_const, measure_univ, mul_one]
  have e1 : pos l K Ξ h x (shell E √(Rt r θ) ε) = ∫⁻ q, (ac l K h (x, q) * (shell E √(Rt r θ) ε).indicator 1 (fin l K h (x, q)) +
      (1 - ac l K h (x, q)) * (shell E √(Rt r θ) ε).indicator 1 (x, q).1) ∂(unif E).prod Ξ := by
    rw [← lintegral_indicator_one mS, pos, ExactChain.lintegral_draw _ _ _ (measurable_one.indicator mS)]
  have key : rate l K Ξ h x ≤ pos l K Ξ h x (shell E √(Rt r θ) ε) + ENNReal.ofReal (ε / 2) := by
    calc rate l K Ξ h x = ∫⁻ q, ac l K h (x, q) ∂(unif E).prod Ξ := rfl
      _ ≤ ∫⁻ q, ((ac l K h (x, q) * (shell E √(Rt r θ) ε).indicator 1 (fin l K h (x, q)) +
            (1 - ac l K h (x, q)) * (shell E √(Rt r θ) ε).indicator 1 (x, q).1) +
            {q | fin l K h (x, q) ∉ shell E √(Rt r θ) ε}.indicator 1 q) ∂(unif E).prod Ξ := by
          refine lintegral_mono fun q => ?_
          by_cases hq : fin l K h (x, q) ∈ shell E √(Rt r θ) ε
          · rw [indicator_of_mem hq, Pi.one_apply, mul_one, add_assoc]; exact le_self_add
          · have hq' : q ∈ {q | fin l K h (x, q) ∉ shell E √(Rt r θ) ε} := hq
            rw [indicator_of_mem hq', Pi.one_apply]
            exact (ac_le l K h _).trans le_add_self
      _ = _ := by
          rw [lintegral_add_right _ (measurable_one.indicator mB), lintegral_indicator_one mB, ← e1]
      _ ≤ _ := add_le_add_right c _
  have e : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  rw [tsub_le_iff_right, e, ← add_assoc]
  have a' := tsub_le_iff_right.mp a
  calc (1 : ℝ≥0∞) ≤ rate l K Ξ h x + ENNReal.ofReal (ε / 2) := a'
    _ ≤ _ := by gcongr

/-- `(1 - δ)^n ≥ 1 - ε` for small `δ`. -/
theorem pow_ge (n : ℕ) {ε : ℝ} (ε0 : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ 1 - ENNReal.ofReal ε ≤ (1 - ENNReal.ofReal δ) ^ n := by
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ n * δ ≤ min ε 1 := ⟨min ε 1 / (n + 1), by positivity, by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith [lt_min ε0 one_pos]⟩
  refine ⟨δ, δ0, ?_⟩
  rcases le_or_gt δ 1 with h' | h'
  · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ δ0.le, ← ENNReal.ofReal_sub _ ε0.le, ← ENNReal.ofReal_pow (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -δ by linarith) n
    have e := hδ.trans (min_le_left _ _)
    rw [← sub_eq_add_neg] at this
    linarith
  · have n0 : n = 0 := by
      by_contra hn
      have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have := hδ.trans (min_le_right _ _)
      nlinarith
    rw [n0, pow_zero]; exact tsub_le_self

/-- **Rejections from the same place.** -/
theorem rest (hl : ∀ j, Comp (l j)) {r θ : ℝ} (θ0 : 0 < θ) (hκ : 0 < bbar P l * (r ^ 2 - ShelFlow.mt r θ)) (n : ℕ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ H₀ : ℝ, 0 < H₀ ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (x : E) (h : ℝ), H₀ ≤ h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        x ∈ shell E r d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          1 - ENNReal.ofReal ε ≤ (pos l K (Measure.pi fun _ : Fin K => P) h ^ n) x {x} := by
  obtain ⟨δ, δ0, hδ⟩ := pow_ge n ε0
  obtain ⟨d, d0, H₀, H0, D₀, hD₀, H⟩ := low P hl θ0 hκ δ0
  refine ⟨d, d0, H₀, H0, D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD K x h h0 h1 hx hK
  exact hδ.trans ((pow_le_pow_left' (tsub_le_tsub_left (H E hD K x h h0 h1 hx hK) 1) n).trans (stay_pow l K _ (hD₀.trans hD) h x n))

/-- **The path of the chain.** Let `r (j+1) = √(Rt (r j) θ)` with `κ(r j) < 0` for `j < m` and `κ(r m) > 0`. After `m + n` iterations
from `|x| ≈ r 0 √D` the chain is at `|x| ≈ r m √D` with probability at least `1 - ε`. -/
theorem path (hl : ∀ j, Comp (l j)) {θ : ℝ} (θ0 : 0 < θ) (m : ℕ) : ∀ (r : ℕ → ℝ), (∀ j < m, r (j + 1) = √(Rt (r j) θ)) →
    (∀ j < m, bbar P l * (r j ^ 2 - ShelFlow.mt (r j) θ) < 0) → 0 < bbar P l * (r m ^ 2 - ShelFlow.mt (r m) θ) →
    ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∃ H₀ : ℝ, 0 < H₀ ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (x : E) (h : ℝ), H₀ ≤ h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        x ∈ shell E (r 0) d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          1 - ENNReal.ofReal ε ≤ (pos l K (Measure.pi fun _ : Fin K => P) h ^ (m + n)) x (shell E (r m) ε) := by
  induction m with
  | zero =>
    intro r _ _ hκ n ε ε0
    obtain ⟨d, d0, H₀, H0, D₀, hD₀, H⟩ := rest P hl θ0 hκ n ε0
    refine ⟨min d ε, lt_min d0 ε0, H₀, H0, D₀, hD₀, ?_⟩
    intro E _ _ _ _ _ hD K x h h0 h1 hx hK
    rw [zero_add]
    refine (H E hD K x h h0 (h1.trans (min_le_left _ _)) (shell_mono hx (min_le_left _ _)) (hK.trans (min_le_left _ _))).trans
      (measure_mono ?_)
    rw [singleton_subset_iff]
    exact shell_mono hx (min_le_right _ _)
  | succ m ih =>
    intro r hr hneg hκ n ε ε0
    obtain ⟨d₁, d1, H₁, H1, D₁, hD₁, A⟩ := ih (fun j => r (j + 1)) (fun j hj => hr (j + 1) (by omega)) (fun j hj => hneg (j + 1) (by omega))
      hκ n (half_pos ε0)
    obtain ⟨d₂, d2, D₂, hD₂, B⟩ := follow P hl θ0 (hneg 0 (by omega)) (lt_min d1 (half_pos ε0))
    refine ⟨min d₁ d₂, lt_min d1 d2, H₁, H1, max D₁ D₂, hD₁.trans (le_max_left _ _), ?_⟩
    intro E _ _ _ _ _ hD K x h h0 h1 hx hK
    have hD2 : 2 ≤ Module.finrank ℝ E := (hD₁.trans (le_max_left _ _)).trans hD
    haveI := markov (E := E) l K (Measure.pi fun _ : Fin K => P) hD2 h
    have b := B E ((le_max_right _ _).trans hD) K x h (H1.trans_le h0) (h1.trans (min_le_right _ _)) (shell_mono hx (min_le_right _ _))
      (hK.trans (min_le_right _ _))
    rw [← hr 0 (by omega), zero_add] at b
    have a := fun y hy => A E ((le_max_left _ _).trans hD) K y h h0 (h1.trans (min_le_left _ _)) hy (hK.trans (min_le_left _ _))
    simp only [zero_add] at a
    have mS := meas_shell E (r (m + 1)) ε
    have mT := meas_shell E (r 1) (min d₁ (ε / 2))
    have mono : shell E (r (m + 1)) (ε / 2) ⊆ shell E (r (m + 1)) ε := fun y hy => shell_mono hy (by linarith)
    rw [show m + 1 + n = 1 + (m + n) by omega, Kernel.pow_add_apply_eq_lintegral _ 1 (m + n) x mS, pow_one]
    calc 1 - ENNReal.ofReal ε ≤ (1 - ENNReal.ofReal (ε / 2)) * (1 - ENNReal.ofReal (ε / 2)) := by
          rcases le_or_gt ε 2 with h' | h'
          · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ε0.le, ← ENNReal.ofReal_sub _ (half_pos ε0).le,
              ← ENNReal.ofReal_mul (by linarith)]
            exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ε])
          · rw [tsub_eq_zero_of_le (ENNReal.one_le_ofReal.mpr (by linarith))]; exact zero_le
      _ ≤ (1 - ENNReal.ofReal (ε / 2)) * pos l K (Measure.pi fun _ : Fin K => P) h x (shell E (r 1) (min d₁ (ε / 2))) := by
          gcongr
          exact (tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (min_le_right _ _)) 1).trans b
      _ = ∫⁻ _y in shell E (r 1) (min d₁ (ε / 2)), (1 - ENNReal.ofReal (ε / 2)) ∂pos l K (Measure.pi fun _ : Fin K => P) h x := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ y in shell E (r 1) (min d₁ (ε / 2)), (pos l K (Measure.pi fun _ : Fin K => P) h ^ (m + n)) y (shell E (r (m + 1)) ε)
          ∂pos l K (Measure.pi fun _ : Fin K => P) h x := by
          refine setLIntegral_mono' mT fun y hy => ?_
          exact (a y (shell_mono hy (min_le_left _ _))).trans (measure_mono mono)
      _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **The path of the chain from the mode.** The first iteration ends at `|x| = K h`, so `r 0 = θ`. -/
theorem mode_path (hl : ∀ j, Comp (l j)) {θ : ℝ} (θ0 : 0 < θ) (m : ℕ) (r : ℕ → ℝ) (r0 : r 0 = θ) (hr : ∀ j < m, r (j + 1) = √(Rt (r j) θ))
    (hneg : ∀ j < m, bbar P l * (r j ^ 2 - ShelFlow.mt (r j) θ) < 0) (hκ : 0 < bbar P l * (r m ^ 2 - ShelFlow.mt (r m) θ))
    (n : ℕ) {ε : ℝ} (ε0 : 0 < ε) : ∃ d : ℝ, 0 < d ∧ ∃ H₀ : ℝ, 0 < H₀ ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (h : ℝ), H₀ ≤ h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          1 - ENNReal.ofReal ε ≤ (pos l K (Measure.pi fun _ : Fin K => P) h ^ (1 + (m + n))) (0 : E) (shell E (r m) ε) := by
  obtain ⟨d, d0, H₀, H0, D₀, hD₀, A⟩ := path P hl θ0 m r hr hneg hκ n ε0
  refine ⟨d, d0, H₀, H0, D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD K h h0 h1 hK
  have hD2 := hD₀.trans hD
  haveI := markov (E := E) l K (Measure.pi fun _ : Fin K => P) hD2 h
  have mS : MeasurableSet {x : E | ‖x‖ = K * h} := measurableSet_eq_fun measurable_norm measurable_const
  rw [Kernel.pow_add_apply_eq_lintegral _ 1 (m + n) (0 : E) (meas_shell E (r m) ε), pow_one]
  calc 1 - ENNReal.ofReal ε = ∫⁻ _x in {x : E | ‖x‖ = K * h}, (1 - ENNReal.ofReal ε) ∂pos l K (Measure.pi fun _ : Fin K => P) h (0 : E) := by
        rw [setLIntegral_const, first l K _ hD2 hl (H0.le.trans h0), mul_one]
    _ ≤ ∫⁻ x in {x : E | ‖x‖ = K * h}, (pos l K (Measure.pi fun _ : Fin K => P) h ^ (m + n)) x (shell E (r m) ε)
        ∂pos l K (Measure.pi fun _ : Fin K => P) h (0 : E) := by
        refine setLIntegral_mono' mS fun x hx => A E hD K x h h0 h1 ?_ hK
        rw [shell, mem_setOf_eq, r0, hx]; exact hK
    _ ≤ _ := setLIntegral_le_lintegral _ _

end RTS.ShelPath
