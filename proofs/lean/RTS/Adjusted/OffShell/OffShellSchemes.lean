import RTS.Adjusted.OffShell.QuarterTurnsFromMode

/-!
# The schemes of the paper away from the shell (paper: `prop:off-shell`, `cor:block`)

* `bbar_one`, `bbar_coin`: the mean constant `β̄` is `β₂` for one scheme, and `(3p - 1)/24` for DKD with probability `p` and KDK otherwise.
* `ret_iff`: `m(θ) = r²` if and only if the solution is back at its start at the time `θ`.
* `sign`: the sign of `r² - m(θ)`.
* `dkd_out`, `dkd_in`, `kdk_out`, `kdk_in`, `rdkd_out`: rejection and acceptance for `0 < θ ≤ π/√2`.
* `dkd_mode`, `kdk_mode`: quarter turns from the mode.
* `block_rate`: lists of the blocks KDK, DKD, KDK.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShelMain

open Sampler FlowSteps ShadowThm ShadowDensity ShadowGauss MixtWord ShelPlane ShelLim ShelFlow ShelSign ShelRand ShelList ShelChain ShelNext ShelPath ShelQuarter ShelBlock

/-- `β̄` of a single scheme. -/
theorem bbar_one {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] (P : Measure J) [IsProbabilityMeasure P]
    (T : List Sub) : bbar P (fun _ => T) = ShadowWord.beta T := by
  have h : ∑ j, P.real {j} = 1 := by
    rw [sum_measureReal_singleton]; simp
  rw [bbar, ← Finset.sum_mul, h, one_mul]

/-- DKD for `true` and KDK for `false`. -/
noncomputable def two (b : Bool) : List Sub := if b then DKD 1 else KDK 1

theorem comp_two (b : Bool) : Comp (two b) := by
  cases b
  · exact comp_KDK
  · exact comp_DKD

/-- **The mean constant of DKD with probability `p` and KDK with probability `1 - p`.** It vanishes at `p = 1/3`. -/
theorem bbar_coin (P : Measure Bool) [IsProbabilityMeasure P] {p : ℝ} (hp : P.real {true} = p) : bbar P two = (3 * p - 1) / 24 := by
  have h : P.real {true} + P.real {false} = 1 := by
    have : ∑ j, P.real {j} = 1 := by rw [sum_measureReal_singleton, Finset.coe_univ]; exact probReal_univ
    rwa [Fintype.sum_bool] at this
  have h' : P.real {false} = 1 - p := by linarith
  have a : ShadowWord.beta (DKD 1) = 1 / 12 := ShadowWord.const_DKD.2
  have b : ShadowWord.beta (KDK 1) = -(1 / 24) := ShadowWord.const_KDK.2
  rw [bbar, Fintype.sum_bool, hp, h', two, two, if_pos rfl, if_neg (by simp), a, b]; ring

/-- **`m(θ) = r²` means that the solution is back at its start.** -/
theorem ret_iff {r : ℝ} (r0 : 0 < r) (θ : ℝ) :
    ShelFlow.mt r θ = r ^ 2 ↔ RadialChain.flowR 1 θ (r ^ 2, 0) = (r ^ 2, 0) :=
  ⟨back r0, fun h => by rw [ShelFlow.mt, h]; simp⟩

/-- **The sign of `r² - m(θ)`** at every `θ` at which the solution is not back at its start. -/
theorem sign {r θ : ℝ} (r0 : 0 < r) (h : ShelFlow.mt r θ ≠ r ^ 2) (r1 : r ≠ 1) : 0 < r ^ 2 - ShelFlow.mt r θ ↔ 1 < r := by
  constructor
  · intro a
    by_contra hc
    have := gt_of_lt r0 (lt_of_le_of_ne (not_lt.mp hc) r1) h
    linarith
  · intro a
    exact sub_pos.mpr (lt_of_gt a h)

section schemes
variable (T : List Sub)

/-- The acceptance rate from `x` for `K` steps of one scheme. -/
noncomputable abbrev one {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (K : ℕ) (h : ℝ) (x : E) : ℝ≥0∞ :=
  ShelChain.rate (fun _ : Unit => T) K (Measure.pi fun _ : Fin K => (dirac () : Measure Unit)) h x

/-- One scheme, with nothing left of the random choice. -/
theorem one_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hD : 2 ≤ Module.finrank ℝ E) (K : ℕ) (h : ℝ) (x : E) :
    one T K h x = ∫⁻ u, ENNReal.ofReal (min 1 (exp (-en (GaussianStart.L0 : E → ℝ) ((steps (fun _ : Unit => T) fun _ : Fin K => ()).map (scale h))
      (x, u)))) ∂unif E := by
  haveI := FarRate.nontriv hD
  have m : Measurable fun q : Dir E × (Fin K → Unit) => ac (fun _ : Unit => T) K h (x, q) :=
    (meas_ac _ K h).comp measurable_prodMk_left
  change ∫⁻ q, ac (fun _ : Unit => T) K h (x, q) ∂(unif E).prod _ = _
  rw [lintegral_prod _ m.aemeasurable]
  refine lintegral_congr fun u => ?_
  rw [lintegral_unique, measure_univ, mul_one]
  rfl

variable {T}

/-- Rejection for one scheme. -/
theorem one_low (hT : Comp T) {r θ : ℝ} (θ0 : 0 < θ) (hκ : 0 < ShadowWord.beta T * (r ^ 2 - ShelFlow.mt r θ)) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ H₀ : ℝ, 0 < H₀ ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (x : E) (h : ℝ), H₀ ≤ h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          one T K h x ≤ ENNReal.ofReal ε :=
  ShelChain.low (dirac ()) (fun _ => hT) θ0 (by rw [bbar_one]; exact hκ) ε0

/-- Acceptance for one scheme. -/
theorem one_high (hT : Comp T) {r θ : ℝ} (θ0 : 0 < θ) (hκ : ShadowWord.beta T * (r ^ 2 - ShelFlow.mt r θ) < 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (x : E) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          1 - ENNReal.ofReal ε ≤ one T K h x :=
  ShelChain.high (dirac ()) (fun _ => hT) θ0 (by rw [bbar_one]; exact hκ) ε0

end schemes

theorem b_dkd : ShadowWord.beta (DKD 1) = 1 / 12 := ShadowWord.const_DKD.2
theorem b_kdk : ShadowWord.beta (KDK 1) = -(1 / 24) := ShadowWord.const_KDK.2

/-- `κ` for `r ≠ 1` and `0 < θ ≤ π/√2`: positive for DKD outside and KDK inside of the shell, negative for the other two. -/
theorem kappa {r θ : ℝ} (r0 : 0 < r) (r1 : r ≠ 1) (θ0 : 0 < θ) (hθ : θ ≤ π / √2) :
    (1 < r → 0 < ShadowWord.beta (DKD 1) * (r ^ 2 - ShelFlow.mt r θ) ∧ ShadowWord.beta (KDK 1) * (r ^ 2 - ShelFlow.mt r θ) < 0) ∧
    (r < 1 → ShadowWord.beta (DKD 1) * (r ^ 2 - ShelFlow.mt r θ) < 0 ∧ 0 < ShadowWord.beta (KDK 1) * (r ^ 2 - ShelFlow.mt r θ)) := by
  have n := no_return r0 r1 θ0 (hθ.trans_lt half_lt)
  rw [b_dkd, b_kdk]
  constructor
  · intro h
    have := sub_pos.mpr (lt_of_gt h n)
    constructor <;> linarith
  · intro h
    have := sub_neg.mpr (gt_of_lt r0 h n)
    constructor <;> linarith

/-- **DKD steps outside of the shell are rejected**, for example at `r = 2` with quarter turns. -/
theorem dkd_out {ε : ℝ} (ε0 : 0 < ε) : ∃ d : ℝ, 0 < d ∧ ∃ H₀ : ℝ, 0 < H₀ ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (x : E) (h : ℝ), H₀ ≤ h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - 2| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - π / 2| ≤ d →
          one (DKD 1) K h x ≤ ENNReal.ofReal ε :=
  one_low comp_DKD (by positivity) ((kappa two_pos (by norm_num) (by positivity) quarter_le).1 (by norm_num)).1 ε0
where
  quarter_le : π / 2 ≤ π / √2 := by
    refine div_le_div_of_nonneg_left pi_pos.le (by positivity) ?_
    rw [sqrt_le_left (by norm_num)]; norm_num

/-- **The chain with DKD or RDKD steps and quarter turns, from the mode.** The first iteration ends at `|x| = K h`, and the chain is
still there after `n` further iterations with probability at least `1 - ε`. -/
theorem dkd_mode (P : Measure Bool) [IsProbabilityMeasure P] (hp : 1 / 3 < P.real {true}) (n : ℕ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ H₀ : ℝ, 0 < H₀ ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (h : ℝ), H₀ ≤ h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |K * h / √(Module.finrank ℝ E : ℝ) - π / 2| ≤ d →
          1 - ENNReal.ofReal ε ≤ (pos two K (Measure.pi fun _ : Fin K => P) h ^ (n + 1)) (0 : E) {x | ‖x‖ = K * h} :=
  stuck_law P comp_two (by positivity) (.inl ⟨by rw [bbar_coin P rfl]; linarith, by linarith [pi_gt_three]⟩) n ε0

/-- **The same for KDK steps**, or DKD with a probability below `1/3`: the chain is inside of the shell after two iterations and
stays there. -/
theorem kdk_mode (P : Measure Bool) [IsProbabilityMeasure P] (hp : P.real {true} < 1 / 3) : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < 1 ∧
    r₁ ^ 2 = Rt (π / 2) (π / 2) ∧ ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∃ H₀ : ℝ, 0 < H₀ ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (h : ℝ), H₀ ≤ h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |K * h / √(Module.finrank ℝ E : ℝ) - π / 2| ≤ d →
          1 - ENNReal.ofReal ε ≤ (pos two K (Measure.pi fun _ : Fin K => P) h ^ (n + 2)) (0 : E) (shell E r₁ ε) :=
  quarter P comp_two (by rw [bbar_coin P rfl]; linarith)

/-- **Trajectories of blocks KDK, DKD, KDK**: the acceptance rate is at least `exp (-C h⁴/(D-1))` for all `|x| ≤ r √(D-1)`, where `h` is
the arc of a block. -/
theorem block_rate (r : ℝ) {θ : ℝ} (θ0 : 0 ≤ θ) : ∃ C, 0 ≤ C ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      2 ≤ Module.finrank ℝ E → ∀ (K : ℕ) (h : ℝ), 0 ≤ h → h ≤ √(cod E : ℝ) → K * h ≤ θ * √(cod E : ℝ) →
        ∀ x : E, ‖x‖ ≤ r * √(cod E : ℝ) → ENNReal.ofReal (exp (-(C * h ^ 4 / cod E))) ≤
          ShelLim.rate ((steps (fun _ : Unit => block) fun _ : Fin K => ()).map (scale h)) x := by
  obtain ⟨C, C0, H⟩ := ShelScale.blocks_rate (J := Unit) (l := fun _ => block) (fun _ => comp_block) (fun _ => const_block.2) r θ0
  exact ⟨C, C0, fun E _ _ _ _ _ hD K h h0 h1 hK x hx => H E hD K (fun _ => ()) h h0 h1 hK x hx⟩

end RTS.ShelMain
