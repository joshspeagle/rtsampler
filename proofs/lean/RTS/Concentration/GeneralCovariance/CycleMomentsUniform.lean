import RTS.Concentration.GeneralCovariance.CovMoments
import RTS.Concentration.FullRefreshes.CycleConcentration

/-!
# Full refreshes: moments with constants that do not depend on the step (`ass:C`(ii) with full refreshes)

A trajectory starts with a fresh uniform direction and has `k i` steps, where the control `i` has any law on a countable set
and `k i h ≥ a`. `trajectory`: the Lyapunov function of `StepUStep.lyap` contracts by a factor `ρ(γₙ, a) < 1` over one
trajectory. `refreshed`: for `h ≤ h₀(γₙ, a)` and `D ≥ D₀(γₙ, a, c)` a stationary law of the trajectory ends exists, and under
every stationary law the ends and the scalars at every step of the trajectory are within `C_p(γₙ, a, c) D^{-1/2}` of the noisy
circular orbit in `L^p`. -/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.StepUCycle

open Sampler NoisyStep StepMoments StepDrift LyapunovStep DstarState DstarJoint CoordDrift CoordPath CoordCycleChain StepUDrift
  StepUMain
open CoordNoise (Nrm)

/-! ### The level of the cross term -/

section level
variable {h a : ℝ}

/-- The level after `j` steps. It grows from `0` to `1` within the orbital time `a`. -/
noncomputable def lev (h a : ℝ) (j : ℕ) : ℝ := min 1 (j * h / a)

theorem lev_zero : lev h a 0 = 0 := by simp [lev]

theorem lev_nonneg (h0 : 0 < h) (a0 : 0 < a) (j : ℕ) : 0 ≤ lev h a j := le_min zero_le_one (by positivity)

theorem lev_le (j : ℕ) : lev h a j ≤ 1 := min_le_left _ _

theorem lev_succ (j : ℕ) : ((j + 1 : ℕ) : ℝ) * h / a = j * h / a + h / a := by push_cast; ring

theorem lev_mono (h0 : 0 < h) (a0 : 0 < a) (j : ℕ) : lev h a j ≤ lev h a (j + 1) := by
  have : 0 < h / a := by positivity
  unfold lev; rw [lev_succ]
  exact min_le_min le_rfl (by linarith)

theorem lev_step (h0 : 0 < h) (a0 : 0 < a) (j : ℕ) : lev h a (j + 1) - lev h a j ≤ h / a := by
  have : 0 < h / a := by positivity
  unfold lev; rw [lev_succ]
  rcases le_total 1 ((j : ℝ) * h / a) with c | c
  · rw [min_eq_left c]; linarith [min_le_left (1 : ℝ) (j * h / a + h / a)]
  · rw [min_eq_right c]; linarith [min_le_right (1 : ℝ) (j * h / a + h / a)]

theorem lev_one (a0 : 0 < a) {j : ℕ} (H : a ≤ j * h) : lev h a j = 1 := min_eq_left ((one_le_div a0).mpr H)

end level

/-- The factor by which the Lyapunov function contracts over a trajectory. -/
noncomputable def rho (c a : ℝ) : ℝ := (1 + c * a / 2) * exp (-(c * a))

theorem rho_nonneg {c a : ℝ} (c0 : 0 < c) (a0 : 0 < a) : 0 ≤ rho c a := by unfold rho; positivity

theorem rho_lt {c a : ℝ} (c0 : 0 < c) (a0 : 0 < a) : rho c a < 1 := by
  have ca : 0 < c * a := by positivity
  have h1 : 1 + c * a / 2 ≤ exp (c * a / 2) := by linarith [add_one_le_exp (c * a / 2)]
  calc rho c a ≤ exp (c * a / 2) * exp (-(c * a)) := mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = exp (-(c * a / 2)) := by rw [← exp_add]; congr 1; ring
    _ < 1 := by rw [exp_lt_one_iff]; linarith

/-- The factor of `n` steps with `n h ≥ a`. -/
theorem pow_le {c a h : ℝ} (c0 : 0 < c) (ch : c * h ≤ 1) {n : ℕ} (hn : a ≤ n * h) : (1 - c * h) ^ n ≤ exp (-(c * a)) := by
  calc (1 - c * h) ^ n ≤ exp (-(c * h)) ^ n := pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg _) n
    _ = exp (-(c * (n * h))) := by rw [← exp_nat_mul]; congr 1; ring
    _ ≤ _ := exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left hn c0.le; linarith)

theorem dir_ne {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] : Nonempty (Dir E) := nonempty_of_isProbabilityMeasure (unif E)

section one
variable {A : Type} [MeasurableSpace A] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {h σ d κ a c g C x : ℝ} {K : E →L[ℝ] E} {k : A → ℕ} {Λ : Measure A}
  {W : ℝ → E × Dir E → ℝ}

/-- The drift along a trajectory. -/
theorem along (h0 : 0 < h) (a0 : 0 < a) (c0 : 0 < c) (ch : c * h ≤ 1) (C0 : 0 ≤ C) (x0 : 0 < x) [Nontrivial E]
    (W0 : ∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ s, 0 ≤ W τ s)
    (ST : ∀ τ τ' : ℝ, 0 ≤ τ → τ ≤ τ' → τ' ≤ 1 → τ' - τ ≤ h / a → ∀ s,
      Integrable (fun ω => W τ' (stepK h σ d κ 0 K (s, ω))) (NL E) ∧
      ∫ ω, W τ' (stepK h σ d κ 0 K (s, ω)) ∂NL E ≤ (1 - c * h) * W τ s + C * (h / x)) (j : ℕ) (s : E × Dir E) :
    (Op (stepK h σ d κ 0 K) (NL E))^[j] (fun s => ENNReal.ofReal (W (lev h a j) s)) s ≤
      ENNReal.ofReal ((1 - c * h) ^ j * W 0 s + C / c / x) := by
  have p : 0 < c * h := mul_pos c0 h0
  have W1 : ∀ j s, 0 ≤ W (lev h a j) s := fun j => W0 _ (lev_nonneg h0 a0 j) (lev_le j)
  have := path (Φ := stepK h σ d κ 0 K) (N := NL E) (W := fun j => W (lev h a j)) measurable_stepK W1
    (by linarith : 0 ≤ 1 - c * h) (by linarith) (by positivity : 0 ≤ C * (h / x)) (fun j s => by
      obtain ⟨I, J⟩ := ST _ _ (lev_nonneg h0 a0 j) (lev_mono h0 a0 j) (lev_le (j + 1)) (lev_step h0 a0 j) s
      exact op_le (W1 (j + 1)) I J) j s
  rw [lev_zero, sub_sub_cancel] at this
  have e : C * (h / x) / (c * h) = C / c / x := by field_simp
  rwa [e] at this

/-- **One trajectory.** The mean of the Lyapunov function over the fresh direction contracts by `ρ(c, a)`. -/
theorem trajectory [Countable A] [MeasurableSingletonClass A] [IsProbabilityMeasure Λ] (h0 : 0 < h) (a0 : 0 < a) (c0 : 0 < c)
    (ch : c * h ≤ 1) (C0 : 0 ≤ C) (x0 : 0 < x) [Nontrivial E] (mW : Measurable (W 0)) (W0 : ∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ s, 0 ≤ W τ s)
    (ST : ∀ τ τ' : ℝ, 0 ≤ τ → τ ≤ τ' → τ' ≤ 1 → τ' - τ ≤ h / a → ∀ s,
      Integrable (fun ω => W τ' (stepK h σ d κ 0 K (s, ω))) (NL E) ∧
      ∫ ω, W τ' (stepK h σ d κ 0 K (s, ω)) ∂NL E ≤ (1 - c * h) * W τ s + C * (h / x))
    (RF : ∀ (X : E) (u : Dir E), Integrable (fun v : Dir E => W 0 (X, v)) (unif E) ∧
      ∫ v : Dir E, W 0 (X, v) ∂unif E ≤ (1 + c * a / 2) * W 1 (X, u) + C / x) (hk : ∀ i, a ≤ k i * h) (X : E) :
    Op (cycK h σ d κ K k) (cycN Λ E) (fun X => ENNReal.ofReal (∫ v : Dir E, W 0 (X, v) ∂unif E)) X ≤
      ENNReal.ofReal (rho c a * ∫ v : Dir E, W 0 (X, v) ∂unif E + (C + (1 + c * a / 2) * (C / c)) / x) := by
  obtain ⟨g, hg⟩ : ∃ g, g = 1 + c * a / 2 := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by rw [hg]; positivity
  have mw : Measurable fun X : E => ∫ v : Dir E, W 0 (X, v) ∂unif E :=
    (mW.stronglyMeasurable.integral_prod_right' (ν := unif E)).measurable
  have W00 := W0 0 le_rfl zero_le_one
  have B0 : 0 ≤ (C + g * (C / c)) / x := by positivity
  rw [Op_cyc mw.ennreal_ofReal X]
  refine sup_int fun i => ?_
  -- one number of steps and one direction
  have key : ∀ u : Dir E, (Op (stepK h σ d κ 0 K) (NL E))^[k i]
      (fun s => ENNReal.ofReal (∫ v : Dir E, W 0 (s.1, v) ∂unif E)) (X, u) ≤
        ENNReal.ofReal (rho c a * W 0 (X, u) + (C + g * (C / c)) / x) := fun u => by
    have l1 := lev_one (h := h) a0 (hk i)
    have al := along h0 a0 c0 ch C0 x0 W0 ST (k i) (X, u)
    rw [l1] at al
    have W10 := W0 1 zero_le_one le_rfl
    refine (CoordExist.Op_iter_mono (g := fun s => ENNReal.ofReal (C / x) + ENNReal.ofReal g * ENNReal.ofReal (W 1 s))
      (fun s => ?_) (k i) (X, u)).trans ?_
    · change _ ≤ ENNReal.ofReal (C / x) + ENNReal.ofReal g * ENNReal.ofReal (W 1 s)
      rw [← ofReal_split g0 (by positivity) (W10 s)]
      exact ENNReal.ofReal_le_ofReal (by rw [hg]; exact (RF s.1 s.2).2)
    · rw [CoordExist.Op_iter_affine measurable_stepK ENNReal.ofReal_ne_top]
      refine (add_le_add_right (mul_le_mul_right al _) _).trans ?_
      have q0 : 0 ≤ (1 - c * h) ^ k i * W 0 (X, u) := mul_nonneg (pow_nonneg (by linarith) _) (W00 _)
      rw [← ofReal_split g0 (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have b1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le c0 ch (hk i)) (W00 (X, u))) g0
      have e : rho c a * W 0 (X, u) = g * (exp (-(c * a)) * W 0 (X, u)) := by rw [rho, hg]; ring
      have e2 : (C + g * (C / c)) / x = g * (C / c / x) + C / x := by ring
      rw [e, e2, mul_add]; linarith
  refine (lintegral_mono key).trans (le_of_eq ?_)
  obtain ⟨u₀⟩ := dir_ne (E := E)
  have I := (RF X u₀).1
  have I2 : Integrable (fun u : Dir E => rho c a * W 0 (X, u) + (C + g * (C / c)) / x) (unif E) :=
    (I.const_mul _).add (integrable_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal I2 (.of_forall fun u =>
    add_nonneg (mul_nonneg (rho_nonneg c0 a0) (W00 _)) B0)]
  congr 1
  rw [integral_add (I.const_mul _) (integrable_const _), integral_const_mul, hg]
  simp

end one

/-- A second moment of the ends from the Lyapunov function averaged over the direction. -/
theorem ends_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] {W : E × Dir E → ℝ} {R G : ℝ} {k : ℕ}
    (HW : ∀ s, (((obs s).1 - R) ^ 2 + (obs s).2 ^ 2) ^ (k + 1) ≤ G * W s) (X : E)
    (I : Integrable (fun v : Dir E => W (X, v)) (unif E)) :
    ((‖X‖ ^ 2 - R) ^ 2 + (0 : ℝ) ^ 2) ^ (k + 1) ≤ G * ∫ v : Dir E, W (X, v) ∂unif E := by
  have pt : ∀ v : Dir E, ((‖X‖ ^ 2 - R) ^ 2 + (0 : ℝ) ^ 2) ^ (k + 1) ≤ G * W (X, v) := fun v => by
    refine le_trans ?_ (HW (X, v))
    have e : (obs (X, v)).1 = ‖X‖ ^ 2 := rfl
    rw [e]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    linarith [sq_nonneg (obs (X, v)).2]
  have := integral_mono (integrable_const (((‖X‖ ^ 2 - R) ^ 2 + (0 : ℝ) ^ 2) ^ (k + 1))) (I.const_mul G) pt
  rwa [integral_const_mul, integral_const, probReal_univ, one_smul] at this

/-- **Full refreshes with constants that do not depend on the step** (`ass:C`(ii) with full refreshes, and the same for noise
`K ζ`). The number of steps of a trajectory is `k i` for a control `i` with any law `Λ` on a countable set, with `a ≤ k i h`.
For one `h₀(γₙ, a)` and all `h ≤ h₀`: in dimension `D ≥ D₀(γₙ, a, c)` a stationary law of the ends exists, and under every
stationary law the ends and the scalars at every step `j` after a refresh are within `C_p D^{-1/2}` of the noisy circular orbit
in `L^p` and within `C_p (h + D^{-1/2})` of the unit orbit, `C_p = C_p(γₙ, a, c)`. -/
theorem refreshed {γn a : ℝ} (hγ : 0 < γn) (ha : 0 < a) : ∃ (h₀ C₀ : ℝ) (Rs : ℝ → ℝ), 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 ≤ C₀ ∧
    (∀ h, 0 < h → h ≤ h₀ → |Rs h - 1| ≤ C₀ * h ∧ ∀ σ T, σ ^ 2 * h = 2 * γn → Fl h σ T (Rs h, 0) = (Rs h, 0)) ∧
    ∀ c : ℝ, ∃ D₀ : ℝ,
      -- existence
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (K : E →L[ℝ] E) (h σ d κ : ℝ), Par E h σ 0 d κ 0 → σ ^ 2 * h = 2 * γn → Nrm K c → h ≤ h₀ → D₀ ≤ d ^ 2 →
        ∀ (A : Type) [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A] (k : A → ℕ), (∀ i, a ≤ k i * h) →
        ∀ (Λ : Measure A) [IsProbabilityMeasure Λ],
          ∃ μ : Measure E, IsProbabilityMeasure μ ∧ Stat (cycK h σ d κ K k) (cycN Λ E) μ) ∧
      -- moments
      ∀ p : ℝ, 0 < p → ∃ C, 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (K : E →L[ℝ] E) (h σ d κ : ℝ), Par E h σ 0 d κ 0 → σ ^ 2 * h = 2 * γn → Nrm K c →
        h ≤ h₀ → D₀ ≤ d ^ 2 → ∀ (A : Type) [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A] (k : A → ℕ),
        (∀ i, a ≤ k i * h) → ∀ (Λ : Measure A) [IsProbabilityMeasure Λ] (μ : Measure E), IsProbabilityMeasure μ →
        Stat (cycK h σ d κ K k) (cycN Λ E) μ →
          -- the ends of the trajectories
          (∫⁻ X, ENNReal.ofReal (|‖X‖ ^ 2 - Rs h| ^ p) ∂μ ≤ ENNReal.ofReal (C * (1 / d) ^ p) ∧
            ∫⁻ X, ENNReal.ofReal (|‖X‖ ^ 2 - 1| ^ p) ∂μ ≤ ENNReal.ofReal (C * (h + 1 / d) ^ p)) ∧
          -- every step after a refresh
          ∀ j : ℕ, ∫⁻ s, ENNReal.ofReal (rad (Rs h) (obs s) ^ p) ∂((law (stepK h σ d κ 0 K) (NL E))^[j] (μ.prod (unif E))) ≤
              ENNReal.ofReal (C * (1 / d) ^ p) ∧
            ∫⁻ s, ENNReal.ofReal (rad 1 (obs s) ^ p) ∂((law (stepK h σ d κ 0 K) (NL E))^[j] (μ.prod (unif E))) ≤
              ENNReal.ofReal (C * (h + 1 / d) ^ p) := by
  obtain ⟨h₀, c₀, C₀, Rs, h00, h01, c00, c01, C00, -, HR, HL⟩ := StepUStep.lyap hγ le_rfl ha
  refine ⟨h₀, C₀, Rs, h00, h01, C00, HR, fun c => ?_⟩
  obtain ⟨D₀, HL⟩ := HL c
  have chh : ∀ h, 0 < h → h ≤ h₀ → c₀ * h ≤ 1 := fun h h0 hh => (mul_le_mul_of_nonneg_left hh c00.le).trans c01
  have rg : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h σ d κ : ℝ), Par E h σ 0 d κ 0 →
      σ ^ 2 * h = 2 * γn → Reg E γn 0 h σ d κ 0 := fun E _ _ h σ d κ P hs =>
    ⟨by simpa using P, hs, by simp⟩
  have r0 := rho_nonneg c00 ha
  have r1 := rho_lt c00 ha
  have r2 : 0 < 1 - rho c₀ a := by linarith
  refine ⟨D₀, ?_, fun p hp => ?_⟩
  · obtain ⟨G, C, G0, C0, H⟩ := HL 0
    intro E _ _ _ _ _ K h σ d κ P hs hK hh hD A _ _ _ k hk Λ _
    have nt : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_lt_of_le (by norm_num) P.h16)
    obtain ⟨u₀⟩ := dir_ne (E := E)
    have h0 := P.h0
    have d0 := (rg E h σ d κ P hs).dpos
    obtain ⟨W, mW, HW, ST, RF, -⟩ := H E K h σ d κ 0 (rg E h σ d κ P hs) hK hh hD
    have x0 : 0 < (d ^ 2) ^ (0 + 1) := by positivity
    have TR := trajectory (Λ := Λ) h0 ha c00 (chh h h0 hh) C0 x0 (mW 0) (fun τ t0 t1 s => (HW τ t0 t1 s).1) ST RF hk
    have w0 : ∀ X : E, 0 ≤ ∫ v : Dir E, W 0 (X, v) ∂unif E := fun X =>
      integral_nonneg fun v => (HW 0 le_rfl zero_le_one _).1
    refine exists_geo measurable_cycK (CoordCycleConc.ae_cont P (CoordConcentration.K_ne hK))
      ((mW 0).stronglyMeasurable.integral_prod_right' (ν := unif E)).measurable w0 r0 r1 (by positivity) TR (fun n => ?_) 0
    refine ⟨Metric.closedBall 0 (|Rs h| + G * n + 1), isCompact_closedBall _ _, fun X hX => ?_⟩
    rw [mem_closedBall_zero_iff]
    refine norm_bd (norm_nonneg _) (by positivity) ?_
    have a := ends_le (fun s => (HW 0 le_rfl zero_le_one s).2) X (RF X u₀).1
    rw [zero_add, pow_one] at a
    have b := mul_le_mul_of_nonneg_left hX.le G0
    linarith [sq_nonneg (0 : ℝ)]
  · obtain ⟨k₀, hk₀⟩ := exists_nat_ge p
    obtain ⟨G, C, G0, C0, H⟩ := HL k₀
    have hk2 : p ≤ 2 * ((k₀ : ℝ) + 1) := by have : (0 : ℝ) ≤ k₀ := k₀.cast_nonneg; linarith
    obtain ⟨B, hB⟩ : ∃ B, B = (C + (1 + c₀ * a / 2) * (C / c₀)) / (1 - rho c₀ a) := ⟨_, rfl⟩
    have B0 : 0 ≤ B := by rw [hB]; positivity
    refine ⟨2 ^ p * (1 + G * (B + C / c₀) + C₀ ^ p), by positivity, ?_⟩
    intro E _ _ _ _ _ K h σ d κ P hs hK hh hD A _ _ _ k hk Λ _ μ hμ St
    have nt : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_lt_of_le (by norm_num) P.h16)
    obtain ⟨u₀⟩ := dir_ne (E := E)
    have h0 := P.h0
    have d0 := (rg E h σ d κ P hs).dpos
    obtain ⟨W, mW, HW, ST, RF, -⟩ := H E K h σ d κ 0 (rg E h σ d κ P hs) hK hh hD
    obtain ⟨x, hx⟩ : ∃ x, x = (d ^ 2) ^ (k₀ + 1) := ⟨_, rfl⟩
    have x0 : 0 < x := by rw [hx]; positivity
    rw [← hx] at ST RF
    have W0 : ∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ s, 0 ≤ W τ s := fun τ t0 t1 s => (HW τ t0 t1 s).1
    have W00 := W0 0 le_rfl zero_le_one
    have TR := trajectory (Λ := Λ) h0 ha c00 (chh h h0 hh) C0 x0 (mW 0) W0 ST RF hk
    have w0 : ∀ X : E, 0 ≤ ∫ v : Dir E, W 0 (X, v) ∂unif E := fun X => integral_nonneg fun v => W00 _
    have mw : Measurable fun X : E => ∫ v : Dir E, W 0 (X, v) ∂unif E :=
      ((mW 0).stronglyMeasurable.integral_prod_right' (ν := unif E)).measurable
    -- the ends
    have M := stat_geo measurable_cycK St mw w0 r0 r1 (by positivity) TR
    have e : (C + (1 + c₀ * a / 2) * (C / c₀)) / x / (1 - rho c₀ a) = B / x := by rw [hB]; ring
    rw [e] at M
    have hR := (HR h h0 hh).1
    have sup : ∀ y, y ≤ B + C / c₀ → G * (y / x) ≤ G * (B + C / c₀) / x := fun y hy => by
      rw [mul_div_assoc]; gcongr
    have Cc : 0 ≤ C / c₀ := by positivity
    refine ⟨?_, fun j => ?_⟩
    · have M1 := (lint_le G0 (fun X => ends_le (fun s => (HW 0 le_rfl zero_le_one s).2) X
        (RF X u₀).1) M).trans (ENNReal.ofReal_le_ofReal (sup B (by linarith)))
      rw [hx] at M1
      have L := lp_of_even (μ := μ) (z := fun X : E => (‖X‖ ^ 2, (0 : ℝ))) (by fun_prop) h0 d0 C00
        (by positivity : 0 ≤ G * (B + C / c₀)) hp hk2 hR M1
      have er : ∀ (r : ℝ) (X : E), rad r (‖X‖ ^ 2, (0 : ℝ)) = |‖X‖ ^ 2 - r| := fun r X => by
        simp [rad, sqrt_sq_eq_abs]
      simpa only [er] using L
    · have pj := prob_iter (μ := μ.prod (unif E)) (N := NL E)
        (measurable_stepK (h := h) (σ := σ) (d := d) (κ := κ) (ν := 0) (K := K)) j
      have mj := mW (lev h a j)
      have al := along (K := K) (κ := κ) (σ := σ) (d := d) h0 ha c00 (chh h h0 hh) C0 x0 W0 ST j
      have I1 : ∫⁻ s, ENNReal.ofReal (W 0 s) ∂(μ.prod (unif E)) = ∫⁻ X, ENNReal.ofReal (∫ v : Dir E, W 0 (X, v) ∂unif E) ∂μ := by
        rw [lintegral_prod _ (mW 0).ennreal_ofReal.aemeasurable]
        refine lintegral_congr fun X => ?_
        rw [ofReal_integral_eq_lintegral_ofReal (RF X u₀).1 (.of_forall fun v => W00 _)]
      have M2 : ∫⁻ s, ENNReal.ofReal (W (lev h a j) s) ∂((law (stepK h σ d κ 0 K) (NL E))^[j] (μ.prod (unif E))) ≤
          ENNReal.ofReal ((B + C / c₀) / x) := by
        rw [lint_iter measurable_stepK mj.ennreal_ofReal]
        have q1 : (1 - c₀ * h) ^ j ≤ 1 := pow_le_one₀ (by linarith [chh h h0 hh]) (by linarith [mul_pos c00 h0])
        have pt : ∀ s, (Op (stepK h σ d κ 0 K) (NL E))^[j] (fun s => ENNReal.ofReal (W (lev h a j) s)) s ≤
            ENNReal.ofReal (W 0 s) + ENNReal.ofReal (C / c₀ / x) := fun s => by
          refine (al s).trans ?_
          rw [← ENNReal.ofReal_add (W00 s) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith [mul_le_mul_of_nonneg_right q1 (W00 s)])
        calc _ ≤ ∫⁻ s, (ENNReal.ofReal (W 0 s) + ENNReal.ofReal (C / c₀ / x)) ∂(μ.prod (unif E)) := lintegral_mono pt
          _ = ∫⁻ s, ENNReal.ofReal (W 0 s) ∂(μ.prod (unif E)) + ENNReal.ofReal (C / c₀ / x) := by
              rw [lintegral_add_right _ measurable_const]; simp
          _ ≤ ENNReal.ofReal (B / x) + ENNReal.ofReal (C / c₀ / x) := by rw [I1]; gcongr
          _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      have M3 := (lint_le G0 (fun s => (HW _ (lev_nonneg h0 ha j) (lev_le j) s).2) M2).trans
        (ENNReal.ofReal_le_ofReal (sup (B + C / c₀) le_rfl))
      rw [hx] at M3
      exact lp_of_even measurable_obs h0 d0 C00 (by positivity) hp hk2 hR M3

end RTS.StepUCycle
