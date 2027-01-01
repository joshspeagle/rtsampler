import RTS.HighDim.ExactGradients.VarianceAtFixedStep

/-!
# Rescaled scores on a standard normal target (paper: `eq:f-rescaled`)

The target is `N(0, I)`, and the scores have the errors `σ ζ`. All scores are multiplied by `λ = 1 + σ²h²/12`, which is `factor h σ`. The chain
`rescaledPosition h σ K` makes the trajectories of `nextPosition h σ K` with these scores.

* `rescaled_trajectory`: the change of variables. In the variable `√λ x` the chain with the multiplied scores is the original chain with the step
  `√λ h` and the noise level `√λ σ`. This holds exactly, for the same random numbers.
* `rescaled_scores`: the limit of `|x|²/D` is `R(λh², λ²σ²h²)/λ`, and it differs from the limit `R(h², 0)` of the chain with exact scores and the same
  step by `σ²h⁴/240 + σ⁴h⁴/80` up to `C h⁶`, uniformly for `σ ≤ σb`.
* `printed_numbers`: at `σ² = 12` and `h = 0.1` the two terms are `0.000185`, and the shift `σ²h²/12` without the multiplication is `0.01`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.RescaledScores

open Paper.RayTracer FixedStepVariance

/-! ### The change of variables -/

section Step

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*}

/-- The state in the variable `r x`. The velocity stays. -/
def stretch (r : ℝ) (z : State E) : State E := (r • z.1, z.2)

/-- A turn with the step `r h` and the score `r g` is the turn with the step `h` and the score `r² g`. -/
theorem turn_stretch {r : ℝ} (r0 : 0 < r) (h : ℝ) (v g : E) : turn (r * h) v (r • g) = turn h v (r ^ 2 • g) := by
  have d : delta (r * h) (r • g) = delta h (r ^ 2 • g) := by
    rw [delta, delta, norm_smul, norm_smul, norm_of_nonneg r0.le, norm_of_nonneg (sq_nonneg r)]; ring
  have n : ∀ {c : ℝ}, 0 < c → ‖c • g‖⁻¹ • c • g = ‖g‖⁻¹ • g := fun {c} hc => by
    rw [norm_smul, norm_of_nonneg hc.le, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]
  have c : cosine v (r • g) = cosine v (r ^ 2 • g) := by rw [cosine, cosine, n r0, n (pow_pos r0 2)]
  unfold turn Paper.RayTracer.Z
  rw [c, d, n r0, n (pow_pos r0 2)]

theorem step_stretch {r : ℝ} (r0 : 0 < r) (h : ℝ) {s s' : E → E} (hs : ∀ y, s' (r • y) = r • s y) (z : State E) :
    step (r * h) s' (stretch r z) = stretch r (step h (fun y => r ^ 2 • s y) z) := by
  have m : mid (r * h) (stretch r z) = r • mid h z := by
    simp only [mid, stretch, smul_add, smul_smul, mul_div_assoc]
  rw [step, step, m, hs, show (stretch r z).2 = z.2 from rfl, turn_stretch r0]
  simp only [stretch, smul_add, smul_smul, mul_div_assoc]

/-- **The change of variables** for any scores. If `s' (r y) = r s(y)`, then the trajectories with the step `h`, the refresh friction `γ_r` and the
scores `r² s` are in the variable `r x` the trajectories with the step `r h`, the refresh friction `γ_r/r` and the scores `s'`, for the same random
numbers. -/
theorem trajectory_stretch (full : Bool) {r : ℝ} (r0 : 0 < r) (h γr : ℝ) {s s' : B → E → E} (hs : ∀ b y, s' b (r • y) = r • s b y) (K : ℕ)
    (z : State E) (ω : E × (ℕ → B × E)) :
    trajectory full (r * h) (γr / r) s' K (stretch r z) ω = stretch r (trajectory full h γr (fun b y => r ^ 2 • s b y) K z ω) := by
  have g : γr / r * (r * h) = γr * h := by field_simp
  have H : ∀ (z : State E) (w : B × E), Paper.RayTracer.pass (r * h) (γr / r) s' (stretch r z) w =
      stretch r (Paper.RayTracer.pass h γr (fun b y => r ^ 2 • s b y) z w) := fun z w => by
    rw [Paper.RayTracer.pass, Paper.RayTracer.pass, step_stretch r0 h (hs w.1), refresh, refresh, mul_assoc 2, g, ← mul_assoc]; rfl
  have f : (if full then fullRefresh (stretch r z) ω.1 else stretch r z) = stretch r (if full then fullRefresh z ω.1 else z) := by cases full <;> rfl
  rw [trajectory, trajectory, f, path_eq (Paper.RayTracer.pass h γr _)]
  exact path_map H _ ω.2 K

end Step

/-- **The factor** `λ = 1 + σ²h²/12` of the scores. -/
noncomputable def factor (h σ : ℝ) : ℝ := 1 + σ ^ 2 * h ^ 2 / 12

theorem factor_pos (h σ : ℝ) : 0 < factor h σ := by unfold factor; positivity

/-- **The change of variables on `N(0, I)`**: in the variable `√λ x` the trajectories with the scores `λ (-y + σ ζ)` and the step `h` are the
trajectories with the scores `-y + √λ σ ζ` and the step `√λ h`. The refresh friction `γ_r` becomes `γ_r/√λ`. -/
theorem rescaled_trajectory {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (full : Bool) (h σ γr : ℝ) (K : ℕ) (x v : E)
    (ω : E × (ℕ → E × E)) :
    trajectory full (√(factor h σ) * h) (γr / √(factor h σ)) (noisy (fun y => -y) (√(factor h σ) * σ)) K (√(factor h σ) • x, v) ω =
      (√(factor h σ) • (trajectory full h γr (fun ζ y => factor h σ • noisy (fun y => -y) σ ζ y) K (x, v) ω).1,
        (trajectory full h γr (fun ζ y => factor h σ • noisy (fun y => -y) σ ζ y) K (x, v) ω).2) := by
  have t := trajectory_stretch full (sqrt_pos.mpr (factor_pos h σ)) h γr (s := noisy (fun y : E => -y) σ)
    (s' := noisy (fun y => -y) (√(factor h σ) * σ)) (fun ζ y => by simp only [noisy, smul_add, smul_neg, smul_smul]) K (x, v) ω
  rw [sq_sqrt (factor_pos h σ).le] at t
  exact t

/-! ### The variance -/

section Chains

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The position at the end of a trajectory** from the position `x`, as `nextPosition`, if all scores are multiplied by `λ = 1 + σ²h²/12`. -/
noncomputable def rescaledPosition (h σ : ℝ) (K : ℕ) (x : E) (ω : E × (ℕ → E × E)) : E :=
  (trajectory true h 0 (fun ζ y => factor h σ • noisy (fun y => -y) σ ζ y) K (x, 0) ω).1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem next_rescaled (h σ : ℝ) (K : ℕ) (x : E) (ω : E × (ℕ → E × E)) :
    nextPosition (√(factor h σ) * h) (√(factor h σ) * σ) K (√(factor h σ) • x) ω = √(factor h σ) • rescaledPosition h σ K x ω := by
  have t := rescaled_trajectory true h σ 0 K x 0 ω
  rw [zero_div] at t
  exact congrArg Prod.fst t

theorem rescaled_meas (h σ : ℝ) (K : ℕ) : Measurable fun q : E × (E × (ℕ → E × E)) => rescaledPosition h σ K q.1 q.2 := by
  have n := noisy_meas (s := fun y : E => -y) measurable_neg σ
  have m := trajectory_meas true h 0 (s := fun ζ y : E => factor h σ • noisy (fun y => -y) σ ζ y) (n.const_smul (factor h σ)) K
  have c : Measurable fun q : E × (E × (ℕ → E × E)) => ((q.1, (0 : E)), q.2) := by fun_prop
  exact (m.comp c).fst

/-- The stationary distributions of the two chains belong to each other. -/
theorem stationary_rescaled (h σ : ℝ) (K : ℕ) (ν : Measure E) : Stationary (rescaledPosition h σ K) (trajectoryDraws E) ν ↔
    Stationary (nextPosition (√(factor h σ) * h) (√(factor h σ) * σ) K) (trajectoryDraws E) (ν.map (√(factor h σ) • ·)) := by
  have r0 := sqrt_pos.mpr (factor_pos h σ)
  have m : Measurable fun x : E => √(factor h σ) • x := measurable_const_smul _
  have back : ∀ μ : Measure E, (μ.map (√(factor h σ) • ·)).map ((√(factor h σ))⁻¹ • ·) = μ := fun μ => by
    rw [Measure.map_map (measurable_const_smul _) m]
    simp [Function.comp_def, smul_smul, inv_mul_cancel₀ r0.ne']
  have key : ∀ [IsProbabilityMeasure ν], ((ν.map (√(factor h σ) • ·)).prod (trajectoryDraws E)).map
      (fun q => nextPosition (√(factor h σ) * h) (√(factor h σ) * σ) K q.1 q.2) =
      ((ν.prod (trajectoryDraws E)).map fun q => rescaledPosition h σ K q.1 q.2).map (√(factor h σ) • ·) := by
    intro _
    have e : (ν.map (√(factor h σ) • ·)).prod (trajectoryDraws E) = (ν.prod (trajectoryDraws E)).map (Prod.map (√(factor h σ) • ·) id) := by
      rw [← Measure.map_prod_map _ _ m measurable_id, Measure.map_id]
    rw [e, Measure.map_map (next_meas _ _ K) (m.prodMap measurable_id), Measure.map_map m (rescaled_meas h σ K)]
    exact congrArg (fun f => (ν.prod (trajectoryDraws E)).map f) (funext fun q => next_rescaled h σ K q.1 q.2)
  constructor
  · rintro ⟨p, st⟩
    exact ⟨(Measure.isProbabilityMeasure_map_iff m.aemeasurable).mpr p, by rw [key, st]⟩
  · rintro ⟨p, st⟩
    have p' : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff m.aemeasurable).mp p
    refine ⟨p', ?_⟩
    rw [key] at st
    rw [← back ((ν.prod (trajectoryDraws E)).map _), st, back]

end Chains

/-- **`R = R(α, β)`**: the number `R` is the only solution of the equation of the theorem "Variance at a fixed step" with `|R - 1| ≤ 1/4`. -/
def IsVariance (α β R : ℝ) : Prop := (|R - 1| ≤ 1 / 4 ∧ Equation α β R) ∧ ∀ R', |R' - 1| ≤ 1 / 4 → Equation α β R' → R' = R

/-- **The variance of a coordinate tends to `R` as `D → ∞`** for a chain `F` of positions. In high dimensions there is a stationary distribution that
is invariant under rotations. The quotient `|x|²/D` converges to `R` in mean under every choice of stationary distributions, and if these are
invariant under rotations, then the joint distribution of `k` coordinates converges to `N(0, R I)` in total variation. -/
def LimitVariance (F : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    E → E × (ℕ → E × E) → E) (R : ℝ) : Prop :=
  (∃ D₀ : ℕ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    D₀ ≤ Module.finrank ℝ E → ∃ ν : Measure E, Stationary (F E) (trajectoryDraws E) ν ∧ ∀ g : E ≃ₗᵢ[ℝ] E, ν.map g = ν) ∧
  ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (ν : ∀ i, Measure (E i)),
    Tendsto (fun i => Module.finrank ℝ (E i)) atTop atTop → (∀ i, Stationary (F (E i)) (trajectoryDraws (E i)) (ν i)) →
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |‖x‖ ^ 2 / dim (E i) - R| ∂ν i) atTop (𝓝 0) ∧
    ((∀ (i : ℕ) (g : E i ≃ₗᵢ[ℝ] E i), (ν i).map g = ν i) → ∀ (k : ℕ) (e : ∀ i, Fin k → E i), (∀ i, Orthonormal ℝ (e i)) →
      Tendsto (fun i => tvDist ((ν i).map fun x => (WithLp.toLp 2 fun j => ⟪e i j, x⟫ : EuclideanSpace ℝ (Fin k)))
        ((stdGaussian (EuclideanSpace ℝ (Fin k))).map fun t => √R • t)) atTop (𝓝 0))

/-- The limit variance of the chain with the multiplied scores. -/
theorem limit_rescaled {h σ R : ℝ} {K : ℕ} (R0 : 0 < R)
    (H : LimitVariance (fun E _ _ _ _ _ => nextPosition (E := E) (√(factor h σ) * h) (√(factor h σ) * σ) K) R) :
    LimitVariance (fun E _ _ _ _ _ => rescaledPosition (E := E) h σ K) (R / factor h σ) := by
  have l0 := factor_pos h σ
  have r0 := sqrt_pos.mpr l0
  obtain ⟨⟨D₀, H1⟩, H2⟩ := H
  refine ⟨⟨D₀, fun E _ _ _ _ _ hD => ?_⟩, fun E _ _ _ _ _ ν dimE st => ?_⟩
  · obtain ⟨μ, st, rot⟩ := H1 E hD
    have m : Measurable fun x : E => √(factor h σ) • x := measurable_const_smul _
    have m' : Measurable fun x : E => (√(factor h σ))⁻¹ • x := measurable_const_smul _
    have e : (μ.map fun x : E => (√(factor h σ))⁻¹ • x).map (√(factor h σ) • ·) = μ := by
      rw [Measure.map_map m m']; simp [Function.comp_def, smul_smul, mul_inv_cancel₀ r0.ne']
    refine ⟨μ.map fun x => (√(factor h σ))⁻¹ • x, (stationary_rescaled h σ K _).mpr (by rw [e]; exact st), fun g => ?_⟩
    have c : (g : E → E) ∘ (fun x => (√(factor h σ))⁻¹ • x) = (fun x => (√(factor h σ))⁻¹ • x) ∘ g := by funext x; simp
    have mg : Measurable (g : E → E) := g.continuous.measurable
    rw [Measure.map_map mg m', c, ← Measure.map_map m' mg, rot g]
  have mean : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |‖x‖ ^ 2 / dim (E i) - R / factor h σ| ∂ν i) atTop (𝓝 0) := by
    have t := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (factor h σ)⁻¹)
      (H2 E (fun i => (ν i).map (√(factor h σ) • ·)) dimE fun i => (stationary_rescaled h σ K _).mp (st i)).1 (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at t
    refine t.congr fun i => ?_
    have m : Measurable fun x : E i => √(factor h σ) • x := measurable_const_smul _
    rw [lintegral_map (by fun_prop) m, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (inv_pos.mpr l0).le, norm_smul, mul_pow, norm_of_nonneg r0.le, sq_sqrt l0.le]
    nth_rewrite 1 [← abs_of_pos (inv_pos.mpr l0)]
    rw [← abs_mul]
    congr 2; field_simp
  exact ⟨mean, fun rot k e he => normal_coordinates (div_pos R0 l0) (fun i => (st i).prob) dimE mean rot he⟩

/-! ### The expansion -/

/-- The series of `R(λα, λ²β)/λ` with `λ = 1 + β/12` has the excess `αβ/240 + β²/80` over the series of `R(α, 0)`, up to third order. -/
theorem series_rescaled {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (b1 : β ≤ 1) :
    |series ((1 + β / 12) * α) ((1 + β / 12) ^ 2 * β) / (1 + β / 12) - series α 0 - (α * β / 240 + β ^ 2 / 80)| ≤ (α + β) ^ 3 := by
  have l0 : 0 < 1 + β / 12 := by positivity
  have e : series ((1 + β / 12) * α) ((1 + β / 12) ^ 2 * β) / (1 + β / 12) - series α 0 - (α * β / 240 + β ^ 2 / 80) =
      (α ^ 2 * β * (1 + β / 12) / 2160 + α * β ^ 2 * (1 + β / 12) * (1 / 6 + β / 144) / 240 -
        β ^ 3 * (1 / 2160 + 1 / 2160 + β / 17280 + β ^ 2 / 311040 + β ^ 3 / 14929920)) / (1 + β / 12) := by
    unfold series; field_simp; ring
  have p1 : 0 ≤ α ^ 2 * β := by positivity
  have p2 : 0 ≤ α * β ^ 2 := by positivity
  have p3 : 0 ≤ β ^ 3 := by positivity
  have q : (α + β) ^ 3 = α ^ 3 + 3 * (α ^ 2 * β) + 3 * (α * β ^ 2) + β ^ 3 := by ring
  have q0 : 0 ≤ α ^ 3 := by positivity
  have b2 : β ^ 2 ≤ 1 := pow_le_one₀ hβ b1
  have b3 : β ^ 3 ≤ 1 := pow_le_one₀ hβ b1
  have t1 : α ^ 2 * β * (1 + β / 12) ≤ α ^ 2 * β * 2 := by gcongr; linarith
  have t2 : α * β ^ 2 * (1 + β / 12) * (1 / 6 + β / 144) ≤ α * β ^ 2 * 2 * 1 := by gcongr <;> linarith
  have t3 : β ^ 3 * (1 / 2160 + 1 / 2160 + β / 17280 + β ^ 2 / 311040 + β ^ 3 / 14929920) ≤ β ^ 3 * 1 := by gcongr; linarith
  have u1 : 0 ≤ α ^ 2 * β * (1 + β / 12) := by positivity
  have u2 : 0 ≤ α * β ^ 2 * (1 + β / 12) * (1 / 6 + β / 144) := by positivity
  have u3 : 0 ≤ β ^ 3 * (1 / 2160 + 1 / 2160 + β / 17280 + β ^ 2 / 311040 + β ^ 3 / 14929920) := by positivity
  rw [e, abs_div, abs_of_pos l0]
  refine (div_le_self (abs_nonneg _) (by linarith)).trans ?_
  rw [q, abs_le]
  constructor <;> linarith

/-- **Rescaled scores** (`eq:f-rescaled`). The target is `N(0, I)`, the scores have the errors `σ ζ` with `0 ≤ σ ≤ σb`, and trajectories of `K` steps
with `a ≤ K h ≤ b < π/√2` begin with a full refresh. If all scores are multiplied by `λ = 1 + σ²h²/12`, the variance of a coordinate is
`R(λh², λ²σ²h²)/λ` in the limit `D → ∞`. With exact scores and the same step it is `R(h², 0)`. The difference is `σ²h⁴/240 + σ⁴h⁴/80` up to `C h⁶`,
where `C` and `h₀` depend only on `a`, `b` and `σb`. -/
theorem rescaled_scores {a b σb : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π / √2) :
    ∃ h₀, 0 < h₀ ∧ ∃ C, 0 ≤ C ∧ ∀ (h σ : ℝ) (K : ℕ), 0 < h → h ≤ h₀ → 0 ≤ σ → σ ≤ σb → a ≤ K * h → K * h ≤ b →
      ∃ R R₀, IsVariance (factor h σ * h ^ 2) (factor h σ ^ 2 * (σ ^ 2 * h ^ 2)) R ∧ IsVariance (h ^ 2) 0 R₀ ∧
        LimitVariance (fun E _ _ _ _ _ => rescaledPosition (E := E) h σ K) (R / factor h σ) ∧
        LimitVariance (fun E _ _ _ _ _ => nextPosition (E := E) h 0 K) R₀ ∧
        |R / factor h σ - R₀ - (σ ^ 2 * h ^ 4 / 240 + σ ^ 4 * h ^ 4 / 80)| ≤ C * h ^ 6 := by
  obtain ⟨b', hb', hb2⟩ := exists_between hb
  have b0 : 0 < b := ha.trans_le hab
  obtain ⟨h1, h10, C₁, C10, H⟩ := variance_at_fixed_step (σb := 2 * σb) ha (hab.trans hb'.le) hb2
  have w : 0 < 1 + σb ^ 2 := by positivity
  have d : 0 < b' - b := by linarith
  refine ⟨min (h1 / 2) (min (1 / (1 + σb ^ 2)) ((b' - b) / (b * (1 + σb ^ 2)))), by positivity, (9 * C₁ + 1) * (1 + σb ^ 2) ^ 3, by positivity,
    fun h σ K h0 hh s0 sb k0 k1 => ?_⟩
  have hh1 : h ≤ h1 / 2 := hh.trans (min_le_left _ _)
  have hh2 : h * (1 + σb ^ 2) ≤ 1 := (le_div_iff₀ w).mp (hh.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh3 : h * (b * (1 + σb ^ 2)) ≤ b' - b := (le_div_iff₀ (by positivity)).mp (hh.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hone : h ≤ 1 := by nlinarith [mul_nonneg h0.le (sq_nonneg σb)]
  have sv : σ ^ 2 ≤ σb ^ 2 := by gcongr
  have β0 : 0 ≤ σ ^ 2 * h ^ 2 := by positivity
  have β1 : σ ^ 2 * h ^ 2 ≤ h * (1 + σb ^ 2) := by
    calc σ ^ 2 * h ^ 2 = h * h * σ ^ 2 := by ring
      _ ≤ 1 * h * (1 + σb ^ 2) := by gcongr; linarith
      _ = _ := by ring
  -- the factor and its root
  have l1 : 1 ≤ factor h σ := by unfold factor; linarith
  have l0 := factor_pos h σ
  have r1 : √(factor h σ) ≤ factor h σ := sqrt_le_iff.mpr ⟨l0.le, by nlinarith⟩
  have r1' : 1 ≤ √(factor h σ) := one_le_sqrt.mpr l1
  have l2 : factor h σ ≤ 2 := by unfold factor; linarith
  have sq := sq_sqrt l0.le
  have k0' : a ≤ K * (√(factor h σ) * h) := by nlinarith
  have k1' : K * (√(factor h σ) * h) ≤ b' := by
    calc K * (√(factor h σ) * h) = K * h * √(factor h σ) := by ring
      _ ≤ b * (1 + h * (1 + σb ^ 2)) := by gcongr; exact r1.trans (by unfold factor; linarith)
      _ ≤ b' := by linarith
  obtain ⟨R, R1, Ru, Rs, Re, Rl⟩ := H (√(factor h σ) * h) (√(factor h σ) * σ) K (by positivity) (by nlinarith) (by positivity) (by nlinarith) k0' k1'
  obtain ⟨R₀, R01, R0u, R0s, R0e, R0l⟩ := H h 0 K h0 (by linarith) le_rfl (by linarith) k0 (by linarith)
  have a1 : (√(factor h σ) * h) ^ 2 = factor h σ * h ^ 2 := by rw [mul_pow, sq]
  have a2 : (√(factor h σ) * σ) ^ 2 * (factor h σ * h ^ 2) = factor h σ ^ 2 * (σ ^ 2 * h ^ 2) := by rw [mul_pow, sq]; ring
  rw [a1, a2] at R1 Ru Rs
  rw [zero_pow two_ne_zero, zero_mul] at R01 R0u R0s
  have Rp : 0 < R := by linarith [(abs_le.mp R1.1).1]
  refine ⟨R, R₀, ⟨R1, Ru⟩, ⟨R01, R0u⟩, limit_rescaled Rp ⟨Re, Rl⟩, ⟨R0e, R0l⟩, ?_⟩
  -- the expansion
  have n := series_rescaled (sq_nonneg h) β0 (β1.trans hh2)
  obtain ⟨β, hβ⟩ : ∃ β, β = σ ^ 2 * h ^ 2 := ⟨_, rfl⟩
  have fe : factor h σ = 1 + β / 12 := by rw [factor, hβ]
  have t : σ ^ 2 * h ^ 4 / 240 + σ ^ 4 * h ^ 4 / 80 = h ^ 2 * β / 240 + β ^ 2 / 80 := by rw [hβ]; ring
  rw [← hβ] at n Rs β0
  rw [t]
  rw [← fe] at n
  have α0 := sq_nonneg h
  have e1 : |R / factor h σ - series (factor h σ * h ^ 2) (factor h σ ^ 2 * β) / factor h σ| ≤ C₁ * (8 * (h ^ 2 + β) ^ 3) := by
    rw [← sub_div, abs_div, abs_of_pos l0]
    refine (div_le_self (abs_nonneg _) l1).trans (Rs.trans ?_)
    have : factor h σ * h ^ 2 + factor h σ ^ 2 * β ≤ 2 * (h ^ 2 + β) := by
      have : factor h σ ^ 2 ≤ 2 := by rw [fe]; nlinarith [β1.trans hh2]
      nlinarith
    calc C₁ * (factor h σ * h ^ 2 + factor h σ ^ 2 * β) ^ 3 ≤ C₁ * (2 * (h ^ 2 + β)) ^ 3 := by gcongr
      _ = _ := by ring
  have e2 : |series (h ^ 2) 0 - R₀| ≤ C₁ * (h ^ 2 + β) ^ 3 := by
    rw [abs_sub_comm]
    refine R0s.trans ?_
    gcongr
  have s : h ^ 2 + β ≤ (1 + σb ^ 2) * h ^ 2 := by rw [hβ]; nlinarith
  have split : R / factor h σ - R₀ - (h ^ 2 * β / 240 + β ^ 2 / 80) =
      (R / factor h σ - series (factor h σ * h ^ 2) (factor h σ ^ 2 * β) / factor h σ) +
      (series (factor h σ * h ^ 2) (factor h σ ^ 2 * β) / factor h σ - series (h ^ 2) 0 - (h ^ 2 * β / 240 + β ^ 2 / 80)) +
      (series (h ^ 2) 0 - R₀) := by ring
  rw [split]
  calc _ ≤ C₁ * (8 * (h ^ 2 + β) ^ 3) + (h ^ 2 + β) ^ 3 + C₁ * (h ^ 2 + β) ^ 3 :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e1 n)) e2)
    _ = (9 * C₁ + 1) * (h ^ 2 + β) ^ 3 := by ring
    _ ≤ (9 * C₁ + 1) * ((1 + σb ^ 2) * h ^ 2) ^ 3 := by gcongr
    _ = _ := by ring

/-- **The printed numbers.** For `σ² = 12` and `h = 0.1` the sum `σ²h⁴/240 + σ⁴h⁴/80` is `0.000185`, which rounds to `0.0002`, and the leading shift
`σ²h²/12` is `0.01`. -/
theorem printed_numbers {σ h : ℝ} (hσ : σ ^ 2 = 12) (hh : h = 0.1) :
    σ ^ 2 * h ^ 4 / 240 + σ ^ 4 * h ^ 4 / 80 = 0.000185 ∧ |(0.000185 : ℝ) - 0.0002| ≤ 0.00005 ∧ σ ^ 2 * h ^ 2 / 12 = 0.01 := by
  have h4 : σ ^ 4 = 144 := by rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, hσ]; norm_num
  rw [h4, hσ, hh]
  norm_num [abs_le]

end RTS.RescaledScores
