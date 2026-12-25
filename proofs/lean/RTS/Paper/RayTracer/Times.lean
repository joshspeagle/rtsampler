import RTS.Paper.RayTracer.Lemmas
import RTS.Paper.RayTracer.TimesLimit
import RTS.Concentration.GeneralCovariance.CovUniformConcentration
import RTS.Concentration.FixedStep.OrbitRadiusExpansion

/-!
# Variance and autocorrelation times (`prop:times`, Proposition 5)

The paper:

> We measure this speed by the integrated autocorrelation time `τ(g)` of a statistic `g`, in units of the time `n h` of the chain. The average of `g` over a long
> run of duration `T` has the variance `τ(g) Var_π(g)/T` […].
>
> **Proposition 5 (Variance and autocorrelation times).** Let `π = N(0, I)`, let the errors be standard normal, and run Algorithm 1 without full
> refreshes and with fixed `γ_n > 0` and `γ_r ≥ 0`. Let `γ = γ_n + γ_r`.
>
> (i) There are `h₀ > 0`, `D₀` and `C`, which depend only on `γ_n` and `γ_r`, such that the chain has a stationary distribution for `h ≤ h₀` and `D ≥ D₀`, and
> under every stationary distribution `| E |x|²/D - 1 - γ_n h/6 | ≤ C (h² + 1/D)`. (16)
>
> (ii) As `D → ∞` and then `h → 0`, the autocorrelation times under stationary distributions tend to `τ(x₁) = 2γ`, `τ(x₁²) = γ + 1/γ` and `τ(|x|²) = γ`. (17)

**Where to look.** `autocorrelation` and `autocorrelationTime` define `τ(g)`, `TimeNear` says that it is close to a number, and `times` is the proposition.
Algorithm 1 and its stationary distributions are in `Algorithm.lean`.

**Notation.** `E` is `ℝ^D`, and `dim E` and `Module.finrank ℝ E` are `D`. One pass through the loop of Algorithm 1 is `pass h γr ŝ`, and `noisy (fun y => -y) σ` is
the score of `N(0, I)` with the errors `σ ζ`. A coordinate `x₁` is `⟪e, x⟫` with a vector `e` of length one.

**Differences from the paper.**
* `τ(g)` is defined by the autocorrelations `r_k` of the values of `g` at the lag `k`, as `τ(g) = h (1 + 2 (r_1 + r_2 + …))`.
* "`D → ∞` and then `h → 0`" is written out: for every `ε > 0` there is `h₁ > 0` such that for every `h ≤ h₁` there is `D₁` such that for every `D ≥ D₁` the
  three times differ from their limits by at most `ε`, under every stationary distribution.
* The theorem also says that the sums of the autocorrelations converge absolutely.

**The conditions can hold.** They are conditions on numbers, for example `σ = √(2 γ_n/h)`, and the part (i) gives the stationary distributions.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace RTS.Paper.RayTracer

/-! ### Definitions for the statement -/

section Definitions

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]

/-- **The autocorrelation of the statistic `g` at the lag `k`**: the correlation of `g(z_0)` and `g(z_k)` for the chain `z_0, z_1, …` with the step `F`. The start
`z_0` has the distribution `μ`, and the random numbers of the steps are independent and have the distribution `ρ`. -/
noncomputable def autocorrelation (F : S → Ω → S) (ρ : Measure Ω) [IsProbabilityMeasure ρ] (μ : Measure S) (g : S → ℝ) (k : ℕ) : ℝ :=
  cov[fun q => g q.1, fun q => g (path F q.1 q.2 k); runLaw μ ρ] /
    √(Var[fun q => g q.1; runLaw μ ρ] * Var[fun q => g (path F q.1 q.2 k); runLaw μ ρ])

/-- **The integrated autocorrelation time** `τ(g) = h (1 + 2 (r_1 + r_2 + …))`, where `r_k` is the autocorrelation at the lag `k`. The factor `h` measures it
in the time `n h` of the chain. -/
noncomputable def autocorrelationTime (h : ℝ) (F : S → Ω → S) (ρ : Measure Ω) [IsProbabilityMeasure ρ] (μ : Measure S) (g : S → ℝ) : ℝ :=
  h * (1 + 2 * ∑' k : ℕ, autocorrelation F ρ μ g (k + 1))

/-- **`|τ(g) - t| ≤ ε`**, and the sum of the autocorrelations converges absolutely. -/
structure TimeNear (h : ℝ) (F : S → Ω → S) (ρ : Measure Ω) [IsProbabilityMeasure ρ] (μ : Measure S) (g : S → ℝ) (t ε : ℝ) : Prop where
  summable : Summable fun k => |autocorrelation F ρ μ g k|
  near : |autocorrelationTime h F ρ μ g - t| ≤ ε

end Definitions

/-! ### From the archive to these definitions -/

section Bridge

/-- The part (i) in the units of the paper. -/
theorem radius {γn γr : ℝ} (gn : 0 < γn) (gr : 0 ≤ γr) : ∃ h₀ D₀ C : ℝ, 0 < h₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h σ : ℝ),
      0 < h → h ≤ h₀ → D₀ ≤ dim E → 0 < σ → noiseFriction σ h = γn →
        (∃ μ, StationaryLaw (pass h γr (noisy (fun y => -y) σ)) (normalDraws E) μ) ∧
        ∀ μ, StationaryLaw (pass h γr (noisy (fun y => -y) σ)) (normalDraws E) μ →
          Integrable (fun z => ‖z.1‖ ^ 2) μ ∧ |(∫ z, ‖z.1‖ ^ 2 ∂μ) / dim E - 1 - γn * h / 6| ≤ C * (h ^ 2 + 1 / dim E) := by
  obtain ⟨h₀, D₀, C₀, Rs, h00, h01, C00, fixed, ex, -, C₁, C10, mean⟩ := StepUUniform.uniform_one gn gr
  obtain ⟨h₂, h20, C₂, C20, ser⟩ := NfxRadius.limit_radius gn.le C00
  refine ⟨min h₀ h₂, max D₀ 16, C₁ + C₂, lt_min h00 h20, fun E _ _ _ _ _ h σ h0 hh hd hσ e => ?_⟩
  have hD16 : 16 ≤ Module.finrank ℝ E := by exact_mod_cast (le_max_right D₀ 16).trans hd
  have hD : 2 ≤ Module.finrank ℝ E := by omega
  have d0 : 0 < dim E := dim_pos hD
  have s2 := sq_of_friction e
  have reg : DstarState.Reg E γn γr h σ √(dim E) (dim E / (dim E - 1)) √(2 * γr * h / dim E) :=
    ⟨par_of hD16 h0 hσ gr (refresh_level hD h0 gr), s2, by
      rw [refresh_level hD h0 gr, mul_assoc]; exact refresh_factor (mul_nonneg gr h0.le)⟩
  have hd' : D₀ ≤ √(dim E) ^ 2 := by rw [sq_sqrt d0.le]; exact (le_max_left _ _).trans hd
  have hh0 := hh.trans (min_le_left _ _)
  refine ⟨?_, fun μ hμ => ?_⟩
  · obtain ⟨μ', p, st, -⟩ := ex E h σ _ _ _ reg hh0 hd'
    exact ⟨_, (stationary_normal hD h0 γr σ).mpr ⟨μ', p, st, rfl⟩⟩
  · obtain ⟨μ', p, st, rfl⟩ := (stationary_normal hD h0 γr σ).mp hμ
    obtain ⟨int, m, -⟩ := mean E h σ _ _ _ reg hh0 hd' μ' p st
    have sq : ∀ z : Sampler.Phase E, ‖(ofScaled z).1‖ ^ 2 = dim E * ‖z.1‖ ^ 2 := fun z => by
      rw [ofScaled, norm_smul, mul_pow, Real.norm_of_nonneg (sqrt_nonneg _), sq_sqrt d0.le]
    have me : Measurable fun z : State E => ‖z.1‖ ^ 2 := by fun_prop
    refine ⟨(integrable_map_measure me.aestronglyMeasurable ofScaled_meas.aemeasurable).mpr ?_, ?_⟩
    · exact (int.const_mul (dim E)).congr (.of_forall fun z => (sq z).symm)
    · rw [integral_map ofScaled_meas.aemeasurable me.aestronglyMeasurable]
      simp only [sq]
      rw [integral_const_mul, mul_div_cancel_left₀ _ d0.ne']
      have r := (ser h σ 0 (Rs h) h0 (hh.trans (min_le_right _ _)) s2 (fixed h h0 hh0).1 ((fixed h h0 hh0).2 σ 0 s2)).1
      rw [sq_sqrt d0.le] at m
      have i0 : 0 ≤ 1 / dim E := by positivity
      have t : (∫ z, ‖z.1‖ ^ 2 ∂μ') - 1 - γn * h / 6 = (∫ z, ‖z.1‖ ^ 2 ∂μ' - Rs h) + (Rs h - (1 + γn * h / 6)) := by ring
      rw [t]
      refine (abs_add_le _ _).trans ((add_le_add m r).trans ?_)
      rw [div_eq_mul_one_div]
      nlinarith [mul_nonneg C10 (sq_nonneg h), mul_nonneg C20 i0]

open Sampler (Phase)

theorem run_eq {S Ω : Type*} (Φ : S × Ω → S) (z : S) (ω : ℕ → Ω) (k : ℕ) : GrowRuns.run (fun z w => Φ (z, w)) z ω k = CoordPath.run Φ z ω k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Φ (GrowRuns.run (fun z w => Φ (z, w)) z ω k, ω k) = Φ (CoordPath.run Φ z ω k, ω k)
    rw [ih]

section dimension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The autocorrelations in the units of the archive. -/
theorem autocorrelation_eq (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (γr σ : ℝ) {g : State E → ℝ} (mg : Measurable g)
    (μ' : Measure (Phase E)) [IsProbabilityMeasure μ'] (k : ℕ) :
    autocorrelation (pass h γr (noisy (fun y => -y) σ)) (normalDraws E) (μ'.map ofScaled) g k =
      ObsMain.cor h σ √(dim E) (dim E / (dim E - 1)) √(2 * γr * h / dim E) μ' (fun z => g (ofScaled z)) k := by
  have mF := pass_meas (E := E) h γr (noisy_meas (s := fun y : E => -y) measurable_neg σ)
  have mJ : Measurable (Prod.map ofScaled id : Phase E × (ℕ → E × E) → State E × (ℕ → E × E)) := ofScaled_meas.prodMap measurable_id
  have m0 : Measurable fun q : State E × (ℕ → E × E) => g q.1 := mg.comp measurable_fst
  have mk : Measurable fun q : State E × (ℕ → E × E) => g (path (pass h γr (noisy (fun y => -y) σ)) q.1 q.2 k) := mg.comp (path_meas mF k)
  have e : ∀ q : Phase E × (ℕ → E × E), path (pass h γr (noisy (fun y => -y) σ)) (ofScaled q.1) q.2 k =
      ofScaled (CoordPath.run (IatNear.Φ h σ √(dim E) (dim E / (dim E - 1)) √(2 * γr * h / dim E)) q.1 q.2 k) := fun q => by
    rw [← run_eq]
    exact path_map (F' := fun z w => IatNear.Φ h σ √(dim E) (dim E / (dim E - 1)) √(2 * γr * h / dim E) (z, w))
      (fun z ω => pass_scaled hD h0 γr σ id z ω) q.1 q.2 k
  rw [autocorrelation, runLaw_map ofScaled_meas, covariance_map m0.aestronglyMeasurable mk.aestronglyMeasurable mJ.aemeasurable,
    variance_map m0.aemeasurable mJ.aemeasurable, variance_map mk.aemeasurable mJ.aemeasurable]
  have e0 : (fun q : State E × (ℕ → E × E) => g q.1) ∘ (Prod.map ofScaled id : Phase E × (ℕ → E × E) → State E × (ℕ → E × E)) =
      ObsMain.val h σ √(dim E) (dim E / (dim E - 1)) √(2 * γr * h / dim E) (fun z => g (ofScaled z)) 0 := rfl
  have ek : (fun q : State E × (ℕ → E × E) => g (path (pass h γr (noisy (fun y => -y) σ)) q.1 q.2 k)) ∘
      (Prod.map ofScaled id : Phase E × (ℕ → E × E) → State E × (ℕ → E × E)) =
      ObsMain.val h σ √(dim E) (dim E / (dim E - 1)) √(2 * γr * h / dim E) (fun z => g (ofScaled z)) k := funext fun q => congrArg g (e q)
  rw [e0, ek]
  rfl

/-- A factor does not change the autocorrelations. -/
theorem cor_scale {h σ d κ ν a : ℝ} (ha : 0 < a) (μ : Measure (Phase E)) (g : Phase E → ℝ) (k : ℕ) :
    ObsMain.cor h σ d κ ν μ (fun z => a * g z) k = ObsMain.cor h σ d κ ν μ g k := by
  have v : ∀ i, ObsMain.val h σ d κ ν (fun z => a * g z) i = fun p => a * ObsMain.val h σ d κ ν g i p := fun _ => rfl
  rw [ObsMain.cor, ObsMain.cor, Langevin.corr, Langevin.corr, v, v, covariance_const_mul_left, covariance_const_mul_right, variance_const_mul,
    variance_const_mul]
  have s : ∀ x y : ℝ, √(a ^ 2 * x * (a ^ 2 * y)) = a ^ 2 * √(x * y) := fun x y => by
    rw [show a ^ 2 * x * (a ^ 2 * y) = (a ^ 2) ^ 2 * (x * y) by ring, sqrt_mul (by positivity), sqrt_sq (by positivity)]
  rw [s, ← mul_assoc, ← sq, mul_div_mul_left _ _ (pow_pos ha 2).ne']

/-- From the archive to `TimeNear`. -/
theorem timeNear_of (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (γr σ : ℝ) {g : State E → ℝ} (mg : Measurable g)
    (μ' : Measure (Phase E)) [IsProbabilityMeasure μ'] {f : Phase E → ℝ}
    (e : ∀ k, ObsMain.cor h σ √(dim E) (dim E / (dim E - 1)) √(2 * γr * h / dim E) μ' (fun z => g (ofScaled z)) k =
      ObsMain.cor h σ √(dim E) (dim E / (dim E - 1)) √(2 * γr * h / dim E) μ' f k) {t ε : ℝ}
    (s : Summable fun k => |ObsMain.cor h σ √(dim E) (dim E / (dim E - 1)) √(2 * γr * h / dim E) μ' f k|)
    (n : |h * LangevinLimit.iat (ObsMain.cor h σ √(dim E) (dim E / (dim E - 1)) √(2 * γr * h / dim E) μ' f) - t| ≤ ε) :
    TimeNear h (pass h γr (noisy (fun y => -y) σ)) (normalDraws E) (μ'.map ofScaled) g t ε := by
  have a := fun k => (autocorrelation_eq hD h0 γr σ mg μ' k).trans (e k)
  exact ⟨by simpa only [a] using s, by simpa only [autocorrelationTime, a, LangevinLimit.iat] using n⟩

end dimension

/-- The part (ii) in the units of the paper. -/
theorem three_times {γn γr : ℝ} (gn : 0 < γn) (gr : 0 ≤ γr) {ε : ℝ} (hε : 0 < ε) : ∃ h₁ : ℝ, 0 < h₁ ∧
    ∀ h σ : ℝ, 0 < h → h ≤ h₁ → 0 < σ → noiseFriction σ h = γn → ∃ D₁ : ℕ,
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E], D₁ ≤ Module.finrank ℝ E →
        ∀ μ, StationaryLaw (pass h γr (noisy (fun y => -y) σ)) (normalDraws E) μ → ∀ e : E, ‖e‖ = 1 →
          TimeNear h (pass h γr (noisy (fun y => -y) σ)) (normalDraws E) μ (fun z => ⟪e, z.1⟫) (2 * (γn + γr)) ε ∧
          TimeNear h (pass h γr (noisy (fun y => -y) σ)) (normalDraws E) μ (fun z => ⟪e, z.1⟫ ^ 2) (γn + γr + 1 / (γn + γr)) ε ∧
          TimeNear h (pass h γr (noisy (fun y => -y) σ)) (normalDraws E) μ (fun z => ‖z.1‖ ^ 2) (γn + γr) ε := by
  obtain ⟨h₁, h10, H⟩ := PaperRefresh.all_times gn gr hε
  refine ⟨h₁, h10, fun h σ h0 hh hσ hn => ?_⟩
  obtain ⟨D₀, H⟩ := H h σ (2 * γr * h) ⟨h0, hσ, sq_of_friction hn, by positivity, rfl⟩ hh
  refine ⟨max 16 ⌈D₀ ^ 2⌉₊, fun E _ _ _ _ _ hd μ hμ e he => ?_⟩
  have hD16 : 16 ≤ Module.finrank ℝ E := (le_max_left _ _).trans hd
  have hD : 2 ≤ Module.finrank ℝ E := by omega
  have d0 : 0 < dim E := dim_pos hD
  have big : D₀ ≤ √(dim E) := Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hd))
  obtain ⟨μ', p, st, rfl⟩ := (stationary_normal hD h0 γr σ).mp hμ
  obtain ⟨⟨s1, n1⟩, ⟨s2, n2⟩, s3, n3⟩ := H E _ _ _ (par_of hD16 h0 hσ gr rfl) big (refresh_level hD h0 gr) μ' p st e he
  have g0 : γn + γr ≠ 0 := by positivity
  have t2 : (1 + (γn + γr) ^ 2) / (γn + γr) = γn + γr + 1 / (γn + γr) := by field_simp; ring
  rw [t2] at n2
  have l : ∀ z : Phase E, ⟪e, (ofScaled z).1⟫ = √(dim E) * ⟪e, z.1⟫ := fun z => by rw [ofScaled, real_inner_smul_right]
  refine ⟨timeNear_of hD h0 γr σ (by fun_prop) μ' (fun k => ?_) s1 n1, timeNear_of hD h0 γr σ (by fun_prop) μ' (fun k => ?_) s2 n2,
    timeNear_of hD h0 γr σ (by fun_prop) μ' (fun k => ?_) s3 n3⟩
  · simp only [l]; rfl
  · simp only [l]; rfl
  · have q : (fun z : Phase E => ‖(ofScaled z).1‖ ^ 2) = fun z => dim E * ObsMain.fR √(dim E) e z := by
      funext z
      rw [ofScaled, norm_smul, mul_pow, Real.norm_of_nonneg (sqrt_nonneg _), sq_sqrt d0.le]; rfl
    rw [q]
    exact cor_scale d0 μ' _ k

end Bridge

/-! ### The proposition -/

/-- **Proposition 5 (Variance and autocorrelation times).** -/
theorem times {γn γr : ℝ} (gn : 0 < γn) (gr : 0 ≤ γr) :
    -- (i) For small steps and in high dimension there are stationary distributions, and under each of them `E |x|²/D` is about `1 + γ_n h/6`.
    (∃ h₀ D₀ C : ℝ, 0 < h₀ ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h σ : ℝ),
        0 < h → h ≤ h₀ → D₀ ≤ dim E → 0 < σ → noiseFriction σ h = γn →
          (∃ μ, StationaryLaw (pass h γr (noisy (fun y => -y) σ)) (normalDraws E) μ) ∧
          ∀ μ, StationaryLaw (pass h γr (noisy (fun y => -y) σ)) (normalDraws E) μ →
            Integrable (fun z => ‖z.1‖ ^ 2) μ ∧ |(∫ z, ‖z.1‖ ^ 2 ∂μ) / dim E - 1 - γn * h / 6| ≤ C * (h ^ 2 + 1 / dim E)) ∧
    -- (ii) As `D → ∞` and then `h → 0`, the three autocorrelation times converge to `2γ`, `γ + 1/γ` and `γ` with `γ = γ_n + γ_r`.
    ∀ ε : ℝ, 0 < ε → ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h σ : ℝ, 0 < h → h ≤ h₁ → 0 < σ → noiseFriction σ h = γn → ∃ D₁ : ℕ,
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E], D₁ ≤ Module.finrank ℝ E →
        ∀ μ, StationaryLaw (pass h γr (noisy (fun y => -y) σ)) (normalDraws E) μ → ∀ e : E, ‖e‖ = 1 →
          TimeNear h (pass h γr (noisy (fun y => -y) σ)) (normalDraws E) μ (fun z => ⟪e, z.1⟫) (2 * (γn + γr)) ε ∧
          TimeNear h (pass h γr (noisy (fun y => -y) σ)) (normalDraws E) μ (fun z => ⟪e, z.1⟫ ^ 2) (γn + γr + 1 / (γn + γr)) ε ∧
          TimeNear h (pass h γr (noisy (fun y => -y) σ)) (normalDraws E) μ (fun z => ‖z.1‖ ^ 2) (γn + γr) ε :=
  ⟨radius gn gr, fun _ hε => three_times gn gr hε⟩

end RTS.Paper.RayTracer
