import RTS.Concentration.UniformStep.UniformExistence

/-!
# Moments with constants that do not depend on the step, and the joint limit `D → ∞`, `h → 0` (`thm:uniform`(ii), `cor:joint`)

`uniform_rate`: at fixed frictions there are `h₀`, `D₀` and constants `C_p` such that every stationary law of the noisy
ray tracer with `h ≤ h₀` and `D ≥ D₀` satisfies `E|(R, Q) - (R_σ, 0)|^p ≤ C_p D^{-p/2}` and `E|(R, Q) - (1, 0)|^p ≤ C_p (h
+ D^{-1/2})^p`. `joint_limit` lets `h → 0` and `D → ∞` without any relation between them. `refresh_level` and `exists_reg`
say which refresh levels and dimensions the statements cover. -/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.DstarJoint

open Sampler NoisyStep StepMoments StepDrift Existence DstarState

/-- The distance of a point of the plane from `(r, 0)`. -/
noncomputable def rad (r : ℝ) (z : ℝ × ℝ) : ℝ := √((z.1 - r) ^ 2 + z.2 ^ 2)

theorem rad_nonneg (r : ℝ) (z : ℝ × ℝ) : 0 ≤ rad r z := sqrt_nonneg _

theorem rad_sq (r : ℝ) (z : ℝ × ℝ) : rad r z ^ 2 = (z.1 - r) ^ 2 + z.2 ^ 2 := sq_sqrt (by positivity)

theorem rad_le (r r' : ℝ) (z : ℝ × ℝ) : rad r' z ≤ rad r z + |r - r'| := by
  have h0 := rad_nonneg r z
  have h1 := abs_nonneg (r - r')
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h2 : |z.1 - r| ≤ rad r z := abs_le_of_sq_le_sq (by rw [rad_sq]; linarith [sq_nonneg z.2]) h0
  have h3 : (z.1 - r) * (r - r') ≤ rad r z * |r - r'| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h2 h1
  have h4 := rad_sq r z
  have h5 : |r - r'| ^ 2 = (r - r') ^ 2 := sq_abs _
  nlinarith

theorem continuous_rad (r : ℝ) : Continuous (rad r) := by unfold rad; fun_prop

/-- A power is controlled by a higher even power. -/
theorem rpow_le_one_add {t p : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p) {k : ℕ} (hk : p ≤ 2 * ((k : ℝ) + 1)) :
    t ^ p ≤ 1 + (t ^ 2) ^ (k + 1) := by
  rcases le_total t 1 with h | h
  · have h1 : t ^ p ≤ 1 := rpow_le_one ht h hp
    have h2 : 0 ≤ (t ^ 2) ^ (k + 1) := by positivity
    linarith
  · have h1 : t ^ p ≤ t ^ (2 * ((k : ℝ) + 1)) := rpow_le_rpow_of_exponent_le h hk
    have h2 : t ^ (2 * ((k : ℝ) + 1)) = (t ^ 2) ^ (k + 1) := by
      rw [← pow_mul, ← rpow_natCast]; congr 1; push_cast; ring
    rw [h2] at h1; linarith

theorem add_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) : (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h2 : 0 ≤ max a b := ha.trans (le_max_left _ _)
  have h3 : max a b ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [rpow_nonneg ha p]
    · rw [max_eq_left h]; linarith [rpow_nonneg hb p]
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := rpow_le_rpow (by positivity) h1 hp
    _ = 2 ^ p * max a b ^ p := mul_rpow (by norm_num) h2
    _ ≤ _ := by gcongr

/-- **Concentration with constants that do not depend on the step.** One `h₀`, one `D₀` and one constant for each exponent. -/
theorem uniform_rate {γn Γ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) : ∃ (h₀ D₀ C₀ : ℝ) (Rs : ℝ → ℝ), 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 ≤ C₀ ∧
    (∀ h, 0 < h → h ≤ h₀ → |Rs h - 1| ≤ C₀ * h ∧ ∀ σ T, σ ^ 2 * h = 2 * γn → Fl h σ T (Rs h, 0) = (Rs h, 0)) ∧
    ∀ p : ℝ, 0 < p → ∃ C, 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → h ≤ h₀ → D₀ ≤ d ^ 2 →
      ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ →
        ∫⁻ s, ENNReal.ofReal (rad (Rs h) (obs s) ^ p) ∂μ ≤ ENNReal.ofReal (C * (1 / d) ^ p) ∧
        ∫⁻ s, ENNReal.ofReal (rad 1 (obs s) ^ p) ∂μ ≤ ENNReal.ofReal (C * (h + 1 / d) ^ p) := by
  obtain ⟨h₀, D₀, C₀, Rs, h00, h01, C00, HR, H⟩ := DstarTheorem.dimension_rate hγ hΓ
  refine ⟨h₀, D₀, C₀, Rs, h00, h01, C00, HR, fun p hp => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge p
  obtain ⟨Ck, Ck0, H⟩ := H k
  have hk2 : p ≤ 2 * ((k : ℝ) + 1) := by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
  refine ⟨2 ^ p * (1 + Ck + C₀ ^ p), by positivity, ?_⟩
  intro E _ _ _ _ _ h σ d κ ν P hh hD μ hμ St
  have h0 := P.par.h0
  have d0 := P.dpos
  have M := H E h σ d κ ν P hh hD μ hμ St
  have two : (1 : ℝ) ≤ 2 ^ p := one_le_rpow (by norm_num) hp.le
  have ed : 0 ≤ (1 / d) ^ p := by positivity
  have mo := measurable_obs (E := E)
  have key : ∫⁻ s, ENNReal.ofReal (rad (Rs h) (obs s) ^ p) ∂μ ≤ ENNReal.ofReal ((1 + Ck) * (1 / d) ^ p) := by
    have pt : ∀ s : E × Dir E, rad (Rs h) (obs s) ^ p ≤ (1 / d) ^ p + (1 / d) ^ p * (d ^ 2) ^ (k + 1) *
        (((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) ^ (k + 1) := fun s => by
      have r0 := rad_nonneg (Rs h) (obs s)
      have a := rpow_le_one_add (t := rad (Rs h) (obs s) * d) (by positivity) hp.le hk2
      have b : rad (Rs h) (obs s) ^ p = (1 / d) ^ p * (rad (Rs h) (obs s) * d) ^ p := by
        rw [← mul_rpow (by positivity) (by positivity)]; congr 1; field_simp
      have c : ((rad (Rs h) (obs s) * d) ^ 2) ^ (k + 1) =
          (d ^ 2) ^ (k + 1) * (((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) ^ (k + 1) := by
        rw [mul_pow, rad_sq, mul_pow, mul_comm]
      rw [b]
      calc _ ≤ (1 / d) ^ p * (1 + ((rad (Rs h) (obs s) * d) ^ 2) ^ (k + 1)) := mul_le_mul_of_nonneg_left a ed
        _ = _ := by rw [c]; ring
    have m1 : Measurable fun s : E × Dir E => ENNReal.ofReal ((((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) ^ (k + 1)) := by fun_prop
    calc _ ≤ ∫⁻ s, (ENNReal.ofReal ((1 / d) ^ p) + ENNReal.ofReal ((1 / d) ^ p * (d ^ 2) ^ (k + 1)) *
          ENNReal.ofReal ((((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) ^ (k + 1))) ∂μ := by
            refine lintegral_mono fun s => ?_
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add ed (by positivity)]
            exact ENNReal.ofReal_le_ofReal (pt s)
      _ = ENNReal.ofReal ((1 / d) ^ p) + ENNReal.ofReal ((1 / d) ^ p * (d ^ 2) ^ (k + 1)) *
          ∫⁻ s, ENNReal.ofReal ((((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) ^ (k + 1)) ∂μ := by
            rw [lintegral_add_left measurable_const, lintegral_const_mul _ m1]; simp
      _ ≤ ENNReal.ofReal ((1 / d) ^ p) + ENNReal.ofReal ((1 / d) ^ p * (d ^ 2) ^ (k + 1)) *
          ENNReal.ofReal (Ck / (d ^ 2) ^ (k + 1)) := by
            gcongr
      _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add ed (by positivity)]
            congr 1; field_simp
  have c1 : 1 + Ck ≤ 2 ^ p * (1 + Ck + C₀ ^ p) := by
    have a : 0 ≤ C₀ ^ p := rpow_nonneg C00 p
    have b : 1 * (1 + Ck + C₀ ^ p) ≤ 2 ^ p * (1 + Ck + C₀ ^ p) := mul_le_mul_of_nonneg_right two (by positivity)
    linarith
  refine ⟨key.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right c1 ed)), ?_⟩
  have hR := (HR h h0 hh).1
  have C0h : 0 ≤ C₀ * h := by positivity
  have pt : ∀ s : E × Dir E, rad 1 (obs s) ^ p ≤ 2 ^ p * (C₀ * h) ^ p + 2 ^ p * rad (Rs h) (obs s) ^ p := fun s => by
    have a := (rad_le (Rs h) 1 (obs s)).trans (add_le_add_right hR _)
    have b := (rpow_le_rpow (rad_nonneg _ _) a hp.le).trans (add_rpow_le (rad_nonneg _ _) C0h hp.le)
    linarith
  have m2 : Measurable fun s : E × Dir E => ENNReal.ofReal (rad (Rs h) (obs s) ^ p) :=
    (((continuous_rad _).measurable.comp mo).pow_const p).ennreal_ofReal
  have e1 : 0 ≤ 2 ^ p * (C₀ * h) ^ p := by positivity
  calc _ ≤ ∫⁻ s, (ENNReal.ofReal (2 ^ p * (C₀ * h) ^ p) + ENNReal.ofReal (2 ^ p) *
      ENNReal.ofReal (rad (Rs h) (obs s) ^ p)) ∂μ := by
        refine lintegral_mono fun s => ?_
        rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add e1 (mul_nonneg (by positivity) (rpow_nonneg (rad_nonneg _ _) _))]
        exact ENNReal.ofReal_le_ofReal (pt s)
    _ = ENNReal.ofReal (2 ^ p * (C₀ * h) ^ p) + ENNReal.ofReal (2 ^ p) * ∫⁻ s, ENNReal.ofReal (rad (Rs h) (obs s) ^ p) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const_mul _ m2]; simp
    _ ≤ ENNReal.ofReal (2 ^ p * (C₀ * h) ^ p) + ENNReal.ofReal (2 ^ p) * ENNReal.ofReal ((1 + Ck) * (1 / d) ^ p) := by gcongr
    _ = ENNReal.ofReal (2 ^ p * (C₀ * h) ^ p + 2 ^ p * ((1 + Ck) * (1 / d) ^ p)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add e1 (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have x1 : h ^ p ≤ (h + 1 / d) ^ p := rpow_le_rpow h0.le (by linarith [(by positivity : 0 ≤ 1 / d)]) hp.le
        have x2 : (1 / d) ^ p ≤ (h + 1 / d) ^ p := rpow_le_rpow (by positivity) (by linarith) hp.le
        rw [mul_rpow C00 h0.le]
        have y1 : C₀ ^ p * h ^ p ≤ C₀ ^ p * (h + 1 / d) ^ p := mul_le_mul_of_nonneg_left x1 (rpow_nonneg C00 p)
        have y2 : (1 + Ck) * (1 / d) ^ p ≤ (1 + Ck) * (h + 1 / d) ^ p := mul_le_mul_of_nonneg_left x2 (by positivity)
        have y3 := mul_le_mul_of_nonneg_left (add_le_add y1 y2) (by positivity : (0 : ℝ) ≤ 2 ^ p)
        linarith

/-- **`cor:joint` with an explicit dimension.** For `D ≥ D₀` and `D ≥ h⁻²` the distance to the unit orbit is `O(h)` in `L^p`. -/
theorem joint {γn Γ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) : ∃ h₀ D₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧
    ∀ p : ℝ, 0 < p → ∃ C, 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → h ≤ h₀ → max D₀ (1 / h ^ 2) ≤ d ^ 2 →
      ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ →
        ∫⁻ s, ENNReal.ofReal (rad 1 (obs s) ^ p) ∂μ ≤ ENNReal.ofReal (C * h ^ p) := by
  obtain ⟨h₀, D₀, C₀, Rs, h00, h01, -, -, H⟩ := uniform_rate hγ hΓ
  refine ⟨h₀, D₀, h00, h01, fun p hp => ?_⟩
  obtain ⟨C, C0, H⟩ := H p hp
  refine ⟨C * 2 ^ p, by positivity, ?_⟩
  intro E _ _ _ _ _ h σ d κ ν P hh hD μ hμ St
  have h0 := P.par.h0
  have d0 := P.dpos
  refine (H E h σ d κ ν P hh ((le_max_left _ _).trans hD) μ hμ St).2.trans (ENNReal.ofReal_le_ofReal ?_)
  have a : 1 / d ≤ h := by
    have b := (le_max_right _ _).trans hD
    rw [div_le_iff₀ (by positivity)] at b
    rw [div_le_iff₀ d0]
    by_contra c
    have c1 : (h * d) ^ 2 < 1 := by
      have : 0 < h * d := by positivity
      nlinarith [not_le.mp c]
    nlinarith
  rw [mul_assoc, ← mul_rpow (by norm_num) h0.le]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (by linarith) hp.le) C0

/-- **The joint limit.** Along every sequence of chains with `h → 0` and `D → ∞`, with no relation between the two, and for all
stationary laws, `(R, Q) → (1, 0)` in `L^p` for every `p > 0`. -/
theorem joint_limit {γn Γ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℝ (E n)] [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
    {h σ d κ ν : ℕ → ℝ} (P : ∀ n, Reg (E n) γn Γ (h n) (σ n) (d n) (κ n) (ν n)) (hh : Tendsto h atTop (𝓝 0))
    (hd : Tendsto d atTop atTop) {μ : ∀ n, Measure (E n × Dir (E n))}
    (S : ∀ n, IsProbabilityMeasure (μ n) ∧ Stationary (h n) (σ n) (d n) (κ n) (ν n) (μ n)) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n => ∫⁻ s, ENNReal.ofReal (rad 1 (obs s) ^ p) ∂μ n) atTop (𝓝 0) := by
  obtain ⟨h₀, D₀, C₀, Rs, h00, h01, -, -, H⟩ := uniform_rate hγ hΓ
  obtain ⟨C, C0, H⟩ := H p hp
  have l1 : Tendsto (fun n => C * (h n + 1 / d n) ^ p) atTop (𝓝 0) := by
    have a : Tendsto (fun n => h n + 1 / d n) atTop (𝓝 0) := by
      simpa using hh.add (tendsto_const_nhds.div_atTop hd (a := (1 : ℝ)))
    have b := (a.rpow_const (.inr hp.le) (p := p)).const_mul C
    rwa [zero_rpow hp.ne', mul_zero] at b
  have l2 := ENNReal.tendsto_ofReal l1
  rw [ENNReal.ofReal_zero] at l2
  have d2 : Tendsto (fun n => d n ^ 2) atTop atTop := (tendsto_pow_atTop (by norm_num)).comp hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l2 (.of_forall fun _ => zero_le) ?_
  filter_upwards [hh.eventually (gt_mem_nhds h00), d2.eventually_ge_atTop D₀] with n a b
  exact (H (E n) _ _ _ _ _ (P n) a.le b (μ n) (S n).1 (S n).2).2

/-! ### Which chains are covered -/

/-- A refresh level within `h` of the level `T` with `(1 + T)^{-1/2} = 1 - γr h` is covered with `Γ = γr + 1/2`. -/
theorem refresh_level {γr h T x : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x) (e : 1 / √(1 + T) = 1 - γr * h) (hxT : |x - T| ≤ h) :
    1 - (γr + 1 / 2) * h ≤ 1 / √(1 + x) := by
  have a1 : 1 ≤ √(1 + T) := one_le_sqrt.mpr (by linarith)
  have a2 : 1 ≤ √(1 + x) := one_le_sqrt.mpr (by linarith)
  have b1 : √(1 + T) ^ 2 = 1 + T := sq_sqrt (by linarith)
  have b2 : √(1 + x) ^ 2 = 1 + x := sq_sqrt (by linarith)
  have c : 1 / √(1 + T) - 1 / √(1 + x) ≤ h / 2 := by
    have e1 : 1 / √(1 + T) - 1 / √(1 + x) = (x - T) / (√(1 + T) * √(1 + x) * (√(1 + T) + √(1 + x))) := by
      have : x - T = (√(1 + x) - √(1 + T)) * (√(1 + T) + √(1 + x)) := by nlinarith
      rw [this]; field_simp
    have h0 : 0 ≤ h := (abs_nonneg _).trans hxT
    have e2 : 2 ≤ √(1 + T) * √(1 + x) * (√(1 + T) + √(1 + x)) := by nlinarith [mul_le_mul a1 a2 zero_le_one (by positivity)]
    rw [e1, div_le_div_iff₀ (by linarith) (by norm_num)]
    have := (le_abs_self _).trans hxT
    nlinarith
  linarith

/-- The statements are not empty: at every step with `γr h < 1` and in every dimension `D ≥ 16` the parameters of the
paper satisfy the hypotheses. -/
theorem exists_reg {γn γr h : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) (h0 : 0 < h) (h1 : γr * h < 1) {N : ℕ} (hN : 16 ≤ N) :
    ∃ ν : ℝ, 1 / √(1 + ν ^ 2 * √(N : ℝ) ^ 2) = 1 - γr * h ∧
      Reg (EuclideanSpace ℝ (Fin N)) γn γr h √(2 * γn / h) √(N : ℝ) (√(N : ℝ) ^ 2 / (√(N : ℝ) ^ 2 - 1)) ν := by
  have f : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have p : 0 < 1 - γr * h := by linarith
  have p1 : (1 - γr * h) ^ 2 ≤ 1 := pow_le_one₀ p.le (by nlinarith)
  have hT : 0 ≤ 1 / (1 - γr * h) ^ 2 - 1 := by rw [sub_nonneg, le_div_iff₀ (by positivity), one_mul]; exact p1
  obtain ⟨T, eT⟩ : ∃ T, T = 1 / (1 - γr * h) ^ 2 - 1 := ⟨_, rfl⟩
  rw [← eT] at hT
  have e : √(T / N) ^ 2 * √(N : ℝ) ^ 2 = T := by rw [sq_sqrt (by positivity), sq_sqrt N0.le]; field_simp
  have e1 : 1 / √(1 + √(T / N) ^ 2 * √(N : ℝ) ^ 2) = 1 - γr * h := by
    rw [e, eT, add_sub_cancel, sqrt_div (by norm_num), sqrt_sq p.le]; simp
  refine ⟨√(T / N), e1, ⟨?_, ?_, e1.ge⟩⟩
  · refine ⟨h0, sqrt_pos.mpr (by positivity), by positivity, sqrt_nonneg _, ?_, by rw [f]; exact hN, rfl, sqrt_nonneg _, by simp⟩
    rw [f, sq_sqrt N0.le]
  · rw [sq_sqrt (by positivity)]; field_simp

end RTS.DstarJoint
