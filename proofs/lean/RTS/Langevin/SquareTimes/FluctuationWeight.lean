import RTS.Langevin.SquareTimes.FluctuationDrift
import RTS.Langevin.SquareTimes.FourObservables

/-!
# A weight with a drift at the scale of the fluctuations (paper: `thm:observable-times`(i))

`weight0`: for every `p` there is a function `W ≥ 1` of the four observables that dominates the `p`-th power of their norm and whose mean
after one step is at most `λ W + K`, with `λ < 1` and `K` that do not depend on the dimension. `weight` is its square root for `2p`.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix
open scoped RealInnerProductSpace ENNReal Nat

set_option linter.unusedSectionVars false

namespace RTS.ObsWeight

open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift CoordNoise CoordPath CoordConcentration CoordStep CoordMoment IatNear
  IatLag Existence TextNoiseSym ObsState ObsDrift

section one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {h σ T d κ ν M₀ : ℝ}

theorem ex_meas (h T d M₀ : ℝ) : Measurable (ex (E := E) h T d M₀) := by unfold ex; fun_prop

/-- The mean of `ex` after one step. -/
noncomputable def eg (h σ T d κ ν M₀ : ℝ) (s : E × Dir E) : ℝ :=
  (Op (Φ h σ d κ ν) (NL E) (fun s => ENNReal.ofReal (ex h T d M₀ s)) s).toReal

theorem eg_nonneg (s : E × Dir E) : 0 ≤ eg h σ T d κ ν M₀ s := ENNReal.toReal_nonneg

theorem eg_meas : Measurable (eg (E := E) h σ T d κ ν M₀) :=
  (measurable_Op measurable_Φ (ex_meas h T d M₀).ennreal_ofReal).ennreal_toReal

theorem eg_eq (h0 : 0 < h) (hT : 0 ≤ T) (d0 : 0 ≤ d) (s : E × Dir E) :
    ENNReal.ofReal (eg h σ T d κ ν M₀ s) = Op (Φ h σ d κ ν) (NL E) (fun s => ENNReal.ofReal (ex h T d M₀ s)) s := by
  have θ0 := θT_pos hT
  refine ENNReal.ofReal_toReal (ne_top_of_le_ne_top (b := ENNReal.ofReal (rexp (θT T / (4 * h) * d * (‖s.1‖ + h - M₀))))
    ENNReal.ofReal_ne_top (Op_le fun ω => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)))
  have r : ‖(Φ h σ d κ ν (s, ω)).1‖ ≤ ‖s.1‖ + h := (step_radius h0 s ω).1
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The mean of an invariant function is invariant. -/
theorem Op_rot {f : E × Dir E → ℝ≥0∞} (mf : Measurable f) (g : E ≃ₗᵢ[ℝ] E) (hf : ∀ s, f (rotS g s) = f s) (s : E × Dir E) :
    Op (Φ h σ d κ ν) (NL E) f (rotS g s) = Op (Φ h σ d κ ν) (NL E) f s := by
  have m : Measurable fun ω : E × E => f (Φ h σ d κ ν (rotS g s, ω)) := mf.comp (measurable_Φ.comp measurable_prodMk_left)
  change ∫⁻ ω, f (Φ h σ d κ ν (rotS g s, ω)) ∂NL E = _
  rw [← (noise_inv g).lintegral_comp m]
  refine lintegral_congr fun ω => ?_
  change f (step h σ d κ ν (rotS g s) (g ω.1, g ω.2)) = f (step h σ d κ ν s ω)
  rw [step_rot, hf]

theorem ex_rot (g : E ≃ₗᵢ[ℝ] E) (s : E × Dir E) : ex h T d M₀ (rotS g s) = ex h T d M₀ s := by
  change rexp (_ * (‖g s.1‖ - M₀)) = _
  rw [g.norm_map]; rfl

theorem eg_rot (g : E ≃ₗᵢ[ℝ] E) (s : E × Dir E) : eg h σ T d κ ν M₀ (rotS g s) = eg h σ T d κ ν M₀ s := by
  unfold eg
  rw [Op_rot (ex_meas h T d M₀).ennreal_ofReal g fun s => by rw [ex_rot]]

theorem co_rot {e : E} {g : E ≃ₗᵢ[ℝ] E} (hg : g e = e) (s : E × Dir E) : co d e (rotS g s) = co d e s := by
  have a : ∀ v : E, ⟪e, g v⟫ = ⟪e, v⟫ := fun v => by conv_lhs => rw [← hg, g.inner_map_map]
  change ![d * ⟪e, g s.1⟫, d * ⟪e, g (s.2 : E)⟫] = _
  rw [a, a]; rfl

/-- The observable is bounded by the two parts of the weight. -/
theorem yy_le {R : ℝ} (d0 : 0 ≤ d) (e : E) (s : E × Dir E) : ‖yy d R e s‖ ≤ max ‖co d e s‖ (d * dist (obs s) (R, 0)) := by
  have o1 : |‖s.1‖ ^ 2 - R| ≤ dist (obs s) (R, 0) := by rw [Prod.dist_eq]; exact le_max_left _ _
  have o2 : |⟪s.1, (s.2 : E)⟫| ≤ dist (obs s) (R, 0) := by
    rw [Prod.dist_eq]
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero]; rfl
  have c1 : |d * ⟪e, s.1⟫| ≤ ‖co d e s‖ := norm_le_pi_norm (co d e s) 0
  have c2 : |d * ⟪e, (s.2 : E)⟫| ≤ ‖co d e s‖ := norm_le_pi_norm (co d e s) 1
  rw [yy, Prod.norm_def, Prod.norm_def, Prod.norm_def]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · refine le_trans ?_ (le_max_right _ _)
    change |d * ⟪s.1, (s.2 : E)⟫| ≤ _
    rw [abs_mul, abs_of_nonneg d0]; exact mul_le_mul_of_nonneg_left o2 d0
  · exact c2.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    change |d * (‖s.1‖ ^ 2 - R) / 2| ≤ _
    rw [abs_div, abs_mul, abs_of_nonneg d0, abs_two]
    have := mul_le_mul_of_nonneg_left o1 d0
    have := mul_nonneg d0 (abs_nonneg (‖s.1‖ ^ 2 - R))
    linarith
  · exact c1.trans (le_max_left _ _)

end one

variable {h σ T R : ℝ}

/-- **The exponential part.** -/
theorem exp_step (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ p : ℕ, ∃ A D₀ : ℝ, 0 ≤ A ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ),
      Par E h σ T d κ ν → D₀ ≤ d → ∀ s : E × Dir E,
        Op (Φ h σ d κ ν) (NL E) (fun s => ENNReal.ofReal (d ^ p * (ex h T d M₀ s + 3 / 2 * eg h σ T d κ ν M₀ s))) s ≤
          ENNReal.ofReal (3 / 4 * (d ^ p * (ex h T d M₀ s + 3 / 2 * eg h σ T d κ ν M₀ s)) + A) := by
  obtain ⟨rs, rs0, H⟩ := drift (T := T) h0 hσ hT 1
  have θ0 := θT_pos hT
  refine ⟨rs + 1, by positivity, fun p => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c = θT T / (4 * h) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  refine ⟨3 / 2 * (p ! / c ^ p), D1 T 1, by positivity, ?_⟩
  intro E _ _ _ _ _ d κ ν P hd s
  have d0 : 0 < d := by linarith [P.d4]
  have mΦ := measurable_Φ (E := E) (h := h) (σ := σ) (d := d) (κ := κ) (ν := ν)
  have two := H E d κ ν 1 P nrm_one hd s
  rw [← Φ_one, ← hc] at two
  obtain ⟨M₀, hM⟩ : ∃ M₀, M₀ = rs + 1 := ⟨_, rfl⟩
  rw [← hM]
  -- two steps of `ex`
  have fe : (fun s : E × Dir E => ENNReal.ofReal (ex h T d M₀ s)) =
      fun s => 0 + ENNReal.ofReal (rexp (-(c * d * M₀))) * ENNReal.ofReal (rexp (c * d * ‖s.1‖)) := by
    funext s
    rw [zero_add, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ex, ← hc]; congr 2; ring
  have o1 : Op (Φ h σ d κ ν) (NL E) (fun s => ENNReal.ofReal (ex h T d M₀ s)) =
      fun s => 0 + ENNReal.ofReal (rexp (-(c * d * M₀))) * Op (Φ h σ d κ ν) (NL E) (fun s => ENNReal.ofReal (rexp (c * d * ‖s.1‖))) s := by
    funext s; rw [fe]; exact Op_affine 0 ENNReal.ofReal_ne_top _ s
  have o2 : Op (Φ h σ d κ ν) (NL E) (Op (Φ h σ d κ ν) (NL E) (fun s => ENNReal.ofReal (ex h T d M₀ s))) s ≤
      ENNReal.ofReal (rexp (-(c * d)) + 1 / 2 * ex h T d M₀ s) := by
    rw [o1, Op_affine 0 ENNReal.ofReal_ne_top, zero_add]
    refine (mul_le_mul_right two _).trans (le_of_eq ?_)
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (exp_pos _).le (by positivity), ← ENNReal.ofReal_mul (exp_pos _).le]
    congr 1
    have e1 : rexp (-(c * d * M₀)) * rexp (c * d * rs) = rexp (-(c * d)) := by rw [← exp_add, hM]; congr 1; ring
    have e2 : rexp (-(c * d * M₀)) * rexp (c * d * ‖s.1‖) = ex h T d M₀ s := by rw [← exp_add, ex, ← hc]; congr 1; ring
    rw [mul_add, e1, mul_left_comm, e2]
  -- one step of the sum
  have me : Measurable fun s : E × Dir E => ENNReal.ofReal (ex h T d M₀ s) := (ex_meas h T d M₀).ennreal_ofReal
  have mg : Measurable fun s : E × Dir E => ENNReal.ofReal (eg h σ T d κ ν M₀ s) := eg_meas.ennreal_ofReal
  have eg0 := eg_nonneg (h := h) (σ := σ) (T := T) (d := d) (κ := κ) (ν := ν) (M₀ := M₀) s
  have ex0 := ex_pos h T d M₀ s
  have sp : ∀ s : E × Dir E, ENNReal.ofReal (d ^ p * (ex h T d M₀ s + 3 / 2 * eg h σ T d κ ν M₀ s)) =
      ENNReal.ofReal (d ^ p) * (ENNReal.ofReal (ex h T d M₀ s) + ENNReal.ofReal (3 / 2) * ENNReal.ofReal (eg h σ T d κ ν M₀ s)) :=
    fun s => by
      have := eg_nonneg (h := h) (σ := σ) (T := T) (d := d) (κ := κ) (ν := ν) (M₀ := M₀) s
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (ex_pos _ _ _ _ _).le (by positivity), ENNReal.ofReal_mul (by norm_num)]
  have egO : (fun s : E × Dir E => ENNReal.ofReal (eg h σ T d κ ν M₀ s)) =
      Op (Φ h σ d κ ν) (NL E) (fun s => ENNReal.ofReal (ex h T d M₀ s)) := funext fun s => eg_eq h0 hT d0.le s
  have st : Op (Φ h σ d κ ν) (NL E) (fun s => ENNReal.ofReal (d ^ p * (ex h T d M₀ s + 3 / 2 * eg h σ T d κ ν M₀ s))) s =
      ENNReal.ofReal (d ^ p) * (Op (Φ h σ d κ ν) (NL E) (fun s => ENNReal.ofReal (ex h T d M₀ s)) s +
        ENNReal.ofReal (3 / 2) * Op (Φ h σ d κ ν) (NL E) (fun s => ENNReal.ofReal (eg h σ T d κ ν M₀ s)) s) := by
    simp only [sp]
    have m1 : Measurable fun ω : E × E => ENNReal.ofReal (ex h T d M₀ (Φ h σ d κ ν (s, ω))) := me.comp (mΦ.comp measurable_prodMk_left)
    have m2 : Measurable fun ω : E × E => ENNReal.ofReal (eg h σ T d κ ν M₀ (Φ h σ d κ ν (s, ω))) := mg.comp (mΦ.comp measurable_prodMk_left)
    simp only [Op]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left m1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [st, egO, ← eg_eq h0 hT d0.le s]
  have dp : d ^ p * rexp (-(c * d)) ≤ p ! / c ^ p := by
    have k := Real.pow_div_factorial_le_exp (c * d) (by positivity) p
    rw [div_le_iff₀ (by positivity), mul_pow] at k
    rw [le_div_iff₀ (by positivity), exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (exp_pos _)]
    linarith
  calc _ ≤ ENNReal.ofReal (d ^ p) * (ENNReal.ofReal (eg h σ T d κ ν M₀ s) +
        ENNReal.ofReal (3 / 2) * ENNReal.ofReal (rexp (-(c * d)) + 1 / 2 * ex h T d M₀ s)) := by gcongr
    _ = ENNReal.ofReal (d ^ p * (eg h σ T d κ ν M₀ s + 3 / 2 * (rexp (-(c * d)) + 1 / 2 * ex h T d M₀ s))) := by
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add eg0 (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_nonneg (by positivity : 0 ≤ d ^ p) eg0
      nlinarith

set_option maxHeartbeats 1000000 in
/-- **A weight with a drift.** -/
theorem weight0 (S : Setup h σ T R) (p : ℕ) : ∃ lam K D₀ δ : ℝ, 0 ≤ lam ∧ lam < 1 ∧ 0 < K ∧ 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d →
      |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ e : E, ‖e‖ = 1 → ∃ W : E × Dir E → ℝ, Measurable W ∧ (∀ s, 1 ≤ W s) ∧
        (∀ g : E ≃ₗᵢ[ℝ] E, g e = e → ∀ s, W (rotS g s) = W s) ∧ (∀ s, ‖yy d R e s‖ ^ p ≤ W s) ∧
          ∀ s, ∫⁻ ω, ENNReal.ofReal (W (Φ h σ d κ ν (s, ω))) ∂NL E ≤ ENNReal.ofReal (lam * W s + K) := by
  have h0 := S.h0
  have hT := S.hT
  obtain ⟨M₀, hM, H3⟩ := exp_step h0 S.hσ hT
  obtain ⟨V₁, ρ, δ₁, V1m, V10, V1d, ρ0, ρ1, δ10, H1⟩ := rad_step h0 S.hσ hT S.half hM
  obtain ⟨V₂, r, δ₂, V2c, V2n, r0, r1, δ20, H2⟩ := dir_step h0 S.hσ hT S.hR S.fix hM
  obtain ⟨A₁, D₁, A10, H1⟩ := H1 p (1 / 8) (by norm_num)
  obtain ⟨A₂, D₂, A20, H2⟩ := H2 p (1 / 8) (by norm_num)
  obtain ⟨A₃, D₃, A30, H3⟩ := H3 p
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * A₂ / (1 - ρ) + 1 := ⟨_, rfl⟩
  have ρ' : 0 < 1 - ρ := by linarith
  have B1 : 1 ≤ B := by rw [hB]; have : 0 ≤ 2 * A₂ / (1 - ρ) := by positivity
                        linarith
  have BA : A₂ ≤ B * ((1 - ρ) / 2) := by
    rw [hB, add_mul, one_mul]
    have : 2 * A₂ / (1 - ρ) * ((1 - ρ) / 2) = A₂ := by field_simp
    linarith
  obtain ⟨lam, hl⟩ : ∃ lam, lam = max (max r ((1 + ρ) / 2)) (7 / 8) := ⟨_, rfl⟩
  have l1 : r ≤ lam := by rw [hl]; exact (le_max_left _ _).trans (le_max_left _ _)
  have l2 : (1 + ρ) / 2 ≤ lam := by rw [hl]; exact (le_max_right _ _).trans (le_max_left _ _)
  have l3 : 7 / 8 ≤ lam := by rw [hl]; exact le_max_right _ _
  have l4 : lam < 1 := by rw [hl]; exact max_lt (max_lt r1 (by linarith)) (by norm_num)
  refine ⟨lam, 1 + A₂ + B * A₁ + (1 + B) * A₃, max D₁ (max D₂ D₃), min δ₁ δ₂, by linarith, l4, by positivity,
    lt_min δ10 δ20, ?_⟩
  intro E _ _ _ _ _ d κ ν P hd hν e he
  have hd1 := (le_max_left _ _).trans hd
  have hd2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
  have hd3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hd
  have d0 : 0 < d := by linarith [P.d4]
  have mΦ := measurable_Φ (E := E) (h := h) (σ := σ) (d := d) (κ := κ) (ν := ν)
  let X₁ : E × Dir E → ℝ := fun s => V₂ (co d e s) ^ p
  let X₂ : E × Dir E → ℝ := fun s => (d * V₁ (obs s)) ^ p
  let X₃ : E × Dir E → ℝ := fun s => d ^ p * (ex h T d M₀ s + 3 / 2 * eg h σ T d κ ν M₀ s)
  have m1 : Measurable X₁ := (V2c.measurable.comp measurable_co).pow_const p
  have m2 : Measurable X₂ := ((V1m.comp measurable_obs).const_mul d).pow_const p
  have m3 : Measurable X₃ := ((ex_meas h T d M₀).add (eg_meas.const_mul _)).const_mul _
  have p1 : ∀ s, 0 ≤ X₁ s := fun s => pow_nonneg ((norm_nonneg _).trans (V2n _)) p
  have p2 : ∀ s, 0 ≤ X₂ s := fun s => pow_nonneg (mul_nonneg d0.le (V10 _)) p
  have p3 : ∀ s, 0 ≤ X₃ s := fun s => by
    have := eg_nonneg (h := h) (σ := σ) (T := T) (d := d) (κ := κ) (ν := ν) (M₀ := M₀) s
    have := ex_pos h T d M₀ s
    simp only [X₃]; positivity
  have e3 : ∀ s, d ^ p * ex h T d M₀ s ≤ X₃ s := fun s => by
    have := eg_nonneg (h := h) (σ := σ) (T := T) (d := d) (κ := κ) (ν := ν) (M₀ := M₀) s
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨fun s => 1 + X₁ s + B * X₂ s + (1 + B) * X₃ s, ?_, fun s => ?_, fun g hg s => ?_, fun s => ?_, fun s => ?_⟩
  · exact ((measurable_const.add m1).add (m2.const_mul B)).add (m3.const_mul _)
  · have := p1 s; have := mul_nonneg (by linarith : 0 ≤ B) (p2 s); have := mul_nonneg (by linarith : 0 ≤ 1 + B) (p3 s)
    linarith
  · simp only [X₁, X₂, X₃]
    rw [co_rot hg, obs_rot, ex_rot, eg_rot]
  · have a := yy_le (R := R) d0.le e s
    have q1 := mul_nonneg (by linarith : 0 ≤ 1 + B) (p3 s)
    have q2 := p1 s
    have q3 := p2 s
    have q4 : X₂ s ≤ B * X₂ s := le_mul_of_one_le_left q3 B1
    have q5 : d * dist (obs s) (R, 0) ≤ d * V₁ (obs s) := mul_le_mul_of_nonneg_left (V1d _) d0.le
    change _ ≤ 1 + X₁ s + B * X₂ s + (1 + B) * X₃ s
    rcases max_cases ‖co d e s‖ (d * dist (obs s) (R, 0)) with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1] at a
      have : ‖yy d R e s‖ ^ p ≤ X₁ s := pow_le_pow_left₀ (norm_nonneg _) (a.trans (V2n _)) p
      linarith
    · rw [h1] at a
      have : ‖yy d R e s‖ ^ p ≤ X₂ s := pow_le_pow_left₀ (norm_nonneg _) (a.trans q5) p
      linarith
  · have i1 := H2 E d κ ν P hd2 (hν.trans (min_le_right _ _)) e he s
    have i2 := H1 E d κ ν P hd1 (hν.trans (min_le_left _ _)) s
    have i3 := H3 E d κ ν P hd3 s
    change Op (Φ h σ d κ ν) (NL E) (fun s => ENNReal.ofReal (X₁ s)) s ≤ _ at i1
    change Op (Φ h σ d κ ν) (NL E) (fun s => ENNReal.ofReal (X₂ s)) s ≤ _ at i2
    change Op (Φ h σ d κ ν) (NL E) (fun s => ENNReal.ofReal (X₃ s)) s ≤ ENNReal.ofReal (3 / 4 * X₃ s + A₃) at i3
    have n1 : ∀ f : E × Dir E → ℝ, Measurable f → Measurable fun ω : E × E => ENNReal.ofReal (f (Φ h σ d κ ν (s, ω))) := fun f mf =>
      (mf.comp (mΦ.comp measurable_prodMk_left)).ennreal_ofReal
    have sp : ∀ s, ENNReal.ofReal (1 + X₁ s + B * X₂ s + (1 + B) * X₃ s) =
        1 + (ENNReal.ofReal (X₁ s) + (ENNReal.ofReal B * ENNReal.ofReal (X₂ s) + ENNReal.ofReal (1 + B) * ENNReal.ofReal (X₃ s))) := fun s => by
      have := p1 s; have := mul_nonneg (by linarith : 0 ≤ B) (p2 s); have := mul_nonneg (by linarith : 0 ≤ 1 + B) (p3 s)
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
      congr 1; ring
    have tot : ∫⁻ ω, ENNReal.ofReal (1 + X₁ (Φ h σ d κ ν (s, ω)) + B * X₂ (Φ h σ d κ ν (s, ω)) + (1 + B) * X₃ (Φ h σ d κ ν (s, ω))) ∂NL E =
        1 + (Op (Φ h σ d κ ν) (NL E) (fun s => ENNReal.ofReal (X₁ s)) s + (ENNReal.ofReal B *
          Op (Φ h σ d κ ν) (NL E) (fun s => ENNReal.ofReal (X₂ s)) s + ENNReal.ofReal (1 + B) *
            Op (Φ h σ d κ ν) (NL E) (fun s => ENNReal.ofReal (X₃ s)) s)) := by
      simp only [sp, Op]
      rw [lintegral_add_left measurable_const, lintegral_add_left (n1 X₁ m1), lintegral_add_left ((n1 X₂ m2).const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp
    refine tot.trans_le ((add_le_add_right (add_le_add i1 (add_le_add (mul_le_mul_right i2 _) (mul_le_mul_right i3 _))) _).trans ?_)
    have a1 := p1 s
    have a2 := p2 s
    have a3 := p3 s
    have a4 := e3 s
    have a5 : 0 ≤ d ^ p * ex h T d M₀ s := by have := ex_pos h T d M₀ s; positivity
    have a6 : (d * dist (obs s) (R, 0)) ^ p ≤ X₂ s :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (V1d _) d0.le) p
    have a7 : 0 ≤ (d * dist (obs s) (R, 0)) ^ p := by positivity
    change 1 + (ENNReal.ofReal (r * X₁ s + A₂ * (1 + (d * dist (obs s) (R, 0)) ^ p) + 1 / 8 * (d ^ p * ex h T d M₀ s)) +
      (ENNReal.ofReal B * ENNReal.ofReal (ρ * X₂ s + A₁ + 1 / 8 * (d ^ p * ex h T d M₀ s)) +
        ENNReal.ofReal (1 + B) * ENNReal.ofReal (3 / 4 * X₃ s + A₃))) ≤ _
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    change _ ≤ lam * (1 + X₁ s + B * X₂ s + (1 + B) * X₃ s) + _
    have b1 : r * X₁ s ≤ lam * X₁ s := mul_le_mul_of_nonneg_right l1 a1
    have b2 : A₂ * (d * dist (obs s) (R, 0)) ^ p ≤ B * ((1 - ρ) / 2) * X₂ s := mul_le_mul BA a6 a7 (by positivity)
    have b3 : B * ((1 + ρ) / 2) * X₂ s ≤ B * lam * X₂ s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l2 (by linarith)) a2
    have b4 : (1 + B) * (7 / 8) * X₃ s ≤ (1 + B) * lam * X₃ s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l3 (by linarith)) a3
    have b5 : (1 + B) * (1 / 8) * (d ^ p * ex h T d M₀ s) ≤ (1 + B) * (1 / 8) * X₃ s := mul_le_mul_of_nonneg_left a4 (by positivity)
    have b6 : 0 ≤ lam := by linarith
    linarith

/-- The mean of a square root. -/
theorem sqrt_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (mf : Measurable f)
    (f0 : ∀ ω, 0 ≤ f ω) {b : ℝ} (hb : 0 < b) (H : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal b) :
    ∫⁻ ω, ENNReal.ofReal √(f ω) ∂P ≤ ENNReal.ofReal √b := by
  have s0 : 0 < √b := sqrt_pos.mpr hb
  have pt : ∀ ω, ENNReal.ofReal √(f ω) ≤ ENNReal.ofReal (1 / (2 * √b)) * ENNReal.ofReal (f ω) + ENNReal.ofReal (√b / 2) := fun ω => by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (mul_nonneg (by positivity) (f0 ω)) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : 1 / (2 * √b) * f ω + √b / 2 = (√(f ω) ^ 2 + √b ^ 2) / (2 * √b) := by rw [sq_sqrt (f0 ω)]; field_simp
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (√(f ω) - √b)]
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
  refine (add_le_add_left (mul_le_mul_right H _) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have : b = √b * √b := (mul_self_sqrt hb.le).symm
  field_simp
  rw [sq_sqrt hb.le]; ring

end RTS.ObsWeight
