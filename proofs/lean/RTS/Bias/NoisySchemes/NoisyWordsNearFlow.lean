import RTS.Bias.NoisySchemes.NoisyWordOneStep
import RTS.Bias.NoisyChain.WeightedTrajectoryMean

/-!
# Noisy trajectories and the flow (paper: `prop:noisy-scheme`)

The mean square distance of a noisy trajectory from the flow is `O(h)`, uniformly in the choices of the steps and for `σ ≤
σ̄` (`near_traj`), and the mean weight is `1 + O(h)` (`mass_near`). So weighted means of a continuous function along the
noisy trajectory converge to its values along the flow (`avg_close`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.NmixNear

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasDrift
    MixtWord
  MixtLimit NmixWord NmixGrow NmixMerge NmixLocal
open CoordPath (seqL cons cons_law measurable_cons)
open BiasExp (Gr gr_one N2_tri N2_le_dist dist_sq_le amgm)
open BiasPath (N2 N2_nonneg)

section scaled

theorem pos_scale {t : ℝ} (t0 : 0 ≤ t) {l : List Sub} (hl : Pos l) : Pos (l.map (scale t)) := by
  induction l with
  | nil => trivial
  | cons s l ih => cases s <;> exact ⟨mul_nonneg t0 hl.1, ih hl.2⟩

theorem kk_scale {t : ℝ} (t0 : 0 ≤ t) {l : List Sub} (hl : ∀ s ∈ l, karc [s] ≤ 1) : ∀ s ∈ l.map (scale t), karc [s] ≤ t := by
  intro s hs
  obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
  have := karc_scale t0 [s']
  simp only [List.map_cons, List.map_nil] at this
  rw [this]; exact mul_le_of_le_one_right t0 (hl s' hs')

end scaled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- One noisy sub-move and one clean sub-move from different starts. -/
theorem one_mean (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {R S Sg : ℝ} (R0 : 0 ≤ R) (S0 : 0 ≤ S) (Sg0 : 0 ≤ Sg) :
    ∃ C, 0 ≤ C ∧ ∀ σ, |σ| ≤ Sg → ∀ s : Sub, Pos [s] → darc [s] ≤ S → karc [s] ≤ 1 → ∀ z z' : Phase E, ‖z.1‖ ≤ R → ‖z'.1‖ ≤ R →
      ∫⁻ ζ, ENNReal.ofReal (N2 (am L σ s ζ z) (st (fld (scr L)) [s] z')) ∂stdGaussian E ≤
        ENNReal.ofReal ((1 + C * (darc [s] + karc [s])) * N2 z z' + C * karc [s] ^ 2) := by
  obtain ⟨C, C0, H⟩ := BiasPath.step_mean h hD [.kick 1] R0 Sg0 (le_refl (0 : ℝ))
  refine ⟨C + (1 + S), by positivity, fun σ hσ s hs d1 k1 z z' hz hz' => ?_⟩
  have N0 := N2_nonneg z z'
  cases s with
  | drift a =>
    have a0 : 0 ≤ a := hs.1
    simp only [darc, karc, add_zero, abs_of_nonneg a0] at d1 ⊢
    have e : ∀ ζ : E, N2 (am L σ (.drift a) ζ z) (st (fld (scr L)) [.drift a] z') =
        ‖(z.1 - z'.1) + a • ((z.2 : E) - z'.2)‖ ^ 2 + ‖(z.2 : E) - z'.2‖ ^ 2 := fun ζ => by
      have e1 : z.1 + a • (z.2 : E) - (z'.1 + a • (z'.2 : E)) = (z.1 - z'.1) + a • ((z.2 : E) - z'.2) := by module
      simp only [N2, am, act, st, List.map, run, e1]
    simp only [e]
    rw [lintegral_const, measure_univ, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨p, hp⟩ : ∃ p, p = ‖z.1 - z'.1‖ := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = ‖(z.2 : E) - z'.2‖ := ⟨_, rfl⟩
    have p0 : 0 ≤ p := by rw [hp]; positivity
    have q0 : 0 ≤ q := by rw [hq]; positivity
    have k := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (z.1 - z'.1) (a • ((z.2 : E) - z'.2))) 2
    rw [norm_smul, Real.norm_of_nonneg a0, ← hp, ← hq] at k
    have eN : N2 z z' = p ^ 2 + q ^ 2 := by rw [N2, hp, hq]
    rw [eN, ← hq]
    have k2 : (p + a * q) ^ 2 ≤ p ^ 2 + a * (p ^ 2 + q ^ 2) + S * a * q ^ 2 := by
      have h1 : a * (2 * p * q) ≤ a * (p ^ 2 + q ^ 2) := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (p - q)]) a0
      have h2 : a * a * q ^ 2 ≤ S * a * q ^ 2 := by gcongr
      calc (p + a * q) ^ 2 = p ^ 2 + a * (2 * p * q) + a * a * q ^ 2 := by ring
        _ ≤ _ := by linarith
    have k3 : 0 ≤ C * a * (p ^ 2 + q ^ 2) + S * a * p ^ 2 := by positivity
    have k4 : 0 ≤ (C + (1 + S)) * 0 ^ 2 := by simp
    nlinarith
  | kick k =>
    have a0 : 0 ≤ k := hs.1
    simp only [darc, karc, add_zero, zero_add, abs_of_nonneg a0] at k1 ⊢
    have key := H k a0 k1 (fun _ => σ) (fun _ => hσ) (fun x y => by simp) 1 zero_le_one one_le_two z z' hz hz'
    have e1 : ∀ ζ : E, st (gn (scr L) (fun _ => σ) 1 ζ) ([Sub.kick 1].map (scale k)) z = am L σ (.kick k) ζ z := fun ζ => by
      simp [st, run, act, scale, am, gn, nf]
    have e2 : st (gn (scr L) (fun _ => σ) 1 0) ([Sub.kick 1].map (scale k)) z' = st (fld (scr L)) [.kick k] z' := by
      simp [st, run, act, scale, gn, fld]
    simp only [e1, e2] at key
    refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ (1 + S) * k * N2 z z' + (1 + S) * k ^ 2 := by positivity
    linarith

/-- A noisy word and the clean word from different starts, in mean square. -/
theorem near_word (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {R S Sg : ℝ} (R0 : 0 ≤ R) (S0 : 0 ≤ S) (Sg0 : 0 ≤ Sg) :
    ∃ C, 0 ≤ C ∧ ∀ σ, |σ| ≤ Sg → ∀ δ, 0 ≤ δ → ∀ l, Pos l → Ad S l → (∀ s ∈ l, karc [s] ≤ δ) → ∀ z z' : Phase E,
      ‖z.1‖ + darc l ≤ R → ‖z'.1‖ + darc l ≤ R →
        ∫⁻ ω, ENNReal.ofReal (N2 (rn L σ l ω z) (st (fld (scr L)) l z')) ∂seqL (stdGaussian E) ≤
          ENNReal.ofReal (exp (C * (darc l + karc l)) * (N2 z z' + C * (δ * karc l))) := by
  obtain ⟨C, C0, H⟩ := one_mean h hD R0 S0 Sg0
  refine ⟨C, C0, fun σ hσ δ δ0 l => ?_⟩
  induction l with
  | nil =>
    intro _ _ _ z z' _ _
    have : ∀ ω : ℕ → E, N2 (rn L σ [] ω z) (st (fld (scr L)) [] z') = N2 z z' := fun ω => rfl
    simp only [this]
    rw [lintegral_const, measure_univ, mul_one]
    simp [darc, karc]
  | cons s l ih =>
    intro hp ha hδ z z' hz hz'
    have hp1 : Pos [s] := by cases s <;> exact ⟨hp.1, trivial⟩
    have hp2 : Pos l := by cases s <;> exact hp.2
    have d0 := darc_nonneg [s]
    have d1 := darc_nonneg l
    have k0 := karc_nonneg [s]
    have k1 := karc_nonneg l
    rw [darc_cons] at hz hz'
    obtain ⟨y', hy'⟩ : ∃ y', y' = st (fld (scr L)) [s] z' := ⟨_, rfl⟩
    have ey : st (fld (scr L)) (s :: l) z' = st (fld (scr L)) l y' := by rw [hy']; rfl
    have y1 : ‖y'.1‖ ≤ ‖z'.1‖ + darc [s] := by
      have h1 := st_move (fld (scr L)) [s] z'
      rw [← hy'] at h1
      have := norm_sub_norm_le y'.1 z'.1; linarith
    have mN : Measurable fun ω : ℕ → E => ENNReal.ofReal (N2 (rn L σ (s :: l) ω z) (st (fld (scr L)) (s :: l) z')) :=
      (BiasPath.meas_N2 ((meas_rn h σ (s :: l)).1.comp measurable_prodMk_left) measurable_const).ennreal_ofReal
    rw [lint_cons mN, ey]
    have step : ∀ ζ : E, ∫⁻ ω, ENNReal.ofReal (N2 (rn L σ (s :: l) (cons (ζ, ω)) z) (st (fld (scr L)) l y')) ∂seqL
        (stdGaussian E) ≤
        ENNReal.ofReal (exp (C * (darc l + karc l))) * (ENNReal.ofReal (N2 (am L σ s ζ z) y') + ENNReal.ofReal
            (C * (δ * karc l))) := fun ζ => by
      have a1 : ‖(am L σ s ζ z).1‖ ≤ ‖z.1‖ + darc [s] := by
        have h1 := am_move (L := L) (σ := σ) s ζ z
        have := norm_sub_norm_le (am L σ s ζ z).1 z.1; linarith
      rw [← ENNReal.ofReal_add (N2_nonneg _ _) (by positivity), ← ENNReal.ofReal_mul (exp_pos _).le]
      exact ih hp2 ha.tail (fun s' hs' => hδ s' (by simp [hs'])) (am L σ s ζ z) y' (by linarith) (by linarith)
    refine (lintegral_mono step).trans ?_
    have mA : Measurable fun ζ : E => ENNReal.ofReal (N2 (am L σ s ζ z) y') :=
      (BiasPath.meas_N2 ((meas_am h σ s).1.comp measurable_prodMk_left) measurable_const).ennreal_ofReal
    rw [lintegral_const_mul _ (mA.add_const _), lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    have k := H σ hσ s hp1 (ha.head.d) (ha.s s (by simp)) z z' (by linarith) (by linarith)
    rw [← hy'] at k
    have N0 := N2_nonneg z z'
    refine (mul_le_mul_right (add_le_add_left k _) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [darc_cons s l, karc_cons s l]
    obtain ⟨p, hp'⟩ : ∃ p, p = darc [s] + karc [s] := ⟨_, rfl⟩
    have p0 : 0 ≤ p := by rw [hp']; positivity
    have e1 : exp (C * (darc [s] + darc l + (karc [s] + karc l))) = exp (C * (darc l + karc l)) * exp (C * p) := by
      rw [← exp_add, hp']; congr 1; ring
    rw [e1, mul_assoc, ← hp']
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    have x1 : 1 + C * p ≤ exp (C * p) := by linarith [add_one_le_exp (C * p)]
    have x2 : 1 ≤ exp (C * p) := one_le_exp (by positivity)
    have x3 : karc [s] ^ 2 ≤ δ * karc [s] := by rw [sq]; exact mul_le_mul_of_nonneg_right (hδ s (by simp)) k0
    have y1 := mul_le_mul_of_nonneg_right x1 N0
    have y2 := mul_le_mul_of_nonneg_left x3 C0
    have y3 : C * (δ * (karc [s] + karc l)) ≤ exp (C * p) * (C * (δ * (karc [s] + karc l))) :=
        le_mul_of_one_le_left (by positivity) x2
    calc _ ≤ exp (C * p) * N2 z z' + C * (δ * (karc [s] + karc l)) := by linarith
      _ ≤ _ := by rw [mul_add]; linarith

/-- The weighted mean depends on the values of the function on the ball that the path cannot leave. -/
theorem Ew_loc (h : Tame L m b M Γ γ) (σ : ℝ) {S : ℝ} {l : List Sub} (hl : Ad S l) {f : Phase E → ℝ} (z : Phase E) {c : ℝ}
    (H : ∀ y : Phase E, ‖y.1‖ ≤ ‖z.1‖ + S → |f y| ≤ c) : |Ew L σ l f z| ≤ c * Ew L σ l (fun _ => 1) z := by
  rw [← Ew_smul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (.of_forall fun ω => abs_nonneg _)
    (Ew_int h σ hl (f := fun _ => c * 1) ⟨measurable_const, |c|, 0, abs_nonneg _, le_rfl, fun z => by simp⟩ z)
        (.of_forall fun ω => ?_))
  dsimp only
  rw [abs_mul, abs_of_pos (exp_pos _), mul_one]
  exact mul_le_mul_of_nonneg_left (H _ (rn_norm hl.d ω z)) (exp_pos _).le

/-- **Weighted means of a continuous function** are close to its value at `q` if the end of the word is close to `q` in mean
square and the mean weight is close to one. -/
theorem avg_close (h : Tame L m b M Γ γ) {S R Sg : ℝ} (S0 : 0 ≤ S) {f : Phase E → ℝ} (cf : Continuous f) (gf : Gr f) {ε : ℝ}
    (ε0 : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ σ, |σ| ≤ Sg → ∀ l, Ad S l → ∀ z q : Phase E, ‖z.1‖ ≤ R → ‖q.1‖ ≤ R + S →
      ∫⁻ ω, ENNReal.ofReal (N2 (rn L σ l ω z) q) ∂seqL (stdGaussian E) ≤ ENNReal.ofReal δ → |Ew L σ l (fun _ => 1) z - 1| ≤ δ →
        |Ew L σ l f z - f q| ≤ ε := by
  obtain ⟨A₂, B₂, A20, B20, hM⟩ := mom h (Sg := Sg) S0 (p := 2) zero_le_two
  obtain ⟨B, B0, hB⟩ := BiasOne.phase_bdd cf (R + S)
  have cU : IsCompact (Metric.closedBall (0 : E) (R + S) ×ˢ (univ : Set (Dir E))) :=
      (isCompact_closedBall _ _).prod isCompact_univ
  have uc := cU.uniformContinuousOn_of_continuous cf.continuousOn
  obtain ⟨M₂, hM₂⟩ : ∃ M₂, M₂ = A₂ * exp (B₂ * R) := ⟨_, rfl⟩
  have M20 : 0 ≤ M₂ := by rw [hM₂]; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = ε / (2 * (M₂ + 1)) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have ηM : η / 2 * M₂ ≤ ε / 4 := by
    rw [hη]
    have : ε / (2 * (M₂ + 1)) / 2 * M₂ = ε / 4 * (M₂ / (M₂ + 1)) := by field_simp; ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = √(ε * η / 2) := ⟨_, rfl⟩
  have ε10 : 0 < ε₁ := by rw [hε₁]; exact Real.sqrt_pos.mpr (by positivity)
  have ε1sq : ε₁ ^ 2 = ε * η / 2 := by rw [hε₁]; exact Real.sq_sqrt (by positivity)
  obtain ⟨d, d0, hd⟩ := Metric.uniformContinuousOn_iff.mp uc ε₁ ε10
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = 4 * B ^ 2 / d ^ 2 := ⟨_, rfl⟩
  have c10 : 0 ≤ c₁ := by rw [hc₁]; positivity
  obtain ⟨X, hX⟩ : ∃ X, X = c₁ / (2 * η) + B + 1 := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; positivity
  refine ⟨ε / 4 / X, by positivity, fun σ hσ l hl z q hz qR hN hw => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / 4 / X := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have small : (c₁ / (2 * η) + B) * δ ≤ ε / 4 := by
    have : X * δ = ε / 4 := by rw [hδ]; field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_right (by rw [hX]; linarith) δ0
  rw [← hδ] at hN hw
  have mr : Measurable fun ω : ℕ → E => rn L σ l ω z := (meas_rn h σ l).1.comp measurable_prodMk_left
  obtain ⟨i1, i2⟩ := int_of (BiasPath.meas_N2 mr measurable_const) (fun ω => N2_nonneg _ _) δ0 hN
  obtain ⟨j1, j2⟩ := hM σ hσ l hl z
  have I1 := Ew_int h σ hl gf z
  have I2 := Ew_int h σ hl gr_one z
  have e : Ew L σ l f z - f q = (∫ ω, exp (-wn L σ l ω z) * (f (rn L σ l ω z) - f q) ∂seqL (stdGaussian E)) +
      f q * (Ew L σ l (fun _ => 1) z - 1) := by
    have e1 : ∫ ω, exp (-wn L σ l ω z) * (f (rn L σ l ω z) - f q) ∂seqL (stdGaussian E) = Ew L σ l f z - f q * Ew L σ l
        (fun _ => 1) z := by
      rw [Ew, Ew, ← integral_const_mul, ← integral_sub I1 (I2.const_mul _)]
      exact integral_congr_ae (.of_forall fun ω => by simp only []; ring)
    rw [e1]; ring
  rw [e]
  have pt : ∀ ω : ℕ → E, ‖exp (-wn L σ l ω z) * (f (rn L σ l ω z) - f q)‖ ≤
      η / 2 * exp (2 * |wn L σ l ω z|) + (ε₁ ^ 2 / (2 * η) + c₁ / (2 * η) * N2 (rn L σ l ω z) q) := fun ω => by
    obtain ⟨y, hy⟩ : ∃ y : Phase E, y = rn L σ l ω z := ⟨_, rfl⟩
    have yR : ‖y.1‖ ≤ R + S := by rw [hy]; exact (rn_norm hl.d ω z).trans (by linarith)
    rw [← hy, norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
    refine (amgm η0).trans (add_le_add ?_ ?_)
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← exp_nat_mul]
      refine exp_le_exp.mpr ?_
      push_cast; linarith [neg_le_abs (wn L σ l ω z)]
    · have n0 := N2_nonneg y q
      have h1 : |f y - f q| ^ 2 ≤ ε₁ ^ 2 + c₁ * N2 y q := by
        rcases lt_or_ge (dist y q) d with hd' | hd'
        · have := hd y ⟨by rwa [Metric.mem_closedBall, dist_zero_right], mem_univ _⟩ q
              ⟨by rwa [Metric.mem_closedBall, dist_zero_right], mem_univ _⟩ hd'
          rw [Real.dist_eq] at this
          have h2 := pow_le_pow_left₀ (abs_nonneg _) this.le 2
          have : 0 ≤ c₁ * N2 y q := by positivity
          linarith
        · have h2 : |f y - f q| ≤ 2 * B := by
            refine (abs_sub _ _).trans ?_
            linarith [hB y yR, hB q qR]
          have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
          have h4 := (pow_le_pow_left₀ d0.le hd' 2).trans (dist_sq_le y q)
          have h5 : (2 * B) ^ 2 ≤ c₁ * N2 y q := by
            rw [hc₁, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            calc (2 * B) ^ 2 * d ^ 2 = 4 * B ^ 2 * d ^ 2 := by ring
              _ ≤ _ := by gcongr
          linarith [sq_nonneg ε₁]
      calc |f y - f q| ^ 2 / (2 * η) ≤ (ε₁ ^ 2 + c₁ * N2 y q) / (2 * η) := by gcongr
        _ = _ := by ring
  have i6 : Integrable (fun ω : ℕ → E => ε₁ ^ 2 / (2 * η) + c₁ / (2 * η) * N2 (rn L σ l ω z) q) (seqL (stdGaussian E)) :=
    (integrable_const _).add (i1.const_mul (c₁ / (2 * η)))
  have i5 :
      Integrable (fun ω : ℕ → E => η / 2 * exp (2 * |wn L σ l ω z|) + (ε₁ ^ 2 / (2 * η) + c₁ / (2 * η) * N2 (rn L σ l ω z) q))
      (seqL (stdGaussian E)) := (j1.const_mul (η / 2)).add i6
  have b1 := norm_integral_le_of_norm_le i5 (.of_forall pt)
  have e5 : ∫ ω, (η / 2 * exp (2 * |wn L σ l ω z|) + (ε₁ ^ 2 / (2 * η) + c₁ / (2 * η) * N2 (rn L σ l ω z) q)) ∂seqL
      (stdGaussian E) =
      η / 2 * ∫ ω, exp (2 * |wn L σ l ω z|) ∂seqL (stdGaussian E) +
        (ε₁ ^ 2 / (2 * η) + c₁ / (2 * η) * ∫ ω, N2 (rn L σ l ω z) q ∂seqL (stdGaussian E)) := by
    rw [integral_add (j1.const_mul (η / 2)) i6, integral_add (integrable_const _) (i1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [e5, Real.norm_eq_abs] at b1
  have hz2 : A₂ * exp (B₂ * ‖z.1‖) ≤ M₂ := by rw [hM₂]; gcongr
  have b2 : η / 2 * ∫ ω, exp (2 * |wn L σ l ω z|) ∂seqL (stdGaussian E) ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_left (j2.trans hz2) (by positivity)).trans ηM
  have b3 : ε₁ ^ 2 / (2 * η) = ε / 4 := by rw [ε1sq]; field_simp; ring
  have b4 : c₁ / (2 * η) * ∫ ω, N2 (rn L σ l ω z) q ∂seqL (stdGaussian E) ≤ c₁ / (2 * η) * δ :=
      mul_le_mul_of_nonneg_left i2 (by positivity)
  have b5 : |f q * (Ew L σ l (fun _ => 1) z - 1)| ≤ B * δ := by
    rw [abs_mul]; exact mul_le_mul (hB q qR) hw (abs_nonneg _) B0
  refine (abs_add_le _ _).trans ?_
  have b6 : c₁ / (2 * η) * δ + B * δ ≤ ε / 4 := by rw [← add_mul]; exact small
  linarith

section traj

variable {J : Type*} {α : J → ℝ} {T : J → List Sub}

/-- The clean trajectories and the flow, uniformly in the choices of the steps. -/
theorem clean_near [Finite J] (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {R S : ℝ}
    (R0 : 0 ≤ R)
    (S0 : 0 ≤ S) : ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ c : List J, c.length * t ≤ S → ∀ z : Phase E, ‖z.1‖ ≤ R →
      dist (st (fld (scr L)) ((wx α T none c none).map (scale t)) z) (fl L (c.length * t) z) ≤ C * t ∧
      dist (st (fld (scr L)) ((bw α T none c).map (scale t)) z) (fl L (c.length * t) z) ≤ C * t := by
  haveI := Fintype.ofFinite J
  obtain ⟨C, C0, H⟩ := conv_mix (l := fun j => fw (α j) (T j)) (fld_lip h) (fun j => (hT j).fwd.2.2.1)
      (fun j => (hT j).fwd.2.2.2)
    (fun j => by rw [darc_pos (hT j).fwd.1]; exact (hT j).fwd.2.2.1) R S0
  obtain ⟨C₁, C₁0, H₁⟩ := kick_small h hD (R := R + (S + 1)) (by positivity)
  refine ⟨C + C₁, by positivity, fun t t0 t1 c hc z hz => ?_⟩
  have k : dist _ (fl L (c.length * t) z) ≤ _ := H t t0 t1 c hc z hz
  have e0 : st (fld (scr L)) [.kick (t * av α none)] z = z := by simp [st, run, act, av, Sampler.KK_zero]
  have e := wx_clean hT (fld (scr L)) t0 c none z
  rw [e0] at e
  rw [← e] at k
  have p1 : C * t ≤ (C + C₁) * t := mul_le_mul_of_nonneg_right (by linarith) t0
  refine ⟨k.trans p1, ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = st (fld (scr L)) ((bw α T none c).map (scale t)) z := ⟨_, rfl⟩
  have e2 : st (fld (scr L)) ((wx α T none c none).map (scale t)) z = st (fld (scr L)) [.kick (t * av α (pe none c))] y := by
    rw [wx_none, List.map_append, st_append, hy]; rfl
  have y1 : ‖y.1‖ ≤ R + (S + 1) := by
    have h1 := st_move (fld (scr L)) ((bw α T none c).map (scale t)) z
    rw [← hy] at h1
    have := norm_sub_norm_le y.1 z.1
    linarith [(bw_ad hT t0 t1 hc none).d]
  obtain ⟨a1, a2⟩ := av_bd hT (pe none c)
  have tp : t * av α (pe none c) ≤ t := mul_le_of_le_one_right t0 (by linarith)
  have k2 := (H₁ (t * av α (pe none c)) (by positivity) (tp.trans t1) y y1).2
  rw [← hy]
  rw [e2] at k
  refine (dist_triangle_left _ _ (st (fld (scr L)) [.kick (t * av α (pe none c))] y)).trans ?_
  have := mul_le_mul_of_nonneg_left tp C₁0
  linarith

/-- **The mean square distance of a noisy trajectory from the flow.** -/
theorem near_traj [Finite J] (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {R S Sg : ℝ}
    (R0 : 0 ≤ R)
    (S0 : 0 ≤ S) (Sg0 : 0 ≤ Sg) : ∃ C, 0 ≤ C ∧ ∀ σ, |σ| ≤ Sg → ∀ t, 0 ≤ t → t ≤ 1 → ∀ c : List J, c.length * t ≤ S → ∀ z :
        Phase E, ‖z.1‖ ≤ R →
      ∫⁻ ω, ENNReal.ofReal (N2 (rn L σ ((wx α T none c none).map (scale t)) ω z) (fl L (c.length * t) z)) ∂seqL
          (stdGaussian E) ≤ ENNReal.ofReal (C * t) ∧
      ∫⁻ ω, ENNReal.ofReal (N2 (rn L σ ((bw α T none c).map (scale t)) ω z) (fl L (c.length * t) z)) ∂seqL
          (stdGaussian E) ≤ ENNReal.ofReal (C * t) := by
  obtain ⟨C, C0, H⟩ := near_word h hD (R := R + (S + 1)) (S := S + 1) (by positivity) (by positivity) Sg0
  obtain ⟨C₁, C₁0, H₁⟩ := clean_near h hD hT R0 S0
  obtain ⟨X, hX⟩ : ∃ X, X = exp (C * (2 * (S + 1))) * (C * (S + 1)) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have key : ∀ σ, |σ| ≤ Sg → ∀ t, 0 ≤ t → t ≤ 1 → ∀ l, Pos l → Ad (S + 1) l → (∀ s ∈ l, karc [s] ≤ t) → ∀ z q : Phase E,
      ‖z.1‖ ≤ R →
      dist (st (fld (scr L)) l z) q ≤ C₁ * t →
        ∫⁻ ω, ENNReal.ofReal (N2 (rn L σ l ω z) q) ∂seqL (stdGaussian E) ≤ ENNReal.ofReal ((2 * X + 4 * C₁ ^ 2) * t) := by
    intro σ hσ t t0 t1 l hp ha hk z q hz hq
    have k := H σ hσ t t0 l hp ha hk z z (by linarith [ha.d]) (by linarith [ha.d])
    have e0 : N2 z z = 0 := by simp [N2]
    have k' : ∫⁻ ω, ENNReal.ofReal (N2 (rn L σ l ω z) (st (fld (scr L)) l z)) ∂seqL (stdGaussian E) ≤ ENNReal.ofReal
        (X * t) := by
      refine k.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [e0, zero_add, hX]
      have k0 := karc_nonneg l
      calc _ ≤ exp (C * (2 * (S + 1))) * (C * (t * (S + 1))) :=
            mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ha.d, ha.k]) C0))
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha.k t0) C0) (by positivity) (exp_pos _).le
        _ = _ := by ring
    have pt : ∀ ω : ℕ → E, ENNReal.ofReal (N2 (rn L σ l ω z) q) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal (N2 (rn L σ l ω z) (st (fld (scr L)) l z)) + ENNReal.ofReal (4 * C₁ ^ 2 * t) :=
            fun ω => by
      rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (mul_nonneg zero_le_two (N2_nonneg _ _)) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((N2_tri _ _ (st (fld (scr L)) l z)).trans (add_le_add le_rfl ?_))
      have h5 := N2_le_dist (st (fld (scr L)) l z) q
      have h6 := pow_le_pow_left₀ dist_nonneg hq 2
      have h7 : (C₁ * t) ^ 2 ≤ C₁ ^ 2 * t := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      linarith
    have mN : Measurable fun ω : ℕ → E => ENNReal.ofReal (N2 (rn L σ l ω z) (st (fld (scr L)) l z)) :=
      (BiasPath.meas_N2 ((meas_rn h σ l).1.comp measurable_prodMk_left) measurable_const).ennreal_ofReal
    refine (lintegral_mono pt).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ mN, lintegral_const, measure_univ, mul_one]
    refine (add_le_add_left (mul_le_mul_right k' _) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  refine ⟨2 * X + 4 * C₁ ^ 2, by positivity, fun σ hσ t t0 t1 c hc z hz => ?_⟩
  obtain ⟨p, -, -, s⟩ := wx_arc hT none none c
  obtain ⟨g1, g2⟩ := H₁ t t0 t1 c hc z hz
  have p' := p
  have s' := s
  rw [wx_none] at p' s'
  exact ⟨key σ hσ t t0 t1 _ (pos_scale t0 p) (wx_ad hT t0 t1 hc none none) (kk_scale t0 s) z _ hz g1,
    key σ hσ t t0 t1 _ (pos_scale t0 (pos_app.mp p').1) (bw_ad hT t0 t1 hc none) (kk_scale t0 fun m hm => s' m (by simp [hm]))
        z _ hz g2⟩

/-- A uniform bound of the mean weights on bounded sets. -/
theorem mass_bd (h : Tame L m b M Γ γ) {R S Sg : ℝ} (S0 : 0 ≤ S) : ∃ C, 0 ≤ C ∧ ∀ σ, |σ| ≤ Sg → ∀ l, Ad S l →
    ∀ z : Phase E, ‖z.1‖ ≤ R → 0 ≤ Ew L σ l (fun _ => 1) z ∧ Ew L σ l (fun _ => 1) z ≤ C := by
  obtain ⟨A, B, A0, B0, H⟩ := Ew_bd h (Sg := Sg) S0 (le_refl (0 : ℝ))
  refine ⟨A * exp (B * R), by positivity, fun σ hσ l hl z hz => ⟨?_, ?_⟩⟩
  · exact integral_nonneg fun ω => mul_nonneg (exp_pos _).le zero_le_one
  · have k := (H σ hσ l hl (fun _ => 1) measurable_const 1 (fun z => by simp) z).2
    rw [one_mul] at k
    refine (le_abs_self _).trans (k.trans ?_)
    gcongr

/-- **The mean weights are `1 + O(h)`**, at the ends of the trajectories and before the last kick. -/
theorem mass_near [Finite J] (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {R S Sg : ℝ}
    (R0 : 0 ≤ R)
    (S0 : 0 ≤ S) (Sg0 : 0 ≤ Sg) : ∃ C, 0 ≤ C ∧ ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ t, 0 ≤ t → t ≤ 1 → ∀ (n : ℕ) (ω : ℕ → J),
        n * t ≤ S → ∀ z : Phase E, ‖z.1‖ ≤ R →
      |Ew L σ ((wx α T none (ch n ω) none).map (scale t)) (fun _ => 1) z - 1| ≤ C * t ∧
      |Ew L σ ((bw α T none (ch n ω)).map (scale t)) (fun _ => 1) z - 1| ≤ C * t := by
  haveI := Fintype.ofFinite J
  obtain ⟨A, B, A0, B0, H⟩ := dg_grow h hD hT Sg0
  obtain ⟨P, P0, HP⟩ := mass_bd h (R := R) (S := S + 1) (Sg := Sg) (by positivity)
  obtain ⟨C₁, C₁0, H₁⟩ := kick_small h hD (R := R + (S + 1)) (by positivity)
  have grow : ∀ o : Option J, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ z : Phase E,
      |Ew L σ ([Sub.kick (av α o)].map (scale t)) (fun _ => 1) z - Ew L 0 ([Sub.kick (av α o)].map (scale t)) (fun _ => 1) z| ≤
        t ^ 3 * (A * exp (B * ‖z.1‖)) := fun o => noise_grow h hD Sg0 _ ⟨(av_bd hT o).1, trivial⟩ (by simp [dsum])
            (one_kk hT o)
  choose A₂ B₂ A₂0 B₂0 H₂ using grow
  obtain ⟨D₁, hD₁⟩ : ∃ D₁, D₁ = A * exp (B * (R + (S + 1))) := ⟨_, rfl⟩
  have D₁0 : 0 ≤ D₁ := by rw [hD₁]; positivity
  obtain ⟨D₂, hD₂⟩ : ∃ D₂, D₂ = C₁ * exp C₁ + ∑ o, A₂ o * exp (B₂ o * (R + (S + 1))) := ⟨_, rfl⟩
  have sm : 0 ≤ ∑ o, A₂ o * exp (B₂ o * (R + (S + 1))) := Finset.sum_nonneg fun o _ => mul_nonneg (A₂0 o) (exp_pos _).le
  have D₂0 : 0 ≤ D₂ := by rw [hD₂]; positivity
  refine ⟨S * (D₁ * P) + D₂ * P, by positivity, fun σ σ0 σ1 t t0 t1 n ω hn z hz => ?_⟩
  have σ' : |σ| ≤ Sg := by rwa [abs_of_nonneg σ0]
  have t2 : t ^ 2 ≤ t := by nlinarith
  have t31 : t ^ 3 ≤ t := (pow_le_pow_of_le_one t0 t1 (by norm_num : 1 ≤ 3)).trans (pow_one t).le
  have S1 : (0 : ℝ) ≤ S + 1 := by positivity
  -- the ends
  have w1 : |Ew L σ ((wx α T none (ch n ω) none).map (scale t)) (fun _ => 1) z - 1| ≤ S * (D₁ * P) * t := by
    rw [tele h hT σ t0 t1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => t ^ 3 * (D₁ * P)) fun i hi => ?_).trans ?_)
    · have hi' : (i : ℝ) * t ≤ S := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ t0) hn
        exact_mod_cast (Finset.mem_range.mp hi).le
      have a := bw_ad hT t0 t1 (c := ch i ω) (S := S) (by rw [ch_len]; exact hi') none
      have g := Ew_loc h σ a (f := dg α T L σ t (pe none (ch i ω)) (ω i)) z (c := t ^ 3 * D₁) fun y hy => by
        refine (H _ _ σ σ0 σ1 t t0 t1 y).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [hD₁]; gcongr; linarith
      refine g.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (HP σ σ' _ a z hz).2 D₁0) (by positivity)
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc (n : ℝ) * (t ^ 3 * (D₁ * P)) = (n * t) * (t ^ 2 * (D₁ * P)) := by ring
        _ ≤ S * (t * (D₁ * P)) := by gcongr
        _ = _ := by ring
  have p1 : S * (D₁ * P) * t ≤ (S * (D₁ * P) + D₂ * P) * t :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) t0
  refine ⟨w1.trans p1, ?_⟩
  -- before the last kick
  obtain ⟨o, ho⟩ : ∃ o, o = pe none (ch n ω) := ⟨_, rfl⟩
  have a := bw_ad hT t0 t1 (c := ch n ω) (S := S) (by rw [ch_len]; exact hn) none
  have a2 := wx_ad hT t0 t1 (c := ch n ω) (S := S) (by rw [ch_len]; exact hn) none none
  rw [wx_none, List.map_append, ← ho] at a2
  have e1 : Ew L σ ((wx α T none (ch n ω) none).map (scale t)) (fun _ => 1) z =
      Ew L σ ((bw α T none (ch n ω)).map (scale t)) (Ew L σ ([Sub.kick (av α o)].map (scale t)) fun _ => 1) z := by
    rw [wx_none, List.map_append, ← ho]; exact Ew_append h σ a2 gr_one z
  have g := Ew_loc h σ a (f := fun y => 1 - Ew L σ ([Sub.kick (av α o)].map (scale t)) (fun _ => 1) y) z (c := t * D₂) fun y
      hy => by
    have y1 : ‖y.1‖ ≤ R + (S + 1) := by linarith
    obtain ⟨a1, a2⟩ := av_bd hT o
    have tp : t * av α o ≤ t := mul_le_of_le_one_right t0 (by linarith)
    have k1 := (H₁ (t * av α o) (by positivity) (tp.trans t1) y y1).1
    have k2 : |en L [.kick (t * av α o)] y| ≤ C₁ * t := k1.trans (mul_le_mul_of_nonneg_left tp C₁0)
    have k3 := H₂ o t t0 t1 σ σ0 σ1 y
    have k4 := BiasSource.exp_sub_one (-en L [.kick (t * av α o)] y)
    rw [abs_neg] at k4
    have k5 : |en L [.kick (t * av α o)] y| * exp |en L [.kick (t * av α o)] y| ≤ C₁ * t * exp C₁ :=
      mul_le_mul k2 (exp_le_exp.mpr (k2.trans (mul_le_of_le_one_right C₁0 t1))) (exp_pos _).le (by positivity)
    have ek : ([Sub.kick (av α o)]).map (scale t) = [.kick (t * av α o)] := rfl
    rw [ek] at k3 ⊢
    have e0 : Ew L 0 [.kick (t * av α o)] (fun _ => 1) y = exp (-en L [.kick (t * av α o)] y) := by rw [Ew_clean, mul_one]
    rw [e0] at k3
    have k6 : t ^ 3 * (A₂ o * exp (B₂ o * ‖y.1‖)) ≤ t * ∑ o, A₂ o * exp (B₂ o * (R + (S + 1))) := by
      refine mul_le_mul t31 ?_ (mul_nonneg (A₂0 o) (exp_pos _).le) t0
      refine le_trans ?_ (Finset.single_le_sum (f := fun o => A₂ o * exp (B₂ o * (R + (S + 1))))
        (fun o _ => mul_nonneg (A₂0 o) (exp_pos _).le) (Finset.mem_univ o))
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left y1 (B₂0 o))) (A₂0 o)
    have e2 : ∀ x y : ℝ, 1 - x = -(x - y) - (y - 1) := fun x y => by ring
    rw [e2 _ (exp (-en L [.kick (t * av α o)] y))]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    have : t * D₂ = C₁ * t * exp C₁ + t * ∑ o, A₂ o * exp (B₂ o * (R + (S + 1))) := by rw [hD₂]; ring
    rw [this]; linarith
  rw [Ew_sub h σ a gr_one (Ew_gr h σ a2.right gr_one) z] at g
  have g2 := g.trans (mul_le_mul_of_nonneg_left (HP σ σ' _ a z hz).2 (by positivity))
  rw [e1] at w1
  have e3 : ∀ x y : ℝ, x - 1 = (x - y) + (y - 1) := fun x y => by ring
  rw [e3 _ (Ew L σ ((bw α T none (ch n ω)).map (scale t)) (Ew L σ ([Sub.kick (av α o)].map (scale t)) fun _ => 1) z)]
  refine (abs_add_le _ _).trans ((add_le_add g2 w1).trans (le_of_eq ?_))
  ring

end traj

end RTS.NmixNear
