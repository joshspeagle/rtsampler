import RTS.Adjusted.OffShell.OffShellAdjustedChain
import RTS.Concentration.LimitMap.UniformDirectionCosine

/-!
# The chain follows the limit map until it is rejected (paper: `prop:off-shell`(v))

Let `Rt r t` be the value of `R` at the time `t` of the solution of `R' = 2q`, `q' = 1 - (R - q²)` from `(r², 0)`. If `W/h²` has the
limit `κ(r) = β̄ (r² - m(θ))`, then for large `D`

* a trajectory from `|x| ≈ r √D` with `κ(r) < 0` is accepted and ends at `|x| ≈ √(Rt r θ) √D` (`follow`),
* a chain at `|x| ≈ r √D` with `κ(r) > 0` stays where it is for any fixed number of iterations if `h` is large (`rest`),
* the acceptance rate at such a point is at most `3 exp (-c h²)` for every `c < κ(r)` (`reject_rate`),
* so the chain follows `r ↦ √(Rt r θ)` until the first radius with `κ > 0` and stays there (`path`, `from_mode`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShelNext

open Sampler FlowSteps ShadowThm ShadowDensity ShadowGauss MixtWord MixtLimit ShelPlane ShelLim ShelFlow ShelSign ShelRand ShelList ShelChain
open BiasSource (fl fld_lip)
open BiasGauss (tame_L0)
open GaussianStart (L0)

/-- `R_t` from `(r², 0)`. -/
noncomputable def Rt (r t : ℝ) : ℝ := (RadialChain.flowR 1 t (r ^ 2, 0)).1

theorem Rt_eq (r t : ℝ) : Rt r t = ShelFlow.mt r t + qq r t ^ 2 := by unfold Rt ShelFlow.mt qq; ring

theorem norm_flow (r t : ℝ) : ‖(fl (L0 : P2 → ℝ) t (ps r 0)).1‖ ^ 2 = Rt r t :=
  congrArg Prod.fst (red_flow r t)

section plane
variable {J : Type*} [Fintype J] {l : J → List Sub}

/-- The end of the trajectory in the plane. -/
theorem near_end (hl : ∀ j, Comp (l j)) (r θ : ℝ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ (K : ℕ) (ω : Fin K → J) (t ρ q : ℝ), 0 < t → t < d → |ρ - r| < d → |q| < d → |K * t - θ| < d →
      |‖(st (fld (scr (L0 : P2 → ℝ))) ((steps l ω).map (scale t)) (ps ρ q)).1‖ ^ 2 - Rt r θ| < ε := by
  obtain ⟨R, hR⟩ : ∃ R, R = |r| + 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = |θ| + 1 := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have hF := fld_lip (tame_L0 (E := P2))
  obtain ⟨C₁, C10, H₁⟩ := conv_mix hF (fun j => (hl j).ds) (fun j => (hl j).ks)
    (fun j => by rw [(hl j).pos.dsum, (hl j).ds]) R S0
  have cN : Continuous fun z : Phase P2 => ‖z.1‖ ^ 2 := by fun_prop
  have cG : Continuous fun p : ℝ × ℝ × ℝ => ‖(fl (L0 : P2 → ℝ) p.2.2 (ps p.1 p.2.1)).1‖ ^ 2 := by
    have c1 : Continuous fun p : ℝ × ℝ × ℝ => ps p.1 p.2.1 := cont_ps.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have c2 : Continuous fun p : ℝ × ℝ × ℝ => fl (L0 : P2 → ℝ) p.2.2 (ps p.1 p.2.1) :=
      (FlowMap.continuous_flow hF).comp ((continuous_snd.comp continuous_snd).prodMk c1)
    exact cN.comp c2
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.mp (cG.continuousAt (x := (r, 0, θ))) (ε / 2) (by positivity)
  haveI : CompactSpace (Dir P2) := inferInstance
  obtain ⟨δ₁, δ10, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp (((isCompact_closedBall (0 : P2) (R + S)).prod
    (isCompact_univ (X := Dir P2))).uniformContinuousOn_of_continuous cN.continuousOn) (ε / 2) (by positivity)
  obtain ⟨d, hd⟩ : ∃ d, d = min (min 1 δ) (δ₁ / (C₁ + 1)) := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; positivity
  have d1 : d ≤ 1 := by rw [hd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have d2 : d ≤ δ := by rw [hd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have d3 : d ≤ δ₁ / (C₁ + 1) := by rw [hd]; exact min_le_right _ _
  refine ⟨d, d0, d1, fun K ω t ρ q t0 td hρ hq hK => ?_⟩
  have t1 : t ≤ 1 := td.le.trans d1
  have ρR : ‖(ps ρ q).1‖ ≤ R := by
    rw [ps, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, hR]
    have := abs_sub_abs_le_abs_sub ρ r
    linarith
  have KS : ((List.ofFn ω).length : ℝ) * t ≤ S := by
    rw [List.length_ofFn, hS]
    have := (abs_lt.mp hK).2
    linarith [le_abs_self θ]
  have b := H₁ t t0.le t1 (List.ofFn ω) KS (ps ρ q) ρR
  rw [List.length_ofFn] at b
  have Kt0 : 0 ≤ (K : ℝ) * t := by positivity
  have KS' : (K : ℝ) * t ≤ S := by rwa [List.length_ofFn] at KS
  have m1 : (st (fld (scr (L0 : P2 → ℝ))) (mw l t (List.ofFn ω)) (ps ρ q)) ∈ Metric.closedBall (0 : P2) (R + S) ×ˢ (univ : Set (Dir P2)) := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_univ _⟩
    have h2 := st_move (fld (scr (L0 : P2 → ℝ))) (mw l t (List.ofFn ω)) (ps ρ q)
    rw [darc_mw t0.le (fun j => by rw [(hl j).pos.dsum, (hl j).ds])] at h2
    have := norm_le_norm_add_norm_sub' (st (fld (scr (L0 : P2 → ℝ))) (mw l t (List.ofFn ω)) (ps ρ q)).1 (ps ρ q).1
    linarith
  have m2 : (fl (L0 : P2 → ℝ) (K * t) (ps ρ q)) ∈ Metric.closedBall (0 : P2) (R + S) ×ˢ (univ : Set (Dir P2)) := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_univ _⟩
    have := FlowMap.norm_flow_le hF (K * t) (ps ρ q)
    rw [abs_of_nonneg Kt0] at this
    exact this.trans (by linarith)
  have e1 := hδ₁ _ m1 _ m2 (lt_of_le_of_lt b (by
    rw [le_div_iff₀ (by positivity)] at d3
    nlinarith))
  rw [Real.dist_eq] at e1
  have e2 := hδ (x := (ρ, q, (K : ℝ) * t)) (by
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    exact ⟨by rw [Real.dist_eq]; linarith, by rw [Real.dist_eq, sub_zero]; linarith, by rw [Real.dist_eq]; linarith⟩)
  rw [Real.dist_eq] at e2
  simp only [norm_flow] at e2
  rw [steps_scale]
  calc _ ≤ _ + _ := abs_sub_le _ (‖(fl (L0 : P2 → ℝ) (K * t) (ps ρ q)).1‖ ^ 2) _
    _ < ε := by linarith

end plane

/-- **From the plane to large `D`.** Outside of a set of velocities of small measure, the scaled state is close to `(r, 0)`. -/
theorem transfer (r : ℝ) {θ : ℝ} (θ0 : 0 < θ) {d : ℝ} (d0 : 0 < d) {ε : ℝ} (ε0 : 0 < ε) : ∃ d' : ℝ, 0 < d' ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → |√(Module.finrank ℝ E : ℝ) / √(cod E : ℝ) - 1| < d ∧
        ∀ (K : ℕ) (x : E) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d' →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d' → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d' →
          0 < h / √(cod E : ℝ) ∧ h / √(cod E : ℝ) < d ∧ |‖x‖ / √(cod E : ℝ) - r| < d ∧ |K * (h / √(cod E : ℝ)) - θ| < d ∧
            unif E {u : Dir E | d ≤ |⟪x, (u : E)⟫ / ‖x‖|} ≤ ENNReal.ofReal ε := by
  obtain ⟨M, hM⟩ : ∃ M, M = max (|r| + 1) (θ + 1) := ⟨_, rfl⟩
  have M1 : |r| + 1 ≤ M := by rw [hM]; exact le_max_left _ _
  have M2 : θ + 1 ≤ M := by rw [hM]; exact le_max_right _ _
  have M0 : 0 < M := by linarith
  have ev1 := ratio.eventually (Metric.ball_mem_nhds 1 (show 0 < min (min 1 d) (d / (4 * M)) by positivity))
  have ev2 : ∀ᶠ D : ℕ in atTop, 1 / (d ^ 2 * ε) ≤ (D : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp (ev1.and ev2)
  refine ⟨d / 8, by positivity, max D₀ 2, le_max_right _ _, ?_⟩
  intro E _ _ _ _ _ hD
  have hD2 : 2 ≤ Module.finrank ℝ E := (le_max_right _ _).trans hD
  haveI := FarRate.nontriv hD2
  have n0 := FarRate.cod_pos hD2
  obtain ⟨q1, q2⟩ := hD₀ _ ((le_max_left _ _).trans hD)
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = √(Module.finrank ℝ E : ℝ) / √(cod E : ℝ) := ⟨_, rfl⟩
  have q1' : |κ - 1| < min (min 1 d) (d / (4 * M)) := by rw [hκ]; exact q1
  have k1 : |κ - 1| < 1 := q1'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have k3 : |κ - 1| < d := q1'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have k2 : |κ - 1| * M < d / 4 := by
    have := q1'.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have sD : 0 < √(Module.finrank ℝ E : ℝ) := sqrt_pos.mpr D0
  have sn : 0 < √(cod E : ℝ) := sqrt_pos.mpr n0
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have κ2 : κ ≤ 2 := by linarith [(abs_lt.mp k1).2]
  have tr : ∀ b : ℝ, b / √(cod E : ℝ) = b / √(Module.finrank ℝ E : ℝ) * κ := fun b => by rw [hκ]; field_simp
  have close : ∀ b s : ℝ, |s| ≤ M → |b / √(Module.finrank ℝ E : ℝ) - s| ≤ d / 8 → |b / √(cod E : ℝ) - s| < d := by
    intro b s hs hb
    have e : b / √(cod E : ℝ) - s = (b / √(Module.finrank ℝ E : ℝ) - s) * κ + s * (κ - 1) := by rw [tr]; ring
    rw [e]
    calc _ ≤ |(b / √(Module.finrank ℝ E : ℝ) - s) * κ| + |s * (κ - 1)| := abs_add_le _ _
      _ ≤ d / 8 * 2 + M * |κ - 1| := by
        rw [abs_mul, abs_mul, abs_of_pos κ0]
        gcongr
      _ < d := by linarith
  refine ⟨by rw [← hκ]; exact k3, ?_⟩
  intro K x h h0 h1 hx hK
  refine ⟨by positivity, ?_, close _ _ (by linarith) hx, ?_, ?_⟩
  · rw [tr]
    calc _ ≤ d / 8 * 2 := mul_le_mul h1 κ2 κ0.le (by positivity)
      _ < d := by linarith
  · rw [← mul_div_assoc]
    exact close _ _ (by rw [abs_of_pos θ0]; linarith) hK
  rcases eq_or_ne x 0 with rfl | hx0
  · have : {u : Dir E | d ≤ |⟪(0 : E), (u : E)⟫ / ‖(0 : E)‖|} = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu => ?_
      simp only [mem_setOf_eq, inner_zero_left, zero_div, abs_zero] at hu
      linarith
    rw [this, measure_empty]; exact zero_le
  · have xp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have he : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ xp.ne']
    have e : {u : Dir E | d ≤ |⟪x, (u : E)⟫ / ‖x‖|} = {u : Dir E | d ≤ |⟪(u : E), ‖x‖⁻¹ • x⟫|} := by
      ext u
      rw [mem_setOf_eq, mem_setOf_eq, inner_smul_right, real_inner_comm, div_eq_inv_mul]
    rw [e]
    refine (cheb he d0).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ (by positivity)] at q2 ⊢
    linarith

/-- **Rejection with a rate.** For every `c < β (r² - m(θ))` the acceptance rate is at most `3 e^{-c h²}` if `D` is
large, `h/√D` small, `|x|/√D` close to `r` and `K h/√D` close to `θ`. -/
theorem reject_rate {J : Type*} [Fintype J] {l : J → List Sub} (hl : ∀ j, Comp (l j)) {β : ℝ}
    (hβ : ∀ j, ShadowWord.beta (l j) = β) {r θ c : ℝ} (θ0 : 0 < θ) (c0 : 0 < c)
    (hc : c < β * (r ^ 2 - ShelFlow.mt r θ)) : ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (ω : Fin K → J) (x : E) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          rate ((steps l ω).map (scale h)) x ≤ ENNReal.ofReal (3 * exp (-(c * h ^ 2))) := by
  have ε0 := half_pos (sub_pos.mpr hc)
  have cm : ContinuousAt (fun s => β * (r ^ 2 - ShelFlow.mt r s)) θ :=
    (continuousAt_const.sub (dm r θ).continuousAt).const_mul β
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.mp cm _ ε0
  obtain ⟨d₁, d10, d11, H⟩ := ShelList.near hl r (show 0 < θ + 1 by positivity) ε0
  obtain ⟨d, d0, dd, dδ⟩ : ∃ d, 0 < d ∧ d ≤ d₁ ∧ d ≤ δ := ⟨min d₁ δ, lt_min d10 δ0, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨d', d'0, D₀, hD₀, T⟩ := transfer r θ0 d0 one_pos
  refine ⟨min d' (d / (2 * √c)), by positivity, D₀, hD₀, fun E _ _ _ _ _ hD K ω x h h0 h1 hx hK => ?_⟩
  have hD2 := hD₀.trans hD
  have := FarRate.nontriv hD2
  have n0 := FarRate.cod_pos hD2
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨-, T⟩ := T E hD
  obtain ⟨t0, td, c1, c2, -⟩ := T K x h h0 (h1.trans (min_le_left _ _)) (hx.trans (min_le_left _ _))
    (hK.trans (min_le_left _ _))
  obtain ⟨t, ht⟩ : ∃ t, t = h / √(cod E : ℝ) := ⟨_, rfl⟩
  rw [← ht] at t0 td c2
  obtain ⟨B, hB⟩ : ∃ B : Set (Dir E), B = {u : Dir E | d ≤ |⟪x, (u : E)⟫ / ‖x‖|} := ⟨_, rfl⟩
  have mB : MeasurableSet B := by rw [hB]; exact measurableSet_le measurable_const (by fun_prop)
  -- outside of `B` the energy error is at least `c h²`
  have key : ∀ u ∉ B, c * h ^ 2 ≤ en L0 ((steps l ω).map (scale h)) (x, u) := fun u hu => by
    rw [hB, mem_ofPred_eq, not_le] at hu
    have p := plane n0 cod_P2 (steps l ω) h (x, u) (ps (‖x‖ / √(cod E : ℝ)) (⟪x, (u : E)⟫ / ‖x‖))
      (by rw [ps_norm, div_pow, sq_sqrt n0.le]) (by
        rw [ps_inner _ (hu.le.trans (dd.trans d11))]
        rcases eq_or_ne x 0 with rfl | hx0
        · simp
        · have := norm_ne_zero_iff.mpr hx0
          field_simp)
    have a := (abs_lt.mp (H K ω t _ _ t0 (td.trans_le dd) (c1.trans_le dd) (hu.trans_le dd)
      (by linarith [(abs_lt.mp c2).2]))).1
    have b := (abs_lt.mp (hδ (x := K * t) (by rw [Real.dist_eq]; exact c2.trans_le dδ))).1
    rw [kap_one hβ] at a
    have a' : c < en L0 ((steps l ω).map (scale t)) (ps (‖x‖ / √(cod E : ℝ)) (⟪x, (u : E)⟫ / ‖x‖)) / t ^ 2 := by linarith
    rw [lt_div_iff₀ (by positivity)] at a'
    have e : h ^ 2 = (cod E : ℝ) * t ^ 2 := by rw [ht, div_pow, sq_sqrt n0.le]; field_simp
    rw [p, ← ht, e]
    nlinarith
  have hBm : unif E B ≤ ENNReal.ofReal (√2 * exp (-(c * h ^ 2))) := by
    rcases eq_or_ne x 0 with rfl | hx0
    · have : B = ∅ := eq_empty_of_forall_notMem fun u hu => by
        rw [hB, mem_ofPred_eq, norm_zero, div_zero, abs_zero] at hu; exact hu.not_gt d0
      rw [this, measure_empty]; exact zero_le
    have he : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
    have s : B = {u : Dir E | d ≤ |⟪(u : E), ‖x‖⁻¹ • x⟫|} := by
      rw [hB]; simp only [real_inner_smul_right, real_inner_comm, div_eq_inv_mul]
    rw [s]
    refine (RadiusCos.cos_tail he d0.le).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    have := h1.trans (min_le_right _ _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at this
    have := pow_le_pow_left₀ (by positivity) this 2
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt c0.le, sq_sqrt D0.le] at this
    linarith
  calc rate ((steps l ω).map (scale h)) x ≤ ∫⁻ u, (ENNReal.ofReal (exp (-(c * h ^ 2))) + B.indicator 1 u) ∂unif E := by
        refine lintegral_mono fun u => ?_
        by_cases hu : u ∈ B
        · rw [indicator_of_mem hu]; exact (acc_le _ _).trans le_add_self
        · exact (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (exp_le_exp.mpr (neg_le_neg (key u hu))))).trans le_self_add
    _ = ENNReal.ofReal (exp (-(c * h ^ 2))) + unif E B := by
        rw [lintegral_add_left measurable_const, lintegral_indicator_one mB]; simp
    _ ≤ ENNReal.ofReal (exp (-(c * h ^ 2))) + ENNReal.ofReal (√2 * exp (-(c * h ^ 2))) := by gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        have : √(2 : ℝ) ≤ 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
        exact ENNReal.ofReal_le_ofReal (by nlinarith [exp_pos (-(c * h ^ 2))])

/-- The end of the trajectory for large `D`. -/
theorem end_norm {J : Type*} [Fintype J] {l : J → List Sub} (hl : ∀ j, Comp (l j)) (r : ℝ) {θ : ℝ} (θ0 : 0 < θ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (ω : Fin K → J) (x : E) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          unif E {u : Dir E | ε < |‖(st (fld (scr (L0 : E → ℝ))) ((steps l ω).map (scale h)) (x, u)).1‖ / √(Module.finrank ℝ E : ℝ) -
            √(Rt r θ)|} ≤ ENNReal.ofReal ε := by
  have c : ContinuousAt (fun p : ℝ × ℝ => √p.1 / p.2) (Rt r θ, 1) :=
    (continuous_sqrt.continuousAt.comp continuousAt_fst).div continuousAt_snd one_ne_zero
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.mp c ε ε0
  obtain ⟨d, d0, d1, H⟩ := near_end hl r θ δ0
  obtain ⟨d', d0', D₀, hD₀, H'⟩ := transfer r θ0 (lt_min d0 δ0) ε0
  refine ⟨d', d0', D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD K ω x h h0 h1 hx hK
  have hD2 := hD₀.trans hD
  haveI := FarRate.nontriv hD2
  have n0 := FarRate.cod_pos hD2
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have sD : 0 < √(Module.finrank ℝ E : ℝ) := sqrt_pos.mpr D0
  have sn : 0 < √(cod E : ℝ) := sqrt_pos.mpr n0
  obtain ⟨k, H''⟩ := H' E hD
  obtain ⟨a1, a2, a3, a4, a5⟩ := H'' K x h h0 h1 hx hK
  refine le_trans (measure_mono fun u hu => ?_) a5
  rw [mem_setOf_eq] at hu ⊢
  by_contra hc
  rw [not_le] at hc
  obtain ⟨q, hq⟩ : ∃ q, q = ⟪x, (u : E)⟫ / ‖x‖ := ⟨_, rfl⟩
  rw [← hq] at hc
  have qd : |q| < d := hc.trans_le (min_le_left _ _)
  have b := H K ω _ _ q a1 (a2.trans_le (min_le_left _ _)) (a3.trans_le (min_le_left _ _)) qd (a4.trans_le (min_le_left _ _))
  have xu : ⟪x, (u : E)⟫ = ‖x‖ * q := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · rw [hq]; field_simp [norm_ne_zero_iff.mpr hx0]
  -- the reduced states agree
  have s : ShelPlane.red ((x, u) : Phase E) = ShelPlane.red (ps (‖x‖ / √(cod E : ℝ)) q) := by
    rw [ShelPlane.red, ShelPlane.red, ps_norm, ps_inner _ (qd.le.trans d1), cod_P2, xu, div_pow, sq_sqrt n0.le]
    simp only [Nat.cast_one, sqrt_one, div_one]
    congr 1; ring
  have e1 := (reduce n0 (steps l ω) h ((x, u) : Phase E)).1
  have e2 := (reduce (E := P2) (by rw [cod_P2]; norm_num) (steps l ω) (h / √(cod E : ℝ)) (ps (‖x‖ / √(cod E : ℝ)) q)).1
  rw [cod_P2, Nat.cast_one, sqrt_one, div_one, ← s, ← e1] at e2
  have e3 := congrArg Prod.fst e2
  simp only [ShelPlane.red, cod_P2, Nat.cast_one, div_one] at e3
  rw [e3] at b
  obtain ⟨N, hN⟩ : ∃ N, N = ‖(st (fld (scr (L0 : E → ℝ))) ((steps l ω).map (scale h)) (x, u)).1‖ := ⟨_, rfl⟩
  rw [← hN] at b hu
  have N0 : 0 ≤ N := by rw [hN]; exact norm_nonneg _
  have f := hδ (x := (N ^ 2 / (cod E : ℝ), √(Module.finrank ℝ E : ℝ) / √(cod E : ℝ))) (by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by rw [Real.dist_eq]; exact b, by rw [Real.dist_eq]; exact k.trans_le (min_le_right _ _)⟩)
  rw [Real.dist_eq] at f
  simp only [div_one] at f
  rw [sqrt_div (sq_nonneg N), sqrt_sq N0, div_div_div_cancel_right₀ sn.ne'] at f
  linarith

end RTS.ShelNext
