import RTS.Adjusted.OffShell.OffShellSign

/-!
# Off the shell with small steps in high dimension (paper: `prop:off-shell`(iii), (iv))

All steps are palindromic compositions with nonnegative arcs and with the same constant `β₂ = β`, in any order.

* `shadow_list`: on the Gaussian `W = h² β c (m(z) - m(z_K)) + O(h⁴)`, uniformly over the lists and over starts in a ball.
* `blocks`: if `β = 0`, then `|W| ≤ C h⁴/(D-1)` for all velocities and all starts with `|x| ≤ r √(D-1)`, with one constant for all
  dimensions. So the acceptance rate is at least `exp (-C h⁴/(D-1))` (`blocks_rate`).
* `joint`: if `D → ∞`, `h/√D → 0`, `K h/√D → θ` and `|x|/√D → r`, then `W/h² → β (r² - m(θ))` in probability.
* `formula`: if `κ = β (r² - m(θ))` is not zero, the acceptance rate is `min 1 (exp (-h² κ)) + o(1)` in this limit, uniformly
  in `h`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShelScale

open Sampler FlowSteps ShadowThm ShadowDensity ShadowMain ShadowGauss MixtWord MixtLimit ShelPlane ShelLim ShelFlow ShelSign
open BiasSource (fl fld_lip)
open BiasGauss (tame_L0)
open GaussianStart (L0 mm)

section space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {J : Type*} [Fintype J] {l : J → List Sub}

variable [MeasurableSpace E] [BorelSpace E]

theorem phi_L0 (l : List Sub) (z : Phase E) : phiW (ShadowWord.alpha l) (ShadowWord.beta l) (Hess L0) (scr L0) z =
    ShadowWord.alpha l + ShadowWord.beta l * ((cod E : ℝ)⁻¹ * mm z) := by
  rw [CleanSeries.phiW_eq, phiD_L0]; ring

/-- One step. -/
theorem step_one (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : Comp l) (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 →
    ∀ z : Phase E, ‖z.1‖ ≤ R → |en L0 (l.map (scale t)) z - t ^ 2 * (ShadowWord.beta l * ((cod E : ℝ)⁻¹ *
      (mm z - mm (st (fld (scr L0)) (l.map (scale t)) z))))| ≤ C * t ^ 5 := by
  haveI : CompactSpace (Dir E) := inferInstance
  obtain ⟨C, C0, H⟩ := trajectory_word (L := (L0 : E → ℝ)) contDiff_L0 hD hl.pal hl.ds hl.ks
    ((isCompact_closedBall (0 : E) R).prod (isCompact_univ (X := Dir E)))
  refine ⟨C, C0, fun t t0 t1 z hz => ?_⟩
  have := H t (by rwa [abs_of_nonneg t0]) 1 z fun k hk => by
    have : k = 0 := by omega
    rw [this]; exact ⟨mem_closedBall_zero_iff.mpr hz, mem_univ _⟩
  rw [energy_sum, Finset.sum_range_one, phi_L0, phi_L0, abs_of_nonneg t0] at this
  change |en L0 (l.map (scale t)) z - -t ^ 2 * (ShadowWord.alpha l + ShadowWord.beta l * ((cod E : ℝ)⁻¹ *
    mm (st (fld (scr L0)) (l.map (scale t)) z)) - (ShadowWord.alpha l + ShadowWord.beta l * ((cod E : ℝ)⁻¹ * mm z)))| ≤ _ at this
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · congr 1; ring
  · push_cast; ring

/-- **Lists of compositions with the same constant.** -/
theorem shadow_list (hD : 2 ≤ Module.finrank ℝ E) (hl : ∀ j, Comp (l j)) {β : ℝ} (hβ : ∀ j, ShadowWord.beta (l j) = β) (R : ℝ) {S : ℝ}
    (S0 : 0 ≤ S) : ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ w : List J, w.length * t ≤ S → ∀ z : Phase E, ‖z.1‖ ≤ R →
      |en L0 (mw l t w) z - t ^ 2 * (β * ((cod E : ℝ)⁻¹ * (mm z - mm (st (fld (scr L0)) (mw l t w) z))))| ≤ C * t ^ 4 := by
  choose C C0 hC using fun j => step_one hD (hl j) (R + S)
  have CC : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => C0 j
  refine ⟨S * ∑ j, C j, by positivity, fun t t0 t1 w hw z hz => ?_⟩
  have key : ∀ (w : List J) (z : Phase E), ‖z.1‖ + w.length * t ≤ R + S →
      |en L0 (mw l t w) z - t ^ 2 * (β * ((cod E : ℝ)⁻¹ * (mm z - mm (st (fld (scr L0)) (mw l t w) z))))| ≤
        w.length * ((∑ j, C j) * t ^ 5) := by
    intro w
    induction w with
    | nil =>
      intro z _
      have e : st (fld (scr (L0 : E → ℝ))) [] z = z := rfl
      simp [mw_nil, en_nil, e]
    | cons j w ih =>
      intro z hz
      rw [List.length_cons] at hz ⊢
      push_cast at hz ⊢
      have n0 : 0 ≤ (w.length : ℝ) * t := by positivity
      have a := hC j t t0 t1 z (by linarith)
      rw [hβ j] at a
      have mv := st_move (fld (scr (L0 : E → ℝ))) ((l j).map (scale t)) z
      rw [darc_scale t0, (hl j).pos.dsum, (hl j).ds, mul_one] at mv
      have nb := norm_le_norm_add_norm_sub' (st (fld (scr (L0 : E → ℝ))) ((l j).map (scale t)) z).1 z.1
      have b := ih (st (fld (scr (L0 : E → ℝ))) ((l j).map (scale t)) z) (by linarith)
      have cj : C j * t ^ 5 ≤ (∑ j, C j) * t ^ 5 :=
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => C0 j) (Finset.mem_univ j)) (by positivity)
      rw [mw_cons, en_append, st_append]
      rw [abs_le] at a b ⊢
      constructor <;> nlinarith [a.1, a.2, b.1, b.2]
  refine (key w z (by linarith)).trans ?_
  calc _ = (w.length * t) * ((∑ j, C j) * t ^ 4) := by ring
    _ ≤ S * ((∑ j, C j) * t ^ 4) := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- Every state has a counterpart in the plane. -/
theorem plane_state (hn : 0 < (cod E : ℝ)) (T : List Sub) (h : ℝ) (z : Phase E) : en L0 (T.map (scale h)) z =
    cod E * en L0 (T.map (scale (h / √(cod E : ℝ)))) (ps (‖z.1‖ / √(cod E : ℝ)) (⟪z.1, (z.2 : E)⟫ / ‖z.1‖)) := by
  have b := abs_real_inner_le_norm z.1 (z.2 : E)
  rw [norm_dir, mul_one] at b
  have q1 : |⟪z.1, (z.2 : E)⟫ / ‖z.1‖| ≤ 1 := by
    rw [abs_div, abs_norm]; exact div_le_one_of_le₀ b (norm_nonneg _)
  refine plane hn cod_P2 T h z _ (by rw [ps_norm, div_pow, sq_sqrt hn.le]) ?_
  rw [ps_inner _ q1]
  rcases eq_or_ne ‖z.1‖ 0 with h0 | h0
  · rw [h0] at b ⊢
    rw [abs_nonpos_iff.mp b]; simp
  · field_simp

end space

section plane

variable {J : Type*} [Fintype J] {l : J → List Sub}

/-- **Lists of compositions with `β₂ = 0`**, for example blocks KDK, DKD, KDK: for all velocities and all starts with
`|x| ≤ r √(D-1)` the energy error is at most `C h⁴/(D-1)`, with one constant for all dimensions. -/
theorem blocks (hl : ∀ j, Comp (l j)) (hβ : ∀ j, ShadowWord.beta (l j) = 0) (r : ℝ) {θ : ℝ} (θ0 : 0 ≤ θ) : ∃ C, 0 ≤ C ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      2 ≤ Module.finrank ℝ E → ∀ (K : ℕ) (ω : Fin K → J) (h : ℝ), 0 ≤ h → h ≤ √(cod E : ℝ) → K * h ≤ θ * √(cod E : ℝ) →
        ∀ z : Phase E, ‖z.1‖ ≤ r * √(cod E : ℝ) → |en L0 ((steps l ω).map (scale h)) z| ≤ C * h ^ 4 / cod E := by
  obtain ⟨C, C0, H⟩ := shadow_list (E := P2) fin_P2.ge hl hβ r θ0
  refine ⟨C, C0, ?_⟩
  intro E _ _ _ _ _ hD K ω h h0 h1 hK z hz
  have n0 := FarRate.cod_pos hD
  have s0 : 0 < √(cod E : ℝ) := sqrt_pos.mpr n0
  have ss : √(cod E : ℝ) ^ 2 = cod E := sq_sqrt n0.le
  have a := H (h / √(cod E : ℝ)) (by positivity) ((div_le_one s0).mpr h1) (List.ofFn ω)
    (by rw [List.length_ofFn, ← mul_div_assoc, div_le_iff₀ s0]; exact hK) (ps (‖z.1‖ / √(cod E : ℝ)) (⟪z.1, (z.2 : E)⟫ / ‖z.1‖))
    (by rw [ps, norm_smul, norm_e0, mul_one, Real.norm_of_nonneg (by positivity), div_le_iff₀ s0]; exact hz)
  rw [zero_mul, mul_zero, sub_zero, ← steps_scale] at a
  rw [plane_state n0, abs_mul, abs_of_pos n0]
  calc _ ≤ cod E * (C * (h / √(cod E : ℝ)) ^ 4) := mul_le_mul_of_nonneg_left a n0.le
    _ = C * h ^ 4 / cod E := by
      rw [div_pow, show √(cod E : ℝ) ^ 4 = (cod E : ℝ) ^ 2 by rw [show 4 = 2 * 2 from rfl, pow_mul, ss]]
      field_simp

/-- The acceptance rate of such lists. -/
theorem blocks_rate (hl : ∀ j, Comp (l j)) (hβ : ∀ j, ShadowWord.beta (l j) = 0) (r : ℝ) {θ : ℝ} (θ0 : 0 ≤ θ) : ∃ C, 0 ≤ C ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      2 ≤ Module.finrank ℝ E → ∀ (K : ℕ) (ω : Fin K → J) (h : ℝ), 0 ≤ h → h ≤ √(cod E : ℝ) → K * h ≤ θ * √(cod E : ℝ) →
        ∀ x : E, ‖x‖ ≤ r * √(cod E : ℝ) → ENNReal.ofReal (exp (-(C * h ^ 4 / cod E))) ≤ rate ((steps l ω).map (scale h)) x := by
  obtain ⟨C, C0, H⟩ := blocks hl hβ r θ0
  refine ⟨C, C0, ?_⟩
  intro E _ _ _ _ _ hD K ω h h0 h1 hK x hx
  haveI := FarRate.nontriv hD
  have n0 := FarRate.cod_pos hD
  calc ENNReal.ofReal (exp (-(C * h ^ 4 / cod E))) = ∫⁻ _, ENNReal.ofReal (exp (-(C * h ^ 4 / cod E))) ∂unif E := by simp
    _ ≤ rate ((steps l ω).map (scale h)) x := lintegral_mono fun u => by
      refine ENNReal.ofReal_le_ofReal (le_min (exp_le_one_iff.mpr (by
        have : 0 ≤ C * h ^ 4 / cod E := by positivity
        linarith)) (exp_le_exp.mpr ?_))
      have := (abs_le.mp (H E hD K ω h h0 h1 hK (x, u) hx)).2
      linarith

theorem mm_ps (ρ : ℝ) {q : ℝ} (h : |q| ≤ 1) : mm (ps ρ q) = ρ ^ 2 - (ρ * q) ^ 2 := by
  rw [mm, GaussianStart.qq, ps_norm, ps_inner ρ h]

theorem mm_flow (r t : ℝ) : mm (fl (L0 : P2 → ℝ) t (ps r 0)) = ShelFlow.mt r t := by
  have e := red_flow r t
  have e1 : ‖(fl (L0 : P2 → ℝ) t (ps r 0)).1‖ ^ 2 = (RadialChain.flowR 1 t (r ^ 2, 0)).1 := congrArg Prod.fst e
  have e2 : ⟪(fl (L0 : P2 → ℝ) t (ps r 0)).1, ((fl (L0 : P2 → ℝ) t (ps r 0)).2 : P2)⟫ = (RadialChain.flowR 1 t (r ^ 2, 0)).2 :=
    congrArg Prod.snd e
  rw [mm, GaussianStart.qq, e1, e2, ShelFlow.mt]

theorem cont_mm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Continuous (mm : Phase E → ℝ) := by
  unfold mm GaussianStart.qq; fun_prop

/-- The energy error in the plane near the start `(r, 0)`, for small steps. -/
theorem near (hl : ∀ j, Comp (l j)) {β : ℝ} (hβ : ∀ j, ShadowWord.beta (l j) = β) (r θ : ℝ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ (K : ℕ) (ω : Fin K → J) (t ρ q : ℝ), 0 < t → t < d → |ρ - r| < d → |q| < d → |K * t - θ| < d →
      |en L0 ((steps l ω).map (scale t)) (ps ρ q) / t ^ 2 - β * (r ^ 2 - ShelFlow.mt r θ)| < ε := by
  obtain ⟨R, hR⟩ : ∃ R, R = |r| + 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = |θ| + 1 := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have hF := fld_lip (tame_L0 (E := P2))
  obtain ⟨C, C0, H⟩ := shadow_list (E := P2) fin_P2.ge hl hβ R S0
  obtain ⟨C₁, C10, H₁⟩ := conv_mix hF (fun j => (hl j).ds) (fun j => (hl j).ks)
    (fun j => by rw [(hl j).pos.dsum, (hl j).ds]) R S0
  -- the limit is continuous in the start and in the time
  have cG : Continuous fun p : ℝ × ℝ × ℝ => β * (mm (ps p.1 p.2.1) - mm (fl (L0 : P2 → ℝ) p.2.2 (ps p.1 p.2.1))) := by
    have c1 : Continuous fun p : ℝ × ℝ × ℝ => ps p.1 p.2.1 := cont_ps.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have c2 : Continuous fun p : ℝ × ℝ × ℝ => fl (L0 : P2 → ℝ) p.2.2 (ps p.1 p.2.1) :=
      (FlowMap.continuous_flow hF).comp ((continuous_snd.comp continuous_snd).prodMk c1)
    exact continuous_const.mul ((cont_mm.comp c1).sub (cont_mm.comp c2))
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.mp (cG.continuousAt (x := (r, 0, θ))) (ε / 3) (by positivity)
  -- the function `m` is uniformly continuous on bounded sets
  haveI : CompactSpace (Dir P2) := inferInstance
  obtain ⟨δ₁, δ10, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp (((isCompact_closedBall (0 : P2) (R + S)).prod
    (isCompact_univ (X := Dir P2))).uniformContinuousOn_of_continuous cont_mm.continuousOn) (ε / (3 * (|β| + 1))) (by positivity)
  obtain ⟨d, hd⟩ : ∃ d, d = min (min 1 δ) (min (δ₁ / (C₁ + 1)) (ε / (3 * (C + 1)))) := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; positivity
  have d1 : d ≤ 1 := by rw [hd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have d2 : d ≤ δ := by rw [hd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have d3 : d ≤ δ₁ / (C₁ + 1) := by rw [hd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have d4 : d ≤ ε / (3 * (C + 1)) := by rw [hd]; exact (min_le_right _ _).trans (min_le_right _ _)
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
  have a := H t t0.le t1 (List.ofFn ω) KS (ps ρ q) ρR
  have b := H₁ t t0.le t1 (List.ofFn ω) KS (ps ρ q) ρR
  rw [cod_P2, Nat.cast_one, inv_one, one_mul] at a
  rw [List.length_ofFn] at b
  have t2 : 0 < t ^ 2 := by positivity
  -- the end of the trajectory and of the flow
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
  simp only [mm_flow, mm_ps r (show |(0 : ℝ)| ≤ 1 by simp), mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at e2
  obtain ⟨M0, hM0⟩ : ∃ M0, M0 = mm (ps ρ q) := ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = mm (st (fld (scr (L0 : P2 → ℝ))) (mw l t (List.ofFn ω)) (ps ρ q)) := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M2, M2 = mm (fl (L0 : P2 → ℝ) (K * t) (ps ρ q)) := ⟨_, rfl⟩
  rw [← hM0, ← hM1] at a
  rw [← hM1, ← hM2] at e1
  rw [← hM0, ← hM2] at e2
  rw [steps_scale]
  have a' : |en L0 (mw l t (List.ofFn ω)) (ps ρ q) / t ^ 2 - β * (M0 - M1)| ≤ C * t ^ 2 := by
    have : en L0 (mw l t (List.ofFn ω)) (ps ρ q) / t ^ 2 - β * (M0 - M1) =
        (en L0 (mw l t (List.ofFn ω)) (ps ρ q) - t ^ 2 * (β * (M0 - M1))) / t ^ 2 := by field_simp
    rw [this, abs_div, abs_of_pos t2, div_le_iff₀ t2]
    exact a.trans (le_of_eq (by ring))
  have a2 : C * t ^ 2 < ε / 3 := by
    rw [le_div_iff₀ (by positivity)] at d4
    have : C * t ^ 2 ≤ C * d := by
      gcongr
      nlinarith
    nlinarith
  have a3 : |β * (M0 - M1) - β * (M0 - M2)| ≤ ε / 3 := by
    rw [show β * (M0 - M1) - β * (M0 - M2) = -(β * (M1 - M2)) by ring, abs_neg, abs_mul]
    calc |β| * |M1 - M2| ≤ (|β| + 1) * (ε / (3 * (|β| + 1))) :=
          mul_le_mul (by linarith) e1.le (abs_nonneg _) (by positivity)
      _ = ε / 3 := by field_simp
  rw [abs_lt] at e2 ⊢
  rw [abs_le] at a' a3
  constructor <;> linarith [a'.1, a'.2, a3.1, a3.2, e2.1, e2.2]

end plane

end RTS.ShelScale
