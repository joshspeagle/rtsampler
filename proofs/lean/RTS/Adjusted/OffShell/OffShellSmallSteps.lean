import RTS.Adjusted.OffShell.OffShellSign

/-!
# Off the shell with small steps in high dimension (paper: `prop:off-shell`(iv))

All steps are palindromic compositions with nonnegative arcs and with the same constant `β₂ = β`, in any order.

* `shadow_list`: on the Gaussian `W = h² β c (m(z) - m(z_K)) + O(h⁴)`, uniformly over the lists and over starts in a ball.
* `blocks`: if `β = 0`, then `|W| ≤ C h⁴/(D-1)` for all velocities and all starts with `|x| ≤ r √(D-1)`, with one constant for all
  dimensions. So the acceptance rate is at least `exp (-C h⁴/(D-1))` (`blocks_rate`).

The joint limit for `β ≠ 0` is in `OffShellJointLimit.lean`.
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

end plane

end RTS.ShelScale
