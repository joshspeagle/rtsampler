import RTS.HighDim.ExactGradients.RefreshedMapAttraction

/-!
# Two expansions of the noisy radius (paper: `res:finiteD`(ii), `res:tempering`(ii))

`R` is the fixed point near `1` of the limit map with noise variance `v = σ²`. Under friction scaling `v h = 2γ` the expansion of
`RadiusSeries.radius` gives `R = 1 + γh/6 - h²/6 - γ²h²/180 + γh³/120 + γ³h³/3780 + O(h⁴)` (`friction`). At bounded noise
variance the difference to the noise-free radius is `v (h²/12 + h⁴/240) - v² h⁴/720 + O(h⁶)` (`tempering`).
-/

open Real

namespace RTS.RadiusOrders

open RadiusSeries RadiusStep LocalContraction LyapunovStep

/-- The expansion for every fixed point near `1`. -/
theorem fix_PP3 : ∃ r₀, 0 < r₀ ∧ ∃ C, 0 ≤ C ∧ ∀ h v R : ℝ, 0 < h → 0 ≤ v → h ^ 2 + v * h ^ 2 ≤ r₀ → |R - 1| ≤ 1 / 4 →
    FF h v (R, 0) = (R, 0) → |R - PP3 (h ^ 2) (v * h ^ 2)| ≤ C * (h ^ 2 + v * h ^ 2) ^ 4 := by
  obtain ⟨r₀, r0, -, C, C0, H⟩ := radius
  refine ⟨r₀, r0, C, C0, fun h v R h0 v0 hr hR fix => ?_⟩
  obtain ⟨R', -, -, k3, k4⟩ := H (h ^ 2) (v * h ^ 2) (by positivity) (by positivity) hr
  have b := abs_le.mp hR
  have m : (0 : ℝ) < R - 0 ^ 2 := by norm_num; linarith [b.1]
  rw [FF_eq h0 v0 (by simp; linarith [b.1])] at fix
  have e : EE (h ^ 2) (v * h ^ 2) R = 0 := (fixed_iff h0 (ZZ_pos h0 (by positivity) m).ne').mp (congrArg Prod.fst fix)
  rw [k4 R hR e]; exact k3

/-- **`res:finiteD`(ii)**: the radius under friction scaling `σ² h = 2γ`. -/
theorem friction {γ : ℝ} (hγ : 0 ≤ γ) : ∃ h₀, 0 < h₀ ∧ ∃ C, 0 ≤ C ∧ ∀ h v R : ℝ, 0 < h → h ≤ h₀ → v * h = 2 * γ → |R - 1| ≤
    1 / 4 →
    FF h v (R, 0) = (R, 0) →
      |R - (1 + γ * h / 6 - h ^ 2 / 6 - γ ^ 2 * h ^ 2 / 180 + γ * h ^ 3 / 120 + γ ^ 3 * h ^ 3 / 3780)| ≤ C * h ^ 4 := by
  obtain ⟨r₀, r0, C, C0, H⟩ := fix_PP3
  have w : 0 < 1 + 2 * γ := by linarith
  refine ⟨min 1 (r₀ / (1 + 2 * γ)), by positivity, C * (1 + 2 * γ) ^ 4 + (1 + γ + γ ^ 2), by positivity,
    fun h v R h0 hh hv hR fix => ?_⟩
  have h1 : h ≤ 1 := hh.trans (min_le_left _ _)
  have h2 := (le_div_iff₀ w).mp (hh.trans (min_le_right _ _))
  have v0 : 0 ≤ v := by
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_neg_of_neg_of_pos hc h0]
  have es : v * h ^ 2 = 2 * γ * h := by rw [← hv]; ring
  have hs : h ^ 2 + v * h ^ 2 ≤ (1 + 2 * γ) * h := by rw [es]; nlinarith
  have k := H h v R h0 v0 (hs.trans (by linarith)) hR fix
  have k2 : C * (h ^ 2 + v * h ^ 2) ^ 4 ≤ C * (1 + 2 * γ) ^ 4 * h ^ 4 := by
    calc C * (h ^ 2 + v * h ^ 2) ^ 4 ≤ C * ((1 + 2 * γ) * h) ^ 4 := by gcongr
      _ = _ := by ring
  have k3 : |PP3 (h ^ 2) (v * h ^ 2) - (1 + γ * h / 6 - h ^ 2 / 6 - γ ^ 2 * h ^ 2 / 180 + γ * h ^ 3 / 120 + γ ^ 3 * h ^ 3
      / 3780)| ≤
      (1 + γ + γ ^ 2) * h ^ 4 := by
    have e : PP3 (h ^ 2) (v * h ^ 2) - (1 + γ * h / 6 - h ^ 2 / 6 - γ ^ 2 * h ^ 2 / 180 + γ * h ^ 3 / 120 + γ ^ 3 * h ^ 3
        / 3780) =
        (1 / 180 + h ^ 2 / 3780 - γ * h / 30240 - γ ^ 2 / 1008) * h ^ 4 := by
      rw [es, PP3]; ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < h ^ 4)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have a1 : h ^ 2 ≤ 1 := by nlinarith
    have a2 : 0 ≤ γ * h := by positivity
    have a3 : γ * h ≤ γ := mul_le_of_le_one_right hγ h1
    have a4 := sq_nonneg γ
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg h]
  calc _ ≤ |R - PP3 (h ^ 2) (v * h ^ 2)| + |PP3 (h ^ 2) (v * h ^ 2) - (1 + γ * h / 6 - h ^ 2 / 6 - γ ^ 2 * h ^ 2 / 180 +
        γ * h ^ 3 / 120 + γ ^ 3 * h ^ 3 / 3780)| := abs_sub_le _ _ _
    _ ≤ C * (1 + 2 * γ) ^ 4 * h ^ 4 + (1 + γ + γ ^ 2) * h ^ 4 := add_le_add (k.trans k2) k3
    _ = _ := by ring

/-- **`res:tempering`(ii)**: the shift of the radius by noise of variance `v`. -/
theorem tempering {vb : ℝ} (hb : 0 ≤ vb) : ∃ h₀, 0 < h₀ ∧ ∃ C, 0 ≤ C ∧ ∀ h v R R0 : ℝ, 0 < h → h ≤ h₀ → 0 ≤ v → v ≤ vb →
    |R - 1| ≤ 1 / 4 → FF h v (R, 0) = (R, 0) → |R0 - 1| ≤ 1 / 4 → FF h 0 (R0, 0) = (R0, 0) →
      |R - R0 - (v * (h ^ 2 / 12 + h ^ 4 / 240) - v ^ 2 * h ^ 4 / 720)| ≤ C * h ^ 6 := by
  obtain ⟨r₀, r0, C, C0, H⟩ := fix_PP3
  have w : 0 < 1 + vb := by linarith
  refine ⟨min 1 (r₀ / (1 + vb)), by positivity, C * (1 + vb) ^ 4 + C + (vb + vb ^ 2 + vb ^ 3), by positivity,
    fun h v R R0 h0 hh v0 v1 hR fix hR0 fix0 => ?_⟩
  have h1 : h ≤ 1 := hh.trans (min_le_left _ _)
  have h2 := (le_div_iff₀ w).mp (hh.trans (min_le_right _ _))
  have hh2 : h ^ 2 ≤ h := by nlinarith
  have hs : h ^ 2 + v * h ^ 2 ≤ (1 + vb) * h ^ 2 := by nlinarith [sq_nonneg h]
  have hr : (1 + vb) * h ^ 2 ≤ r₀ := by nlinarith
  have k := H h v R h0 v0 (hs.trans hr) hR fix
  have k0 := H h 0 R0 h0 le_rfl (by nlinarith [sq_nonneg h]) hR0 fix0
  have h86 : h ^ 8 ≤ h ^ 6 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  have b1 : C * (h ^ 2 + v * h ^ 2) ^ 4 ≤ C * (1 + vb) ^ 4 * h ^ 6 := by
    calc C * (h ^ 2 + v * h ^ 2) ^ 4 ≤ C * ((1 + vb) * h ^ 2) ^ 4 := by gcongr
      _ = C * (1 + vb) ^ 4 * h ^ 8 := by ring
      _ ≤ _ := by gcongr
  have b0 : C * (h ^ 2 + 0 * h ^ 2) ^ 4 ≤ C * h ^ 6 := by
    calc C * (h ^ 2 + 0 * h ^ 2) ^ 4 = C * h ^ 8 := by ring
      _ ≤ _ := by gcongr
  have b2 : |PP3 (h ^ 2) (v * h ^ 2) - PP3 (h ^ 2) (0 * h ^ 2) - (v * (h ^ 2 / 12 + h ^ 4 / 240) - v ^ 2 * h ^ 4 / 720)| ≤
      (vb + vb ^ 2 + vb ^ 3) * h ^ 6 := by
    have e : PP3 (h ^ 2) (v * h ^ 2) - PP3 (h ^ 2) (0 * h ^ 2) - (v * (h ^ 2 / 12 + h ^ 4 / 240) - v ^ 2 * h ^ 4 / 720) =
        (-v / 60480 - v ^ 2 / 4032 + v ^ 3 / 30240) * h ^ 6 := by
      rw [PP3, PP3]; ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < h ^ 6)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have a2 : v ^ 2 ≤ vb ^ 2 := pow_le_pow_left₀ v0 v1 2
    have a3 : v ^ 3 ≤ vb ^ 3 := pow_le_pow_left₀ v0 v1 3
    have p2 := sq_nonneg v
    have p3 : 0 ≤ v ^ 3 := by positivity
    rw [abs_le]; constructor <;> linarith
  have t : R - R0 - (v * (h ^ 2 / 12 + h ^ 4 / 240) - v ^ 2 * h ^ 4 / 720) =
      (R - PP3 (h ^ 2) (v * h ^ 2)) - (R0 - PP3 (h ^ 2) (0 * h ^ 2)) +
        (PP3 (h ^ 2) (v * h ^ 2) - PP3 (h ^ 2) (0 * h ^ 2) - (v * (h ^ 2 / 12 + h ^ 4 / 240) - v ^ 2 * h ^ 4 / 720)) := by ring
  rw [t]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (k.trans b1) (k0.trans b0))) b2).trans
      (le_of_eq ?_))
  ring

end RTS.RadiusOrders
