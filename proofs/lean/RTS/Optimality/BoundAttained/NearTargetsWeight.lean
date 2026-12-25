import RTS.Optimality.BoundAttained.NearTargetsEnergyChange
import RTS.Accuracy.GrowingNoise.GrowthWeightDrift

/-!
# The weight contracts in the mean along one step (paper: `thm:optimal`)

The weight is `wt θ h V = (1 + h V) ^ (θ / h)` with `h = e ^ 2`. `drift`: there are `c₁ > 0` and `D` with `E wt (V (next)) ≤ (1 - c₁ h) wt (V z) + D h`, uniformly in
`|t| ≤ 1`, small `e` and `z`. The proof uses only the moments and the sizes of the kicks (`KickM`) and the properties `En` of the energy. It gives the field
`drift` of `KitP`.

The weight is log-concave in `V`, so `wt (V') ≤ wt V exp X` with `X = θ / (1 + h V) (V' - V)`. By `LamDriftSize.change_size`, `|X|` is at most a multiple of
`θ Q` and `X²` at most a multiple of `θ / (1 + h V) θ Q² h (1 + V)`, with `Q = 1 + q²`. `exp_moment` bounds the mean of `exp X` by the mean of `X` and
`E X² exp |X|`, `LamDriftSize.change_mean` bounds the mean, and `GrowEnergy.close` turns the exponent into a contraction.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.LamDrift

open LamDefs LamDriftSize GrowWeight GrowEnergy

/-- The exponential function up to second order. -/
theorem exp_two (x : ℝ) : exp x ≤ 1 + x + x ^ 2 * exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  have e : Complex.exp x - ∑ m ∈ Finset.range 2, (x : ℂ) ^ m / m.factorial = ((exp x - (1 + x) : ℝ) : ℂ) := by
    simp [Finset.sum_range_succ]
  rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  linarith [le_abs_self (exp x - (1 + x))]

/-- **An exponential moment from the mean.** If `|X| ≤ a Q` and `X² ≤ b Q²`, then `E exp X` is at most `exp (E X + b E[Q² exp (a Q)])`. -/
theorem exp_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Q : Ω → ℝ} {a b : ℝ} (mX : Measurable X)
    (Q1 : ∀ w, 1 ≤ Q w) (hX : ∀ w, |X w| ≤ a * Q w) (hS : ∀ w, X w ^ 2 ≤ b * Q w ^ 2) (I : Integrable (fun w => Q w ^ 2 * exp (a * Q w)) P) :
    ∫⁻ w, ENNReal.ofReal (exp (X w)) ∂P ≤ ENNReal.ofReal (exp (∫ w, X w ∂P + b * ∫ w, Q w ^ 2 * exp (a * Q w) ∂P)) := by
  have dom : ∀ w, exp |X w| ≤ Q w ^ 2 * exp (a * Q w) := fun w =>
    (exp_le_exp.mpr (hX w)).trans (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ (Q1 w)))
  have IX : Integrable X P := I.mono' mX.aestronglyMeasurable (.of_forall fun w => by
    rw [Real.norm_eq_abs]; linarith [dom w, add_one_le_exp |X w|])
  have IE : Integrable (fun w => exp (X w)) P := I.mono' (by fun_prop) (.of_forall fun w => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact (exp_le_exp.mpr (le_abs_self _)).trans (dom w))
  have pt : ∀ w, exp (X w) ≤ (1 + X w) + b * (Q w ^ 2 * exp (a * Q w)) := fun w => by
    refine (exp_two _).trans (add_le_add_right ?_ _)
    calc X w ^ 2 * exp |X w| ≤ b * Q w ^ 2 * exp (a * Q w) :=
          mul_le_mul (hS w) (exp_le_exp.mpr (hX w)) (exp_pos _).le ((sq_nonneg _).trans (hS w))
      _ = _ := by ring
  rw [← ofReal_integral_eq_lintegral_ofReal IE (.of_forall fun w => (exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have I1 : Integrable (fun w => 1 + X w) P := (integrable_const 1).add IX
  calc _ ≤ ∫ w, ((1 + X w) + b * (Q w ^ 2 * exp (a * Q w))) ∂P := integral_mono IE (I1.add (I.const_mul b)) pt
    _ = ∫ w, X w ∂P + b * ∫ w, Q w ^ 2 * exp (a * Q w) ∂P + 1 := by
        rw [integral_add I1 (I.const_mul b), integral_add (integrable_const 1) IX, integral_const, integral_const_mul, probReal_univ, one_smul]; ring
    _ ≤ _ := add_one_le_exp _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Type*}
  [MeasurableSpace Ω] {P : Measure Ω} {q : Ω → ℝ} {r₁ r₂ : ℝ → ℝ → E × E → Ω → E} {s p : E → E} {G : E → E →L[ℝ] E} {V : E × E → ℝ} {e₀ R l c₀ C₀ L : ℝ}

/-- **The exponent of the weight.** Its exponential moment, when the exponent is `θ / (1 + h V)` times the change of the energy. -/
theorem expo [IsProbabilityMeasure P] (K : KickM P q r₁ r₂ s p G e₀ R l) (H : En V s p G c₀ C₀) (Ls : ∀ x y, ‖s x - s y‖ ≤ L * ‖x - y‖) :
    ∃ B, 0 ≤ B ∧ ∀ θ, 0 ≤ θ → B * θ ≤ 1 → ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₀ → ∀ z,
      ∫⁻ w, ENNReal.ofReal (exp (θ / (1 + e ^ 2 * V z) * (V (next e z (r₁ t e z w) (r₂ t e z w)) - V z))) ∂P ≤
        ENNReal.ofReal (exp (θ / (1 + e ^ 2 * V z) * (e ^ 2 * (-c₀ * V z + B + B * (θ + e ^ 2) * (1 + V z))))) := by
  have R0 := K.R0
  have l0 := K.l0
  have C0 := LamDriftSize.C0 H
  obtain ⟨C, C1, hC⟩ := change_mean K H Ls
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ w, (1 + q w ^ 2) ^ 2 * exp (l / 2 * (1 + q w ^ 2)) ∂P := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; exact integral_nonneg fun w => by positivity
  obtain ⟨A, hA⟩ : ∃ A, A = 5 * C₀ * (1 + R) ^ 2 := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨F, hF⟩ : ∃ F, F = 1 + C₀ := ⟨_, rfl⟩
  have F1 : 1 ≤ F := by rw [hF]; linarith
  have x1 : 0 ≤ 4 * A * F / l := by positivity
  have x2 : 0 ≤ 4 * A ^ 2 * F ^ 2 * M := by positivity
  have x3 : 0 ≤ C * F := by positivity
  refine ⟨4 * A * F / l + 4 * A ^ 2 * F ^ 2 * M + C * F + (C₀ + C), by positivity, fun θ θ0 hθ t ht e e0 he z => ?_⟩
  have V0 := H.V0 z
  have low := H.low z
  have mean := hC t ht e e0 he z
  have size := fun w => change_size K H ht e0 he z w
  have mX := (change_meas K H.smooth.continuous t e z).sub_const (V z)
  obtain ⟨N1, N2, -⟩ := root z
  obtain ⟨N, hN⟩ : ∃ N, N = √(1 + ‖z‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = e ^ 2 := ⟨_, rfl⟩
  have e4 : e ^ 4 = h ^ 2 := by rw [hh]; ring
  rw [← hN] at N1 N2
  simp only [← hN] at size
  simp only [← hA, ← hh, ← N2] at size
  rw [e4, ← hh, ← N2] at mean
  rw [← hh]
  have h0 : 0 < h := by rw [hh]; positivity
  have h1 : h ≤ 1 := by rw [hh]; exact pow_le_one₀ e0.le (he.trans K.e1)
  have pV : 0 < 1 + h * V z := by positivity
  have NV : N ^ 2 ≤ F * (1 + V z) := by rw [N2, hF]; linarith
  obtain ⟨k, hk⟩ : ∃ k, k = θ / (1 + h * V z) := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by rw [hk]; positivity
  have kV : k * (1 + h * V z) = θ := by rw [hk]; field_simp
  rw [← hk]
  -- `u = e N + h N²` against `1 + h V`
  obtain ⟨u, hu⟩ : ∃ u, u = e * N + h * N ^ 2 := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  simp only [← hu] at size
  have a1 : h * N ^ 2 ≤ F * (1 + h * V z) := by
    calc _ ≤ h * (F * (1 + V z)) := by gcongr
      _ = F * (h + h * V z) := by ring
      _ ≤ _ := by gcongr
  have a2 : (e * N) ^ 2 = h * N ^ 2 := by rw [hh]; ring
  have p1 : 1 ≤ F * (1 + h * V z) := one_le_mul_of_one_le_of_one_le F1 (by linarith [mul_nonneg h0.le V0])
  have a3 : e * N ≤ F * (1 + h * V z) := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [a2]; nlinarith
  have a4 : u ≤ 2 * F * (1 + h * V z) := by rw [hu]; linarith
  have a5 : u ^ 2 ≤ 4 * F * (1 + h * V z) * (h * N ^ 2) := by
    have : u ^ 2 ≤ 2 * (e * N) ^ 2 + 2 * (h * N ^ 2) ^ 2 := by rw [hu]; nlinarith [sq_nonneg (e * N - h * N ^ 2)]
    rw [a2] at this
    have y1 : (h * N ^ 2) ^ 2 ≤ F * (1 + h * V z) * (h * N ^ 2) := by rw [sq]; gcongr
    have y2 : h * N ^ 2 ≤ F * (1 + h * V z) * (h * N ^ 2) := le_mul_of_one_le_left (by positivity) p1
    linarith
  have sX : ∀ w, |k * (V (next e z (r₁ t e z w) (r₂ t e z w)) - V z)| ≤ l / 2 * (1 + q w ^ 2) := fun w => by
    rw [abs_mul, abs_of_nonneg k0]
    calc _ ≤ k * (A * (2 * F * (1 + h * V z)) * (1 + q w ^ 2)) := by gcongr; exact (size w).trans (by gcongr)
      _ = 2 * A * F * θ * (1 + q w ^ 2) := by rw [← kV]; ring
      _ ≤ _ := by
        gcongr
        have : 4 * A * F / l * θ ≤ 1 := le_trans (by gcongr; linarith) hθ
        rw [div_mul_eq_mul_div, div_le_one l0] at this
        linarith
  have sq : ∀ w, (k * (V (next e z (r₁ t e z w) (r₂ t e z w)) - V z)) ^ 2 ≤ k * (θ * (4 * A ^ 2 * F ^ 2) * (h * (1 + V z))) * (1 + q w ^ 2) ^ 2 := fun w => by
    calc _ = k ^ 2 * |V (next e z (r₁ t e z w) (r₂ t e z w)) - V z| ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ k ^ 2 * (A * u * (1 + q w ^ 2)) ^ 2 := by gcongr; exact size w
      _ = k ^ 2 * A ^ 2 * (1 + q w ^ 2) ^ 2 * u ^ 2 := by ring
      _ ≤ k ^ 2 * A ^ 2 * (1 + q w ^ 2) ^ 2 * (4 * F * (1 + h * V z) * (h * (F * (1 + V z)))) := by gcongr; exact a5.trans (by gcongr)
      _ = _ := by rw [← kV]; ring
  refine (exp_moment (mX.const_mul k) (fun w => by linarith [sq_nonneg (q w)]) sX sq (dom_int K)).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
  rw [integral_const_mul, ← hM]
  suffices hs : ∫ w, (V (next e z (r₁ t e z w) (r₂ t e z w)) - V z) ∂P + θ * (4 * A ^ 2 * F ^ 2) * (h * (1 + V z)) * M ≤
      h * (-c₀ * V z + (4 * A * F / l + 4 * A ^ 2 * F ^ 2 * M + C * F + (C₀ + C)) +
        (4 * A * F / l + 4 * A ^ 2 * F ^ 2 * M + C * F + (C₀ + C)) * (θ + h) * (1 + V z)) by
    have := mul_le_mul_of_nonneg_left hs k0
    linarith
  have b1 : C * (h ^ 2 * N ^ 2) ≤ C * F * (h * h * (1 + V z)) := by
    calc _ ≤ C * (h ^ 2 * (F * (1 + V z))) := by gcongr
      _ = _ := by ring
  have b2 : 0 ≤ h * (4 * A * F / l + 4 * A ^ 2 * F ^ 2 * M + C * F) := by positivity
  have b3 : 0 ≤ (4 * A * F / l + (C₀ + C)) * (h * (θ + h) * (1 + V z)) := by positivity
  have b4 : 0 ≤ 4 * A ^ 2 * F ^ 2 * M * (h * h * (1 + V z)) := by positivity
  have b5 : 0 ≤ C * F * (h * θ * (1 + V z)) := by positivity
  linarith

/-- **The weight contracts in the mean along one step**, uniformly at all targets with the scores `s - t p`, `|t| ≤ 1`. -/
theorem drift [IsProbabilityMeasure P] (K : KickM P q r₁ r₂ s p G e₀ R l) (H : En V s p G c₀ C₀) (Ls : ∀ x y, ‖s x - s y‖ ≤ L * ‖x - y‖) :
    ∃ θ₀, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ → ∃ e₁, 0 < e₁ ∧ e₁ ≤ 1 ∧ ∃ c₁, 0 < c₁ ∧ ∃ D, 0 ≤ D ∧ ∀ t, |t| ≤ 1 →
      ∀ e, 0 < e → e ≤ e₁ → ∀ z, ∫⁻ y, ENNReal.ofReal (wt θ (e ^ 2) (V y)) ∂kern P e (r₁ t e) (r₂ t e) z ≤
        ENNReal.ofReal ((1 - c₁ * e ^ 2) * wt θ (e ^ 2) (V z) + D * e ^ 2) := by
  have c0 := H.c0
  obtain ⟨B, B0, hB⟩ := expo K H Ls
  refine ⟨min (1 / (B + 1)) (c₀ / (4 * (B + 1))), by positivity, fun θ θ0 hθ => ?_⟩
  have t1 : B * θ ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).mp (hθ.trans (min_le_left _ _)); nlinarith
  have t2 : B * θ ≤ c₀ / 4 := by
    have := (le_div_iff₀ (by positivity)).mp (hθ.trans (min_le_right _ _)); nlinarith
  obtain ⟨h₁, h10, h11, c₁, c10, D, D0, cl⟩ := close θ0 (by positivity : 0 < c₀ / 4) (by positivity : 0 ≤ B + c₀ / 2)
  have e00 := K.e0
  refine ⟨min (min e₀ h₁) (c₀ / (4 * (B + 1))), by positivity, (min_le_left _ _).trans ((min_le_left _ _).trans K.e1), c₁, c10, D, D0,
    fun t ht e e0 he z => ?_⟩
  have he₀ : e ≤ e₀ := he.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e1 : e ≤ 1 := he₀.trans K.e1
  have se : e ^ 2 ≤ e := by nlinarith
  have e2 : B * e ^ 2 ≤ c₀ / 4 := by
    have := (le_div_iff₀ (by positivity)).mp (he.trans (min_le_right _ _))
    nlinarith [mul_le_mul_of_nonneg_left se B0]
  have st := hB θ θ0.le t1 t ht e e0 he₀ z
  have V0 := H.V0 z
  have pos : 0 < e ^ 2 := by positivity
  have hG : e ^ 2 * (-c₀ * V z + B + B * (θ + e ^ 2) * (1 + V z)) ≤
      -(c₀ / 4 * (min (e ^ 2 * V z) 1 + e ^ 2 * (e ^ 2 * V z))) + (B + c₀ / 2) * e ^ 2 := by
    have a1 : B * (θ + e ^ 2) * (1 + V z) ≤ c₀ / 2 * (1 + V z) := by gcongr; linarith
    have a2 : min (e ^ 2 * V z) 1 ≤ e ^ 2 * V z := min_le_left _ _
    have a3 : e ^ 2 * (e ^ 2 * V z) ≤ 1 * (e ^ 2 * V z) := by gcongr; linarith
    have a4 := mul_le_mul_of_nonneg_left a1 pos.le
    have a5 := mul_le_mul_of_nonneg_left (add_le_add a2 a3) (by positivity : 0 ≤ c₀ / 4)
    linarith
  have fin := cl (e ^ 2) pos (se.trans (he.trans ((min_le_left _ _).trans (min_le_right _ _)))) (V z) V0 _ hG
  have w0 : 0 ≤ wt θ (e ^ 2) (V z) := (wt_pos pos V0).le
  have mw : Measurable fun y : E × E => ENNReal.ofReal (wt θ (e ^ 2) (V y)) := ((wt_meas _ _).comp H.smooth.continuous.measurable).ennreal_ofReal
  have mn : Measurable fun w => next e z (r₁ t e z w) (r₂ t e z w) := (next_meas (K.m₁ t e) (K.m₂ t e)).comp measurable_prodMk_left
  rw [kern_apply P (K.m₁ t e) (K.m₂ t e), lintegral_map mw mn]
  calc _ ≤ ∫⁻ w, ENNReal.ofReal (wt θ (e ^ 2) (V z)) * ENNReal.ofReal (exp (θ / (1 + e ^ 2 * V z) *
        (V (next e z (r₁ t e z w) (r₂ t e z w)) - V z))) ∂P := by
        refine lintegral_mono fun w => ?_
        rw [← ENNReal.ofReal_mul w0]
        exact ENNReal.ofReal_le_ofReal (wt_step pos θ0.le V0 (H.V0 _))
    _ = ENNReal.ofReal (wt θ (e ^ 2) (V z)) * ∫⁻ w, ENNReal.ofReal (exp (θ / (1 + e ^ 2 * V z) *
        (V (next e z (r₁ t e z w) (r₂ t e z w)) - V z))) ∂P := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by gcongr
    _ = _ := (ENNReal.ofReal_mul w0).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal fin

end RTS.LamDrift
