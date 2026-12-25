import RTS.Bias.RandomLength.NearShortLength

/-!
# The drift condition for a random number of steps (paper: `prop:random-length`)

Far from the origin a trajectory follows the direction of the score at all its times, unless the first velocity points almost exactly outwards or the noise is large
(`follow`). So in the mean the weight `e^{λ|x|}` grows by a factor `1 + ζ` at most after any length `k t ≤ S`, and it decreases by a fixed factor after a length of at least
`s` (`mean_len`). If the lengths of at least `s` have the probability `g`, the chain with a random number of steps contracts the weight outside a ball, with constants that
depend on `g`, `s` and `S`, and not on the step size and on the noise level (`drift_Vk`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.VaryDrift

open Sampler FlowSteps AvgKick ShadowThm BiasHarris BiasKernel BiasMain BiasTame BiasSource BiasRun BiasDrift VaryMix VaryShort

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- Far from the origin the displacement after `k` steps has almost the length `k t` in the direction of the score, for all `k t ≤ S`. -/
theorem follow (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S sb : ℝ} (S0 : 0 < S) (sb0 : 0 ≤ sb) : ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧
    ∀ κ Q ε : ℝ, 0 < κ → κ ≤ 1 → 0 < Q → 0 < ε → ∃ R₀ t₀ : ℝ, 0 < R₀ ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ (sg : E → ℝ), (∀ x, |sg x| ≤ sb) →
      ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 2 → ∀ (x : E), R₀ ≤ ‖x‖ → ‖(‖scr L x‖)⁻¹ • scr L x‖ = 1 ∧ ⟪x, (‖scr L x‖)⁻¹ • scr L x⟫ ≤ -(μ * ‖x‖) ∧ S / μ ≤ ‖x‖ ∧
        ∀ k : ℕ, k * t ≤ S → ∀ (u : Dir E) (ω : Fin k → E), dv ((‖scr L x‖)⁻¹ • scr L x) u ≤ 2 - 2 * κ → t * ∑ j, (M * S + sb * ‖ω j‖) ^ 2 ≤ Q →
          k * t - ⟪Xt L sg a t ⟨k, ω⟩ x u - x, (‖scr L x‖)⁻¹ • scr L x⟫ ≤ ε := by
  have m0 := h.m0
  have M0 := h.M0
  have b0 := h.b0
  have cn := ShadowThm.cod_ne hD
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = (cod E : ℝ)⁻¹ := ⟨_, rfl⟩
  have c0 : 0 < c₀ := by rw [hc₀]; positivity
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = min 1 (m / (4 * M)) := ⟨_, rfl⟩
  have μ0 : 0 < μ := by rw [hμ]; exact lt_min one_pos (by positivity)
  have μ1 : μ ≤ 1 := by rw [hμ]; exact min_le_left _ _
  have μ2 : μ ≤ m / (4 * M) := by rw [hμ]; exact min_le_right _ _
  refine ⟨μ, μ0, μ1, fun κ Q ε κ0 κ1 Q0 ε0 => ?_⟩
  obtain ⟨X1, hX1⟩ : ∃ X1, X1 = c₀ * Q / κ := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X2, X2 = 24 / (c₀ * κ * ε) := ⟨_, rfl⟩
  have X10 : 0 < X1 := by rw [hX1]; positivity
  have X20 : 0 < X2 := by rw [hX2]; positivity
  have s0 := norm_nonneg (scr L 0)
  have y1 : 0 ≤ 4 * b / m := by positivity
  have y2 : 0 ≤ ‖scr L 0‖ / M := by positivity
  have y3 : 0 ≤ S / μ := by positivity
  have y4 : 0 ≤ 2 * (X1 + X2) / m := by positivity
  refine ⟨1 + 4 * b / m + ‖scr L 0‖ / M + S / μ + 2 * (X1 + X2) / m, ε / 8, by linarith, by positivity, fun t t0 tb sg hsg a a1 a2 x hx => ?_⟩
  have r1 : 1 ≤ ‖x‖ := by linarith
  have r2 : 4 * b / m ≤ ‖x‖ := by linarith
  have r3 : ‖scr L 0‖ / M ≤ ‖x‖ := by linarith
  have r4 : S / μ ≤ ‖x‖ := by linarith
  have r5 : 2 * (X1 + X2) / m ≤ ‖x‖ := by linarith
  rw [div_le_iff₀ m0] at r2 r5
  rw [div_le_iff₀ M0] at r3
  obtain ⟨g3, xe⟩ := far h r1 r2 r3 μ0 μ2
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, σ₀ = ‖scr L x‖ := ⟨_, rfl⟩
  rw [← hσ₀] at g3 xe ⊢
  have mr : 0 ≤ m * ‖x‖ := by positivity
  have g4 : X1 + X2 ≤ σ₀ := by linarith
  have σp : 0 < σ₀ := by linarith
  obtain ⟨e, he⟩ : ∃ e, e = σ₀⁻¹ • scr L x := ⟨_, rfl⟩
  have ne : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, Real.norm_of_nonneg σp.le, ← hσ₀, inv_mul_cancel₀ σp.ne']
  have es : scr L x = σ₀ • e := by rw [he, smul_smul, mul_inv_cancel₀ σp.ne', one_smul]
  rw [← he] at xe ⊢
  refine ⟨ne, xe, r4, fun k kS u ω hu hω => ?_⟩
  -- the field near `x`
  obtain ⟨c, hc⟩ : ∃ c, c = a * c₀ := ⟨_, rfl⟩
  have cp : 0 < c := by rw [hc]; exact mul_pos (by linarith) c0
  have cl : c₀ / 2 ≤ c := by rw [hc]; have := mul_le_mul_of_nonneg_right a1 c0.le; linarith
  have cu : c ≤ 2 * c₀ := by rw [hc]; exact mul_le_mul_of_nonneg_right a2 c0.le
  have hF : ∀ (j : Fin k) (y : E), ‖y - x‖ ≤ S → ∃ d, ‖d‖ ≤ M * S + sb * ‖ω j‖ ∧ gn (scr L) sg a (ω j) y = c • (σ₀ • e + d) := fun j y hy => by
    refine ⟨scr L y - scr L x + sg y • ω j, ?_, ?_⟩
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (h.lip y x).trans (mul_le_mul_of_nonneg_left hy M0.le)
      · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hsg y) (norm_nonneg _)
    · rw [← es, gn, ← hc₀, ← hc]; congr 1; abel
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ j, t * c * (M * S + sb * ‖ω j‖) ^ 2 / (2 * σ₀) := ⟨_, rfl⟩
  have Ye : Y = c / (2 * σ₀) * (t * ∑ j, (M * S + sb * ‖ω j‖) ^ 2) := by
    rw [hY, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have Y1 : Y ≤ κ := by
    rw [Ye]
    have h1 : c₀ * Q / κ ≤ σ₀ := by linarith
    rw [div_le_iff₀ κ0] at h1
    have p : 0 ≤ t * ∑ j, (M * S + sb * ‖ω j‖) ^ 2 := mul_nonneg t0.le (Finset.sum_nonneg fun j _ => sq_nonneg _)
    calc c / (2 * σ₀) * (t * ∑ j, (M * S + sb * ‖ω j‖) ^ 2) ≤ 2 * c₀ / (2 * σ₀) * Q := by gcongr
      _ = c₀ * Q / σ₀ := by field_simp
      _ ≤ κ := by rw [div_le_iff₀ σp]; linarith
  have Y0 : 0 ≤ Y := by rw [hY]; exact Finset.sum_nonneg fun j _ => by positivity
  obtain ⟨A, hA⟩ : ∃ A, A = t / (1 - exp (-(t * c * σ₀ * κ / 2))) := ⟨_, rfl⟩
  have tr := track (g := gn (scr L) sg a) ne (S := S) cp σp κ0 t0 pos_DKD DKD_sums.1 DKD_sums.2 hA k ω (fun j => M * S + sb * ‖ω j‖) hF (x, u)
    (by simp only [sub_self, norm_zero, zero_add]; exact kS) (by rw [← hY]; simp only; linarith)
  rw [← hY, ← DKD_scale] at tr
  simp only at tr
  have β0 : 0 < t * c * σ₀ * κ / 2 := by positivity
  obtain ⟨A0, A1⟩ := geom_bd t0 β0
  rw [← hA] at A0 A1
  have A2 : t / (t * c * σ₀ * κ / 2) ≤ ε / 6 := by
    have h1 : 24 / (c₀ * κ * ε) ≤ σ₀ := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    have e1 : t / (t * c * σ₀ * κ / 2) = 2 / (c * σ₀ * κ) := by field_simp
    rw [e1, div_le_iff₀ (by positivity)]
    have h2 : 0 ≤ ε * (σ₀ * κ) := by positivity
    have := mul_le_mul_of_nonneg_left cl h2
    linarith
  refine le_trans tr ?_
  have h1 : A * dv e u ≤ A * 2 := mul_le_mul_of_nonneg_left (dv_le ne u) A0
  have h2 : (A + t) * Y ≤ (A + t) * 1 := mul_le_mul_of_nonneg_left (Y1.trans κ1) (by linarith)
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A displacement of length at most `T` that follows the inward direction `e` up to `ε` does not increase the norm by more than `η`, `η² = 2 S ε`. -/
theorem ends {x Δ e : E} (he : ‖e‖ = 1) {S T μ ε η : ℝ} (μ0 : 0 < μ) (T0 : 0 ≤ T) (TS : T ≤ S) (hx : S / μ ≤ ‖x‖) (hxe : ⟪x, e⟫ ≤ -(μ * ‖x‖))
    (hΔ : ‖Δ‖ ≤ T) (hd : T - ⟪Δ, e⟫ ≤ ε) (ε0 : 0 ≤ ε) (η0 : 0 ≤ η) (hη : 2 * S * ε ≤ η ^ 2) : ‖x + Δ‖ ≤ ‖x‖ + η := by
  have a1 : ‖x + T • e‖ ≤ ‖x‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [norm_add_sq_real, inner_smul_right, norm_smul, he, mul_one, Real.norm_of_nonneg T0]
    rw [div_le_iff₀ μ0] at hx
    have := mul_le_mul_of_nonneg_left hxe T0
    have := mul_le_mul_of_nonneg_left (TS.trans hx) T0
    have : 0 ≤ T * (‖x‖ * μ) := by positivity
    linarith
  have a2 : ‖Δ - T • e‖ ≤ η := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) η0 two_ne_zero).mp ?_
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, he, mul_one, Real.norm_of_nonneg T0]
    have b1 : ‖Δ‖ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΔ 2
    have b2 := mul_le_mul_of_nonneg_left hd T0
    have b3 := mul_le_mul_of_nonneg_right TS ε0
    linarith
  have e1 : x + Δ = (x + T • e) + (Δ - T • e) := by abel
  rw [e1]
  exact (norm_add_le _ _).trans (add_le_add a1 a2)

variable [Nontrivial E]

omit [Nontrivial E] in
/-- The path length of `k` steps. -/
theorem path_Xt {t : ℝ} (t0 : 0 ≤ t) (sg : E → ℝ) (a : ℝ) (k : ℕ) (ω : Fin k → E) (x : E) (u : Dir E) : ‖Xt L sg a t ⟨k, ω⟩ x u - x‖ ≤ k * t := by
  have := run_disp (g := gn (scr L) sg a) (DKD 1) t0 k ω (x, u)
  rwa [pos_DKD.dsum, DKD_sums.1, mul_one, ← DKD_scale] at this

/-- **The mean of the weight after `k` steps.** Outside a ball it grows by a factor `1 + ζ` at most, and after a length of at least `s` it decreases by the factor `θ + ζ`,
where `θ < 1` does not depend on `ζ`. All constants are uniform in the step size, in the number of steps with `k t ≤ S` and in the noise level. -/
theorem mean_len (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S sb lam s : ℝ} (S0 : 0 < S) (sb0 : 0 ≤ sb) (l0 : 0 < lam) (s0 : 0 < s) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ ζ : ℝ, 0 < ζ → ∃ K₁ t₀ : ℝ, 0 < K₁ ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ sg : E → ℝ, Measurable sg → (∀ x, |sg x| ≤ sb) →
      ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 2 → ∀ k : ℕ, k * t ≤ S → ∀ x : E,
        ∫⁻ y, ENNReal.ofReal (wt lam y) ∂Sk L sg a t k x ≤ ENNReal.ofReal ((1 + ζ) * wt lam x + K₁) ∧
          (s ≤ k * t → ∫⁻ y, ENNReal.ofReal (wt lam y) ∂Sk L sg a t k x ≤ ENNReal.ofReal ((θ + ζ) * wt lam x + K₁)) := by
  have M0 := h.M0
  obtain ⟨μ, μ0, μ1, F⟩ := follow h hD S0 sb0
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = s * μ / 4 := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = exp (-(lam * δ)) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; exact exp_pos _
  have θ1 : θ < 1 := by rw [hθ, ← exp_zero]; exact exp_lt_exp.mpr (neg_lt_zero.mpr (by positivity))
  refine ⟨θ, θ0, θ1, fun ζ ζ0 => ?_⟩
  have eS := exp_pos (lam * S)
  obtain ⟨η, hη⟩ : ∃ η, η = ζ / (4 * exp (lam * S)) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have q1 : exp (lam * S) * (2 * η) = ζ / 2 := by rw [hη]; field_simp; ring
  obtain ⟨r, hr⟩ : ∃ r, r = log (1 + ζ / 2) / lam := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact div_pos (log_pos (by linarith)) l0
  have er : exp (lam * r) = 1 + ζ / 2 := by rw [hr, mul_div_cancel₀ _ l0.ne', exp_log (by positivity)]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (r ^ 2 / (2 * S)) (s * μ ^ 2 / 32) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  have ε1 : 2 * S * ε ≤ r ^ 2 := by
    have : ε ≤ r ^ 2 / (2 * S) := by rw [hε]; exact min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have ε2 : ε ≤ s * μ ^ 2 / 32 := by rw [hε]; exact min_le_right _ _
  obtain ⟨κ, κ0, κ1, hκ⟩ := cap_small (E := E) hD η0
  obtain ⟨Q, Q0, hQ⟩ := noise_small (E := E) (u := M * S) (v := sb) S0 η0
  obtain ⟨R₀, t₀, R0, t00, F⟩ := F κ Q ε κ0 κ1 Q0 ε0
  refine ⟨exp (lam * (R₀ + S)), t₀, exp_pos _, t00, fun t t0 tt sg msg hsg a a1 a2 k kS x => ?_⟩
  have mF := meas_endp (L := L) (sg := sg) h.contScr.continuous.measurable msg a t k
  have ew : ∫⁻ y, ENNReal.ofReal (wt lam y) ∂Sk L sg a t k x =
      ∫⁻ θ' : Dir E × (Fin k → E), ENNReal.ofReal (wt lam (Xt L sg a t ⟨k, θ'.2⟩ x θ'.1)) ∂(unif E).prod (noise E k) := by
    rw [Sk, lintegral_ker mF (meas_wt lam).ennreal_ofReal]; rfl
  rw [ew]
  have w0 := wt_pos lam x
  have k0 : (0 : ℝ) ≤ k * t := by positivity
  have path : ∀ θ' : Dir E × (Fin k → E), ‖Xt L sg a t ⟨k, θ'.2⟩ x θ'.1‖ ≤ ‖x‖ + S := fun θ' => by
    have q := path_Xt (L := L) t0.le sg a k θ'.2 x θ'.1
    have := norm_le_norm_add_norm_sub' (Xt L sg a t ⟨k, θ'.2⟩ x θ'.1) x
    linarith
  rcases lt_or_ge ‖x‖ R₀ with hx | hx
  · have bd : ∀ c : ℝ, 0 ≤ c → ∫⁻ θ' : Dir E × (Fin k → E), ENNReal.ofReal (wt lam (Xt L sg a t ⟨k, θ'.2⟩ x θ'.1)) ∂(unif E).prod (noise E k) ≤
        ENNReal.ofReal (c * wt lam x + exp (lam * (R₀ + S))) := fun c c0 => by
      have : ∀ θ' : Dir E × (Fin k → E), ENNReal.ofReal (wt lam (Xt L sg a t ⟨k, θ'.2⟩ x θ'.1)) ≤ ENNReal.ofReal (c * wt lam x + exp (lam * (R₀ + S))) := fun θ' => by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : wt lam (Xt L sg a t ⟨k, θ'.2⟩ x θ'.1) ≤ exp (lam * (R₀ + S)) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((path θ').trans (by linarith)) l0.le)
        have h2 : 0 ≤ c * wt lam x := mul_nonneg c0 w0.le
        linarith
      refine (lintegral_mono this).trans ?_
      rw [lintegral_const, measure_univ, mul_one]
    exact ⟨bd _ (by linarith), fun _ => bd _ (by linarith)⟩
  obtain ⟨ne, xe, r4, H⟩ := F t t0 tt sg hsg a a1 a2 x hx
  obtain ⟨e, he⟩ : ∃ e, e = (‖scr L x‖)⁻¹ • scr L x := ⟨_, rfl⟩
  rw [← he] at ne xe H
  let B₁ : Set (Dir E) := {u | 2 - 2 * κ < dv e u}
  let B₂ : Set (Fin k → E) := {ω | Q < t * ∑ j, (M * S + sb * ‖ω j‖) ^ 2}
  have m1 : MeasurableSet B₁ := by
    refine measurableSet_lt measurable_const ?_
    exact measurable_const.sub (RadialLaw.measurable_cosine e)
  have m2 : MeasurableSet B₂ := by
    refine measurableSet_lt measurable_const ?_
    fun_prop
  have mB : MeasurableSet ((B₁ ×ˢ univ) ∪ (univ ×ˢ B₂)) := (m1.prod MeasurableSet.univ).union (MeasurableSet.univ.prod m2)
  have p2 : noise E k B₂ ≤ ENNReal.ofReal η := by
    rcases Nat.eq_zero_or_pos k with rfl | kp
    · have : B₂ = ∅ := eq_empty_of_forall_notMem fun ω hω => by
        have : Q < t * ∑ j : Fin 0, (M * S + sb * ‖ω j‖) ^ 2 := hω
        rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero] at this
        exact absurd this (not_lt.mpr Q0.le)
      rw [this, measure_empty]; exact zero_le
    · refine (measure_mono fun ω hω => ?_).trans (hQ k kp)
      have hω' : Q < t * ∑ j, (M * S + sb * ‖ω j‖) ^ 2 := hω
      have k0' : (0 : ℝ) < k := by exact_mod_cast kp
      have : t ≤ S / k := by rw [le_div_iff₀ k0']; linarith
      exact hω'.trans_le (mul_le_mul_of_nonneg_right this (Finset.sum_nonneg fun j _ => sq_nonneg _))
  have pB : ((unif E).prod (noise E k)) ((B₁ ×ˢ univ) ∪ (univ ×ˢ B₂)) ≤ ENNReal.ofReal (2 * η) := by
    refine (measure_union_le _ _).trans ?_
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul, two_mul, ENNReal.ofReal_add η0.le η0.le]
    exact add_le_add (hκ e ne) p2
  have up : ∀ θ' : Dir E × (Fin k → E), wt lam (Xt L sg a t ⟨k, θ'.2⟩ x θ'.1) ≤ exp (lam * S) * wt lam x := fun θ' => by
    simp only [wt]; rw [← exp_add]
    exact exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left (path θ') l0.le; linarith)
  have good : ∀ θ' : Dir E × (Fin k → E), θ' ∉ (B₁ ×ˢ univ) ∪ (univ ×ˢ B₂) → k * t - ⟪Xt L sg a t ⟨k, θ'.2⟩ x θ'.1 - x, e⟫ ≤ ε := fun θ' hθ' => by
    obtain ⟨u, ω⟩ := θ'
    simp only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or, B₁, B₂, mem_setOf_eq, not_lt] at hθ'
    exact H k kS u ω hθ'.1 hθ'.2
  have expo : ∀ {y : E} {d : ℝ}, ‖y‖ ≤ ‖x‖ + d → wt lam y ≤ exp (lam * d) * wt lam x := fun {y d} hy => by
    simp only [wt]; rw [← exp_add]
    exact exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left hy l0.le; linarith)
  refine ⟨?_, fun hs => ?_⟩
  · have := lint_split (P := (unif E).prod (noise E k)) (f := fun θ' => wt lam (Xt L sg a t ⟨k, θ'.2⟩ x θ'.1)) (a := 1 + ζ / 2) (b := exp (lam * S))
      (v := wt lam x) (η := 2 * η) (by positivity) eS.le w0.le (by linarith) mB pB (fun θ' hθ' => ?_) up
    · rw [q1] at this
      refine this.trans (ENNReal.ofReal_le_ofReal ?_)
      have := exp_pos (lam * (R₀ + S))
      linarith
    · have q := ends (x := x) ne μ0 k0 kS r4 xe (path_Xt (L := L) t0.le sg a k θ'.2 x θ'.1) (good θ' hθ') ε0.le r0.le ε1
      rw [add_sub_cancel] at q
      rw [← er]; exact expo q
  · have := lint_split (P := (unif E).prod (noise E k)) (f := fun θ' => wt lam (Xt L sg a t ⟨k, θ'.2⟩ x θ'.1)) (a := θ) (b := exp (lam * S))
      (v := wt lam x) (η := 2 * η) θ0.le eS.le w0.le (by linarith) mB pB (fun θ' hθ' => ?_) up
    · rw [q1] at this
      refine this.trans (ENNReal.ofReal_le_ofReal ?_)
      have := exp_pos (lam * (R₀ + S))
      have := mul_nonneg ζ0.le w0.le
      linarith
    · have kt0 : 0 < k * t := s0.trans_le hs
      have hh : k * t / μ ≤ ‖x‖ := le_trans (by gcongr) r4
      have q := shorten (x := x) ne kt0 μ0 μ1 hh xe (path_Xt (L := L) t0.le sg a k θ'.2 x θ'.1) ((good θ' hθ').trans (ε2.trans (by gcongr)))
      rw [add_sub_cancel] at q
      have q' : ‖Xt L sg a t ⟨k, θ'.2⟩ x θ'.1‖ ≤ ‖x‖ + -δ := by
        have : s * μ / 4 ≤ k * t * μ / 4 := by gcongr
        rw [hδ]; linarith
      have := expo q'
      rwa [mul_neg, ← hθ] at this

/-- The weighted sum of the two factors. -/
theorem wsum {p : ℕ → ℝ} {K : ℕ} (hp : Wts p K) {t s g θ ζ v K₁ : ℝ} (θ1 : θ < 1) (v0 : 0 ≤ v)
    (hg : g ≤ ∑ k ∈ (Finset.range (K + 1)).filter (fun k : ℕ => s ≤ k * t), p k) :
    ∑ k ∈ Finset.range (K + 1), p k * ((if s ≤ k * t then θ + ζ else 1 + ζ) * v + K₁) ≤ (1 + ζ - (1 - θ) * g) * v + K₁ := by
  have e : ∀ k : ℕ, p k * ((if s ≤ k * t then θ + ζ else 1 + ζ) * v + K₁) = ((1 + ζ) * v + K₁) * p k - (1 - θ) * v * (if s ≤ k * t then p k else 0) := fun k => by
    split_ifs <;> ring
  simp only [e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.one, ← Finset.sum_filter]
  have := mul_le_mul_of_nonneg_left hg (mul_nonneg (by linarith : 0 ≤ 1 - θ) v0)
  linarith

/-- **The drift condition for a random number of steps.** The constants depend on the probability `g` of the lengths of at least `s` and on the bound `S` of the lengths,
and not on the step size, on the law of the number of steps and on the noise level. -/
theorem drift_Vk (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S sb lam s g : ℝ} (S0 : 0 < S) (sb0 : 0 ≤ sb) (l0 : 0 < lam) (s0 : 0 < s) (g0 : 0 < g) (g1 : g ≤ 1) :
    ∃ q K₁ t₀ : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 < K₁ ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ (K : ℕ) (p : ℕ → ℝ), K * t ≤ S → Wts p K →
      g ≤ ∑ k ∈ (Finset.range (K + 1)).filter (fun k : ℕ => s ≤ k * t), p k → ∀ sg : E → ℝ, Measurable sg → (∀ x, |sg x| ≤ sb) → ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 2 →
        Drift (Vk L sg a t p K) (wt lam) q K₁ := by
  obtain ⟨θ, θ0, θ1, H⟩ := mean_len h hD S0 sb0 l0 s0
  have a0 : 0 < (1 - θ) * g := mul_pos (by linarith) g0
  have a1 : (1 - θ) * g ≤ 1 := by nlinarith
  obtain ⟨K₁, t₀, k1, t00, H⟩ := H ((1 - θ) * g / 2) (by positivity)
  refine ⟨1 - (1 - θ) * g / 2, K₁, t₀, by linarith, by linarith, k1, t00, fun t t0 tt K p hK hp hg sg msg hsg a h1 h2 => ?_⟩
  refine ⟨meas_wt lam, one_le_wt l0.le, by linarith, by linarith, k1, fun x => ?_⟩
  have w0 := (wt_pos lam x).le
  rw [lint_Vk h.contScr.continuous.measurable msg a t hp (meas_wt lam).ennreal_ofReal]
  have nn : ∀ k : ℕ, 0 ≤ (if s ≤ k * t then θ + (1 - θ) * g / 2 else 1 + (1 - θ) * g / 2) * wt lam x + K₁ := fun k => by
    split_ifs <;> positivity
  calc ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (p k) * ∫⁻ y, ENNReal.ofReal (wt lam y) ∂Sk L sg a t k x
      ≤ ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (p k * ((if s ≤ k * t then θ + (1 - θ) * g / 2 else 1 + (1 - θ) * g / 2) * wt lam x + K₁)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [ENNReal.ofReal_mul (hp.nn k)]
        refine mul_le_mul' le_rfl ?_
        have kS : k * t ≤ S := le_trans (by gcongr; exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hK
        obtain ⟨b1, b2⟩ := H t t0 tt sg msg hsg a h1 h2 k kS x
        split_ifs with hs
        · exact b2 hs
        · exact b1
    _ = ENNReal.ofReal (∑ k ∈ Finset.range (K + 1), p k * ((if s ≤ k * t then θ + (1 - θ) * g / 2 else 1 + (1 - θ) * g / 2) * wt lam x + K₁)) :=
        (ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (hp.nn k) (nn k)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ((wsum hp θ1 w0 hg).trans (le_of_eq ?_))
        ring

end RTS.VaryDrift
