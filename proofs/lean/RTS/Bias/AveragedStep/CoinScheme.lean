import RTS.Bias.AveragedStep.SchemeNoiseConstants
import RTS.Bias.AveragedStep.TemperedLeadingOrder

/-!
# The scheme that chooses DKD or KDK at random (paper: `res:schemes`)

* `tilt`: let a word have drift arc and kick arc `T`, and let `|η| ≤ K σ² h²`. The averaged density changes `ρ₀ (1 + η (L - m))`
  by the change of `ρ₀` in the clean word plus `(η T h - c κ σ² h³ / 12) (u·s) π`, up to `O(σ² h⁴)`.
* `coin_law`: `coin (dens ..)` is the density of the law of a trajectory whose steps are chosen by independent fair coins.
* `coin_noise`, `coin_temper`: its noise source and its tempered density. Both contain the mean of `κ` over the coins.
-/

open Real MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgCoin

open Sampler AvgStep AvgWord AvgSource AvgSchemes AvgTemper ShadowThm FlowSteps

/-! ### Means over coins -/

theorem coin_lin (f g : List Bool → ℝ) (a : ℝ) (m : ℕ) : coin (fun l => f l + a * g l) m = coin f m + a * coin g m := by
  simp only [coin_eq, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

theorem coin_const (a : ℝ) (m : ℕ) : coin (fun _ => a) m = a := by
  rw [coin_eq]; simp

theorem coin_bound {f g : List Bool → ℝ} (m : ℕ) (h : ∀ l, l.length = m → |f l| ≤ g l) : |coin f m| ≤ coin g m := by
  rw [coin_eq, coin_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m)]
  gcongr
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => h _ (by simp))

/-- Drift arc and kick arc of the random trajectory. -/
theorem rword_sums : ∀ l : List Bool, (dsum (sub (rword false l)) = l.length ∧ ksum (sub (rword false l)) = l.length) ∧
    (dsum (sub (rword true l)) = l.length ∧ ksum (sub (rword true l)) = l.length + 1 / 2)
  | [] => by simp [rword, sub, dsum, ksum]
  | true :: l => by
    obtain ⟨⟨a, b⟩, -⟩ := rword_sums l
    obtain ⟨-, -, -, d, e⟩ := const_dkd
    have h1 : dsum (sub (dkd 1 ++ rword false l)) = l.length + 1 := by rw [sub_append, dsum_append, d, a]; ring
    have h2 : ksum (sub (dkd 1 ++ rword false l)) = l.length + 1 := by rw [sub_append, ksum_append, e, b]; ring
    have h3 : sub ((Sub.kick (1 / 2), (1 : ℝ)) :: (dkd 1 ++ rword false l)) =
      .kick (1 / 2) :: sub (dkd 1 ++ rword false l) := rfl
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [rword, h1]; push_cast [List.length_cons]; ring
    · rw [rword, h2]; push_cast [List.length_cons]; ring
    · rw [rword, h3, dsum, h1]; push_cast [List.length_cons]; ring
    · rw [rword, h3, ksum, h2]; push_cast [List.length_cons]; ring
  | false :: l => by
    obtain ⟨-, a, b⟩ := rword_sums l
    have h3 : ∀ x : ℝ, sub ((Sub.kick x, (1 : ℝ)) :: (Sub.drift 1, 1) :: rword true l) =
      .kick x :: .drift 1 :: sub (rword true l) := fun _ => rfl
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [rword, h3, dsum, dsum, a]; push_cast [List.length_cons]; ring
    · rw [rword, h3, ksum, ksum, b]; push_cast [List.length_cons]; ring
    · rw [rword, h3, dsum, dsum, a]; push_cast [List.length_cons]; ring
    · rw [rword, h3, ksum, ksum, b]; push_cast [List.length_cons]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {L : E → ℝ}

local notation "nn" => (cod E : ℝ)

/-- **Change of a tempered density in one word.** -/
theorem tilt (hL : ContDiff ℝ 5 L) (hD : 2 ≤ Module.finrank ℝ E) (l : List (Sub × ℝ)) {T : ℝ}
    (h1 : dsum (sub l) = T) (h2 : ksum (sub l) = T) (m R Sg : ℝ) {K : ℝ} (K0 : 0 ≤ K) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h σ η : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ σ → σ ≤ Sg → |η| ≤ K * (σ ^ 2 * h ^ 2) →
      |(dens nn⁻¹ σ (scr L) (sw h l) (fun z => rho0 L z * (1 + η * (L z.1 - m))) z - rho0 L z * (1 + η * (L z.1 - m))) -
        (dens nn⁻¹ 0 (scr L) (sw h l) (rho0 L) z - rho0 L z) -
        (η * T * h - nn⁻¹ * kap 0 l * σ ^ 2 * h ^ 3 / 12) * src L z.1 z.2| ≤ C * (σ ^ 2 * h ^ 4) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, C0, hC⟩ := word_noise hL hD l R Sg
  have dL : Differentiable ℝ L := hL.differentiable (by norm_num)
  let g : E → ℝ := fun x => exp (-L x) * (L x - m)
  have hg : ContDiff ℝ 2 g := (hL.of_le (by norm_num)).neg.exp.mul ((hL.of_le (by norm_num)).sub contDiff_const)
  obtain ⟨C', C0', hC'⟩ := first_order hL hD hg l R Sg
  refine ⟨C + K * C', by positivity, fun z h σ η hz h0 hh σ0 σ1 b1 => ?_⟩
  have k1 := hC z h 0 σ hz h0 hh (by simp) σ0 σ1
  have k2 := hC' z h σ hz h0 hh σ0 σ1
  simp only [add_zero, mul_one, abs_zero] at k1
  have b0 : Bd (rho0 L) := bd_pos (g := fun x => exp (-L x)) (by have := hL.continuous; fun_prop)
  have e1 : (fun z : Phase E => rho0 L z * (1 + η * (L z.1 - m))) = fun z => rho0 L z + η * g z.1 := by
    funext z; simp only [rho0, g]; ring
  have e2 := congrFun (dens_lin nn⁻¹ σ (cd_scr hL).continuous η (sw h l) b0 (bd_pos hg.continuous)) z
  rw [h1, h2] at k2
  have e3 : T * ⟪scr L z.1, (z.2 : E)⟫ * g z.1 - T * fderiv ℝ g z.1 z.2 = T * src L z.1 z.2 := by
    rw [← src_of dL m]; ring
  rw [e3] at k2
  rw [e1, e2]
  have e5 : dens nn⁻¹ σ (scr L) (sw h l) (rho0 L) z + η * dens nn⁻¹ σ (scr L) (sw h l) (fun z => g z.1) z -
      rho0 L z * (1 + η * (L z.1 - m)) - (dens nn⁻¹ 0 (scr L) (sw h l) (rho0 L) z - rho0 L z) -
        (η * T * h - nn⁻¹ * kap 0 l * σ ^ 2 * h ^ 3 / 12) * src L z.1 z.2 =
      (dens nn⁻¹ σ (scr L) (sw h l) (rho0 L) z - dens nn⁻¹ 0 (scr L) (sw h l) (rho0 L) z +
        nn⁻¹ * σ ^ 2 * h ^ 3 * (kap 0 l / 12) * src L z.1 z.2) +
      η * (dens nn⁻¹ σ (scr L) (sw h l) (fun z => g z.1) z - g z.1 - h * (T * src L z.1 z.2)) := by
    simp only [rho0, g]; ring
  rw [e5]
  refine (abs_add_le _ _).trans ((add_le_add k1 ((abs_mul _ _).le.trans (mul_le_mul b1 k2 (abs_nonneg _)
    (by positivity)))).trans (le_of_eq ?_))
  ring

/-- **Noise source of the random scheme.** The averaged density after `m` random steps minus the clean one is
`-(c κ̄ σ² h³ / 12) (u·s) π + O(σ² h⁴)`, where `κ̄` is the mean of `κ` over the coins. -/
theorem coin_noise (hL : ContDiff ℝ 5 L) (hD : 2 ≤ Module.finrank ℝ E) (m : ℕ) (R Sg : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h σ : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ σ → σ ≤ Sg →
      |coin (fun l => dens nn⁻¹ σ (scr L) (sw h (rword false l)) (rho0 L) z) m -
        coin (fun l => dens nn⁻¹ 0 (scr L) (sw h (rword false l)) (rho0 L) z) m +
        nn⁻¹ * σ ^ 2 * h ^ 3 / 12 * coin (fun l => kap 0 (rword false l)) m * src L z.1 z.2| ≤ C * (σ ^ 2 * h ^ 4) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  choose C C0 hC using fun l => word_noise hL hD (rword false l) R Sg
  refine ⟨coin C m, ?_, fun z h σ hz h0 h1 s0 s1 => ?_⟩
  · rw [coin_eq]; exact div_nonneg (Finset.sum_nonneg fun c _ => C0 _) (by positivity)
  have k := coin_bound (f := fun l => (dens nn⁻¹ σ (scr L) (sw h (rword false l)) (rho0 L) z +
      (-1) * dens nn⁻¹ 0 (scr L) (sw h (rword false l)) (rho0 L) z) +
      nn⁻¹ * σ ^ 2 * h ^ 3 / 12 * src L z.1 z.2 * kap 0 (rword false l)) (g := fun l => 0 + σ ^ 2 * h ^ 4 * C l) m
    fun l _ => by
      have := hC l z h 0 σ hz h0 h1 (by simp) s0 s1
      simp only [add_zero, mul_one, abs_zero] at this
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
      congr 1; ring
  rw [coin_lin, coin_lin, coin_lin, coin_const] at k
  refine le_trans (le_of_eq ?_) (k.trans (le_of_eq (by ring)))
  congr 1; ring

/-- **Temperature of the random scheme.** For `m + 1` random steps and
`η = c σ² h² / 12 · (13/16 (m+1) - 3/16)/(m+1)`, the averaged density changes `ρ₀ (1 + η (L - m₀))` by the same amount as the
clean density changes `ρ₀`, up to `O(σ² h⁴)`. -/
theorem coin_temper (hL : ContDiff ℝ 5 L) (hD : 2 ≤ Module.finrank ℝ E) (m : ℕ) (m₀ R Sg : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h σ η : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ σ → σ ≤ Sg →
      η = nn⁻¹ * (13 / 16 - 3 / (16 * ((m : ℝ) + 1))) * σ ^ 2 * h ^ 2 / 12 →
      |(coin (fun l => dens nn⁻¹ σ (scr L) (sw h (rword false l)) (fun z => rho0 L z * (1 + η * (L z.1 - m₀))) z) (m + 1) -
          rho0 L z * (1 + η * (L z.1 - m₀))) -
        (coin (fun l => dens nn⁻¹ 0 (scr L) (sw h (rword false l)) (rho0 L) z) (m + 1) - rho0 L z)| ≤ C * (σ ^ 2 * h ^ 4) := by
  choose C C0 hC using fun l => tilt hL hD (rword false l) (rword_sums l).1.1 (rword_sums l).1.2 m₀ R Sg (K := 1) zero_le_one
  have cN : (0 : ℝ) ≤ nn⁻¹ := by positivity
  have cN1 : nn⁻¹ ≤ 1 := Nat.cast_inv_le_one _
  have M0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨coin C (m + 1), ?_, fun z h σ η hz h0 h1 s0 s1 he => ?_⟩
  · rw [coin_eq]; exact div_nonneg (Finset.sum_nonneg fun c _ => C0 _) (by positivity)
  have b1 : |η| ≤ 1 * (σ ^ 2 * h ^ 2) := by
    have q0 : 3 / (16 * ((m : ℝ) + 1)) ≤ 3 / 16 := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have q1 : 0 ≤ 3 / (16 * ((m : ℝ) + 1)) := by positivity
    have q2 : 0 ≤ nn⁻¹ * (13 / 16 - 3 / (16 * ((m : ℝ) + 1))) := mul_nonneg cN (by linarith)
    have q3 : nn⁻¹ * (13 / 16 - 3 / (16 * ((m : ℝ) + 1))) ≤ 1 * 1 :=
      mul_le_mul cN1 (by linarith) (by linarith) zero_le_one
    rw [he, abs_of_nonneg (by positivity)]
    have : 0 ≤ σ ^ 2 * h ^ 2 := by positivity
    nlinarith
  have k := coin_bound (f := fun l => ((dens nn⁻¹ σ (scr L) (sw h (rword false l))
      (fun z => rho0 L z * (1 + η * (L z.1 - m₀))) z +
      (-1) * dens nn⁻¹ 0 (scr L) (sw h (rword false l)) (rho0 L) z) +
      nn⁻¹ * σ ^ 2 * h ^ 3 / 12 * src L z.1 z.2 * kap 0 (rword false l)) +
      (-1) * (rho0 L z * (1 + η * (L z.1 - m₀)) - rho0 L z + η * ((m : ℝ) + 1) * h * src L z.1 z.2))
    (g := fun l => 0 + σ ^ 2 * h ^ 4 * C l) (m + 1) fun l hl => by
      have := hC l z h σ η hz h0 h1 s0 s1 b1
      rw [hl] at this
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
      congr 1; push_cast; ring
  rw [coin_lin (fun _ => 0) C, coin_const, coin_lin, coin_lin, coin_lin, coin_const, (mean_kap m).1] at k
  refine le_trans (le_of_eq ?_) (k.trans (le_of_eq (by ring)))
  congr 1
  rw [he]; field_simp; ring

/-- **The law of the random scheme.** The law of the end point of `m` random steps is the mean over the coins of the laws of the
words, and `coin (dens ..)` is its density. -/
theorem coin_law (c σ h : ℝ) {s : E → E} (hs : Continuous s) (m : ℕ) {ρ : Phase E → ℝ} (hr : Good ρ) :
    ∑ b : Fin m → Bool, ((2 : ℝ≥0∞) ^ m)⁻¹ •
      ((((volume : Measure E).prod (unif E)).withDensity fun z => ENNReal.ofReal (ρ z)).prod
        (Measure.pi fun _ : Fin (sw h (rword false (List.ofFn b))).length => stdGaussian E)).map
          (fun p => run (nf c σ s) (wrd (sw h (rword false (List.ofFn b))) p.2) p.1) =
      ((volume : Measure E).prod (unif E)).withDensity fun z =>
        ENNReal.ofReal (coin (fun l => dens c σ s (sw h (rword false l)) ρ z) m) := by
  have g := fun b : Fin m → Bool => good_dens c σ hs (sw h (rword false (List.ofFn b))) hr
  refine Measure.ext fun A hA => ?_
  rw [Measure.finsetSum_apply, withDensity_apply _ hA]
  have e : ∀ z : Phase E, ENNReal.ofReal (coin (fun l => dens c σ s (sw h (rword false l)) ρ z) m) =
      ∑ b : Fin m → Bool, ((2 : ℝ≥0∞) ^ m)⁻¹ * ENNReal.ofReal (dens c σ s (sw h (rword false (List.ofFn b))) ρ z) := fun z => by
    rw [coin_eq, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun b _ => (g b).nonneg z,
      Finset.mul_sum, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  simp only [e]
  rw [lintegral_finsetSum _ fun b _ => (g b).meas.ennreal_ofReal.const_mul _]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [word_law c σ hs _ hr, Measure.smul_apply, withDensity_apply _ hA, lintegral_const_mul _ (g b).meas.ennreal_ofReal,
    smul_eq_mul]

end RTS.AvgCoin
