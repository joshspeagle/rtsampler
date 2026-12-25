import RTS.Bias.AveragedStep.NoiseSourceDkd
import RTS.Bias.Shadow.ModifiedDensity
import RTS.Dynamics.GaussianEnergy.KdkGeneralStatement

/-!
# The noise term of the modified density (paper: `lem:onestep-noise`)

`Ph L (x, u) = -(1/24) uᵀH(x)u + (c/12) |P_u s(x)|²` is the modifier of the DKD step and `rh L h = e^{-L - h² Ph}` the
modified density. The noise part of the averaged step acts on the density before the kick.

* `noise_mod`: the noise parts of `rh L h` and of `ρ₀ - h² Ph ρ₀` differ by `O(t² h⁴)`, `t = c h σ`.
* `noise_Ph`: the noise part of `Ph ρ₀` is `½ t² ρ₀ dPh`, up to `O(t² (h + |W| + t))`, where `dPh` is the spherical Laplacian
  of `Ph`.
* `noise_en`: the noise part of `rh L h (L - m)` is `O(t² (h + |W| + t))`.
-/

open Real MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgShadowNoise

open Sampler AvgKick AvgTaylor AvgGauss AvgExpand AvgRay AvgMean AvgKickMean AvgNoise AvgStep AvgWord AvgSource AvgFourth
open AvgG4 ShadowThm ShadowMain FlowSteps KdkGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L : E → ℝ}

local notation "nn" => (cod E : ℝ)

/-- The modifier of the DKD step (`thm:shadow`). -/
noncomputable def Ph (L : E → ℝ) (p : E × E) : ℝ := phiD (Hess L) (scr L) nn⁻¹ p.1 p.2

/-- The modified density `ρ_h = e^{-h² φ} ρ₀`. -/
noncomputable def rh (L : E → ℝ) (h : ℝ) (p : E × E) : ℝ := exp (-L p.1) * exp (-(h ^ 2 * Ph L p))

theorem cd_Ph {k : ℕ} (hL : ContDiff ℝ (k + 2 : ℕ) L) : ContDiff ℝ k (Ph L) := by
  have cH : ContDiff ℝ k fun p : E × E => Hess L p.1 := (cd_Hess hL).comp contDiff_fst
  have cs : ContDiff ℝ k fun p : E × E => scr L p.1 :=
    ((cd_grad (k := k) (hL.of_le (by norm_cast; omega))).neg).comp contDiff_fst
  have cu : ContDiff ℝ k fun p : E × E => p.2 := contDiff_snd
  exact (contDiff_const.mul (cu.inner ℝ (cH.clm_apply cu))).add
    (contDiff_const.mul ((cs.sub ((cu.inner ℝ cs).smul cu)).norm_sq ℝ))

theorem Ph_dir (y : E) (u : Dir E) : Ph L (y, (u : E)) =
    -(1 / 24) * hu L y u + nn⁻¹ / 12 * (‖scr L y‖ ^ 2 - ⟪scr L y, (u : E)⟫ ^ 2) := by
  rw [Ph, phiD, perp_eq, hu, real_inner_comm]

/-- The point before the kick, for the midpoint `y`. -/
noncomputable def pt (y : E) (h : ℝ) (U : E) : E × E := (y - (h / 2) • U, U)

theorem cd_pt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : WithTop ℕ∞} {y U : X → E} {h : X → ℝ}
    (hy : ContDiff ℝ k y) (hh : ContDiff ℝ k h) (hU : ContDiff ℝ k U) : ContDiff ℝ k fun x => pt (y x) (h x) (U x) :=
  (hy.sub ((hh.div_const 2).smul hU)).prodMk hU

variable [MeasurableSpace E] [BorelSpace E]

theorem noise_mod (hL : ContDiff ℝ 6 L) (RS R T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (y : E) (h : ℝ) (u : Dir E) (W : E) (t : ℝ),
    ‖y‖ ≤ RS → |h| ≤ 1 → ‖W‖ ≤ R → 0 ≤ t → t ≤ T →
      |nz t W u (fun U => rh L h (pt y h U)) - nz t W u (fun U => r0 L (pt y h U)) +
        h ^ 2 * nz t W u (fun U => Ph L (pt y h U) * r0 L (pt y h U))| ≤ C * t ^ 2 * h ^ 4 := by
  let ρ : ((E × ℝ) × E) × ℝ → ℝ := fun q => r0 L (pt q.1.1.1 q.1.1.2 q.1.2) * exp (-(q.2 * Ph L (pt q.1.1.1 q.1.1.2 q.1.2)))
  have cp : ContDiff ℝ 4 fun q : ((E × ℝ) × E) × ℝ => pt q.1.1.1 q.1.1.2 q.1.2 :=
    cd_pt contDiff_fst.fst.fst contDiff_fst.fst.snd contDiff_fst.snd
  have cr : ContDiff ℝ 4 (r0 L) := ((hL.of_le (by norm_num)).comp contDiff_fst).neg.exp
  have cP : ContDiff ℝ 4 (Ph L) := cd_Ph (k := 4) (by exact_mod_cast hL)
  have cρ : ContDiff ℝ (2 + 2 : ℕ) ρ := (cr.comp cp).mul ((contDiff_snd.mul (cP.comp cp)).neg.exp)
  obtain ⟨C, C0, hC⟩ := nz_taylor 2 cρ (max RS 1) R T 1
  refine ⟨C, C0, fun y h u W t hy hh hW t0 tT => ?_⟩
  have h2 : |h ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg h) hh
  have k := hC (y, h) (by rw [Prod.norm_def]; exact max_le_max hy hh) u W t (h ^ 2) hW t0 tT h2
  have d : ∀ U : E, dh ρ (((y, h), U), 0) = -1 * (Ph L (pt y h U) * r0 L (pt y h U)) := fun U => by
    have a1 := hasDerivAt_dh (cρ.differentiable (by norm_num)) ((y, h), U) 0
    have a2 : HasDerivAt (fun κ : ℝ => r0 L (pt y h U) * exp (-(κ * Ph L (pt y h U)))) _ 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (Ph L (pt y h U))).fun_neg.exp).const_mul (r0 L (pt y h U))
    rw [a1.unique a2]; simp; ring
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Function.iterate_zero, id_eq, Function.iterate_one, d, nz_smul] at k
  have e0 : (fun U => ρ (((y, h), U), 0)) = fun U => r0 L (pt y h U) := by funext U; simp [ρ]
  have e1 : (fun U => ρ (((y, h), U), h ^ 2)) = fun U => rh L h (pt y h U) := rfl
  rw [e0, e1] at k
  have h4 : |h ^ 2| ^ 2 = h ^ 4 := by rw [sq_abs]; ring
  rw [h4] at k
  refine le_trans (le_of_eq ?_) k
  congr 1; norm_num [Nat.factorial]; ring

/-- `½ Δ_S`-type coefficient: `(1/12) (D uᵀHu - tr H) + (c/6) (D (u·s)² - |s|²)`. -/
noncomputable def dPh (L : E → ℝ) (x u : E) : ℝ :=
  1 / 12 * ((nn + 1) * hu L x u - th L x) + nn⁻¹ / 6 * ((nn + 1) * ⟪scr L x, u⟫ ^ 2 - ‖scr L x‖ ^ 2)

/-- The bilinear form of `Ph` on unit vectors. -/
noncomputable def bP (L : E → ℝ) (y : E) : E →L[ℝ] E →L[ℝ] ℝ := (-(1 / 24) : ℝ) • bH L y + (-(nn⁻¹ / 12) : ℝ) • bS L y

omit [MeasurableSpace E] [BorelSpace E] in
theorem bP_apply (y a b : E) : bP L y a b =
    -(1 / 24) * ⟪Hess L y a, b⟫ - nn⁻¹ / 12 * (⟪scr L y, a⟫ * ⟪scr L y, b⟫) := by
  change -(1 / 24) * bH L y a b + -(nn⁻¹ / 12) * bS L y a b = _
  rw [bS_apply, bH_apply]; ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem bP_norm {y : E} {S B : ℝ} (h1 : ‖scr L y‖ ≤ S) (h2 : ‖Hess L y‖ ≤ B) : ‖bP L y‖ ≤ B + S * S := by
  have S0 := (norm_nonneg _).trans h1
  have B0 := (norm_nonneg _).trans h2
  have cN : (0 : ℝ) ≤ nn⁻¹ := by positivity
  have cN1 : nn⁻¹ ≤ 1 := Nat.cast_inv_le_one _
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun a b => ?_
  have k1 : |⟪scr L y, a⟫| ≤ S * ‖a‖ := (abs_real_inner_le_norm _ _).trans (by gcongr)
  have k2 : |⟪scr L y, b⟫| ≤ S * ‖b‖ := (abs_real_inner_le_norm _ _).trans (by gcongr)
  have k3 : |⟪Hess L y a, b⟫| ≤ B * ‖a‖ * ‖b‖ :=
    (abs_real_inner_le_norm _ _).trans (by gcongr; exact ContinuousLinearMap.le_of_opNorm_le _ h2 a)
  rw [bP_apply, Real.norm_eq_abs]
  calc _ ≤ 1 / 24 * |⟪Hess L y a, b⟫| + nn⁻¹ / 12 * (|⟪scr L y, a⟫| * |⟪scr L y, b⟫|) := by
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_mul ⟪scr L y, a⟫, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 24),
          abs_of_nonneg (by positivity : 0 ≤ nn⁻¹ / 12)]
    _ ≤ 1 * (B * ‖a‖ * ‖b‖) + 1 / 1 * ((S * ‖a‖) * (S * ‖b‖)) := by gcongr <;> norm_num
    _ = _ := by ring

/-- The bound shared by `noise_Ph` and `noise_en`. -/
theorem bound3 {x₀ x₁ x₂ a b t h w A B C₀ C₁ C₂ : ℝ} (hA : |a| ≤ A) (hB : |b| ≤ B) (w0 : 0 ≤ w) (t0 : 0 ≤ t)
    (h0 : 0 ≤ h) (c0 : 0 ≤ C₀) (c1 : 0 ≤ C₁) (c2 : 0 ≤ C₂) (k0 : |x₀| ≤ C₀ * t ^ 2 * h) (k1 : |x₁| ≤ C₁ * t ^ 2 * (w + t))
    (k2 : |x₂| ≤ C₂ * t ^ 2 * (w + t)) : |x₀ + (a * x₁ + b * x₂)| ≤ (C₀ + A * C₁ + B * C₂) * t ^ 2 * (h + w + t) := by
  have A0 := (abs_nonneg _).trans hA
  have B0 := (abs_nonneg _).trans hB
  have r1 : h ≤ h + w + t := by linarith
  have r2 : w + t ≤ h + w + t := by linarith
  calc _ ≤ |x₀| + (|a| * |x₁| + |b| * |x₂|) := by
        rw [← abs_mul, ← abs_mul]; exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ C₀ * t ^ 2 * (h + w + t) + (A * (C₁ * t ^ 2 * (h + w + t)) + B * (C₂ * t ^ 2 * (h + w + t))) := by
        gcongr
        · exact k0.trans (by gcongr)
        · exact k1.trans (by gcongr)
        · exact k2.trans (by gcongr)
    _ = _ := by ring

variable [Nontrivial E]

/-- The noise part of a constant is of third order. -/
theorem nz_const (R T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (u : Dir E) (W : E) (t : ℝ), ‖W‖ ≤ R → 0 ≤ t → t ≤ T →
    |nz t W u (fun _ => 1)| ≤ C * t ^ 2 * (‖W‖ + t) := by
  obtain ⟨C, C0, hC⟩ := nz_one (E := E) R T
  refine ⟨C * (|R| + |T|) + nn ^ 2, by positivity, fun u W t hW t0 tT => ?_⟩
  have k := hC u W t hW (by rwa [abs_of_nonneg t0])
  rw [abs_of_nonneg t0] at k
  have r0 : 0 ≤ ‖W‖ + t := by positivity
  have r1 : ‖W‖ + t ≤ |R| + |T| := add_le_add (hW.trans (le_abs_self R)) (tT.trans (le_abs_self T))
  have i : |⟪(u : E), W⟫| ≤ ‖W‖ + t := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_dir, one_mul]; linarith
  have k2 : |t ^ 2 * (nn ^ 2 / 3 * ⟪(u : E), W⟫)| ≤ nn ^ 2 * t ^ 2 * (‖W‖ + t) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 2), abs_of_nonneg (by positivity : 0 ≤ nn ^ 2 / 3)]
    calc _ ≤ t ^ 2 * (nn ^ 2 / 1 * (‖W‖ + t)) := by gcongr; norm_num
      _ = _ := by ring
  have e : nz t W u (fun _ => 1) = (nz t W u (fun _ => 1) - t ^ 2 * (nn ^ 2 / 3 * ⟪(u : E), W⟫)) +
      t ^ 2 * (nn ^ 2 / 3 * ⟪(u : E), W⟫) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add k k2).trans ?_)
  calc _ = C * t ^ 2 * (‖W‖ + t) * (‖W‖ + t) + nn ^ 2 * t ^ 2 * (‖W‖ + t) := by ring
    _ ≤ C * t ^ 2 * (‖W‖ + t) * (|R| + |T|) + nn ^ 2 * t ^ 2 * (‖W‖ + t) := by gcongr
    _ = _ := by ring

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem cont_bP (y : E) : Continuous fun U : E => bP L y U U := by
  simp only [bP_apply]
  fun_prop

omit [Nontrivial E] in
/-- The noise part of `Ph ρ₀` without drift. -/
theorem Ph_zero (t : ℝ) (W y : E) (u : Dir E) : nz t W u (fun U => Ph L (pt y 0 U) * r0 L (pt y 0 U)) =
    exp (-L y) * nz t W u (fun U => bP L y U U) + exp (-L y) * (nn⁻¹ / 12 * ‖scr L y‖ ^ 2) * nz t W u (fun _ => 1) := by
  have c1 : Continuous fun U : E => exp (-L y) * bP L y U U := (cont_bP y).const_mul _
  have c2 : Continuous fun _ : E => exp (-L y) * (nn⁻¹ / 12 * ‖scr L y‖ ^ 2) * (1 : ℝ) := continuous_const
  rw [← nz_smul, ← nz_smul, ← nz_add t W u c1 c2]
  refine nz_congr _ _ _ fun v => ?_
  have : pt y 0 (v : E) = (y, (v : E)) := by simp [pt]
  rw [this, Ph_dir, r0, bP_apply, hu]
  ring

/-- The noise part of the quadratic form. -/
theorem bP_mean (hL : ContDiff ℝ 2 L) (S B R T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (y : E) (u : Dir E) (W : E) (t : ℝ),
    ‖scr L y‖ ≤ S → ‖Hess L y‖ ≤ B → ‖W‖ ≤ R → 0 ≤ t → t ≤ T →
      |nz t W u (fun U => bP L y U U) - 1 / 2 * t ^ 2 * dPh L y u| ≤ C * t ^ 2 * (‖W‖ + t) := by
  obtain ⟨C₁, C10, h1⟩ := mean_G (E := E) (B + S * S) R T
  refine ⟨C₁, C10, fun y u W t hS hB hW t0 tT => ?_⟩
  have k1 := h1 (bP L y) u W t (fun a b => by
    rw [bP_apply, bP_apply, hess_symm hL y a b]; ring) (bP_norm hS hB) hW t0 tT
  have i4 : tr (bP L y) = -(1 / 24) * th L y + -(nn⁻¹ / 12) * ‖scr L y‖ ^ 2 := by rw [bP, tr_lin, tr_bS, tr_bH]
  have i5 : 1 / 2 * (t ^ 2 * (2 * tr (bP L y) - 2 * (nn + 1) * bP L y u u)) = 1 / 2 * t ^ 2 * dPh L y u := by
    rw [i4, bP_apply, dPh, hu]; ring
  rw [i5, pow_one] at k1
  exact k1

omit [Nontrivial E] in
/-- The drift before the kick changes the noise part of `Ph ρ₀` by `O(t² h)`. -/
theorem Ph_family (hL : ContDiff ℝ 6 L) (RS R T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (y : E) (h : ℝ) (u : Dir E) (W : E) (t : ℝ),
    ‖y‖ ≤ RS → 0 ≤ h → h ≤ 1 → ‖W‖ ≤ R → 0 ≤ t → t ≤ T →
      |nz t W u (fun U => Ph L (pt y h U) * r0 L (pt y h U)) - nz t W u (fun U => Ph L (pt y 0 U) * r0 L (pt y 0 U))| ≤
        C * t ^ 2 * h := by
  let ρ : (E × E) × ℝ → ℝ := fun q => Ph L (pt q.1.1 q.2 q.1.2) * r0 L (pt q.1.1 q.2 q.1.2)
  have cp : ContDiff ℝ 3 fun q : (E × E) × ℝ => pt q.1.1 q.2 q.1.2 := cd_pt contDiff_fst.fst contDiff_snd contDiff_fst.snd
  have cr : ContDiff ℝ 3 (r0 L) := ((hL.of_le (by norm_num)).comp contDiff_fst).neg.exp
  have cP : ContDiff ℝ 3 (Ph L) := cd_Ph (k := 3) (hL.of_le (by norm_num))
  have cρ : ContDiff ℝ (2 + 1 : ℕ) ρ := (cP.comp cp).mul (cr.comp cp)
  obtain ⟨C₀, C00, h0⟩ := nz_taylor 1 cρ RS R T 1
  refine ⟨C₀, C00, fun y h u W t hy hh0 hh1 hW t0 tT => ?_⟩
  have k0 := h0 y hy u W t h hW t0 tT (by rwa [abs_of_nonneg hh0])
  rw [Finset.sum_range_one, pow_zero, Function.iterate_zero, abs_of_nonneg hh0, pow_one] at k0
  simpa only [id_eq, Nat.factorial, Nat.cast_one, div_one, one_mul] using k0

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem bdd_Hess (hL : ContDiff ℝ 2 L) (R : ℝ) : ∃ B, 0 ≤ B ∧ ∀ y : E, ‖y‖ ≤ R → ‖Hess L y‖ ≤ B := by
  have c : Continuous (Hess L) := (cd_Hess (k := 0) (by exact_mod_cast hL)).continuous
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn c.continuousOn
  exact ⟨|B|, abs_nonneg B, fun y hy => (hB y (by simpa using hy)).trans (le_abs_self B)⟩

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem bdd_exp (hL : Continuous L) (R : ℝ) : ∃ P, 0 ≤ P ∧ ∀ y : E, ‖y‖ ≤ R → |exp (-L y)| ≤ P := by
  have c : Continuous fun y => exp (-L y) := by fun_prop
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn c.continuousOn
  exact ⟨|B|, abs_nonneg B, fun y hy => (hB y (by simpa using hy)).trans (le_abs_self B)⟩

theorem noise_Ph (hL : ContDiff ℝ 6 L) (RS R T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (y : E) (h : ℝ) (u : Dir E) (W : E) (t : ℝ),
    ‖y‖ ≤ RS → 0 ≤ h → h ≤ 1 → ‖W‖ ≤ R → 0 ≤ t → t ≤ T →
      |nz t W u (fun U => Ph L (pt y h U) * r0 L (pt y h U)) - 1 / 2 * t ^ 2 * (exp (-L y) * dPh L y u)| ≤
        C * t ^ 2 * (h + ‖W‖ + t) := by
  have L5 : ContDiff ℝ 5 L := hL.of_le (by norm_num)
  have L2 : ContDiff ℝ 2 L := hL.of_le (by norm_num)
  obtain ⟨S, S0, hS⟩ := bdd_field (cd_scr L5).continuous RS
  obtain ⟨B, B0, hB⟩ := bdd_Hess L2 RS
  obtain ⟨P, P0, hP⟩ := bdd_exp hL.continuous RS
  obtain ⟨C₀, C00, h0⟩ := Ph_family hL RS R T
  obtain ⟨C₁, C10, h1⟩ := bP_mean L2 S B R T
  obtain ⟨C₂, C20, h2⟩ := nz_const (E := E) R T
  have cN : (0 : ℝ) ≤ nn⁻¹ := by positivity
  have cN1 : nn⁻¹ ≤ 1 := Nat.cast_inv_le_one _
  refine ⟨C₀ + P * C₁ + P * S ^ 2 * C₂, by positivity, fun y h u W t hy hh0 hh1 hW t0 tT => ?_⟩
  have eP := hP y hy
  have sS := hS y hy
  have k0 := h0 y h u W t hy hh0 hh1 hW t0 tT
  have k1 := h1 y u W t sS (hB y hy) hW t0 tT
  have k2 := h2 u W t hW t0 tT
  rw [Ph_zero] at k0
  have b2 : |exp (-L y) * (nn⁻¹ / 12 * ‖scr L y‖ ^ 2)| ≤ P * S ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ nn⁻¹ / 12 * ‖scr L y‖ ^ 2)]
    calc _ ≤ P * (1 / 1 * S ^ 2) := by gcongr; norm_num
      _ = _ := by ring
  have key := bound3 eP b2 (norm_nonneg W) t0 hh0 C00 C10 C20 k0 k1 k2
  refine le_trans (le_of_eq ?_) key
  congr 1
  ring

omit [Nontrivial E] in
/-- The drift before the kick changes the noise part of `ρ_h (L - m)` by `O(t² h)`. -/
theorem en_family (hL : ContDiff ℝ 6 L) (m RS R T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (y : E) (h : ℝ) (u : Dir E) (W : E) (t : ℝ),
    ‖y‖ ≤ RS → 0 ≤ h → h ≤ 1 → ‖W‖ ≤ R → 0 ≤ t → t ≤ T →
      |nz t W u (fun U => rh L h (pt y h U) * (L (pt y h U).1 - m)) -
        nz t W u (fun U => rh L 0 (pt y 0 U) * (L (pt y 0 U).1 - m))| ≤ C * t ^ 2 * h := by
  let ρ : (E × E) × ℝ → ℝ := fun q => rh L q.2 (pt q.1.1 q.2 q.1.2) * (L (pt q.1.1 q.2 q.1.2).1 - m)
  have cp : ContDiff ℝ 3 fun q : (E × E) × ℝ => pt q.1.1 q.2 q.1.2 := cd_pt contDiff_fst.fst contDiff_snd contDiff_fst.snd
  have cr : ContDiff ℝ 3 (r0 L) := ((hL.of_le (by norm_num)).comp contDiff_fst).neg.exp
  have cP : ContDiff ℝ 3 (Ph L) := cd_Ph (k := 3) (hL.of_le (by norm_num))
  have cL : ContDiff ℝ 3 fun p : E × E => L p.1 - m := ((hL.of_le (by norm_num)).comp contDiff_fst).sub contDiff_const
  have cρ : ContDiff ℝ (2 + 1 : ℕ) ρ :=
    ((cr.comp cp).mul (((contDiff_snd.pow 2).mul (cP.comp cp)).neg.exp)).mul (cL.comp cp)
  obtain ⟨C₀, C00, h0⟩ := nz_taylor 1 cρ RS R T 1
  refine ⟨C₀, C00, fun y h u W t hy hh0 hh1 hW t0 tT => ?_⟩
  have k0 := h0 y hy u W t h hW t0 tT (by rwa [abs_of_nonneg hh0])
  rw [Finset.sum_range_one, pow_zero, Function.iterate_zero, abs_of_nonneg hh0, pow_one] at k0
  simpa only [id_eq, Nat.factorial, Nat.cast_one, div_one, one_mul] using k0

omit [Nontrivial E] in
theorem en_zero (m t : ℝ) (W y : E) (u : Dir E) : nz t W u (fun U => rh L 0 (pt y 0 U) * (L (pt y 0 U).1 - m)) =
    exp (-L y) * (L y - m) * nz t W u (fun _ => 1) := by
  rw [← nz_smul]
  refine nz_congr _ _ _ fun v => ?_
  simp [rh, pt]

/-- The noise part of `ρ_h (L - m)`. -/
theorem noise_en (hL : ContDiff ℝ 6 L) (m RS R T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (y : E) (h : ℝ) (u : Dir E) (W : E) (t : ℝ),
    ‖y‖ ≤ RS → 0 ≤ h → h ≤ 1 → ‖W‖ ≤ R → 0 ≤ t → t ≤ T →
      |nz t W u (fun U => rh L h (pt y h U) * (L (pt y h U).1 - m))| ≤ C * t ^ 2 * (h + ‖W‖ + t) := by
  have c : Continuous fun y => exp (-L y) * (L y - m) := by have := hL.continuous; fun_prop
  obtain ⟨P, hP⟩ := (isCompact_closedBall (0 : E) RS).exists_bound_of_continuousOn c.continuousOn
  obtain ⟨C₀, C00, h0⟩ := en_family hL m RS R T
  obtain ⟨C₂, C20, h2⟩ := nz_const (E := E) R T
  refine ⟨C₀ + |P| * C₂ + 0 * C₂, by positivity, fun y h u W t hy hh0 hh1 hW t0 tT => ?_⟩
  have k0 := h0 y h u W t hy hh0 hh1 hW t0 tT
  have k2 := h2 u W t hW t0 tT
  rw [en_zero] at k0
  have b1 : |exp (-L y) * (L y - m)| ≤ |P| := (hP y (by simpa using hy)).trans (le_abs_self P)
  have b2 : |(0 : ℝ)| ≤ 0 := by simp
  have key := bound3 b1 b2 (norm_nonneg W) t0 hh0 C00 C20 C20 k0 k2 k2
  refine le_trans (le_of_eq ?_) key
  congr 1
  ring

end RTS.AvgShadowNoise
