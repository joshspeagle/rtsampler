import RTS.Bias.AveragedStep.ShadowNoiseTerm

/-!
# One averaged DKD step on the tempered modified density (paper: `lem:onestep-noise`, `thm:onestep`)

`rh L h = e^{-L - h² Ph}` is the modified density of the clean DKD step, and
`rhoEta L m η h = rh L h · (1 + η (L - m))` with `η = c σ² h² / 12`.

* `noise_rh`, `noise_rhL`: the noise parts of `rh L h` and of `rh L h · (L - m)`.
* `clean_rem`: the relative remainder `rC` of the clean step on `rh L h` is `O(h⁵)`.
* `onestep`: the averaged step maps `rhoEta` to `rhoEta (1 + rC + σ² h⁴ e₄ + σ² r₁)` with `r₁ = O(h⁵)`.
* `e4_mean`, `e4_zero_iff`: `e₄` has mean zero over the velocity, and it vanishes identically exactly for isotropic Gaussians.
-/

open Real MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgOneStep

open Sampler AvgKick AvgTaylor AvgExpand AvgKickMean AvgNoise AvgStep AvgWord AvgSource AvgTemper AvgFourth
open AvgG4 AvgFlow AvgShadowNoise ShadowThm FlowSteps FlowMap ShadowDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L : E → ℝ}

local notation "nn" => (cod E : ℝ)

/-- `½ (uᵀHu - c |P_u s|²)`: the second-order coefficient of the energy along the backward flow. -/
noncomputable def qf (L : E → ℝ) (x u : E) : ℝ := 1 / 2 * (hu L x u - nn⁻¹ * (‖scr L x‖ ^ 2 - ⟪scr L x, u⟫ ^ 2))

/-- `e₄ = c²/12 (D uᵀHu - tr H)`. -/
noncomputable def e4 (L : E → ℝ) (x u : E) : ℝ := nn⁻¹ ^ 2 / 12 * ((Module.finrank ℝ E : ℝ) * hu L x u - th L x)

theorem e4_alg {n : ℝ} (hn : n ≠ 0) (σ h p β S H T : ℝ) :
    n⁻¹ * σ ^ 2 * h ^ 2 / 12 * (p * (-(h * β) + h ^ 2 * (n⁻¹ * β ^ 2 + (n - 2) / (2 * n ^ 2) * (S - β ^ 2) +
      (2 * n + 3) / (2 * n) * H - 3 / (2 * n) * T))) -
      h ^ 2 * (1 / 2 * (h * n⁻¹ * σ) ^ 2 * (p * (1 / 12 * ((n + 1) * H - T) + n⁻¹ / 6 * ((n + 1) * β ^ 2 - S)))) =
    n⁻¹ * σ ^ 2 * h ^ 2 / 12 * (p * (-(h * β + h ^ 2 * (1 / 2 * (H - n⁻¹ * (S - β ^ 2)))))) +
      σ ^ 2 * h ^ 4 * (n⁻¹ ^ 2 / 12 * ((n + 1) * H - T) * p) := by
  field_simp
  ring

/-- The bounds of `noise_rh`. -/
theorem noise_bound {N₁ N₀ Nφ M Gy Gx h σ t w S Sg C₁ C₂ C₃ C₄ : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (s0 : 0 ≤ σ) (s1 : σ ≤ Sg)
    (t0 : 0 ≤ t) (th : t ≤ h * σ) (w0 : 0 ≤ w) (S0 : 0 ≤ S) (hw : w ≤ S * h) (c1 : 0 ≤ C₁) (c2 : 0 ≤ C₂) (c3 : 0 ≤ C₃)
    (c4 : 0 ≤ C₄) (a1 : |N₁ - N₀ + h ^ 2 * Nφ| ≤ C₁ * t ^ 2 * h ^ 4) (a2 : |N₀ - M| ≤ C₂ * σ ^ 2 * h ^ 5)
    (a3 : |Nφ - 1 / 2 * t ^ 2 * Gy| ≤ C₃ * t ^ 2 * (h + w + t)) (a4 : |Gy - Gx| ≤ C₄ * h) :
    |N₁ - (M - h ^ 2 * (1 / 2 * t ^ 2 * Gx))| ≤ (C₁ + C₂ + C₃ * (1 + S + Sg) + C₄) * (σ ^ 2 * h ^ 5) := by
  have Sg0 : 0 ≤ Sg := s0.trans s1
  have t2 : t ^ 2 ≤ h ^ 2 * σ ^ 2 := by
    calc t ^ 2 ≤ (h * σ) ^ 2 := by gcongr
      _ = _ := by ring
  have tS : t ≤ h * Sg := th.trans (by gcongr)
  have p65 : h ^ 6 ≤ h ^ 5 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  have b1 : |N₁ - N₀ + h ^ 2 * Nφ| ≤ C₁ * (σ ^ 2 * h ^ 5) := by
    calc _ ≤ C₁ * (h ^ 2 * σ ^ 2) * h ^ 4 := a1.trans (by gcongr)
      _ = C₁ * (σ ^ 2 * h ^ 6) := by ring
      _ ≤ _ := by gcongr
  have b3 : |h ^ 2 * (Nφ - 1 / 2 * t ^ 2 * Gy)| ≤ C₃ * (1 + S + Sg) * (σ ^ 2 * h ^ 5) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ h ^ 2 * (C₃ * (h ^ 2 * σ ^ 2) * (h + S * h + h * Sg)) := by gcongr; exact a3.trans (by gcongr)
      _ = _ := by ring
  have b4 : |h ^ 2 * (1 / 2 * t ^ 2) * (Gy - Gx)| ≤ C₄ * (σ ^ 2 * h ^ 5) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h ^ 2 * (1 / 2 * t ^ 2))]
    calc _ ≤ h ^ 2 * (1 * (h ^ 2 * σ ^ 2)) * (C₄ * h) := by gcongr; norm_num
      _ = _ := by ring
  have e : N₁ - (M - h ^ 2 * (1 / 2 * t ^ 2 * Gx)) = (N₁ - N₀ + h ^ 2 * Nφ) + (N₀ - M) +
      (-(h ^ 2 * (Nφ - 1 / 2 * t ^ 2 * Gy)) + -(h ^ 2 * (1 / 2 * t ^ 2) * (Gy - Gx))) := by ring
  rw [← abs_neg] at b3 b4
  rw [e]
  calc _ ≤ C₁ * (σ ^ 2 * h ^ 5) + C₂ * σ ^ 2 * h ^ 5 + (C₃ * (1 + S + Sg) * (σ ^ 2 * h ^ 5) + C₄ * (σ ^ 2 * h ^ 5)) :=
        (abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add b1 a2)) ((abs_add_le _ _).trans (add_le_add b3 b4)))
    _ = _ := by ring

theorem cd_dPh (hL : ContDiff ℝ 5 L) : ContDiff ℝ 1 fun p : E × E => exp (-L p.1) * dPh L p.1 p.2 := by
  have L3 : ContDiff ℝ (1 + 2 : ℕ) L := hL.of_le (by norm_num)
  have c1 : ContDiff ℝ 1 fun p : E × E => hu L p.1 p.2 := cd_hu (k := 1) L3
  have c2 : ContDiff ℝ 1 fun p : E × E => th L p.1 := (cd_th (k := 1) L3).comp contDiff_fst
  have c3 : ContDiff ℝ 1 fun p : E × E => scr L p.1 := ((cd_scr hL).of_le (by norm_num)).comp contDiff_fst
  have c4 : ContDiff ℝ 1 fun p : E × E => L p.1 := (hL.of_le (by norm_num)).comp contDiff_fst
  have c5 : ContDiff ℝ 1 fun p : E × E => ⟪scr L p.1, p.2⟫ := c3.inner ℝ contDiff_snd
  exact c4.neg.exp.mul ((contDiff_const.mul ((contDiff_const.mul c1).sub c2)).add
    (contDiff_const.mul ((contDiff_const.mul (c5.pow 2)).sub (c3.norm_sq ℝ))))

variable [MeasurableSpace E] [BorelSpace E]

/-- Bounds for the kick arguments of one step. -/
theorem args {s : E → E} {S R Sg : ℝ} (hS : ∀ y, ‖y‖ ≤ R + 1 → ‖s y‖ ≤ S) (S0 : 0 ≤ S) {z : Phase E} {h σ : ℝ} (hz : ‖z.1‖ ≤ R)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (s0 : 0 ≤ σ) (s1 : σ ≤ Sg) :
    ‖z.1 - (h / 2) • (z.2 : E)‖ ≤ R + 1 ∧ ‖-(h * nn⁻¹) • s (z.1 - (h / 2) • (z.2 : E))‖ ≤ S * h ∧
      0 ≤ h * nn⁻¹ * σ ∧ h * nn⁻¹ * σ ≤ h * σ ∧ h * nn⁻¹ * σ ≤ Sg := by
  have cN : (0 : ℝ) ≤ nn⁻¹ := by positivity
  have cN1 : nn⁻¹ ≤ 1 := Nat.cast_inv_le_one _
  have hy : ‖z.1 - (h / 2) • (z.2 : E)‖ ≤ R + 1 := by
    refine (norm_sub_le _ _).trans (add_le_add hz ?_)
    rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
  have t1 : h * nn⁻¹ * σ ≤ h * σ := by
    calc _ ≤ h * 1 * σ := by gcongr
      _ = _ := by ring
  refine ⟨hy, ?_, by positivity, t1, t1.trans ?_⟩
  · rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ h * 1 * S := by gcongr; exact hS _ hy
      _ = _ := by ring
  · calc h * σ ≤ 1 * Sg := by gcongr
      _ = _ := one_mul _

/-- **`lem:onestep-noise`, first part.** The noise part of the averaged step on the modified density `ρ_h` is
`-η π (h u·s + h² q) + σ² h⁴ e₄ π + O(σ² h⁵)` with `η = c σ² h² / 12`. -/
theorem noise_rh (hL : ContDiff ℝ 6 L) (hD : 2 ≤ Module.finrank ℝ E) {R : ℝ} (R0 : 0 ≤ R) {Sg : ℝ} (S0 : 0 ≤ Sg) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h σ : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ σ → σ ≤ Sg →
      |dens nn⁻¹ σ (scr L) (dkd h) (fun z => rh L h (emb z)) z - dens nn⁻¹ 0 (scr L) (dkd h) (fun z => rh L h (emb z)) z -
        (nn⁻¹ * σ ^ 2 * h ^ 2 / 12 * (exp (-L z.1) * (-(h * ⟪scr L z.1, (z.2 : E)⟫ + h ^ 2 * qf L z.1 z.2))) +
          σ ^ 2 * h ^ 4 * (e4 L z.1 z.2 * exp (-L z.1)))| ≤ C * (σ ^ 2 * h ^ 5) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have L5 : ContDiff ℝ 5 L := hL.of_le (by norm_num)
  obtain ⟨S, S00, hS⟩ := bdd_field (cd_scr L5).continuous (R + 1)
  obtain ⟨C₁, C10, h1⟩ := noise_mod hL (R + 1) S Sg
  obtain ⟨C₂, C20, h2⟩ := noise_second L5 hD R0 S0
  obtain ⟨C₃, C30, h3⟩ := noise_Ph hL (R + 1) S Sg
  have cm : ContDiff ℝ 1 fun q : (E × E) × ℝ => q.1.1 - (q.2 / 2) • q.1.2 := by exact_mod_cast cd_mid (E := E) (k := 1)
  obtain ⟨C₄, C40, h4⟩ := tay1 ((cd_dPh L5).comp (cm.prodMk contDiff_fst.snd)) (max R 1)
  refine ⟨C₁ + C₂ + C₃ * (1 + S + Sg) + C₄, by positivity, fun z h σ hz h0 hh s0 s1 => ?_⟩
  obtain ⟨hy, hw, t0, t1, tS⟩ := args (s := scr L) (z := z) hS S00 hz h0 hh s0 s1
  have a1 := h1 _ h z.2 _ _ hy (by rwa [abs_of_nonneg h0]) (hw.trans (mul_le_of_le_one_right S00 hh)) t0 tS
  have a2 := h2 z h σ hz h0 hh s0 s1
  have a3 := h3 _ h z.2 _ _ hy h0 hh (hw.trans (mul_le_of_le_one_right S00 hh)) t0 tS
  have a4 := h4 (z.1, (z.2 : E)) h (by rw [Prod.norm_def, norm_dir]; exact max_le_max hz le_rfl) (by rwa [abs_of_nonneg h0])
  have n1 : dens nn⁻¹ σ (scr L) (dkd h) (fun z => rh L h (emb z)) z - dens nn⁻¹ 0 (scr L) (dkd h) (fun z => rh L h (emb z)) z =
      nz (h * nn⁻¹ * σ) (-(h * nn⁻¹) • scr L (z.1 - (h / 2) • (z.2 : E))) z.2
        fun U => rh L h (pt (z.1 - (h / 2) • (z.2 : E)) h U) := dens_noise nn⁻¹ σ h (scr L) (rh L h) z
  have n0 : dens nn⁻¹ σ (scr L) (dkd h) (rho0 L) z - dens nn⁻¹ 0 (scr L) (dkd h) (rho0 L) z =
      nz (h * nn⁻¹ * σ) (-(h * nn⁻¹) • scr L (z.1 - (h / 2) • (z.2 : E))) z.2
        fun U => r0 L (pt (z.1 - (h / 2) • (z.2 : E)) h U) := dens_noise nn⁻¹ σ h (scr L) (r0 L) z
  rw [n0] at a2
  rw [n1]
  simp only [Function.comp_apply, zero_div, zero_smul, sub_zero, abs_of_nonneg h0] at a4
  have key := noise_bound h0 hh s0 s1 t0 t1 (norm_nonneg _) S00 hw C10 C20 C30 C40 a1 a2 a3 a4
  have alg := e4_alg (cod_ne hD) σ h (exp (-L z.1)) ⟪scr L z.1, (z.2 : E)⟫ (‖scr L z.1‖ ^ 2) (hu L z.1 z.2) (th L z.1)
  rw [Xc, dPh, alg] at key
  rw [qf, e4, dim_eq]
  exact key

/-- **`lem:onestep-noise`, second part.** The noise part on `ρ_h (L - m)` is `O(σ² h³)`. -/
theorem noise_rhL (hL : ContDiff ℝ 6 L) (hD : 2 ≤ Module.finrank ℝ E) (m R : ℝ) {Sg : ℝ} (S0 : 0 ≤ Sg) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h σ : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ σ → σ ≤ Sg →
      |dens nn⁻¹ σ (scr L) (dkd h) (fun z => rh L h (emb z) * (L z.1 - m)) z -
        dens nn⁻¹ 0 (scr L) (dkd h) (fun z => rh L h (emb z) * (L z.1 - m)) z| ≤ C * σ ^ 2 * h ^ 3 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have L5 : ContDiff ℝ 5 L := hL.of_le (by norm_num)
  obtain ⟨S, S00, hS⟩ := bdd_field (cd_scr L5).continuous (R + 1)
  obtain ⟨C, C0, hC⟩ := noise_en hL m (R + 1) S Sg
  refine ⟨C * (1 + S + Sg), by positivity, fun z h σ hz h0 hh s0 s1 => ?_⟩
  obtain ⟨hy, hw, t0, t1, tS⟩ := args (s := scr L) (z := z) hS S00 hz h0 hh s0 s1
  have a := hC _ h z.2 _ _ hy h0 hh (hw.trans (mul_le_of_le_one_right S00 hh)) t0 tS
  have n1 : dens nn⁻¹ σ (scr L) (dkd h) (fun z => rh L h (emb z) * (L z.1 - m)) z -
      dens nn⁻¹ 0 (scr L) (dkd h) (fun z => rh L h (emb z) * (L z.1 - m)) z =
      nz (h * nn⁻¹ * σ) (-(h * nn⁻¹) • scr L (z.1 - (h / 2) • (z.2 : E))) z.2
        fun U => rh L h (pt (z.1 - (h / 2) • (z.2 : E)) h U) * (L (pt (z.1 - (h / 2) • (z.2 : E)) h U).1 - m) :=
    dens_noise nn⁻¹ σ h (scr L) (fun p => rh L h p * (L p.1 - m)) z
  rw [n1]
  refine a.trans ?_
  have t3 : h * nn⁻¹ * σ ≤ h * Sg := t1.trans (by gcongr)
  generalize h * nn⁻¹ * σ = t at t0 t1 t3 ⊢
  have t2 : t ^ 2 ≤ h ^ 2 * σ ^ 2 := by
    calc _ ≤ (h * σ) ^ 2 := by gcongr
      _ = _ := by ring
  calc _ ≤ C * (h ^ 2 * σ ^ 2) * (h + S * h + h * Sg) := by gcongr
    _ = _ := by ring

/-! ### The clean step -/

/-- The clean density is the value at the start point times the Jacobian. -/
theorem dens_clean (c h : ℝ) (s : E → E) (F : Phase E → ℝ) (z : Phase E) :
    dens c 0 s (dkd h) F z = F (back c s h z) * jac (-(h * c) • s (z.1 - (h / 2) • (z.2 : E))) z.2 := by
  rw [dens_dkd, mkD]
  simp [back]

omit [MeasurableSpace E] [BorelSpace E] in
theorem st_back (c h : ℝ) (s : E → E) (z : Phase E) : st (fun x => c • s x) (DKD h) (back c s h z) = z := by
  obtain ⟨x, u⟩ := z
  set y := x - (h / 2) • (u : E) with hy
  set W := -(h * c) • s y with hW
  have e1 : y - (h / 2) • (KK W u : E) + (h / 2) • (KK W u : E) = y := by abel
  have e2 : h • c • s y = -W := by rw [hW]; module
  have e : back c s h (x, u) = (y - (h / 2) • (KK W u : E), KK W u) := rfl
  rw [e]
  simp only [st, DKD, List.map, run, act, e1, e2, KK_neg_cancel]
  rw [hy]; simp

omit [MeasurableSpace E] [BorelSpace E] in
theorem jac_back (c h : ℝ) (s : E → E) (z : Phase E) : ShadowMain.jac (fun x => c • s x) (DKD h) (back c s h z) =
    (jac (-(h * c) • s (z.1 - (h / 2) • (z.2 : E))) z.2)⁻¹ := by
  obtain ⟨x, u⟩ := z
  set y := x - (h / 2) • (u : E) with hy
  set W := -(h * c) • s y with hW
  have e1 : y - (h / 2) • (KK W u : E) + (h / 2) • (KK W u : E) = y := by abel
  have e2 : h • c • s y = -W := by rw [hW]; module
  have e : back c s h (x, u) = (y - (h / 2) • (KK W u : E), KK W u) := rfl
  rw [e, ShadowMain.jac, jac, ← exp_neg]
  simp only [lt, DKD, List.map, tot, lz, act, e1, e2, ZK_neg_cancel, Real.log_inv]
  congr 1; ring

theorem abs_exp_sub (x : ℝ) : |exp x - 1| ≤ |x| * exp |x| := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 := Real.add_one_le_exp x
  have h3 : 1 ≤ exp |x| := Real.one_le_exp (abs_nonneg x)
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
    have : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos x]
  · rw [abs_of_nonpos h, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr h))]
    rw [abs_of_nonpos h] at h3
    nlinarith

/-- The relative remainder of the clean step on the modified density. -/
noncomputable def rC (L : E → ℝ) (h : ℝ) (z : Phase E) : ℝ :=
  dens nn⁻¹ 0 (scr L) (dkd h) (fun z => rh L h (emb z)) z / rh L h (emb z) - 1

omit [MeasurableSpace E] [BorelSpace E] in
theorem rh_pos (h : ℝ) (p : E × E) : 0 < rh L h p := mul_pos (exp_pos _) (exp_pos _)

/-- The clean relative remainder is `O(h⁵)`, from `thm:shadow`. -/
theorem clean_rem (hL : ContDiff ℝ 6 L) (hD : 2 ≤ Module.finrank ℝ E) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → |rC L h z| ≤ C * h ^ 5 := by
  obtain ⟨C, C0, hC⟩ := shadow_DKD hL hD (U := (Metric.closedBall (0 : E) (R + 1)) ×ˢ (univ : Set (Dir E)))
    ((isCompact_closedBall _ _).prod isCompact_univ)
  refine ⟨C * exp C, by positivity, fun z h hz h0 h1 => ?_⟩
  set w := back nn⁻¹ (scr L) h z with hw
  have mem : w ∈ (Metric.closedBall (0 : E) (R + 1)) ×ˢ (univ : Set (Dir E)) := by
    refine ⟨?_, mem_univ _⟩
    have h2 : ∀ v : Dir E, ‖(h / 2) • (v : E)‖ ≤ 1 / 2 := fun v => by
      rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
    rw [mem_closedBall_zero_iff]
    change ‖z.1 - (h / 2) • (z.2 : E) - (h / 2) • (KK _ z.2 : E)‖ ≤ _
    calc _ ≤ ‖z.1‖ + ‖(h / 2) • (z.2 : E)‖ + ‖(h / 2) • (KK (-(h * nn⁻¹) • scr L (z.1 - (h / 2) • (z.2 : E))) z.2 : E)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ R + 1 / 2 + 1 / 2 := add_le_add (add_le_add hz (h2 _)) (h2 _)
      _ = _ := by ring
  have k := hC h (by rwa [abs_of_nonneg h0]) w mem
  rw [abs_of_nonneg h0] at k
  set δ := ShadowMain.defect (ShadowMain.dens L (fun z => KdkGeneral.phiD (Hess L) (scr L) nn⁻¹ z.1 z.2) h) (fld (scr L))
    (DKD h) w with hδ
  set J := jac (-(h * nn⁻¹) • scr L (z.1 - (h / 2) • (z.2 : E))) z.2 with hJ
  have J0 : 0 < J := jac_pos _ _
  have p1 := rh_pos (L := L) h (emb z)
  have p2 := rh_pos (L := L) h (emb w)
  have e : 1 + rC L h z = exp δ := by
    have a1 : δ = -log (rh L h (emb z) * J⁻¹ / rh L h (emb w)) := by
      have b1 : st (fld (scr L)) (DKD h) w = z := st_back nn⁻¹ h (scr L) z
      have b2 : ShadowMain.jac (fld (scr L)) (DKD h) w = J⁻¹ := jac_back nn⁻¹ h (scr L) z
      rw [hδ, ShadowMain.defect, b1, b2]; rfl
    rw [a1, exp_neg, exp_log (by positivity), rC, dens_clean]
    change 1 + (rh L h (emb w) * J / rh L h (emb z) - 1) = _
    field_simp
    ring
  have e2 : rC L h z = exp δ - 1 := by linarith
  have h5 : h ^ 5 ≤ 1 := pow_le_one₀ h0 h1
  have dC : |δ| ≤ C := k.trans (mul_le_of_le_one_right C0 h5)
  rw [e2]
  calc _ ≤ |δ| * exp |δ| := abs_exp_sub δ
    _ ≤ C * h ^ 5 * exp C := by gcongr
    _ = _ := by ring

/-! ### The tempered modified density -/

/-- `ρ_η = ρ_h (1 + η (L - m))`. -/
noncomputable def rhoEta (L : E → ℝ) (m η h : ℝ) (z : Phase E) : ℝ := rh L h (emb z) * (1 + η * (L z.1 - m))

/-- The algebra and the bounds of `onestep`. -/
theorem assemble {A₁ A₀ B₁ B₀ P p η σ h r e l l' b q Sg C₁ C₂ C₃ C₄ K Q Ke Kl : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (s0 : 0 ≤ σ) (s1 : σ ≤ Sg) (e0 : 0 ≤ η) (eη : η ≤ σ ^ 2 * h ^ 2)
    (hA : A₀ = P * (1 + r)) (hB : B₀ = A₀ * l')
    (k1 : |A₁ - A₀ - (η * (p * (-(h * b + h ^ 2 * q))) + σ ^ 2 * h ^ 4 * (e * p))| ≤ C₁ * (σ ^ 2 * h ^ 5))
    (k2 : |B₁ - B₀| ≤ C₂ * σ ^ 2 * h ^ 3) (k3 : |l' - l - h * b - h ^ 2 * q| ≤ C₃ * h ^ 3)
    (k4 : |A₀ - p| ≤ C₄ * h ^ 2) (k5 : |p - P| ≤ C₄ * h ^ 2) (kA : |A₀| ≤ K) (kP : |P| ≤ K) (kb : |b| ≤ Q) (kq : |q| ≤ Q)
    (ke : |e| ≤ Ke) (kl : |l| ≤ Kl) (c2 : 0 ≤ C₂) (c3 : 0 ≤ C₃) (c4 : 0 ≤ C₄) :
    |A₁ + η * B₁ - P * (1 + η * l) * (1 + r + σ ^ 2 * h ^ 4 * e)| ≤
      (C₁ + Sg ^ 2 * C₂ + K * C₃ + C₄ * (2 * Q) + Ke * (C₄ + K * Sg ^ 2 * Kl)) * (σ ^ 2 * h ^ 5) := by
  have K0 : 0 ≤ K := (abs_nonneg _).trans kA
  have Q0 : 0 ≤ Q := (abs_nonneg _).trans kb
  have E0 : 0 ≤ Ke := (abs_nonneg _).trans ke
  have L0 : 0 ≤ Kl := (abs_nonneg _).trans kl
  have G0 : 0 ≤ Sg := s0.trans s1
  have p65 : h ^ 6 ≤ h ^ 5 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  have i2 : |η * (B₁ - B₀)| ≤ Sg ^ 2 * C₂ * (σ ^ 2 * h ^ 5) := by
    rw [abs_mul, abs_of_nonneg e0]
    calc _ ≤ Sg ^ 2 * h ^ 2 * (C₂ * σ ^ 2 * h ^ 3) := by gcongr; exact eη.trans (by gcongr)
      _ = _ := by ring
  have i3 : |η * A₀ * (l' - l - h * b - h ^ 2 * q)| ≤ K * C₃ * (σ ^ 2 * h ^ 5) := by
    rw [abs_mul, abs_mul, abs_of_nonneg e0]
    calc _ ≤ σ ^ 2 * h ^ 2 * K * (C₃ * h ^ 3) := by gcongr
      _ = _ := by ring
  have i4 : |η * (A₀ - p) * (h * b + h ^ 2 * q)| ≤ C₄ * (2 * Q) * (σ ^ 2 * h ^ 5) := by
    have j : |h * b + h ^ 2 * q| ≤ h * (2 * Q) := by
      calc _ ≤ h * |b| + h ^ 2 * |q| := by
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sq_nonneg h)]
        _ ≤ h * Q + h * Q := by gcongr; nlinarith
        _ = _ := by ring
    rw [abs_mul, abs_mul, abs_of_nonneg e0]
    calc _ ≤ σ ^ 2 * h ^ 2 * (C₄ * h ^ 2) * (h * (2 * Q)) := by gcongr
      _ = _ := by ring
  have i5 : |σ ^ 2 * h ^ 4 * e * ((p - P) - P * η * l)| ≤ Ke * (C₄ + K * Sg ^ 2 * Kl) * (σ ^ 2 * h ^ 5) := by
    have j : |(p - P) - P * η * l| ≤ (C₄ + K * Sg ^ 2 * Kl) * h ^ 2 := by
      have j2 : |P * η * l| ≤ K * (Sg ^ 2 * h ^ 2) * Kl := by
        rw [abs_mul, abs_mul, abs_of_nonneg e0]
        gcongr
        exact eη.trans (by gcongr)
      calc _ ≤ C₄ * h ^ 2 + K * (Sg ^ 2 * h ^ 2) * Kl := (abs_sub _ _).trans (add_le_add k5 j2)
        _ = _ := by ring
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ σ ^ 2 * h ^ 4)]
    calc _ ≤ σ ^ 2 * h ^ 4 * Ke * ((C₄ + K * Sg ^ 2 * Kl) * h ^ 2) := by gcongr
      _ = Ke * (C₄ + K * Sg ^ 2 * Kl) * (σ ^ 2 * h ^ 6) := by ring
      _ ≤ _ := by gcongr
  have e : A₁ + η * B₁ - P * (1 + η * l) * (1 + r + σ ^ 2 * h ^ 4 * e) =
      (A₁ - A₀ - (η * (p * (-(h * b + h ^ 2 * q))) + σ ^ 2 * h ^ 4 * (e * p))) + η * (B₁ - B₀) +
        η * A₀ * (l' - l - h * b - h ^ 2 * q) + η * (A₀ - p) * (h * b + h ^ 2 * q) +
          σ ^ 2 * h ^ 4 * e * ((p - P) - P * η * l) := by
    rw [hB, hA]; ring
  rw [e]
  calc _ ≤ C₁ * (σ ^ 2 * h ^ 5) + Sg ^ 2 * C₂ * (σ ^ 2 * h ^ 5) + K * C₃ * (σ ^ 2 * h ^ 5) + C₄ * (2 * Q) * (σ ^ 2 * h ^ 5) +
        Ke * (C₄ + K * Sg ^ 2 * Kl) * (σ ^ 2 * h ^ 5) :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add k1 i2)) i3)) i4)) i5)
    _ = _ := by ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem bddc {F : E × E → ℝ} (cF : Continuous F) (R : ℝ) : ∃ B, 0 ≤ B ∧ ∀ z : Phase E, ‖z.1‖ ≤ R → |F (emb z)| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E × E) (max R 1)).exists_bound_of_continuousOn cF.continuousOn
  refine ⟨|B|, abs_nonneg B, fun z hz => (hB _ ?_).trans (le_abs_self B)⟩
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le_max hz (norm_dir z.2).le

theorem bd_cont {F : E × E → ℝ} (cF : Continuous F) : Bd fun z : Phase E => F (emb z) :=
  ⟨(cF.comp (isometry_emb (E := E)).continuous).measurable, fun R => by
    obtain ⟨B, -, hB⟩ := bddc cF R; exact ⟨B, hB⟩⟩

/-- The one-step estimate in absolute form: the defect of the averaged density is at most `C σ² h⁵`. -/
theorem onestep_abs (hL : ContDiff ℝ 6 L) (hD : 2 ≤ Module.finrank ℝ E) (m : ℝ) {R : ℝ} (R0 : 0 ≤ R) {Sg : ℝ} (S0 : 0 ≤ Sg) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h σ : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ σ → σ ≤ Sg →
      |dens nn⁻¹ σ (scr L) (dkd h) (rhoEta L m (nn⁻¹ * σ ^ 2 * h ^ 2 / 12) h) z -
        rhoEta L m (nn⁻¹ * σ ^ 2 * h ^ 2 / 12) h z * (1 + rC L h z + σ ^ 2 * h ^ 4 * e4 L z.1 z.2)| ≤ C * (σ ^ 2 * h ^ 5) := by
  have L5 : ContDiff ℝ 5 L := hL.of_le (by norm_num)
  have L2 : ContDiff ℝ (0 + 2 : ℕ) L := hL.of_le (by norm_num)
  have cs := (cd_scr L5).continuous
  have cL := hL.continuous
  have c1 : Continuous fun p : E × E => hu L p.1 p.2 := (cd_hu L2).continuous
  have c2 : Continuous fun p : E × E => th L p.1 := (cd_th L2).continuous.comp continuous_fst
  have c3 : Continuous (Ph L) := (cd_Ph L2).continuous
  have cN : (0 : ℝ) ≤ nn⁻¹ := by positivity
  have cN1 : nn⁻¹ ≤ 1 := Nat.cast_inv_le_one _
  obtain ⟨C₁, C10, h1⟩ := noise_rh hL hD R0 S0
  obtain ⟨C₂, C20, h2⟩ := noise_rhL hL hD m R S0
  obtain ⟨C₃, C30, h3⟩ := energy_back (hL.of_le (by norm_num)) nn⁻¹ R
  obtain ⟨Cr, Cr0, hr⟩ := clean_rem hL hD R
  obtain ⟨Q₁, Q10, hQ1⟩ := bddc (F := fun p => ⟪scr L p.1, p.2⟫) (by fun_prop) R
  obtain ⟨Q₂, Q20, hQ2⟩ := bddc (F := fun p => qf L p.1 p.2) (by unfold qf; fun_prop) R
  obtain ⟨Ke, Ke0, hKe⟩ := bddc (F := fun p => e4 L p.1 p.2) (by unfold e4; fun_prop) R
  obtain ⟨Kl, Kl0, hKl⟩ := bddc (F := fun p => L p.1 - m) (by fun_prop) R
  obtain ⟨Kp, Kp0, hKp⟩ := bddc (F := fun p => exp (-L p.1)) (by fun_prop) R
  obtain ⟨Kf, Kf0, hKf⟩ := bddc c3 R
  set K := Kp * exp Kf * (1 + Cr) with hK
  set C₄ := Kp * exp Kf * Cr + Kp * (Kf * exp Kf) with hC4
  refine ⟨C₁ + Sg ^ 2 * C₂ + K * C₃ + C₄ * (2 * (Q₁ + Q₂)) + Ke * (C₄ + K * Sg ^ 2 * Kl), by positivity,
    fun z h σ hz h0 hh s0 s1 => ?_⟩
  have k1 := h1 z h σ hz h0 hh s0 s1
  have k2 := h2 z h σ hz h0 hh s0 s1
  have k3 := h3 z h hz h0 hh
  have kr := hr z h hz h0 hh
  set A₁ := dens nn⁻¹ σ (scr L) (dkd h) (fun z => rh L h (emb z)) z with hA1
  set A₀ := dens nn⁻¹ 0 (scr L) (dkd h) (fun z => rh L h (emb z)) z with hA0
  set B₁ := dens nn⁻¹ σ (scr L) (dkd h) (fun z => rh L h (emb z) * (L z.1 - m)) z with hB1
  set B₀ := dens nn⁻¹ 0 (scr L) (dkd h) (fun z => rh L h (emb z) * (L z.1 - m)) z with hB0
  set η := nn⁻¹ * σ ^ 2 * h ^ 2 / 12 with hη
  set P := rh L h (emb z) with hP
  have P0 : 0 < P := rh_pos h _
  have e0 : 0 ≤ η := by positivity
  have eη : η ≤ σ ^ 2 * h ^ 2 := by
    calc η ≤ 1 * σ ^ 2 * h ^ 2 / 1 := by rw [hη]; gcongr; norm_num
      _ = _ := by ring
  have hA : A₀ = P * (1 + rC L h z) := by rw [rC, ← hA0, ← hP]; field_simp; ring
  have hB : B₀ = A₀ * (L (back nn⁻¹ (scr L) h z).1 - m) := by
    rw [hB0, hA0, dens_clean, dens_clean]; ring
  -- the density in two parts
  have cr : Continuous (rh L h) := by unfold rh; fun_prop
  have b1 : Bd fun z : Phase E => rh L h (emb z) := bd_cont cr
  have b2 : Bd fun z : Phase E => rh L h (emb z) * (L z.1 - m) := bd_cont (F := fun p => rh L h p * (L p.1 - m)) (by fun_prop)
  have lin := congrFun (dens_lin nn⁻¹ σ cs η (dkd h) b1 b2) z
  have el : (fun z : Phase E => rh L h (emb z) + η * (rh L h (emb z) * (L z.1 - m))) = rhoEta L m η h := by
    funext z; rw [rhoEta]; ring
  rw [el] at lin
  rw [lin, rhoEta, ← hP]
  -- bounds
  have h52 : h ^ 5 ≤ h ^ 2 := pow_le_pow_of_le_one h0 hh (by norm_num)
  have h51 : h ^ 5 ≤ 1 := pow_le_one₀ h0 hh
  have h21 : h ^ 2 ≤ 1 := pow_le_one₀ h0 hh
  have pp : |exp (-L z.1)| ≤ Kp := hKp z hz
  have pf' : |Ph L (emb z)| ≤ Kf := hKf z hz
  have f1 : |-(h ^ 2 * Ph L (emb z))| ≤ h ^ 2 * Kf := by
    rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg h)]; gcongr
  have f2 : |-(h ^ 2 * Ph L (emb z))| ≤ Kf := f1.trans (mul_le_of_le_one_left Kf0 h21)
  have kP' : |P| ≤ Kp * exp Kf := by
    rw [hP, rh, abs_mul, abs_of_pos (exp_pos (-(h ^ 2 * Ph L (emb z))))]
    gcongr
    · exact pp
    · exact (le_abs_self _).trans f2
  have kP : |P| ≤ K := kP'.trans (by rw [hK]; exact le_mul_of_one_le_right (by positivity) (by linarith))
  have k5 : |exp (-L z.1) - P| ≤ Kp * (Kf * exp Kf) * h ^ 2 := by
    have e : exp (-L z.1) - P = -(exp (-L z.1) * (exp (-(h ^ 2 * Ph L (emb z))) - 1)) := by rw [hP, rh]; simp only [emb]; ring
    rw [e, abs_neg, abs_mul]
    calc _ ≤ Kp * (h ^ 2 * Kf * exp Kf) := by
          gcongr
          exact (abs_exp_sub _).trans (by gcongr)
      _ = _ := by ring
  have k6 : |A₀ - P| ≤ Kp * exp Kf * Cr * h ^ 2 := by
    rw [show A₀ - P = P * rC L h z by rw [hA]; ring, abs_mul]
    calc _ ≤ Kp * exp Kf * (Cr * h ^ 5) := by gcongr
      _ ≤ Kp * exp Kf * (Cr * h ^ 2) := by gcongr
      _ = _ := by ring
  have k4 : |A₀ - exp (-L z.1)| ≤ C₄ * h ^ 2 := by
    rw [show A₀ - exp (-L z.1) = (A₀ - P) - (exp (-L z.1) - P) by ring]
    exact (abs_sub _ _).trans ((add_le_add k6 k5).trans (le_of_eq (by rw [hC4]; ring)))
  have k5' : |exp (-L z.1) - P| ≤ C₄ * h ^ 2 := k5.trans (by
    rw [hC4]; gcongr; exact le_add_of_nonneg_left (by positivity))
  have kA : |A₀| ≤ K := by
    rw [hA, abs_mul]
    refine mul_le_mul kP' ?_ (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    exact add_le_add le_rfl (kr.trans (mul_le_of_le_one_right Cr0 h51))
  have q1 : |⟪scr L z.1, (z.2 : E)⟫| ≤ Q₁ + Q₂ := (hQ1 z hz).trans (le_add_of_nonneg_right Q20)
  have q2 : |qf L z.1 z.2| ≤ Q₁ + Q₂ := (hQ2 z hz).trans (le_add_of_nonneg_left Q10)
  have k3' : |(L (back nn⁻¹ (scr L) h z).1 - m) - (L z.1 - m) - h * ⟪scr L z.1, (z.2 : E)⟫ - h ^ 2 * qf L z.1 z.2| ≤
      C₃ * h ^ 3 := by
    refine le_trans (le_of_eq ?_) k3
    congr 1; rw [qf]; ring
  exact assemble h0 hh s0 s1 e0 eη hA hB k1 k2 k3' k4 k5' kA kP q1 q2 (hKe z hz) (hKl z hz) C20 C30 (by positivity)

/-- **`thm:onestep`.** Let `L ∈ C⁶`, `D ≥ 2` and `η = c σ² h² / 12`. For every bound `R` on the positions and every bound `Sg`
on the noise there are `C` and `h₀ > 0` such that for `0 < h ≤ h₀` and `0 ≤ σ ≤ Sg` the averaged DKD step maps the density
`ρ_η = ρ_h (1 + η (L - m))` to `ρ_η (1 + r₀ + σ² h⁴ e₄ + σ² r₁)` with `|r₀| ≤ C h⁵` and `|r₁| ≤ C h⁵`, where `r₀ = rC` is the
relative remainder of the clean step on `ρ_h`. -/
theorem onestep (hL : ContDiff ℝ 6 L) (hD : 2 ≤ Module.finrank ℝ E) (m : ℝ) {R : ℝ} (R0 : 0 ≤ R) {Sg : ℝ} (S0 : 0 ≤ Sg) :
    ∃ C h₀, 0 ≤ C ∧ 0 < h₀ ∧ ∀ (z : Phase E) (h σ : ℝ), ‖z.1‖ ≤ R → 0 < h → h ≤ h₀ → 0 ≤ σ → σ ≤ Sg →
      0 < rhoEta L m (nn⁻¹ * σ ^ 2 * h ^ 2 / 12) h z ∧ |rC L h z| ≤ C * h ^ 5 ∧ ∃ r₁, |r₁| ≤ C * h ^ 5 ∧
        dens nn⁻¹ σ (scr L) (dkd h) (rhoEta L m (nn⁻¹ * σ ^ 2 * h ^ 2 / 12) h) z =
          rhoEta L m (nn⁻¹ * σ ^ 2 * h ^ 2 / 12) h z * (1 + rC L h z + σ ^ 2 * h ^ 4 * e4 L z.1 z.2 + σ ^ 2 * r₁) := by
  have cL := hL.continuous
  have c3 : Continuous (Ph L) := (cd_Ph (k := 0) (hL.of_le (by norm_num))).continuous
  have cN : (0 : ℝ) ≤ nn⁻¹ := by positivity
  have cN1 : nn⁻¹ ≤ 1 := Nat.cast_inv_le_one _
  obtain ⟨C, C0, hC⟩ := onestep_abs hL hD m R0 S0
  obtain ⟨Cr, Cr0, hr⟩ := clean_rem hL hD R
  obtain ⟨Kl, Kl0, hKl⟩ := bddc (F := fun p => L p.1 - m) (by fun_prop) R
  obtain ⟨Kp, Kp0, hKp⟩ := bddc (F := fun p => L p.1) (by fun_prop) R
  obtain ⟨Kf, Kf0, hKf⟩ := bddc c3 R
  set κ := exp (-(Kp + Kf)) / 2 with hκ
  have κ0 : 0 < κ := by positivity
  have d0 : 0 < 1 + 2 * Sg ^ 2 * Kl := by positivity
  refine ⟨Cr + C / κ, 1 / (1 + 2 * Sg ^ 2 * Kl), by positivity, by positivity, fun z h σ hz h0 hh s0 s1 => ?_⟩
  have h1 : h ≤ 1 := hh.trans ((div_le_one d0).mpr (by
    have : 0 ≤ 2 * Sg ^ 2 * Kl := by positivity
    linarith))
  have h21 : h ^ 2 ≤ h := by nlinarith
  have k := hC z h σ hz h0.le h1 s0 s1
  have kr := hr z h hz h0.le h1
  set η := nn⁻¹ * σ ^ 2 * h ^ 2 / 12 with hη
  have e0 : 0 ≤ η := by positivity
  have lower : κ ≤ rhoEta L m η h z := by
    have a1 : exp (-(Kp + Kf)) ≤ rh L h (emb z) := by
      rw [rh, ← exp_add]
      refine exp_le_exp.mpr ?_
      have b1 := (le_abs_self _).trans (hKp z hz)
      have b2 := (le_abs_self _).trans (hKf z hz)
      have b3 : h ^ 2 * Ph L (emb z) ≤ Kf := by
        calc _ ≤ h ^ 2 * Kf := by gcongr
          _ ≤ 1 * Kf := by gcongr; exact h21.trans h1
          _ = _ := one_mul _
      linarith
    have a2 : 1 / 2 ≤ 1 + η * (L z.1 - m) := by
      have b1 : |η * (L z.1 - m)| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg e0]
        have b2 : η ≤ Sg ^ 2 * h := by
          calc η ≤ 1 * Sg ^ 2 * h / 1 := by rw [hη]; gcongr; norm_num
            _ = _ := by ring
        calc _ ≤ Sg ^ 2 * h * Kl := by gcongr; exact hKl z hz
          _ ≤ Sg ^ 2 * (1 / (1 + 2 * Sg ^ 2 * Kl)) * Kl := by gcongr
          _ = Sg ^ 2 * Kl / (1 + 2 * Sg ^ 2 * Kl) := by ring
          _ ≤ 1 / 2 := by rw [div_le_iff₀ d0]; linarith
      linarith [(abs_le.mp b1).1]
    calc κ = exp (-(Kp + Kf)) * (1 / 2) := by rw [hκ]; ring
      _ ≤ _ := mul_le_mul a1 a2 (by norm_num) (rh_pos h _).le
  have pos : 0 < rhoEta L m η h z := κ0.trans_le lower
  refine ⟨pos, kr.trans (by gcongr; exact le_add_of_nonneg_right (by positivity)), ?_⟩
  set A := dens nn⁻¹ σ (scr L) (dkd h) (rhoEta L m η h) z with hA
  set ρ := rhoEta L m η h z with hρ
  rcases s0.eq_or_lt with hs | hs
  · refine ⟨0, by rw [abs_zero]; positivity, ?_⟩
    rw [← hs] at k ⊢
    have : |A - ρ * (1 + rC L h z + 0 ^ 2 * h ^ 4 * e4 L z.1 z.2)| ≤ 0 := k.trans (le_of_eq (by ring))
    linarith [abs_nonpos_iff.mp this]
  · refine ⟨(A - ρ * (1 + rC L h z + σ ^ 2 * h ^ 4 * e4 L z.1 z.2)) / (ρ * σ ^ 2), ?_, by field_simp; ring⟩
    rw [abs_div, abs_of_pos (by positivity : 0 < ρ * σ ^ 2), div_le_iff₀ (by positivity)]
    calc _ ≤ C * (σ ^ 2 * h ^ 5) := k
      _ = C / κ * h ^ 5 * (κ * σ ^ 2) := by field_simp
      _ ≤ (Cr + C / κ) * h ^ 5 * (ρ * σ ^ 2) := by gcongr; linarith

/-- The densities of `onestep` are the densities of the sampler's own step: for bounded `f` with bounded support in `x` the
mean of `f` after the noisy step from `ρ_η` is the integral of `f` against the averaged density. -/
theorem onestep_push (hL : ContDiff ℝ 6 L) (hD : 2 ≤ Module.finrank ℝ E) (m η h σ : ℝ) {f : Phase E → ℝ} (mf : Measurable f)
    {B R : ℝ} (bf : ∀ z, |f z| ≤ B) (fs : ∀ z : Phase E, R < ‖z.1‖ → f z = 0) :
    ∫ z, rhoEta L m η h z * ∫ ζ, f (run (fun (ζ : E) x => nn⁻¹ • (scr L x + σ • ζ)) ((DKD h).map fun m => (m, ζ)) z)
      ∂stdGaussian E ∂((volume : Measure E).prod (unif E)) =
      ∫ z, dens nn⁻¹ σ (scr L) (dkd h) (rhoEta L m η h) z * f z ∂((volume : Measure E).prod (unif E)) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have cs := (cd_scr (hL.of_le (by norm_num))).continuous
  have cL := hL.continuous
  have c3 : Continuous (Ph L) := (cd_Ph (k := 0) (hL.of_le (by norm_num))).continuous
  have cr : Continuous (rh L h) := by unfold rh; fun_prop
  have b : Bd (rhoEta L m η h) := bd_cont (F := fun p => rh L h p * (1 + η * (L p.1 - m))) (by fun_prop)
  exact (AvgAdjoint.dual_dkd nn⁻¹ σ h cs b mf bf fs).2.2

/-! ### The coefficient `e₄` -/

/-- The mean of `uᵀHu` over the sphere is `tr H / D`. -/
theorem hu_mean [Nontrivial E] (x : E) : ∫ u : Dir E, hu L x u ∂unif E = th L x / Module.finrank ℝ E := by
  have e : ∀ u : Dir E,
      hu L x u = ∑ i, ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ * ⟪(u : E), Hess L x (stdOrthonormalBasis ℝ E i)⟫ := by
    intro u
    have h1 := (stdOrthonormalBasis ℝ E).sum_repr' (u : E)
    calc hu L x u = ⟪Hess L x (∑ i, ⟪stdOrthonormalBasis ℝ E i, (u : E)⟫ • stdOrthonormalBasis ℝ E i), (u : E)⟫ := by rw [h1, hu]
      _ = _ := by
        rw [_root_.map_sum, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [_root_.map_smul, real_inner_smul_left, real_inner_comm (u : E), real_inner_comm (u : E)]
  simp only [e]
  rw [integral_finsetSum _ fun i _ => SphereMoments.integrable_dir (by fun_prop)]
  simp only [SphereMoments.second_pair]
  rw [← Finset.sum_div, th, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  rfl

/-- `e₄` has mean zero over the velocity, at every position. -/
theorem e4_mean [Nontrivial E] (x : E) : ∫ u : Dir E, e4 L x u ∂unif E = 0 := by
  have hc : Continuous fun u : E => hu L x u := by unfold hu; fun_prop
  have i0 : Integrable (fun u : Dir E => hu L x u) (unif E) := SphereMoments.integrable_dir (hc.comp continuous_subtype_val)
  have i : Integrable (fun u : Dir E => (Module.finrank ℝ E : ℝ) * hu L x u) (unif E) := i0.const_mul _
  have D0 : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  simp only [e4]
  rw [integral_const_mul, integral_sub i (integrable_const _), integral_const_mul, hu_mean, integral_const]
  simp only [probReal_univ, one_smul]
  field_simp
  ring

/-- **`e₄` vanishes identically exactly for isotropic Gaussian targets.** -/
theorem e4_zero_iff (hL : ContDiff ℝ 3 L) (hD : 2 ≤ Module.finrank ℝ E) (hi : Integrable fun x => exp (-L x)) :
    (∀ (x : E) (u : Dir E), e4 L x u = 0) ↔ ∃ l : ℝ, 0 < l ∧ ∃ (a : E) (c : ℝ), ∀ x, L x = l / 2 * ‖x - a‖ ^ 2 + c := by
  have n0 : nn ≠ 0 := cod_ne hD
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have dg : Differentiable ℝ (gradient L) := (cd_grad (k := 2) (by exact_mod_cast hL)).differentiable (by norm_num)
  have cr := KdkGeneral.criterion hD (L := L) (g := gradient L) (H := Hess L)
    (fun x => (hL.differentiable (by norm_num) x).hasGradientAt) (fun x => (dg x).hasFDerivAt)
    ((cd_Hess (k := 1) (by exact_mod_cast hL)).differentiable (by norm_num))
    (fun x v w => by rw [hess_symm (hL.of_le (by norm_num)) x v w, real_inner_comm])
  constructor
  · intro h
    refine cr.2 (cr.1.mp fun x => ⟨th L x / Module.finrank ℝ E, fun u hu1 => ?_⟩) hi
    have k := h x ⟨u, by simpa using hu1⟩
    rw [e4, mul_eq_zero] at k
    rcases k with k | k
    · exact absurd k (by positivity)
    · rw [real_inner_comm, eq_div_iff D0.ne', ← hu]
      change (Module.finrank ℝ E : ℝ) * hu L x u - th L x = 0 at k
      linarith
  · rintro ⟨l, -, a, c, h⟩ x u
    have g : gradient L = fun x => l • (x - a) := by
      funext x
      refine HasGradientAt.gradient ?_
      rw [show L = fun x => l / 2 * ‖x - a‖ ^ 2 + c from funext h, hasGradientAt_iff_hasFDerivAt]
      have h1 : HasFDerivAt (fun x : E => x - a) (ContinuousLinearMap.id ℝ E) x := (hasFDerivAt_id x).sub_const a
      refine ((h1.norm_sq.const_mul (l / 2)).add_const c).congr_fderiv ?_
      ext v
      simp [real_inner_smul_left]; ring
    have H : Hess L x = l • ContinuousLinearMap.id ℝ E := by
      rw [Hess, g]
      exact (((hasFDerivAt_id x).sub_const a).const_smul l).fderiv
    have h1 : hu L x u = l := by
      rw [hu, H]
      simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_dir]
      ring
    have h2 : th L x = l * Module.finrank ℝ E := by
      rw [th, H, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
      simp [real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    rw [e4, h1, h2]; ring

end RTS.AvgOneStep
