import RTS.Bias.AveragedStep.AveragedSplittingNoise

/-!
# The noise source of a splitting step (paper: `thm:averaged`(ii), `res:schemes`, `prop:detemper`(i))

* `word_noise`: the averaged density after any word of drifts and kicks minus the clean density is
  `-(c κ σ² h³ / 12) (u·s) π + O(σ² h³ (h + |η|))` on compact sets, with `κ = kap 0 l`.
* `dkd_noise`: one DKD step has `κ = 1`.
* `detemper`: multiplying every noisy score by `1 + η`, `η = c κ σ² h² / 12`, removes the term.
-/

open Real MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgSource

open Sampler AvgKick AvgTaylor AvgGauss AvgExpand AvgRay AvgMean AvgKickMean AvgNoise AvgStep AvgWord
open ShadowThm FlowSteps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {L : E → ℝ}

local notation "nn" => (cod E : ℝ)

/-- The mean of `e + d - K b` splits. -/
theorem mkD_split (t : ℝ) (W : E) (u : Dir E) {e d b : Dir E → ℝ} (K : ℝ) (he : Measurable e) (hd : Measurable d)
    (hb : Measurable b) {B : ℝ} (be : ∀ v, |e v| ≤ B) (bd : ∀ v, |d v| ≤ B) (bb : ∀ v, |b v| ≤ B) :
    mkD t W u (fun v => e v + d v - K * b v) = mkD t W u e + mkD t W u d - K * mkD t W u b := by
  have i1 := integrable_mkD t W u he be
  have i2 := integrable_mkD t W u hd bd
  have i3 := (integrable_mkD t W u hb bb).const_mul K
  have i12 : Integrable (fun ζ : E => e (KK (W + t • ζ) u) * jac (W + t • ζ) u +
      d (KK (W + t • ζ) u) * jac (W + t • ζ) u) (stdGaussian E) := i1.add i2
  rw [mkD, mkD, mkD, mkD, ← integral_const_mul, ← integral_add i1 i2, ← integral_sub i12 i3]
  exact integral_congr_ae (.of_forall fun ζ => by simp only []; ring)

/-- The mean of `(u·s) π` over a noisy kick with arc `O(h)` is `(u·s) π + O(h)`. -/
theorem src_near (hL : ContDiff ℝ 5 L) (a r R Sg : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ x (u : Dir E) (h η σ : ℝ), ‖x‖ ≤ R → 0 ≤ h → h ≤ 1 → |η| ≤ 1 → 0 ≤ σ → σ ≤ Sg →
      |AvgNoise.mk (h * a * (nn⁻¹ * (1 + η)) * (σ * r)) (fw L a x h η) u (src L x) - src L x u| ≤ C * h := by
  obtain ⟨S, S0, hS⟩ := bdd_field (cd_scr hL).continuous R
  have hF : ContDiff ℝ 1 fun q : (E × E) × (ℝ × ℝ) =>
      src L q.1.1 (Ut (fw L a q.1.1 q.2.1 q.2.2) q.1.2) * Jt (fw L a q.1.1 q.2.1 q.2.2) q.1.2 := by
    have w := (cd_fw hL a).of_le (show (1 : WithTop ℕ∞) ≤ 4 by norm_num)
    have u : ContDiff ℝ 1 fun q : (E × E) × (ℝ × ℝ) => q.1.2 := contDiff_fst.snd
    have x : ContDiff ℝ 1 fun q : (E × E) × (ℝ × ℝ) => q.1.1 := contDiff_fst.fst
    exact (comp2 (F := src L) ((cd_src hL).of_le (by norm_num)) x (cd_Ut w u)).mul (cd_Jt w u)
  obtain ⟨C, C0, hC⟩ := lip_h hF (max R 1)
  have cN : (0 : ℝ) ≤ nn⁻¹ := by positivity
  have cN1 : nn⁻¹ ≤ 1 := Nat.cast_inv_le_one _
  set T := 2 * |a| * (|Sg| * |r| + S) with hT
  have T0 : 0 ≤ T := by positivity
  obtain ⟨C', C0', hC'⟩ := nz_small (P := E) (F := fun p : E × E => src L p.1 p.2)
    ((cd_src hL).of_le (by norm_num)) R T T
  refine ⟨C + C' * T ^ 2, by positivity, fun x u h η σ hx h0 h1 hη σ0 σ1 => ?_⟩
  have e1 := abs_le.mp hη
  have mb : |a * (nn⁻¹ * (1 + η))| ≤ 2 * |a| := by
    rw [abs_mul, abs_mul, abs_of_nonneg cN, abs_of_nonneg (by linarith : 0 ≤ 1 + η)]
    have : nn⁻¹ * (1 + η) ≤ 2 := by nlinarith
    nlinarith [abs_nonneg a]
  have wb : ‖fw L a x h η‖ ≤ T := by
    rw [fw, norm_smul, norm_neg, Real.norm_eq_abs, show h * a * (nn⁻¹ * (1 + η)) = h * (a * (nn⁻¹ * (1 + η))) by ring,
      abs_mul, abs_of_nonneg h0]
    calc _ ≤ 1 * (2 * |a|) * S := by gcongr; exact hS x hx
      _ ≤ T := by rw [hT]; nlinarith [mul_nonneg (abs_nonneg a) (mul_nonneg (abs_nonneg Sg) (abs_nonneg r))]
  have tb : |h * a * (nn⁻¹ * (1 + η)) * (σ * r)| ≤ T * h := by
    rw [show h * a * (nn⁻¹ * (1 + η)) * (σ * r) = h * (a * (nn⁻¹ * (1 + η))) * (σ * r) by ring, abs_mul, abs_mul h,
      abs_mul σ, abs_of_nonneg h0, abs_of_nonneg σ0]
    have := le_abs_self Sg
    calc _ ≤ h * (2 * |a|) * (|Sg| * |r|) := by gcongr; linarith
      _ ≤ T * h := by rw [hT]; nlinarith [mul_nonneg (mul_nonneg (abs_nonneg a) S0) h0]
  have tT : |h * a * (nn⁻¹ * (1 + η)) * (σ * r)| ≤ T := tb.trans (mul_le_of_le_one_right T0 h1)
  have k1 := hC' x hx u (fw L a x h η) _ wb (abs_nonneg _) tT
  rw [nz_abs, sq_abs] at k1
  have k2 := hC (x, (u : E)) h η (by rw [Prod.norm_def, norm_dir]; exact max_le_max hx le_rfl)
    (by rwa [abs_of_nonneg h0]) hη
  simp only [fw_zero, Ut_dir, Jt_dir, KK_zero, jac_zero, mul_one, abs_of_nonneg h0] at k2
  have k3 : (h * a * (nn⁻¹ * (1 + η)) * (σ * r)) ^ 2 ≤ T ^ 2 * h := by
    rw [← sq_abs]
    calc _ ≤ (T * h) ^ 2 := by gcongr
      _ = T ^ 2 * (h * h) := by ring
      _ ≤ T ^ 2 * (1 * h) := by gcongr
      _ = _ := by ring
  have e : AvgNoise.mk (h * a * (nn⁻¹ * (1 + η)) * (σ * r)) (fw L a x h η) u (src L x) - src L x u =
      nz (h * a * (nn⁻¹ * (1 + η)) * (σ * r)) (fw L a x h η) u (src L x) +
        (src L x (KK (fw L a x h η) u) * jac (fw L a x h η) u - src L x u) := by rw [nz]; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add k1 k2).trans ?_)
  calc _ ≤ C' * (T ^ 2 * h) + C * h := by gcongr
    _ = _ := by ring

variable [Nontrivial E]

theorem inv_kick (hL : ContDiff ℝ 5 L) (hD : 2 ≤ Module.finrank ℝ E) {D : (E × E) × (ℝ × ℝ) → ℝ}
    {N : ℝ → ℝ → ℝ → Phase E → ℝ} {κ A b : ℝ} (H : Inv L D N κ A b) (a r : ℝ) :
    Inv L (clK L a D) (av L (.kick a, r) N) (κ + 12 * ((a * r) ^ 2 * (a / 3 - (A - b) / 2))) A (b + a) where
  fam := fam_kick hL hD H.fam a
  good h η σ := good_trf _ _ (cd_scr hL).continuous _ (H.good h η σ)
  near R Sg := by
    obtain ⟨C, C0, hC⟩ := H.near R Sg
    obtain ⟨C₁, C10, h1⟩ := kick_noise hL hD H.fam a r R Sg
    obtain ⟨C₂, C20, h2⟩ := src_near hL a r R Sg
    obtain ⟨S, S0, hS⟩ := bdd_field (cd_scr hL).continuous R
    have cN : (0 : ℝ) ≤ nn⁻¹ := by positivity
    have cN1 : nn⁻¹ ≤ 1 := Nat.cast_inv_le_one _
    set T := 2 * |a| * (|Sg| * |r| + S) with hT
    have T0 : 0 ≤ T := by positivity
    set M := exp (nn * T) * em E T with hM
    have M0 : 0 ≤ M := mul_nonneg (exp_pos _).le (em_nonneg T)
    refine ⟨C * M + C₁ + nn⁻¹ * (|κ| / 12) * C₂, by positivity, fun z h η σ hz h0 hh hη σ0 σ1 => ?_⟩
    have e1 := abs_le.mp hη
    have n1 := abs_nonneg η
    set t := h * a * (nn⁻¹ * (1 + η)) * (σ * r) with ht
    set W := fw L a z.1 h η with hW
    set K := nn⁻¹ * σ ^ 2 * h ^ 3 * (κ / 12) with hK
    set ε := C * σ ^ 2 * h ^ 3 * (h + |η|) with hε
    have mb : |a * (nn⁻¹ * (1 + η))| ≤ 2 * |a| := by
      rw [abs_mul, abs_mul, abs_of_nonneg cN, abs_of_nonneg (by linarith : 0 ≤ 1 + η)]
      have : nn⁻¹ * (1 + η) ≤ 2 := by nlinarith
      nlinarith [abs_nonneg a]
    have wb : ‖W‖ ≤ T := by
      rw [hW, fw, norm_smul, norm_neg, Real.norm_eq_abs,
        show h * a * (nn⁻¹ * (1 + η)) = h * (a * (nn⁻¹ * (1 + η))) by ring, abs_mul, abs_of_nonneg h0]
      calc _ ≤ 1 * (2 * |a|) * S := by gcongr; exact hS _ hz
        _ ≤ T := by rw [hT]; nlinarith [mul_nonneg (abs_nonneg a) (mul_nonneg (abs_nonneg Sg) (abs_nonneg r))]
    have tb : |t| ≤ T := by
      rw [ht, show h * a * (nn⁻¹ * (1 + η)) * (σ * r) = h * (a * (nn⁻¹ * (1 + η))) * (σ * r) by ring, abs_mul,
        abs_mul h, abs_mul σ, abs_of_nonneg h0, abs_of_nonneg σ0]
      have := le_abs_self Sg
      calc _ ≤ 1 * (2 * |a|) * (|Sg| * |r|) := by gcongr; linarith
        _ ≤ T := by rw [hT]; nlinarith [mul_nonneg (abs_nonneg a) S0]
    let e : Dir E → ℝ := fun v => N h η σ (z.1, v) - D ((z.1, (v : E)), (h, η)) + K * src L z.1 v
    let d : Dir E → ℝ := fun v => D ((z.1, (v : E)), (h, η))
    let s : Dir E → ℝ := fun v => src L z.1 v
    have cd : Continuous fun U : E => D ((z.1, U), (h, η)) := H.fam.smooth.continuous.comp (by fun_prop)
    have cs : Continuous fun U : E => src L z.1 U := by unfold src; fun_prop
    have md : Measurable d := cd.measurable.comp measurable_subtype_coe
    have ms : Measurable s := cs.measurable.comp measurable_subtype_coe
    have mN : Measurable fun v : Dir E => N h η σ (z.1, v) := (H.good h η σ).meas.comp measurable_prodMk_left
    have me : Measurable e := (mN.sub md).add (ms.const_mul K)
    have be : ∀ v, |e v| ≤ ε := fun v => hC (z.1, v) h η σ hz h0 hh hη σ0 σ1
    obtain ⟨B1, B10, hB1⟩ := sphere_bound cd
    obtain ⟨B2, B20, hB2⟩ := sphere_bound cs
    have ε0 : 0 ≤ ε := by positivity
    have split := mkD_split t W z.2 K me md ms (B := ε + B1 + B2) (fun v => (be v).trans (by linarith))
      (fun v => (hB1 v).trans (by linarith)) (fun v => (hB2 v).trans (by linarith))
    have eN : av L (.kick a, r) N h η σ z = mkD t W z.2 fun v => e v + d v - K * s v := by
      have : av L (.kick a, r) N h η σ z = mkD t W z.2 fun v => N h η σ (z.1, v) := rfl
      rw [this]; congr 1; funext v; simp only [e, d, s]; ring
    have b1 : |mkD t W z.2 e| ≤ ε * M := by
      have := mkD_le tb wb z.2 be
      rwa [mul_assoc] at this
    have b2 := h1 z.1 z.2 h η σ hz h0 hh hη σ0 σ1
    have b3 := h2 z.1 z.2 h η σ hz h0 hh hη σ0 σ1
    rw [← ht, ← hW] at b3
    have b2' : |nz t W z.2 (fun U => D ((z.1, U), (h, η))) +
        nn⁻¹ * σ ^ 2 * h ^ 3 * ((a * r) ^ 2 * (a / 3 - (A - b) / 2)) * src L z.1 z.2| ≤
        C₁ * σ ^ 2 * h ^ 3 * (h + |η|) := b2
    have key : av L (.kick a, r) N h η σ z - clK L a D ((z.1, (z.2 : E)), (h, η)) +
        nn⁻¹ * σ ^ 2 * h ^ 3 * ((κ + 12 * ((a * r) ^ 2 * (a / 3 - (A - b) / 2))) / 12) * src L z.1 z.2 =
        mkD t W z.2 e + (nz t W z.2 (fun U => D ((z.1, U), (h, η))) +
          nn⁻¹ * σ ^ 2 * h ^ 3 * ((a * r) ^ 2 * (a / 3 - (A - b) / 2)) * src L z.1 z.2) -
          K * (AvgNoise.mk t W z.2 (src L z.1) - src L z.1 z.2) := by
      have c1 : clK L a D ((z.1, (z.2 : E)), (h, η)) = D ((z.1, (KK W z.2 : E)), (h, η)) * jac W z.2 := by
        simp only [clK, ← hW, Ut_dir, Jt_dir]
      rw [eN, split, c1, nz, AvgStep.mk_eq, AvgStep.mk_eq, hK]
      ring
    rw [key]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2')) (?_ : _ ≤
      nn⁻¹ * σ ^ 2 * h ^ 3 * (|κ| / 12) * (C₂ * h))).trans ?_)
    · rw [abs_mul, hK, abs_mul, abs_of_nonneg (by positivity : 0 ≤ nn⁻¹ * σ ^ 2 * h ^ 3), abs_div,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
      gcongr
    · calc _ = (C * M + C₁) * σ ^ 2 * h ^ 3 * (h + |η|) + nn⁻¹ * (|κ| / 12) * C₂ * σ ^ 2 * h ^ 3 * h := by
            rw [hε]; ring
        _ ≤ (C * M + C₁) * σ ^ 2 * h ^ 3 * (h + |η|) + nn⁻¹ * (|κ| / 12) * C₂ * σ ^ 2 * h ^ 3 * (h + |η|) := by
            gcongr; linarith
        _ = _ := by ring

/-! ### Words -/

/-- The noise constant of a word that is entered with offset `Δ` (drift arc minus kick arc):
the sum of `12 ν² (λ/3 - Δ/2)` over the kicks. -/
noncomputable def kap (Δ : ℝ) : List (Sub × ℝ) → ℝ
  | [] => 0
  | (.drift a, _) :: l => kap (Δ + a) l
  | (.kick a, r) :: l => 12 * ((a * r) ^ 2 * (a / 3 - Δ / 2)) + kap (Δ - a) l

/-- The word with all arcs multiplied by `h`. -/
def sw (h : ℝ) (l : List (Sub × ℝ)) : List (Sub × ℝ) := l.map fun m => (scale h m.1, m.2)

/-- The sub-moves of a word. -/
def sub (l : List (Sub × ℝ)) : List Sub := l.map Prod.fst

theorem inv_word (hL : ContDiff ℝ 5 L) (hD : 2 ≤ Module.finrank ℝ E) : ∀ (l : List (Sub × ℝ))
    {D : (E × E) × (ℝ × ℝ) → ℝ} {N : ℝ → ℝ → ℝ → Phase E → ℝ} {κ A b : ℝ}, Inv L D N κ A b →
    ∃ D', Inv L D' (fun h η σ => dens (nn⁻¹ * (1 + η)) σ (scr L) (sw h l) (N h η σ)) (κ + kap (A - b) l)
      (A + dsum (sub l)) (b + ksum (sub l))
  | [], D, N, κ, A, b, H => ⟨D, by simpa [kap, sub, dsum, ksum, sw, dens] using H⟩
  | (.drift a, r) :: l, D, N, κ, A, b, H => by
    obtain ⟨D', h⟩ := inv_word hL hD l (inv_drift hL H a r)
    refine ⟨D', ?_⟩
    have e1 : A + a - b = A - b + a := by ring
    have e2 : A + a + dsum (sub l) = A + dsum (sub ((.drift a, r) :: l)) := by simp [sub, dsum]; ring
    have e3 : ksum (sub l) = ksum (sub ((.drift a, r) :: l)) := by simp [sub, ksum]
    rw [e1, e2, e3] at h
    exact h
  | (.kick a, r) :: l, D, N, κ, A, b, H => by
    obtain ⟨D', h⟩ := inv_word hL hD l (inv_kick hL hD H a r)
    refine ⟨D', ?_⟩
    have e1 : A - (b + a) = A - b - a := by ring
    have e2 : b + a + ksum (sub l) = b + ksum (sub ((.kick a, r) :: l)) := by simp [sub, ksum]; ring
    have e3 : dsum (sub l) = dsum (sub ((.kick a, r) :: l)) := by simp [sub, dsum]
    rw [e1, e2, e3, add_assoc] at h
    exact h

/-- The initial density `ρ₀ = π`, relative to `dx ⊗ Unif(S)`. -/
noncomputable def rho0 (L : E → ℝ) (z : Phase E) : ℝ := exp (-L z.1)

/-- **Noise source of a splitting step.** On compact sets the averaged density after the word `l` with step size
`h`, kicks multiplied by `1 + η`, is the clean density minus `c κ σ² h³ / 12 (u·s) π`, up to
`O(σ² h³ (h + |η|))`. -/
theorem word_noise (hL : ContDiff ℝ 5 L) (hD : 2 ≤ Module.finrank ℝ E) (l : List (Sub × ℝ)) (R Sg : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h η σ : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → |η| ≤ 1 → 0 ≤ σ → σ ≤ Sg →
      |dens (nn⁻¹ * (1 + η)) σ (scr L) (sw h l) (rho0 L) z - dens (nn⁻¹ * (1 + η)) 0 (scr L) (sw h l) (rho0 L) z +
        nn⁻¹ * σ ^ 2 * h ^ 3 * (kap 0 l / 12) * src L z.1 z.2| ≤ C * σ ^ 2 * h ^ 3 * (h + |η|) := by
  obtain ⟨D, H⟩ := inv_word hL hD l (inv_base hL)
  obtain ⟨C, C0, hC⟩ := H.near R Sg
  refine ⟨C, C0, fun z h η σ hz h0 h1 hη σ0 σ1 => ?_⟩
  have k1 := hC z h η σ hz h0 h1 hη σ0 σ1
  have k2 := hC z h η 0 hz h0 h1 hη le_rfl (σ0.trans σ1)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero] at k2
  have k3 := sub_eq_zero.mp (abs_nonpos_iff.mp k2)
  simp only [sub_zero, zero_add] at k1
  rw [← k3] at k1
  exact k1

/-! ### One DKD step -/

omit [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] in
theorem sw_dkd (h : ℝ) : sw h (dkd 1) = dkd h := by
  simp only [sw, dkd, DKD, List.map, scale]
  norm_num
  ring

omit [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] in
theorem kap_dkd : kap 0 (dkd 1) = 1 := by
  simp only [kap, dkd, DKD, List.map]; norm_num

/-- **`thm:averaged`(ii).** One averaged DKD step maps `ρ₀` to the image under the clean step minus
`c σ² h³ / 12 (u·s) π`, up to `O(σ² h⁴)`, uniformly on compact sets. `dkd_law` identifies the two densities with
the laws of the noisy step and of the clean step. -/
theorem dkd_noise (hL : ContDiff ℝ 5 L) (hD : 2 ≤ Module.finrank ℝ E) (R Sg : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h σ : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ σ → σ ≤ Sg →
      |dens nn⁻¹ σ (scr L) (dkd h) (rho0 L) z - dens nn⁻¹ 0 (scr L) (dkd h) (rho0 L) z +
        nn⁻¹ * σ ^ 2 * h ^ 3 / 12 * src L z.1 z.2| ≤ C * σ ^ 2 * h ^ 4 := by
  obtain ⟨C, C0, hC⟩ := word_noise hL hD (dkd 1) R Sg
  refine ⟨C, C0, fun z h σ hz h0 h1 σ0 σ1 => ?_⟩
  have k := hC z h 0 σ hz h0 h1 (by simp) σ0 σ1
  rw [kap_dkd, sw_dkd, add_zero, mul_one, abs_zero, add_zero] at k
  refine le_trans (le_of_eq ?_) (k.trans (le_of_eq (by ring)))
  congr 1; ring

/-! ### Score rescaling -/

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- The first-order change of the clean density when all kicks are multiplied by `1 + η`. -/
theorem fam_eta {D : (E × E) × (ℝ × ℝ) → ℝ} {A b : ℝ} (hF : Fam L D A b) (R : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ x (u : Dir E) (h η : ℝ), ‖x‖ ≤ R → |h| ≤ 1 → |η| ≤ 1 →
      |D ((x, (u : E)), (h, η)) - D ((x, (u : E)), (h, 0)) - h * (η * b * src L x u)| ≤ C * |η| * |h| ^ 2 := by
  let ρ : ((E × E) × ℝ) × ℝ → ℝ := fun q => D (q.1.1, (q.2, q.1.2))
  have hρ : ContDiff ℝ (2 + 2 : ℕ) ρ := by
    have h1 : ContDiff ℝ 4 fun q : ((E × E) × ℝ) × ℝ => (q.1.1, (q.2, q.1.2)) := by fun_prop
    exact_mod_cast hF.smooth.comp h1
  have c2 : ContDiff ℝ 2 (dh^[2] ρ) := by exact_mod_cast contDiff_iter (k := 2) 2 hρ
  have c1 : ContDiff ℝ (3 : ℕ) (dh^[1] ρ) := contDiff_iter (k := 3) 1 (by exact_mod_cast hρ)
  obtain ⟨C, C0, hC⟩ := line (k := 1) (F := dh^[2] ρ) (by exact_mod_cast c2.of_le (by norm_num)) (max R 1) 1
  refine ⟨C, C0, fun x u h η hx hh hη => ?_⟩
  have d1 : ‖(((0 : E × E), (1 : ℝ)), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have k := chain (V := ℝ) (T := 1) (M := C * |η|) 2
    (f := fun i h => (dh^[i] ρ) (((x, (u : E)), η), h) - (dh^[i] ρ) (((x, (u : E)), 0), h))
    (fun i hi t _ => by
      have di : Differentiable ℝ (dh^[i] ρ) := by
        interval_cases i
        · exact hρ.differentiable (by norm_num)
        · exact c1.differentiable (by norm_num)
      have := (hasDerivAt_dh di ((x, (u : E)), η) t).fun_sub (hasDerivAt_dh di ((x, (u : E)), 0) t)
      simpa only [Function.iterate_succ_apply'] using this) (fun t ht => by
      have := hC (((x, (u : E)), 0), t) (((0 : E × E), (1 : ℝ)), (0 : ℝ)) (by
        rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, norm_dir]
        exact max_le (max_le (max_le_max hx le_rfl) (by simp)) (ht.trans (le_max_right _ _))) η (by
        rw [d1, mul_one]; exact hη)
      rw [d1] at this
      rw [Real.norm_eq_abs]
      simpa [der_zero] using this) hh
  have e1 : ∀ η, dh ρ (((x, (u : E)), η), 0) = -(A - (1 + η) * b) * src L x u := fun η =>
    (hasDerivAt_dh (hρ.differentiable (by norm_num)) ((x, (u : E)), η) 0).unique (hF.der x u η)
  have e0 : ∀ η, ρ (((x, (u : E)), η), 0) = exp (-L x) := fun η => hF.zero x u η
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Function.iterate_zero, id_eq, Function.iterate_one,
    e0, e1, sub_self, smul_eq_mul, mul_zero, zero_add, pow_one, Nat.factorial, Nat.cast_one, div_one, mul_one,
    Real.norm_eq_abs] at k
  refine le_trans (le_of_eq ?_) k
  congr 1
  change _ = D ((x, (u : E)), (h, η)) - D ((x, (u : E)), (h, 0)) - _
  ring

/-- **`prop:detemper`(i).** Let the total kick arc of the step be `1`. If every noisy score is multiplied by `1 + η`
with `η = c κ σ² h² / 12`, the averaged density differs from the clean density of the step without rescaling by
`O(σ² h⁴)`, so the term of order `σ² h³` is gone. -/
theorem detemper (hL : ContDiff ℝ 5 L) (hD : 2 ≤ Module.finrank ℝ E) (l : List (Sub × ℝ)) (hl : ksum (sub l) = 1)
    (R Sg : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h η σ : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ σ → σ ≤ Sg →
      η = nn⁻¹ * kap 0 l * σ ^ 2 * h ^ 2 / 12 → |η| ≤ 1 →
      |dens (nn⁻¹ * (1 + η)) σ (scr L) (sw h l) (rho0 L) z - dens nn⁻¹ 0 (scr L) (sw h l) (rho0 L) z| ≤
        C * σ ^ 2 * h ^ 4 := by
  obtain ⟨D, H⟩ := inv_word hL hD l (inv_base hL)
  obtain ⟨C, C0, hC⟩ := H.near R Sg
  obtain ⟨C', C0', hC'⟩ := fam_eta H.fam R
  have cN : (0 : ℝ) ≤ nn⁻¹ := by positivity
  have cN1 : nn⁻¹ ≤ 1 := Nat.cast_inv_le_one _
  refine ⟨C * (1 + |kap 0 l| * Sg ^ 2) + C' * |kap 0 l|, by positivity, fun z h η σ hz h0 h1 σ0 σ1 he hη => ?_⟩
  have k1 := hC z h η σ hz h0 h1 hη σ0 σ1
  have k2 := hC z h 0 0 hz h0 h1 (by simp) le_rfl (σ0.trans σ1)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, mul_one] at k2
  have k3 := sub_eq_zero.mp (abs_nonpos_iff.mp k2)
  have k4 := hC' z.1 z.2 h η hz (by rwa [abs_of_nonneg h0]) hη
  rw [← k3, hl, zero_add] at k4
  simp only [sub_zero, zero_add] at k1
  have eb : |η| ≤ |kap 0 l| * (σ ^ 2 * h ^ 2) := by
    rw [he, show nn⁻¹ * kap 0 l * σ ^ 2 * h ^ 2 / 12 = nn⁻¹ * (kap 0 l * (σ ^ 2 * h ^ 2)) / 12 by ring, abs_div,
      abs_mul, abs_of_nonneg cN, abs_mul, abs_of_nonneg (by positivity : 0 ≤ σ ^ 2 * h ^ 2),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
    have : 0 ≤ |kap 0 l| * (σ ^ 2 * h ^ 2) := by positivity
    nlinarith
  have eb2 : |η| ≤ |kap 0 l| * Sg ^ 2 * h := eb.trans (by
    calc _ ≤ |kap 0 l| * (Sg ^ 2 * (h * 1)) := by
          have : h ^ 2 ≤ h * 1 := by nlinarith
          gcongr
      _ = _ := by ring)
  set K := kap 0 l
  have e : dens (nn⁻¹ * (1 + η)) σ (scr L) (sw h l) (rho0 L) z - dens nn⁻¹ 0 (scr L) (sw h l) (rho0 L) z =
      (dens (nn⁻¹ * (1 + η)) σ (scr L) (sw h l) (rho0 L) z - D ((z.1, (z.2 : E)), (h, η)) +
        nn⁻¹ * σ ^ 2 * h ^ 3 * (K / 12) * src L z.1 z.2) +
      (D ((z.1, (z.2 : E)), (h, η)) - dens nn⁻¹ 0 (scr L) (sw h l) (rho0 L) z -
        h * (η * 1 * src L z.1 z.2)) := by
    have : h * (η * 1 * src L z.1 z.2) = nn⁻¹ * σ ^ 2 * h ^ 3 * (K / 12) * src L z.1 z.2 := by rw [he]; ring
    rw [this]; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add k1 k4).trans ?_)
  rw [abs_of_nonneg h0]
  calc _ ≤ C * σ ^ 2 * h ^ 3 * (h + |K| * Sg ^ 2 * h) + C' * (|K| * (σ ^ 2 * h ^ 2)) * h ^ 2 := by gcongr
    _ = _ := by ring

end RTS.AvgSource
