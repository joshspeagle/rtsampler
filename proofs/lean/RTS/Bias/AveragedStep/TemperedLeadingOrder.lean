import RTS.Bias.AveragedStep.NoiseSource

/-!
# The tempered density is preserved to leading order (paper: `res:schemes`, `thm:averaged`(iii))

* `first_order`: for a start density `g(x)`, the averaged density after a word with drift arc `A` and kick arc `b` is
  `g + h (b (u·s) g - A u·∇g) + O(h²)`, uniformly on compact sets.
* `temper`: if the word has drift arc and kick arc `1`, the noisy step changes `ρ₀ (1 + η (L - m))`,
  `η = c κ σ² h² / 12`, by the same amount as the clean step changes `ρ₀`, up to `O(σ² h⁴)`.
-/

open Real MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgTemper

open Sampler AvgKick AvgTaylor AvgGauss AvgExpand AvgRay AvgMean AvgKickMean AvgNoise AvgStep AvgWord AvgSource
open ShadowThm FlowSteps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L : E → ℝ}

local notation "nn" => (cod E : ℝ)

/-- A smooth family that equals `g(x)` for `h = 0`, with the first derivative of a step with drift arc `A` and kick
arc `b`. -/
structure FamG (L g : E → ℝ) (D : (E × E) × (ℝ × ℝ) → ℝ) (A b : ℝ) : Prop where
  smooth : ContDiff ℝ 2 D
  zero : ∀ x (u : Dir E) η, D ((x, (u : E)), (0, η)) = g x
  der : ∀ x (u : Dir E) η, HasDerivAt (fun h => D ((x, (u : E)), (h, η)))
    ((1 + η) * b * ⟪scr L x, (u : E)⟫ * g x - A * fderiv ℝ g x u) 0

theorem famG_base {g : E → ℝ} (hg : ContDiff ℝ 2 g) : FamG L g (fun q => g q.1.1) 0 0 where
  smooth := hg.comp contDiff_fst.fst
  zero _ _ _ := rfl
  der x u η := by simpa using hasDerivAt_const (0 : ℝ) (g x)

theorem der_fst {g : E → ℝ} (hg : Differentiable ℝ g) {p : ℝ → E × E} {p' : E × E} (hp : HasDerivAt p p' 0) :
    HasDerivAt (fun h => g (p h).1) (fderiv ℝ g (p 0).1 p'.1) 0 :=
  (hg (p 0).1).hasFDerivAt.comp_hasDerivAt 0 hp.fst

theorem famG_drift {g : E → ℝ} (hg : ContDiff ℝ 2 g) {D : (E × E) × (ℝ × ℝ) → ℝ} {A b : ℝ} (hF : FamG L g D A b)
    (a : ℝ) : FamG L g (clD a D) (A + a) b where
  smooth := by
    have h1 : ContDiff ℝ 2 fun q : (E × E) × (ℝ × ℝ) => ((q.1.1 - (q.2.1 * a) • q.1.2, q.1.2), q.2) := by fun_prop
    exact hF.smooth.comp h1
  zero x u η := by simp [clD, hF.zero]
  der x u η := by
    have hp : HasDerivAt (fun h : ℝ => (x - (h * a) • (u : E), (u : E))) (-(a • (u : E)), (0 : E)) 0 := by
      have h1 : HasDerivAt (fun h : ℝ => (h * a) • (u : E)) ((1 * a) • (u : E)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).mul_const a).smul_const _
      have h2 := (h1.const_sub x).prodMk (hasDerivAt_const (0 : ℝ) (u : E))
      simpa using h2
    have hq := der_fst (hg.differentiable (by norm_num)) hp
    have k := der_curve (hF.smooth.differentiable (by norm_num)) hp (η := η)
      (f := fun h => g (x - (h * a) • (u : E))) (fun h => hF.zero _ u η) hq
      (d := (1 + η) * b * ⟪scr L x, (u : E)⟫ * g x - A * fderiv ℝ g x u) (by simpa using hF.der x u η)
    refine k.congr_deriv ?_
    simp only [zero_mul, zero_smul, sub_zero, _root_.map_neg, _root_.map_smul, smul_eq_mul]
    ring

theorem famG_kick (hL : ContDiff ℝ 5 L) (hD : 2 ≤ Module.finrank ℝ E) {g : E → ℝ} {D : (E × E) × (ℝ × ℝ) → ℝ}
    {A b : ℝ} (hF : FamG L g D A b) (a : ℝ) : FamG L g (clK L a D) A (b + a) where
  smooth := by
    have w := (cd_fw hL a).of_le (show (2 : WithTop ℕ∞) ≤ 4 by norm_num)
    have h1 := cd_Ut w (contDiff_fst.snd : ContDiff ℝ 2 fun q : (E × E) × (ℝ × ℝ) => q.1.2)
    have h2 := cd_Jt w (contDiff_fst.snd : ContDiff ℝ 2 fun q : (E × E) × (ℝ × ℝ) => q.1.2)
    have h3 : ContDiff ℝ 2 fun q : (E × E) × (ℝ × ℝ) => q.1.1 := contDiff_fst.fst
    exact (hF.smooth.comp ((h3.prodMk h1).prodMk contDiff_snd)).mul h2
  zero x u η := by simp [clK, fw_zero, Ut_dir, Jt_dir, KK_zero, jac_zero, hF.zero]
  der x u η := by
    set w := -(a * (nn⁻¹ * (1 + η))) • scr L x with hw
    have ew : ∀ h, fw L a x h η = h • w := fun h => by rw [fw, hw, smul_smul]; congr 1; ring
    have h1 := (hasDerivAt_KK w u 0)
    have hp : HasDerivAt (fun h : ℝ => (x, (KK (h • w) u : E))) ((0 : E), _) 0 := (hasDerivAt_const (0 : ℝ) x).prodMk h1
    have k := der_curve (hF.smooth.differentiable (by norm_num)) hp (η := η)
      (f := fun h => g x) (fun h => hF.zero x _ η) (hasDerivAt_const _ _)
      (d := (1 + η) * b * ⟪scr L x, (u : E)⟫ * g x - A * fderiv ℝ g x u) (by simpa [KK_zero] using hF.der x u η)
    have j := d_jac w u 0
    have kj := k.mul j
    have e : (fun h => clK L a D ((x, (u : E)), (h, η))) =
        (fun h => D ((x, (KK (h • w) u : E)), (h, η))) * fun h => jac (h • w) u := by
      funext h
      simp only [clK, ew, Ut_dir, Jt_dir, Pi.mul_apply]
    rw [e]
    refine kj.congr_deriv ?_
    have n1 : nn * nn⁻¹ = 1 := mul_inv_cancel₀ (cod_ne hD)
    simp only [zero_smul, jac_zero, KK_zero, hF.zero, sr0]
    rw [hw, real_inner_smul_right, real_inner_comm (scr L x) (u : E)]
    linear_combination (a * (1 + η) * ⟪scr L x, (u : E)⟫ * g x) * n1

/-! ### Signed densities -/

variable [MeasurableSpace E] [BorelSpace E]

/-- Measurable functions that are bounded over bounded sets of positions. -/
structure Bd (ρ : Phase E → ℝ) : Prop where
  meas : Measurable ρ
  bdd : ∀ R : ℝ, ∃ B : ℝ, ∀ z : Phase E, ‖z.1‖ ≤ R → |ρ z| ≤ B

theorem bd_trf (c σ : ℝ) {s : E → E} (hs : Continuous s) (m : Sub × ℝ) {ρ : Phase E → ℝ} (h : Bd ρ) :
    Bd (trf c σ s m ρ) := by
  refine ⟨measurable_trf c σ hs.measurable m h.meas, ?_⟩
  obtain ⟨⟨a⟩ | ⟨a⟩, r⟩ := m
  · intro R
    obtain ⟨B, hB⟩ := h.bdd (R + |a|)
    refine ⟨B, fun z hz => ?_⟩
    rw [trf_drift]
    refine hB _ ((norm_sub_le _ _).trans ?_)
    rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs]
    linarith
  · intro R
    obtain ⟨B, hB⟩ := h.bdd R
    obtain ⟨S, S0, hS⟩ := bdd_field hs R
    refine ⟨B * exp (nn * (|a * c| * S)) * em E |a * c * (σ * r)|, fun z hz => ?_⟩
    rw [trf_kick]
    refine mkD_le le_rfl ?_ z.2 fun v => hB (z.1, v) hz
    rw [norm_smul, norm_neg, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hS _ hz) (abs_nonneg _)

theorem Bd.lin {ρ₁ ρ₂ : Phase E → ℝ} (h1 : Bd ρ₁) (h2 : Bd ρ₂) (k : ℝ) : Bd fun z => ρ₁ z + k * ρ₂ z where
  meas := h1.meas.add (h2.meas.const_mul k)
  bdd R := by
    obtain ⟨B1, hB1⟩ := h1.bdd R
    obtain ⟨B2, hB2⟩ := h2.bdd R
    refine ⟨B1 + |k| * B2, fun z hz => (abs_add_le _ _).trans (add_le_add (hB1 z hz) ?_)⟩
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB2 z hz) (abs_nonneg k)

theorem mkD_lin (t : ℝ) (W : E) (u : Dir E) {f g : Dir E → ℝ} (k : ℝ) (hf : Measurable f) (hg : Measurable g)
    {B1 B2 : ℝ} (bf : ∀ v, |f v| ≤ B1) (bg : ∀ v, |g v| ≤ B2) :
    mkD t W u (fun v => f v + k * g v) = mkD t W u f + k * mkD t W u g := by
  have i1 := integrable_mkD t W u hf bf
  have i2 := (integrable_mkD t W u hg bg).const_mul k
  rw [mkD, mkD, mkD, ← integral_const_mul, ← integral_add i1 i2]
  exact integral_congr_ae (.of_forall fun ζ => by simp only []; ring)

theorem trf_lin (c σ : ℝ) (s : E → E) (m : Sub × ℝ) {ρ₁ ρ₂ : Phase E → ℝ} (h1 : Bd ρ₁) (h2 : Bd ρ₂) (k : ℝ) :
    trf c σ s m (fun z => ρ₁ z + k * ρ₂ z) = fun z => trf c σ s m ρ₁ z + k * trf c σ s m ρ₂ z := by
  obtain ⟨⟨a⟩ | ⟨a⟩, r⟩ := m
  · rfl
  · funext z
    obtain ⟨B1, hB1⟩ := h1.bdd ‖z.1‖
    obtain ⟨B2, hB2⟩ := h2.bdd ‖z.1‖
    simp only [trf_kick]
    exact mkD_lin _ _ _ k (h1.meas.comp measurable_prodMk_left) (h2.meas.comp measurable_prodMk_left)
      (fun v => hB1 (z.1, v) le_rfl) fun v => hB2 (z.1, v) le_rfl

theorem dens_lin (c σ : ℝ) {s : E → E} (hs : Continuous s) (k : ℝ) : ∀ (l : List (Sub × ℝ)) {ρ₁ ρ₂ : Phase E → ℝ},
    Bd ρ₁ → Bd ρ₂ → dens c σ s l (fun z => ρ₁ z + k * ρ₂ z) = fun z => dens c σ s l ρ₁ z + k * dens c σ s l ρ₂ z
  | [], _, _, _, _ => rfl
  | m :: l, ρ₁, ρ₂, h1, h2 => by
    have := dens_lin c σ hs k l (bd_trf c σ hs m h1) (bd_trf c σ hs m h2)
    change dens c σ s l (trf c σ s m fun z => ρ₁ z + k * ρ₂ z) = _
    rw [trf_lin c σ s m h1 h2 k, this]
    rfl

/-! ### A crude bound for the noise -/

/-- The averaged densities differ from the clean family by `O(σ² h²)` on bounded sets. -/
structure Near (L g : E → ℝ) (D : (E × E) × (ℝ × ℝ) → ℝ) (N : ℝ → ℝ → Phase E → ℝ) (A b : ℝ) : Prop where
  fam : FamG L g D A b
  bd : ∀ h σ, Bd (N h σ)
  near : ∀ R Sg, ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h σ : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ σ → σ ≤ Sg →
    |N h σ z - D ((z.1, (z.2 : E)), (h, 0))| ≤ C * σ ^ 2 * h ^ 2

theorem near_drift (hL : ContDiff ℝ 5 L) {g : E → ℝ} (hg : ContDiff ℝ 2 g) {D : (E × E) × (ℝ × ℝ) → ℝ}
    {N : ℝ → ℝ → Phase E → ℝ} {A b : ℝ} (H : Near L g D N A b) (a r : ℝ) :
    Near L g (clD a D) (fun h σ => trf nn⁻¹ σ (scr L) (scale h (.drift a), r) (N h σ)) (A + a) b where
  fam := famG_drift hg H.fam a
  bd h σ := bd_trf _ _ (cd_scr hL).continuous _ (H.bd h σ)
  near R Sg := by
    obtain ⟨C, C0, hC⟩ := H.near (R + |a|) Sg
    refine ⟨C, C0, fun z h σ hz h0 h1 σ0 σ1 => ?_⟩
    have hz' : ‖z.1 - (h * a) • (z.2 : E)‖ ≤ R + |a| := by
      refine (norm_sub_le _ _).trans (add_le_add hz ?_)
      rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_left (abs_nonneg a) h1
    exact hC (z.1 - (h * a) • (z.2 : E), z.2) h σ hz' h0 h1 σ0 σ1

theorem near_kick (hL : ContDiff ℝ 5 L) (hD : 2 ≤ Module.finrank ℝ E) {g : E → ℝ} {D : (E × E) × (ℝ × ℝ) → ℝ}
    {N : ℝ → ℝ → Phase E → ℝ} {A b : ℝ} (H : Near L g D N A b) (a r : ℝ) :
    Near L g (clK L a D) (fun h σ => trf nn⁻¹ σ (scr L) (scale h (.kick a), r) (N h σ)) A (b + a) where
  fam := famG_kick hL hD H.fam a
  bd h σ := bd_trf _ _ (cd_scr hL).continuous _ (H.bd h σ)
  near R Sg := by
    obtain ⟨C, C0, hC⟩ := H.near R Sg
    obtain ⟨S, S0, hS⟩ := bdd_field (cd_scr hL).continuous R
    have cN : (0 : ℝ) ≤ nn⁻¹ := by positivity
    have cN1 : nn⁻¹ ≤ 1 := Nat.cast_inv_le_one _
    set T := |a| * (|Sg| * |r| + S) with hT
    have T0 : 0 ≤ T := by positivity
    have hF : ContDiff ℝ 2 fun q : (E × ℝ) × E => D ((q.1.1, q.2), (q.1.2, 0)) := by
      have h1 : ContDiff ℝ 2 fun q : (E × ℝ) × E => ((q.1.1, q.2), (q.1.2, (0 : ℝ))) := by fun_prop
      exact H.fam.smooth.comp h1
    obtain ⟨C₁, C10, h1⟩ := nz_small (P := E × ℝ) hF (max R 1) T T
    set M := exp (nn * T) * em E T with hM
    have M0 : 0 ≤ M := mul_nonneg (exp_pos _).le (em_nonneg T)
    refine ⟨C * M + C₁ * (|a| * |r|) ^ 2, by positivity, fun z h σ hz h0 hh σ0 σ1 => ?_⟩
    set t := h * a * nn⁻¹ * (σ * r) with ht
    set W := fw L a z.1 h 0 with hW
    have eW : W = -(h * a * nn⁻¹) • scr L z.1 := by rw [hW, fw, add_zero, mul_one]
    have wb : ‖W‖ ≤ T := by
      rw [eW, norm_smul, norm_neg, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg cN]
      calc _ ≤ 1 * |a| * 1 * S := by gcongr; exact hS _ hz
        _ ≤ T := by rw [hT]; nlinarith [mul_nonneg (abs_nonneg a) (mul_nonneg (abs_nonneg Sg) (abs_nonneg r))]
    have t2 : |t| ≤ |a| * |r| * (σ * h) := by
      rw [ht, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg cN, abs_of_nonneg σ0]
      calc _ ≤ h * |a| * 1 * (σ * |r|) := by gcongr
        _ = _ := by ring
    have tb : |t| ≤ T := by
      refine t2.trans ?_
      have : σ * h ≤ |Sg| * 1 := by gcongr; exact σ1.trans (le_abs_self Sg)
      calc _ ≤ |a| * |r| * (|Sg| * 1) := by gcongr
        _ ≤ T := by rw [hT]; nlinarith [mul_nonneg (abs_nonneg a) S0]
    let d : Dir E → ℝ := fun v => D ((z.1, (v : E)), (h, 0))
    let e : Dir E → ℝ := fun v => N h σ (z.1, v) - d v
    have cd : Continuous fun U : E => D ((z.1, U), (h, 0)) := H.fam.smooth.continuous.comp (by fun_prop)
    have md : Measurable d := cd.measurable.comp measurable_subtype_coe
    have me : Measurable e := ((H.bd h σ).meas.comp measurable_prodMk_left).sub md
    have be : ∀ v, |e v| ≤ C * σ ^ 2 * h ^ 2 := fun v => hC (z.1, v) h σ hz h0 hh σ0 σ1
    obtain ⟨B1, B10, hB1⟩ := sphere_bound cd
    have split := mkD_lin t W z.2 1 me md be hB1
    have eN : trf nn⁻¹ σ (scr L) (scale h (.kick a), r) (N h σ) z = mkD t W z.2 fun v => e v + 1 * d v := by
      have : trf nn⁻¹ σ (scr L) (scale h (.kick a), r) (N h σ) z = mkD t W z.2 fun v => N h σ (z.1, v) := by
        rw [eW]; rfl
      rw [this]; congr 1; funext v; simp only [e]; ring
    have b1 : |mkD t W z.2 e| ≤ C * σ ^ 2 * h ^ 2 * M := by
      have := mkD_le tb wb z.2 be
      rwa [mul_assoc] at this
    have b2 := h1 (z.1, h) (by
      rw [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg h0]; exact max_le_max hz hh) z.2 W |t| wb (abs_nonneg t) tb
    rw [nz_abs, sq_abs] at b2
    have key : trf nn⁻¹ σ (scr L) (scale h (.kick a), r) (N h σ) z - clK L a D ((z.1, (z.2 : E)), (h, 0)) =
        mkD t W z.2 e + nz t W z.2 fun U => D ((z.1, U), (h, 0)) := by
      have c1 : clK L a D ((z.1, (z.2 : E)), (h, 0)) = D ((z.1, (KK W z.2 : E)), (h, 0)) * jac W z.2 := by
        simp only [clK, ← hW, Ut_dir, Jt_dir]
      rw [eN, split, c1, nz, AvgStep.mk_eq]
      ring
    rw [key]
    refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
    have t3 : t ^ 2 ≤ (|a| * |r| * (σ * h)) ^ 2 := by rw [← sq_abs]; gcongr
    calc _ ≤ C * σ ^ 2 * h ^ 2 * M + C₁ * (|a| * |r| * (σ * h)) ^ 2 := by gcongr
      _ = _ := by ring

theorem near_word (hL : ContDiff ℝ 5 L) (hD : 2 ≤ Module.finrank ℝ E) {g : E → ℝ} (hg : ContDiff ℝ 2 g) :
    ∀ (l : List (Sub × ℝ)) {D : (E × E) × (ℝ × ℝ) → ℝ} {N : ℝ → ℝ → Phase E → ℝ} {A b : ℝ}, Near L g D N A b →
    ∃ D', Near L g D' (fun h σ => dens nn⁻¹ σ (scr L) (sw h l) (N h σ)) (A + dsum (sub l)) (b + ksum (sub l))
  | [], D, N, A, b, H => ⟨D, by simpa [sub, dsum, ksum, sw, dens] using H⟩
  | (.drift a, r) :: l, D, N, A, b, H => by
    obtain ⟨D', h⟩ := near_word hL hD hg l (near_drift hL hg H a r)
    refine ⟨D', ?_⟩
    have e2 : A + a + dsum (sub l) = A + dsum (sub ((.drift a, r) :: l)) := by simp [sub, dsum]; ring
    have e3 : ksum (sub l) = ksum (sub ((.drift a, r) :: l)) := by simp [sub, ksum]
    rw [e2, e3] at h
    exact h
  | (.kick a, r) :: l, D, N, A, b, H => by
    obtain ⟨D', h⟩ := near_word hL hD hg l (near_kick hL hD H a r)
    refine ⟨D', ?_⟩
    have e2 : b + a + ksum (sub l) = b + ksum (sub ((.kick a, r) :: l)) := by simp [sub, ksum]; ring
    have e3 : dsum (sub l) = dsum (sub ((.kick a, r) :: l)) := by simp [sub, dsum]
    rw [e2, e3] at h
    exact h

theorem bd_pos {g : E → ℝ} (hg : Continuous g) : Bd fun z : Phase E => g z.1 where
  meas := hg.measurable.comp measurable_fst
  bdd R := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hg.continuousOn
    exact ⟨B, fun z hz => hB z.1 (by simpa using hz)⟩

/-- **First-order expansion of a word.** For a start density `g(x)` of class `C²` the averaged density is
`g + h (b (u·s) g - A u·∇g) + O((1 + σ²) h²)`, with drift arc `A` and kick arc `b`. -/
theorem first_order (hL : ContDiff ℝ 5 L) (hD : 2 ≤ Module.finrank ℝ E) {g : E → ℝ} (hg : ContDiff ℝ 2 g)
    (l : List (Sub × ℝ)) (R Sg : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h σ : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ σ →
      σ ≤ Sg → |dens nn⁻¹ σ (scr L) (sw h l) (fun z => g z.1) z - g z.1 -
        h * (ksum (sub l) * ⟪scr L z.1, (z.2 : E)⟫ * g z.1 - dsum (sub l) * fderiv ℝ g z.1 z.2)| ≤ C * h ^ 2 := by
  obtain ⟨D, H⟩ := near_word hL hD hg l (D := fun q => g q.1.1) (N := fun _ _ z => g z.1) (A := 0) (b := 0)
    ⟨famG_base hg, fun _ _ => bd_pos hg.continuous, fun R Sg => ⟨0, le_rfl, fun z h σ _ _ _ _ _ => by simp⟩⟩
  obtain ⟨C, C0, hC⟩ := H.near R Sg
  have hD2 : ContDiff ℝ (2 : ℕ) D := by exact_mod_cast H.fam.smooth
  obtain ⟨C', C0', hC'⟩ := line hD2 (max R 1) 1
  refine ⟨C * Sg ^ 2 + C', by positivity, fun z h σ hz h0 h1 σ0 σ1 => ?_⟩
  have d1 : ‖((0 : E × E), ((1 : ℝ), (0 : ℝ)))‖ = 1 := by simp [Prod.norm_def]
  have k1 := hC z h σ hz h0 h1 σ0 σ1
  have k2 := hC' ((z.1, (z.2 : E)), (0, 0)) ((0 : E × E), ((1 : ℝ), (0 : ℝ))) (by
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, norm_dir]
    exact max_le (max_le_max hz le_rfl) (by simp)) h (by rw [d1, mul_one, abs_of_nonneg h0]; exact h1)
  have e1 : der D 1 ((z.1, (z.2 : E)), (0, 0)) ((0 : E × E), ((1 : ℝ), (0 : ℝ))) =
      ksum (sub l) * ⟪scr L z.1, (z.2 : E)⟫ * g z.1 - dsum (sub l) * fderiv ℝ g z.1 z.2 := by
    have a := hasDerivAt_der hD2 (i := 0) (by norm_num) ((z.1, (z.2 : E)), ((0 : ℝ), (0 : ℝ)))
      ((0 : E × E), ((1 : ℝ), (0 : ℝ))) 0
    have b := H.fam.der z.1 z.2 0
    simp only [der_zero, zero_smul, add_zero, zero_add, one_mul] at a b
    refine HasDerivAt.unique ?_ b
    simpa using a
  rw [Finset.sum_range_succ, Finset.sum_range_one, e1, d1, der_zero, H.fam.zero, abs_of_nonneg h0] at k2
  simp only [pow_zero, Nat.factorial, Nat.cast_one, div_one, one_mul, pow_one, mul_one, Prod.smul_mk, smul_zero,
    smul_eq_mul, Prod.mk_add_mk, add_zero, zero_add, mul_zero] at k2
  have e : dens nn⁻¹ σ (scr L) (sw h l) (fun z => g z.1) z - g z.1 -
        h * (ksum (sub l) * ⟪scr L z.1, (z.2 : E)⟫ * g z.1 - dsum (sub l) * fderiv ℝ g z.1 z.2) =
      (dens nn⁻¹ σ (scr L) (sw h l) (fun z => g z.1) z - D ((z.1, (z.2 : E)), (h, 0))) +
        (D ((z.1, (z.2 : E)), (h, 0)) - (g z.1 +
          h * (ksum (sub l) * ⟪scr L z.1, (z.2 : E)⟫ * g z.1 - dsum (sub l) * fderiv ℝ g z.1 z.2))) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add k1 k2).trans ?_)
  calc _ ≤ C * Sg ^ 2 * h ^ 2 + C' * h ^ 2 := by gcongr
    _ = _ := by ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- For `g = e^{-L} (L - m)` the first-order change over equal drift arc and kick arc is the noise source. -/
theorem src_of (hL : Differentiable ℝ L) (m : ℝ) (x u : E) :
    ⟪scr L x, u⟫ * (exp (-L x) * (L x - m)) - fderiv ℝ (fun x => exp (-L x) * (L x - m)) x u = src L x u := by
  have h1 := (hL x).hasFDerivAt
  have h2 : HasFDerivAt (fun x => exp (-L x) * (L x - m)) _ x := h1.fun_neg.exp.mul (h1.sub_const m)
  have h3 : fderiv ℝ L x u = -⟪scr L x, u⟫ := by
    rw [(hL x).hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply, scr, inner_neg_left, neg_neg]
  rw [h2.fderiv, src]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, smul_eq_mul, h3]
  ring

/-- **The tempered density is preserved to leading order** (`res:schemes`, `thm:averaged`(iii)). Let the word `l` have
drift arc and kick arc `T ≠ 0`, and let `η = c κ σ² h² / (12 T)`. On compact sets the averaged density changes
`ρ₀ (1 + η (L - m))` by the same amount as the clean density changes `ρ₀`, up to `O(σ² h⁴)`. -/
theorem temper (hL : ContDiff ℝ 5 L) (hD : 2 ≤ Module.finrank ℝ E) (l : List (Sub × ℝ)) {T : ℝ} (hT : T ≠ 0)
    (h1 : dsum (sub l) = T) (h2 : ksum (sub l) = T) (m R Sg : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h σ η : ℝ),
      ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ σ → σ ≤ Sg → η = nn⁻¹ * kap 0 l * σ ^ 2 * h ^ 2 / (12 * T) →
      |(dens nn⁻¹ σ (scr L) (sw h l) (fun z => rho0 L z * (1 + η * (L z.1 - m))) z - rho0 L z * (1 + η * (L z.1 - m))) -
        (dens nn⁻¹ 0 (scr L) (sw h l) (rho0 L) z - rho0 L z)| ≤ C * σ ^ 2 * h ^ 4 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, C0, hC⟩ := word_noise hL hD l R Sg
  have L2 : ContDiff ℝ 2 L := hL.of_le (by norm_num)
  have dL : Differentiable ℝ L := hL.differentiable (by norm_num)
  let g : E → ℝ := fun x => exp (-L x) * (L x - m)
  have hg : ContDiff ℝ 2 g := L2.neg.exp.mul (L2.sub contDiff_const)
  obtain ⟨C', C0', hC'⟩ := first_order hL hD hg l R Sg
  have cN : (0 : ℝ) ≤ nn⁻¹ := by positivity
  have cN1 : nn⁻¹ ≤ 1 := Nat.cast_inv_le_one _
  refine ⟨C + |kap 0 l / (12 * T)| * C', by positivity, fun z h σ η hz h0 hh σ0 σ1 he => ?_⟩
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
  have e4 : η * (h * (T * src L z.1 z.2)) = nn⁻¹ * σ ^ 2 * h ^ 3 * (kap 0 l / 12) * src L z.1 z.2 := by
    rw [he]; field_simp
  have e5 : dens nn⁻¹ σ (scr L) (sw h l) (rho0 L) z + η * dens nn⁻¹ σ (scr L) (sw h l) (fun z => g z.1) z -
      rho0 L z * (1 + η * (L z.1 - m)) - (dens nn⁻¹ 0 (scr L) (sw h l) (rho0 L) z - rho0 L z) =
      (dens nn⁻¹ σ (scr L) (sw h l) (rho0 L) z - dens nn⁻¹ 0 (scr L) (sw h l) (rho0 L) z +
        nn⁻¹ * σ ^ 2 * h ^ 3 * (kap 0 l / 12) * src L z.1 z.2) +
      η * (dens nn⁻¹ σ (scr L) (sw h l) (fun z => g z.1) z - g z.1 - h * (T * src L z.1 z.2)) := by
    rw [mul_sub η (_ - _), e4]; simp only [rho0, g]; ring
  rw [e5]
  have b1 : |η| ≤ |kap 0 l / (12 * T)| * (σ ^ 2 * h ^ 2) := by
    rw [he, show nn⁻¹ * kap 0 l * σ ^ 2 * h ^ 2 / (12 * T) = nn⁻¹ * (kap 0 l / (12 * T) * (σ ^ 2 * h ^ 2)) by ring,
      abs_mul, abs_of_nonneg cN, abs_mul, abs_of_nonneg (by positivity : 0 ≤ σ ^ 2 * h ^ 2)]
    exact mul_le_of_le_one_left (by positivity) cN1
  refine (abs_add_le _ _).trans ((add_le_add k1 ((abs_mul _ _).le.trans (mul_le_mul b1 k2 (abs_nonneg _)
    (by positivity)))).trans (le_of_eq ?_))
  ring

end RTS.AvgTemper
