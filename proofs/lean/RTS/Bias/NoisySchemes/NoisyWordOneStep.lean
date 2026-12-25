import RTS.Bias.NoisySchemes.MergedKicks
import RTS.Bias.NoisyChain.NoisyStepThirdOrder

/-!
# The change of the mean weight by one step to third order (paper: `prop:noisy-scheme`)

The step `j` after a kick of arc `p` that was left by the step before changes the mean weight by `h³ (-Fc + (c σ² / 12) (κ_j
+ 6 p² α_j) s·u) + o(h³)`, uniformly on bounded sets and for `σ ≤ σ̄` (`dg_local`), and by `O(h³ e^{B|x|})` for all starts
(`dg_grow`). The noise term is `AvgSource.word_noise`, read backwards in time (`link`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.NmixLocal

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasDrift
    MixtWord
  MixtLimit NmixWord NmixGrow NmixMerge AvgKick AvgExpand AvgSource AvgSchemes BiasGauss GapWord
open BiasExp (Gr gr_one)
open AvgStep (dens trf mkD trf_drift trf_kick)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- The sub-moves with the noise factor one. -/
def rat (l : List Sub) : List (Sub × ℝ) := l.map fun s => (s, 1)

theorem rat_append (l l' : List Sub) : rat (l ++ l') = rat l ++ rat l' := by simp [rat]

theorem sub_rat (l : List Sub) : sub (rat l) = l := by simp [sub, rat, List.map_map, Function.comp_def]

theorem ad_scale {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) {l : List Sub} (hl : ∀ s ∈ l, karc [s] ≤ 1) :
    Ad (darc l + karc l) (l.map (scale t)) := (ad_self hl).scale t0 t1

/-- The averaged density after the reversed word, at the reversed velocity, is `e^{-L}` times the mean weight of the word. -/
theorem link (h : Tame L m b M Γ γ) (σ : ℝ) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (l : List Sub) (hl : ∀ s ∈ l, karc [s] ≤ 1)
    (z : Phase E) :
    dens nn⁻¹ σ (scr L) (sw t (rat l.reverse)) (rho0 L) (Sampler.flip z) = exp (-L z.1) * Ew L σ (l.map (scale t)) (fun _ => 1)
        z := by
  induction l generalizing z with
  | nil => simp [rat, sw, dens, rho0, Ew_nil, Sampler.flip]
  | cons s l ih =>
    have hl' : ∀ s' ∈ l, karc [s'] ≤ 1 := fun s' hs' => hl s' (by simp [hs'])
    have ih := ih hl'
    have a := ad_scale t0 t1 hl
    obtain ⟨x, u⟩ := z
    have e : sw t (rat (s :: l).reverse) = sw t (rat l.reverse) ++ [(scale t s, 1)] := by simp [rat, sw]
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = dens nn⁻¹ σ (scr L) (sw t (rat l.reverse)) (rho0 L) := ⟨_, rfl⟩
    have e2 : dens nn⁻¹ σ (scr L) (sw t (rat (s :: l).reverse)) (rho0 L) = trf nn⁻¹ σ (scr L) (scale t s, 1) ρ := by
      rw [e, dens, List.foldl_append, hρ]; rfl
    rw [← hρ] at ih
    rw [e2, List.map_cons, Ew_cons h σ a gr_one]
    have eu : ((-u : Dir E) : E) = -(u : E) := rfl
    cases s with
    | drift r =>
      have e3 : trf nn⁻¹ σ (scr L) (scale t (.drift r), 1) ρ (Sampler.flip (x, u)) = ρ
          (Sampler.flip (x + (t * r) • (u : E), u)) := by
        rw [show scale t (.drift r) = .drift (t * r) from rfl, trf_drift]
        simp only [Sampler.flip, eu]
        congr 2; module
      have e4 : ∀ ζ : E, exp (-wm L σ (scale t (.drift r)) ζ (x, u)) * Ew L σ (l.map (scale t)) (fun _ => 1)
          (am L σ (scale t (.drift r)) ζ (x, u)) =
          exp (L x - L (x + (t * r) • (u : E))) * Ew L σ (l.map (scale t)) (fun _ => 1) (x + (t * r) • (u : E), u) :=
              fun ζ => by
        have : am L σ (.drift (t * r)) ζ (x, u) = (x + (t * r) • (u : E), u) := rfl
        simp only [scale, wm, this, lz, mul_zero, add_zero, neg_sub]
      simp only [e4]
      rw [integral_const, probReal_univ, one_smul, e3, ih, ← mul_assoc, ← exp_add]
      congr 2; ring
    | kick r =>
      have f1 := AvgGauss.integral_neg fun ζ : E => exp (-wm L σ (scale t (.kick r)) ζ (x, u)) *
        Ew L σ (l.map (scale t)) (fun _ => 1) (am L σ (scale t (.kick r)) ζ (x, u))
      rw [← f1, ← integral_const_mul]
      rw [show (scale t (.kick r), (1 : ℝ)) = (.kick (t * r), 1) from rfl, trf_kick]
      simp only [mkD, Sampler.flip]
      refine integral_congr_ae (.of_forall fun ζ => ?_)
      have ew : -(t * r * nn⁻¹) • scr L x + (t * r * nn⁻¹ * (σ * 1)) • ζ = -((t * r) • nf L σ (-ζ) x) := by
        simp only [nf]; module
      have e5 : am L σ (scale t (.kick r)) (-ζ) (x, u) = (x, KK ((t * r) • nf L σ (-ζ) x) u) := rfl
      have e6 : wm L σ (scale t (.kick r)) (-ζ) (x, u) = nn * log (ZK ((t * r) • nf L σ (-ζ) x) u) := by
        simp [wm, am, act, lz, scale]
      have e7 := ih (x, KK ((t * r) • nf L σ (-ζ) x) u)
      simp only [Sampler.flip] at e7
      dsimp only
      rw [ew, BiasOne.KK_flip, jac, BiasOne.ZK_flip, e5, e6, e7]
      ring

/-- **The noise share of the mean weight of a word** on bounded sets. -/
theorem noise_local (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (l : List Sub) (hl : ∀ s ∈ l, karc [s] ≤ 1) (R : ℝ)
    {Sg : ℝ}
    (Sg0 : 0 ≤ Sg) : ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ z : Phase E, ‖z.1‖ ≤ R →
      |Ew L σ (l.map (scale t)) (fun _ => 1) z - Ew L 0 (l.map (scale t)) (fun _ => 1) z -
        t ^ 3 * (nn⁻¹ * σ ^ 2 / 12 * kap 0 (rat l.reverse) * sg L z)| ≤ C * t ^ 4 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hL : ContDiff ℝ 5 L := h.smooth.of_le (by norm_num)
  obtain ⟨C, C0, hC⟩ := word_noise hL hD (rat l.reverse) R Sg
  obtain ⟨P, P0, hP⟩ := BiasOne.exp_L_bdd h R
  refine ⟨P * (C * Sg ^ 2), by positivity, fun t t0 t1 σ σ0 σ1 z hz => ?_⟩
  have k := hC (Sampler.flip z) t 0 σ hz t0 t1 (by simp) σ0 σ1
  rw [add_zero, mul_one, link h σ t0 t1 l hl z, link h 0 t0 t1 l hl z] at k
  have es : AvgWord.src L (Sampler.flip z).1 (Sampler.flip z).2 = -(sg L z * exp (-L z.1)) := by
    change ⟪scr L z.1, ((-z.2 : Dir E) : E)⟫ * exp (-L z.1) = _
    rw [show ((-z.2 : Dir E) : E) = -(z.2 : E) from rfl, inner_neg_right, sg]; ring
  rw [es, abs_zero, add_zero] at k
  obtain ⟨X, hX⟩ : ∃ X, X = Ew L σ (l.map (scale t)) (fun _ => 1) z - Ew L 0 (l.map (scale t)) (fun _ => 1) z -
        t ^ 3 * (nn⁻¹ * σ ^ 2 / 12 * kap 0 (rat l.reverse) * sg L z) := ⟨_, rfl⟩
  have e : exp (-L z.1) * X = exp (-L z.1) * Ew L σ (l.map (scale t)) (fun _ => 1) z - exp (-L z.1) * Ew L 0 (l.map (scale t))
      (fun _ => 1) z +
      nn⁻¹ * σ ^ 2 * t ^ 3 * (kap 0 (rat l.reverse) / 12) * -(sg L z * exp (-L z.1)) := by rw [hX]; ring
  rw [← e, abs_mul, abs_of_pos (exp_pos _)] at k
  rw [← hX]
  have ee : exp (L z.1) * exp (-L z.1) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have k2 : C * σ ^ 2 * t ^ 3 * t ≤ C * Sg ^ 2 * t ^ 4 := by
    have : σ ^ 2 ≤ Sg ^ 2 := pow_le_pow_left₀ σ0 σ1 2
    calc C * σ ^ 2 * t ^ 3 * t = C * t ^ 4 * σ ^ 2 := by ring
      _ ≤ C * t ^ 4 * Sg ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  calc |X| = exp (L z.1) * (exp (-L z.1) * |X|) := by rw [← mul_assoc, ee, one_mul]
    _ ≤ P * (C * Sg ^ 2 * t ^ 4) := mul_le_mul (hP z.1 hz) (k.trans k2) (by positivity) P0
    _ = _ := by ring

section steps

variable {J : Type*} {α : J → ℝ} {T : J → List Sub}

/-- The noise constant of the step `j` after a kick that was left by the step `o`. -/
noncomputable def lam (α : J → ℝ) (T : J → List Sub) (o : Option J) (j : J) : ℝ :=
  kap 0 (rat (fw (α j) (T j))) + 6 * av α o ^ 2 * α j

theorem kap_lam (hT : ∀ j, Stp (α j) (T j)) (o : Option J) (j : J) :
    kap 0 (rat (nw α T o j).reverse) - kap 0 (rat [Sub.kick (av α o)].reverse) = lam α T o j := by
  have e1 : (nw α T o j).reverse = (.kick (α j) :: T j) ++ [.kick (av α o + α j)] := by simp [nw, (hT j).pal]
  have e2 : fw (α j) (T j) = (.kick (α j) :: T j) ++ [.kick (α j)] := by simp [fw]
  have d1 : dsum (.kick (α j) :: T j) = 1 := by simp only [dsum]; exact (hT j).ds
  have d2 : ksum (.kick (α j) :: T j) = 1 - α j := by simp only [ksum]; linarith [(hT j).ks]
  rw [lam, e1, e2, rat_append, rat_append, kap_append, kap_append, sub_rat, d1, d2]
  simp only [rat, List.map_cons, List.map_nil, kap, List.reverse_cons, List.reverse_nil, List.nil_append]
  ring

/-- The change of the mean weight by the step `j`, divided by `h³`. -/
noncomputable def Gl (α : J → ℝ) (T : J → List Sub) (L : E → ℝ) (σ : ℝ) (o : Option J) (j : J) (z : Phase E) : ℝ :=
  -Fc L (fw (α j) (T j)) z + nn⁻¹ * σ ^ 2 / 12 * lam α T o j * sg L z

theorem stp_scheme (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {a : ℝ} {W : List Sub} (s : Stp a W) :
    Scheme L (fw a W) :=
  GapWord.scheme h hD s.fwd.1 s.fwd.2.1 s.fwd.2.2.1 s.fwd.2.2.2

/-- A small kick without noise. -/
theorem kick_small (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {R : ℝ} (R0 : 0 ≤ R) : ∃ C, 0 ≤ C ∧ ∀ t,
    0 ≤ t → t ≤ 1 →
    ∀ z : Phase E, ‖z.1‖ ≤ R → |en L [.kick t] z| ≤ C * t ∧ dist (st (fld (scr L)) [.kick t] z) z ≤ C * t := by
  have M0 := h.M0
  obtain ⟨B, hB⟩ : ∃ B, B = ‖scr L 0‖ + M * R := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have c0 : (0 : ℝ) ≤ nn⁻¹ := by positivity
  have c1 := BiasPath.cod_inv hD
  refine ⟨B + exp (2 * B) * B, by positivity, fun t t0 t1 z hz => ?_⟩
  have sb : ‖scr L z.1‖ ≤ B := by
    rw [hB]; exact (h.growth z.1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz M0.le))
  constructor
  · have k := wn_bd h 0 [.kick t] (fun _ => 0) z (B := B) fun v hv => by
      have : v = z.1 := by simpa [darc, sub_eq_zero] using hv
      rw [this]; exact sb
    rw [wn_clean] at k
    refine k.trans ?_
    simp only [darc, karc, abs_zero, zero_mul, add_zero, zero_add, abs_of_nonneg t0]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) t0
  · have e : st (fld (scr L)) [.kick t] z = (z.1, KK (t • fld (scr L) z.1) z.2) := rfl
    have nw : ‖t • fld (scr L) z.1‖ ≤ t * B := by
      rw [norm_smul, Real.norm_of_nonneg t0, fld, norm_smul, Real.norm_of_nonneg c0]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) c1).trans sb) t0
    have nw' : ‖t • fld (scr L) z.1‖ ≤ B := nw.trans (mul_le_of_le_one_left B0 t1)
    have k := BiasExp.kick_close (t • fld (scr L) z.1) 0 z.2
    rw [KK_zero, sub_zero] at k
    have k2 : ‖(KK (t • fld (scr L) z.1) z.2 : E) - z.2‖ ≤ exp (2 * B) * (t * B) :=
      k.trans (mul_le_mul (exp_le_exp.mpr (by linarith)) nw (norm_nonneg _) (exp_pos _).le)
    have d : dist (st (fld (scr L)) [.kick t] z) z = ‖(KK (t • fld (scr L) z.1) z.2 : E) - z.2‖ := by
      rw [e, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, dist_eq_norm]
    rw [d]
    calc _ ≤ exp (2 * B) * (t * B) := k2
      _ = exp (2 * B) * B * t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left B0) t0

theorem ev_unit : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 1 := by
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using ht

theorem ev_mul (C : ℝ) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ t in 𝓝[>] (0 : ℝ), C * t ≤ ε := by
  have : Tendsto (fun t : ℝ => C * t) (𝓝[>] 0) (𝓝 (C * 0)) := (tendsto_id.const_mul C).mono_left nhdsWithin_le_nhds
  rw [mul_zero] at this
  filter_upwards [this.eventually (gt_mem_nhds ε0)] with t ht using ht.le

/-- The change of the weight by one step without noise. -/
theorem clean_local (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) (o : Option J) (j : J)
    {R : ℝ}
    (R0 : 0 ≤ R) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z : Phase E, ‖z.1‖ ≤ R →
      |dg α T L 0 t o j z + t ^ 3 * Fc L (fw (α j) (T j)) z| ≤ ε * t ^ 3 := by
  have sch := stp_scheme h hD (hT j)
  obtain ⟨C₁, C₁0, H₁⟩ := kick_small h hD R0
  obtain ⟨C₂, C₂0, H₂⟩ := one_third h hD sch R
  obtain ⟨F, F0, hF⟩ := BiasOne.phase_bdd (Fc_cont h (fw (α j) (T j))) R
  obtain ⟨η, η0, hη⟩ := Fc_unif h (fun _ : Unit => fw (α j) (T j)) R (half_pos ε0)
  obtain ⟨a1, a2⟩ := av_bd hT o
  obtain ⟨D, hD'⟩ : ∃ D, D = (F + C₂) ^ 2 * exp (F + C₂) * exp C₁ + exp C₁ * C₁ * (F + C₂) + C₂ := ⟨_, rfl⟩
  filter_upwards [ev_unit, ev_mul C₁ (half_pos η0), ev_mul D (half_pos ε0)] with t ht t2 t3 z hz
  obtain ⟨t0, t1⟩ := ht
  have t0' := t0.le
  obtain ⟨p, hp⟩ : ∃ p, p = av α o := ⟨_, rfl⟩
  rw [← hp] at a1 a2
  have tp0 : 0 ≤ t * p := by positivity
  have tp : t * p ≤ t := mul_le_of_le_one_right t0' (by linarith)
  obtain ⟨k1, k2⟩ := H₁ (t * p) tp0 (tp.trans t1) z hz
  obtain ⟨y, hy⟩ : ∃ y, y = st (fld (scr L)) [.kick (t * p)] z := ⟨_, rfl⟩
  have y1 : y.1 = z.1 := by rw [hy]; rfl
  rw [← hy] at k2
  have k1' : |en L [.kick (t * p)] z| ≤ C₁ * t := k1.trans (mul_le_mul_of_nonneg_left tp C₁0)
  have k2' : dist y z < η := (k2.trans (mul_le_mul_of_nonneg_left tp C₁0)).trans_lt (by linarith)
  obtain ⟨A, hA⟩ : ∃ A, A = en L [.kick (t * p)] z := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = en L ((fw (α j) (T j)).map (scale t)) y := ⟨_, rfl⟩
  have b1 := H₂ t t0' t1 y (by rw [y1]; exact hz)
  rw [← hB] at b1
  rw [← hA] at k1'
  have e1 : en L ((nw α T o j).map (scale t)) z = A + B := by
    have e : (nw α T o j).map (scale t) = Sub.kick (t * p + t * α j) :: (T j ++ [Sub.kick (α j)]).map (scale t) := by
      simp [nw, scale, mul_add, hp]
    rw [e, en_merge L tp0 (mul_nonneg t0' (hT j).a0), ← hy, hA, hB]; rfl
  have e2 : dg α T L 0 t o j z = exp (-A) * (exp (-B) - 1) := by
    rw [dg, Ew_clean, Ew_clean, e1, ← hp, ← hA, neg_add, exp_add]; ring
  have f1 := hF y (by rw [y1]; exact hz)
  have f2 := hη () y z (by rw [y1]; exact hz) hz k2'
  obtain ⟨f, hf⟩ : ∃ f, f = Fc L (fw (α j) (T j)) y := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = Fc L (fw (α j) (T j)) z := ⟨_, rfl⟩
  rw [← hf] at b1 f1 f2
  rw [← hg] at f2
  rw [e2, ← hg]
  have t33 : 0 ≤ t ^ 3 := by positivity
  have t43 : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one t0' t1 (by norm_num)
  have t13 : t ^ 3 ≤ 1 := pow_le_one₀ t0' t1
  have B1 : |B| ≤ t ^ 3 * (F + C₂) := by
    have : B = (B - t ^ 3 * f) + t ^ 3 * f := by ring
    rw [this]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg t33]
    have := mul_le_mul_of_nonneg_left f1 t33
    have := mul_le_mul_of_nonneg_left t43 C₂0
    linarith
  have FC : 0 ≤ F + C₂ := by positivity
  have B2 : |B| ≤ F + C₂ := B1.trans (mul_le_of_le_one_left FC t13)
  have x1 := BiasOne.exp2 B
  have x2 : |B| ^ 2 * exp |B| ≤ t ^ 4 * ((F + C₂) ^ 2 * exp (F + C₂)) := by
    have : |B| ^ 2 ≤ t ^ 4 * (F + C₂) ^ 2 := by
      refine (pow_le_pow_left₀ (abs_nonneg _) B1 2).trans ?_
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t0' t1 (by norm_num)) (by positivity)
    calc _ ≤ (t ^ 4 * (F + C₂) ^ 2) * exp (F + C₂) := mul_le_mul this (exp_le_exp.mpr B2) (exp_pos _).le (by positivity)
      _ = _ := by ring
  have A1 : |A| ≤ C₁ := k1'.trans (mul_le_of_le_one_right C₁0 t1)
  have A2 : exp (-A) ≤ exp C₁ := exp_le_exp.mpr ((neg_le_abs A).trans A1)
  have A3 : |exp (-A) - 1| ≤ exp C₁ * (C₁ * t) := by
    have := BiasSource.exp_sub_one (-A)
    rw [abs_neg] at this
    rw [mul_comm]
    exact this.trans (mul_le_mul k1' (exp_le_exp.mpr A1) (exp_pos _).le (by positivity))
  have e3 : exp (-A) * (exp (-B) - 1) + t ^ 3 * g = exp (-A) * (exp (-B) - 1 + B) - (exp (-A) - 1) * B - (B - t ^ 3 * f) - t ^
      3 * (f - g) := by ring
  rw [e3]
  have s1 : |exp (-A) * (exp (-B) - 1 + B)| ≤ exp C₁ * (t ^ 4 * ((F + C₂) ^ 2 * exp (F + C₂))) := by
    rw [abs_mul, abs_of_pos (exp_pos _)]; exact mul_le_mul A2 (x1.trans x2) (abs_nonneg _) (exp_pos _).le
  have s2 : |(exp (-A) - 1) * B| ≤ exp C₁ * (C₁ * t) * (t ^ 3 * (F + C₂)) := by
    rw [abs_mul]; exact mul_le_mul A3 B1 (abs_nonneg _) (by positivity)
  have s3 : |t ^ 3 * (f - g)| ≤ t ^ 3 * (ε / 2) := by
    rw [abs_mul, abs_of_nonneg t33]; exact mul_le_mul_of_nonneg_left f2 t33
  have s4 : t ^ 3 * (D * t) ≤ t ^ 3 * (ε / 2) := mul_le_mul_of_nonneg_left t3 t33
  have s5 : t ^ 3 * (D * t) = exp C₁ * (t ^ 4 * ((F + C₂) ^ 2 * exp (F + C₂))) + exp
      C₁ * (C₁ * t) * (t ^ 3 * (F + C₂)) + C₂ * t ^ 4 := by
    rw [hD']; ring
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl).trans ?_)
  linarith

theorem one_kk (hT : ∀ j, Stp (α j) (T j)) (o : Option J) : ∀ s ∈ [Sub.kick (av α o)], karc [s] ≤ 1 := fun s hs => by
  obtain ⟨a1, a2⟩ := av_bd hT o
  rw [List.mem_singleton.mp hs]
  simp only [karc, add_zero]; rw [abs_of_nonneg a1]; linarith

theorem nw_kk (hT : ∀ j, Stp (α j) (T j)) (o : Option J) (j : J) : ∀ s ∈ nw α T o j, karc [s] ≤ 1 := by
  rw [nw_eq]; exact (wx_arc hT o none [j]).2.2.2

/-- **The change of the mean weight by one step**, uniformly on bounded sets and for bounded noise levels. -/
theorem dg_local [Finite J] (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {R : ℝ}
    (R0 : 0 ≤ R) {Sg : ℝ}
    (Sg0 : 0 ≤ Sg) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (o : Option J) (j : J) (σ : ℝ), 0 ≤ σ → σ ≤ Sg → ∀ z :
        Phase E, ‖z.1‖ ≤ R →
      |dg α T L σ t o j z - t ^ 3 * Gl α T L σ o j z| ≤ ε * t ^ 3 := by
  rw [Filter.eventually_all]; intro o
  rw [Filter.eventually_all]; intro j
  obtain ⟨C, C0, H⟩ := noise_local h hD (nw α T o j) (nw_kk hT o j) R Sg0
  obtain ⟨C', C'0, H'⟩ := noise_local h hD [.kick (av α o)] (one_kk hT o) R Sg0
  filter_upwards [ev_unit, clean_local h hD hT o j R0 (half_pos ε0), ev_mul (C + C') (half_pos ε0)] with t ht h1 h2 σ σ0 σ1 z
      hz
  obtain ⟨t0, t1⟩ := ht
  have k1 := h1 z hz
  have k2 := H t t0.le t1 σ σ0 σ1 z hz
  have k3 := H' t t0.le t1 σ σ0 σ1 z hz
  have ek : ([Sub.kick (av α o)]).map (scale t) = [.kick (t * av α o)] := rfl
  rw [ek] at k3
  have t3 : 0 ≤ t ^ 3 := by positivity
  have k4 : (C + C') * t ^ 4 ≤ ε / 2 * t ^ 3 := by
    have := mul_le_mul_of_nonneg_right h2 t3
    calc _ = (C + C') * t * t ^ 3 := by ring
      _ ≤ _ := this
  have e : dg α T L σ t o j z - t ^ 3 * Gl α T L σ o j z = (dg α T L 0 t o j z + t ^ 3 * Fc L (fw (α j) (T j)) z) +
      (Ew L σ ((nw α T o j).map (scale t)) (fun _ => 1) z - Ew L 0 ((nw α T o j).map (scale t)) (fun _ => 1) z -
        t ^ 3 * (nn⁻¹ * σ ^ 2 / 12 * kap 0 (rat (nw α T o j).reverse) * sg L z)) -
      (Ew L σ [.kick (t * av α o)] (fun _ => 1) z - Ew L 0 [.kick (t * av α o)] (fun _ => 1) z -
        t ^ 3 * (nn⁻¹ * σ ^ 2 / 12 * kap 0 (rat [Sub.kick (av α o)].reverse) * sg L z)) := by
    rw [Gl, ← kap_lam hT o j]; simp only [dg]; ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith

/-- The growth of the change of the mean weight. -/
theorem dg_grow [Finite J] (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) {Sg : ℝ}
    (Sg0 : 0 ≤ Sg) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (o : Option J) (j : J) (σ : ℝ), 0 ≤ σ → σ ≤ Sg → ∀ t, 0 ≤ t → t ≤ 1 → ∀ z : Phase E,
      |dg α T L σ t o j z| ≤ t ^ 3 * (A * exp (B * ‖z.1‖)) := by
  haveI := Fintype.ofFinite J
  have one : ∀ (p : Option J × J), ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (σ : ℝ), 0 ≤ σ → σ ≤ Sg → ∀ t, 0 ≤ t → t ≤ 1 → ∀ z : Phase E,
      |dg α T L σ t p.1 p.2 z| ≤ t ^ 3 * (A * exp (B * ‖z.1‖)) := by
    rintro ⟨o, j⟩
    obtain ⟨a1, a2⟩ := av_bd hT o
    obtain ⟨P, D, Q, -⟩ := wx_arc hT o none [j]
    rw [← nw_eq] at P D
    obtain ⟨A₁, B₁, A₁0, B₁0, H₁⟩ := noise_grow h hD Sg0 (nw α T o j) P (by rw [D]; simp) (nw_kk hT o j)
    obtain ⟨A₂, B₂, A₂0, B₂0, H₂⟩ := noise_grow h hD Sg0 [.kick (av α o)] ⟨a1, trivial⟩ (by simp [dsum]) (one_kk hT o)
    obtain ⟨A₃, B₃, A₃0, B₃0, H₃⟩ := (stp_scheme h hD (hT j)).bd
    obtain ⟨C, C0, HC⟩ := en_crude h hD (S := 1) zero_le_one
    refine ⟨A₁ + A₂ + exp C * A₃ * exp C, B₁ + B₂ + (C + B₃ + C), by positivity, by positivity, fun σ σ0 σ1 t t0 t1 z => ?_⟩
    have z0 := norm_nonneg z.1
    have tp0 : 0 ≤ t * av α o := by positivity
    have tp1 : t * av α o ≤ 1 := by nlinarith
    have k1 := H₁ t t0 t1 σ σ0 σ1 z
    have k2 := H₂ t t0 t1 σ σ0 σ1 z
    have ek : ([Sub.kick (av α o)]).map (scale t) = [.kick (t * av α o)] := rfl
    rw [ek] at k2
    obtain ⟨y, hy⟩ : ∃ y, y = st (fld (scr L)) [.kick (t * av α o)] z := ⟨_, rfl⟩
    have y1 : y.1 = z.1 := by rw [hy]; rfl
    obtain ⟨X, hX⟩ : ∃ X, X = en L [.kick (t * av α o)] z := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = en L ((fw (α j) (T j)).map (scale t)) y := ⟨_, rfl⟩
    have e1 : en L ((nw α T o j).map (scale t)) z = X + Y := by
      have e : (nw α T o j).map (scale t) = Sub.kick (t * av α o + t * α j) :: (T j ++ [Sub.kick (α j)]).map (scale t) := by
        simp [nw, scale, mul_add]
      rw [e, en_merge L tp0 (mul_nonneg t0 (hT j).a0), ← hy, hX, hY]; rfl
    have X1 : |X| ≤ C * (1 + ‖z.1‖) := by
      rw [hX]; exact HC _ (by simp [darc]) (by simpa [karc, abs_of_nonneg tp0] using tp1) z
    have Y1 : |Y| ≤ C * (1 + ‖z.1‖) := by
      have :=
          HC ((fw (α j) (T j)).map (scale t))
              (by rw [darc_scale t0, darc_pos (hT j).fwd.1, (hT j).fwd.2.2.1, mul_one]; exact t1)
        (by rw [karc_scale t0, karc_pos (hT j).fwd.1, (hT j).fwd.2.2.2, mul_one]; exact t1) y
      rwa [← hY, y1] at this
    have Y2 : |Y| ≤ t ^ 3 * (A₃ * exp (B₃ * ‖z.1‖)) := by 
      have := H₃ t t0 t1 y
      change |en L _ y| ≤ _ at this
      rwa [y1, ← hY] at this
    have k3 : |exp (-X) * (exp (-Y) - 1)| ≤ t ^ 3 * (exp C * A₃ * exp C * exp ((C + B₃ + C) * ‖z.1‖)) := by
      rw [abs_mul, abs_of_pos (exp_pos _)]
      have u1 : exp (-X) ≤ exp (C * (1 + ‖z.1‖)) := exp_le_exp.mpr ((neg_le_abs X).trans X1)
      have u2 := BiasSource.exp_sub_one (-Y)
      rw [abs_neg] at u2
      have u3 : |Y| * exp |Y| ≤ t ^ 3 * (A₃ * exp (B₃ * ‖z.1‖)) * exp (C * (1 + ‖z.1‖)) :=
        mul_le_mul Y2 (exp_le_exp.mpr Y1) (exp_pos _).le (by positivity)
      refine (mul_le_mul u1 (u2.trans u3) (abs_nonneg _) (exp_pos _).le).trans (le_of_eq ?_)
      have : (C + B₃ + C) * ‖z.1‖ = C * ‖z.1‖ + B₃ * ‖z.1‖ + C * ‖z.1‖ := by ring
      rw [this, exp_add, exp_add, mul_add, mul_one, exp_add]; ring
    have e : dg α T L σ t o j z = exp (-X) * (exp (-Y) - 1) +
      (Ew L σ ((nw α T o j).map (scale t)) (fun _ => 1) z - Ew L 0 ((nw α T o j).map (scale t)) (fun _ => 1) z) -
      (Ew L σ [.kick (t * av α o)] (fun _ => 1) z - Ew L 0 [.kick (t * av α o)] (fun _ => 1) z) := by
      simp only [dg]
      rw [Ew_clean, Ew_clean, e1, ← hX, neg_add, exp_add]; ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have x1 : exp (B₁ * ‖z.1‖) ≤ exp ((B₁ + B₂ + (C + B₃ + C)) * ‖z.1‖) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) z0)
    have x2 : exp (B₂ * ‖z.1‖) ≤ exp ((B₁ + B₂ + (C + B₃ + C)) * ‖z.1‖) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) z0)
    have x3 : exp ((C + B₃ + C) * ‖z.1‖) ≤ exp ((B₁ + B₂ + (C + B₃ + C)) * ‖z.1‖) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) z0)
    have t3 : 0 ≤ t ^ 3 := by positivity
    have y1 := mul_le_mul_of_nonneg_left x1 (by positivity : 0 ≤ t ^ 3 * A₁)
    have y2 := mul_le_mul_of_nonneg_left x2 (by positivity : 0 ≤ t ^ 3 * A₂)
    have y3 := mul_le_mul_of_nonneg_left x3 (by positivity : 0 ≤ t ^ 3 * (exp C * A₃ * exp C))
    linarith
  choose A B A0 B0 H using one
  have sA : 0 ≤ ∑ p, A p := Finset.sum_nonneg fun p _ => A0 p
  refine ⟨∑ p, A p, ∑ p, B p, sA, Finset.sum_nonneg fun p _ => B0 p, fun o j σ σ0 σ1 t t0 t1 z => ?_⟩
  refine (H (o, j) σ σ0 σ1 t t0 t1 z).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact mul_le_mul (Finset.single_le_sum (fun p _ => A0 p) (Finset.mem_univ _))
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun p _ => B0 p) (Finset.mem_univ _)) (norm_nonneg _)))
    (exp_pos _).le sA

end steps

end RTS.NmixLocal
